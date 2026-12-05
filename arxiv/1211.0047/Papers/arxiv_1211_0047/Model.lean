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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Topology.MetricSpace.Closeds

import PaperLib.MeasureTheory.Constructions.CaratheodoryJoint

/-!
# Differential Information Economies

This file formalizes the model of pure exchange economies with differential information in Lean
with standard axioms: the commodity space $\mathbb{R}^\ell$, consumption cone $\mathbb{R}^\ell_+$,
open price simplex $\Delta$, economy $\mathscr{E}$, standing assumptions
$({\bf A}_1)$–$({\bf A}_4)$, correspondences $B$, $X$, $C$, $C^X$, and $B \cap C$, Hausdorff
continuity of $X(t, \omega, \cdot)$, and expenditure / budget-exhaustion inequalities.

## Main declarations

- `CommoditySpace`, `ConsumptionSet`, `StrictlyPositive`, `PriceSimplex`, `minPrice`: Euclidean
  commodity space $\mathbb{R}^\ell$, cone $\mathbb{R}^\ell_+$, interior positivity $x \gg 0$, price
  simplex $\Delta$, and minimum price $\delta(p) = \min_{1 \le h \le \ell} p^h$.
- `DifferentialInfoEconomy`, `IsAllocation`, `IsFeasibleAllocation`,
  `AssumptionA1`–`AssumptionA4`: economy $\mathscr{E}$, private information $\mathscr{F}_t$,
  feasibility, standing assumptions, and Carathéodory joint measurability of utility.
- `budgetSet`, `truncationBox`, `upperContourBudgetSet`, `preferredSet`, `demandSet`,
  `IsDeterministicWalrasianEquilibrium`, `inner_endowment_le_of_mem_preferredSet`: correspondences,
  Hausdorff continuity of $X(t, \omega, \cdot)$ on $\Delta$, and Walras's law.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec:model}`, lines 162–351),
  Proposition 2.1 (`\label{prop:implication}`, lines 317–334), and Appendix (lines 1040–1100).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_1211_0047

/-! ### Commodity Space, Consumption Cone, Positivity, and Price Simplex -/

/-- The $\ell$-dimensional Euclidean commodity space $\mathbb{R}^\ell$. -/
abbrev CommoditySpace (ℓ : ℕ) : Type := EuclideanSpace ℝ (Fin ℓ)

/-- The nonnegative orthant $\mathbb{R}^\ell_+ = \{x \in \mathbb{R}^\ell \mid 0 \le x\}$. -/
def ConsumptionSet (ℓ : ℕ) : Set (CommoditySpace ℓ) := Set.Ici 0
/-- Definitional formula for `ConsumptionSet`. -/
theorem consumptionSet_def (ℓ : ℕ) : ConsumptionSet ℓ = Set.Ici 0 := rfl

/-- Membership in `ConsumptionSet ℓ` holds iff all coordinates are nonnegative. -/
@[simp, grind =] theorem mem_consumptionSet_iff {ℓ : ℕ} {x : CommoditySpace ℓ} :
    x ∈ ConsumptionSet ℓ ↔ ∀ h : Fin ℓ, 0 ≤ x h := Iff.rfl

/-- The zero commodity bundle belongs to `ConsumptionSet ℓ`. -/
theorem zero_mem_consumptionSet (ℓ : ℕ) : (0 : CommoditySpace ℓ) ∈ ConsumptionSet ℓ :=
  fun _ ↦ le_rfl

/-- `ConsumptionSet ℓ` is closed in `CommoditySpace ℓ`. -/
theorem isClosed_consumptionSet (ℓ : ℕ) : IsClosed (ConsumptionSet ℓ) := by
  have heq : ConsumptionSet ℓ = ⋂ h : Fin ℓ, (fun x : CommoditySpace ℓ ↦ x h) ⁻¹' Set.Ici 0 := by
    ext x; simp
  exact heq ▸ isClosed_iInter fun h ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _ h)

/-- `ConsumptionSet ℓ` is Borel measurable in `CommoditySpace ℓ`. -/
theorem measurableSet_consumptionSet (ℓ : ℕ) : MeasurableSet (ConsumptionSet ℓ) :=
  (isClosed_consumptionSet ℓ).measurableSet

section CommodityProps
variable {ℓ : ℕ}

/-- Coordinatewise expansion of the Euclidean inner product on `CommoditySpace ℓ`. -/
theorem inner_commoditySpace_eq_sum (p x : CommoditySpace ℓ) :
    inner ℝ p x = ∑ h : Fin ℓ, p h * x h := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun h _ ↦ by simp [mul_comm]

/-- `ConsumptionSet ℓ` is closed under vector addition. -/
theorem add_mem_consumptionSet {x y : CommoditySpace ℓ} (hx : x ∈ ConsumptionSet ℓ)
    (hy : y ∈ ConsumptionSet ℓ) : x + y ∈ ConsumptionSet ℓ := fun h ↦ add_nonneg (hx h) (hy h)

/-- `ConsumptionSet ℓ` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_consumptionSet {c : ℝ} (hc : 0 ≤ c) {x : CommoditySpace ℓ}
    (hx : x ∈ ConsumptionSet ℓ) : c • x ∈ ConsumptionSet ℓ := fun h ↦ mul_nonneg hc (hx h)

/-- Semipositivity $0 < x$ is equivalent to $x \in \mathbb{R}^\ell_+$ and $x \ne 0$. -/
theorem pos_iff_mem_consumptionSet_and_ne_zero {x : CommoditySpace ℓ} :
    0 < x ↔ x ∈ ConsumptionSet ℓ ∧ x ≠ 0 := by rw [lt_iff_le_and_ne, ne_comm]; rfl

/-- Any semipositive vector $0 < x$ has a strictly positive coordinate. -/
theorem exists_coord_pos_of_pos {x : CommoditySpace ℓ} (hx : 0 < x) : ∃ h : Fin ℓ, 0 < x h := by
  rcases pos_iff_mem_consumptionSet_and_ne_zero.mp hx with ⟨hx0, hne⟩
  by_contra! hall
  exact hne (by ext h; exact le_antisymm (hall h) (hx0 h))

/-- Strict coordinatewise positivity $x \gg 0$ in `CommoditySpace ℓ`. -/
def StrictlyPositive (x : CommoditySpace ℓ) : Prop := ∀ h : Fin ℓ, 0 < x h
/-- Definitional formula for `StrictlyPositive`. -/
theorem strictlyPositive_def (x : CommoditySpace ℓ) : StrictlyPositive x = ∀ h : Fin ℓ, 0 < x h :=
  rfl
/-- Coordinatewise characterization of `StrictlyPositive`. -/
@[simp, grind =] theorem strictlyPositive_iff {x : CommoditySpace ℓ} :
    StrictlyPositive x ↔ ∀ h : Fin ℓ, 0 < x h := Iff.rfl

/-- Every strictly positive vector belongs to `ConsumptionSet ℓ`. -/
theorem StrictlyPositive.mem_consumptionSet {x : CommoditySpace ℓ} (hx : StrictlyPositive x) :
    x ∈ ConsumptionSet ℓ := fun h ↦ (hx h).le

end CommodityProps

/-- `ConsumptionSet ℓ` is convex in `CommoditySpace ℓ`. -/
theorem convex_consumptionSet (ℓ : ℕ) : Convex ℝ (ConsumptionSet ℓ) :=
  fun _ hx _ hy _ _ ha hb _ ↦
    add_mem_consumptionSet (smul_mem_consumptionSet ha hx) (smul_mem_consumptionSet hb hy)

/-- The set of strictly positive commodity vectors is open in `CommoditySpace ℓ`. -/
theorem isOpen_setOf_strictlyPositive (ℓ : ℕ) :
    IsOpen {x : CommoditySpace ℓ | StrictlyPositive x} := by
  have heq : {x : CommoditySpace ℓ | StrictlyPositive x} =
      ⋂ h : Fin ℓ, (fun x : CommoditySpace ℓ ↦ x h) ⁻¹' Set.Ioi 0 := by ext x; simp
  exact heq ▸ isOpen_iInter_of_finite fun h ↦ isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ h)

/-- Strict coordinatewise positivity $x \gg 0$ holds iff $x \in \mathrm{int}(\mathbb{R}^\ell_+)$. -/
theorem strictlyPositive_iff_mem_interior {ℓ : ℕ} {x : CommoditySpace ℓ} :
    StrictlyPositive x ↔ x ∈ interior (ConsumptionSet ℓ) := by
  have hsub : {y : CommoditySpace ℓ | StrictlyPositive y} ⊆ ConsumptionSet ℓ :=
    fun _ hy ↦ hy.mem_consumptionSet
  refine ⟨fun hx ↦ interior_maximal hsub (isOpen_setOf_strictlyPositive ℓ) hx, fun hx h ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let y : CommoditySpace ℓ := WithLp.toLp 2 (Function.update x.ofLp h (x h - r / 2))
  have hsq : dist y x ^ 2 = (r / 2) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Finset.sum_eq_single h]
    · simp [y, abs_of_pos hr]
    · intro i _ hih; simp [y, hih]
    · intro hh; exact absurd (Finset.mem_univ h) hh
  have hy_mem : y ∈ Metric.ball x r :=
    Metric.mem_ball.mpr (by nlinarith [dist_nonneg (x := y) (y := x)])
  have hy_nonneg : 0 ≤ y h := hball hy_mem h
  have hy_apply : y h = x h - r / 2 := by simp [y]
  linarith

/-- Normalized open price simplex $\Delta = \{p \in \mathbb{R}^\ell_+ \mid p \gg 0 \text{ and }
\sum_{h=1}^\ell p^h = 1\}$. -/
def PriceSimplex (ℓ : ℕ) : Set (CommoditySpace ℓ) :=
  {p ∈ ConsumptionSet ℓ | StrictlyPositive p ∧ ∑ h : Fin ℓ, p h = 1}
/-- Definitional formula for `PriceSimplex`. -/
theorem priceSimplex_def (ℓ : ℕ) :
    PriceSimplex ℓ = {p ∈ ConsumptionSet ℓ | StrictlyPositive p ∧ ∑ h : Fin ℓ, p h = 1} := rfl
/-- Characterization of membership in `PriceSimplex ℓ`. -/
@[simp, grind =] theorem mem_priceSimplex_iff {ℓ : ℕ} {p : CommoditySpace ℓ} :
    p ∈ PriceSimplex ℓ ↔ p ∈ ConsumptionSet ℓ ∧ StrictlyPositive p ∧ ∑ h : Fin ℓ, p h = 1 :=
  Iff.rfl

/-- Every coordinate of a price vector in `PriceSimplex ℓ` is at most $1$. -/
theorem coord_le_one_of_mem_priceSimplex {ℓ : ℕ} {p : CommoditySpace ℓ}
    (hp : p ∈ PriceSimplex ℓ) (h : Fin ℓ) : p h ≤ 1 :=
  hp.2.2 ▸ Finset.single_le_sum (fun i _ ↦ hp.1 i) (Finset.mem_univ h)

/-- In positive commodity dimension, `PriceSimplex ℓ` is nonempty. -/
theorem priceSimplex_nonempty (ℓ : ℕ) [NeZero ℓ] : (PriceSimplex ℓ).Nonempty := by
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
  exact ⟨WithLp.toLp 2 (fun _ : Fin ℓ ↦ (ℓ : ℝ)⁻¹),
    fun _ ↦ inv_nonneg.mpr hℓ.le, fun _ ↦ inv_pos.mpr hℓ, by simp [hℓ.ne']⟩

/-- `PriceSimplex ℓ` is convex. -/
theorem convex_priceSimplex (ℓ : ℕ) : Convex ℝ (PriceSimplex ℓ) := by
  rintro p ⟨hp0, hp_pos, hp_sum⟩ q ⟨hq0, hq_pos, hq_sum⟩ a b ha hb hab
  refine ⟨convex_consumptionSet ℓ hp0 hq0 ha hb hab, fun h ↦ ?_, ?_⟩
  · change 0 < a * p h + b * q h
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using hq_pos h
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hp_pos h)) (mul_nonneg hb (hq0 h))
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, hq_sum, hab]

/-- `PriceSimplex ℓ` is bounded in `CommoditySpace ℓ`. -/
theorem isBounded_priceSimplex (ℓ : ℕ) : Bornology.IsBounded (PriceSimplex ℓ) := by
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨Real.sqrt ℓ, fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg ℓ)
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg ℓ)]
  refine (Finset.sum_le_sum (g := fun _ : Fin ℓ ↦ (1 : ℝ)) fun h _ ↦ ?_).trans_eq (by simp)
  have h0 : 0 ≤ p h := hp.1 h
  nlinarith [coord_le_one_of_mem_priceSimplex hp h]

/-- `PriceSimplex ℓ` is a Borel-measurable subset of `CommoditySpace ℓ`. -/
theorem measurableSet_priceSimplex (ℓ : ℕ) : MeasurableSet (PriceSimplex ℓ) := by
  let ones : CommoditySpace ℓ := WithLp.toLp 2 (fun _ : Fin ℓ ↦ (1 : ℝ))
  have heq : PriceSimplex ℓ = {p | StrictlyPositive p} ∩ {p | inner ℝ ones p = 1} := by
    ext p; simp only [mem_priceSimplex_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, ones,
      inner_commoditySpace_eq_sum, one_mul]
    exact ⟨fun ⟨_, hp, hs⟩ ↦ ⟨hp, hs⟩, fun ⟨hp, hs⟩ ↦ ⟨hp.mem_consumptionSet, hp, hs⟩⟩
  have hcont : Continuous (fun p : CommoditySpace ℓ ↦ inner ℝ ones p) :=
    continuous_const.inner continuous_id'
  exact heq ▸ (isOpen_setOf_strictlyPositive ℓ).measurableSet.inter
    (isClosed_eq hcont continuous_const).measurableSet

section MinPrice

variable {ℓ : ℕ} [NeZero ℓ]

/-- Minimum coordinate $\delta(p) = \min_{1 \le h \le \ell} p^h$ of $p \in \mathbb{R}^\ell$. -/
noncomputable def minPrice (p : CommoditySpace ℓ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun h : Fin ℓ ↦ p h)
/-- Definitional formula for `minPrice`. -/
theorem minPrice_def (p : CommoditySpace ℓ) :
    minPrice p = Finset.univ.inf' Finset.univ_nonempty (fun h : Fin ℓ ↦ p h) := rfl

/-- `minPrice p` is bounded above by every coordinate $p^h$. -/
theorem minPrice_le (p : CommoditySpace ℓ) (h : Fin ℓ) : minPrice p ≤ p h :=
  Finset.inf'_le _ (Finset.mem_univ h)

/-- Universal lower-bound characterization of `minPrice p`. -/
@[simp, grind =] theorem le_minPrice_iff {p : CommoditySpace ℓ} {c : ℝ} :
    c ≤ minPrice p ↔ ∀ h : Fin ℓ, c ≤ p h := by simp [minPrice]

/-- There exists a commodity coordinate attaining `minPrice p`. -/
theorem exists_eq_minPrice (p : CommoditySpace ℓ) : ∃ h : Fin ℓ, p h = minPrice p := by
  obtain ⟨h, _, hh⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun h : Fin ℓ ↦ p h)
  exact ⟨h, hh.symm⟩

/-- `minPrice p` is strictly positive for every price vector $p \in \Delta$. -/
theorem minPrice_pos {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) : 0 < minPrice p := by
  obtain ⟨h, hh⟩ := exists_eq_minPrice p
  exact hh ▸ hp.2.1 h

/-- `minPrice p` is nonnegative for every $p \in \mathbb{R}^\ell_+$. -/
theorem minPrice_nonneg {p : CommoditySpace ℓ} (hp : p ∈ ConsumptionSet ℓ) : 0 ≤ minPrice p :=
  le_minPrice_iff.mpr hp

/-- The minimum-coordinate functional `minPrice` is continuous on `CommoditySpace ℓ`. -/
theorem continuous_minPrice : Continuous (minPrice (ℓ := ℓ)) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty fun h _ ↦ PiLp.continuous_apply 2 _ h

end MinPrice

/-! ### Differential Information Economy Structure -/

/-- A pure exchange economy $\mathscr{E}$ with differential information over a finite measure space
$(T, \Sigma, \mu)$ of agents, a complete probability space $(\Omega, \mathscr{F}, \nu)$ of states
of nature, and $\ell$ commodities. -/
structure DifferentialInfoEconomy (T Ω : Type*) [MeasurableSpace T] [MeasurableSpace Ω]
    (ℓ : ℕ) where
  /-- The measure $\mu$ on the space of agents $(T, \Sigma)$. -/
  μ : Measure T
  /-- Finiteness of the agent measure $\mu$. -/
  isFiniteMeasure_μ : IsFiniteMeasure μ
  /-- The probability measure $\nu$ on the space of states of nature $(\Omega, \mathscr{F})$. -/
  ν : Measure Ω
  /-- Probability-measure property of $\nu$. -/
  isProbabilityMeasure_ν : IsProbabilityMeasure ν
  /-- Completeness of the state probability measure $\nu$. -/
  isComplete_ν : ν.IsComplete
  /-- Partition $\Pi_t$ of $\Omega$ representing the private information of agent $t$. -/
  privatePartition : T → Set (Set Ω)
  /-- Each $\Pi_t$ is a partition of $\Omega$. -/
  isPartition_privatePartition : ∀ t, Setoid.IsPartition (privatePartition t)
  /-- Random utility function $U(t, \omega, x)$ of agent $t$ in state $\omega$ at bundle $x$. -/
  utility : T → Ω → CommoditySpace ℓ → ℝ
  /-- Random initial endowment $a(t, \omega)$ of agent $t$ in state $\omega$. -/
  endowment : T → Ω → CommoditySpace ℓ
  /-- Every initial endowment belongs to the consumption set $\mathbb{R}^\ell_+$. -/
  endowment_mem : ∀ t ω, endowment t ω ∈ ConsumptionSet ℓ
  /-- For every state $\omega \in \Omega$, $t \mapsto a(t, \omega)$ is $\mu$-integrable. -/
  endowment_integrable : ∀ ω, Integrable (fun t ↦ endowment t ω) μ
  /-- Subjective prior probability measure $q_t$ of agent $t$ on $\Omega$. -/
  prior : T → Measure Ω
  /-- Every agent's prior $q_t$ is a probability measure on $\Omega$. -/
  isProbabilityMeasure_prior : ∀ t, IsProbabilityMeasure (prior t)

namespace DifferentialInfoEconomy

variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] {ℓ : ℕ}

section EconomyBasics

variable (E : DifferentialInfoEconomy T Ω ℓ)

/-- Automatic synthesis of `IsFiniteMeasure E.μ`. -/
instance instIsFiniteMeasure : IsFiniteMeasure E.μ := E.isFiniteMeasure_μ

/-- Automatic synthesis of `IsProbabilityMeasure E.ν`. -/
instance instIsProbabilityMeasureNu : IsProbabilityMeasure E.ν := E.isProbabilityMeasure_ν

/-- Automatic synthesis of `E.ν.IsComplete`. -/
instance instIsCompleteNu : E.ν.IsComplete := E.isComplete_ν

/-- Automatic synthesis of `IsProbabilityMeasure (E.prior t)`. -/
instance instIsProbabilityMeasurePrior (t : T) : IsProbabilityMeasure (E.prior t) :=
  E.isProbabilityMeasure_prior t

/-- The state space $\Omega$ is nonempty since $\nu$ is a probability measure. -/
theorem nonempty_state (E : DifferentialInfoEconomy T Ω ℓ) : Nonempty Ω := by
  by_contra! h
  have h1 : E.ν Set.univ = 1 := measure_univ
  rw [Set.eq_empty_of_forall_notMem (s := (Set.univ : Set Ω)) fun ω _ ↦ h.false ω,
    measure_empty] at h1
  exact zero_ne_one h1

/-- Coordinatewise nonnegativity of initial endowments $a^h(t, \omega) \ge 0$. -/
theorem endowment_nonneg (t : T) (ω : Ω) (h : Fin ℓ) : 0 ≤ E.endowment t ω h :=
  E.endowment_mem t ω h

/-- The private information $\sigma$-algebra $\mathscr{F}_t = \sigma(\Pi_t)$ of agent $t$. -/
@[instance_reducible] def privateInfo (t : T) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom (E.privatePartition t)
/-- Definitional formula for `privateInfo`. -/
theorem privateInfo_def (t : T) :
    E.privateInfo t = MeasurableSpace.generateFrom (E.privatePartition t) := rfl

/-- The unique private information cell $\mathscr{F}_t(\omega) \in \Pi_t$ containing $\omega$. -/
noncomputable def privateEvent (t : T) (ω : Ω) : Set Ω :=
  ((E.isPartition_privatePartition t).2 ω).choose
/-- Definitional formula for `privateEvent`. -/
theorem privateEvent_def (t : T) (ω : Ω) :
    E.privateEvent t ω = ((E.isPartition_privatePartition t).2 ω).choose := rfl

/-- `E.privateEvent t ω` is a cell of the partition `E.privatePartition t`. -/
@[simp] theorem mem_privatePartition_privateEvent (t : T) (ω : Ω) :
    E.privateEvent t ω ∈ E.privatePartition t :=
  (((E.isPartition_privatePartition t).2 ω).choose_spec).1.1

/-- Every state $\omega$ belongs to its own private information cell `E.privateEvent t ω`. -/
@[simp] theorem mem_privateEvent_self (t : T) (ω : Ω) : ω ∈ E.privateEvent t ω :=
  (((E.isPartition_privatePartition t).2 ω).choose_spec).1.2

/-- Uniqueness of the partition cell containing $\omega$. -/
theorem privateEvent_eq_of_mem (t : T) {ω : Ω} {s : Set Ω} (hs : s ∈ E.privatePartition t)
    (hω : ω ∈ s) : E.privateEvent t ω = s :=
  ((((E.isPartition_privatePartition t).2 ω).choose_spec).2 s ⟨hs, hω⟩).symm

/-- Every private information cell `E.privateEvent t ω` is measurable under `E.privateInfo t`. -/
theorem measurableSet_privateEvent (t : T) (ω : Ω) :
    MeasurableSet[E.privateInfo t] (E.privateEvent t ω) :=
  MeasurableSpace.measurableSet_generateFrom (E.mem_privatePartition_privateEvent t ω)

/-! ### Allocations, Feasibility, and Standing Assumptions $({\bf A}_1)$–$({\bf A}_4)$ -/

/-- An allocation in $\mathscr{E}$ is a nonnegative statewise $\mu$-integrable bundle map. -/
def IsAllocation (f : T → Ω → CommoditySpace ℓ) : Prop :=
  (∀ t ω, f t ω ∈ ConsumptionSet ℓ) ∧ ∀ ω, Integrable (fun t ↦ f t ω) E.μ
/-- Definitional formula for `IsAllocation`. -/
theorem isAllocation_def (f : T → Ω → CommoditySpace ℓ) :
    E.IsAllocation f = ((∀ t ω, f t ω ∈ ConsumptionSet ℓ) ∧ ∀ ω, Integrable (f · ω) E.μ) := rfl
/-- Logical characterization of `IsAllocation`. -/
@[simp, grind =] theorem isAllocation_iff {f : T → Ω → CommoditySpace ℓ} :
    E.IsAllocation f ↔ (∀ t ω, f t ω ∈ ConsumptionSet ℓ) ∧ ∀ ω, Integrable (f · ω) E.μ := Iff.rfl

/-- An allocation $f$ is feasible if $\int_T f(\cdot, \omega)\,d\mu = \int_T a(\cdot, \omega)\,d\mu$
for all $\omega \in \Omega$. -/
def IsFeasibleAllocation (f : T → Ω → CommoditySpace ℓ) : Prop :=
  E.IsAllocation f ∧ ∀ ω, (∫ t, f t ω ∂E.μ) = ∫ t, E.endowment t ω ∂E.μ
/-- Definitional formula for `IsFeasibleAllocation`. -/
theorem isFeasibleAllocation_def (f : T → Ω → CommoditySpace ℓ) : E.IsFeasibleAllocation f =
    (E.IsAllocation f ∧ ∀ ω, (∫ t, f t ω ∂E.μ) = ∫ t, E.endowment t ω ∂E.μ) := rfl
/-- Logical characterization of `IsFeasibleAllocation`. -/
@[simp, grind =] theorem isFeasibleAllocation_iff {f : T → Ω → CommoditySpace ℓ} :
    E.IsFeasibleAllocation f ↔
      E.IsAllocation f ∧ ∀ ω, (∫ t, f t ω ∂E.μ) = ∫ t, E.endowment t ω ∂E.μ := Iff.rfl

/-- Standing assumption $({\bf A}_1)$: joint measurability of $a$ and $\int_T a\,d\mu \gg 0$. -/
def AssumptionA1 : Prop :=
  Measurable (Function.uncurry E.endowment) ∧ ∀ ω, StrictlyPositive (∫ t, E.endowment t ω ∂E.μ)
/-- Definitional formula for `AssumptionA1`. -/
theorem assumptionA1_def : E.AssumptionA1 = (Measurable (Function.uncurry E.endowment) ∧
    ∀ ω, StrictlyPositive (∫ t, E.endowment t ω ∂E.μ)) := rfl
/-- Logical characterization of `AssumptionA1`. -/
@[simp, grind =] theorem assumptionA1_iff : E.AssumptionA1 ↔
    Measurable (Function.uncurry E.endowment) ∧
      ∀ ω, StrictlyPositive (∫ t, E.endowment t ω ∂E.μ) := Iff.rfl

/-- Standing assumption $({\bf A}_2)$: joint measurability in $(t, \omega)$ and continuity. -/
def AssumptionA2 : Prop :=
  (∀ x ∈ ConsumptionSet ℓ, Measurable (fun p : T × Ω ↦ E.utility p.1 p.2 x)) ∧
    ∀ t ω, ContinuousOn (E.utility t ω) (ConsumptionSet ℓ)
/-- Definitional formula for `AssumptionA2`. -/
theorem assumptionA2_def : E.AssumptionA2 =
    ((∀ x ∈ ConsumptionSet ℓ, Measurable (fun p : T × Ω ↦ E.utility p.1 p.2 x)) ∧
      ∀ t ω, ContinuousOn (E.utility t ω) (ConsumptionSet ℓ)) := rfl
/-- Logical characterization of `AssumptionA2`. -/
@[simp, grind =] theorem assumptionA2_iff : E.AssumptionA2 ↔
    (∀ x ∈ ConsumptionSet ℓ, Measurable (fun p : T × Ω ↦ E.utility p.1 p.2 x)) ∧
      ∀ t ω, ContinuousOn (E.utility t ω) (ConsumptionSet ℓ) := Iff.rfl

/-- Standing assumption $({\bf A}_3)$: strict monotonicity on $\mathbb{R}^\ell_+$. -/
def AssumptionA3 : Prop :=
  ∀ t ω, ∀ x ∈ ConsumptionSet ℓ, ∀ y : CommoditySpace ℓ, 0 < y →
    E.utility t ω x < E.utility t ω (x + y)
/-- Definitional formula for `AssumptionA3`. -/
theorem assumptionA3_def : E.AssumptionA3 = (∀ t ω, ∀ x ∈ ConsumptionSet ℓ,
    ∀ y : CommoditySpace ℓ, 0 < y → E.utility t ω x < E.utility t ω (x + y)) := rfl
/-- Logical characterization of `AssumptionA3`. -/
@[simp, grind =] theorem assumptionA3_iff : E.AssumptionA3 ↔ ∀ t ω, ∀ x ∈ ConsumptionSet ℓ,
    ∀ y : CommoditySpace ℓ, 0 < y → E.utility t ω x < E.utility t ω (x + y) := Iff.rfl

/-- Standing assumption $({\bf A}_4)$: concavity of $U(t, \omega, \cdot)$ on $\mathbb{R}^\ell_+$. -/
def AssumptionA4 : Prop := ∀ t ω, ConcaveOn ℝ (ConsumptionSet ℓ) (E.utility t ω)
/-- Definitional formula for `AssumptionA4`. -/
theorem assumptionA4_def : E.AssumptionA4 = ∀ t ω, ConcaveOn ℝ (ConsumptionSet ℓ) (E.utility t ω) :=
  rfl
/-- Logical characterization of `AssumptionA4`. -/
@[simp, grind =] theorem assumptionA4_iff :
    E.AssumptionA4 ↔ ∀ t ω, ConcaveOn ℝ (ConsumptionSet ℓ) (E.utility t ω) := Iff.rfl

end EconomyBasics

section AssumptionProps

variable {E : DifferentialInfoEconomy T Ω ℓ}

/-- Under $({\bf A}_1)$, $t \mapsto a(t, \omega)$ is $\Sigma$-measurable for all $\omega$. -/
theorem AssumptionA1.measurable_endowment_left (hA1 : E.AssumptionA1) (ω : Ω) :
    Measurable (fun t ↦ E.endowment t ω) := hA1.1.comp (measurable_id.prodMk measurable_const)

/-- Under $({\bf A}_1)$, $\omega \mapsto a(t, \omega)$ is $\mathscr{F}$-measurable for all $t$. -/
theorem AssumptionA1.measurable_endowment_right (hA1 : E.AssumptionA1) (t : T) :
    Measurable (fun ω ↦ E.endowment t ω) := hA1.1.comp (measurable_const.prodMk measurable_id)

/-- Under $({\bf A}_1)$ in positive commodity dimension, $\mu(T) > 0$. -/
theorem AssumptionA1.measure_univ_pos [NeZero ℓ] (hA1 : E.AssumptionA1) : 0 < E.μ Set.univ := by
  obtain ⟨ω⟩ := E.nonempty_state
  refine pos_iff_ne_zero.mpr fun hzero ↦ ?_
  have hpos : 0 < (∫ t, E.endowment t ω ∂E.μ) 0 := hA1.2 ω 0
  rw [Measure.measure_univ_eq_zero.mp hzero, integral_zero_measure] at hpos
  exact lt_irrefl 0 hpos

/-- Under $({\bf A}_2)$, $((t, \omega), x) \mapsto U(t, \omega, x)$ is jointly measurable. -/
theorem AssumptionA2.measurable_utility_prod (hA2 : E.AssumptionA2) :
    Measurable (fun q : (T × Ω) × ConsumptionSet ℓ ↦ E.utility q.1.1 q.1.2 q.2.1) := by
  have : Nonempty (ConsumptionSet ℓ) := ⟨⟨0, zero_mem_consumptionSet ℓ⟩⟩
  exact MeasureTheory.measurable_of_continuous_right_of_measurable_denseSeq
    (f := fun q : (T × Ω) × ConsumptionSet ℓ ↦ E.utility q.1.1 q.1.2 q.2.1)
    (TopologicalSpace.denseRange_denseSeq (ConsumptionSet ℓ))
    (fun p ↦ (hA2.2 p.1 p.2).domRestrict)
    (fun i ↦ hA2.1 _ (TopologicalSpace.denseSeq (ConsumptionSet ℓ) i).2)

/-- Under $({\bf A}_2)$, $(t, \omega, x) \mapsto U(t, \omega, x)$ is jointly measurable on
$T \times \Omega \times \mathbb{R}^\ell_+$. -/
theorem AssumptionA2.measurable_utility_uncurry (hA2 : E.AssumptionA2) :
    Measurable (fun q : T × Ω × ConsumptionSet ℓ ↦ E.utility q.1 q.2.1 q.2.2.1) :=
  hA2.measurable_utility_prod.comp
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))

/-- Under $({\bf A}_2)$, $(t, x) \mapsto U(t, \omega, x)$ is jointly measurable in $(t, x)$. -/
theorem AssumptionA2.measurable_utility_agent_prod (hA2 : E.AssumptionA2) (ω : Ω) :
    Measurable (fun q : T × ConsumptionSet ℓ ↦ E.utility q.1 ω q.2.1) :=
  hA2.measurable_utility_prod.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

/-- Under $({\bf A}_3)$, $x \in \mathbb{R}^\ell_+$ and $x < z$ imply strict utility increase. -/
theorem AssumptionA3.utility_lt_of_lt (hA3 : E.AssumptionA3) {t : T} {ω : Ω}
    {x z : CommoditySpace ℓ} (hx : x ∈ ConsumptionSet ℓ) (hxz : x < z) :
    E.utility t ω x < E.utility t ω z := by
  simpa only [add_sub_cancel] using hA3 t ω x hx (z - x) (sub_pos.mpr hxz)

/-- Under $({\bf A}_3)$, utility is weakly monotone with respect to $\le$ on $\mathbb{R}^\ell_+$. -/
theorem AssumptionA3.utility_le_of_le (hA3 : E.AssumptionA3) {t : T} {ω : Ω}
    {x z : CommoditySpace ℓ} (hx : x ∈ ConsumptionSet ℓ) (hxz : x ≤ z) :
    E.utility t ω x ≤ E.utility t ω z :=
  (lt_or_eq_of_le hxz).elim (fun hlt ↦ (hA3.utility_lt_of_lt hx hlt).le) fun heq ↦ heq ▸ le_rfl

end AssumptionProps

/-! ### Budget, Truncation Box, Upper Contour, Preferred, and Demand Correspondences -/

section BasicCorrespondences

variable (E : DifferentialInfoEconomy T Ω ℓ) (t : T) (ω : Ω) (p : CommoditySpace ℓ)

/-- Budget set $B(t, \omega, p) = \{x \in \mathbb{R}^\ell_+ \mid
\langle p, x \rangle \le \langle p, a(t, \omega) \rangle\}$. -/
def budgetSet : Set (CommoditySpace ℓ) :=
  {x ∈ ConsumptionSet ℓ | inner ℝ p x ≤ inner ℝ p (E.endowment t ω)}
/-- Definitional formula for `budgetSet`. -/
theorem budgetSet_def :
    E.budgetSet t ω p = {x ∈ ConsumptionSet ℓ | inner ℝ p x ≤ inner ℝ p (E.endowment t ω)} := rfl
/-- Characterization of membership in `budgetSet`. -/
@[simp, grind =] theorem mem_budgetSet_iff {x : CommoditySpace ℓ} :
    x ∈ E.budgetSet t ω p ↔
      x ∈ ConsumptionSet ℓ ∧ inner ℝ p x ≤ inner ℝ p (E.endowment t ω) := Iff.rfl

/-- Agent $t$'s initial endowment $a(t, \omega)$ belongs to `E.budgetSet t ω p`. -/
theorem endowment_mem_budgetSet : E.endowment t ω ∈ E.budgetSet t ω p :=
  ⟨E.endowment_mem t ω, le_rfl⟩

/-- `E.budgetSet t ω p` is nonempty for all $(t, \omega, p)$. -/
theorem budgetSet_nonempty : (E.budgetSet t ω p).Nonempty :=
  ⟨E.endowment t ω, E.endowment_mem_budgetSet t ω p⟩

/-- `E.budgetSet t ω p` is closed in `CommoditySpace ℓ`. -/
theorem isClosed_budgetSet : IsClosed (E.budgetSet t ω p) := by
  have hcont : Continuous (fun x : CommoditySpace ℓ ↦ inner ℝ p x) :=
    continuous_const.inner continuous_id'
  exact (isClosed_consumptionSet ℓ).inter (isClosed_le hcont continuous_const)

/-- `E.budgetSet t ω p` is convex in `CommoditySpace ℓ`. -/
theorem convex_budgetSet : Convex ℝ (E.budgetSet t ω p) := by
  rintro x ⟨hx0, hxp⟩ y ⟨hy0, hyp⟩ a b ha hb hab
  refine ⟨convex_consumptionSet ℓ hx0 hy0 ha hb hab, ?_⟩
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc
    a * inner ℝ p x + b * inner ℝ p y
      ≤ a * inner ℝ p (E.endowment t ω) + b * inner ℝ p (E.endowment t ω) :=
        add_le_add (mul_le_mul_of_nonneg_left hxp ha) (mul_le_mul_of_nonneg_left hyp hb)
    _ = inner ℝ p (E.endowment t ω) := by rw [← add_mul, hab, one_mul]

/-- Upper contour correspondence $C(t, \omega, p) = \{y \in \mathbb{R}^\ell_+ \mid
\forall x \in B(t, \omega, p),\; U(t, \omega, x) \le U(t, \omega, y)\}$. -/
def upperContourBudgetSet : Set (CommoditySpace ℓ) :=
  {y ∈ ConsumptionSet ℓ | ∀ x ∈ E.budgetSet t ω p, E.utility t ω x ≤ E.utility t ω y}
/-- Definitional formula for `upperContourBudgetSet`. -/
theorem upperContourBudgetSet_def : E.upperContourBudgetSet t ω p =
    {y ∈ ConsumptionSet ℓ | ∀ x ∈ E.budgetSet t ω p, E.utility t ω x ≤ E.utility t ω y} := rfl
/-- Characterization of membership in `upperContourBudgetSet`. -/
@[simp, grind =] theorem mem_upperContourBudgetSet_iff {y : CommoditySpace ℓ} :
    y ∈ E.upperContourBudgetSet t ω p ↔
      y ∈ ConsumptionSet ℓ ∧ ∀ x ∈ E.budgetSet t ω p, E.utility t ω x ≤ E.utility t ω y := Iff.rfl

/-- Individual Walrasian demand correspondence $B(t, \omega, p) \cap C(t, \omega, p)$. -/
def demandSet : Set (CommoditySpace ℓ) := E.budgetSet t ω p ∩ E.upperContourBudgetSet t ω p
/-- Definitional formula for `demandSet`. -/
theorem demandSet_def : E.demandSet t ω p = E.budgetSet t ω p ∩ E.upperContourBudgetSet t ω p := rfl
/-- Characterization of membership in `demandSet`. -/
@[simp, grind =] theorem mem_demandSet_iff {y : CommoditySpace ℓ} :
    y ∈ E.demandSet t ω p ↔ y ∈ E.budgetSet t ω p ∧ y ∈ E.upperContourBudgetSet t ω p := Iff.rfl

end BasicCorrespondences

/-- For $p \in \mathbb{R}^\ell_+$, the zero bundle belongs to `E.budgetSet t ω p`. -/
theorem zero_mem_budgetSet (E : DifferentialInfoEconomy T Ω ℓ) (t : T) (ω : Ω)
    {p : CommoditySpace ℓ} (hp : p ∈ ConsumptionSet ℓ) :
    (0 : CommoditySpace ℓ) ∈ E.budgetSet t ω p := by
  refine ⟨zero_mem_consumptionSet ℓ, ?_⟩
  rw [inner_zero_right, inner_commoditySpace_eq_sum]
  exact Finset.sum_nonneg fun h _ ↦ mul_nonneg (hp h) (E.endowment_nonneg t ω h)

/-- Under $({\bf A}_2)$, the upper contour set $C(t, \omega, p)$ is closed in `CommoditySpace ℓ`. -/
theorem isClosed_upperContourBudgetSet (E : DifferentialInfoEconomy T Ω ℓ) (hA2 : E.AssumptionA2)
    (t : T) (ω : Ω) (p : CommoditySpace ℓ) : IsClosed (E.upperContourBudgetSet t ω p) := by
  have heq : E.upperContourBudgetSet t ω p = ConsumptionSet ℓ ∩
      ⋂ x ∈ E.budgetSet t ω p,
        ConsumptionSet ℓ ∩ (E.utility t ω) ⁻¹' Set.Ici (E.utility t ω x) := by
    ext y
    simp only [mem_upperContourBudgetSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Ici]
    exact ⟨fun ⟨hy, hall⟩ ↦ ⟨hy, fun x hx ↦ ⟨hy, hall x hx⟩⟩,
      fun ⟨hy, hall⟩ ↦ ⟨hy, fun x hx ↦ (hall x hx).2⟩⟩
  exact heq ▸ (isClosed_consumptionSet ℓ).inter <| isClosed_biInter fun x _ ↦
    (hA2.2 t ω).preimage_isClosed_of_isClosed (isClosed_consumptionSet ℓ) isClosed_Ici

/-- Under $({\bf A}_4)$, the upper contour set $C(t, \omega, p)$ is convex. -/
theorem convex_upperContourBudgetSet (E : DifferentialInfoEconomy T Ω ℓ) (hA4 : E.AssumptionA4)
    (t : T) (ω : Ω) (p : CommoditySpace ℓ) : Convex ℝ (E.upperContourBudgetSet t ω p) := by
  rintro y₁ ⟨hy₁0, hy₁⟩ y₂ ⟨hy₂0, hy₂⟩ a b ha hb hab
  refine ⟨convex_consumptionSet ℓ hy₁0 hy₂0 ha hb hab, fun x hx ↦ ?_⟩
  calc
    E.utility t ω x = a * E.utility t ω x + b * E.utility t ω x := by rw [← add_mul, hab, one_mul]
    _ ≤ a * E.utility t ω y₁ + b * E.utility t ω y₂ :=
      add_le_add (mul_le_mul_of_nonneg_left (hy₁ x hx) ha)
        (mul_le_mul_of_nonneg_left (hy₂ x hx) hb)
    _ ≤ E.utility t ω (a • y₁ + b • y₂) := (hA4 t ω).2 hy₁0 hy₂0 ha hb hab

/-- Under $({\bf A}_4)$, the demand set $B(t, \omega, p) \cap C(t, \omega, p)$ is convex. -/
theorem convex_demandSet (E : DifferentialInfoEconomy T Ω ℓ) (hA4 : E.AssumptionA4)
    (t : T) (ω : Ω) (p : CommoditySpace ℓ) : Convex ℝ (E.demandSet t ω p) :=
  (E.convex_budgetSet t ω p).inter (E.convex_upperContourBudgetSet hA4 t ω p)

section TruncationAndPreferred

variable [NeZero ℓ] (E : DifferentialInfoEconomy T Ω ℓ)

section PointwiseDefs

variable (t : T) (ω : Ω) (p : CommoditySpace ℓ)

/-- Scalar truncation bound $\gamma(t, \omega, p) = \delta(p)^{-1} \sum_{h=1}^\ell a^h(t, \omega)$.
-/
noncomputable def endowmentBoundScalar : ℝ := (minPrice p)⁻¹ * ∑ h : Fin ℓ, E.endowment t ω h
/-- Definitional formula for `endowmentBoundScalar`. -/
theorem endowmentBoundScalar_def :
    E.endowmentBoundScalar t ω p = (minPrice p)⁻¹ * ∑ h : Fin ℓ, E.endowment t ω h := rfl

/-- Constant-coordinate truncation vector $b(t, \omega, p) \in \mathbb{R}^\ell$. -/
noncomputable def endowmentBoundVec : CommoditySpace ℓ :=
  WithLp.toLp 2 (fun _ : Fin ℓ ↦ E.endowmentBoundScalar t ω p)
/-- Definitional formula for `endowmentBoundVec`. -/
theorem endowmentBoundVec_def :
    E.endowmentBoundVec t ω p = WithLp.toLp 2 (fun _ : Fin ℓ ↦ E.endowmentBoundScalar t ω p) := rfl
/-- Coordinate evaluation of `endowmentBoundVec`. -/
@[simp, grind =] theorem endowmentBoundVec_apply (h : Fin ℓ) :
    E.endowmentBoundVec t ω p h = E.endowmentBoundScalar t ω p := rfl

/-- Compact truncation box $X(t, \omega, p) = \{x \in \mathbb{R}^\ell_+ \mid x \le b\}$. -/
def truncationBox : Set (CommoditySpace ℓ) :=
  {x ∈ ConsumptionSet ℓ | x ≤ E.endowmentBoundVec t ω p}
/-- Definitional formula for `truncationBox`. -/
theorem truncationBox_def :
    E.truncationBox t ω p = {x ∈ ConsumptionSet ℓ | x ≤ E.endowmentBoundVec t ω p} := rfl
/-- Identification of `truncationBox` with $[0, b(t, \omega, p)]$. -/
theorem truncationBox_eq_Icc : E.truncationBox t ω p = Set.Icc 0 (E.endowmentBoundVec t ω p) := rfl
/-- Characterization of membership in `truncationBox`. -/
@[simp, grind =] theorem mem_truncationBox_iff {x : CommoditySpace ℓ} :
    x ∈ E.truncationBox t ω p ↔ x ∈ ConsumptionSet ℓ ∧ x ≤ E.endowmentBoundVec t ω p := Iff.rfl

/-- The truncation box $X(t, \omega, p)$ is compact in `CommoditySpace ℓ`. -/
theorem isCompact_truncationBox : IsCompact (E.truncationBox t ω p) := by
  have heq : E.truncationBox t ω p = WithLp.toLp 2 ''
      Set.pi Set.univ (fun _ : Fin ℓ ↦ Set.Icc 0 (E.endowmentBoundScalar t ω p)) := by
    ext x; exact ⟨fun ⟨hx0, hxb⟩ ↦ ⟨x.ofLp, fun h _ ↦ ⟨hx0 h, hxb h⟩, rfl⟩,
      fun ⟨_, hy, hx⟩ ↦ hx ▸ ⟨fun h ↦ (hy h trivial).1, fun h ↦ (hy h trivial).2⟩⟩
  exact heq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- The truncation box $X(t, \omega, p)$ is convex in `CommoditySpace ℓ`. -/
theorem convex_truncationBox : Convex ℝ (E.truncationBox t ω p) := by
  rintro x ⟨hx0, hxb⟩ y ⟨hy0, hyb⟩ a b ha hb hab
  refine ⟨convex_consumptionSet ℓ hx0 hy0 ha hb hab, fun h ↦ ?_⟩
  change a * x h + b * y h ≤ E.endowmentBoundScalar t ω p
  calc
    a * x h + b * y h ≤ a * E.endowmentBoundScalar t ω p + b * E.endowmentBoundScalar t ω p :=
      add_le_add (mul_le_mul_of_nonneg_left (hxb h) ha) (mul_le_mul_of_nonneg_left (hyb h) hb)
    _ = E.endowmentBoundScalar t ω p := by rw [← add_mul, hab, one_mul]

/-- Truncated preferred correspondence $C^X(t, \omega, p) = C \cap X$. -/
def preferredSet : Set (CommoditySpace ℓ) := E.upperContourBudgetSet t ω p ∩ E.truncationBox t ω p
/-- Definitional formula for `preferredSet`. -/
theorem preferredSet_def :
    E.preferredSet t ω p = E.upperContourBudgetSet t ω p ∩ E.truncationBox t ω p := rfl
/-- Characterization of membership in `preferredSet`. -/
@[simp, grind =] theorem mem_preferredSet_iff {y : CommoditySpace ℓ} :
    y ∈ E.preferredSet t ω p ↔ y ∈ E.upperContourBudgetSet t ω p ∧ y ∈ E.truncationBox t ω p :=
  Iff.rfl

end PointwiseDefs

section AgentStateFixed

variable (t : T) (ω : Ω)

/-- Nonnegativity of `endowmentBoundScalar` for $p \in \mathbb{R}^\ell_+$. -/
theorem endowmentBoundScalar_nonneg {p : CommoditySpace ℓ} (hp : p ∈ ConsumptionSet ℓ) :
    0 ≤ E.endowmentBoundScalar t ω p :=
  mul_nonneg (inv_nonneg.mpr (minPrice_nonneg hp))
    (Finset.sum_nonneg fun h _ ↦ E.endowment_nonneg t ω h)

/-- Continuity of $p \mapsto \gamma(t, \omega, p)$ on the open price simplex $\Delta$. -/
theorem continuousOn_endowmentBoundScalar :
    ContinuousOn (E.endowmentBoundScalar t ω) (PriceSimplex ℓ) :=
  (continuous_minPrice.continuousOn.inv₀ fun _ hp ↦ (minPrice_pos hp).ne').mul continuousOn_const

/-- For $p \in \mathbb{R}^\ell_+$, `endowmentBoundVec` belongs to `ConsumptionSet ℓ`. -/
theorem endowmentBoundVec_mem_consumptionSet {p : CommoditySpace ℓ} (hp : p ∈ ConsumptionSet ℓ) :
    E.endowmentBoundVec t ω p ∈ ConsumptionSet ℓ := fun _ ↦ E.endowmentBoundScalar_nonneg t ω hp

/-- For $p \in \Delta$, $b(t, \omega, p) \in X(t, \omega, p)$. -/
theorem endowmentBoundVec_mem_truncationBox {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    E.endowmentBoundVec t ω p ∈ E.truncationBox t ω p :=
  ⟨E.endowmentBoundVec_mem_consumptionSet t ω hp.1, le_rfl⟩

/-- For $p \in \Delta$, $X(t, \omega, p)$ is nonempty. -/
theorem truncationBox_nonempty {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    (E.truncationBox t ω p).Nonempty :=
  ⟨E.endowmentBoundVec t ω p, E.endowmentBoundVec_mem_truncationBox t ω hp⟩

/-- For $p \in \Delta$, $B(t, \omega, p) \subseteq X(t, \omega, p)$. -/
theorem budgetSet_subset_truncationBox {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    E.budgetSet t ω p ⊆ E.truncationBox t ω p := by
  rintro x ⟨hx0, hxp⟩
  refine ⟨hx0, fun h ↦ ?_⟩
  change x h ≤ E.endowmentBoundVec t ω p h
  rw [endowmentBoundVec_apply, endowmentBoundScalar, inv_mul_eq_div, le_div_iff₀' (minPrice_pos hp)]
  calc
    minPrice p * x h ≤ p h * x h := mul_le_mul_of_nonneg_right (minPrice_le p h) (hx0 h)
    _ ≤ ∑ i : Fin ℓ, p i * x i :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg (hp.1 i) (hx0 i)) (Finset.mem_univ h)
    _ = inner ℝ p x := (inner_commoditySpace_eq_sum p x).symm
    _ ≤ inner ℝ p (E.endowment t ω) := hxp
    _ = ∑ i : Fin ℓ, p i * E.endowment t ω i := inner_commoditySpace_eq_sum p _
    _ ≤ ∑ i : Fin ℓ, E.endowment t ω i := Finset.sum_le_sum fun i _ ↦ by
      simpa using mul_le_mul_of_nonneg_right (coord_le_one_of_mem_priceSimplex hp i)
        (E.endowment_nonneg t ω i)

/-- For $p \in \Delta$, the budget set $B(t, \omega, p)$ is compact in `CommoditySpace ℓ`. -/
theorem isCompact_budgetSet {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    IsCompact (E.budgetSet t ω p) :=
  (E.isCompact_truncationBox t ω p).of_isClosed_subset (E.isClosed_budgetSet t ω p)
    (E.budgetSet_subset_truncationBox t ω hp)

private lemma exists_mem_truncationBox_dist_le {p q : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ)
    {x : CommoditySpace ℓ} (hx : x ∈ E.truncationBox t ω q) :
    ∃ y ∈ E.truncationBox t ω p,
      dist x y ≤ Real.sqrt ℓ * |E.endowmentBoundScalar t ω q - E.endowmentBoundScalar t ω p| := by
  let γp := E.endowmentBoundScalar t ω p
  let γq := E.endowmentBoundScalar t ω q
  let y : CommoditySpace ℓ := WithLp.toLp 2 (fun h : Fin ℓ ↦ min (x h) γp)
  refine ⟨y, ⟨fun h ↦ le_min (hx.1 h) (E.endowmentBoundScalar_nonneg t ω hp.1),
    fun _ ↦ min_le_right _ _⟩, ?_⟩
  have hcoord : ∀ h : Fin ℓ, dist (x h) (y h) ≤ |γq - γp| := fun h ↦ by
    change |x h - min (x h) γp| ≤ |γq - γp|
    rcases le_total (x h) γp with hle | hge
    · rw [min_eq_left hle, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_right hge, abs_of_nonneg (sub_nonneg.mpr hge)]
      exact (sub_le_sub_right (hx.2 h) γp).trans (le_abs_self _)
  have hsq : dist x y ^ 2 ≤ (Real.sqrt ℓ * |γq - γp|) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)]
    calc
      ∑ h : Fin ℓ, dist (x h) (y h) ^ 2 ≤ ∑ _h : Fin ℓ, |γq - γp| ^ 2 :=
        Finset.sum_le_sum fun h _ ↦
          sq_le_sq.mpr (by simpa [abs_of_nonneg dist_nonneg] using hcoord h)
      _ = (ℓ : ℝ) * |γq - γp| ^ 2 := by simp
  exact le_of_sq_le_sq hsq (by positivity)

/-- Lipschitz Hausdorff estimate between $X(t, \omega, q)$ and $X(t, \omega, p)$ on $\Delta$. -/
theorem hausdorffDist_truncationBox_le {p q : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ)
    (hq : q ∈ PriceSimplex ℓ) :
    Metric.hausdorffDist (E.truncationBox t ω q) (E.truncationBox t ω p) ≤
      Real.sqrt ℓ * |E.endowmentBoundScalar t ω q - E.endowmentBoundScalar t ω p| := by
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity)
    (fun x hx ↦ exists_mem_truncationBox_dist_le E t ω hp hx) fun y hy ↦ ?_
  obtain ⟨x, hx, hdist⟩ := exists_mem_truncationBox_dist_le E t ω hq hy
  exact ⟨x, hx, by rwa [abs_sub_comm] at hdist⟩

/-- Hausdorff continuity of the truncation box correspondence $X(t, \omega, \cdot)$ on $\Delta$. -/
theorem tendsto_hausdorffDist_truncationBox {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    Tendsto (fun q ↦ Metric.hausdorffDist (E.truncationBox t ω q) (E.truncationBox t ω p))
      (𝓝[PriceSimplex ℓ] p) (𝓝 0) := by
  have hcont : Tendsto (fun q ↦
      Real.sqrt ℓ * |E.endowmentBoundScalar t ω q - E.endowmentBoundScalar t ω p|)
      (𝓝[PriceSimplex ℓ] p) (𝓝 0) := by
    have hγ := ((E.continuousOn_endowmentBoundScalar t ω p hp).sub
      (continuousWithinAt_const (b := E.endowmentBoundScalar t ω p))).abs.const_mul (Real.sqrt ℓ)
    simpa using hγ.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcont
    (Eventually.of_forall fun _ ↦ Metric.hausdorffDist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact E.hausdorffDist_truncationBox_le t ω hp hq

/-- Bundled map $p \mapsto X(t, \omega, p)$ into `TopologicalSpace.NonemptyCompacts`. -/
noncomputable def truncationBoxCompacts (p : PriceSimplex ℓ) :
    TopologicalSpace.NonemptyCompacts (CommoditySpace ℓ) where
  carrier := E.truncationBox t ω p
  isCompact' := by exact E.isCompact_truncationBox t ω p
  nonempty' := by exact E.truncationBox_nonempty t ω p.2
/-- Definitional carrier formula for `truncationBoxCompacts`. -/
@[simp, grind =] theorem coe_truncationBoxCompacts (p : PriceSimplex ℓ) :
    (E.truncationBoxCompacts t ω p : Set (CommoditySpace ℓ)) = E.truncationBox t ω p := rfl

/-- Continuity of $p \mapsto X(t, \omega, p)$ into `TopologicalSpace.NonemptyCompacts`. -/
theorem continuous_truncationBoxCompacts : Continuous (E.truncationBoxCompacts t ω) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h := E.tendsto_hausdorffDist_truncationBox t ω p.2
  rw [nhdsWithin_eq_map_subtype_coe] at h
  exact tendsto_map'_iff.mp h

/-- For $p \in \Delta$, $B \cap C = B \cap C^X$. -/
theorem budgetSet_inter_upperContourBudgetSet_eq {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    E.budgetSet t ω p ∩ E.upperContourBudgetSet t ω p =
      E.budgetSet t ω p ∩ E.preferredSet t ω p := by
  ext x; simp only [Set.mem_inter_iff, mem_preferredSet_iff]
  exact ⟨fun ⟨hB, hC⟩ ↦ ⟨hB, hC, E.budgetSet_subset_truncationBox t ω hp hB⟩,
    fun ⟨hB, hC, _⟩ ↦ ⟨hB, hC⟩⟩

/-- Reformulation of `demandSet` via `preferredSet` for $p \in \Delta$. -/
theorem demandSet_eq_budgetSet_inter_preferredSet {p : CommoditySpace ℓ}
    (hp : p ∈ PriceSimplex ℓ) :
    E.demandSet t ω p = E.budgetSet t ω p ∩ E.preferredSet t ω p :=
  E.budgetSet_inter_upperContourBudgetSet_eq t ω hp

end AgentStateFixed

/-- Under $({\bf A}_2)$, the preferred set $C^X(t, \omega, p)$ is compact in `CommoditySpace ℓ`. -/
theorem isCompact_preferredSet (hA2 : E.AssumptionA2) (t : T) (ω : Ω) (p : CommoditySpace ℓ) :
    IsCompact (E.preferredSet t ω p) :=
  (E.isCompact_truncationBox t ω p).inter_left (E.isClosed_upperContourBudgetSet hA2 t ω p)

/-- Under $({\bf A}_2)$ and $p \in \Delta$, $B(t, \omega, p) \cap C(t, \omega, p)$ is compact. -/
theorem isCompact_demandSet (hA2 : E.AssumptionA2) (t : T) (ω : Ω) {p : CommoditySpace ℓ}
    (hp : p ∈ PriceSimplex ℓ) : IsCompact (E.demandSet t ω p) :=
  (E.isCompact_budgetSet t ω hp).inter_right (E.isClosed_upperContourBudgetSet hA2 t ω p)

/-- Under $({\bf A}_2)$ and $p \in \Delta$, $B(t, \omega, p) \cap C(t, \omega, p)$ is nonempty. -/
theorem demandSet_nonempty (hA2 : E.AssumptionA2) (t : T) (ω : Ω) {p : CommoditySpace ℓ}
    (hp : p ∈ PriceSimplex ℓ) : (E.demandSet t ω p).Nonempty := by
  obtain ⟨y, hyB, hmax⟩ := (E.isCompact_budgetSet t ω hp).exists_isMaxOn
    (E.budgetSet_nonempty t ω p) ((hA2.2 t ω).mono fun _ hx ↦ hx.1)
  exact ⟨y, hyB, hyB.1, fun x hx ↦ hmax hx⟩

/-- Under $({\bf A}_2)$ and $p \in \Delta$, the preferred set $C^X(t, \omega, p)$ is nonempty. -/
theorem preferredSet_nonempty (hA2 : E.AssumptionA2) (t : T) (ω : Ω) {p : CommoditySpace ℓ}
    (hp : p ∈ PriceSimplex ℓ) : (E.preferredSet t ω p).Nonempty := by
  obtain ⟨y, hy⟩ := E.demandSet_nonempty hA2 t ω hp
  exact ⟨y, ((E.demandSet_eq_budgetSet_inter_preferredSet t ω hp).subset hy).2⟩

/-- Under $({\bf A}_3)$ and $p \in \Delta$, $b(t, \omega, p) \in C^X(t, \omega, p)$. -/
theorem endowmentBoundVec_mem_preferredSet (hA3 : E.AssumptionA3) (t : T) (ω : Ω)
    {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    E.endowmentBoundVec t ω p ∈ E.preferredSet t ω p :=
  ⟨⟨E.endowmentBoundVec_mem_consumptionSet t ω hp.1,
    fun _ hx ↦ hA3.utility_le_of_le hx.1 (E.budgetSet_subset_truncationBox t ω hp hx).2⟩,
    E.endowmentBoundVec_mem_truncationBox t ω hp⟩

/-- Under $({\bf A}_4)$, the preferred set $C^X(t, \omega, p)$ is convex. -/
theorem convex_preferredSet (hA4 : E.AssumptionA4) (t : T) (ω : Ω) (p : CommoditySpace ℓ) :
    Convex ℝ (E.preferredSet t ω p) :=
  (E.convex_upperContourBudgetSet hA4 t ω p).inter (E.convex_truncationBox t ω p)

/-- Under $({\bf A}_3)$, every $x \in C(t, \omega, p)$ at $p \in \Delta$ satisfies
$\langle p, a(t, \omega) \rangle \le \langle p, x \rangle$. -/
theorem inner_endowment_le_of_mem_upperContourBudgetSet (hA3 : E.AssumptionA3) (t : T) (ω : Ω)
    {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) {x : CommoditySpace ℓ}
    (hx : x ∈ E.upperContourBudgetSet t ω p) : inner ℝ p (E.endowment t ω) ≤ inner ℝ p x := by
  by_contra! hlt
  let ε : ℝ := inner ℝ p (E.endowment t ω) - inner ℝ p x
  have hε : 0 < ε := sub_pos.mpr hlt
  let y : CommoditySpace ℓ := WithLp.toLp 2 (fun _ : Fin ℓ ↦ ε / 2)
  have hy_pos : 0 < y := by
    refine pos_iff_mem_consumptionSet_and_ne_zero.mpr ⟨fun _ ↦ (half_pos hε).le, fun hy0 ↦ ?_⟩
    have h0 : y 0 = 0 := by simp [hy0]
    change ε / 2 = 0 at h0; linarith
  have hpy : inner ℝ p y = ε / 2 := by
    rw [inner_commoditySpace_eq_sum, ← Finset.sum_mul, hp.2.2, one_mul]
  have hxyB : x + y ∈ E.budgetSet t ω p := by
    refine ⟨add_mem_consumptionSet hx.1 (pos_iff_mem_consumptionSet_and_ne_zero.mp hy_pos).1, ?_⟩
    rw [inner_add_right, hpy]; linarith
  exact absurd (hA3 t ω x hx.1 y hy_pos) (not_lt.mpr (hx.2 (x + y) hxyB))

/-- Under $({\bf A}_3)$, every $x \in C^X(t, \omega, p)$ at $p \in \Delta$ satisfies
$\langle p, a(t, \omega) \rangle \le \langle p, x \rangle$. -/
theorem inner_endowment_le_of_mem_preferredSet (hA3 : E.AssumptionA3) (t : T) (ω : Ω)
    {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) {x : CommoditySpace ℓ}
    (hx : x ∈ E.preferredSet t ω p) : inner ℝ p (E.endowment t ω) ≤ inner ℝ p x :=
  E.inner_endowment_le_of_mem_upperContourBudgetSet hA3 t ω hp hx.1

/-- Individual budget exhaustion: under $({\bf A}_3)$, every $x \in B \cap C$ at $p \in \Delta$
satisfies $\langle p, x \rangle = \langle p, a(t, \omega) \rangle$. -/
theorem inner_eq_of_mem_demandSet (hA3 : E.AssumptionA3) (t : T) (ω : Ω)
    {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) {x : CommoditySpace ℓ}
    (hx : x ∈ E.demandSet t ω p) : inner ℝ p x = inner ℝ p (E.endowment t ω) :=
  le_antisymm hx.1.2 (E.inner_endowment_le_of_mem_upperContourBudgetSet hA3 t ω hp hx.2)

end TruncationAndPreferred

/-- Walrasian equilibrium of the deterministic economy $\mathscr{E}(\omega)$ in state $\omega$. -/
def IsDeterministicWalrasianEquilibrium (E : DifferentialInfoEconomy T Ω ℓ) (ω : Ω)
    (g : T → CommoditySpace ℓ) (p : CommoditySpace ℓ) : Prop :=
  p ∈ PriceSimplex ℓ ∧ (∀ t, g t ∈ ConsumptionSet ℓ) ∧ Integrable g E.μ ∧
    (∫ t, g t ∂E.μ) = (∫ t, E.endowment t ω ∂E.μ) ∧ ∀ᵐ t ∂E.μ, g t ∈ E.demandSet t ω p
/-- Definitional formula for `IsDeterministicWalrasianEquilibrium`. -/
theorem isDeterministicWalrasianEquilibrium_def (E : DifferentialInfoEconomy T Ω ℓ) (ω : Ω)
    (g : T → CommoditySpace ℓ) (p : CommoditySpace ℓ) :
    E.IsDeterministicWalrasianEquilibrium ω g p =
      (p ∈ PriceSimplex ℓ ∧ (∀ t, g t ∈ ConsumptionSet ℓ) ∧ Integrable g E.μ ∧
        (∫ t, g t ∂E.μ) = (∫ t, E.endowment t ω ∂E.μ) ∧ ∀ᵐ t ∂E.μ, g t ∈ E.demandSet t ω p) := rfl
/-- Logical characterization of `IsDeterministicWalrasianEquilibrium`. -/
@[simp, grind =] theorem isDeterministicWalrasianEquilibrium_iff
    (E : DifferentialInfoEconomy T Ω ℓ) (ω : Ω) {g : T → CommoditySpace ℓ} {p : CommoditySpace ℓ} :
    E.IsDeterministicWalrasianEquilibrium ω g p ↔ p ∈ PriceSimplex ℓ ∧
      (∀ t, g t ∈ ConsumptionSet ℓ) ∧ Integrable g E.μ ∧
      (∫ t, g t ∂E.μ) = (∫ t, E.endowment t ω ∂E.μ) ∧ ∀ᵐ t ∂E.μ, g t ∈ E.demandSet t ω p := Iff.rfl

end DifferentialInfoEconomy

export DifferentialInfoEconomy (budgetSet budgetSet_def mem_budgetSet_iff zero_mem_budgetSet
  endowment_mem_budgetSet budgetSet_nonempty isClosed_budgetSet convex_budgetSet
  endowmentBoundScalar endowmentBoundScalar_def endowmentBoundScalar_nonneg
  continuousOn_endowmentBoundScalar endowmentBoundVec endowmentBoundVec_def endowmentBoundVec_apply
  endowmentBoundVec_mem_consumptionSet truncationBox truncationBox_def truncationBox_eq_Icc
  mem_truncationBox_iff endowmentBoundVec_mem_truncationBox truncationBox_nonempty
  budgetSet_subset_truncationBox isCompact_truncationBox convex_truncationBox isCompact_budgetSet
  hausdorffDist_truncationBox_le tendsto_hausdorffDist_truncationBox truncationBoxCompacts
  coe_truncationBoxCompacts continuous_truncationBoxCompacts upperContourBudgetSet
  upperContourBudgetSet_def mem_upperContourBudgetSet_iff preferredSet preferredSet_def
  mem_preferredSet_iff demandSet demandSet_def mem_demandSet_iff
  budgetSet_inter_upperContourBudgetSet_eq demandSet_eq_budgetSet_inter_preferredSet
  isClosed_upperContourBudgetSet isCompact_preferredSet isCompact_demandSet demandSet_nonempty
  preferredSet_nonempty endowmentBoundVec_mem_preferredSet convex_upperContourBudgetSet
  convex_preferredSet convex_demandSet inner_endowment_le_of_mem_upperContourBudgetSet
  inner_endowment_le_of_mem_preferredSet inner_eq_of_mem_demandSet
  IsDeterministicWalrasianEquilibrium isDeterministicWalrasianEquilibrium_def
  isDeterministicWalrasianEquilibrium_iff)

end Papers.arxiv_1211_0047

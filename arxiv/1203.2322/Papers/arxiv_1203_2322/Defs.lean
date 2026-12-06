module

/-
Source paper attribution (adapted work):
Title: Cauchy's residue theorem for a class of real valued functions
Authors: Branko Sarić
Source: https://arxiv.org/abs/1203.2322 (arXiv:1203.2322v1, 2012-03-11;
  Czechoslovak Mathematical Journal, 2010, Vol. 60, No. 4, pp. 1043–1048,
  DOI: 10.1007/s10587-010-0068-5)
Copyright © 2012 Branko Sarić.
License: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
  https://creativecommons.org/licenses/by/3.0/
  (legal code: https://creativecommons.org/licenses/by/3.0/legalcode).
Disclaimer of warranties: Provided as-is without warranties of any kind
  (see CC BY 3.0 Section 5).
Modifications: This Lean 4 formalization is an AI-generated adapted work
  derived from the source preprint.
Non-endorsement: The original author does not endorse this adaptation.
-/

public import TauCeti.Analysis.BoxIntegral.Oriented.Basic

/-!
# Definitions for the Total Kurzweil–Henstock Integral and Residual Functions

Formalizes the foundational definitions from Sections 1–3 of Branko Sarić,
*Cauchy's residue theorem for a class of real valued functions* (`arXiv:1203.2322v1`), built
directly on `BoxIntegral` and `TauCeti.BoxIntegral`.

## Main declarations

- `Papers.arxiv_1203_2322.extFun`, `Papers.arxiv_1203_2322.extDeriv`: zero-extensions
  $F_{ex}$ and $D_{ex} F$ to an exceptional set $E \subseteq [a, b]$ (Section 1, Eq. (1.1),
  `main.tex:98-113`).
- `Papers.arxiv_1203_2322.assocIntervalFun`,
  `Papers.arxiv_1203_2322.assocIntervalBoxAdditive`, `Papers.arxiv_1203_2322.riemannSum`,
  `Papers.arxiv_1203_2322.intervalSum`, `Papers.arxiv_1203_2322.restrictTags`:
  associated interval functions, Riemann sums $\Xi_f(P[a, b])$, interval sums
  $\Sigma_\Phi(P[a, b])$, and tag restrictions $P[a, b]|_S$ (Section 2 & Section 3, Eq. (3.1),
  `main.tex:115-166`).
- `Papers.arxiv_1203_2322.hasHenstockIntervalIntegral_iff_riemannSum`: equivalence between
  `TauCeti.BoxIntegral.HasHenstockIntervalIntegral` and the $\varepsilon$-$\delta$ Riemann-sum
  characterization in Section 2 (`main.tex:149-156`).
- `Papers.arxiv_1203_2322.HasTotalKHIntegralWith`,
  `Papers.arxiv_1203_2322.HasTotalKHIntegral`: total Kurzweil–Henstock integrability with
  explicit interval function $\Phi$ and literal existential witness (Section 3, Definition 1,
  `main.tex:170-186`).
- `Papers.arxiv_1203_2322.IsBasicallySummable`,
  `Papers.arxiv_1203_2322.IsBasicallySummableG`: basic summability
  ($\mathrm{BS}_{\delta_\varepsilon}$ and $\mathrm{BSG}_{\delta_\varepsilon}$) of an interval
  function on $E$ (Section 3, Definition 2, `main.tex:188-202`).
- `Papers.arxiv_1203_2322.IsResidualFunction`, `Papers.arxiv_1203_2322.IsStraddlingBox`,
  `Papers.arxiv_1203_2322.IsStraddlingResidualFunction`: literal residual function
  (Section 3, Definition 3, `main.tex:333-341`) and the straddling-interval repair for interior
  discontinuities.
- `Papers.arxiv_1203_2322.IsBSResidual`, `Papers.arxiv_1203_2322.IsBSGResidual`,
  `Papers.arxiv_1203_2322.IsStraddlingBSResidual`: $\mathrm{BS}$/$\mathrm{BSG}$ residual sums
  $\sum_{x \in E} \mathcal{R}(x) = \mathfrak{R}$ (Section 3, Definition 4, `main.tex:343-353`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1203.2322v1`):
- Section 1, Eq. (1.1) (`main.tex:98-113`): `extFun`, `extDeriv`.
- Section 2 (`main.tex:115-156`) and Section 3, Eq. (3.1) (`main.tex:161-166`):
  `assocIntervalFun`, `riemannSum`, `intervalSum`, `restrictTags`,
  `hasHenstockIntervalIntegral_iff_riemannSum`.
- Section 3, Definition 1 (`main.tex:170-186`): `HasTotalKHIntegralWith`, `HasTotalKHIntegral`.
- Section 3, Definition 2 (`main.tex:188-202`): `IsBasicallySummable`, `IsBasicallySummableG`.
- Section 3, Definition 3 (`main.tex:333-341`): `IsResidualFunction`,
  `IsStraddlingResidualFunction`.
- Section 3, Definition 4 (`main.tex:343-353`): `IsBSResidual`, `IsBSGResidual`,
  `IsStraddlingBSResidual`.
-/

public section

noncomputable section

open Set Filter Metric Finset
open scoped Topology NNReal BoxIntegral

namespace Papers.arxiv_1203_2322

open BoxIntegral TauCeti.BoxIntegral

/-! ### Zero-extensions to the exceptional set (Eq. (1.1), `main.tex:98-113`) -/

/-- Zero-extension $F_{ex}$ of a function $F : \mathbb{R} \to \mathbb{R}$ across an
exceptional set $E$, returning `0` on $E$ and `F x` off $E$ (Section 1, Eq. (1.1),
`main.tex:98-105`). -/
def extFun (F : ℝ → ℝ) (E : Set ℝ) (x : ℝ) : ℝ :=
  Set.indicator Eᶜ F x

/-- Definition equation for `extFun`. -/
theorem extFun_def (F : ℝ → ℝ) (E : Set ℝ) (x : ℝ) :
    extFun F E x = Set.indicator Eᶜ F x :=
  (rfl)

/-- On the exceptional set $E$, `extFun F E` evaluates to `0`. -/
@[simp]
theorem extFun_of_mem {F : ℝ → ℝ} {E : Set ℝ} {x : ℝ} (hx : x ∈ E) :
    extFun F E x = 0 :=
  Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx) F

/-- Off the exceptional set $E$, `extFun F E` agrees with `F`. -/
@[simp]
theorem extFun_of_notMem {F : ℝ → ℝ} {E : Set ℝ} {x : ℝ} (hx : x ∉ E) :
    extFun F E x = F x :=
  Set.indicator_of_mem hx F

/-- Zero-extension $D_{ex} F$ of a derivative $f : \mathbb{R} \to \mathbb{R}$ across an
exceptional set $E$, returning `0` on $E$ and `f x` off $E$ (Section 1, Eq. (1.1),
`main.tex:106-113`). -/
def extDeriv (f : ℝ → ℝ) (E : Set ℝ) (x : ℝ) : ℝ :=
  Set.indicator Eᶜ f x

/-- Definition equation for `extDeriv`. -/
theorem extDeriv_def (f : ℝ → ℝ) (E : Set ℝ) (x : ℝ) :
    extDeriv f E x = Set.indicator Eᶜ f x :=
  (rfl)

/-- On the exceptional set $E$, `extDeriv f E` evaluates to `0`. -/
@[simp]
theorem extDeriv_of_mem {f : ℝ → ℝ} {E : Set ℝ} {x : ℝ} (hx : x ∈ E) :
    extDeriv f E x = 0 :=
  Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx) f

/-- Off the exceptional set $E$, `extDeriv f E` agrees with `f`. -/
@[simp]
theorem extDeriv_of_notMem {f : ℝ → ℝ} {E : Set ℝ} {x : ℝ} (hx : x ∉ E) :
    extDeriv f E x = f x :=
  Set.indicator_of_mem hx f

/-! ### Interval functions, partition sums, and tag restrictions (Section 2 & Eq. (3.1)) -/

/-- Associated interval function of a point function $F : \mathbb{R} \to \mathbb{R}$, sending a
one-dimensional box $(u, v]$ to $F(v) - F(u)$ (Section 2, `main.tex:143-147`). -/
def assocIntervalFun (F : ℝ → ℝ) (J : Box (Fin 1)) : ℝ :=
  F (J.upper 0) - F (J.lower 0)

/-- Definition equation for `assocIntervalFun`. -/
theorem assocIntervalFun_def (F : ℝ → ℝ) (J : Box (Fin 1)) :
    assocIntervalFun F J = F (J.upper 0) - F (J.lower 0) :=
  (rfl)

/-- Evaluation lemma for `assocIntervalFun`. -/
@[simp]
theorem assocIntervalFun_apply (F : ℝ → ℝ) (J : Box (Fin 1)) :
    assocIntervalFun F J = F (J.upper 0) - F (J.lower 0) :=
  (rfl)

/-- The associated interval function of any `F : ℝ → ℝ` is box-additive on `Box (Fin 1)`. -/
def assocIntervalBoxAdditive (F : ℝ → ℝ) : Fin 1 →ᵇᵃ ℝ :=
  BoxAdditiveMap.ofMapSplitAdd (assocIntervalFun F) ⊤ fun J _ i x hx ↦ by
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have hx' : x ∈ Ioo (J.lower 0) (J.upper 0) := hx
    have hsl : (J.splitLower 0 x).elim' 0 (assocIntervalFun F) = F x - F (J.lower 0) := by
      rw [Box.splitLower_def hx', ← WithBot.some_eq_coe, Option.elim']
      simp [assocIntervalFun, Function.update]
    have hsu : (J.splitUpper 0 x).elim' 0 (assocIntervalFun F) = F (J.upper 0) - F x := by
      rw [Box.splitUpper_def hx', ← WithBot.some_eq_coe, Option.elim']
      simp [assocIntervalFun, Function.update]
    rw [hsl, hsu, assocIntervalFun]
    ring

/-- Evaluation of `assocIntervalBoxAdditive` at a box. -/
@[simp]
theorem assocIntervalBoxAdditive_apply (F : ℝ → ℝ) (J : Box (Fin 1)) :
    assocIntervalBoxAdditive F J = assocIntervalFun F J :=
  (rfl)

/-- Riemann–Henstock sum $\Xi_f(P[a, b]) = \sum_{i} f(x_i) |b_i - a_i|$ of a function
$f : \mathbb{R} \to \mathbb{R}$ over a tagged prepartition $\pi$ on `Fin 1`
(Section 3, Eq. (3.1), `main.tex:161-166`). -/
def riemannSum (f : ℝ → ℝ) {I : Box (Fin 1)} (π : TaggedPrepartition I) : ℝ :=
  BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume π

/-- Definition equation for `riemannSum`. -/
theorem riemannSum_def (f : ℝ → ℝ) {I : Box (Fin 1)} (π : TaggedPrepartition I) :
    riemannSum f π = BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume π :=
  (rfl)

/-- Explicit finite-sum formula for `riemannSum` in terms of box lengths. -/
theorem riemannSum_eq_sum (f : ℝ → ℝ) {I : Box (Fin 1)} (π : TaggedPrepartition I) :
    riemannSum f π = ∑ J ∈ π.boxes, f (π.tag J 0) * (J.upper 0 - J.lower 0) := by
  rw [riemannSum_def, BoxIntegral.integralSum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [BoxAdditiveMap.volume_apply, smul_eq_mul, Fin.prod_univ_one, mul_comm]

/-- Interval sum $\Sigma_\Phi(P[a, b]) = \sum_{J \in \pi} \Phi(J)$ of an interval function
$\Phi : \mathrm{Box}(\mathrm{Fin}\ 1) \to \mathbb{R}$ over a tagged prepartition $\pi$
(Section 3, Eq. (3.1), `main.tex:161-166`). -/
def intervalSum (Φ : Box (Fin 1) → ℝ) {I : Box (Fin 1)} (π : TaggedPrepartition I) : ℝ :=
  ∑ J ∈ π.boxes, Φ J

/-- Definition equation for `intervalSum`. -/
theorem intervalSum_def (Φ : Box (Fin 1) → ℝ) {I : Box (Fin 1)} (π : TaggedPrepartition I) :
    intervalSum Φ π = ∑ J ∈ π.boxes, Φ J :=
  (rfl)

/-- Telescoping identity: for any partition $\pi$ of $[a, b]$, the interval sum of
`assocIntervalFun F` equals `F b - F a`. -/
@[simp]
theorem intervalSum_assocIntervalFun_eq_sub {a b : ℝ} (hab : a < b) (F : ℝ → ℝ)
    {π : TaggedPrepartition (intervalBox a b hab)} (hπ : π.IsPartition) :
    intervalSum (assocIntervalFun F) π = F b - F a := by
  rw [intervalSum_def]
  have hsum := (assocIntervalBoxAdditive F).sum_partition_boxes (I := intervalBox a b hab) le_top hπ
  simpa only [assocIntervalBoxAdditive_apply, assocIntervalFun_apply,
    intervalBox_upper, intervalBox_lower] using hsum

/-- Restriction $P[a, b]|_S$ of a tagged prepartition $\pi$ to those boxes whose tag coordinate
lies in $S \subseteq \mathbb{R}$ (Section 2, `main.tex:125-130`). -/
def restrictTags {I : Box (Fin 1)} (π : TaggedPrepartition I) (S : Set ℝ) :
    TaggedPrepartition I :=
  π.filter fun J ↦ π.tag J 0 ∈ S

/-- Definition equation for `restrictTags`. -/
theorem restrictTags_def {I : Box (Fin 1)} (π : TaggedPrepartition I) (S : Set ℝ) :
    restrictTags π S = π.filter fun J ↦ π.tag J 0 ∈ S :=
  (rfl)

/-- Membership characterization for `restrictTags`. -/
@[simp]
theorem mem_restrictTags {I : Box (Fin 1)} {π : TaggedPrepartition I} {S : Set ℝ}
    {J : Box (Fin 1)} :
    J ∈ restrictTags π S ↔ J ∈ π ∧ π.tag J 0 ∈ S := by
  rw [restrictTags_def, TaggedPrepartition.mem_filter]

/-- Tags of `restrictTags π S` match the tags of `π`. -/
@[simp]
theorem tag_restrictTags {I : Box (Fin 1)} (π : TaggedPrepartition I) (S : Set ℝ)
    (J : Box (Fin 1)) :
    (restrictTags π S).tag J = π.tag J :=
  (rfl)

private lemma filter_boxes {I : Box (Fin 1)} (π : TaggedPrepartition I) (p : Box (Fin 1) → Prop)
    [DecidablePred p] : (π.filter p).boxes = π.boxes.filter p := by
  ext J
  rw [Finset.mem_filter, Prepartition.mem_boxes, Prepartition.mem_boxes,
    TaggedPrepartition.mem_toPrepartition, TaggedPrepartition.mem_toPrepartition,
    TaggedPrepartition.mem_filter]

/-- The boxes of `restrictTags π S` are the boxes of `π` whose tag coordinate lies in `S`. -/
@[simp]
theorem restrictTags_boxes {I : Box (Fin 1)} (π : TaggedPrepartition I) (S : Set ℝ)
    [DecidablePred fun J : Box (Fin 1) ↦ π.tag J 0 ∈ S] :
    (restrictTags π S).boxes = π.boxes.filter fun J ↦ π.tag J 0 ∈ S :=
  filter_boxes π _

/-- For a Henstock tagged prepartition of `intervalBox a b hab`, restricting to `Icc a b \ E`
coincides with restricting to `Eᶜ`. -/
theorem restrictTags_sdiff_eq_compl {a b : ℝ} {hab : a < b}
    {π : TaggedPrepartition (intervalBox a b hab)} (hH : π.IsHenstock) (E : Set ℝ) :
    restrictTags π (Icc a b \ E) = restrictTags π Eᶜ := by
  have hpre : (restrictTags π (Icc a b \ E)).toPrepartition =
      (restrictTags π Eᶜ).toPrepartition := by
    refine Prepartition.ext fun J ↦ ?_
    change J ∈ restrictTags π (Icc a b \ E) ↔ J ∈ restrictTags π Eᶜ
    simp only [mem_restrictTags]
    constructor
    · rintro ⟨hJ, _, hnotE⟩
      exact ⟨hJ, hnotE⟩
    · rintro ⟨hJ, hnotE⟩
      have htag : π.tag J ∈ Box.Icc (intervalBox a b hab) :=
        Box.le_iff_Icc.mp (π.le_of_mem' J hJ) (hH J hJ)
      exact ⟨hJ, ⟨mem_Icc_intervalBox.mp htag, hnotE⟩⟩
  exact congrArg (fun p ↦ TaggedPrepartition.mk p π.tag π.tag_mem_Icc) hpre

/-- Splitting an interval sum along tags in `S` and `Sᶜ`. -/
theorem intervalSum_restrictTags_add_compl (Φ : Box (Fin 1) → ℝ) {I : Box (Fin 1)}
    (π : TaggedPrepartition I) (S : Set ℝ) :
    intervalSum Φ (restrictTags π S) + intervalSum Φ (restrictTags π Sᶜ) = intervalSum Φ π := by
  classical
  rw [intervalSum_def, intervalSum_def, intervalSum_def, restrictTags_boxes, restrictTags_boxes]
  exact Finset.sum_filter_add_sum_filter_not π.boxes (fun J ↦ π.tag J 0 ∈ S) Φ

/-- Splitting an interval sum along tags in `E` and `Icc a b \ E` for a Henstock partition of
`intervalBox a b hab`. -/
theorem intervalSum_restrictTags_add_sdiff (Φ : Box (Fin 1) → ℝ) {a b : ℝ} {hab : a < b}
    {π : TaggedPrepartition (intervalBox a b hab)} (hH : π.IsHenstock) (E : Set ℝ) :
    intervalSum Φ (restrictTags π E) + intervalSum Φ (restrictTags π (Icc a b \ E)) =
      intervalSum Φ π := by
  rw [restrictTags_sdiff_eq_compl hH E]
  exact intervalSum_restrictTags_add_compl Φ π E

/-- For `extDeriv f E`, the Riemann sum over `π` equals the Riemann sum over `restrictTags π Eᶜ`. -/
theorem riemannSum_extDeriv_eq_restrictTags_compl (f : ℝ → ℝ) (E : Set ℝ) {I : Box (Fin 1)}
    (π : TaggedPrepartition I) :
    riemannSum (extDeriv f E) π = riemannSum f (restrictTags π Eᶜ) := by
  classical
  rw [riemannSum_eq_sum, riemannSum_eq_sum, restrictTags_def, filter_boxes, Finset.sum_filter]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp only [TaggedPrepartition.filter_tag]
  by_cases hJ : π.tag J 0 ∈ E
  · simp [hJ]
  · simp [hJ]

/-- A gauge on `Fin 1 → ℝ` induced by a positive point gauge `δ : ℝ → Ioi (0 : ℝ)`. -/
def pointGauge (δ : ℝ → Set.Ioi (0 : ℝ)) (x : Fin 1 → ℝ) : Set.Ioi (0 : ℝ) :=
  δ (x 0)

/-- Evaluation lemma for `pointGauge`. -/
@[simp]
theorem pointGauge_apply (δ : ℝ → Set.Ioi (0 : ℝ)) (x : Fin 1 → ℝ) :
    pointGauge δ x = δ (x 0) :=
  (rfl)

/-- Equivalence between `TauCeti.BoxIntegral.HasHenstockIntervalIntegral` and the
$\varepsilon$-$\delta$ Riemann-sum characterization on `intervalBox a b hab`
(Section 2, `main.tex:149-156`). -/
theorem hasHenstockIntervalIntegral_iff_riemannSum {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) {A : ℝ} :
    HasHenstockIntervalIntegral f a b A ↔
      ∀ ε > 0, ∃ r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ),
        ∀ π : TaggedPrepartition (intervalBox a b hab),
          IntegrationParams.Henstock.MemBaseSet (intervalBox a b hab) 0 r π →
          π.IsPartition →
          |riemannSum f π - A| < ε := by
  rw [hasHenstockIntervalIntegral_iff_of_lt hab, BoxIntegral.hasIntegral_iff]
  constructor
  · intro h ε hε
    obtain ⟨r, _, hr⟩ := h (ε / 2) (half_pos hε)
    refine ⟨r 0, fun π hπ hπp ↦ ?_⟩
    have hdist := hr 0 π hπ hπp
    rw [Real.dist_eq, ← riemannSum_def] at hdist
    linarith
  · intro h ε hε
    obtain ⟨r, hr⟩ := h ε hε
    refine ⟨fun _ ↦ r, fun _ ↦ IntegrationParams.rCond_of_bRiemann_eq_false _ rfl,
      fun c π hπ hπp ↦ ?_⟩
    have hπ0 : IntegrationParams.Henstock.MemBaseSet (intervalBox a b hab) 0 r π :=
      ⟨hπ.isSubordinate, hπ.isHenstock, fun hD ↦ Bool.noConfusion hD,
        fun hD ↦ Bool.noConfusion hD⟩
    rw [Real.dist_eq, ← riemannSum_def]
    exact (hr π hπ0 hπp).le

/-! ### Total Kurzweil–Henstock integral and basic summability (Definitions 1 & 2) -/

/-- Total Kurzweil–Henstock integrability of `f` to `Im` on `[a, b]` with respect to a given
interval function `Φ` and exceptional set `E` (Section 3, Definition 1, `main.tex:170-186` —
sharp form binding the witnessing interval function `Φ`). -/
def HasTotalKHIntegralWith (f : ℝ → ℝ) (Φ : Box (Fin 1) → ℝ) {a b : ℝ} (hab : a < b)
    (E : Set ℝ) (Im : ℝ) : Prop :=
  ∀ ε > 0, ∃ r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ),
    ∀ π : TaggedPrepartition (intervalBox a b hab),
      IntegrationParams.Henstock.MemBaseSet (intervalBox a b hab) 0 r π →
      π.IsPartition →
      |riemannSum f π - intervalSum Φ (restrictTags π (Icc a b \ E))| < ε ∧
      intervalSum Φ π = Im

/-- Definition equation for `HasTotalKHIntegralWith`. -/
theorem hasTotalKHIntegralWith_def (f : ℝ → ℝ) (Φ : Box (Fin 1) → ℝ) {a b : ℝ} (hab : a < b)
    (E : Set ℝ) (Im : ℝ) :
    HasTotalKHIntegralWith f Φ hab E Im ↔
      ∀ ε > 0, ∃ r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ),
        ∀ π : TaggedPrepartition (intervalBox a b hab),
          IntegrationParams.Henstock.MemBaseSet (intervalBox a b hab) 0 r π →
          π.IsPartition →
          |riemannSum f π - intervalSum Φ (restrictTags π (Icc a b \ E))| < ε ∧
          intervalSum Φ π = Im :=
  Iff.rfl

/-- Total Kurzweil–Henstock integrability of `f` to `Im` on `[a, b]` with exceptional set `E`,
asserting the existence of a nontrivial interval function `Φ` witnessing
`HasTotalKHIntegralWith f Φ hab E Im` (Section 3, Definition 1, `main.tex:170-186`). -/
def HasTotalKHIntegral (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) (E : Set ℝ) (Im : ℝ) : Prop :=
  ∃ Φ : Box (Fin 1) → ℝ,
    (∃ J : Box (Fin 1), J ≤ intervalBox a b hab ∧ Φ J ≠ 0) ∧
    HasTotalKHIntegralWith f Φ hab E Im

/-- Definition equation for `HasTotalKHIntegral`. -/
theorem hasTotalKHIntegral_def (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) (E : Set ℝ) (Im : ℝ) :
    HasTotalKHIntegral f hab E Im ↔
      ∃ Φ : Box (Fin 1) → ℝ,
        (∃ J : Box (Fin 1), J ≤ intervalBox a b hab ∧ Φ J ≠ 0) ∧
        HasTotalKHIntegralWith f Φ hab E Im :=
  Iff.rfl

/-- An interval function `Φ` is basically summable ($\mathrm{BS}_{\delta_\varepsilon}$) to the
sum `Re` on `E` (Section 3, Definition 2, `main.tex:188-202`). -/
def IsBasicallySummable (Φ : Box (Fin 1) → ℝ) {a b : ℝ} (hab : a < b)
    (E : Set ℝ) (Re : ℝ) : Prop :=
  ∀ ε > 0, ∃ r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ),
    ∀ π : TaggedPrepartition (intervalBox a b hab),
      IntegrationParams.Henstock.MemBaseSet (intervalBox a b hab) 0 r π →
      π.IsPartition →
      |intervalSum Φ (restrictTags π E) - Re| < ε

/-- Definition equation for `IsBasicallySummable`. -/
theorem isBasicallySummable_def (Φ : Box (Fin 1) → ℝ) {a b : ℝ} (hab : a < b)
    (E : Set ℝ) (Re : ℝ) :
    IsBasicallySummable Φ hab E Re ↔
      ∀ ε > 0, ∃ r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ),
        ∀ π : TaggedPrepartition (intervalBox a b hab),
          IntegrationParams.Henstock.MemBaseSet (intervalBox a b hab) 0 r π →
          π.IsPartition →
          |intervalSum Φ (restrictTags π E) - Re| < ε :=
  Iff.rfl

/-- An interval function `Φ` is $\mathrm{BSG}_{\delta_\varepsilon}$ on `E` if `E` is a countable
union of sets on each of which `Φ` is basically summable
(Section 3, Definition 2, `main.tex:199-202`). -/
def IsBasicallySummableG (Φ : Box (Fin 1) → ℝ) {a b : ℝ} (hab : a < b) (E : Set ℝ) : Prop :=
  ∃ Eₙ : ℕ → Set ℝ, E = ⋃ n, Eₙ n ∧ ∀ n, ∃ Reₙ : ℝ, IsBasicallySummable Φ hab (Eₙ n) Reₙ

/-- Definition equation for `IsBasicallySummableG`. -/
theorem isBasicallySummableG_def (Φ : Box (Fin 1) → ℝ) {a b : ℝ} (hab : a < b) (E : Set ℝ) :
    IsBasicallySummableG Φ hab E ↔
      ∃ Eₙ : ℕ → Set ℝ, E = ⋃ n, Eₙ n ∧ ∀ n, ∃ Reₙ : ℝ, IsBasicallySummable Φ hab (Eₙ n) Reₙ :=
  Iff.rfl

/-- Every basically summable interval function on `E` is `BSG` on `E`. -/
theorem IsBasicallySummable.isBasicallySummableG {Φ : Box (Fin 1) → ℝ} {a b : ℝ} {hab : a < b}
    {E : Set ℝ} {Re : ℝ} (hΦ : IsBasicallySummable Φ hab E Re) :
    IsBasicallySummableG Φ hab E :=
  ⟨fun _ ↦ E, (Set.iUnion_const E).symm, fun _ ↦ ⟨Re, hΦ⟩⟩

/-! ### Residual functions and basic sums of residues (Definitions 3 & 4, `main.tex:333-353`) -/

/-- Literal residual function predicate: for every $\varepsilon > 0$, there is a gauge such that
$|F(b_i) - F(a_i) - \mathcal{R}(x_i)| < \varepsilon$ on all boxes of every subordinate Henstock
partition of $[a, b]$ (Section 3, Definition 3, `main.tex:333-341`). -/
def IsResidualFunction (F : ℝ → ℝ) {a b : ℝ} (hab : a < b) (R : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ),
    ∀ π : TaggedPrepartition (intervalBox a b hab),
      IntegrationParams.Henstock.MemBaseSet (intervalBox a b hab) 0 r π →
      π.IsPartition →
      ∀ J ∈ π, |F (J.upper 0) - F (J.lower 0) - R (π.tag J 0)| < ε

/-- Definition equation for `IsResidualFunction`. -/
theorem isResidualFunction_def (F : ℝ → ℝ) {a b : ℝ} (hab : a < b) (R : ℝ → ℝ) :
    IsResidualFunction F hab R ↔
      ∀ ε > 0, ∃ r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ),
        ∀ π : TaggedPrepartition (intervalBox a b hab),
          IntegrationParams.Henstock.MemBaseSet (intervalBox a b hab) 0 r π →
          π.IsPartition →
          ∀ J ∈ π, |F (J.upper 0) - F (J.lower 0) - R (π.tag J 0)| < ε :=
  Iff.rfl

/-- Straddling condition for a tagged box `J` in `[a, b]` at tag `x`: either `x` lies in the
open interior `(J.lower 0, J.upper 0)`, or `x` is an endpoint of `[a, b]` matching the
corresponding endpoint of `J` (used in `IsStraddlingResidualFunction` for
Section 3, Definition 3, `main.tex:333-341`). -/
def IsStraddlingBox (a b : ℝ) (J : Box (Fin 1)) (x : ℝ) : Prop :=
  x ∈ Ioo (J.lower 0) (J.upper 0) ∨ (x = a ∧ J.lower 0 = a) ∨ (x = b ∧ J.upper 0 = b)

/-- Definition equation for `IsStraddlingBox`. -/
theorem isStraddlingBox_def (a b : ℝ) (J : Box (Fin 1)) (x : ℝ) :
    IsStraddlingBox a b J x ↔
      x ∈ Ioo (J.lower 0) (J.upper 0) ∨ (x = a ∧ J.lower 0 = a) ∨ (x = b ∧ J.upper 0 = b) :=
  Iff.rfl

/-- Straddling residual function predicate: the residual approximation
$|F(b_i) - F(a_i) - \mathcal{R}(x_i)| < \varepsilon$ holds for every straddling tagged box
(including endpoint-anchored boxes at `a` and `b`) in any subordinate Henstock partition
(Section 3, Definition 3, `main.tex:333-341` — sharp repair for interior discontinuities). -/
def IsStraddlingResidualFunction (F : ℝ → ℝ) {a b : ℝ} (hab : a < b) (R : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ),
    ∀ π : TaggedPrepartition (intervalBox a b hab),
      IntegrationParams.Henstock.MemBaseSet (intervalBox a b hab) 0 r π →
      π.IsPartition →
      ∀ J ∈ π, IsStraddlingBox a b J (π.tag J 0) →
        |F (J.upper 0) - F (J.lower 0) - R (π.tag J 0)| < ε

/-- Definition equation for `IsStraddlingResidualFunction`. -/
theorem isStraddlingResidualFunction_def (F : ℝ → ℝ) {a b : ℝ} (hab : a < b) (R : ℝ → ℝ) :
    IsStraddlingResidualFunction F hab R ↔
      ∀ ε > 0, ∃ r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ),
        ∀ π : TaggedPrepartition (intervalBox a b hab),
          IntegrationParams.Henstock.MemBaseSet (intervalBox a b hab) 0 r π →
          π.IsPartition →
          ∀ J ∈ π, IsStraddlingBox a b J (π.tag J 0) →
            |F (J.upper 0) - F (J.lower 0) - R (π.tag J 0)| < ε :=
  Iff.rfl

/-- Every literal residual function is also a straddling residual function. -/
theorem IsResidualFunction.isStraddlingResidualFunction {F : ℝ → ℝ} {a b : ℝ} {hab : a < b}
    {R : ℝ → ℝ} (hR : IsResidualFunction F hab R) :
    IsStraddlingResidualFunction F hab R :=
  fun ε hε ↦ let ⟨r, hr⟩ := hR ε hε; ⟨r, fun π hπ hπp J hJ _ ↦ hr π hπ hπp J hJ⟩

/-- Literal $\mathrm{BS}_{\delta_\varepsilon}$ residual sum on `E`
(Section 3, Definition 4, `main.tex:343-353`). -/
def IsBSResidual (F : ℝ → ℝ) {a b : ℝ} (hab : a < b) (E : Set ℝ) (R : ℝ → ℝ) (Re : ℝ) : Prop :=
  IsResidualFunction F hab R ∧ IsBasicallySummable (assocIntervalFun F) hab E Re

/-- Definition equation for `IsBSResidual`. -/
theorem isBSResidual_def (F : ℝ → ℝ) {a b : ℝ} (hab : a < b) (E : Set ℝ) (R : ℝ → ℝ) (Re : ℝ) :
    IsBSResidual F hab E R Re ↔
      IsResidualFunction F hab R ∧ IsBasicallySummable (assocIntervalFun F) hab E Re :=
  Iff.rfl

/-- Literal $\mathrm{BSG}_{\delta_\varepsilon}$ residual sum on `E`
(Section 3, Definition 4, `main.tex:343-353`). -/
def IsBSGResidual (F : ℝ → ℝ) {a b : ℝ} (hab : a < b) (E : Set ℝ) (R : ℝ → ℝ) : Prop :=
  IsResidualFunction F hab R ∧ IsBasicallySummableG (assocIntervalFun F) hab E

/-- Definition equation for `IsBSGResidual`. -/
theorem isBSGResidual_def (F : ℝ → ℝ) {a b : ℝ} (hab : a < b) (E : Set ℝ) (R : ℝ → ℝ) :
    IsBSGResidual F hab E R ↔
      IsResidualFunction F hab R ∧ IsBasicallySummableG (assocIntervalFun F) hab E :=
  Iff.rfl

/-- Straddling $\mathrm{BS}_{\delta_\varepsilon}$ residual sum on `E`
(Section 3, Definition 4, `main.tex:343-353` — straddling residual variant). -/
def IsStraddlingBSResidual (F : ℝ → ℝ) {a b : ℝ} (hab : a < b) (E : Set ℝ)
    (R : ℝ → ℝ) (Re : ℝ) : Prop :=
  IsStraddlingResidualFunction F hab R ∧ IsBasicallySummable (assocIntervalFun F) hab E Re

/-- Definition equation for `IsStraddlingBSResidual`. -/
theorem isStraddlingBSResidual_def (F : ℝ → ℝ) {a b : ℝ} (hab : a < b) (E : Set ℝ)
    (R : ℝ → ℝ) (Re : ℝ) :
    IsStraddlingBSResidual F hab E R Re ↔
      IsStraddlingResidualFunction F hab R ∧ IsBasicallySummable (assocIntervalFun F) hab E Re :=
  Iff.rfl

end Papers.arxiv_1203_2322

end

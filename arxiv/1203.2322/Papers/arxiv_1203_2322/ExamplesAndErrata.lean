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

public import Papers.arxiv_1203_2322.MainTheorems
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import PaperLib.Analysis.BoxIntegral.Hierarchy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Examples, Cantor Singular Variation, and Formalization Discrepancy Witnesses

Formalizes the concrete illustrative examples in Sections 3 and 4 of Branko Sarić,
*Cauchy's residue theorem for a class of real valued functions* (`arXiv:1203.2322v1`), together
with compiled-source discrepancy counterexamples (`README.md#formalization-notes`).

## Main declarations

- **Section 4, Example 1 (`Eqs. (4.1)–(4.2)`, `main.tex:385-408`)**:
  - `Papers.arxiv_1203_2322.heavisideStep`: the Heaviside unit step function (`0` on `x ≤ 0`, `1`
    on `0 < x`).
  - `Papers.arxiv_1203_2322.hasTotalKHIntegralWith_heaviside`,
    `Papers.arxiv_1203_2322.hasTotalKHIntegral_heaviside`,
    `Papers.arxiv_1203_2322.hasHenstockIntervalIntegral_heaviside_deriv`,
    `Papers.arxiv_1203_2322.isBasicallySummable_heaviside`,
    `Papers.arxiv_1203_2322.isStraddlingResidualFunction_heaviside`,
    `Papers.arxiv_1203_2322.isStraddlingBSResidual_heaviside`,
    `Papers.arxiv_1203_2322.heaviside_sub_eq_residual`: Eq. (3.6) verified via
    `extFun_sub_eq_residual_of_deriv_eq_zero`.
- **Section 4, Example 2 (`Eq. (4.3)`, `main.tex:409-429`)**:
  - `Papers.arxiv_1203_2322.hasTotalKHIntegralWith_inv`,
    `Papers.arxiv_1203_2322.hasTotalKHIntegral_inv`,
    `Papers.arxiv_1203_2322.not_henstockIntervalIntegrable_invDeriv`,
    `Papers.arxiv_1203_2322.not_exists_isStraddlingResidualFunction_inv`: $F(x) = 1/x$ on $[a, b]$
    with $a < 0 < b$ and exceptional set $\{0\}$, having total Kurzweil–Henstock integral
    $(a - b) / (a b)$, while $-1 / x^2$ fails to be Henstock–Kurzweil integrable and no finite
    real straddling residual function exists at $0$.
- **Section 3 Cantor function example (`main.tex:364-368`)**:
  - `Papers.arxiv_1203_2322.isBasicallySummable_cantorFunction`,
    `Papers.arxiv_1203_2322.hasTotalKHIntegralWith_cantorFunction`,
    `Papers.arxiv_1203_2322.hasTotalKHIntegral_cantorFunction`,
    `Papers.arxiv_1203_2322.isResidualFunction_cantorFunction`,
    `Papers.arxiv_1203_2322.isStraddlingResidualFunction_cantorFunction`,
    `Papers.arxiv_1203_2322.isStraddlingBSResidual_cantorFunction`,
    `Papers.arxiv_1203_2322.hasHenstockIntervalIntegral_cantorFunction_deriv`: continuous
    `cantorFunction` on $[a, b]$ ($a < 0$, $1 < b$) has basic sum `1` on `cantorSet` despite
    vanishing pointwise residual `R ≡ 0`.
  - `Papers.arxiv_1203_2322.hasHenstockIntervalIntegral_cantorFunction_extDeriv_eq`,
    `Papers.arxiv_1203_2322.cantorFunction_sub_eq_residual`: Eqs. (3.5) and (3.6) instantiated
    directly on `TauCeti.cantorFunction` via `extFun_sub_eq_of_isStraddlingBSResidual` and
    `extFun_sub_eq_residual_of_deriv_eq_zero`.
- **Compiled-source discrepancy counterexamples (`README.md#formalization-notes`)**:
  - `Papers.arxiv_1203_2322.hasTotalKHIntegral_zero_arbitrary`: arbitrary value witness for
    Definition 1 (`main.tex:170-186`).
  - `Papers.arxiv_1203_2322.not_lemma1_unbound_phi`: refutation of literal Lemma 1
    (`main.tex:228-238`) when $\Phi$ is not shared between Definitions 1 and 2.
  - `Papers.arxiv_1203_2322.exists_nonclosed_theorem1_counterexample`: refutation of literal
    Theorem 1 (`main.tex:206-224`) when $E$ is not closed in $[a, b]$.
  - `Papers.arxiv_1203_2322.not_exists_isResidualFunction_heaviside`: refutation of literal
    Definition 3 (`main.tex:333-341`) for the Heaviside unit step function on $[a, b]$ with
    $a < 0 < b$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1203.2322v1`):
- Section 3, Cantor function example (`main.tex:364-368`) and Eqs. (3.5)–(3.6)
  (`main.tex:369-379`): `isBasicallySummable_cantorFunction`,
  `hasTotalKHIntegralWith_cantorFunction`, `hasTotalKHIntegral_cantorFunction`,
  `isResidualFunction_cantorFunction`, `isStraddlingResidualFunction_cantorFunction`,
  `isStraddlingBSResidual_cantorFunction`, `hasHenstockIntervalIntegral_cantorFunction_deriv`,
  `hasHenstockIntervalIntegral_cantorFunction_extDeriv_eq`, `cantorFunction_sub_eq_residual`.
- Section 4, Example 1, Eqs. (4.1)–(4.2) (`main.tex:385-408`): `heavisideStep`,
  `hasTotalKHIntegralWith_heaviside`, `hasTotalKHIntegral_heaviside`,
  `hasHenstockIntervalIntegral_heaviside_deriv`, `isBasicallySummable_heaviside`,
  `isStraddlingResidualFunction_heaviside`, `isStraddlingBSResidual_heaviside`,
  `heaviside_sub_eq_residual`.
- Section 4, Example 2, Eq. (4.3) (`main.tex:409-429`): `hasTotalKHIntegralWith_inv`,
  `hasTotalKHIntegral_inv`, `not_henstockIntervalIntegrable_invDeriv`,
  `not_exists_isStraddlingResidualFunction_inv`.
- Statement discrepancy counterexamples: `hasTotalKHIntegral_zero_arbitrary`,
  `not_lemma1_unbound_phi`, `exists_nonclosed_theorem1_counterexample`,
  `not_exists_isResidualFunction_heaviside`.

## Formalization Notes

See `README.md#formalization-notes` for verified compiled-source discrepancies covered by
`hasTotalKHIntegral_zero_arbitrary`, `not_lemma1_unbound_phi`,
`exists_nonclosed_theorem1_counterexample`, and `not_exists_isResidualFunction_heaviside`.
-/

public section

noncomputable section

open Set Filter Metric Finset MeasureTheory
open scoped Topology NNReal BoxIntegral

namespace Papers.arxiv_1203_2322

open BoxIntegral TauCeti.BoxIntegral

/-! ### Common partition helpers for examples and counterexamples -/

private lemma box_subset_closedBall {a b : ℝ} {hab : a < b}
    {r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ)} {π : TaggedPrepartition (intervalBox a b hab)}
    (hsub : π.IsSubordinate r) {J : Box (Fin 1)} (hJ : J ∈ π) :
    |J.lower 0 - π.tag J 0| ≤ (r (π.tag J) : ℝ) ∧
    |J.upper 0 - π.tag J 0| ≤ (r (π.tag J) : ℝ) := by
  have hmem := hsub J hJ
  have hlo : dist (J.lower 0) (π.tag J 0) ≤ (r (π.tag J) : ℝ) :=
    (dist_le_pi_dist J.lower (π.tag J) 0).trans (Metric.mem_closedBall.mp (hmem J.lower_mem_Icc))
  have hup : dist (J.upper 0) (π.tag J 0) ≤ (r (π.tag J) : ℝ) :=
    (dist_le_pi_dist J.upper (π.tag J) 0).trans (Metric.mem_closedBall.mp (hmem J.upper_mem_Icc))
  simpa only [Real.dist_eq] using ⟨hlo, hup⟩

private lemma tag_mem_Icc_box {a b : ℝ} {hab : a < b}
    {π : TaggedPrepartition (intervalBox a b hab)} (hH : π.IsHenstock)
    {J : Box (Fin 1)} (hJ : J ∈ π) :
    J.lower 0 ≤ π.tag J 0 ∧ π.tag J 0 ≤ J.upper 0 :=
  ⟨(hH J hJ).1 0, (hH J hJ).2 0⟩

private lemma mem_Icc_of_mem_partition {a b : ℝ} {hab : a < b}
    {π : TaggedPrepartition (intervalBox a b hab)} {J : Box (Fin 1)} (hJ : J ∈ π) :
    J.lower 0 ∈ Icc a b ∧ J.upper 0 ∈ Icc a b :=
  ⟨mem_Icc_intervalBox.mp (Box.le_iff_Icc.mp (π.le_of_mem' J hJ) J.lower_mem_Icc),
   mem_Icc_intervalBox.mp (Box.le_iff_Icc.mp (π.le_of_mem' J hJ) J.upper_mem_Icc)⟩

private lemma not_mem_of_gauge_singleton (p : ℝ) :
    ∃ r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ),
      ∀ {a b : ℝ} {hab : a < b} {π : TaggedPrepartition (intervalBox a b hab)},
        IntegrationParams.Henstock.MemBaseSet (intervalBox a b hab) 0 r π →
        ∀ J ∈ π, p ∈ Icc (J.lower 0) (J.upper 0) → π.tag J 0 = p := by
  classical
  let r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ) := fun x ↦
    if hx : x 0 = p then ⟨1, zero_lt_one⟩
    else ⟨|x 0 - p| / 2, half_pos (abs_pos.mpr (sub_ne_zero.mpr hx))⟩
  refine ⟨r, fun {a b hab π} hπ J hJ hp ↦ ?_⟩
  by_contra hne
  have hsub := box_subset_closedBall hπ.isSubordinate hJ
  have hr_val : (r (π.tag J) : ℝ) = |π.tag J 0 - p| / 2 := by
    change ((if hx : π.tag J 0 = p then (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ))
      else ⟨|π.tag J 0 - p| / 2, half_pos (abs_pos.mpr (sub_ne_zero.mpr hx))⟩ :
      Set.Ioi (0 : ℝ)) : ℝ) = |π.tag J 0 - p| / 2
    rw [dite_eq_right hne]
  have hpos : 0 < |π.tag J 0 - p| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hdist_p : |p - π.tag J 0| ≤ |π.tag J 0 - p| / 2 := by
    have h1 := abs_le.mp (hsub.1.trans_eq hr_val)
    have h2 := abs_le.mp (hsub.2.trans_eq hr_val)
    rw [abs_le]
    exact ⟨h1.1.trans (sub_le_sub_right hp.1 _), (sub_le_sub_right hp.2 _).trans h2.2⟩
  rw [abs_sub_comm] at hdist_p
  linarith

private lemma singleton_restrict_intervalSum_eq {a b : ℝ} (hab : a < b) (ha : a < 0) (hb : 0 < b)
    (F : ℝ → ℝ) (r₀ : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ))
    (hr₀ : ∀ {a' b' : ℝ} {hab' : a' < b'} {π' : TaggedPrepartition (intervalBox a' b' hab')},
      IntegrationParams.Henstock.MemBaseSet (intervalBox a' b' hab') 0 r₀ π' →
      ∀ J ∈ π', (0 : ℝ) ∈ Icc (J.lower 0) (J.upper 0) → π'.tag J 0 = 0)
    (hFneg : ∀ x ∈ Ico a 0, F x = 0) (hFpos : ∀ x ∈ Ioc 0 b, F x = 1)
    {π : TaggedPrepartition (intervalBox a b hab)}
    (hπ : IntegrationParams.Henstock.MemBaseSet (intervalBox a b hab) 0 r₀ π)
    (hπp : π.IsPartition) :
    intervalSum (assocIntervalFun F) (restrictTags π ({0} : Set ℝ)) = 1 := by
  classical
  have hcompl0 : intervalSum (assocIntervalFun F) (restrictTags π ({0} : Set ℝ)ᶜ) = 0 := by
    rw [intervalSum_def, restrictTags_boxes]
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    rw [Finset.mem_filter] at hJ
    have hnot0 : ¬ (0 : ℝ) ∈ Icc (J.lower 0) (J.upper 0) :=
      fun hp ↦ hJ.2 (hr₀ hπ J hJ.1 hp)
    have hIcc := mem_Icc_of_mem_partition hJ.1
    simp only [assocIntervalFun_apply]
    rcases lt_or_ge (J.upper 0) 0 with hup_neg | hup_nonneg
    · have hlo_neg : J.lower 0 < 0 := (J.lower_lt_upper 0).trans hup_neg
      rw [hFneg _ ⟨hIcc.1.1, hlo_neg⟩, hFneg _ ⟨hIcc.2.1, hup_neg⟩, sub_self]
    · have hlo_pos : 0 < J.lower 0 := by
        by_contra hle
        exact hnot0 ⟨not_lt.mp hle, hup_nonneg⟩
      have hup_pos : 0 < J.upper 0 := hlo_pos.trans (J.lower_lt_upper 0)
      rw [hFpos _ ⟨hlo_pos, hIcc.1.2⟩, hFpos _ ⟨hup_pos, hIcc.2.2⟩, sub_self]
  have hsplit := intervalSum_restrictTags_add_compl (assocIntervalFun F) π ({0} : Set ℝ)
  have htot := intervalSum_assocIntervalFun_eq_sub hab F hπp
  rw [hcompl0, add_zero, htot, hFpos b ⟨hb, le_rfl⟩, hFneg a ⟨le_rfl, ha⟩, sub_zero] at hsplit
  exact hsplit

/-! ### Section 4, Example 1: Heaviside unit function (Eqs. (4.1)–(4.2), `main.tex:385-408`) -/

/-- Heaviside unit step function, equal to `0` for `x ≤ 0` and `1` for `0 < x`
(Section 4, Example 1, Eq. (4.1), `main.tex:385-394`). -/
def heavisideStep (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else 1

/-- Definition equation for `heavisideStep`. -/
theorem heavisideStep_def (x : ℝ) : heavisideStep x = if x ≤ 0 then 0 else 1 :=
  (rfl)

/-- For `x ≤ 0`, `heavisideStep x = 0`. -/
@[simp]
theorem heavisideStep_of_nonpos {x : ℝ} (hx : x ≤ 0) : heavisideStep x = 0 := by
  rw [heavisideStep_def, ite_eq_left hx]

/-- For `0 < x`, `heavisideStep x = 1`. -/
@[simp]
theorem heavisideStep_of_pos {x : ℝ} (hx : 0 < x) : heavisideStep x = 1 := by
  rw [heavisideStep_def, ite_eq_right hx.not_ge]

private lemma extFun_heavisideStep :
    extFun heavisideStep ({0} : Set ℝ) = heavisideStep := by
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  · simp [hx]

private lemma hasDerivWithinAt_heavisideStep {a b x : ℝ} (hx : x ∈ Icc a b \ ({0} : Set ℝ)) :
    HasDerivWithinAt heavisideStep 0 (Icc a b \ ({0} : Set ℝ)) x := by
  have hx0 : x ≠ 0 := hx.2
  have hconst : heavisideStep =ᶠ[𝓝 x] fun _ ↦ heavisideStep x := by
    rcases hx0.lt_or_gt with hlt | hgt
    · filter_upwards [Iio_mem_nhds hlt] with y hy
      simp [heavisideStep_of_nonpos hy.le, heavisideStep_of_nonpos hlt.le]
    · filter_upwards [Ioi_mem_nhds hgt] with y hy
      simp [heavisideStep_of_pos hy, heavisideStep_of_pos hgt]
  exact (hasDerivWithinAt_const x _ _).congr_of_eventuallyEq
    (hconst.filter_mono nhdsWithin_le_nhds) rfl

/-- For `a < 0 < b`, `extDeriv (fun _ ↦ 0) {0}` has total Kurzweil–Henstock integral `1` with
respect to `assocIntervalFun (extFun heavisideStep {0})`. -/
theorem hasTotalKHIntegralWith_heaviside {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    HasTotalKHIntegralWith (extDeriv (fun _ ↦ 0) ({0} : Set ℝ))
      (assocIntervalFun (extFun heavisideStep ({0} : Set ℝ))) (ha.trans hb) ({0} : Set ℝ) 1 := by
  have h1 := hasTotalKHIntegralWith_extDeriv (F := heavisideStep) (f := fun _ ↦ 0)
    (ha.trans hb) isClosed_singleton ha.ne hb.ne'
    fun x hx ↦ hasDerivWithinAt_heavisideStep hx
  simpa only [heavisideStep_of_pos hb, heavisideStep_of_nonpos ha.le, sub_zero] using h1

/-- For `a < 0 < b`, `extDeriv (fun _ ↦ 0) {0}` is totally Kurzweil–Henstock integrable to `1` on
`[a, b]` with exceptional set `{0}`. -/
theorem hasTotalKHIntegral_heaviside {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    HasTotalKHIntegral (extDeriv (fun _ ↦ 0) ({0} : Set ℝ)) (ha.trans hb) ({0} : Set ℝ) 1 := by
  have h1 := hasTotalKHIntegral_extDeriv (F := heavisideStep) (f := fun _ ↦ 0)
    (ha.trans hb) isClosed_singleton ha.ne hb.ne'
    fun x hx ↦ hasDerivWithinAt_heavisideStep hx
  simpa only [heavisideStep_of_pos hb, heavisideStep_of_nonpos ha.le, sub_zero] using h1

/-- The ordinary Kurzweil–Henstock integral of `extDeriv (fun _ ↦ 0) {0}` on `[a, b]` is `0`. -/
theorem hasHenstockIntervalIntegral_heaviside_deriv {a b : ℝ} :
    HasHenstockIntervalIntegral (extDeriv (fun _ ↦ 0) ({0} : Set ℝ)) a b 0 := by
  have hzero : extDeriv (fun _ ↦ 0) ({0} : Set ℝ) = 0 := by
    ext x
    by_cases hx : x ∈ ({0} : Set ℝ) <;> simp [hx]
  rw [hzero]
  exact hasHenstockIntervalIntegral_zero a b

/-- For `a < 0 < b`, `assocIntervalFun (extFun heavisideStep {0})` is basically summable to `1`
on `{0}`. -/
theorem isBasicallySummable_heaviside {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    IsBasicallySummable (assocIntervalFun (extFun heavisideStep ({0} : Set ℝ)))
      (ha.trans hb) ({0} : Set ℝ) 1 := by
  rw [isBasicallySummable_def]
  intro ε hε
  obtain ⟨r₀, hr₀⟩ := not_mem_of_gauge_singleton 0
  refine ⟨r₀, fun π hπ hπp ↦ ?_⟩
  have hsum : intervalSum (assocIntervalFun (extFun heavisideStep ({0} : Set ℝ)))
      (restrictTags π ({0} : Set ℝ)) = 1 :=
    singleton_restrict_intervalSum_eq (ha.trans hb) ha hb (extFun heavisideStep ({0} : Set ℝ))
      r₀ (fun hπ' J hJ hp ↦ hr₀ hπ' J hJ hp)
      (fun x hx ↦ by rw [extFun_of_notMem hx.2.ne, heavisideStep_of_nonpos hx.2.le])
      (fun x hx ↦ by rw [extFun_of_notMem hx.1.ne', heavisideStep_of_pos hx.1])
      hπ hπp
  rw [hsum, sub_self, abs_zero]
  exact hε

/-- For `a < 0 < b`, `R(x) = if x = 0 then 1 else 0` is a straddling residual function of
`extFun heavisideStep {0}` on `[a, b]`. -/
theorem isStraddlingResidualFunction_heaviside {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    IsStraddlingResidualFunction (extFun heavisideStep ({0} : Set ℝ)) (ha.trans hb)
      (fun x ↦ if x = 0 then 1 else 0) := by
  classical
  rw [isStraddlingResidualFunction_def]
  intro ε hε
  obtain ⟨r₀, hr₀⟩ := not_mem_of_gauge_singleton 0
  let r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ) := fun x ↦
    min (r₀ x) (⟨min (-a / 2) (b / 2), lt_min (half_pos (neg_pos.mpr ha)) (half_pos hb)⟩)
  refine ⟨r, fun π hπ _ J hJ hstr ↦ ?_⟩
  have hπ₀ : IntegrationParams.Henstock.MemBaseSet (intervalBox a b (ha.trans hb)) 0 r₀ π :=
    hπ.mono _ le_rfl le_rfl fun x _ ↦ min_le_left _ _
  have hsub_end : π.IsSubordinate
      (fun _ ↦ ⟨min (-a / 2) (b / 2), lt_min (half_pos (neg_pos.mpr ha)) (half_pos hb)⟩) :=
    hπ.isSubordinate.mono' fun x _ ↦ min_le_right _ _
  rw [isStraddlingBox_def] at hstr
  by_cases hx0 : π.tag J 0 = 0
  · have hJ_rad := box_subset_closedBall hsub_end hJ
    have hrad_le : (min (-a / 2) (b / 2) : ℝ) ≤ (-a / 2) ∧
        (min (-a / 2) (b / 2) : ℝ) ≤ (b / 2) :=
      ⟨min_le_left _ _, min_le_right _ _⟩
    have hlo_gt_a : a < J.lower 0 := by
      have h1 := (abs_le.mp hJ_rad.1).1
      rw [hx0, sub_zero] at h1
      dsimp only at h1
      linarith
    have hup_lt_b : J.upper 0 < b := by
      have h2 := (abs_le.mp hJ_rad.2).2
      rw [hx0, sub_zero] at h2
      dsimp only at h2
      linarith
    have hint : (0 : ℝ) ∈ Ioo (J.lower 0) (J.upper 0) := by
      rcases hstr with h | ⟨hxa, hlo⟩ | ⟨hxb, hup⟩
      · rwa [hx0] at h
      · exact absurd (hx0.symm.trans hxa).symm ha.ne
      · exact absurd (hx0.symm.trans hxb).symm hb.ne'
    have hlo_neg : J.lower 0 < 0 := hint.1
    have hup_pos : 0 < J.upper 0 := hint.2
    rw [extFun_of_notMem hup_pos.ne', extFun_of_notMem hlo_neg.ne,
      heavisideStep_of_pos hup_pos, heavisideStep_of_nonpos hlo_neg.le, ite_eq_left hx0]
    simpa only [sub_zero, sub_self, abs_zero] using hε
  · have hnot0 : ¬ (0 : ℝ) ∈ Icc (J.lower 0) (J.upper 0) :=
      fun hp ↦ hx0 (hr₀ hπ₀ J hJ hp)
    rw [ite_eq_right hx0, sub_zero]
    rcases lt_or_ge (J.upper 0) 0 with hup_neg | hup_nonneg
    · have hlo_neg : J.lower 0 < 0 := (J.lower_lt_upper 0).trans hup_neg
      rw [extFun_of_notMem hup_neg.ne, extFun_of_notMem hlo_neg.ne,
        heavisideStep_of_nonpos hup_neg.le, heavisideStep_of_nonpos hlo_neg.le,
        sub_self, abs_zero]
      exact hε
    · have hlo_pos : 0 < J.lower 0 := by
        by_contra hle
        exact hnot0 ⟨not_lt.mp hle, hup_nonneg⟩
      have hup_pos : 0 < J.upper 0 := hlo_pos.trans (J.lower_lt_upper 0)
      rw [extFun_of_notMem hup_pos.ne', extFun_of_notMem hlo_pos.ne',
        heavisideStep_of_pos hup_pos, heavisideStep_of_pos hlo_pos,
        sub_self, abs_zero]
      exact hε

/-- For `a < 0 < b`, `R(x) = if x = 0 then 1 else 0` witnesses a straddling $\mathrm{BS}$-residual
sum with value `1` for `extFun heavisideStep {0}` on `{0}`. -/
theorem isStraddlingBSResidual_heaviside {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    IsStraddlingBSResidual (extFun heavisideStep ({0} : Set ℝ)) (ha.trans hb) ({0} : Set ℝ)
      (fun x ↦ if x = 0 then 1 else 0) 1 := by
  rw [isStraddlingBSResidual_def]
  exact ⟨isStraddlingResidualFunction_heaviside ha hb, isBasicallySummable_heaviside ha hb⟩

/-- For `a < 0 < b`, the zero-derivative real Cauchy residue formula (Section 3, Eq. (3.6))
applies directly to `heavisideStep`, yielding `heavisideStep b - heavisideStep a = 1` and zero
Kurzweil–Henstock integral for `extDeriv (fun _ ↦ 0) {0}`
(Section 4, Example 1, Eqs. (4.1)–(4.2), `main.tex:385-408`). -/
theorem heaviside_sub_eq_residual {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    heavisideStep b - heavisideStep a = 1 ∧
      HasHenstockIntervalIntegral (extDeriv (fun _ ↦ 0) ({0} : Set ℝ)) a b 0 := by
  have hres : IsStraddlingBSResidual heavisideStep (ha.trans hb) ({0} : Set ℝ)
      (fun x ↦ if x = 0 then 1 else 0) 1 := by
    rw [← extFun_heavisideStep]
    exact isStraddlingBSResidual_heaviside ha hb
  exact extFun_sub_eq_residual_of_deriv_eq_zero (ha.trans hb) isClosed_singleton ha.ne hb.ne'
    (fun x hx ↦ hasDerivWithinAt_heavisideStep hx) (fun _ _ ↦ rfl) hres

/-! ### Section 4, Example 2: `F(x) = 1 / x` (`a < 0 < b`, Eq. (4.3), `main.tex:409-429`) -/

private lemma hasDerivWithinAt_inv {a b x : ℝ} (hx : x ∈ Icc a b \ ({0} : Set ℝ)) :
    HasDerivWithinAt (fun t : ℝ ↦ 1 / t) (-(1 / x ^ 2)) (Icc a b \ ({0} : Set ℝ)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.2
  have hd' : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / x ^ 2)) x := by
    simpa only [one_div] using hd
  exact hd'.hasDerivWithinAt

/-- For `a < 0 < b`, `extDeriv (fun x ↦ -(1 / x^2)) {0}` has total Kurzweil–Henstock integral
`(a - b) / (a * b)` with respect to `assocIntervalFun (extFun (fun x ↦ 1 / x) {0})`
(Section 4, Example 2, `main.tex:409-416`). -/
theorem hasTotalKHIntegralWith_inv {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    HasTotalKHIntegralWith (extDeriv (fun x ↦ -(1 / x ^ 2)) ({0} : Set ℝ))
      (assocIntervalFun (extFun (fun x ↦ 1 / x) ({0} : Set ℝ))) (ha.trans hb) ({0} : Set ℝ)
      ((a - b) / (a * b)) := by
  have h1 := hasTotalKHIntegralWith_extDeriv (F := fun x : ℝ ↦ 1 / x)
    (f := fun x : ℝ ↦ -(1 / x ^ 2)) (ha.trans hb) isClosed_singleton ha.ne hb.ne'
    fun x hx ↦ hasDerivWithinAt_inv hx
  have heq : (1 / b - 1 / a : ℝ) = (a - b) / (a * b) := by
    field_simp [ha.ne, hb.ne']
  rwa [heq] at h1

/-- For `a < 0 < b`, `extDeriv (fun x ↦ -(1 / x^2)) {0}` is totally Kurzweil–Henstock integrable
to `(a - b) / (a * b)` on `[a, b]` with exceptional set `{0}`
(Section 4, Example 2, `main.tex:409-416`). -/
theorem hasTotalKHIntegral_inv {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    HasTotalKHIntegral (extDeriv (fun x ↦ -(1 / x ^ 2)) ({0} : Set ℝ))
      (ha.trans hb) ({0} : Set ℝ) ((a - b) / (a * b)) := by
  have h1 := hasTotalKHIntegral_extDeriv (F := fun x : ℝ ↦ 1 / x)
    (f := fun x : ℝ ↦ -(1 / x ^ 2)) (ha.trans hb) isClosed_singleton ha.ne hb.ne'
    fun x hx ↦ hasDerivWithinAt_inv hx
  have heq : (1 / b - 1 / a : ℝ) = (a - b) / (a * b) := by
    field_simp [ha.ne, hb.ne']
  rwa [heq] at h1

/-- For `a < 0 < b`, `extDeriv (fun x ↦ -(1 / x^2)) {0}` is not Henstock–Kurzweil integrable on
`[a, b]` (Section 4, Example 2, `main.tex:413-415`). -/
theorem not_henstockIntervalIntegrable_invDeriv {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ¬ HenstockIntervalIntegrable (extDeriv (fun x ↦ -(1 / x ^ 2)) ({0} : Set ℝ)) a b := by
  intro hHI
  let g : ℝ → ℝ := fun x ↦ -extDeriv (fun t ↦ -(1 / t ^ 2)) ({0} : Set ℝ) x
  have hgHI : HenstockIntervalIntegrable g a b := hHI.neg
  have hsub_uIcc : uIcc 0 b ⊆ uIcc a b := by
    rw [uIcc_of_le hb.le, uIcc_of_le (ha.trans hb).le]
    exact Icc_subset_Icc ha.le le_rfl
  have hg0 : HenstockIntervalIntegrable g 0 b := hgHI.mono_set hsub_uIcc
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := by
    intro x
    dsimp only [g]
    by_cases hx : x = 0
    · simp [hx]
    · rw [extDeriv_of_notMem hx, neg_neg]
      positivity
  have hg_meas : AEMeasurable (fun x : Fin 1 → ℝ ↦ g (x 0))
      (volume.restrict (intervalBox 0 b hb)) := by
    have hcont_ae : Measurable (fun x : Fin 1 → ℝ ↦ g (x 0)) := by
      have hg_eq : g = Set.indicator ({0} : Set ℝ)ᶜ (fun t : ℝ ↦ 1 / t ^ 2) := by
        ext t
        by_cases ht : t = 0
        · simp [g, ht]
        · simp [g, ht]
      rw [hg_eq]
      have hg_meas1 : Measurable (Set.indicator ({0} : Set ℝ)ᶜ (fun t : ℝ ↦ 1 / t ^ 2)) :=
        Measurable.indicator (measurable_const.div (measurable_id.pow_const 2))
          isClosed_singleton.isOpen_compl.measurableSet
      exact hg_meas1.comp (measurable_pi_apply 0)
    exact hcont_ae.aemeasurable
  have hg_box : Integrable (intervalBox 0 b hb) IntegrationParams.Henstock
      (fun x ↦ g (x 0)) BoxAdditiveMap.volume :=
    (henstockIntervalIntegrable_iff_of_lt hb).mp hg0
  have hg_lebesgue : IntervalIntegrable g volume 0 b := by
    rw [← integrableOn_intervalBox_iff hb]
    exact (BoxIntegral.integrable_iff_integrableOn_of_nonneg (l := IntegrationParams.Henstock)
      rfl hg_meas (fun x _ ↦ hg_nonneg (x 0))).mp hg_box
  let C : ℝ := ∫ x in (0 : ℝ)..b, g x
  have hcontra : ∃ n : ℕ, C < 1 / (b / (n + 2 : ℝ)) - 1 / b := by
    have htend : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) / b - 1 / b) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-(1 / b))
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const hb))
    obtain ⟨n, hn⟩ := (htend.eventually (eventually_gt_atTop C)).exists
    refine ⟨n, ?_⟩
    have heq : 1 / (b / (n + 2 : ℝ)) - 1 / b = (n + 2 : ℝ) / b - 1 / b := by
      field_simp [hb.ne']
    linarith
  obtain ⟨n, hn⟩ := hcontra
  set δ : ℝ := b / (n + 2 : ℝ)
  have hδ_pos : 0 < δ := div_pos hb (by positivity)
  have hδ_lt : δ < b := div_lt_self hb (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  have hge : ∫ x in δ..b, g x ≤ C := by
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] g := ae_of_all _ hg_nonneg
    exact intervalIntegral.integral_mono_interval hδ_pos.le hδ_lt.le le_rfl hnonneg hg_lebesgue
  have heval : ∫ x in δ..b, g x = 1 / δ - 1 / b := by
    have hg_cont : ContinuousOn g (uIcc δ b) := by
      rw [uIcc_of_le hδ_lt.le]
      have heq_on : EqOn g (fun t : ℝ ↦ 1 / t ^ 2) (Icc δ b) := fun t ht ↦ by
        have ht0 : t ≠ 0 := ne_of_gt (hδ_pos.trans_le ht.1)
        simp [g, ht0]
      refine (ContinuousOn.div continuousOn_const ((continuous_pow 2).continuousOn)
        fun t (ht : t ∈ Icc δ b) ↦ pow_ne_zero 2 (ne_of_gt (hδ_pos.trans_le ht.1))).congr
          fun t ht ↦ heq_on ht
    have hftc : ∫ x in δ..b, g x = -(1 / b) - -(1 / δ) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ -(1 / t))
        (fun x hx ↦ ?_) hg_cont.intervalIntegrable
      rw [uIcc_of_le hδ_lt.le] at hx
      have hx0 : x ∉ ({0} : Set ℝ) := ne_of_gt (hδ_pos.trans_le hx.1)
      have hd : HasDerivAt (fun t : ℝ ↦ -(1 / t)) (1 / x ^ 2) x := by
        have hd0 := (hasDerivAt_inv hx0).neg
        simpa only [one_div, neg_neg, Pi.neg_def] using hd0
      have hderiv_val : (1 / x ^ 2 : ℝ) = g x := by
        simp [g, hx0]
      rwa [← hderiv_val]
    rw [hftc]
    ring
  linarith

/-! ### Section 3 Cantor function example (`main.tex` L364–368) -/

/-- Auxiliary lemma: on any closed interval `[u, v]` disjoint from `cantorSet`,
`TauCeti.cantorFunction` is constant (`F v = F u`). -/
private lemma cantorFunction_eq_on_interval_disjoint {u v : ℝ} (huv : u ≤ v)
    (hsub : Icc u v ⊆ cantorSetᶜ) :
    TauCeti.cantorFunction v = TauCeti.cantorFunction u := by
  rcases huv.eq_or_lt with rfl | huv_lt
  · rfl
  · have hderiv : ∀ x ∈ Icc u v, HasDerivWithinAt TauCeti.cantorFunction 0 (Icc u v) x :=
      fun x hx ↦ (TauCeti.hasDerivAt_cantorFunction_of_notMem (hsub hx)).hasDerivWithinAt
    have hdiff : DifferentiableOn ℝ TauCeti.cantorFunction (Icc u v) :=
      fun x hx ↦ (hderiv x hx).differentiableWithinAt
    have hfderiv0 : ∀ x ∈ Icc u v, fderivWithin ℝ TauCeti.cantorFunction (Icc u v) x = 0 := by
      intro x hx
      have huniq := uniqueDiffOn_Icc huv_lt x hx
      rw [(hderiv x hx).hasFDerivWithinAt.fderivWithin huniq]
      ext
      simp
    exact (convex_Icc u v).is_const_of_fderivWithin_eq_zero hdiff hfderiv0
      ⟨huv_lt.le, le_rfl⟩ ⟨le_rfl, huv_lt.le⟩

/-- Gauge avoiding `cantorSet` on boxes whose tag lies outside `cantorSet`: since `cantorSet` is
closed, every box in a subordinate partition intersecting `cantorSet` must be tagged in
`cantorSet`. -/
private lemma exists_gauge_cantorSet :
    ∃ r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ),
      ∀ {a b : ℝ} {hab : a < b} {π : TaggedPrepartition (intervalBox a b hab)},
        IntegrationParams.Henstock.MemBaseSet (intervalBox a b hab) 0 r π →
        ∀ J ∈ π, (∃ y ∈ cantorSet, y ∈ Icc (J.lower 0) (J.upper 0)) → π.tag J 0 ∈ cantorSet := by
  classical
  have hopen : ∀ x ∉ cantorSet, ∃ δ : ℝ, 0 < δ ∧ ∀ y, |y - x| ≤ δ → y ∉ cantorSet := by
    intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_cantorSet.isOpen_compl x hx
    exact ⟨δ / 2, half_pos hδ, fun y hy ↦
      hball ((Metric.mem_ball.mpr (by simpa [Real.dist_eq] using hy.trans_lt (half_lt_self hδ))))⟩
  choose δ hδ_pos hδ_compl using hopen
  let r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ) := fun x ↦
    if hx : x 0 ∈ cantorSet then ⟨1, zero_lt_one⟩
    else ⟨δ (x 0) hx, hδ_pos (x 0) hx⟩
  refine ⟨r, fun {a b hab π} hπ J hJ ⟨y, hyC, hyJ⟩ ↦ ?_⟩
  by_contra hnotC
  have hsub := box_subset_closedBall hπ.isSubordinate hJ
  have hr_val : (r (π.tag J) : ℝ) = δ (π.tag J 0) hnotC := by
    change ((if hx : π.tag J 0 ∈ cantorSet then (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ))
      else ⟨δ (π.tag J 0) hx, hδ_pos (π.tag J 0) hx⟩ : Set.Ioi (0 : ℝ)) : ℝ) =
      δ (π.tag J 0) hnotC
    rw [dite_eq_right hnotC]
  have h1 := abs_le.mp (hsub.1.trans_eq hr_val)
  have h2 := abs_le.mp (hsub.2.trans_eq hr_val)
  have hy_dist : |y - π.tag J 0| ≤ δ (π.tag J 0) hnotC :=
    abs_le.mpr ⟨h1.1.trans (sub_le_sub_right hyJ.1 _), (sub_le_sub_right hyJ.2 _).trans h2.2⟩
  exact hδ_compl (π.tag J 0) hnotC y hy_dist hyC

/-- On any interval `[a, b]` with `a < 0` and `1 < b`, the associated interval function of
`TauCeti.cantorFunction` is basically summable to `1` on `cantorSet`. -/
theorem isBasicallySummable_cantorFunction {a b : ℝ} (ha : a < 0) (hb : 1 < b) :
    IsBasicallySummable (assocIntervalFun TauCeti.cantorFunction) (ha.trans (zero_lt_one.trans hb))
      cantorSet 1 := by
  classical
  rw [isBasicallySummable_def]
  intro ε hε
  obtain ⟨r₀, hr₀⟩ := exists_gauge_cantorSet
  refine ⟨r₀, fun π hπ hπp ↦ ?_⟩
  have hcompl0 : intervalSum (assocIntervalFun TauCeti.cantorFunction)
      (restrictTags π cantorSetᶜ) = 0 := by
    rw [intervalSum_def, restrictTags_boxes]
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    rw [Finset.mem_filter] at hJ
    have hdisj : Icc (J.lower 0) (J.upper 0) ⊆ cantorSetᶜ := fun y hy ↦ fun hyC ↦
      hJ.2 (hr₀ hπ J hJ.1 ⟨y, hyC, hy⟩)
    simp only [assocIntervalFun_apply]
    rw [cantorFunction_eq_on_interval_disjoint (J.lower_le_upper 0) hdisj, sub_self]
  have hsplit := intervalSum_restrictTags_add_compl (assocIntervalFun TauCeti.cantorFunction)
    π cantorSet
  have htot := intervalSum_assocIntervalFun_eq_sub (ha.trans (zero_lt_one.trans hb))
    TauCeti.cantorFunction hπp
  rw [hcompl0, add_zero, htot, TauCeti.cantorFunction_of_one_le hb.le,
    TauCeti.cantorFunction_of_nonpos ha.le, sub_zero] at hsplit
  rw [hsplit, sub_self, abs_zero]
  exact hε

/-- For `a < 0` and `1 < b`, `extDeriv (fun _ ↦ 0) cantorSet` has total Kurzweil–Henstock
integral `1` with respect to `assocIntervalFun TauCeti.cantorFunction` on `[a, b]`. -/
theorem hasTotalKHIntegralWith_cantorFunction {a b : ℝ} (ha : a < 0) (hb : 1 < b) :
    HasTotalKHIntegralWith (extDeriv (fun _ ↦ 0) cantorSet)
      (assocIntervalFun TauCeti.cantorFunction) (ha.trans (zero_lt_one.trans hb)) cantorSet 1 := by
  classical
  rw [hasTotalKHIntegralWith_def]
  intro ε hε
  obtain ⟨r₀, hr₀⟩ := exists_gauge_cantorSet
  refine ⟨r₀, fun π hπ hπp ↦ ?_⟩
  have hH : π.IsHenstock := hπ.isHenstock rfl
  have hrie0 : riemannSum (extDeriv (fun _ ↦ 0) cantorSet) π = 0 := by
    rw [riemannSum_eq_sum]
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    by_cases hx : π.tag J 0 ∈ cantorSet <;> simp [hx]
  have hsdiff0 : intervalSum (assocIntervalFun TauCeti.cantorFunction)
      (restrictTags π (Icc a b \ cantorSet)) = 0 := by
    rw [restrictTags_sdiff_eq_compl hH cantorSet, intervalSum_def, restrictTags_boxes]
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    rw [Finset.mem_filter] at hJ
    have hdisj : Icc (J.lower 0) (J.upper 0) ⊆ cantorSetᶜ := fun y hy ↦ fun hyC ↦
      hJ.2 (hr₀ hπ J hJ.1 ⟨y, hyC, hy⟩)
    simp only [assocIntervalFun_apply]
    rw [cantorFunction_eq_on_interval_disjoint (J.lower_le_upper 0) hdisj, sub_self]
  have htot : intervalSum (assocIntervalFun TauCeti.cantorFunction) π = 1 := by
    rw [intervalSum_assocIntervalFun_eq_sub (ha.trans (zero_lt_one.trans hb))
      TauCeti.cantorFunction hπp, TauCeti.cantorFunction_of_one_le hb.le,
      TauCeti.cantorFunction_of_nonpos ha.le, sub_zero]
  rw [hrie0, hsdiff0, sub_zero, abs_zero]
  exact ⟨hε, htot⟩

/-- For `a < 0` and `1 < b`, `extDeriv (fun _ ↦ 0) cantorSet` is totally Kurzweil–Henstock
integrable to `1` on `[a, b]` with exceptional set `cantorSet`. -/
theorem hasTotalKHIntegral_cantorFunction {a b : ℝ} (ha : a < 0) (hb : 1 < b) :
    HasTotalKHIntegral (extDeriv (fun _ ↦ 0) cantorSet)
      (ha.trans (zero_lt_one.trans hb)) cantorSet 1 := by
  rw [hasTotalKHIntegral_def]
  refine ⟨assocIntervalFun TauCeti.cantorFunction, ?_, hasTotalKHIntegralWith_cantorFunction ha hb⟩
  refine ⟨intervalBox a b (ha.trans (zero_lt_one.trans hb)), le_rfl, ?_⟩
  simp [assocIntervalFun_apply, TauCeti.cantorFunction_of_one_le hb.le,
    TauCeti.cantorFunction_of_nonpos ha.le]

/-- Because `TauCeti.cantorFunction` is continuous on the real line, `R ≡ 0` is a residual
function on `[a, b]` (hence also a straddling residual function). -/
theorem isResidualFunction_cantorFunction {a b : ℝ} (hab : a < b) :
    IsResidualFunction TauCeti.cantorFunction hab (fun _ ↦ 0) := by
  rw [isResidualFunction_def]
  intro ε hε
  have hcont : ∀ x : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ℝ, |y - x| ≤ δ → |TauCeti.cantorFunction y - TauCeti.cantorFunction x| < ε / 2 := by
    intro x
    have hcx := Metric.continuousAt_iff.mp (TauCeti.continuous_cantorFunction.continuousAt (x := x))
      (ε / 2) (half_pos hε)
    obtain ⟨δ, hδ, hball⟩ := hcx
    refine ⟨δ / 2, half_pos hδ, fun y hy ↦ ?_⟩
    simpa only [Real.dist_eq] using
      hball (by simpa only [Real.dist_eq] using hy.trans_lt (half_lt_self hδ))
  choose δ hδ_pos hδ_ball using hcont
  let r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ) := fun x ↦ ⟨δ (x 0), hδ_pos (x 0)⟩
  refine ⟨r, fun π hπ _ J hJ ↦ ?_⟩
  have hsub := box_subset_closedBall hπ.isSubordinate hJ
  have hlo : |TauCeti.cantorFunction (J.lower 0) - TauCeti.cantorFunction (π.tag J 0)| < ε / 2 :=
    hδ_ball (π.tag J 0) (J.lower 0) hsub.1
  have hup : |TauCeti.cantorFunction (J.upper 0) - TauCeti.cantorFunction (π.tag J 0)| < ε / 2 :=
    hδ_ball (π.tag J 0) (J.upper 0) hsub.2
  have hid : TauCeti.cantorFunction (J.upper 0) - TauCeti.cantorFunction (J.lower 0) - 0 =
      (TauCeti.cantorFunction (J.upper 0) - TauCeti.cantorFunction (π.tag J 0)) -
        (TauCeti.cantorFunction (J.lower 0) - TauCeti.cantorFunction (π.tag J 0)) := by
    ring
  rw [hid]
  exact (abs_sub _ _).trans_lt (by linarith)

/-- Straddling residual function `R ≡ 0` for `TauCeti.cantorFunction` on `[a, b]`. -/
theorem isStraddlingResidualFunction_cantorFunction {a b : ℝ} (hab : a < b) :
    IsStraddlingResidualFunction TauCeti.cantorFunction hab (fun _ ↦ 0) :=
  (isResidualFunction_cantorFunction hab).isStraddlingResidualFunction

/-- For `a < 0` and `1 < b`, `TauCeti.cantorFunction` has a straddling $\mathrm{BS}$-residual sum
with `R ≡ 0` and value `1` on `cantorSet`. -/
theorem isStraddlingBSResidual_cantorFunction {a b : ℝ} (ha : a < 0) (hb : 1 < b) :
    IsStraddlingBSResidual TauCeti.cantorFunction (ha.trans (zero_lt_one.trans hb))
      cantorSet (fun _ ↦ 0) 1 := by
  rw [isStraddlingBSResidual_def]
  exact ⟨isStraddlingResidualFunction_cantorFunction _, isBasicallySummable_cantorFunction ha hb⟩

/-- The Kurzweil–Henstock integral of `extDeriv (fun _ ↦ 0) cantorSet` on `[a, b]` is `0`. -/
theorem hasHenstockIntervalIntegral_cantorFunction_deriv {a b : ℝ} :
    HasHenstockIntervalIntegral (extDeriv (fun _ ↦ 0) cantorSet) a b 0 := by
  have hzero : extDeriv (fun _ ↦ 0) cantorSet = 0 := by
    ext x
    by_cases hx : x ∈ cantorSet <;> simp [hx]
  rw [hzero]
  exact hasHenstockIntervalIntegral_zero a b

/-- For `a < 0` and `1 < b`, instantiating the real Cauchy residue formula on
`TauCeti.cantorFunction` gives the Kurzweil–Henstock integral
`(cantorFunction b - cantorFunction a) - 1` for `extDeriv (fun _ ↦ 0) cantorSet` on `[a, b]`. -/
theorem hasHenstockIntervalIntegral_cantorFunction_extDeriv_eq {a b : ℝ} (ha : a < 0) (hb : 1 < b) :
    HasHenstockIntervalIntegral (extDeriv (fun _ ↦ 0) cantorSet) a b
      ((TauCeti.cantorFunction b - TauCeti.cantorFunction a) - 1) :=
  extFun_sub_eq_of_isStraddlingBSResidual (ha.trans (zero_lt_one.trans hb)) isClosed_cantorSet
    (fun h ↦ ha.not_ge (cantorSet_subset_unitInterval h).1)
    (fun h ↦ hb.not_ge (cantorSet_subset_unitInterval h).2)
    (fun _ hx ↦ (TauCeti.hasDerivAt_cantorFunction_of_notMem hx.2).hasDerivWithinAt)
    (isStraddlingBSResidual_cantorFunction ha hb)

/-- For `a < 0` and `1 < b`, the zero-derivative real Cauchy residue formula applies directly to
`TauCeti.cantorFunction`, yielding `cantorFunction b - cantorFunction a = 1` and zero
Kurzweil–Henstock integral for `extDeriv (fun _ ↦ 0) cantorSet`. -/
theorem cantorFunction_sub_eq_residual {a b : ℝ} (ha : a < 0) (hb : 1 < b) :
    TauCeti.cantorFunction b - TauCeti.cantorFunction a = 1 ∧
      HasHenstockIntervalIntegral (extDeriv (fun _ ↦ 0) cantorSet) a b 0 :=
  extFun_sub_eq_residual_of_deriv_eq_zero (ha.trans (zero_lt_one.trans hb)) isClosed_cantorSet
    (fun h ↦ ha.not_ge (cantorSet_subset_unitInterval h).1)
    (fun h ↦ hb.not_ge (cantorSet_subset_unitInterval h).2)
    (fun _ hx ↦ (TauCeti.hasDerivAt_cantorFunction_of_notMem hx.2).hasDerivWithinAt)
    (fun _ _ ↦ rfl) (isStraddlingBSResidual_cantorFunction ha hb)

/-! ### Compiled-source discrepancy counterexamples (`README.md#formalization-notes`) -/

/-- Taking `f ≡ 0` on `[-1, 1]` with `E = {0}` and
`Φ = assocIntervalFun (fun x ↦ if x ≤ 0 then 0 else c)` yields
`HasTotalKHIntegral (fun _ ↦ 0) _ {0} c` for every `c ≠ 0`
(Section 3, Definition 1, `main.tex:170-186`). -/
theorem hasTotalKHIntegral_zero_arbitrary {c : ℝ} (hc : c ≠ 0) :
    HasTotalKHIntegral (fun _ ↦ 0) (by norm_num : (-1 : ℝ) < 1) ({0} : Set ℝ) c := by
  classical
  let F : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else c
  rw [hasTotalKHIntegral_def]
  refine ⟨assocIntervalFun F, ?_, ?_⟩
  · refine ⟨intervalBox (-1) 1 (by norm_num), le_rfl, ?_⟩
    simp [F, assocIntervalFun_apply, ite_eq_right, hc]
  · rw [hasTotalKHIntegralWith_def]
    intro ε hε
    obtain ⟨r₀, hr₀⟩ := not_mem_of_gauge_singleton 0
    refine ⟨r₀, fun π hπ hπp ↦ ?_⟩
    have hH : π.IsHenstock := hπ.isHenstock rfl
    have hrie0 : riemannSum (fun _ ↦ (0 : ℝ)) π = 0 := by
      rw [riemannSum_eq_sum]
      exact Finset.sum_eq_zero fun J _ ↦ by simp
    have hsdiff0 : intervalSum (assocIntervalFun F) (restrictTags π (Icc (-1) 1 \ {0})) = 0 := by
      rw [restrictTags_sdiff_eq_compl hH ({0} : Set ℝ), intervalSum_def, restrictTags_boxes]
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      rw [Finset.mem_filter] at hJ
      have hnot0 : ¬ (0 : ℝ) ∈ Icc (J.lower 0) (J.upper 0) :=
        fun hp ↦ hJ.2 (hr₀ hπ J hJ.1 hp)
      simp only [assocIntervalFun_apply, F]
      rcases lt_or_ge (J.upper 0) 0 with hup | hup
      · have hlo : J.lower 0 < 0 := (J.lower_lt_upper 0).trans hup
        rw [ite_eq_left hup.le, ite_eq_left hlo.le, sub_self]
      · have hlo : 0 < J.lower 0 := by
          by_contra hle
          exact hnot0 ⟨not_lt.mp hle, hup⟩
        have hup' : 0 < J.upper 0 := hlo.trans (J.lower_lt_upper 0)
        rw [ite_eq_right hup'.not_ge, ite_eq_right hlo.not_ge, sub_self]
    have htot : intervalSum (assocIntervalFun F) π = c := by
      rw [intervalSum_assocIntervalFun_eq_sub (by norm_num : (-1 : ℝ) < 1) F hπp]
      simp [F]
    rw [hrie0, hsdiff0, sub_zero, abs_zero]
    exact ⟨hε, htot⟩

/-- When `HasTotalKHIntegral` and `IsBasicallySummable` are not tied to the same interval function
`Φ`, one can have `f ≡ 0`, `Im = 1`, `Re = 0` (`Φ = 0`), while
`¬ HasHenstockIntervalIntegral f (-1) 1 1` (Section 3, Lemma 1, `main.tex:228-238`). -/
theorem not_lemma1_unbound_phi :
    ∃ (f : ℝ → ℝ) (Φ : Box (Fin 1) → ℝ) (Im Re : ℝ),
      HasTotalKHIntegral f (by norm_num : (-1 : ℝ) < 1) ({0} : Set ℝ) Im ∧
      IsBasicallySummable Φ (by norm_num : (-1 : ℝ) < 1) ({0} : Set ℝ) Re ∧
      ¬ HasHenstockIntervalIntegral f (-1) 1 (Im - Re) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, 1, 0, hasTotalKHIntegral_zero_arbitrary one_ne_zero, ?_, ?_⟩
  · rw [isBasicallySummable_def]
    intro ε hε
    refine ⟨fun _ ↦ ⟨1, zero_lt_one⟩, fun _ _ _ ↦ ?_⟩
    simp [intervalSum_def, hε]
  · intro hHI
    have h0 : HasHenstockIntervalIntegral (fun _ ↦ (0 : ℝ)) (-1) 1 0 :=
      hasHenstockIntervalIntegral_zero (-1) 1
    have heq := hHI.unique h0
    norm_num at heq

/-- Constructing a Henstock tagged partition of `intervalBox u v huv` with a single box tagged at
`t ∈ [u, v]` whenever `v - u ≤ r (fun _ ↦ t)`. -/
private def singleTaggedPartition {u v : ℝ} (huv : u < v) (t : ℝ) (ht : t ∈ Icc u v) :
    TaggedPrepartition (intervalBox u v huv) :=
  TaggedPrepartition.single (intervalBox u v huv) (intervalBox u v huv) le_rfl (fun _ ↦ t)
    (mem_Icc_intervalBox.mpr ht)

private lemma singleTaggedPartition_memBaseSet {u v : ℝ} (huv : u < v) (t : ℝ)
    (ht : t ∈ Icc u v) {r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ)}
    (hr : v - u ≤ (r (fun _ ↦ t) : ℝ)) :
    IntegrationParams.Henstock.MemBaseSet (intervalBox u v huv) 0 r
      (singleTaggedPartition huv t ht) := by
  refine ⟨fun J hJ x hx ↦ ?_, fun _ J hJ ↦ ?_, fun hD ↦ Bool.noConfusion hD,
    fun hD ↦ Bool.noConfusion hD⟩
  · dsimp only [singleTaggedPartition] at hJ ⊢
    rw [TaggedPrepartition.mem_single] at hJ
    subst hJ
    rw [TaggedPrepartition.single_tag, Metric.mem_closedBall,
      dist_pi_le_iff (r (fun _ ↦ t)).2.le]
    intro i
    rw [Fin.eq_zero i]
    have hxIcc := mem_Icc_intervalBox.mp hx
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [ht.1, ht.2, hxIcc.1, hxIcc.2]
  · dsimp only [singleTaggedPartition] at hJ ⊢
    rw [TaggedPrepartition.mem_single] at hJ
    subst hJ
    rw [TaggedPrepartition.single_tag]
    exact mem_Icc_intervalBox.mpr ht

/-- Gluing a Henstock `rL`-partition on `[a, c]`, a single-box Henstock partition on `[c, d]`
tagged at `t ∈ [c, d]` (`d - c ≤ r t`), and a Henstock `rR`-partition on `[d, b]` into a single
Henstock `r`-partition of `[a, b]` when `rL ≤ r` and `rR ≤ r`. -/
private lemma exists_three_piece_partition {a c d b : ℝ} (hac : a < c) (hcd : c < d) (hdb : d < b)
    (t : ℝ) (ht : t ∈ Icc c d) (r rL rR : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ))
    (hrL : ∀ x, rL x ≤ r x) (hrR : ∀ x, rR x ≤ r x)
    (hr : d - c ≤ (r (fun _ ↦ t) : ℝ)) :
    ∃ π : TaggedPrepartition (intervalBox a b (hac.trans (hcd.trans hdb))),
      IntegrationParams.Henstock.MemBaseSet (intervalBox a b (hac.trans (hcd.trans hdb))) 0 r π ∧
      π.IsPartition ∧
      intervalBox c d hcd ∈ π ∧
      π.tag (intervalBox c d hcd) 0 = t ∧
      (∀ J ∈ π, J ≤ intervalBox a c hac ∨ J = intervalBox c d hcd ∨ J ≤ intervalBox d b hdb) ∧
      (∀ J ∈ π, J ≤ intervalBox d b hdb →
        ∀ x ∈ Box.Icc J, dist x (π.tag J) ≤ (rR (π.tag J) : ℝ)) := by
  classical
  let Iab := intervalBox a b (hac.trans (hcd.trans hdb))
  let Iac := intervalBox a c hac
  let Icb := intervalBox c b (hcd.trans hdb)
  let Icd := intervalBox c d hcd
  let Idb := intervalBox d b hdb
  obtain ⟨πL, hπL_base, hπL_part⟩ := IntegrationParams.Henstock.exists_memBaseSet_isPartition
    Iac (le_refl Iac.distortion) rL
  obtain ⟨πR, hπR_base, hπR_part⟩ := IntegrationParams.Henstock.exists_memBaseSet_isPartition
    Idb (le_refl Idb.distortion) rR
  let πM := singleTaggedPartition hcd t ht
  have hπM_base : IntegrationParams.Henstock.MemBaseSet Icd 0 r πM :=
    singleTaggedPartition_memBaseSet hcd t ht hr
  have hπM_part : πM.IsPartition := TaggedPrepartition.isPartition_single _
  have hπL_base_r : IntegrationParams.Henstock.MemBaseSet Iac 0 r πL :=
    ⟨hπL_base.isSubordinate.mono' fun x _ ↦ hrL _, fun hH ↦ hπL_base.isHenstock hH,
      fun hD ↦ Bool.noConfusion hD, fun hD ↦ Bool.noConfusion hD⟩
  have hπR_base_r : IntegrationParams.Henstock.MemBaseSet Idb 0 r πR :=
    ⟨hπR_base.isSubordinate.mono' fun x _ ↦ hrR _, fun hH ↦ hπR_base.isHenstock hH,
      fun hD ↦ Bool.noConfusion hD, fun hD ↦ Bool.noConfusion hD⟩
  let pR_split : Prepartition Icb := Prepartition.split Icb 0 d
  have hpR_split : pR_split.IsPartition := Prepartition.isPartitionSplit Icb 0 d
  have hcb_lo : Icb.splitLower 0 d = (Icd : WithBot (Box (Fin 1))) :=
    splitLower_intervalBox hcd hdb
  have hcb_up : Icb.splitUpper 0 d = (Idb : WithBot (Box (Fin 1))) :=
    splitUpper_intervalBox hcd hdb
  let πcb : TaggedPrepartition Icb := pR_split.biUnionTagged fun J ↦
    if h1 : J = Icd then h1 ▸ πM else if h2 : J = Idb then h2 ▸ πR else
      TaggedPrepartition.single J J le_rfl J.upper J.upper_mem_Icc
  have hJ_cb : ∀ J ∈ pR_split, J = Icd ∨ J = Idb := by
    intro J hJ
    rw [Prepartition.mem_split_iff, hcb_lo, hcb_up] at hJ
    rcases hJ with h | h
    · exact Or.inl (WithBot.coe_inj.mp h)
    · exact Or.inr (WithBot.coe_inj.mp h)
  have hIcd_mem_pR : Icd ∈ pR_split := by
    rw [Prepartition.mem_split_iff, hcb_lo]
    exact Or.inl rfl
  have hIdb_mem_pR : Idb ∈ pR_split := by
    rw [Prepartition.mem_split_iff, hcb_up]
    exact Or.inr rfl
  have hcb_sub (J : Box (Fin 1)) (hJ : J ∈ pR_split) :
      IntegrationParams.Henstock.MemBaseSet J 0 r
        (if h1 : J = Icd then h1 ▸ πM else if h2 : J = Idb then h2 ▸ πR else
          TaggedPrepartition.single J J le_rfl J.upper J.upper_mem_Icc) ∧
      (if h1 : J = Icd then h1 ▸ πM else if h2 : J = Idb then h2 ▸ πR else
        TaggedPrepartition.single J J le_rfl J.upper J.upper_mem_Icc).IsPartition := by
    rcases hJ_cb J hJ with rfl | rfl
    · simp only [dite_true]
      exact ⟨hπM_base, hπM_part⟩
    · have hne : Idb ≠ Icd := fun heq ↦ by
        have hlo : Idb.lower 0 = Icd.lower 0 := congrArg (fun B ↦ Box.lower B 0) heq
        simp only [Idb, Icd, intervalBox_lower] at hlo
        linarith
      simp only [dite_eq_right hne, dite_true]
      exact ⟨hπR_base_r, hπR_part⟩
  have hπcb_base : IntegrationParams.Henstock.MemBaseSet Icb 0 r πcb :=
    ⟨TaggedPrepartition.isSubordinate_biUnionTagged.2 fun J hJ ↦ (hcb_sub J hJ).1.1,
      fun hH ↦ TaggedPrepartition.isHenstock_biUnionTagged.2 fun J hJ ↦ (hcb_sub J hJ).1.2 hH,
      fun hD ↦ Bool.noConfusion hD, fun hD ↦ Bool.noConfusion hD⟩
  have hπcb_part : πcb.IsPartition :=
    hpR_split.biUnionTagged fun K hK ↦ (hcb_sub K hK).2
  let p_split : Prepartition Iab := Prepartition.split Iab 0 c
  have hp_split : p_split.IsPartition := Prepartition.isPartitionSplit Iab 0 c
  have hab_lo : Iab.splitLower 0 c = (Iac : WithBot (Box (Fin 1))) :=
    splitLower_intervalBox hac (hcd.trans hdb)
  have hab_up : Iab.splitUpper 0 c = (Icb : WithBot (Box (Fin 1))) :=
    splitUpper_intervalBox hac (hcd.trans hdb)
  have hJ_ab : ∀ J ∈ p_split, J = Iac ∨ J = Icb := by
    intro J hJ
    rw [Prepartition.mem_split_iff, hab_lo, hab_up] at hJ
    rcases hJ with h | h
    · exact Or.inl (WithBot.coe_inj.mp h)
    · exact Or.inr (WithBot.coe_inj.mp h)
  have hIac_mem_p : Iac ∈ p_split := by
    rw [Prepartition.mem_split_iff, hab_lo]
    exact Or.inl rfl
  have hIcb_mem_p : Icb ∈ p_split := by
    rw [Prepartition.mem_split_iff, hab_up]
    exact Or.inr rfl
  have hcb_ne_ac : Icb ≠ Iac := fun heq ↦ by
    have hlo : Icb.lower 0 = Iac.lower 0 := congrArg (fun B ↦ Box.lower B 0) heq
    simp only [Icb, Iac, intervalBox_lower] at hlo
    linarith
  let π : TaggedPrepartition Iab := p_split.biUnionTagged fun J ↦
    if h1 : J = Iac then h1 ▸ πL else if h2 : J = Icb then h2 ▸ πcb else
      TaggedPrepartition.single J J le_rfl J.upper J.upper_mem_Icc
  have hIcd_mem_πcb : Icd ∈ πcb := by
    rw [Prepartition.mem_biUnionTagged]
    refine ⟨Icd, hIcd_mem_pR, ?_⟩
    simp only [dite_true]
    exact (TaggedPrepartition.mem_single le_rfl _).mpr rfl
  have hIcd_tag_πcb : πcb.tag Icd = fun _ ↦ t := by
    have hmemM : Icd ∈ (if h1 : Icd = Icd then h1 ▸ πM else if h2 : Icd = Idb then h2 ▸ πR else
        TaggedPrepartition.single Icd Icd le_rfl Icd.upper Icd.upper_mem_Icc) := by
      simp only [dite_true]
      exact (TaggedPrepartition.mem_single le_rfl _).mpr rfl
    rw [Prepartition.tag_biUnionTagged pR_split hIcd_mem_pR hmemM]
    simp only [dite_true, πM, singleTaggedPartition, TaggedPrepartition.single_tag]
  have hIcd_mem_π : Icd ∈ π := by
    rw [Prepartition.mem_biUnionTagged]
    refine ⟨Icb, hIcb_mem_p, ?_⟩
    simp only [dite_eq_right hcb_ne_ac, dite_true]
    exact hIcd_mem_πcb
  have hIcd_tag_π : π.tag Icd 0 = t := by
    have hmem_cb : Icd ∈ (if h1 : Icb = Iac then h1 ▸ πL else if h2 : Icb = Icb then h2 ▸ πcb else
        TaggedPrepartition.single Icb Icb le_rfl Icb.upper Icb.upper_mem_Icc) := by
      simp only [dite_eq_right hcb_ne_ac, dite_true]
      exact hIcd_mem_πcb
    rw [Prepartition.tag_biUnionTagged p_split hIcb_mem_p hmem_cb]
    simp only [dite_eq_right hcb_ne_ac, dite_true, hIcd_tag_πcb]
  have hmem_cases : ∀ J ∈ π,
      (J ∈ πL ∧ π.tag J = πL.tag J ∧ J ≤ Iac) ∨
      J = Icd ∨
      (J ∈ πR ∧ π.tag J = πR.tag J ∧ J ≤ Idb) := by
    intro J hJ
    rw [Prepartition.mem_biUnionTagged] at hJ
    rcases hJ with ⟨A, hA, hJA⟩
    rcases hJ_ab A hA with rfl | rfl
    · simp only [dite_true] at hJA
      refine Or.inl ⟨hJA, ?_, πL.le_of_mem' J hJA⟩
      have hmemL : J ∈ (if h1 : Iac = Iac then h1 ▸ πL else if h2 : Iac = Icb then h2 ▸ πcb else
          TaggedPrepartition.single Iac Iac le_rfl Iac.upper Iac.upper_mem_Icc) := by
        simpa only [dite_true] using hJA
      rw [Prepartition.tag_biUnionTagged p_split hIac_mem_p hmemL]
      simp only [dite_true]
    · simp only [dite_eq_right hcb_ne_ac, dite_true] at hJA
      have hJA_raw := hJA
      rw [Prepartition.mem_biUnionTagged] at hJA
      rcases hJA with ⟨B, hB, hJB⟩
      have htagA : π.tag J = πcb.tag J := by
        have hmem_cb : J ∈ (if h1 : Icb = Iac then h1 ▸ πL else
            if h2 : Icb = Icb then h2 ▸ πcb else
              TaggedPrepartition.single Icb Icb le_rfl Icb.upper Icb.upper_mem_Icc) := by
          simpa only [dite_eq_right hcb_ne_ac, dite_true] using hJA_raw
        rw [Prepartition.tag_biUnionTagged p_split hIcb_mem_p hmem_cb]
        simp only [dite_eq_right hcb_ne_ac, dite_true]
      rcases hJ_cb B hB with rfl | rfl
      · simp only [dite_true, πM, singleTaggedPartition, TaggedPrepartition.mem_single] at hJB
        exact Or.inr (Or.inl hJB)
      · have hne : Idb ≠ Icd := fun heq ↦ by
          have hlo : Idb.lower 0 = Icd.lower 0 := congrArg (fun X ↦ Box.lower X 0) heq
          simp only [Idb, Icd, intervalBox_lower] at hlo
          linarith
        simp only [dite_eq_right hne, dite_true] at hJB
        refine Or.inr (Or.inr ⟨hJB, ?_, πR.le_of_mem' J hJB⟩)
        rw [htagA]
        have hmemR : J ∈ (if h1 : Idb = Icd then h1 ▸ πM else if h2 : Idb = Idb then h2 ▸ πR else
            TaggedPrepartition.single Idb Idb le_rfl Idb.upper Idb.upper_mem_Icc) := by
          simpa only [dite_eq_right hne, dite_true] using hJB
        rw [Prepartition.tag_biUnionTagged pR_split hIdb_mem_pR hmemR]
        simp only [dite_eq_right hne, dite_true]
  have hab_sub (J : Box (Fin 1)) (hJ : J ∈ p_split) :
      IntegrationParams.Henstock.MemBaseSet J 0 r
        (if h1 : J = Iac then h1 ▸ πL else if h2 : J = Icb then h2 ▸ πcb else
          TaggedPrepartition.single J J le_rfl J.upper J.upper_mem_Icc) ∧
      (if h1 : J = Iac then h1 ▸ πL else if h2 : J = Icb then h2 ▸ πcb else
        TaggedPrepartition.single J J le_rfl J.upper J.upper_mem_Icc).IsPartition := by
    rcases hJ_ab J hJ with rfl | rfl
    · simp only [dite_true]
      exact ⟨hπL_base_r, hπL_part⟩
    · simp only [dite_eq_right hcb_ne_ac, dite_true]
      exact ⟨hπcb_base, hπcb_part⟩
  refine ⟨π, ?_, ?_, hIcd_mem_π, hIcd_tag_π, ?_, ?_⟩
  · exact ⟨TaggedPrepartition.isSubordinate_biUnionTagged.2 fun J hJ ↦ (hab_sub J hJ).1.1,
      fun hH ↦ TaggedPrepartition.isHenstock_biUnionTagged.2 fun J hJ ↦ (hab_sub J hJ).1.2 hH,
      fun hD ↦ Bool.noConfusion hD, fun hD ↦ Bool.noConfusion hD⟩
  · exact hp_split.biUnionTagged fun J hJ ↦ (hab_sub J hJ).2
  · intro J hJ
    rcases hmem_cases J hJ with ⟨_, _, hle⟩ | hEq | ⟨_, _, hle⟩
    · exact Or.inl hle
    · exact Or.inr (Or.inl hEq)
    · exact Or.inr (Or.inr hle)
  · intro J hJ hle x hx
    rcases hmem_cases J hJ with ⟨_, _, hleL⟩ | rfl | ⟨hJR, htag, _⟩
    · exfalso
      have hupL : J.upper 0 ≤ Iac.upper 0 := (Box.le_iff_bounds.mp hleL).2 0
      have hloR : Idb.lower 0 ≤ J.lower 0 := (Box.le_iff_bounds.mp hle).1 0
      simp only [Iac, Idb, intervalBox_upper, intervalBox_lower] at hupL hloR
      linarith [J.lower_lt_upper 0]
    · exfalso
      have hlo : Idb.lower 0 ≤ Icd.lower 0 := (Box.le_iff_bounds.mp hle).1 0
      simp only [Idb, Icd, intervalBox_lower] at hlo
      linarith
    · rw [htag]
      exact Metric.mem_closedBall.mp (hπR_base.isSubordinate J hJR hx)

/-- On `[0, 2]` with the non-closed exceptional set `E = {1 + 1 / (n + 2) | n : ℕ}`
(accumulating at `1 ∉ E`, with endpoints `0 ∉ E`, `2 ∉ E`), `F ≡ 1` is differentiable on
`[0, 2] \ E` with derivative `0`, yet `extFun F E` equals `0` on `E` and `1` at `1`, refuting
`HasTotalKHIntegralWith` for `extDeriv f E` with `Φ = assocIntervalFun (extFun F E)`
(Section 3, Theorem 1, `main.tex:206-224`). -/
theorem exists_nonclosed_theorem1_counterexample :
    ∃ (F f : ℝ → ℝ) (a b : ℝ) (hab : a < b) (E : Set ℝ),
      a ∉ E ∧ b ∉ E ∧
      (∀ x ∈ Icc a b \ E, HasDerivWithinAt F (f x) (Icc a b \ E) x) ∧
      ¬ HasTotalKHIntegralWith (extDeriv f E) (assocIntervalFun (extFun F E)) hab E
        (F b - F a) := by
  classical
  let E : Set ℝ := {x : ℝ | ∃ n : ℕ, x = 1 + 1 / (n + 2 : ℝ)}
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, 0, 2, by norm_num, E, ?_, ?_, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    linarith
  · rintro ⟨n, hn⟩
    have hlt : (1 : ℝ) + 1 / (n + 2 : ℝ) ≤ 1 + 1 / 2 := by
      have : (2 : ℝ) ≤ n + 2 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) this
      linarith
    linarith
  · intro x _
    exact hasDerivWithinAt_const x _ 1
  · intro htot
    rw [hasTotalKHIntegralWith_def] at htot
    obtain ⟨r, hr⟩ := htot (1 / 2) (by norm_num)
    let δ₁ : ℝ := (r (fun _ ↦ 1) : ℝ)
    have hδ₁_pos : 0 < δ₁ := (r (fun _ ↦ 1)).2
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδ₁_pos (by norm_num : (0 : ℝ) < 1 / 2))
    let q : ℝ := 1 + 1 / (n + 2 : ℝ)
    have hq_E : q ∈ E := ⟨n, rfl⟩
    have h1_notE : (1 : ℝ) ∉ E := by
      rintro ⟨m, hm⟩
      have hm_pos : (0 : ℝ) < 1 / (m + 2 : ℝ) := by positivity
      linarith
    have hq_lt2 : q < 2 := by
      have h2 : (2 : ℝ) ≤ n + 2 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have hle : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) h2
      linarith
    have hq_sub : q - 1 ≤ δ₁ := by
      have hpos1 : (1 : ℝ) / (n + 2 : ℝ) < 1 / (n + 1 : ℝ) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hlt : q - 1 < 1 / ((n : ℝ) + 1) := by simp only [q]; linarith
      exact (hlt.trans (hn.trans_le (min_le_left _ _))).le
    have h1_lt_q : 1 < q := by
      have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
      dsimp only [q]
      linarith
    -- On `[q, 2]`, `E ∩ [q, 2] = {1 + 1 / (m + 2) | m ≤ n}` is finite; build `rR ≤ r`
    -- ensuring every box in `[q, 2]` containing any `p ∈ E ∩ [q, 2]` is tagged at `p`.
    let pts : Finset ℕ := Finset.range (n + 1)
    let avoids (x : Fin 1 → ℝ) (m : ℕ) : Set.Ioi (0 : ℝ) :=
      if hm : x 0 = 1 + 1 / (m + 2 : ℝ) then ⟨1, zero_lt_one⟩
      else ⟨|x 0 - (1 + 1 / (m + 2 : ℝ))| / 2, half_pos (abs_pos.mpr (sub_ne_zero.mpr hm))⟩
    let rR : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ) := fun x ↦
      min (r x) (pts.inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (avoids x))
    have hrR_le : ∀ x, rR x ≤ r x := fun x ↦ min_le_left _ _
    obtain ⟨π, hπ_base, hπ_part, hI1q_mem, hI1q_tag, hcases, hRsub⟩ :=
      exists_three_piece_partition (by norm_num : (0 : ℝ) < 1) h1_lt_q hq_lt2 1
        ⟨le_rfl, h1_lt_q.le⟩ r r rR (fun _ ↦ le_rfl) hrR_le hq_sub
    have hH : π.IsHenstock := hπ_base.isHenstock rfl
    have hrie0 : riemannSum (extDeriv (fun _ ↦ 0) E) π = 0 := by
      rw [riemannSum_eq_sum]
      exact Finset.sum_eq_zero fun J _ ↦ by by_cases hx : π.tag J 0 ∈ E <;> simp [hx]
    have hsdiff_eq :
        intervalSum (assocIntervalFun (extFun (fun _ ↦ 1) E))
          (restrictTags π (Icc 0 2 \ E)) = -1 := by
      rw [restrictTags_sdiff_eq_compl hH E, intervalSum_def, restrictTags_boxes]
      have hterm : ∀ J ∈ π.boxes.filter (fun J ↦ π.tag J 0 ∈ Eᶜ),
          assocIntervalFun (extFun (fun _ ↦ 1) E) J =
            if J = intervalBox 1 q h1_lt_q then (-1 : ℝ) else 0 := by
        intro J hJ
        rw [Finset.mem_filter] at hJ
        rcases hJ with ⟨hJmem, htag_notE⟩
        rcases hcases J hJmem with hL | rfl | hR
        · have hup_le1 : J.upper 0 ≤ 1 := by
            have hup := (Box.le_iff_bounds.mp hL).2 0
            simpa only [intervalBox_upper] using hup
          have hne : J ≠ intervalBox 1 q h1_lt_q := fun heq ↦ by
            rw [heq] at hup_le1
            simp only [intervalBox_upper] at hup_le1
            linarith
          rw [ite_eq_right hne]
          have hlo_le1 : J.lower 0 ≤ 1 := (J.lower_lt_upper 0).le.trans hup_le1
          have hlo_notE : J.lower 0 ∉ E := by
            rintro ⟨m, hm⟩
            have hm_pos : (0 : ℝ) < 1 / (m + 2 : ℝ) := by positivity
            linarith
          have hup_notE : J.upper 0 ∉ E := by
            rintro ⟨m, hm⟩
            have hm_pos : (0 : ℝ) < 1 / (m + 2 : ℝ) := by positivity
            linarith
          simp [assocIntervalFun_apply, hlo_notE, hup_notE]
        · rw [ite_eq_left rfl]
          simp [assocIntervalFun_apply, hq_E, h1_notE]
        · have hlo_q : q ≤ J.lower 0 := by
            have hlo := (Box.le_iff_bounds.mp hR).1 0
            simpa only [intervalBox_lower] using hlo
          have hne : J ≠ intervalBox 1 q h1_lt_q := fun heq ↦ by
            rw [heq] at hlo_q
            simp only [intervalBox_lower] at hlo_q
            linarith
          rw [ite_eq_right hne]
          have hnoE : ∀ x ∈ Icc (J.lower 0) (J.upper 0), x ∉ E := by
            intro x hx ⟨m, hm⟩
            have hmq : q ≤ x := hlo_q.trans hx.1
            have hm_le_n : m ≤ n := by
              by_contra hgt
              have hlt : n + 1 ≤ m := not_le.mp hgt
              have hden : (n + 2 : ℝ) < (m + 2 : ℝ) := by exact_mod_cast (by omega : n + 2 < m + 2)
              have hinv : (1 : ℝ) / (m + 2 : ℝ) < 1 / (n + 2 : ℝ) :=
                one_div_lt_one_div_of_lt (by positivity) hden
              dsimp only [q] at hmq
              linarith
            have hm_pts : m ∈ pts := Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le_n)
            have hne_tag : π.tag J 0 ≠ 1 + 1 / (m + 2 : ℝ) := fun heq ↦
              htag_notE ⟨m, heq⟩
            have hx_box : (fun _ : Fin 1 ↦ x) ∈ Box.Icc J :=
              ⟨fun i ↦ by rw [Fin.eq_zero i]; exact hx.1,
               fun i ↦ by rw [Fin.eq_zero i]; exact hx.2⟩
            have hdist := hRsub J hJmem hR (fun _ ↦ x) hx_box
            have hr_le : (rR (π.tag J) : ℝ) ≤ (avoids (π.tag J) m : ℝ) :=
              (min_le_right _ _).trans (Subtype.coe_le_coe.mpr (Finset.inf'_le _ hm_pts))
            have hpi0 : |x - π.tag J 0| ≤ (avoids (π.tag J) m : ℝ) := by
              have h0 : dist ((fun _ : Fin 1 ↦ x) 0) (π.tag J 0) ≤ (rR (π.tag J) : ℝ) :=
                (dist_le_pi_dist (fun _ : Fin 1 ↦ x) (π.tag J) 0).trans hdist
              rw [Real.dist_eq] at h0
              exact h0.trans hr_le
            have hav : (avoids (π.tag J) m : ℝ) =
                |π.tag J 0 - (1 + 1 / (m + 2 : ℝ))| / 2 := by
              change ((if hm' : π.tag J 0 = 1 + 1 / (m + 2 : ℝ) then
                (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ))
                else ⟨|π.tag J 0 - (1 + 1 / (m + 2 : ℝ))| / 2,
                  half_pos (abs_pos.mpr (sub_ne_zero.mpr hm'))⟩ : Set.Ioi (0 : ℝ)) : ℝ) =
                |π.tag J 0 - (1 + 1 / (m + 2 : ℝ))| / 2
              rw [dite_eq_right hne_tag]
            rw [hav, hm] at hpi0
            have hpos_d : 0 < |π.tag J 0 - (1 + 1 / (m + 2 : ℝ))| :=
              abs_pos.mpr (sub_ne_zero.mpr hne_tag)
            rw [abs_sub_comm] at hpi0
            linarith
          have hlo_notE := hnoE (J.lower 0) ⟨le_rfl, (J.lower_lt_upper 0).le⟩
          have hup_notE := hnoE (J.upper 0) ⟨(J.lower_lt_upper 0).le, le_rfl⟩
          simp [assocIntervalFun_apply, hlo_notE, hup_notE]
      rw [Finset.sum_congr rfl hterm]
      have hI1q_filt : intervalBox 1 q h1_lt_q ∈ π.boxes.filter (fun J ↦ π.tag J 0 ∈ Eᶜ) := by
        rw [Finset.mem_filter]
        exact ⟨hI1q_mem, by rw [hI1q_tag]; exact h1_notE⟩
      rw [Finset.sum_ite_eq', ite_eq_left hI1q_filt]
    have hdiff := (hr π hπ_base hπ_part).1
    rw [hrie0, hsdiff_eq] at hdiff
    norm_num at hdiff

/-- For `a < 0 < b`, `heavisideStep` admits no literal
`IsResidualFunction heavisideStep hab R` (Section 3, Definition 3, `main.tex:333-341`). -/
theorem not_exists_isResidualFunction_heaviside {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ¬ ∃ R : ℝ → ℝ, IsResidualFunction heavisideStep (ha.trans hb) R := by
  rintro ⟨R, hR⟩
  rw [isResidualFunction_def] at hR
  obtain ⟨r, hr⟩ := hR (1 / 4) (by norm_num)
  let δ : ℝ := (r (fun _ ↦ 0) : ℝ)
  have hδ_pos : 0 < δ := (r (fun _ ↦ 0)).2
  let d : ℝ := min (b / 2) δ
  let c : ℝ := max (a / 2) (-δ)
  have hc_lt0 : c < 0 := max_lt (by linarith) (neg_lt_zero.mpr hδ_pos)
  have ha_lt_c : a < c := lt_max_of_lt_left (by linarith)
  have h0_lt_d : 0 < d := lt_min (half_pos hb) hδ_pos
  have hd_lt_b : d < b := (min_le_left _ _).trans_lt (half_lt_self hb)
  have hd_le_r : d - 0 ≤ δ := by simpa only [sub_zero] using min_le_right (b / 2) δ
  have hc_le_r : 0 - c ≤ δ := by
    have : -δ ≤ c := le_max_right _ _
    linarith
  obtain ⟨π₁, hπ₁_base, hπ₁_part, hI₁_mem, hI₁_tag, _⟩ :=
    exists_three_piece_partition ha h0_lt_d hd_lt_b 0 ⟨le_rfl, h0_lt_d.le⟩
      r r r (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hd_le_r
  obtain ⟨π₂, hπ₂_base, hπ₂_part, hI₂_mem, hI₂_tag, _⟩ :=
    exists_three_piece_partition ha_lt_c hc_lt0 hb 0 ⟨hc_lt0.le, le_rfl⟩
      r r r (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hc_le_r
  have h₁ := hr π₁ hπ₁_base hπ₁_part (intervalBox 0 d h0_lt_d) hI₁_mem
  have h₂ := hr π₂ hπ₂_base hπ₂_part (intervalBox c 0 hc_lt0) hI₂_mem
  simp only [intervalBox_upper, intervalBox_lower, hI₁_tag, hI₂_tag,
    heavisideStep_of_pos h0_lt_d, heavisideStep_of_nonpos le_rfl,
    heavisideStep_of_nonpos hc_lt0.le] at h₁ h₂
  linarith [(abs_lt.mp h₁).2, (abs_lt.mp h₂).1]

/-! ### Section 4, Example 2: Unboundedness of straddling residuals at the pole `0` -/

/-- For `a < 0 < b`, `extFun (fun x ↦ 1 / x) {0}` admits no real-valued straddling residual
function on `[a, b]` (Section 4, Example 2, Eq. (4.3), `main.tex:416-429`). -/
theorem not_exists_isStraddlingResidualFunction_inv {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ¬ ∃ R : ℝ → ℝ, IsStraddlingResidualFunction (extFun (fun x ↦ 1 / x) ({0} : Set ℝ))
      (ha.trans hb) R := by
  rintro ⟨R, hR⟩
  rw [isStraddlingResidualFunction_def] at hR
  obtain ⟨r, hr⟩ := hR 1 zero_lt_one
  let δ : ℝ := (r (fun _ ↦ 0) : ℝ)
  have hδ_pos : 0 < δ := (r (fun _ ↦ 0)).2
  let c : ℝ := max (a / 2) (-(δ / 2))
  let M : ℝ := |R 0| + 2
  have hM_pos : 0 < M := by positivity
  let d : ℝ := min (b / 2) (min (δ / 2) (1 / M))
  have ha_lt_c : a < c := lt_max_of_lt_left (by linarith)
  have hc_lt0 : c < 0 := max_lt (by linarith) (neg_lt_zero.mpr (half_pos hδ_pos))
  have h0_lt_d : 0 < d := lt_min (half_pos hb) (lt_min (half_pos hδ_pos) (one_div_pos.mpr hM_pos))
  have hc_lt_d : c < d := hc_lt0.trans h0_lt_d
  have hd_lt_b : d < b := (min_le_left _ _).trans_lt (half_lt_self hb)
  have hd_le : d ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_le : -c ≤ δ / 2 := neg_le.mp (le_max_right _ _)
  have hcd_le_δ : d - c ≤ δ := by linarith
  obtain ⟨π, hπ_base, hπ_part, hIcd_mem, hIcd_tag, _⟩ :=
    exists_three_piece_partition ha_lt_c hc_lt_d hd_lt_b 0 ⟨hc_lt0.le, h0_lt_d.le⟩
      r r r (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hcd_le_δ
  have hstr : IsStraddlingBox a b (intervalBox c d hc_lt_d) (π.tag (intervalBox c d hc_lt_d) 0) :=
    (isStraddlingBox_def _ _ _ _).mpr (Or.inl (by
      rw [hIcd_tag, intervalBox_lower, intervalBox_upper]; exact ⟨hc_lt0, h0_lt_d⟩))
  have hbound := hr π hπ_base hπ_part (intervalBox c d hc_lt_d) hIcd_mem hstr
  simp only [intervalBox_upper, intervalBox_lower, hIcd_tag] at hbound
  rw [extFun_of_notMem (E := ({0} : Set ℝ)) h0_lt_d.ne',
    extFun_of_notMem (E := ({0} : Set ℝ)) hc_lt0.ne] at hbound
  have hd_inv : M ≤ 1 / d := by
    have hd_le_inv : d ≤ 1 / M := (min_le_right _ _).trans (min_le_right _ _)
    exact (le_div_iff₀ h0_lt_d).mpr ((mul_comm M d).symm ▸ (le_div_iff₀ hM_pos).mp hd_le_inv)
  have hc_inv_neg : 1 / c < 0 := one_div_neg.mpr hc_lt0
  have hR_upper : 1 / d - 1 / c - R 0 < 1 := (abs_lt.mp hbound).2
  have hR_le_abs : R 0 ≤ |R 0| := le_abs_self (R 0)
  linarith

end Papers.arxiv_1203_2322

end

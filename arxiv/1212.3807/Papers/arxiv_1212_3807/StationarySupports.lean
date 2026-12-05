module

public import Papers.arxiv_1212_3807.Defs
public import Papers.arxiv_1212_3807.AdaptiveDynamics

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stationary Support Bounds, Worked Examples, and Payoff Reformulation

This module formalizes the maximum clone-support bounds across all three punishment/reward
families (`≤ 2` for moderate and separated punishment, `≤ 3` for severe cubic punishment),
exact fold-interval root classifications and worked multi-clone examples (Examples 1 and 2),
and the Prisoner's Dilemma payoff reformulation under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `strictConvexOn_effectiveRate_punishModerate`, `encard_supportSet_punishModerate_le_two`,
  `k1Star`, `encard_supportSet_punishModerate_eq_two`, `example1_supportSet_eq`: at most two
  stationary clones under moderate punishment, fold bifurcation at `k1Star`, and worked example.
- `encard_supportSet_punishSevere_le_three`, `k2Min`, `k2Max`,
  `encard_supportSet_punishSevere_eq_three`, `example2_three_roots_and_encard`,
  `example2_equilibrium_ratio`: at most three stationary clones under severe punishment, repaired
  fold interval `(k2Min, k2Max)`, and worked three-clone example.
- `encard_supportSet_punishSeparated_le_two`: at most two stationary clones for separated
  punishment and reward (`η > 0`, `η ≠ 1`).
- `commonsGamePayoff`, `prisonersDilemma_without_punishment`,
  `punishment_resolves_prisonersDilemma`, `punishment_strictly_dominant_underConsume`:
  two-player commons game payoff matrix and resolution of the Prisoner's Dilemma via punishment
  and reward.

## Source correspondence

Corresponds to the support classification, Examples 1 and 2, and the subsection
*Tragedy of the commons as prisoner's dilemma* in
`toc_forArXiv_a.tex` (`arXiv:1212.3807v1`, Equation (16) and
Figure 14), incorporating the repaired fold bounds documented in
`README.md#formalization-notes`.
-/

public section

open Filter Polynomial
open scoped Topology ENNReal

namespace Papers.arxiv_1212_3807

/-! ## Maximum support size and root-count classifications -/

section SupportClassification

private theorem exists_lt_lt_of_three_ne {a b c : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y z : ℝ, x ∈ ({a, b, c} : Set ℝ) ∧ y ∈ ({a, b, c} : Set ℝ) ∧
      z ∈ ({a, b, c} : Set ℝ) ∧ x < y ∧ y < z := by
  rcases lt_trichotomy a b with hab_lt | rfl | hba_lt
  · rcases lt_trichotomy b c with hbc_lt | rfl | hcb_lt
    · exact ⟨a, b, c, by simp, by simp, by simp, hab_lt, hbc_lt⟩
    · exact absurd rfl hbc
    · rcases lt_trichotomy a c with hac_lt | rfl | hca_lt
      · exact ⟨a, c, b, by simp, by simp, by simp, hac_lt, hcb_lt⟩
      · exact absurd rfl hac
      · exact ⟨c, a, b, by simp, by simp, by simp, hca_lt, hab_lt⟩
  · exact absurd rfl hab
  · rcases lt_trichotomy a c with hac_lt | rfl | hca_lt
    · exact ⟨b, a, c, by simp, by simp, by simp, hba_lt, hac_lt⟩
    · exact absurd rfl hac
    · rcases lt_trichotomy b c with hbc_lt | rfl | hcb_lt
      · exact ⟨b, c, a, by simp, by simp, by simp, hbc_lt, hca_lt⟩
      · exact absurd rfl hbc
      · exact ⟨c, b, a, by simp, by simp, by simp, hcb_lt, hba_lt⟩

private theorem encard_levelSet_le_two_of_strictConvexOn {g : ℝ → ℝ}
    (hg : StrictConvexOn ℝ (Set.Ici 0) g) (K : ℝ) :
    {c : ℝ | 0 ≤ c ∧ g c = K}.encard ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have h3 : ((3 : ℕ) : ℕ∞) ≤ {c : ℝ | 0 ≤ c ∧ g c = K}.encard :=
    Order.add_one_le_of_lt hgt
  obtain ⟨t, ht_sub, ht_card⟩ := Set.exists_subset_encard_eq h3
  have ht_fin : t.Finite := Set.finite_of_encard_eq_coe ht_card
  have hs_card : ht_fin.toFinset.card = 3 := by
    have hcoe : (ht_fin.toFinset.card : ℕ∞) = (3 : ℕ) := by
      rw [← ht_fin.encard_eq_coe_toFinset_card, ht_card]
    exact_mod_cast hcoe
  obtain ⟨a, b, c, hab, hac, hbc, hfin_eq⟩ := Finset.card_eq_three.mp hs_card
  have ht_eq : t = {a, b, c} := by
    rw [← ht_fin.coe_toFinset, hfin_eq]
    simp
  obtain ⟨x, y, z, hx_mem, hy_mem, hz_mem, hxy, hyz⟩ := exists_lt_lt_of_three_ne hab hac hbc
  rw [← ht_eq] at hx_mem hy_mem hz_mem
  obtain ⟨hx0, hgx⟩ := ht_sub hx_mem
  obtain ⟨_, hgy⟩ := ht_sub hy_mem
  obtain ⟨hz0, hgz⟩ := ht_sub hz_mem
  have hxz : x < z := lt_trans hxy hyz
  have hxz_pos : 0 < z - x := sub_pos.mpr hxz
  let α : ℝ := (z - y) / (z - x)
  let β : ℝ := (y - x) / (z - x)
  have hα : 0 < α := div_pos (sub_pos.mpr hyz) hxz_pos
  have hβ : 0 < β := div_pos (sub_pos.mpr hxy) hxz_pos
  have hαβ : α + β = 1 := by
    dsimp only [α, β]
    field_simp [hxz_pos.ne']
    ring
  have hcomb : α • x + β • z = y := by
    dsimp only [α, β]
    rw [smul_eq_mul, smul_eq_mul]
    field_simp [hxz_pos.ne']
    ring
  have hstrict := hg.2 (show x ∈ Set.Ici 0 from hx0) (show z ∈ Set.Ici 0 from hz0)
    hxz.ne hα hβ hαβ
  rw [hcomb, hgx, hgz, hgy, smul_eq_mul, smul_eq_mul] at hstrict
  have hrhs : α * K + β * K = K := by
    calc
      α * K + β * K = (α + β) * K := by ring
      _ = 1 * K := by rw [hαβ]
      _ = K := one_mul K
  linarith

private theorem encard_levelSet_le_two_of_strictConcaveOn {g : ℝ → ℝ}
    (hg : StrictConcaveOn ℝ (Set.Ici 0) g) (K : ℝ) :
    {c : ℝ | 0 ≤ c ∧ g c = K}.encard ≤ 2 := by
  have heq : {c : ℝ | 0 ≤ c ∧ (-g) c = -K} = {c : ℝ | 0 ≤ c ∧ g c = K} := by
    ext c
    simp [neg_inj]
  rw [← heq]
  exact encard_levelSet_le_two_of_strictConvexOn hg.neg (-K)

/-! ### Case 1: Moderate punishment `punishModerate a` -/

private theorem hasDerivAt_effectiveRate_punishModerate (r a : ℝ) {c : ℝ} (hc : 1 + c ≠ 0) :
    HasDerivAt (effectiveRate r (punishModerate a)) (r - 2 * a / (1 + c) ^ 2) c := by
  rw [effectiveRate_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ r * x) r c := by
    simpa using (hasDerivAt_id c).const_mul r
  convert h1.add (hasDerivAt_punishModerate a hc) using 1
  ring

private theorem continuousOn_effectiveRate_punishModerate_Ici (r a : ℝ) :
    ContinuousOn (effectiveRate r (punishModerate a)) (Set.Ici 0) := by
  rw [effectiveRate_def, punishModerate_def]
  refine (continuous_const.mul continuous_id).continuousOn.add ?_
  refine ContinuousOn.div ((continuous_const.sub continuous_id).continuousOn.const_mul a)
    (continuous_const.add continuous_id).continuousOn fun c hc ↦ ?_
  have hc0 : 0 ≤ c := hc
  linarith

/-- For `a > 0`, the effective growth rate `c ↦ r * c + a * (1 - c) / (1 + c)` is strictly
convex on `[0, ∞)` (its second derivative is `4 * a / (1 + c)^3 > 0`). -/
theorem strictConvexOn_effectiveRate_punishModerate (r : ℝ) {a : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ (Set.Ici 0) (effectiveRate r (punishModerate a)) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ici (0 : ℝ))
    (continuousOn_effectiveRate_punishModerate_Ici r a) fun c hc ↦ ?_
  have hc0 : 0 ≤ c := hc
  have h1c : 0 < 1 + c := by linarith
  have hopen : ∀ᶠ x in 𝓝 c, 1 + x ≠ 0 :=
    (continuous_const.add continuous_id).isOpen_preimage _ isOpen_ne |>.mem_nhds h1c.ne'
  have hev : deriv (effectiveRate r (punishModerate a)) =ᶠ[𝓝 c]
      fun x ↦ r - 2 * a / (1 + x) ^ 2 := by
    filter_upwards [hopen] with x hx
    exact (hasDerivAt_effectiveRate_punishModerate r a hx).deriv
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 2) (2 * (1 + c) ^ 1 * 1) c :=
    ((hasDerivAt_id c).const_add (1 : ℝ)).pow 2
  have hinv : HasDerivAt (fun x : ℝ ↦ r - 2 * a * ((1 + x) ^ 2)⁻¹)
      (4 * a / (1 + c) ^ 3) c := by
    have h1 := ((hden.inv (pow_ne_zero 2 h1c.ne')).const_mul (2 * a)).const_sub r
    convert h1 using 1
    field_simp [h1c.ne']
    ring
  have hd2 : deriv (deriv (effectiveRate r (punishModerate a))) c = 4 * a / (1 + c) ^ 3 := by
    rw [hev.deriv_eq]
    refine (hinv.congr_of_eventuallyEq ?_).deriv
    exact Filter.Eventually.of_forall fun x ↦ by simp [div_eq_mul_inv]
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd2]
  exact div_pos (mul_pos (by norm_num) ha) (pow_pos h1c 3)

/-- Under moderate punishment `f(c) = a * (1 - c) / (1 + c)` with `a > 0`, every stationary
support set `supportSet (punishModerate a) r K` has cardinality at most `2`. -/
theorem encard_supportSet_punishModerate_le_two (r : ℝ) {a : ℝ} (ha : 0 < a) (K : ℝ) :
    (supportSet (punishModerate a) r K).encard ≤ 2 := by
  rw [supportSet_def]
  exact encard_levelSet_le_two_of_strictConvexOn
    (strictConvexOn_effectiveRate_punishModerate r ha) K

/-- Minimum stationary level-set constant `K₁* = 2 * √(2 * a * r) - a - r` attained at the
tangency point `c₁* = √(2 * a / r) - 1` in Example 1. -/
noncomputable def k1Star (a r : ℝ) : ℝ :=
  2 * Real.sqrt (2 * a * r) - a - r

theorem k1Star_def (a r : ℝ) :
    k1Star a r = 2 * Real.sqrt (2 * a * r) - a - r := by
  rfl

@[simp]
theorem k1Star_apply (a r : ℝ) :
    k1Star a r = 2 * Real.sqrt (2 * a * r) - a - r := by
  rfl

/-- At the singular strategy `c1Star a r = √(2 * a / r) - 1` (`a, r > 0`), the effective growth
rate equals `k1Star a r = 2 * √(2 * a * r) - a - r`. -/
theorem effectiveRate_punishModerate_c1Star {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    effectiveRate r (punishModerate a) (c1Star a r) = k1Star a r := by
  set s := Real.sqrt (2 * a / r)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) ha) hr)
  have hs_sq : s ^ 2 = 2 * a / r := Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) ha.le) hr.le)
  have h2a : 2 * a = r * s ^ 2 := by
    rw [hs_sq]
    field_simp [hr.ne']
  have hsqrt_prod : Real.sqrt (2 * a * r) = r * s := by
    have hprod : 2 * a * r = (r * s) ^ 2 := by
      rw [h2a]
      ring
    rw [hprod, Real.sqrt_sq (mul_nonneg hr.le hs_pos.le)]
  rw [effectiveRate_apply, punishModerate_apply, c1Star_apply, k1Star_apply, hsqrt_prod]
  change r * (s - 1) + a * (1 - (s - 1)) / (1 + (s - 1)) = 2 * (r * s) - a - r
  have hsum : 1 + (s - 1) = s := by ring
  rw [hsum]
  field_simp [hs_pos.ne']
  nlinarith [h2a]

/-- When `a > 0`, `r > 0`, and `r < 2 * a`, `k1Star a r < a`. -/
theorem k1Star_lt_of_lt_two_mul {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hra : r < 2 * a) :
    k1Star a r < a := by
  rw [k1Star_apply]
  have hsq_lt : (2 * Real.sqrt (2 * a * r)) ^ 2 < (2 * a + r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) ha.le) hr.le)]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hra.ne')]
  have hlt : 2 * Real.sqrt (2 * a * r) < 2 * a + r := by
    nlinarith [Real.sqrt_nonneg (2 * a * r)]
  linarith

private theorem effectiveRate_punishModerate_c1Star_lt {a r c : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hra : r < 2 * a) (hc0 : 0 ≤ c) (hne : c ≠ c1Star a r) :
    k1Star a r < effectiveRate r (punishModerate a) c := by
  set g := effectiveRate r (punishModerate a)
  set c₀ := c1Star a r
  have hc₀_pos : 0 < c₀ := (c1Star_pos_iff hr).mpr hra
  have h1c₀ : 0 < 1 + c₀ := by linarith
  have hconv := strictConvexOn_effectiveRate_punishModerate r ha
  have hd0 : HasDerivAt g 0 c₀ := by
    have hd := hasDerivAt_effectiveRate_punishModerate r a h1c₀.ne'
    have hval : r - 2 * a / (1 + c₀) ^ 2 = 0 := by
      have hs := isSingularStrategy_c1Star ha hr
      rw [isSingularStrategy_iff, selectionGradient_punishModerate r a h1c₀.ne'] at hs
      exact hs
    rwa [hval] at hd
  rw [← effectiveRate_punishModerate_c1Star ha hr]
  change g c₀ < g c
  rcases lt_trichotomy c₀ c with hlt | rfl | hgt
  · have hslope := hconv.lt_slope_of_hasDerivAt (show c₀ ∈ Set.Ici 0 from hc₀_pos.le)
      (show c ∈ Set.Ici 0 from hc0) hlt hd0
    rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hlt)] at hslope
    linarith
  · exact absurd rfl hne
  · have hslope := hconv.slope_lt_of_hasDerivAt (show c ∈ Set.Ici 0 from hc0)
      (show c₀ ∈ Set.Ici 0 from hc₀_pos.le) hgt hd0
    rw [slope_def_field, div_neg_iff] at hslope
    rcases hslope with ⟨_, hden⟩ | ⟨hnum, _⟩
    · linarith
    · linarith

/-- For `K < k1Star a r` (`a, r > 0`, `r < 2 * a`), the moderate-punishment support set
`supportSet (punishModerate a) r K` is empty. -/
theorem supportSet_punishModerate_eq_empty_of_lt {a r K : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hra : r < 2 * a) (hK : K < k1Star a r) :
    supportSet (punishModerate a) r K = ∅ := by
  ext c
  simp only [mem_supportSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hc0 hval
  by_cases hceq : c = c1Star a r
  · subst hceq
    have hmin := effectiveRate_punishModerate_c1Star ha hr
    rw [effectiveRate_apply] at hmin
    linarith
  · have hlt := effectiveRate_punishModerate_c1Star_lt ha hr hra hc0 hceq
    rw [effectiveRate_apply] at hlt
    linarith

/-- At the fold threshold `K = k1Star a r` (`r < 2 * a`), the moderate-punishment support set
consists of the unique singular point `{c1Star a r}`. -/
theorem supportSet_punishModerate_eq_singleton {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hra : r < 2 * a) :
    supportSet (punishModerate a) r (k1Star a r) = {c1Star a r} := by
  ext c
  simp only [mem_supportSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc0, hval⟩
    by_contra hne
    have hlt := effectiveRate_punishModerate_c1Star_lt ha hr hra hc0 hne
    rw [effectiveRate_apply] at hlt
    linarith
  · rintro rfl
    refine ⟨((c1Star_pos_iff hr).mpr hra).le, ?_⟩
    have hmin := effectiveRate_punishModerate_c1Star ha hr
    rwa [effectiveRate_apply] at hmin

private theorem exists_gt_c1Star_eq_effectiveRate {a r K : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hra : r < 2 * a) (hK_lo : k1Star a r < K) :
    ∃ c₂, c1Star a r < c₂ ∧ effectiveRate r (punishModerate a) c₂ = K := by
  set g := effectiveRate r (punishModerate a)
  set c₀ := c1Star a r
  have hc₀_pos : 0 < c₀ := (c1Star_pos_iff hr).mpr hra
  have hgc₀ : g c₀ = k1Star a r := effectiveRate_punishModerate_c1Star ha hr
  set c_hi := max (c₀ + 1) ((K + a) / r)
  have hc_hi_gt : c₀ < c_hi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hgc_hi : K < g c_hi := by
    have hr_mul : K + a ≤ c_hi * r := (div_le_iff₀ hr).mp (le_max_right _ _)
    have hpos_term : 0 < 2 * a / (1 + c_hi) :=
      div_pos (mul_pos (by norm_num) ha) (by linarith)
    have h1c_ne : 1 + c_hi ≠ 0 := by linarith
    have halg : g c_hi = r * c_hi - a + 2 * a / (1 + c_hi) := by
      simp only [g, effectiveRate_apply, punishModerate_apply]
      field_simp [h1c_ne]
      ring
    linarith [mul_comm c_hi r]
  have hcont_right : ContinuousOn g (Set.Icc c₀ c_hi) :=
    (continuousOn_effectiveRate_punishModerate_Ici r a).mono
      (fun _ hx ↦ le_trans hc₀_pos.le hx.1)
  have hK_ioo : K ∈ Set.Ioo (g c₀) (g c_hi) := by
    rw [hgc₀]
    exact ⟨hK_lo, hgc_hi⟩
  obtain ⟨c₂, hc₂_mem, hgc₂⟩ := intermediate_value_Ioo hc_hi_gt.le hcont_right hK_ioo
  exact ⟨c₂, hc₂_mem.1, hgc₂⟩

/-- In the bistable fold interval `k1Star a r < K < a` (`r < 2 * a`), the moderate-punishment
support set `supportSet (punishModerate a) r K` has cardinality `2`, consisting of one
under-consumer (`< c1Star a r`) and one over-consumer (`> c1Star a r`). -/
theorem encard_supportSet_punishModerate_eq_two {a r K : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hra : r < 2 * a) (hK_lo : k1Star a r < K) (hK_hi : K < a) :
    (supportSet (punishModerate a) r K).encard = 2 := by
  set g := effectiveRate r (punishModerate a)
  set c₀ := c1Star a r
  have hc₀_pos : 0 < c₀ := (c1Star_pos_iff hr).mpr hra
  have hg0 : g 0 = a := by
    simp [g, effectiveRate_apply, punishModerate_apply]
  have hgc₀ : g c₀ = k1Star a r := effectiveRate_punishModerate_c1Star ha hr
  have hcont_left : ContinuousOn g (Set.Icc 0 c₀) :=
    (continuousOn_effectiveRate_punishModerate_Ici r a).mono Set.Icc_subset_Ici_self
  have hK_ioo1 : K ∈ Set.Ioo (g c₀) (g 0) := by
    rw [hg0, hgc₀]
    exact ⟨hK_lo, hK_hi⟩
  obtain ⟨c₁, hc₁_mem, hgc₁⟩ := intermediate_value_Ioo' hc₀_pos.le hcont_left hK_ioo1
  obtain ⟨c₂, hc₂_gt, hgc₂⟩ := exists_gt_c1Star_eq_effectiveRate ha hr hra hK_lo
  have hc₁_supp : c₁ ∈ supportSet (punishModerate a) r K := by
    rw [mem_supportSet_iff, ← effectiveRate_apply]
    exact ⟨hc₁_mem.1.le, hgc₁⟩
  have hc₂_supp : c₂ ∈ supportSet (punishModerate a) r K := by
    rw [mem_supportSet_iff, ← effectiveRate_apply]
    exact ⟨le_trans hc₀_pos.le hc₂_gt.le, hgc₂⟩
  have hne12 : c₁ ≠ c₂ := (lt_trans hc₁_mem.2 hc₂_gt).ne
  have hsub : ({c₁, c₂} : Set ℝ) ⊆ supportSet (punishModerate a) r K := by
    intro x hx
    rcases hx with rfl | rfl
    · exact hc₁_supp
    · exact hc₂_supp
  have hlb : (2 : ℕ∞) ≤ (supportSet (punishModerate a) r K).encard := by
    calc
      (2 : ℕ∞) = ({c₁, c₂} : Set ℝ).encard := (Set.encard_pair hne12).symm
      _ ≤ (supportSet (punishModerate a) r K).encard := Set.encard_mono hsub
  exact le_antisymm (encard_supportSet_punishModerate_le_two r ha K) hlb

/-- For `a < K` (`a, r > 0`, `r < 2 * a`), the moderate-punishment support set
`supportSet (punishModerate a) r K` has cardinality `1` (the smaller root crosses below `c = 0`). -/
theorem encard_supportSet_punishModerate_eq_one_of_gt {a r K : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hra : r < 2 * a) (hK : a < K) :
    (supportSet (punishModerate a) r K).encard = 1 := by
  set g := effectiveRate r (punishModerate a)
  set c₀ := c1Star a r
  have hc₀_pos : 0 < c₀ := (c1Star_pos_iff hr).mpr hra
  have hg0 : g 0 = a := by
    simp [g, effectiveRate_apply, punishModerate_apply]
  have hgc₀ : g c₀ = k1Star a r := effectiveRate_punishModerate_c1Star ha hr
  have hk1_lt : k1Star a r < a := k1Star_lt_of_lt_two_mul ha hr hra
  have hconv := strictConvexOn_effectiveRate_punishModerate r ha
  obtain ⟨c₂, hc₂_gt, hgc₂⟩ :=
    exists_gt_c1Star_eq_effectiveRate ha hr hra (lt_trans hk1_lt hK)
  change g c₂ = K at hgc₂
  have heq_set : supportSet (punishModerate a) r K = {c₂} := by
    ext c
    simp only [mem_supportSet_iff, ← effectiveRate_apply, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hc0, hval⟩
      change g c = K at hval
      by_cases hle : c ≤ c₀
      · by_cases hc_zero : c = 0
        · subst hc_zero; linarith
        · by_cases hc_c₀ : c = c₀
          · subst hc_c₀; linarith
          · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_zero)
            have hc_lt : c < c₀ := lt_of_le_of_ne hle hc_c₀
            let t := c / c₀
            have ht_pos : 0 < t := div_pos hc_pos hc₀_pos
            have ht_lt1 : t < 1 := (div_lt_one hc₀_pos).mpr hc_lt
            have hcomb : (1 - t) • (0 : ℝ) + t • c₀ = c := by
              simp [t, smul_eq_mul, div_mul_cancel₀ _ hc₀_pos.ne']
            have hsc := hconv.2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
              (show c₀ ∈ Set.Ici 0 from hc₀_pos.le) hc₀_pos.ne
              (sub_pos.mpr ht_lt1) ht_pos (sub_add_cancel 1 t)
            change g ((1 - t) • (0 : ℝ) + t • c₀) < (1 - t) • g 0 + t • g c₀ at hsc
            rw [hcomb, hg0, hgc₀, smul_eq_mul, smul_eq_mul] at hsc
            nlinarith
      · push Not at hle
        by_contra hne
        rcases lt_trichotomy c c₂ with hlt | rfl | hgt
        · let t := (c - c₀) / (c₂ - c₀)
          have hden_pos : 0 < c₂ - c₀ := sub_pos.mpr hc₂_gt
          have ht_pos : 0 < t := div_pos (sub_pos.mpr hle) hden_pos
          have ht_lt1 : t < 1 := (div_lt_one hden_pos).mpr (sub_lt_sub_right hlt c₀)
          have hcomb : (1 - t) • c₀ + t • c₂ = c := by
            dsimp only [t, smul_eq_mul]
            field_simp [hden_pos.ne']
            ring
          have hsc := hconv.2 (show c₀ ∈ Set.Ici 0 from hc₀_pos.le)
            (show c₂ ∈ Set.Ici 0 from le_trans hc₀_pos.le hc₂_gt.le) hc₂_gt.ne
            (sub_pos.mpr ht_lt1) ht_pos (sub_add_cancel 1 t)
          change g ((1 - t) • c₀ + t • c₂) < (1 - t) • g c₀ + t • g c₂ at hsc
          rw [hcomb, hgc₀, hgc₂, smul_eq_mul, smul_eq_mul] at hsc
          nlinarith
        · exact absurd rfl hne
        · let t := (c₂ - c₀) / (c - c₀)
          have hden_pos : 0 < c - c₀ := sub_pos.mpr hle
          have ht_pos : 0 < t := div_pos (sub_pos.mpr hc₂_gt) hden_pos
          have ht_lt1 : t < 1 := (div_lt_one hden_pos).mpr (sub_lt_sub_right hgt c₀)
          have hcomb : (1 - t) • c₀ + t • c = c₂ := by
            dsimp only [t, smul_eq_mul]
            field_simp [hden_pos.ne']
            ring
          have hsc := hconv.2 (show c₀ ∈ Set.Ici 0 from hc₀_pos.le)
            (show c ∈ Set.Ici 0 from hc0) hle.ne
            (sub_pos.mpr ht_lt1) ht_pos (sub_add_cancel 1 t)
          change g ((1 - t) • c₀ + t • c) < (1 - t) • g c₀ + t • g c at hsc
          rw [hcomb, hgc₀, hgc₂, smul_eq_mul, smul_eq_mul] at hsc
          nlinarith
    · rintro rfl
      exact ⟨le_trans hc₀_pos.le hc₂_gt.le, hgc₂⟩
  rw [heq_set, Set.encard_singleton]

/-- Concrete Example 1 (`a = 1`, `r = 2 / 5`, `K = 7 / 10`): the stationary support under
moderate punishment is `{1 / 4, 3}`, consisting of an under-consumer (`1 / 4 < 1`) and an
over-consumer (`3 > 1`). -/
theorem example1_supportSet_eq :
    supportSet (punishModerate 1) (2 / 5) (7 / 10) = {1 / 4, 3} ∧
      (supportSet (punishModerate 1) (2 / 5) (7 / 10)).encard = 2 := by
  have hmem1 : (1 / 4 : ℝ) ∈ supportSet (punishModerate 1) (2 / 5) (7 / 10) := by
    rw [mem_supportSet_iff, punishModerate_apply]
    norm_num
  have hmem2 : (3 : ℝ) ∈ supportSet (punishModerate 1) (2 / 5) (7 / 10) := by
    rw [mem_supportSet_iff, punishModerate_apply]
    norm_num
  have hne : (1 / 4 : ℝ) ≠ 3 := by norm_num
  have hsub : ({1 / 4, 3} : Set ℝ) ⊆ supportSet (punishModerate 1) (2 / 5) (7 / 10) := by
    intro x hx
    rcases hx with rfl | rfl
    · exact hmem1
    · exact hmem2
  have hub : (supportSet (punishModerate 1) (2 / 5) (7 / 10)).encard ≤ 2 :=
    encard_supportSet_punishModerate_le_two (2 / 5) zero_lt_one (7 / 10)
  have hencard : (supportSet (punishModerate 1) (2 / 5) (7 / 10)).encard = 2 := by
    refine le_antisymm hub ?_
    calc
      (2 : ℕ∞) = ({1 / 4, 3} : Set ℝ).encard := (Set.encard_pair hne).symm
      _ ≤ (supportSet (punishModerate 1) (2 / 5) (7 / 10)).encard := Set.encard_mono hsub
  have hfin : ({1 / 4, 3} : Set ℝ).Finite := Set.toFinite _
  refine ⟨?_, hencard⟩
  exact (hfin.eq_of_subset_of_encard_le hsub (by rw [hencard, Set.encard_pair hne])).symm

/-! ### Case 2: Severe punishment `punishSevere a` -/

/-- Under severe punishment `f(c) = a * (1 - c)^3` with `a > 0`, every stationary support set
`supportSet (punishSevere a) r K` has cardinality at most `3`. -/
theorem encard_supportSet_punishSevere_le_three (r : ℝ) {a : ℝ} (ha : 0 < a) (K : ℝ) :
    (supportSet (punishSevere a) r K).encard ≤ 3 := by
  let p : ℝ[X] := C r * X + C a * (1 - X) ^ 3 - C K
  have hcoeff3 : p.coeff 3 = -a := by
    have hexp : (1 - (X : ℝ[X])) ^ 3 = 1 - C 3 * X + C 3 * X ^ 2 - X ^ 3 := by
      simp only [map_ofNat]
      ring
    simp only [p, hexp, coeff_sub, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_one,
      coeff_C]
    norm_num
  have hp_ne : p ≠ 0 := by
    intro hp0
    rw [hp0, coeff_zero] at hcoeff3
    linarith
  have hdeg : p.natDegree ≤ 3 := by
    have h1 : (C r * (X : ℝ[X])).natDegree ≤ 1 :=
      le_trans natDegree_mul_le (by simp)
    have h2 : (C a * (1 - (X : ℝ[X])) ^ 3).natDegree ≤ 3 := by
      refine le_trans natDegree_mul_le ?_
      simp only [natDegree_C, zero_add]
      refine le_trans natDegree_pow_le ?_
      have h1x : (1 - (X : ℝ[X])).natDegree ≤ 1 :=
        le_trans (natDegree_sub_le _ _) (by simp)
      linarith
    have h12 : (C r * (X : ℝ[X]) + C a * (1 - (X : ℝ[X])) ^ 3).natDegree ≤ 3 :=
      le_trans (natDegree_add_le _ _) (max_le (by linarith) h2)
    exact le_trans (natDegree_sub_le _ _) (max_le h12 (by simp))
  by_contra hgt
  push Not at hgt
  have h4 : ((4 : ℕ) : ℕ∞) ≤ (supportSet (punishSevere a) r K).encard :=
    Order.add_one_le_of_lt hgt
  obtain ⟨t, ht_sub, ht_card⟩ := Set.exists_subset_encard_eq h4
  have ht_fin : t.Finite := Set.finite_of_encard_eq_coe ht_card
  let s : Finset ℝ := ht_fin.toFinset
  have hs_card : s.card = 4 := by
    have hcoe : (s.card : ℕ∞) = (4 : ℕ) := by
      rw [← ht_fin.encard_eq_coe_toFinset_card, ht_card]
    exact_mod_cast hcoe
  have hs_roots : s.val ≤ p.roots := by
    rw [Finset.val_le_iff_val_subset]
    intro c hc
    have hmem : c ∈ supportSet (punishSevere a) r K :=
      ht_sub (ht_fin.mem_toFinset.mp (Finset.mem_coe.mpr hc))
    rw [mem_supportSet_iff, punishSevere_apply] at hmem
    rw [mem_roots hp_ne, IsRoot.def]
    simp only [p, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one]
    linarith [hmem.2]
  have hcard_le : s.card ≤ p.natDegree :=
    le_trans (Multiset.card_le_card hs_roots) (Polynomial.card_roots' p)
  linarith

/-- Lower fold intercept `K_min = r * (1 - √(r / (3 * a))) + a * (√(r / (3 * a)))^3` for
severe punishment `f(c) = a * (1 - c)^3`. -/
noncomputable def k2Min (a r : ℝ) : ℝ :=
  r * (1 - Real.sqrt (r / (3 * a))) + a * (Real.sqrt (r / (3 * a))) ^ 3

theorem k2Min_def (a r : ℝ) :
    k2Min a r = r * (1 - Real.sqrt (r / (3 * a))) + a * (Real.sqrt (r / (3 * a))) ^ 3 := by
  rfl

@[simp]
theorem k2Min_apply (a r : ℝ) :
    k2Min a r = r * (1 - Real.sqrt (r / (3 * a))) + a * (Real.sqrt (r / (3 * a))) ^ 3 := by
  rfl

/-- Upper fold intercept `K_max = r * (1 + √(r / (3 * a))) - a * (√(r / (3 * a)))^3` for
severe punishment `f(c) = a * (1 - c)^3`. -/
noncomputable def k2Max (a r : ℝ) : ℝ :=
  r * (1 + Real.sqrt (r / (3 * a))) - a * (Real.sqrt (r / (3 * a))) ^ 3

theorem k2Max_def (a r : ℝ) :
    k2Max a r = r * (1 + Real.sqrt (r / (3 * a))) - a * (Real.sqrt (r / (3 * a))) ^ 3 := by
  rfl

@[simp]
theorem k2Max_apply (a r : ℝ) :
    k2Max a r = r * (1 + Real.sqrt (r / (3 * a))) - a * (Real.sqrt (r / (3 * a))) ^ 3 := by
  rfl

/-- At `c2Minus a r = 1 - √(r / (3 * a))`,
`effectiveRate r (punishSevere a) (c2Minus a r) = k2Min a r`. -/
theorem effectiveRate_punishSevere_c2Minus (a r : ℝ) :
    effectiveRate r (punishSevere a) (c2Minus a r) = k2Min a r := by
  rw [effectiveRate_apply, punishSevere_apply, c2Minus_apply, k2Min_apply]
  ring

/-- At `c2Plus a r = 1 + √(r / (3 * a))`,
`effectiveRate r (punishSevere a) (c2Plus a r) = k2Max a r`. -/
theorem effectiveRate_punishSevere_c2Plus (a r : ℝ) :
    effectiveRate r (punishSevere a) (c2Plus a r) = k2Max a r := by
  rw [effectiveRate_apply, punishSevere_apply, c2Plus_apply, k2Max_apply]
  ring

/-- When `a > 0`, `r > 0`, and `r < 3 * a`, the fold intercepts satisfy `k2Min a r < r < k2Max a r`
and `k2Min a r < a`. -/
theorem k2Min_lt_r_lt_k2Max {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hra : r < 3 * a) :
    k2Min a r < r ∧ r < k2Max a r ∧ k2Min a r < a := by
  have h3a : 0 < 3 * a := mul_pos (by norm_num) ha
  set ψ := Real.sqrt (r / (3 * a))
  have hψ_pos : 0 < ψ := Real.sqrt_pos.mpr (div_pos hr h3a)
  have hψ_lt1 : ψ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (div_nonneg hr.le h3a.le) ((div_lt_one h3a).mpr hra)
  have hψ_sq : ψ ^ 2 = r / (3 * a) := Real.sq_sqrt (div_nonneg hr.le h3a.le)
  have hr_eq : r = 3 * a * ψ ^ 2 := by
    rw [hψ_sq]
    field_simp [h3a.ne']
  have h_gap : r - k2Min a r = 2 * a * ψ ^ 3 := by
    rw [k2Min_apply]
    change r - (r * (1 - ψ) + a * ψ ^ 3) = 2 * a * ψ ^ 3
    rw [hr_eq]
    ring
  have h_gap2 : k2Max a r - r = 2 * a * ψ ^ 3 := by
    rw [k2Max_apply]
    change r * (1 + ψ) - a * ψ ^ 3 - r = 2 * a * ψ ^ 3
    rw [hr_eq]
    ring
  have h_left : a - k2Min a r = a * (1 - ψ) ^ 2 * (1 + 2 * ψ) := by
    rw [k2Min_apply]
    change a - (r * (1 - ψ) + a * ψ ^ 3) = a * (1 - ψ) ^ 2 * (1 + 2 * ψ)
    rw [hr_eq]
    ring
  have hψ3_pos : 0 < 2 * a * ψ ^ 3 := mul_pos (mul_pos (by norm_num) ha) (pow_pos hψ_pos 3)
  have hleft_pos : 0 < a * (1 - ψ) ^ 2 * (1 + 2 * ψ) :=
    mul_pos (mul_pos ha (sq_pos_of_pos (sub_pos.mpr hψ_lt1))) (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- In the interior of the nonnegative three-root interval `k2Min a r < K < min a (k2Max a r)`
(`0 < a`, `0 < r`, `r < 3 * a`), the severe-punishment support set
`supportSet (punishSevere a) r K` has cardinality `3`. -/
theorem encard_supportSet_punishSevere_eq_three {a r K : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hra : r < 3 * a) (hK_lo : k2Min a r < K) (hK_a : K < a) (hK_hi : K < k2Max a r) :
    (supportSet (punishSevere a) r K).encard = 3 := by
  set g := effectiveRate r (punishSevere a)
  set c_lo := c2Minus a r
  set c_hi := c2Plus a r
  have hc_lo_pos : 0 < c_lo := (c2Minus_pos_iff ha).mpr hra
  have hc_lt : c_lo < c_hi := by
    rw [show c_lo = c2Minus a r from rfl, show c_hi = c2Plus a r from rfl,
      c2Minus_apply, c2Plus_apply]
    have hψ_pos : 0 < Real.sqrt (r / (3 * a)) :=
      Real.sqrt_pos.mpr (div_pos hr (mul_pos (by norm_num) ha))
    linarith
  have hcont : Continuous g := by
    dsimp only [g]
    rw [effectiveRate_def, punishSevere_def]
    exact (continuous_const.mul continuous_id).add
      (continuous_const.mul ((continuous_const.sub continuous_id).pow 3))
  have hg0 : g 0 = a := by
    simp [g, effectiveRate_apply, punishSevere_apply]
  have hg_lo : g c_lo = k2Min a r := effectiveRate_punishSevere_c2Minus a r
  have hg_hi : g c_hi = k2Max a r := effectiveRate_punishSevere_c2Plus a r
  have hK_ioo1 : K ∈ Set.Ioo (g c_lo) (g 0) := by
    rw [hg0, hg_lo]
    exact ⟨hK_lo, hK_a⟩
  have hK_ioo2 : K ∈ Set.Ioo (g c_lo) (g c_hi) := by
    rw [hg_lo, hg_hi]
    exact ⟨hK_lo, hK_hi⟩
  obtain ⟨c₁, hc₁_mem, hgc₁⟩ := intermediate_value_Ioo' hc_lo_pos.le hcont.continuousOn hK_ioo1
  obtain ⟨c₂, hc₂_mem, hgc₂⟩ := intermediate_value_Ioo hc_lt.le hcont.continuousOn hK_ioo2
  set c_top := max (c_hi + 1) (4 + |K| / a)
  have hc_top_gt : c_hi < c_top := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hc_top_ge4 : 4 ≤ c_top :=
    le_trans (by linarith [abs_nonneg K, div_nonneg (abs_nonneg K) ha.le]) (le_max_right _ _)
  have hg_top : g c_top < K := by
    have hge : 4 + |K| / a ≤ c_top := le_max_right _ _
    have ha_mul : 4 * a + |K| ≤ a * c_top := by
      have htmp := (div_le_iff₀ ha).mp (show |K| / a ≤ c_top - 4 by linarith)
      linarith
    have hcube : 4 * c_top ≤ (c_top - 1) ^ 3 := by
      have hid : (c_top - 1) ^ 3 - 4 * c_top = (c_top - 4) * (c_top ^ 2 + c_top + 3) + 11 := by
        ring
      nlinarith [sq_nonneg c_top]
    have hrc : r * c_top ≤ 3 * a * c_top :=
      mul_le_mul_of_nonneg_right hra.le (by linarith)
    have hacube : 4 * a * c_top ≤ a * (c_top - 1) ^ 3 := by
      nlinarith
    have halg : g c_top = r * c_top - a * (c_top - 1) ^ 3 := by
      simp only [g, effectiveRate_apply, punishSevere_apply]
      ring
    have habs : -|K| ≤ K := neg_abs_le K
    linarith
  have hK_ioo3 : K ∈ Set.Ioo (g c_top) (g c_hi) := by
    rw [hg_hi]
    exact ⟨hg_top, hK_hi⟩
  obtain ⟨c₃, hc₃_mem, hgc₃⟩ := intermediate_value_Ioo' hc_top_gt.le hcont.continuousOn hK_ioo3
  have hne12 : c₁ ≠ c₂ := (lt_trans hc₁_mem.2 hc₂_mem.1).ne
  have hne13 : c₁ ≠ c₃ := (lt_trans hc₁_mem.2 (lt_trans hc_lt hc₃_mem.1)).ne
  have hne23 : c₂ ≠ c₃ := (lt_trans hc₂_mem.2 hc₃_mem.1).ne
  have hsub : ({c₁, c₂, c₃} : Set ℝ) ⊆ supportSet (punishSevere a) r K := by
    intro x hx
    rw [mem_supportSet_iff, ← effectiveRate_apply]
    rcases hx with rfl | rfl | rfl
    · exact ⟨hc₁_mem.1.le, hgc₁⟩
    · exact ⟨le_trans hc_lo_pos.le hc₂_mem.1.le, hgc₂⟩
    · exact ⟨le_trans (le_trans hc_lo_pos.le hc_lt.le) hc₃_mem.1.le, hgc₃⟩
  have hlb : (3 : ℕ∞) ≤ (supportSet (punishSevere a) r K).encard := by
    have hcard : ({c₁, c₂, c₃} : Finset ℝ).card = 3 := by
      simp [hne12, hne13, hne23]
    calc
      (3 : ℕ∞) = (({c₁, c₂, c₃} : Finset ℝ) : Set ℝ).encard := by
        rw [Set.encard_coe_eq_coe_finsetCard, hcard]
        norm_num
      _ ≤ (supportSet (punishSevere a) r K).encard := by
        simpa [Finset.coe_insert, Finset.coe_singleton] using Set.encard_mono hsub
  exact le_antisymm (encard_supportSet_punishSevere_le_three r ha K) hlb

/-- Concrete Example 2 (`a = 1`, `r = 1`, `K = 4 / 5`): the severe-punishment support set
contains three distinct positive roots `c₁ ∈ (1/10, 1/5)`, `c₂ ∈ (3/4, 4/5)`, and
`c₃ ∈ (2, 21/10)` (approximating `0.121`, `0.791`, and `2.088`), and has cardinality `3`. -/
theorem example2_three_roots_and_encard :
    (∃ c₁ ∈ Set.Ioo (1 / 10 : ℝ) (1 / 5),
      c₁ ∈ supportSet (punishSevere 1) 1 (4 / 5)) ∧
    (∃ c₂ ∈ Set.Ioo (3 / 4 : ℝ) (4 / 5),
      c₂ ∈ supportSet (punishSevere 1) 1 (4 / 5)) ∧
    (∃ c₃ ∈ Set.Ioo (2 : ℝ) (21 / 10),
      c₃ ∈ supportSet (punishSevere 1) 1 (4 / 5)) ∧
    (supportSet (punishSevere 1) 1 (4 / 5)).encard = 3 := by
  set g := effectiveRate 1 (punishSevere 1)
  have hcont : Continuous g := by
    dsimp only [g]
    rw [effectiveRate_def, punishSevere_def]
    exact (continuous_const.mul continuous_id).add
      (continuous_const.mul ((continuous_const.sub continuous_id).pow 3))
  have hg1_lo : (4 / 5 : ℝ) < g (1 / 10) := by
    simp only [g, effectiveRate_apply, punishSevere_apply]; norm_num
  have hg1_hi : g (1 / 5) < 4 / 5 := by
    simp only [g, effectiveRate_apply, punishSevere_apply]; norm_num
  have hg2_lo : g (3 / 4) < 4 / 5 := by
    simp only [g, effectiveRate_apply, punishSevere_apply]; norm_num
  have hg2_hi : (4 / 5 : ℝ) < g (4 / 5) := by
    simp only [g, effectiveRate_apply, punishSevere_apply]; norm_num
  have hg3_lo : (4 / 5 : ℝ) < g 2 := by
    simp only [g, effectiveRate_apply, punishSevere_apply]; norm_num
  have hg3_hi : g (21 / 10) < 4 / 5 := by
    simp only [g, effectiveRate_apply, punishSevere_apply]; norm_num
  obtain ⟨c₁, hc₁_ioo, hgc₁⟩ := intermediate_value_Ioo' (by norm_num : (1 / 10 : ℝ) ≤ 1 / 5)
    hcont.continuousOn ⟨hg1_hi, hg1_lo⟩
  obtain ⟨c₂, hc₂_ioo, hgc₂⟩ := intermediate_value_Ioo (by norm_num : (3 / 4 : ℝ) ≤ 4 / 5)
    hcont.continuousOn ⟨hg2_lo, hg2_hi⟩
  obtain ⟨c₃, hc₃_ioo, hgc₃⟩ := intermediate_value_Ioo' (by norm_num : (2 : ℝ) ≤ 21 / 10)
    hcont.continuousOn ⟨hg3_hi, hg3_lo⟩
  have hc₁_supp : c₁ ∈ supportSet (punishSevere 1) 1 (4 / 5) := by
    rw [mem_supportSet_iff, ← effectiveRate_apply]; exact ⟨by linarith [hc₁_ioo.1], hgc₁⟩
  have hc₂_supp : c₂ ∈ supportSet (punishSevere 1) 1 (4 / 5) := by
    rw [mem_supportSet_iff, ← effectiveRate_apply]; exact ⟨by linarith [hc₂_ioo.1], hgc₂⟩
  have hc₃_supp : c₃ ∈ supportSet (punishSevere 1) 1 (4 / 5) := by
    rw [mem_supportSet_iff, ← effectiveRate_apply]; exact ⟨by linarith [hc₃_ioo.1], hgc₃⟩
  have hne12 : c₁ ≠ c₂ := by linarith [hc₁_ioo.2, hc₂_ioo.1]
  have hne13 : c₁ ≠ c₃ := by linarith [hc₁_ioo.2, hc₃_ioo.1]
  have hne23 : c₂ ≠ c₃ := by linarith [hc₂_ioo.2, hc₃_ioo.1]
  have hsub : ({c₁, c₂, c₃} : Set ℝ) ⊆ supportSet (punishSevere 1) 1 (4 / 5) := by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hencard : (supportSet (punishSevere 1) 1 (4 / 5)).encard = 3 := by
    have hcard : ({c₁, c₂, c₃} : Finset ℝ).card = 3 := by simp [hne12, hne13, hne23]
    refine le_antisymm (encard_supportSet_punishSevere_le_three 1 zero_lt_one (4 / 5)) ?_
    calc
      (3 : ℕ∞) = (({c₁, c₂, c₃} : Finset ℝ) : Set ℝ).encard := by
        rw [Set.encard_coe_eq_coe_finsetCard, hcard]; norm_num
      _ ≤ (supportSet (punishSevere 1) 1 (4 / 5)).encard := by
        simpa [Finset.coe_insert, Finset.coe_singleton] using Set.encard_mono hsub
  exact ⟨⟨c₁, hc₁_ioo, hc₁_supp⟩, ⟨c₂, hc₂_ioo, hc₂_supp⟩, ⟨c₃, hc₃_ioo, hc₃_supp⟩, hencard⟩

/-- Equilibrium consumer fraction in Example 2 (`k = 1`, `K = 4 / 5`, `r = 1`): when
`N_star = (4 / 5) * z_star` and `z_star ≠ 0`, `N_star / (z_star + N_star) = 4 / 9`. -/
theorem example2_equilibrium_ratio {N_star z_star : ℝ} (hz : z_star ≠ 0)
    (hN : N_star = (4 / 5) * z_star) :
    N_star / (z_star + N_star) = 4 / 9 := by
  rw [hN]; field_simp [hz]; ring

/-! ### Case 3: Separated punishment and reward `punishSeparated ρ η` -/

/-- For `ρ > 0` and sublinear exponent `0 < η < 1`, `effectiveRate r (punishSeparated ρ η)` is
strictly convex on `[0, ∞)`. -/
theorem strictConvexOn_effectiveRate_punishSeparated_of_lt_one (r : ℝ) {ρ η : ℝ}
    (hρ : 0 < ρ) (hη₀ : 0 < η) (hη₁ : η < 1) :
    StrictConvexOn ℝ (Set.Ici 0) (effectiveRate r (punishSeparated ρ η)) := by
  have hconc_pow : StrictConcaveOn ℝ (Set.Ici 0) (fun c : ℝ ↦ c ^ η) :=
    Real.strictConcaveOn_rpow hη₀ hη₁
  refine ⟨convex_Ici (0 : ℝ), fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hpow := hconc_pow.2 hx hy hxy ha hb hab
  simp only [effectiveRate_apply, punishSeparated_apply, smul_eq_mul] at hpow ⊢
  have hlin : r * (a * x + b * y) + ρ = a * (r * x + ρ) + b * (r * y + ρ) := by
    linear_combination -ρ * hab
  nlinarith

/-- For `ρ > 0` and superlinear exponent `1 < η`, `effectiveRate r (punishSeparated ρ η)` is
strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_effectiveRate_punishSeparated_of_gt_one (r : ℝ) {ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 1 < η) :
    StrictConcaveOn ℝ (Set.Ici 0) (effectiveRate r (punishSeparated ρ η)) := by
  have hconv_pow : StrictConvexOn ℝ (Set.Ici 0) (fun c : ℝ ↦ c ^ η) :=
    strictConvexOn_rpow hη
  refine ⟨convex_Ici (0 : ℝ), fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hpow := hconv_pow.2 hx hy hxy ha hb hab
  simp only [effectiveRate_apply, punishSeparated_apply, smul_eq_mul] at hpow ⊢
  have hlin : r * (a * x + b * y) + ρ = a * (r * x + ρ) + b * (r * y + ρ) := by
    linear_combination -ρ * hab
  nlinarith

/-- Under separated punishment and reward `f(c) = ρ * (1 - c^η)` with `ρ > 0`, `η > 0`, and
`η ≠ 1`, every stationary support set `supportSet (punishSeparated ρ η) r K` has cardinality at
most `2`. -/
theorem encard_supportSet_punishSeparated_le_two (r : ℝ) {ρ η : ℝ}
    (hρ : 0 < ρ) (hη₀ : 0 < η) (hη_ne : η ≠ 1) (K : ℝ) :
    (supportSet (punishSeparated ρ η) r K).encard ≤ 2 := by
  rw [supportSet_def]
  rcases ne_iff_lt_or_gt.mp hη_ne with hη_lt | hη_gt
  · exact encard_levelSet_le_two_of_strictConvexOn
      (strictConvexOn_effectiveRate_punishSeparated_of_lt_one r hρ hη₀ hη_lt) K
  · exact encard_levelSet_le_two_of_strictConcaveOn
      (strictConcaveOn_effectiveRate_punishSeparated_of_gt_one r hρ hη_gt) K

end SupportClassification

/-! ## Prisoner's Dilemma payoff reformulation -/

section PrisonersDilemma

/-- Two-player symmetric commons game payoff matrix (Figure 14) with strategies
`true = over-consume` and `false = under-consume`, over-consumption harvest benefit `b_over`,
under-consumption sustainable benefit `b_under`, cooperation/restraint cost `c_coop`, and
punishment/reward adjustments `f_over` (for over-consumption) and `f_under` (for
under-consumption). -/
def commonsGamePayoff (b_over b_under c_coop f_over f_under : ℝ) : Bool → Bool → ℝ
  | true, false => b_over + f_over
  | false, false => b_under - c_coop + f_under
  | true, true => f_over
  | false, true => -c_coop + f_under

theorem commonsGamePayoff_def (b_over b_under c_coop f_over f_under : ℝ) :
    commonsGamePayoff b_over b_under c_coop f_over f_under = fun s₁ s₂ ↦
      match s₁, s₂ with
      | true, false => b_over + f_over
      | false, false => b_under - c_coop + f_under
      | true, true => f_over
      | false, true => -c_coop + f_under := by
  rfl

@[simp]
theorem commonsGamePayoff_true_false (b_over b_under c_coop f_over f_under : ℝ) :
    commonsGamePayoff b_over b_under c_coop f_over f_under true false = b_over + f_over := by
  rfl

@[simp]
theorem commonsGamePayoff_false_false (b_over b_under c_coop f_over f_under : ℝ) :
    commonsGamePayoff b_over b_under c_coop f_over f_under false false =
      b_under - c_coop + f_under := by
  rfl

@[simp]
theorem commonsGamePayoff_true_true (b_over b_under c_coop f_over f_under : ℝ) :
    commonsGamePayoff b_over b_under c_coop f_over f_under true true = f_over := by
  rfl

@[simp]
theorem commonsGamePayoff_false_true (b_over b_under c_coop f_over f_under : ℝ) :
    commonsGamePayoff b_over b_under c_coop f_over f_under false true = -c_coop + f_under := by
  rfl

/-- Without punishment or reward (`f_over = 0`, `f_under = 0`), when `0 < c_coop`,
`0 < b_under - c_coop`, and `b_under - c_coop < b_over`, the commons game is a Prisoner's Dilemma:
over-consumption (`true`) strictly dominates under-consumption (`false`) against every opponent
strategy `s`, yet mutual under-consumption `(false, false)` strictly Pareto-dominates mutual
over-consumption `(true, true)`. -/
theorem prisonersDilemma_without_punishment {b_over b_under c_coop : ℝ}
    (hc : 0 < c_coop) (hR : 0 < b_under - c_coop) (hTR : b_under - c_coop < b_over) :
    (∀ s : Bool,
      commonsGamePayoff b_over b_under c_coop 0 0 false s <
        commonsGamePayoff b_over b_under c_coop 0 0 true s) ∧
      commonsGamePayoff b_over b_under c_coop 0 0 true true <
        commonsGamePayoff b_over b_under c_coop 0 0 false false := by
  refine ⟨fun s ↦ ?_, ?_⟩
  · cases s <;> simp <;> linarith
  · simp
    linarith

/-- Resolution of the tragedy of the commons via punishment and reward: whenever
`b_over + f_over < b_under - c_coop + f_under` and `f_over < b_under - c_coop + f_under`,
mutual under-consumption `(false, false)` is a strict symmetric Nash equilibrium and strictly
Pareto-dominates mutual over-consumption `(true, true)`. -/
theorem punishment_resolves_prisonersDilemma {b_over b_under c_coop f_over f_under : ℝ}
    (hNash : b_over + f_over < b_under - c_coop + f_under)
    (hPareto : f_over < b_under - c_coop + f_under) :
    commonsGamePayoff b_over b_under c_coop f_over f_under true false <
        commonsGamePayoff b_over b_under c_coop f_over f_under false false ∧
      commonsGamePayoff b_over b_under c_coop f_over f_under true true <
        commonsGamePayoff b_over b_under c_coop f_over f_under false false := by
  simp only [commonsGamePayoff_true_false, commonsGamePayoff_false_false,
    commonsGamePayoff_true_true]
  exact ⟨hNash, hPareto⟩

/-- When punishment and reward satisfy both `b_over + f_over < b_under - c_coop + f_under` and
`f_over < -c_coop + f_under`, under-consumption (`false`) strictly dominates over-consumption
(`true`) against every opponent strategy `s : Bool`. -/
theorem punishment_strictly_dominant_underConsume {b_over b_under c_coop f_over f_under : ℝ}
    (hNash : b_over + f_over < b_under - c_coop + f_under)
    (hSucker : f_over < -c_coop + f_under) (s : Bool) :
    commonsGamePayoff b_over b_under c_coop f_over f_under true s <
      commonsGamePayoff b_over b_under c_coop f_over f_under false s := by
  cases s <;> simp <;> linarith

end PrisonersDilemma

end Papers.arxiv_1212_3807

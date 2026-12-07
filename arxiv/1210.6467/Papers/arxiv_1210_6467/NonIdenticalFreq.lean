module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Borresen, D. Broomhead, "Desynchronizing
   Networks Using Phase Resetting", arXiv:1210.6467 (v2), https://arxiv.org/abs/1210.6467v2.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_1210_6467.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 3: Systems with Non-Identical Frequencies

Formalization of Section 3 (`sec:NIF`, `PLASub.tex:370-420`, `fig:Overtake2`) of Borresen and
Broomhead, *"Desynchronizing Networks Using Phase Resetting"* (`arXiv:1210.6467v2`), covering:

1. **Overtaking strip and hitting-time criteria** (`fig:Overtake2`):
   `left_edge_non_overtaking_iff`, `left_edge_mem_overtakingStrip_iff`,
   `left_edge_not_mem_overtakingStrip_iff`, `bottom_edge_not_mem_overtakingStrip`,
   `bottom_edge_hits_right_first`, `altReturnMap_of_nonOvertaking`.
2. **Monotonicity in the frequency ratio and critical ratio bounds $1.11 < \rho_c < 1.12$**:
   `altReturnMap_mono_rho`, `exists_nonOvertaking_fixedPt_of_le_111`,
   `exists_nonOvertaking_fixedPt_111`, `no_nonOvertaking_fixedPt_112`.
3. **Source erratum counterexample (`PLASub.tex:401`)**:
   `literalPaperAltMap_fixedPt_at_112`.

## Main declarations

- `Papers.arxiv_1210_6467.left_edge_non_overtaking_iff`,
  `Papers.arxiv_1210_6467.left_edge_mem_overtakingStrip_iff`,
  `Papers.arxiv_1210_6467.left_edge_not_mem_overtakingStrip_iff`,
  `Papers.arxiv_1210_6467.bottom_edge_not_mem_overtakingStrip`,
  `Papers.arxiv_1210_6467.bottom_edge_hits_right_first`,
  `Papers.arxiv_1210_6467.altReturnMap_of_nonOvertaking`
- `Papers.arxiv_1210_6467.altReturnMap_mono_rho`,
  `Papers.arxiv_1210_6467.exists_nonOvertaking_fixedPt_of_le_111`,
  `Papers.arxiv_1210_6467.exists_nonOvertaking_fixedPt_111`,
  `Papers.arxiv_1210_6467.no_nonOvertaking_fixedPt_112`
- `Papers.arxiv_1210_6467.literalPaperAltMap_fixedPt_at_112`

## Source correspondence & errata

- `PLASub.tex`: `sec:NIF` (`PLASub.tex:370-420`, `fig:Overtake2`).
- See `README.md#formalization-notes` for the reciprocal frequency ratio in `PLASub.tex:401`.
-/

public section

namespace Papers.arxiv_1210_6467

/-! ### Non-overtaking geometry and alternating return map -/

/-- From `(0, y)`, oscillator 2 fires before oscillator 1 iff `y > 1 - 1 / (ω₁ / ω₂)`. -/
theorem left_edge_non_overtaking_iff {ω₁ ω₂ y : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    (1 - y) / ω₂ < 1 / ω₁ ↔ 1 - 1 / (ω₁ / ω₂) < y := by
  rw [div_lt_div_iff₀ hω₂ hω₁, one_mul, one_div_div, sub_lt_comm, lt_div_iff₀ hω₁]

/-- A left-edge state `(0, y)` with `y ∈ (0, 1)` lies in the hashed `overtakingStrip ρ` iff
`y ≤ 1 - 1 / ρ`. -/
theorem left_edge_mem_overtakingStrip_iff {ρ y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    (0, y) ∈ overtakingStrip ρ ↔ y ≤ 1 - 1 / ρ := by
  rw [mem_overtakingStrip_iff]; simp [hy.1.le, hy.2.le]

/-- A left-edge state `(0, y)` with `y ∈ (0, 1)` lies outside the hashed `overtakingStrip ρ`
(the non-overtaking regime of `fig:Overtake2`) iff `1 - 1 / ρ < y`. -/
theorem left_edge_not_mem_overtakingStrip_iff {ρ y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    (0, y) ∉ overtakingStrip ρ ↔ 1 - 1 / ρ < y := by
  rw [left_edge_mem_overtakingStrip_iff hy, not_le]

/-- Every bottom-edge state `(x, 0)` with `0 < x` lies outside the hashed `overtakingStrip ρ`
for positive frequency ratio `ρ > 0`. -/
theorem bottom_edge_not_mem_overtakingStrip {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) :
    (x, 0) ∉ overtakingStrip ρ := by
  rw [mem_overtakingStrip_iff]
  rintro ⟨_, _, _, _, hle, _⟩
  have hpos : 0 < (1 / ρ) * x := mul_pos (one_div_pos.mpr hρ) hx
  linarith

/-- From a bottom-edge state `(x, 0)` with `x ∈ (0, 1)` and `ω₁ / ω₂ > 1`, oscillator 1 fires
strictly before oscillator 2. -/
theorem bottom_edge_hits_right_first {ω₁ ω₂ x : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂)
    (hρ : 1 < ω₁ / ω₂) (hx : x ∈ Set.Ioo 0 1) : (1 - x) / ω₁ < 1 / ω₂ :=
  (div_lt_div_of_pos_right (sub_lt_self 1 hx.1) hω₁).trans
    ((one_div_lt_one_div hω₁ hω₂).mpr ((one_lt_div hω₂).mp hρ))

/-- Exact alternating return-map derivation on the bottom edge when `y > 1 - 1 / ρ`. -/
theorem altReturnMap_of_nonOvertaking {ω₁ ω₂ x : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂)
    (hρ : 1 < ω₁ / ω₂) (hx : x ∈ Set.Ioo (1 - 1 / (ω₁ / ω₂)) 1)
    (hy : 1 - 1 / (ω₁ / ω₂) < interactionFn ((1 / (ω₁ / ω₂)) * (1 - x))) :
    let ρ := ω₁ / ω₂; let t₁ := (1 - x) / ω₁; let x₂₁ := ω₂ * t₁
    let y := interactionFn x₂₁; let t₂ := (1 - y) / ω₂; let x₁₂ := ω₁ * t₂
    x₂₁ ∈ Set.Ioo 0 1 ∧ t₁ < 1 / ω₂ ∧ t₂ < 1 / ω₁ ∧
      x₁₂ ∈ Set.Ioo 0 1 ∧ interactionFn x₁₂ = altReturnMap ρ x := by
  have hρpos : 0 < ω₁ / ω₂ := div_pos hω₁ hω₂
  have hx0 : 0 < x := (sub_pos.mpr ((div_lt_one hρpos).mpr hρ)).trans hx.1
  have ht₁_lt := bottom_edge_hits_right_first hω₁ hω₂ hρ ⟨hx0, hx.2⟩
  have hx₂₁_eq : ω₂ * ((1 - x) / ω₁) = (1 / (ω₁ / ω₂)) * (1 - x) := by
    field_simp [hω₁.ne', hω₂.ne']
  have hx₂₁_mem : ω₂ * ((1 - x) / ω₁) ∈ Set.Ioo 0 1 :=
    ⟨mul_pos hω₂ (div_pos (sub_pos.mpr hx.2) hω₁), (lt_div_iff₀' hω₂).mp ht₁_lt⟩
  have hy_lt : interactionFn (ω₂ * ((1 - x) / ω₁)) < 1 := by
    have harg_lt : (1 / (ω₁ / ω₂)) * (1 - x) < 1 := hx₂₁_eq ▸ hx₂₁_mem.2
    have harg_pos : 0 < (1 / (ω₁ / ω₂)) * (1 - x) := hx₂₁_eq ▸ hx₂₁_mem.1
    have h1 := mul_lt_mul_of_pos_left harg_lt
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num)) : (0 : ℝ) < Real.exp 2 - 1)
    have h2 := mul_lt_mul_of_neg_left harg_lt
      (sub_neg.mpr (Real.exp_lt_one_iff.mpr (by norm_num)) : Real.exp (-2) - 1 < (0 : ℝ))
    have hpos1 : 0 < 1 + (Real.exp 2 - 1) * ((1 / (ω₁ / ω₂)) * (1 - x)) := by nlinarith
    have hlt1 : 1 + (Real.exp 2 - 1) * ((1 / (ω₁ / ω₂)) * (1 - x)) < Real.exp 2 := by linarith
    have hlt2 : Real.exp (-2) < 1 + (Real.exp (-2) - 1) * ((1 / (ω₁ / ω₂)) * (1 - x)) := by
      linarith
    rw [hx₂₁_eq, interactionFn_def]
    have hl1 := (Real.log_lt_log hpos1 hlt1).trans_eq (Real.log_exp 2)
    have hl2 := (Real.log_exp (-2)).symm.trans_lt (Real.log_lt_log (Real.exp_pos (-2)) hlt2)
    linarith
  have ht₂_lt := (left_edge_non_overtaking_iff hω₁ hω₂).mpr (hx₂₁_eq ▸ hy)
  have hx₁₂_eq : ω₁ * ((1 - interactionFn (ω₂ * ((1 - x) / ω₁))) / ω₂) =
      (ω₁ / ω₂) * (1 - interactionFn ((1 / (ω₁ / ω₂)) * (1 - x))) := by rw [hx₂₁_eq]; ring
  refine ⟨hx₂₁_mem, ht₁_lt, ht₂_lt, ?_, ?_⟩
  · exact ⟨mul_pos hω₁ (div_pos (sub_pos.mpr hy_lt) hω₂), (lt_div_iff₀' hω₁).mp ht₂_lt⟩
  · rw [altReturnMap_def, hx₁₂_eq]

/-! ### Interval-arithmetic bounds for `interactionFn` and `altReturnMap` -/

private lemma exp_two_bounds :
    (7389056 / 1000000 : ℝ) < Real.exp 2 ∧ Real.exp 2 < (7389057 / 1000000 : ℝ) := by
  have hlo : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by
    simpa [show (27182818283 / 10000000000 : ℝ) = 2.7182818283 by norm_num] using
      Real.exp_one_gt_d9
  have hhi : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by
    simpa [show (27182818286 / 10000000000 : ℝ) = 2.7182818286 by norm_num] using
      Real.exp_one_lt_d9
  have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  rw [hsq]; exact ⟨by nlinarith, by nlinarith⟩

private lemma exp_neg_two_bounds :
    (135335 / 1000000 : ℝ) < Real.exp (-2) ∧ Real.exp (-2) < (135336 / 1000000 : ℝ) := by
  have hlo := one_div_lt_one_div_of_lt (Real.exp_pos 2) exp_two_bounds.2
  have hhi := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 7389056 / 1000000) exp_two_bounds.1
  rw [one_div, one_div, ← Real.exp_neg] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma arg1_pos {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + (Real.exp 2 - 1) * x := by
  have : (0 : ℝ) < Real.exp 2 - 1 := by linarith [exp_two_bounds.1]
  nlinarith

private lemma arg2_pos {x : ℝ} (hx : x ≤ 115 / 100) : 0 < 1 + (Real.exp (-2) - 1) * x := by
  have hneg : Real.exp (-2) - 1 < (0 : ℝ) := by linarith [exp_neg_two_bounds.2]
  have hgt : (135335 / 1000000 : ℝ) - 1 < Real.exp (-2) - 1 := by linarith [exp_neg_two_bounds.1]
  by_cases hx0 : 0 ≤ x
  · have := mul_le_mul_of_nonpos_left hx hneg.le; nlinarith
  · have : x < 0 := lt_of_not_ge hx0; nlinarith

private noncomputable def interactionFnDeriv (u : ℝ) : ℝ :=
  (Real.exp 2 ^ 2 - 1) / ((Real.exp 2 + 1) ^ 2 - (Real.exp 2 - 1) ^ 2 * (2 * u - 1) ^ 2)

private lemma hasDerivAt_interactionFn_ext {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 115 / 100) :
    HasDerivAt interactionFn
      ((1 / 4 : ℝ) * ((Real.exp 2 - 1) / (1 + (Real.exp 2 - 1) * x) -
        (Real.exp (-2) - 1) / (1 + (Real.exp (-2) - 1) * x))) x := by
  have hfun : interactionFn = fun t ↦ (1 / 4 : ℝ) *
      (Real.log (1 + (Real.exp 2 - 1) * t) - Real.log (1 + (Real.exp (-2) - 1) * t)) :=
    funext interactionFn_def
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + (Real.exp 2 - 1) * t) (Real.exp 2 - 1) x := by
    simpa using ((hasDerivAt_id x).const_mul (Real.exp 2 - 1)).const_add (1 : ℝ)
  have hd2 : HasDerivAt (fun t : ℝ ↦ 1 + (Real.exp (-2) - 1) * t) (Real.exp (-2) - 1) x := by
    simpa using ((hasDerivAt_id x).const_mul (Real.exp (-2) - 1)).const_add (1 : ℝ)
  exact ((hd1.log (arg1_pos hx0).ne').sub (hd2.log (arg2_pos hx1).ne')).const_mul (1 / 4 : ℝ)

private lemma hasDerivAt_interactionFn_simp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 115 / 100) :
    HasDerivAt interactionFn (interactionFnDeriv x) x := by
  convert hasDerivAt_interactionFn_ext hx0 hx1 using 1
  have h1 : 1 + (Real.exp 2 - 1) * x ≠ 0 := (arg1_pos hx0).ne'
  have h2 : 1 + (Real.exp (-2) - 1) * x ≠ 0 := (arg2_pos hx1).ne'
  have hepos : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
  have hden : (Real.exp 2 + 1) ^ 2 - (Real.exp 2 - 1) ^ 2 * (2 * x - 1) ^ 2 =
      4 * (1 + (Real.exp 2 - 1) * x) * (Real.exp 2 * (1 + (Real.exp (-2) - 1) * x)) := by
    rw [Real.exp_neg 2]; field_simp [hepos]; ring
  have hnum : Real.exp 2 ^ 2 - 1 = Real.exp 2 * ((Real.exp 2 - 1) *
      (1 + (Real.exp (-2) - 1) * x) - (Real.exp (-2) - 1) * (1 + (Real.exp 2 - 1) * x)) := by
    rw [Real.exp_neg 2]; field_simp [hepos]; ring
  rw [interactionFnDeriv, hden, hnum]; field_simp [hepos, h1, h2]

private lemma strictMonoOn_interactionFn_ext :
    StrictMonoOn interactionFn (Set.Icc 0 (115 / 100)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (115 / 100))
    (fun _ hx ↦ (hasDerivAt_interactionFn_ext hx.1 hx.2).continuousAt.continuousWithinAt)
    (fun _ hx ↦ (hasDerivAt_interactionFn_ext (interior_subset hx).1
      (interior_subset hx).2).hasDerivWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hp1 := div_pos (by linarith [exp_two_bounds.1] : (0 : ℝ) < Real.exp 2 - 1) (arg1_pos hx.1.le)
  have hp2 := div_neg_of_neg_of_pos
    (by linarith [exp_neg_two_bounds.2] : Real.exp (-2) - 1 < (0 : ℝ)) (arg2_pos hx.2.le)
  linarith

private lemma interactionFn_continuousOn_ext :
    ContinuousOn interactionFn (Set.Icc 0 (115 / 100)) :=
  fun _ hx ↦ (hasDerivAt_interactionFn_ext hx.1 hx.2).continuousAt.continuousWithinAt

private lemma interactionFn_nonneg_ext {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 115 / 100) :
    0 ≤ interactionFn x := by
  have hm := strictMonoOn_interactionFn_ext.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  simpa [interactionFn_def] using hm

private lemma interactionFn_le_one_ext {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    interactionFn x ≤ 1 := by
  have hm := strictMonoOn_interactionFn_ext.monotoneOn
    ⟨hx0, hx1.trans (by norm_num)⟩ ⟨zero_le_one, by norm_num⟩ hx1
  have hf1 : interactionFn 1 = 1 := by rw [interactionFn_def]; simp [Real.log_exp]; ring
  linarith

private lemma interactionFn_half_ext : interactionFn (1 / 2) = 1 / 2 := by
  rw [interactionFn_def]
  have hepos : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
  have h1 : 1 + (Real.exp 2 - 1) * (1 / 2 : ℝ) = (Real.exp 2 + 1) / 2 := by ring
  have h2 : 1 + (Real.exp (-2) - 1) * (1 / 2 : ℝ) = (Real.exp 2 + 1) / (2 * Real.exp 2) := by
    rw [Real.exp_neg]; field_simp [hepos]; ring
  have hp1 : (Real.exp 2 + 1) / 2 ≠ 0 := by linarith [Real.exp_pos 2]
  have hp2 : (Real.exp 2 + 1) / (2 * Real.exp 2) ≠ 0 :=
    div_ne_zero (by linarith [Real.exp_pos 2]) (by positivity)
  have hdiv : ((Real.exp 2 + 1) / 2) / ((Real.exp 2 + 1) / (2 * Real.exp 2)) = Real.exp 2 := by
    field_simp [hepos, hp1]
  rw [h1, h2, ← Real.log_div hp1 hp2, hdiv, Real.log_exp]; norm_num

private noncomputable def logApprox (s : ℝ) (k : ℤ) (u : ℝ) : ℝ :=
  (if 0 ≤ s * k then (k : ℝ) * (6931471808 / 10000000000 : ℝ)
    else (k : ℝ) * (6931471803 / 10000000000 : ℝ)) +
  (2 * (((u / (2 : ℝ) ^ k - 1) / (u / (2 : ℝ) ^ k + 1)) +
      ((u / (2 : ℝ) ^ k - 1) / (u / (2 : ℝ) ^ k + 1)) ^ 3 / 3) +
    s * (2 * |((u / (2 : ℝ) ^ k - 1) / (u / (2 : ℝ) ^ k + 1))| ^ 5 /
      (1 - ((u / (2 : ℝ) ^ k - 1) / (u / (2 : ℝ) ^ k + 1)) ^ 2)))

private lemma log_two_pow_approx (k : ℤ) {v : ℝ} (hv : 0 < v) :
    |Real.log v - (k : ℝ) * Real.log 2 -
        2 * (((v / (2 : ℝ) ^ k - 1) / (v / (2 : ℝ) ^ k + 1)) +
          ((v / (2 : ℝ) ^ k - 1) / (v / (2 : ℝ) ^ k + 1)) ^ 3 / 3)| ≤
      2 * |((v / (2 : ℝ) ^ k - 1) / (v / (2 : ℝ) ^ k + 1))| ^ 5 /
        (1 - ((v / (2 : ℝ) ^ k - 1) / (v / (2 : ℝ) ^ k + 1)) ^ 2) := by
  have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  set w := v / (2 : ℝ) ^ k
  have hw : 0 < w := div_pos hv hs
  set t := (w - 1) / (w + 1)
  have ht_lt : |t| < 1 := by
    rw [abs_lt]; have hw1 : 0 < w + 1 := by linarith
    exact ⟨(lt_div_iff₀ hw1).mpr (by linarith), (div_lt_iff₀ hw1).mpr (by linarith)⟩
  have hw_eq : (1 + t) / (1 - t) = w := by
    have hw1 : w + 1 ≠ 0 := by linarith
    simp only [t]; field_simp [hw1]; ring
  have hser := Real.sum_range_sub_log_div_le ht_lt 2
  rw [hw_eq, Finset.sum_range_succ, Finset.sum_range_one] at hser
  have hnorm : t ^ (2 * 0 + 1) / (2 * (0 : ℕ) + 1 : ℝ) +
      t ^ (2 * 1 + 1) / (2 * (1 : ℕ) + 1 : ℝ) = t + t ^ 3 / 3 := by norm_num
  have hpow5 : (2 * 2 + 1 : ℕ) = 5 := rfl
  rw [hnorm, hpow5] at hser
  have hlogw : Real.log w = Real.log v - (k : ℝ) * Real.log 2 := by
    rw [show w = v / (2 : ℝ) ^ k from rfl, Real.log_div hv.ne' hs.ne', Real.log_zpow]
  have hhalf : |1 / 2 * Real.log w - (t + t ^ 3 / 3)| =
      (1 / 2 : ℝ) * |Real.log w - 2 * (t + t ^ 3 / 3)| := by
    rw [show 1 / 2 * Real.log w - (t + t ^ 3 / 3) =
      (1 / 2 : ℝ) * (Real.log w - 2 * (t + t ^ 3 / 3)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [hhalf, hlogw] at hser
  have h2 := mul_le_mul_of_nonneg_left hser (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_div_assoc] at h2; linarith

private lemma log_two_bounds :
    (6931471803 / 10000000000 : ℝ) < Real.log 2 ∧ Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
  ⟨by simpa [show (6931471803 / 10000000000 : ℝ) = 0.6931471803 by norm_num] using
      Real.log_two_gt_d9,
   by simpa [show (6931471808 / 10000000000 : ℝ) = 0.6931471808 by norm_num] using
      Real.log_two_lt_d9⟩

private lemma logApprox_neg_le (k : ℤ) {a u : ℝ} (ha : 0 < a) (hau : a ≤ u) :
    logApprox (-1) k a ≤ Real.log u := by
  have hk_log : (if 0 ≤ (-1 : ℝ) * k then (k : ℝ) * (6931471808 / 10000000000 : ℝ)
      else (k : ℝ) * (6931471803 / 10000000000 : ℝ)) ≤ (k : ℝ) * Real.log 2 := by
    split_ifs with hk
    · have hk0 : (k : ℝ) ≤ 0 := by linarith
      exact mul_le_mul_of_nonpos_left log_two_bounds.2.le hk0
    · have hk0 : (0 : ℝ) ≤ k := by linarith
      exact mul_le_mul_of_nonneg_left log_two_bounds.1.le hk0
  have h1 := (abs_le.mp (log_two_pow_approx k ha)).1
  have hlog_le := Real.log_le_log ha hau
  rw [logApprox]; linarith

private lemma le_logApprox_pos (k : ℤ) {b u : ℝ} (hu : 0 < u) (hub : u ≤ b) :
    Real.log u ≤ logApprox 1 k b := by
  have hk_log : (k : ℝ) * Real.log 2 ≤
      if 0 ≤ (1 : ℝ) * k then (k : ℝ) * (6931471808 / 10000000000 : ℝ)
      else (k : ℝ) * (6931471803 / 10000000000 : ℝ) := by
    split_ifs with hk
    · have hk0 : (0 : ℝ) ≤ k := by linarith
      exact mul_le_mul_of_nonneg_left log_two_bounds.2.le hk0
    · have hk0 : (k : ℝ) ≤ 0 := by linarith
      exact mul_le_mul_of_nonpos_left log_two_bounds.1.le hk0
  have h2 := (abs_le.mp (log_two_pow_approx k (hu.trans_le hub))).2
  have hlog_le := Real.log_le_log hu hub
  rw [logApprox]; linarith

private lemma interactionFn_ge_of_bounds (k₁ k₂ : ℤ) (x_lo : ℝ) {x L : ℝ}
    (hx_lo : 0 ≤ x_lo) (hax : x_lo ≤ x) (hx_le : x ≤ 115 / 100)
    (hL : L ≤ (1 / 4 : ℝ) * (logApprox (-1) k₁ (1 + (7389056 / 1000000 - 1 : ℝ) * x_lo) -
      logApprox 1 k₂ (1 + (135336 / 1000000 - 1 : ℝ) * x_lo))) : L ≤ interactionFn x := by
  have hx_lo_le : x_lo ≤ 115 / 100 := hax.trans hx_le
  have hmono := strictMonoOn_interactionFn_ext.monotoneOn
    ⟨hx_lo, hx_lo_le⟩ ⟨hx_lo.trans hax, hx_le⟩ hax
  have ha₁_pos : 0 < 1 + (7389056 / 1000000 - 1 : ℝ) * x_lo := by nlinarith
  have ha₁_le : 1 + (7389056 / 1000000 - 1 : ℝ) * x_lo ≤ 1 + (Real.exp 2 - 1) * x_lo := by
    linarith [mul_le_mul_of_nonneg_right
      (by linarith [exp_two_bounds.1] : (7389056 / 1000000 - 1 : ℝ) ≤ Real.exp 2 - 1) hx_lo]
  have hb₂_ge : 1 + (Real.exp (-2) - 1) * x_lo ≤ 1 + (135336 / 1000000 - 1 : ℝ) * x_lo := by
    linarith [mul_le_mul_of_nonneg_right
      (by linarith [exp_neg_two_bounds.2] : Real.exp (-2) - 1 ≤ 135336 / 1000000 - 1) hx_lo]
  have hl1' := logApprox_neg_le k₁ ha₁_pos ha₁_le
  have hl2' := le_logApprox_pos k₂ (arg2_pos hx_lo_le) hb₂_ge
  rw [interactionFn_def x_lo, interactionFn_def x] at hmono; rw [interactionFn_def x]; linarith

private lemma interactionFn_le_of_bounds (k₁ k₂ : ℤ) (x_hi : ℝ) {x U : ℝ}
    (hx_0 : 0 ≤ x) (hxb : x ≤ x_hi) (hx_hi_le : x_hi ≤ 115 / 100)
    (hU : (1 / 4 : ℝ) * (logApprox 1 k₁ (1 + (7389057 / 1000000 - 1 : ℝ) * x_hi) -
      logApprox (-1) k₂ (1 + (135335 / 1000000 - 1 : ℝ) * x_hi)) ≤ U) : interactionFn x ≤ U := by
  have hx_hi_0 : 0 ≤ x_hi := hx_0.trans hxb
  have hmono := strictMonoOn_interactionFn_ext.monotoneOn ⟨hx_0, hxb.trans hx_hi_le⟩
    ⟨hx_hi_0, hx_hi_le⟩ hxb
  have ha₂_pos : 0 < 1 + (135335 / 1000000 - 1 : ℝ) * x_hi := by nlinarith
  have hb₁_ge : 1 + (Real.exp 2 - 1) * x_hi ≤ 1 + (7389057 / 1000000 - 1 : ℝ) * x_hi := by
    linarith [mul_le_mul_of_nonneg_right
      (by linarith [exp_two_bounds.2] : Real.exp 2 - 1 ≤ 7389057 / 1000000 - 1) hx_hi_0]
  have ha₂_le : 1 + (135335 / 1000000 - 1 : ℝ) * x_hi ≤ 1 + (Real.exp (-2) - 1) * x_hi := by
    linarith [mul_le_mul_of_nonneg_right
      (by linarith [exp_neg_two_bounds.1] : 135335 / 1000000 - 1 ≤ Real.exp (-2) - 1) hx_hi_0]
  have hl1' := le_logApprox_pos k₁ (arg1_pos hx_hi_0) hb₁_ge
  have hl2' := logApprox_neg_le k₂ ha₂_pos ha₂_le
  rw [interactionFn_def x, interactionFn_def x_hi] at hmono; rw [interactionFn_def x]; linarith

private lemma strictMonoOn_altReturnMap {ρ : ℝ} (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 115 / 100) :
    StrictMonoOn (altReturnMap ρ) (Set.Icc 0 1) := by
  intro a ha b hb hab
  have hρpos : 0 < ρ := by linarith
  have h1ρ : 1 / ρ ≤ 1 := (div_le_one hρpos).mpr hρ1
  have ha1 : (1 / ρ) * (1 - b) ∈ Set.Icc 0 (115 / 100) :=
    ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hb.2), by nlinarith [hb.1, hb.2]⟩
  have ha2 : (1 / ρ) * (1 - a) ∈ Set.Icc 0 (115 / 100) :=
    ⟨mul_nonneg (by positivity) (sub_nonneg.mpr ha.2), by nlinarith [ha.1, ha.2]⟩
  have hy_lt := strictMonoOn_interactionFn_ext ha1 ha2
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hab 1) (div_pos one_pos hρpos))
  have hu1 : ρ * (1 - interactionFn ((1 / ρ) * (1 - a))) ∈ Set.Icc 0 (115 / 100) :=
    ⟨mul_nonneg hρpos.le (sub_nonneg.mpr
        (interactionFn_le_one_ext ha2.1 (by nlinarith [ha.1, ha.2]))),
      by nlinarith [interactionFn_nonneg_ext ha2.1 ha2.2]⟩
  have hu2 : ρ * (1 - interactionFn ((1 / ρ) * (1 - b))) ∈ Set.Icc 0 (115 / 100) :=
    ⟨mul_nonneg hρpos.le (sub_nonneg.mpr
        (interactionFn_le_one_ext ha1.1 (by nlinarith [hb.1, hb.2]))),
      by nlinarith [interactionFn_nonneg_ext ha1.1 ha1.2]⟩
  rw [altReturnMap_def, altReturnMap_def]
  exact strictMonoOn_interactionFn_ext hu1 hu2
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hy_lt 1) hρpos)

private lemma continuousOn_compReturn {c ρ : ℝ} (hc0 : 0 ≤ c) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 115 / 100) {a b : ℝ} (hb1 : b ≤ 1) (hca : c * (1 - a) ≤ 1) :
    ContinuousOn (fun x ↦ interactionFn (ρ * (1 - interactionFn (c * (1 - x)))))
      (Set.Icc a b) := by
  have hmap1 : Set.MapsTo (fun x : ℝ ↦ c * (1 - x)) (Set.Icc a b) (Set.Icc 0 (115 / 100)) :=
    fun _ hx ↦ ⟨mul_nonneg hc0 (sub_nonneg.mpr (hx.2.trans hb1)), by nlinarith [hx.1, hx.2]⟩
  have hcont1 := interactionFn_continuousOn_ext.comp (by fun_prop) hmap1
  have hmap2 : Set.MapsTo (fun x : ℝ ↦ ρ * (1 - interactionFn (c * (1 - x))))
      (Set.Icc a b) (Set.Icc 0 (115 / 100)) := by
    intro x hx
    have hy0 := interactionFn_nonneg_ext (hmap1 hx).1 (hmap1 hx).2
    have hy1 := interactionFn_le_one_ext (hmap1 hx).1 (by nlinarith [hx.1, hx.2])
    exact ⟨mul_nonneg hρ0 (sub_nonneg.mpr hy1), by nlinarith⟩
  exact interactionFn_continuousOn_ext.comp (continuousOn_const.mul (continuousOn_const.sub hcont1))
    hmap2

private lemma altReturnMap_ge_of_bounds (k₁ k₂ k₃ k₄ : ℤ) {ρ x : ℝ} (u₁ y_hi L : ℝ)
    (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 115 / 100) (hx1 : x ≤ 1)
    (hu₁ : (1 / ρ) * (1 - x) ≤ u₁) (hu₁_le : u₁ ≤ 115 / 100) (hy_hi_nn : 0 ≤ ρ * (1 - y_hi))
    (h1 : (1 / 4 : ℝ) * (logApprox 1 k₁ (1 + (7389057 / 1000000 - 1 : ℝ) * u₁) -
      logApprox (-1) k₂ (1 + (135335 / 1000000 - 1 : ℝ) * u₁)) ≤ y_hi)
    (h2 : L ≤ (1 / 4 : ℝ) * (logApprox (-1) k₃ (1 + (7389056 / 1000000 - 1 : ℝ) *
        (ρ * (1 - y_hi))) -
      logApprox 1 k₄ (1 + (135336 / 1000000 - 1 : ℝ) * (ρ * (1 - y_hi))))) :
    L ≤ altReturnMap ρ x := by
  have hρpos : 0 < ρ := by linarith
  have ha0 : 0 ≤ (1 / ρ) * (1 - x) := mul_nonneg (by positivity) (sub_nonneg.mpr hx1)
  have hy := interactionFn_le_of_bounds k₁ k₂ u₁ ha0 hu₁ hu₁_le h1
  have hy0 := interactionFn_nonneg_ext ha0 (hu₁.trans hu₁_le)
  rw [altReturnMap_def]
  exact interactionFn_ge_of_bounds k₃ k₄ (ρ * (1 - y_hi)) hy_hi_nn
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hy 1) hρpos.le) (by nlinarith) h2

/-! ### Critical frequency ratio bounds $1.11 < \rho_c < 1.12$ -/

/-- `altReturnMap ρ x` is monotone in the frequency ratio `ρ` on `[1, 1.15]` for `x ∈ [0, 1]`. -/
theorem altReturnMap_mono_rho {ρ₁ ρ₂ x : ℝ} (hρ₁ : 1 ≤ ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂)
    (hρ₂ : ρ₂ ≤ 115 / 100) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    altReturnMap ρ₁ x ≤ altReturnMap ρ₂ x := by
  have hρ₁pos : 0 < ρ₁ := by linarith
  have hρ₂pos : 0 < ρ₂ := by linarith
  have hinv : 1 / ρ₂ ≤ 1 / ρ₁ := one_div_le_one_div_of_le hρ₁pos hρ₁₂
  have h1ρ₁ : 1 / ρ₁ ≤ 1 := (div_le_one hρ₁pos).mpr hρ₁
  have ha₂ : (1 / ρ₂) * (1 - x) ∈ Set.Icc 0 (115 / 100) :=
    ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hx.2), by nlinarith [hx.1, hx.2, hinv]⟩
  have ha₁ : (1 / ρ₁) * (1 - x) ∈ Set.Icc 0 (115 / 100) :=
    ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hx.2), by nlinarith [hx.1, hx.2]⟩
  have hy_le : interactionFn ((1 / ρ₂) * (1 - x)) ≤ interactionFn ((1 / ρ₁) * (1 - x)) :=
    strictMonoOn_interactionFn_ext.monotoneOn ha₂ ha₁
      (mul_le_mul_of_nonneg_right hinv (sub_nonneg.mpr hx.2))
  have hy₁_le1 : interactionFn ((1 / ρ₁) * (1 - x)) ≤ 1 :=
    interactionFn_le_one_ext ha₁.1 (by nlinarith [hx.1, hx.2])
  have hy₂_nn : 0 ≤ interactionFn ((1 / ρ₂) * (1 - x)) :=
    interactionFn_nonneg_ext ha₂.1 ha₂.2
  have hu₁ : ρ₁ * (1 - interactionFn ((1 / ρ₁) * (1 - x))) ∈ Set.Icc 0 (115 / 100) :=
    ⟨mul_nonneg hρ₁pos.le (sub_nonneg.mpr hy₁_le1),
      by nlinarith [interactionFn_nonneg_ext ha₁.1 ha₁.2]⟩
  have hu₂ : ρ₂ * (1 - interactionFn ((1 / ρ₂) * (1 - x))) ∈ Set.Icc 0 (115 / 100) :=
    ⟨mul_nonneg hρ₂pos.le (sub_nonneg.mpr (hy_le.trans hy₁_le1)), by nlinarith⟩
  rw [altReturnMap_def, altReturnMap_def]
  exact strictMonoOn_interactionFn_ext.monotoneOn hu₁ hu₂
    (mul_le_mul hρ₁₂ (sub_le_sub_left hy_le 1) (sub_nonneg.mpr hy₁_le1) hρ₂pos.le)

/-- For every frequency ratio `ρ ∈ [1, 1.11]`, there exists a non-overtaking fixed point of
`altReturnMap ρ` in `(1 - 1 / ρ, 1)` (`PLASub.tex:402-404`). -/
theorem exists_nonOvertaking_fixedPt_of_le_111 {ρ : ℝ} (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 111 / 100) :
    ∃ x ∈ Set.Ioo (1 - 1 / ρ) 1,
      altReturnMap ρ x = x ∧
      1 - 1 / ρ < interactionFn ((1 / ρ) * (1 - x)) := by
  have hρpos : 0 < ρ := by linarith
  have hρ_le115 : ρ ≤ 115 / 100 := by linarith
  have hr50 : (1 / 2 : ℝ) ≤ altReturnMap ρ (1 / 2) := by
    have h1 : altReturnMap 1 (1 / 2) = 1 / 2 := by
      rw [altReturnMap_def]; norm_num [interactionFn_half_ext]
    exact h1.symm.le.trans (altReturnMap_mono_rho le_rfl hρ1 hρ_le115 ⟨by norm_num, by norm_num⟩)
  have hy80 : (233 / 1000 : ℝ) ≤ interactionFn ((1 / (111 / 100 : ℝ)) * (1 - 4 / 5)) :=
    interactionFn_ge_of_bounds 1 0 (20 / 111) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logApprox])
  have hr80_111 : altReturnMap (111 / 100) (4 / 5) ≤ (4 / 5 : ℝ) := by
    rw [altReturnMap_def]
    have hy1 := interactionFn_le_one_ext
      (by norm_num : (0 : ℝ) ≤ (1 / (111 / 100 : ℝ)) * (1 - 4 / 5)) (by norm_num)
    exact interactionFn_le_of_bounds 3 (-2) ((111 / 100 : ℝ) * (1 - 233 / 1000))
      (by nlinarith) (by linarith) (by norm_num) (by norm_num [logApprox])
  have hr80 : altReturnMap ρ (4 / 5) ≤ (4 / 5 : ℝ) :=
    (altReturnMap_mono_rho hρ1 hρ2 (by norm_num) ⟨by norm_num, by norm_num⟩).trans hr80_111
  have hcont : ContinuousOn (fun x ↦ altReturnMap ρ x - x) (Set.Icc (1 / 2 : ℝ) (4 / 5)) := by
    simp only [altReturnMap_def]
    have hinv_le1 : 1 / ρ ≤ 1 := (div_le_one hρpos).mpr hρ1
    exact (continuousOn_compReturn (by positivity) hρpos.le hρ_le115 (by norm_num)
      (by nlinarith)).sub continuousOn_id
  obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 4 / 5) hcont
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈
      Set.Icc (altReturnMap ρ (4 / 5) - 4 / 5) (altReturnMap ρ (1 / 2) - 1 / 2))
  have hinv_ge : 1 / (111 / 100 : ℝ) ≤ 1 / ρ := one_div_le_one_div_of_le hρpos hρ2
  have hinv_le1 : 1 / ρ ≤ 1 := (div_le_one hρpos).mpr hρ1
  have hy_gt : 1 - 1 / ρ < interactionFn ((1 / ρ) * (1 - x)) := by
    have harg : (1 / (111 / 100 : ℝ)) * (1 - 4 / 5) ≤ (1 / ρ) * (1 - x) :=
      mul_le_mul hinv_ge (by linarith [hx_mem.2]) (by norm_num) (by positivity)
    have hmono := strictMonoOn_interactionFn_ext.monotoneOn
      ⟨by norm_num, by norm_num⟩
      ⟨mul_nonneg (by positivity) (by linarith [hx_mem.2]), by nlinarith [hx_mem.1, hx_mem.2]⟩ harg
    have hnum : (1 - 1 / (111 / 100 : ℝ)) < 233 / 1000 := by norm_num
    linarith
  have hlow : 1 - 1 / ρ < 1 / 2 := by
    have : 1 - 1 / (111 / 100 : ℝ) < 1 / 2 := by norm_num
    linarith
  exact ⟨x, ⟨lt_of_lt_of_le hlow hx_mem.1, by linarith [hx_mem.2]⟩, sub_eq_zero.mp hfx, hy_gt⟩

/-- At frequency ratio `ρ = 1.11`, there exists a non-overtaking fixed point of `altReturnMap`
in `(1 - 1 / 1.11, 1)`, witnessing `1.11 < ρ_c`. -/
theorem exists_nonOvertaking_fixedPt_111 :
    ∃ x ∈ Set.Ioo (1 - 1 / (111 / 100 : ℝ)) 1,
      altReturnMap (111 / 100) x = x ∧
      1 - 1 / (111 / 100 : ℝ) < interactionFn ((1 / (111 / 100 : ℝ)) * (1 - x)) :=
  exists_nonOvertaking_fixedPt_of_le_111 (by norm_num) le_rfl

private lemma hasDerivAt_altReturnMap_112 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hu2 : (112 / 100 : ℝ) * (1 - interactionFn ((1 / (112 / 100 : ℝ)) * (1 - x))) ≤ 115 / 100) :
    HasDerivAt (altReturnMap (112 / 100))
      (interactionFnDeriv ((112 / 100 : ℝ) *
        (1 - interactionFn ((1 / (112 / 100 : ℝ)) * (1 - x)))) *
       interactionFnDeriv ((1 / (112 / 100 : ℝ)) * (1 - x))) x := by
  have hfun : altReturnMap (112 / 100) = fun t ↦
      interactionFn ((112 / 100 : ℝ) * (1 - interactionFn ((1 / (112 / 100 : ℝ)) * (1 - t)))) :=
    funext (altReturnMap_def (112 / 100))
  rw [hfun]
  have hu₁_0 : 0 ≤ (1 / (112 / 100 : ℝ)) * (1 - x) := by nlinarith
  have hu₁_1 : (1 / (112 / 100 : ℝ)) * (1 - x) ≤ 115 / 100 := by nlinarith
  have hd_in : HasDerivAt (fun t : ℝ ↦ (1 / (112 / 100 : ℝ)) * (1 - t))
      (-(1 / (112 / 100 : ℝ))) x := by
    convert (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul
      (1 / (112 / 100 : ℝ))) using 1 <;> [ext t; skip] <;> [simp; ring]
  have hd_y := (hasDerivAt_interactionFn_simp hu₁_0 hu₁_1).comp x hd_in
  have hu₂_0 : 0 ≤ (112 / 100 : ℝ) * (1 - interactionFn ((1 / (112 / 100 : ℝ)) * (1 - x))) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (interactionFn_le_one_ext hu₁_0 (by nlinarith)))
  have hd_out := (hasDerivAt_interactionFn_simp hu₂_0 hu2).comp x
    (((hasDerivAt_const x (1 : ℝ)).sub hd_y).const_mul (112 / 100 : ℝ))
  convert hd_out using 1 <;> [ext t; ring]
  simp [Function.comp_apply]

private lemma interactionFnDeriv_upper {u M : ℝ} (hM1 : M < 1) (hu : |2 * u - 1| ≤ M) :
    interactionFnDeriv u ≤ ((7389057 / 1000000 : ℝ) ^ 2 - 1) /
      ((7389056 / 1000000 + 1 : ℝ) ^ 2 - (7389057 / 1000000 - 1 : ℝ) ^ 2 * M ^ 2) := by
  have he_lo := exp_two_bounds.1; have he_hi := exp_two_bounds.2
  have hsq_u : (2 * u - 1) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (2 * u - 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have h1 : (7389056 / 1000000 + 1 : ℝ) ^ 2 ≤ (Real.exp 2 + 1) ^ 2 := by nlinarith
  have h2 : (Real.exp 2 - 1) ^ 2 * (2 * u - 1) ^ 2 ≤ (7389057 / 1000000 - 1 : ℝ) ^ 2 * M ^ 2 :=
    mul_le_mul (by nlinarith) hsq_u (sq_nonneg _) (sq_nonneg _)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hu
  have hM2 : M ^ 2 < 1 := by nlinarith
  rw [interactionFnDeriv]
  exact div_le_div₀ (by linarith) (by nlinarith) (by nlinarith) (by linarith)

private lemma interactionFnDeriv_lower {u m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ |2 * u - 1|)
    (hu_le : |2 * u - 1| ≤ 1) :
    ((7389056 / 1000000 : ℝ) ^ 2 - 1) /
      ((7389057 / 1000000 + 1 : ℝ) ^ 2 - (7389056 / 1000000 - 1 : ℝ) ^ 2 * m ^ 2) ≤
      interactionFnDeriv u := by
  have he_lo := exp_two_bounds.1; have he_hi := exp_two_bounds.2
  have hsq_u : m ^ 2 ≤ (2 * u - 1) ^ 2 := by
    rw [← sq_abs (2 * u - 1)]; exact pow_le_pow_left₀ hm0 hm1 2
  have h1 : (Real.exp 2 + 1) ^ 2 ≤ (7389057 / 1000000 + 1 : ℝ) ^ 2 := by nlinarith
  have h2 : (7389056 / 1000000 - 1 : ℝ) ^ 2 * m ^ 2 ≤ (Real.exp 2 - 1) ^ 2 * (2 * u - 1) ^ 2 :=
    mul_le_mul (by nlinarith) hsq_u (sq_nonneg _) (sq_nonneg _)
  have hsq1 : (2 * u - 1) ^ 2 ≤ 1 := by
    rw [← sq_abs (2 * u - 1)]; nlinarith [abs_nonneg (2 * u - 1)]
  rw [interactionFnDeriv]
  exact div_le_div₀ (by norm_num) (by nlinarith) (by nlinarith) (by linarith)

private lemma interactionFnDeriv_nonneg {u : ℝ} (hu : |2 * u - 1| ≤ 1) :
    0 ≤ interactionFnDeriv u := by
  have he := exp_two_bounds.1
  have hsq : (2 * u - 1) ^ 2 ≤ 1 := by
    rw [← sq_abs (2 * u - 1)]; nlinarith [abs_nonneg (2 * u - 1)]
  rw [interactionFnDeriv]; exact div_nonneg (by nlinarith) (by nlinarith)

private lemma altReturnMap_112_antitone_mid
    (hy768_lo : (13 / 50 : ℝ) ≤ interactionFn ((1 / (112 / 100 : ℝ)) * (1 - 768 / 1000))) :
    AntitoneOn (fun t ↦ altReturnMap (112 / 100) t - t) (Set.Icc (44 / 100 : ℝ) (768 / 1000)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (44 / 100) (768 / 1000)) ?_
    (f' := fun t ↦ interactionFnDeriv ((112 / 100 : ℝ) *
      (1 - interactionFn ((1 / (112 / 100 : ℝ)) * (1 - t)))) *
      interactionFnDeriv ((1 / (112 / 100 : ℝ)) * (1 - t)) - 1) ?_ ?_
  · simp only [altReturnMap_def]
    exact (continuousOn_compReturn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).sub continuousOn_id
  · intro t ht; have ht' := interior_subset ht
    have harg : (1 / (112 / 100 : ℝ)) * (1 - 768 / 1000) ≤ (1 / (112 / 100 : ℝ)) * (1 - t) := by
      nlinarith [ht'.2]
    have hy_t_ge := strictMonoOn_interactionFn_ext.monotoneOn
      ⟨by norm_num, by norm_num⟩ ⟨by nlinarith [ht'.2], by nlinarith [ht'.1]⟩ harg
    exact ((hasDerivAt_altReturnMap_112 (by linarith [ht'.1]) (by linarith [ht'.2])
      (by nlinarith)).sub (hasDerivAt_id t)).hasDerivWithinAt
  · intro t ht; rw [interior_Icc] at ht
    have harg1 : (1 / (112 / 100 : ℝ)) * (1 - 768 / 1000) ≤ (1 / (112 / 100 : ℝ)) * (1 - t) := by
      nlinarith [ht.2]
    have harg2 : (1 / (112 / 100 : ℝ)) * (1 - t) ≤ (1 / 2 : ℝ) := by nlinarith [ht.1]
    have hy_t_ge := strictMonoOn_interactionFn_ext.monotoneOn
      ⟨by norm_num, by norm_num⟩ ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩ harg1
    have hy_t_le := strictMonoOn_interactionFn_ext.monotoneOn
      ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩ ⟨by norm_num, by norm_num⟩ harg2
    have habs1 : |2 * ((1 / (112 / 100 : ℝ)) * (1 - t)) - 1| ≤ 41 / 70 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have habs2 : |2 * ((112 / 100 : ℝ) *
        (1 - interactionFn ((1 / (112 / 100 : ℝ)) * (1 - t)))) - 1| ≤ 166 / 250 := by
      rw [abs_le]; constructor <;> linarith [hy_t_ge, hy_t_le, interactionFn_half_ext]
    have hmul := mul_le_mul (interactionFnDeriv_upper (by norm_num) habs2)
      (interactionFnDeriv_upper (by norm_num) habs1)
      (interactionFnDeriv_nonneg (habs1.trans (by norm_num))) (by norm_num)
    have hnum_lt :
        (((7389057 / 1000000 : ℝ) ^ 2 - 1) /
          ((7389056 / 1000000 + 1 : ℝ) ^ 2 -
            (7389057 / 1000000 - 1 : ℝ) ^ 2 * (166 / 250 : ℝ) ^ 2)) *
        (((7389057 / 1000000 : ℝ) ^ 2 - 1) /
          ((7389056 / 1000000 + 1 : ℝ) ^ 2 -
            (7389057 / 1000000 - 1 : ℝ) ^ 2 * (41 / 70 : ℝ) ^ 2)) ≤ 1 := by norm_num
    linarith

private lemma altReturnMap_112_monotone_tail {x : ℝ} (hx780 : 780 / 1000 ≤ x) (hx1 : x ≤ 1)
    (hy_nonov : 1 - 1 / (112 / 100 : ℝ) < interactionFn ((1 / (112 / 100 : ℝ)) * (1 - x)))
    (hy780 : interactionFn ((1 / (112 / 100 : ℝ)) * (1 - 780 / 1000)) ≤ 2499 / 10000) :
    MonotoneOn (fun t ↦ altReturnMap (112 / 100) t - t) (Set.Icc (780 / 1000 : ℝ) x) := by
  have hu2x_lt : (112 / 100 : ℝ) *
      (1 - interactionFn ((1 / (112 / 100 : ℝ)) * (1 - x))) < 1 := by
    have := mul_lt_mul_of_pos_left (sub_lt_sub_left hy_nonov 1) (by norm_num : (0 : ℝ) < 112 / 100)
    linarith
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (780 / 1000) x) ?_
    (f' := fun t ↦ interactionFnDeriv ((112 / 100 : ℝ) *
      (1 - interactionFn ((1 / (112 / 100 : ℝ)) * (1 - t)))) *
      interactionFnDeriv ((1 / (112 / 100 : ℝ)) * (1 - t)) - 1) ?_ ?_
  · simp only [altReturnMap_def]
    exact (continuousOn_compReturn (by norm_num) (by norm_num) (by norm_num) hx1
      (by linarith)).sub continuousOn_id
  · intro t ht; have ht' := interior_subset ht
    have harg : (1 / (112 / 100 : ℝ)) * (1 - x) ≤ (1 / (112 / 100 : ℝ)) * (1 - t) := by
      nlinarith [ht'.2]
    have hy_x_le := strictMonoOn_interactionFn_ext.monotoneOn
      ⟨by nlinarith [hx1], by nlinarith [hx780]⟩
      ⟨by nlinarith [ht'.2, hx1], by nlinarith [ht'.1]⟩ harg
    exact ((hasDerivAt_altReturnMap_112 (by linarith [ht'.1]) (by linarith [ht'.2, hx1])
      (by nlinarith)).sub (hasDerivAt_id t)).hasDerivWithinAt
  · intro t ht; rw [interior_Icc] at ht
    have harg1 : (1 / (112 / 100 : ℝ)) * (1 - t) ≤ (1 / (112 / 100 : ℝ)) * (1 - 780 / 1000) := by
      nlinarith [ht.1]
    have harg2 : (1 / (112 / 100 : ℝ)) * (1 - x) ≤ (1 / (112 / 100 : ℝ)) * (1 - t) := by
      nlinarith [ht.2]
    have hy_t_le := strictMonoOn_interactionFn_ext.monotoneOn
      ⟨by nlinarith [ht.2, hx1], by nlinarith [ht.1]⟩ ⟨by norm_num, by norm_num⟩ harg1
    have hy_x_le := strictMonoOn_interactionFn_ext.monotoneOn
      ⟨by nlinarith [hx1], by nlinarith [hx780]⟩
      ⟨by nlinarith [ht.2, hx1], by nlinarith [ht.1]⟩ harg2
    have habs1_lo : 17 / 28 ≤ |2 * ((1 / (112 / 100 : ℝ)) * (1 - t)) - 1| := by
      rw [abs_of_nonpos (by linarith [ht.1])]; linarith [ht.1]
    have habs1_hi : |2 * ((1 / (112 / 100 : ℝ)) * (1 - t)) - 1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hx1]
    have habs2_lo : 17 / 25 ≤ |2 * ((112 / 100 : ℝ) *
        (1 - interactionFn ((1 / (112 / 100 : ℝ)) * (1 - t)))) - 1| := by
      rw [abs_of_nonneg (by linarith [hy_t_le, hy780])]; linarith [hy_t_le, hy780]
    have habs2_hi : |2 * ((112 / 100 : ℝ) *
        (1 - interactionFn ((1 / (112 / 100 : ℝ)) * (1 - t)))) - 1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hy_t_le, hy780, hy_x_le]
    have hmul := mul_le_mul (interactionFnDeriv_lower (by norm_num) habs2_lo habs2_hi)
      (interactionFnDeriv_lower (by norm_num) habs1_lo habs1_hi)
      (by norm_num) (interactionFnDeriv_nonneg habs2_hi)
    have hnum_gt :
        1 ≤ (((7389056 / 1000000 : ℝ) ^ 2 - 1) /
          ((7389057 / 1000000 + 1 : ℝ) ^ 2 -
            (7389056 / 1000000 - 1 : ℝ) ^ 2 * (17 / 25 : ℝ) ^ 2)) *
        (((7389056 / 1000000 : ℝ) ^ 2 - 1) /
          ((7389057 / 1000000 + 1 : ℝ) ^ 2 -
            (7389056 / 1000000 - 1 : ℝ) ^ 2 * (17 / 28 : ℝ) ^ 2)) := by norm_num
    linarith

/-- At frequency ratio `ρ = 1.12`, no point `x ∈ [0, 1]` is a non-overtaking fixed point of
`altReturnMap`, witnessing `ρ_c < 1.12`. -/
theorem no_nonOvertaking_fixedPt_112 :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ¬ (altReturnMap (112 / 100) x = x ∧
        1 - 1 / (112 / 100 : ℝ) < interactionFn ((1 / (112 / 100 : ℝ)) * (1 - x))) := by
  have hr0 : (11 / 50 : ℝ) ≤ altReturnMap (112 / 100) 0 :=
    altReturnMap_ge_of_bounds 3 (-2) 1 0 (25 / 28) (846 / 1000) (11 / 50) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logApprox]) (by norm_num [logApprox])
  have hr22 : (41 / 100 : ℝ) ≤ altReturnMap (112 / 100) (11 / 50) :=
    altReturnMap_ge_of_bounds 2 (-1) 2 (-1) (39 / 56) (655 / 1000) (41 / 100) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logApprox]) (by norm_num [logApprox])
  have hr41 : (44 / 100 : ℝ) ≤ altReturnMap (112 / 100) (41 / 100) :=
    altReturnMap_ge_of_bounds 2 (-1) 2 (-1) (59 / 112) (521 / 1000) (44 / 100) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logApprox]) (by norm_num [logApprox])
  have hy768_lo : (13 / 50 : ℝ) ≤ interactionFn ((1 / (112 / 100 : ℝ)) * (1 - 768 / 1000)) :=
    interactionFn_ge_of_bounds 1 0 (29 / 140) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logApprox])
  have hr768 : (774 / 1000 : ℝ) ≤ altReturnMap (112 / 100) (768 / 1000) :=
    altReturnMap_ge_of_bounds 1 0 3 (-2) (29 / 140) (2602 / 10000) (774 / 1000) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logApprox]) (by norm_num [logApprox])
  have hr774 : (780 / 1000 : ℝ) ≤ altReturnMap (112 / 100) (774 / 1000) :=
    altReturnMap_ge_of_bounds 1 0 3 (-2) (113 / 560) (2550 / 10000) (780 / 1000) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logApprox]) (by norm_num [logApprox])
  have hy780 : interactionFn ((1 / (112 / 100 : ℝ)) * (1 - 780 / 1000)) ≤ (2499 / 10000 : ℝ) :=
    interactionFn_le_of_bounds 1 0 (11 / 56) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logApprox])
  have hr780 : (7801 / 10000 : ℝ) ≤ altReturnMap (112 / 100) (780 / 1000) := by
    rw [altReturnMap_def]
    have hy_nn := interactionFn_nonneg_ext
      (by norm_num : (0 : ℝ) ≤ (1 / (112 / 100 : ℝ)) * (1 - (780 / 1000 : ℝ))) (by norm_num)
    exact interactionFn_ge_of_bounds 3 (-2) ((112 / 100 : ℝ) * (1 - 2499 / 10000))
      (by norm_num) (by linarith) (by linarith) (by norm_num [logApprox])
  have hmono := (strictMonoOn_altReturnMap (by norm_num : (1 : ℝ) ≤ 112 / 100)
    (by norm_num : (112 / 100 : ℝ) ≤ 115 / 100)).monotoneOn
  intro x hx ⟨hfix, hy_nonov⟩
  have hx_lt : ∀ {a b : ℝ}, 0 ≤ a → a ≤ x → x < b → b ≤ altReturnMap (112 / 100) a → False := by
    intro a b ha0 hax hxb hba; have hle := hmono ⟨ha0, hax.trans hx.2⟩ hx hax; linarith
  rcases lt_or_ge x (11 / 50 : ℝ) with h1 | h1; · exact hx_lt (by norm_num) hx.1 h1 hr0
  rcases lt_or_ge x (41 / 100 : ℝ) with h2 | h2; · exact hx_lt (by norm_num) h1 h2 hr22
  rcases lt_or_ge x (44 / 100 : ℝ) with h3 | h3; · exact hx_lt (by norm_num) h2 h3 hr41
  rcases le_or_gt x (768 / 1000 : ℝ) with h4 | h4
  · have hval := altReturnMap_112_antitone_mid hy768_lo ⟨h3, h4⟩ ⟨by norm_num, by norm_num⟩ h4
    linarith
  rcases lt_or_ge x (774 / 1000 : ℝ) with h5 | h5; · exact hx_lt (by norm_num) h4.le h5 hr768
  rcases lt_or_ge x (780 / 1000 : ℝ) with h6 | h6; · exact hx_lt (by norm_num) h5 h6 hr774
  · have hval := (altReturnMap_112_monotone_tail h6 hx.2 hy_nonov hy780)
      ⟨le_rfl, h6⟩ ⟨h6, le_rfl⟩ h6
    linarith

/-- Source erratum counterexample (`PLASub.tex:401`): the literal paper formula
`literalPaperAltMap ρ x = f(ρ(1 - f(ρ(1 - x))))` admits a fixed point in `(1 - 1/ρ, 1)` at
`ρ = 1.12` satisfying `1 - 1/ρ < f(ρ(1 - x))`, unlike the true return map
(`no_nonOvertaking_fixedPt_112`). -/
theorem literalPaperAltMap_fixedPt_at_112 :
    ∃ x ∈ Set.Ioo (1 - 1 / (112 / 100 : ℝ)) 1,
      literalPaperAltMap (112 / 100) x = x ∧
      1 - 1 / (112 / 100 : ℝ) < interactionFn ((112 / 100 : ℝ) * (1 - x)) := by
  have hyl50 : interactionFn ((112 / 100 : ℝ) * (1 - 1 / 2)) ≤ (546 / 1000 : ℝ) :=
    interactionFn_le_of_bounds 2 (-1) (14 / 25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logApprox])
  have hrl50 : (506 / 1000 : ℝ) ≤ literalPaperAltMap (112 / 100) (1 / 2) := by
    rw [literalPaperAltMap_def]
    have hy_nn := interactionFn_nonneg_ext
      (by norm_num : (0 : ℝ) ≤ (112 / 100 : ℝ) * (1 - 1 / 2)) (by norm_num)
    exact interactionFn_ge_of_bounds 2 (-1) ((112 / 100 : ℝ) * (1 - 546 / 1000))
      (by norm_num) (by linarith) (by linarith) (by norm_num [logApprox])
  have hyl80 : (275 / 1000 : ℝ) ≤ interactionFn ((112 / 100 : ℝ) * (1 - 4 / 5)) :=
    interactionFn_ge_of_bounds 1 0 (28 / 125) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logApprox])
  have hrl80 : literalPaperAltMap (112 / 100) (4 / 5) ≤ (759 / 1000 : ℝ) := by
    rw [literalPaperAltMap_def]
    have hy1 := interactionFn_le_one_ext
      (by norm_num : (0 : ℝ) ≤ (112 / 100 : ℝ) * (1 - 4 / 5)) (by norm_num)
    exact interactionFn_le_of_bounds 3 (-2) ((112 / 100 : ℝ) * (1 - 275 / 1000))
      (by nlinarith) (by linarith) (by norm_num) (by norm_num [logApprox])
  have hcont : ContinuousOn (fun x ↦ literalPaperAltMap (112 / 100) x - x)
      (Set.Icc (1 / 2 : ℝ) (4 / 5)) := by
    simp only [literalPaperAltMap_def]
    exact (continuousOn_compReturn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).sub continuousOn_id
  obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 4 / 5) hcont
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈
      Set.Icc (literalPaperAltMap (112 / 100) (4 / 5) - 4 / 5)
        (literalPaperAltMap (112 / 100) (1 / 2) - 1 / 2))
  have hy_gt : 1 - 1 / (112 / 100 : ℝ) < interactionFn ((112 / 100 : ℝ) * (1 - x)) := by
    have harg : (112 / 100 : ℝ) * (1 - 4 / 5) ≤ (112 / 100 : ℝ) * (1 - x) := by
      nlinarith [hx_mem.2]
    have hmono := strictMonoOn_interactionFn_ext.monotoneOn
      ⟨by norm_num, by norm_num⟩ ⟨by nlinarith [hx_mem.2], by nlinarith [hx_mem.1]⟩ harg
    linarith [hyl80, show (1 - 1 / (112 / 100 : ℝ)) < 275 / 1000 by norm_num]
  exact ⟨x, ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩, sub_eq_zero.mp hfx, hy_gt⟩

end Papers.arxiv_1210_6467

end

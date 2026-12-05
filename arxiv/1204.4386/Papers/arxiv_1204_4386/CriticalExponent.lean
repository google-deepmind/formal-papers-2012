module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Ferenc Barna and Robert Kersner,
   "Heat conduction: hyperbolic self-similar shock-waves in solids", arXiv:1204.4386 (v1),
   https://arxiv.org/abs/1204.4386 (DOI: https://doi.org/10.4172/1736-4337.S2-010). Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1204_4386.DirectAndHodographODE

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Critical Thermal Conductivity Exponent (`ω = -1 / 2`): Repaired Solutions and Sonic Barrier

Formalization of the critical-exponent (`ω = -(1 / 2 : ℝ)`) specialization of the radial hyperbolic
heat conduction model, the repaired hodograph solution family and its complete uniqueness on
`(0, 9)` and `(9, ∞)`, counterexamples to the unshifted formulas in Eq. (18), the repaired
explicit outer PDE solution on `0 < t < r`, the global continuous strictly positive two-branch
self-similar profile across the sonic cone `r = t`, and the sonic `C¹` regularity barrier from
`choi.tex` (lines 258-271).

## Main declarations

- **Exponent and hodograph specializations (`ω = -(1 / 2 : ℝ)`)**: `simAlpha_neg_half`,
  `simBeta_neg_half`, `simDelta_neg_half`, `simEps_neg_half`, `hodographDenom_neg_half`,
  `hodographRHS_neg_half`.
- **Repaired hodograph family and uniqueness**: `critHodographY`, `critHodographY_nine`,
  `hasDerivAt_critHodographY_of_lt`, `hasDerivAt_critHodographY_of_gt`,
  `hasDerivAt_critHodographY_nine`, `isHodographClearedODESolOn_critHodographY`,
  `isHodographODESolOn_critHodographY_Ioo`, `isHodographODESolOn_critHodographY_Ioi`,
  `existsUnique_critHodographY_Ioo`, `existsUnique_critHodographY_Ioi`.
- **Unshifted critical-exponent formulas and disproofs**: `paperCritY`, `paperCritProfileEta`,
  `paperCritTemp`, `paperCritFlux`, `deriv_paperCritY_ne_hodographRHS`,
  `not_isHodographODESolOn_paperCritY`, `not_isDirectEtaODESolOn_paperCritProfileEta`,
  `isEnergyConservationSolOn_paperCrit`, `paperCrit_flux_residual`,
  `not_isFluxRelaxationSolOn_paperCrit`, `not_isHyperbolicHeatSolOn_paperCrit`.
- **Repaired outer explicit fields, global two-branch profile, and sonic barrier**:
  `repairedCritOuterProfileEta`, `repairedCritTemp`, `repairedCritFlux`, `repairedCritTemp_pos`,
  `repairedCritTemp_eq_selfSimTemp`, `repairedCritFlux_eq_selfSimFlux`,
  `isHyperbolicHeatSolOn_repairedCrit`, `critGlobalProfileY`, `critGlobalProfileY_of_le`,
  `critGlobalProfileY_of_gt`, `critGlobalProfileY_one`, `continuousOn_critGlobalProfileY`,
  `strictAntiOn_critGlobalProfileY`, `critGlobalProfileY_pos`, `nine_lt_critGlobalProfileY_zero`,
  `tendsto_critGlobalProfileY_atTop`, `isDirectYODESolOn_critGlobalProfileY_Ioo`,
  `isDirectYODESolOn_critGlobalProfileY_Ioi`, `isHyperbolicHeatSolOn_critGlobalProfileY`,
  `eq_nine_of_isDirectYODESolOn_neg_half`.

## Source correspondence

- `choi.tex` (`lines 258-271`):
  - Scaling exponents and hodograph equation at `ω = -1 / 2` (`lines 258-260`): `simAlpha_neg_half`,
    `simBeta_neg_half`, `simDelta_neg_half`, `simEps_neg_half`, `hodographDenom_neg_half`,
    `hodographRHS_neg_half`.
  - Repaired hodograph family and ODE uniqueness (`lines 260-262`): `critHodographY`,
    `hasDerivAt_critHodographY_of_lt`, `hasDerivAt_critHodographY_of_gt`,
    `hasDerivAt_critHodographY_nine`, `isHodographClearedODESolOn_critHodographY`,
    `isHodographODESolOn_critHodographY_Ioo`, `isHodographODESolOn_critHodographY_Ioi`,
    `existsUnique_critHodographY_Ioo`, `existsUnique_critHodographY_Ioi`.
  - Eq. (18) (`lines 261-271`): `paperCritY`, `paperCritProfileEta`, `paperCritTemp`,
    `paperCritFlux`, `deriv_paperCritY_ne_hodographRHS`, `not_isHodographODESolOn_paperCritY`,
    `not_isDirectEtaODESolOn_paperCritProfileEta`, `isEnergyConservationSolOn_paperCrit`,
    `paperCrit_flux_residual`, `not_isFluxRelaxationSolOn_paperCrit`,
    `not_isHyperbolicHeatSolOn_paperCrit`, `repairedCritOuterProfileEta`, `repairedCritTemp`,
    `repairedCritFlux`, `isHyperbolicHeatSolOn_repairedCrit`, `critGlobalProfileY`,
    `continuousOn_critGlobalProfileY`, `strictAntiOn_critGlobalProfileY`, `critGlobalProfileY_pos`,
    `nine_lt_critGlobalProfileY_zero`, `tendsto_critGlobalProfileY_atTop`,
    `isDirectYODESolOn_critGlobalProfileY_Ioo`, `isDirectYODESolOn_critGlobalProfileY_Ioi`,
    `isHyperbolicHeatSolOn_critGlobalProfileY`, `eq_nine_of_isDirectYODESolOn_neg_half`.
-/

@[expose] public section

namespace Papers.arxiv_1204_4386

open Filter Set
open scoped Topology

/-! ### 1. Exponent and Hodograph Specializations at `ω = -(1 / 2 : ℝ)` -/

/-- Evaluation `simAlpha (-(1 / 2)) = 2` at the critical thermal conductivity exponent
`ω = -1 / 2`. -/
theorem simAlpha_neg_half : simAlpha (-(1 / 2 : ℝ)) = 2 := by
  rw [simAlpha_apply]
  norm_num

/-- Evaluation `simBeta (-(1 / 2)) = 1` at the critical thermal conductivity exponent
`ω = -1 / 2`. -/
theorem simBeta_neg_half : simBeta (-(1 / 2 : ℝ)) = 1 := by
  rw [simBeta_apply]
  norm_num

/-- Evaluation `simDelta (-(1 / 2)) = 2` at the critical thermal conductivity exponent
`ω = -1 / 2`. -/
theorem simDelta_neg_half : simDelta (-(1 / 2 : ℝ)) = 2 := by
  rw [simDelta_apply]
  norm_num

/-- Evaluation `simEps (-(1 / 2)) = 1 / 2` at the critical thermal conductivity exponent
`ω = -1 / 2`. -/
theorem simEps_neg_half : simEps (-(1 / 2 : ℝ)) = 1 / 2 := by
  rw [simEps_apply]
  norm_num

/-- Specialization of the hodograph denominator
`hodographDenom (-(1 / 2)) x = (1 / 2) * x * (√x - 3)` at `ω = -1 / 2`. -/
theorem hodographDenom_neg_half (x : ℝ) :
    hodographDenom (-(1 / 2 : ℝ)) x = (1 / 2) * x * (Real.sqrt x - 3) := by
  rw [hodographDenom_apply, show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  ring

/-- Specialization of the hodograph right-hand side
`hodographRHS (-(1 / 2)) x y = 2 * (y - 1) / (x * (√x - 3))` at `ω = -1 / 2`. -/
theorem hodographRHS_neg_half (x y : ℝ) :
    hodographRHS (-(1 / 2 : ℝ)) x y = 2 * (y - 1) / (x * (Real.sqrt x - 3)) := by
  rw [hodographRHS_apply, hodographDenom_neg_half]
  have hnum : y - 4 * (-(1 / 2 : ℝ) + 1) ^ 2 * x ^ (2 * -(1 / 2 : ℝ) + 1) = y - 1 := by
    rw [show (2 * -(1 / 2 : ℝ) + 1) = 0 by norm_num, Real.rpow_zero]
    ring
  rw [hnum, show (1 / 2 : ℝ) * x * (Real.sqrt x - 3) = (x * (Real.sqrt x - 3)) / 2 by ring,
    div_div_eq_mul_div, mul_comm]

/-! ### 2. Repaired Hodograph Solution Family and Complete Uniqueness -/

/-- Repaired hodograph solution family
$Y(x) = 1 + c_2 x^{-2/3} |\sqrt{x} - 3|^{4/3}$ at the critical exponent $\omega = -1/2$. -/
noncomputable def critHodographY (c₂ x : ℝ) : ℝ :=
  1 + c₂ * x ^ (-(2 / 3 : ℝ)) * |Real.sqrt x - 3| ^ (4 / 3 : ℝ)

/-- Explicit defining formula for `Papers.arxiv_1204_4386.critHodographY`. -/
theorem critHodographY_def (c₂ : ℝ) :
    critHodographY c₂ = fun x ↦
      1 + c₂ * x ^ (-(2 / 3 : ℝ)) * |Real.sqrt x - 3| ^ (4 / 3 : ℝ) := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.critHodographY`. -/
@[simp, grind =]
theorem critHodographY_apply (c₂ x : ℝ) :
    critHodographY c₂ x =
      1 + c₂ * x ^ (-(2 / 3 : ℝ)) * |Real.sqrt x - 3| ^ (4 / 3 : ℝ) := rfl

/-- Sonic boundary value `critHodographY c₂ 9 = 1` for every integration constant `c₂`. -/
@[simp high]
theorem critHodographY_nine (c₂ : ℝ) : critHodographY c₂ 9 = 1 := by
  have h9 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [critHodographY_apply, h9, sub_self, abs_zero, Real.zero_rpow (by norm_num), mul_zero,
    add_zero]

private lemma sqrt_lt_three_of_lt_nine {x : ℝ} (hx0 : 0 ≤ x) (hx9 : x < 9) :
    Real.sqrt x < 3 := by
  calc Real.sqrt x < Real.sqrt (3 ^ 2) := Real.sqrt_lt_sqrt hx0 (by linarith)
    _ = 3 := Real.sqrt_sq (by norm_num)

private lemma three_lt_sqrt_of_nine_lt {x : ℝ} (hx9 : 9 < x) :
    3 < Real.sqrt x := by
  calc (3 : ℝ) = Real.sqrt (3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ < Real.sqrt x := Real.sqrt_lt_sqrt (by norm_num) (by linarith)

/-- Explicit derivative of `critHodographY c₂` on the subsonic interval `(0, 9)`. -/
theorem hasDerivAt_critHodographY_of_lt (c₂ : ℝ) {x : ℝ} (hx0 : 0 < x) (hx9 : x < 9) :
    HasDerivAt (critHodographY c₂)
      (-2 * c₂ * x ^ (-(5 / 3 : ℝ)) * (3 - Real.sqrt x) ^ (1 / 3 : ℝ)) x := by
  have hsx_lt : Real.sqrt x < 3 := sqrt_lt_three_of_lt_nine hx0.le hx9
  have hsub_pos : 0 < 3 - Real.sqrt x := by linarith
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hd_pow1 : HasDerivAt (fun z : ℝ ↦ c₂ * z ^ (-(2 / 3 : ℝ)))
      (c₂ * (-(2 / 3 : ℝ) * x ^ (-(2 / 3 : ℝ) - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_mul c₂
  have hd_sub : HasDerivAt (fun z : ℝ ↦ 3 - Real.sqrt z) (-(1 / (2 * Real.sqrt x))) x := by
    simpa using (hasDerivAt_const x (3 : ℝ)).fun_sub (Real.hasDerivAt_sqrt hx0.ne')
  have hd_pow2 : HasDerivAt (fun z : ℝ ↦ (3 - Real.sqrt z) ^ (4 / 3 : ℝ))
      ((-(1 / (2 * Real.sqrt x))) * (4 / 3 : ℝ) * (3 - Real.sqrt x) ^ ((4 / 3 : ℝ) - 1)) x :=
    hd_sub.rpow_const (Or.inl hsub_pos.ne')
  let Y_sub : ℝ → ℝ := fun z ↦ 1 + (c₂ * z ^ (-(2 / 3 : ℝ))) * (3 - Real.sqrt z) ^ (4 / 3 : ℝ)
  have hev : Y_sub =ᶠ[𝓝 x] critHodographY c₂ := by
    filter_upwards [Ioo_mem_nhds hx0 hx9] with z ⟨hz0, hz9⟩
    have hlt := sqrt_lt_three_of_lt_nine hz0.le hz9
    dsimp only [Y_sub]
    rw [critHodographY_apply, abs_of_neg (by linarith), neg_sub]
  refine (((hd_pow1.fun_mul hd_pow2).const_add 1).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hexp1 : -(2 / 3 : ℝ) - 1 = -(5 / 3 : ℝ) := by norm_num
  have hexp2 : (4 / 3 : ℝ) - 1 = 1 / 3 := by norm_num
  rw [hexp1, hexp2]
  have hpow_split : (3 - Real.sqrt x) ^ (4 / 3 : ℝ) =
      (3 - Real.sqrt x) ^ (1 / 3 : ℝ) * (3 - Real.sqrt x) := by
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add hsub_pos, Real.rpow_one]
  have hpow_x : x ^ (-(2 / 3 : ℝ)) = x ^ (-(5 / 3 : ℝ)) * (Real.sqrt x * Real.sqrt x) := by
    rw [Real.mul_self_sqrt hx0.le, ← Real.rpow_add_one hx0.ne',
      show -(5 / 3 : ℝ) + 1 = -(2 / 3 : ℝ) by norm_num]
  rw [hpow_split, hpow_x]
  field_simp [hsx_pos.ne']
  ring

/-- Explicit derivative of `critHodographY c₂` on the supersonic interval `(9, ∞)`. -/
theorem hasDerivAt_critHodographY_of_gt (c₂ : ℝ) {x : ℝ} (hx9 : 9 < x) :
    HasDerivAt (critHodographY c₂)
      (2 * c₂ * x ^ (-(5 / 3 : ℝ)) * (Real.sqrt x - 3) ^ (1 / 3 : ℝ)) x := by
  have hx0 : 0 < x := by linarith
  have hsx_gt : 3 < Real.sqrt x := three_lt_sqrt_of_nine_lt hx9
  have hsub_pos : 0 < Real.sqrt x - 3 := by linarith
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hd_pow1 : HasDerivAt (fun z : ℝ ↦ c₂ * z ^ (-(2 / 3 : ℝ)))
      (c₂ * (-(2 / 3 : ℝ) * x ^ (-(2 / 3 : ℝ) - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_mul c₂
  have hd_sub : HasDerivAt (fun z : ℝ ↦ Real.sqrt z - 3) (1 / (2 * Real.sqrt x)) x := by
    simpa using (Real.hasDerivAt_sqrt hx0.ne').sub_const 3
  have hd_pow2 : HasDerivAt (fun z : ℝ ↦ (Real.sqrt z - 3) ^ (4 / 3 : ℝ))
      ((1 / (2 * Real.sqrt x)) * (4 / 3 : ℝ) * (Real.sqrt x - 3) ^ ((4 / 3 : ℝ) - 1)) x :=
    hd_sub.rpow_const (Or.inl hsub_pos.ne')
  let Y_sup : ℝ → ℝ := fun z ↦ 1 + (c₂ * z ^ (-(2 / 3 : ℝ))) * (Real.sqrt z - 3) ^ (4 / 3 : ℝ)
  have hev : Y_sup =ᶠ[𝓝 x] critHodographY c₂ := by
    filter_upwards [Ioi_mem_nhds hx9] with z hz9
    have hgt := three_lt_sqrt_of_nine_lt hz9
    dsimp only [Y_sup]
    rw [critHodographY_apply, abs_of_pos (by linarith)]
  refine (((hd_pow1.fun_mul hd_pow2).const_add 1).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hexp1 : -(2 / 3 : ℝ) - 1 = -(5 / 3 : ℝ) := by norm_num
  have hexp2 : (4 / 3 : ℝ) - 1 = 1 / 3 := by norm_num
  rw [hexp1, hexp2]
  have hpow_split : (Real.sqrt x - 3) ^ (4 / 3 : ℝ) =
      (Real.sqrt x - 3) ^ (1 / 3 : ℝ) * (Real.sqrt x - 3) := by
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add hsub_pos, Real.rpow_one]
  have hpow_x : x ^ (-(2 / 3 : ℝ)) = x ^ (-(5 / 3 : ℝ)) * (Real.sqrt x * Real.sqrt x) := by
    rw [Real.mul_self_sqrt hx0.le, ← Real.rpow_add_one hx0.ne',
      show -(5 / 3 : ℝ) + 1 = -(2 / 3 : ℝ) by norm_num]
  rw [hpow_split, hpow_x]
  field_simp [hsx_pos.ne']
  ring

/-- Vanishing sonic derivative `HasDerivAt (critHodographY c₂) 0 9` for every `c₂ : ℝ`. -/
theorem hasDerivAt_critHodographY_nine (c₂ : ℝ) :
    HasDerivAt (critHodographY c₂) 0 9 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h9_sqrt : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfac_cont : ContinuousAt
      (fun x : ℝ ↦ |c₂| * x ^ (-(2 / 3 : ℝ)) / (Real.sqrt x + 3)) 9 := by
    refine (continuousAt_const.mul
      (Real.continuousAt_rpow_const 9 (-(2 / 3 : ℝ)) (Or.inl (by norm_num)))).div
      (Real.continuous_sqrt.continuousAt.add continuousAt_const) ?_
    rw [h9_sqrt]
    norm_num
  have hrem_cont : Continuous (fun x : ℝ ↦ |Real.sqrt x - 3| ^ (1 / 3 : ℝ)) :=
    ((Real.continuous_sqrt.sub continuous_const).abs).rpow_const fun _ ↦ Or.inr (by norm_num)
  have hrem_nine : |Real.sqrt (9 : ℝ) - 3| ^ (1 / 3 : ℝ) = 0 := by
    rw [h9_sqrt, sub_self, abs_zero, Real.zero_rpow (by norm_num)]
  have hmaj : Filter.Tendsto
      (fun x : ℝ ↦ (|c₂| * x ^ (-(2 / 3 : ℝ)) / (Real.sqrt x + 3)) *
        |Real.sqrt x - 3| ^ (1 / 3 : ℝ))
      (nhdsWithin 9 ({9}ᶜ)) (nhds 0) := by
    have ht := hfac_cont.tendsto.mul hrem_cont.continuousAt.tendsto
    rw [hrem_nine, mul_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 9)),
    self_mem_nhdsWithin] with x (hx0 : 0 < x) (hx9 : x ≠ 9)
  have hsx_add_pos : 0 < Real.sqrt x + 3 := by positivity
  have hx_sub_eq : x - 9 = (Real.sqrt x - 3) * (Real.sqrt x + 3) := by
    calc x - 9 = Real.sqrt x ^ 2 - 9 := by rw [Real.sq_sqrt hx0.le]
      _ = (Real.sqrt x - 3) * (Real.sqrt x + 3) := by ring
  have hsub_ne : Real.sqrt x - 3 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hx_sub_eq
    exact hx9 (sub_eq_zero.mp hx_sub_eq)
  have habs_pos : 0 < |Real.sqrt x - 3| := abs_pos.mpr hsub_ne
  have hpow_split : |Real.sqrt x - 3| ^ (4 / 3 : ℝ) =
      |Real.sqrt x - 3| ^ (1 / 3 : ℝ) * |Real.sqrt x - 3| := by
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add habs_pos, Real.rpow_one]
  simp only [slope_def_field, Real.norm_eq_abs]
  rw [critHodographY_apply, critHodographY_nine, add_sub_cancel_left, hpow_split, hx_sub_eq]
  have hfrac : c₂ * x ^ (-(2 / 3 : ℝ)) * (|Real.sqrt x - 3| ^ (1 / 3 : ℝ) * |Real.sqrt x - 3|) /
        ((Real.sqrt x - 3) * (Real.sqrt x + 3)) =
      (c₂ * x ^ (-(2 / 3 : ℝ)) / (Real.sqrt x + 3)) *
        (|Real.sqrt x - 3| / (Real.sqrt x - 3)) * |Real.sqrt x - 3| ^ (1 / 3 : ℝ) := by
    field_simp [hsx_add_pos.ne', hsub_ne]
  rw [hfrac, abs_mul, abs_mul, abs_div, abs_mul, abs_div, abs_abs, div_self habs_pos.ne', mul_one,
    abs_of_pos (Real.rpow_pos_of_pos hx0 _), abs_of_pos hsx_add_pos,
    abs_of_pos (Real.rpow_pos_of_pos habs_pos _)]

/-- Global cleared-denominator hodograph ODE solution on `(0, ∞)` across the sonic point `x = 9`. -/
theorem isHodographClearedODESolOn_critHodographY (c₂ : ℝ) :
    IsHodographClearedODESolOn (-(1 / 2 : ℝ)) (Set.Ioi 0) (critHodographY c₂) := by
  intro x (hx0 : 0 < x)
  have hrhs_const : 4 * (-(1 / 2 : ℝ) + 1) ^ 2 * x ^ (2 * -(1 / 2 : ℝ) + 1) = 1 := by
    rw [show (2 * -(1 / 2 : ℝ) + 1) = 0 by norm_num, Real.rpow_zero]
    norm_num
  rcases lt_trichotomy x 9 with hx9 | rfl | hx9
  · have hd := hasDerivAt_critHodographY_of_lt c₂ hx0 hx9
    have hsx_lt := sqrt_lt_three_of_lt_nine hx0.le hx9
    have hsub_pos : 0 < 3 - Real.sqrt x := by linarith
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hodographDenom_neg_half, hd.deriv, critHodographY_apply, hrhs_const,
      abs_of_neg (by linarith), neg_sub]
    have hx_pow : x * x ^ (-(5 / 3 : ℝ)) = x ^ (-(2 / 3 : ℝ)) := by
      rw [mul_comm, ← Real.rpow_add_one hx0.ne', show -(5 / 3 : ℝ) + 1 = -(2 / 3 : ℝ) by norm_num]
    have hsub_pow : (3 - Real.sqrt x) ^ (4 / 3 : ℝ) =
        (3 - Real.sqrt x) * (3 - Real.sqrt x) ^ (1 / 3 : ℝ) := by
      rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hsub_pos, Real.rpow_one]
    rw [hsub_pow]
    calc 1 / 2 * x * (Real.sqrt x - 3) *
          (-2 * c₂ * x ^ (-(5 / 3 : ℝ)) * (3 - Real.sqrt x) ^ (1 / 3 : ℝ))
        = c₂ * (x * x ^ (-(5 / 3 : ℝ))) *
            ((3 - Real.sqrt x) * (3 - Real.sqrt x) ^ (1 / 3 : ℝ)) := by ring
      _ = 1 + c₂ * x ^ (-(2 / 3 : ℝ)) * ((3 - Real.sqrt x) * (3 - Real.sqrt x) ^ (1 / 3 : ℝ)) -
            1 := by rw [hx_pow]; ring
  · have hd := hasDerivAt_critHodographY_nine c₂
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv, mul_zero, critHodographY_nine, hrhs_const, sub_self]
  · have hd := hasDerivAt_critHodographY_of_gt c₂ hx9
    have hsx_gt := three_lt_sqrt_of_nine_lt hx9
    have hsub_pos : 0 < Real.sqrt x - 3 := by linarith
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hodographDenom_neg_half, hd.deriv, critHodographY_apply, hrhs_const,
      abs_of_pos hsub_pos]
    have hx_pow : x * x ^ (-(5 / 3 : ℝ)) = x ^ (-(2 / 3 : ℝ)) := by
      rw [mul_comm, ← Real.rpow_add_one hx0.ne', show -(5 / 3 : ℝ) + 1 = -(2 / 3 : ℝ) by norm_num]
    have hsub_pow : (Real.sqrt x - 3) ^ (4 / 3 : ℝ) =
        (Real.sqrt x - 3) * (Real.sqrt x - 3) ^ (1 / 3 : ℝ) := by
      rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hsub_pos, Real.rpow_one]
    rw [hsub_pow]
    calc 1 / 2 * x * (Real.sqrt x - 3) *
          (2 * c₂ * x ^ (-(5 / 3 : ℝ)) * (Real.sqrt x - 3) ^ (1 / 3 : ℝ))
        = c₂ * (x * x ^ (-(5 / 3 : ℝ))) *
            ((Real.sqrt x - 3) * (Real.sqrt x - 3) ^ (1 / 3 : ℝ)) := by ring
      _ = 1 + c₂ * x ^ (-(2 / 3 : ℝ)) * ((Real.sqrt x - 3) * (Real.sqrt x - 3) ^ (1 / 3 : ℝ)) -
            1 := by rw [hx_pow]; ring

/-- Subsonic hodograph ODE solution property of `critHodographY c₂` on `(0, 9)`. -/
theorem isHodographODESolOn_critHodographY_Ioo (c₂ : ℝ) :
    IsHodographODESolOn (-(1 / 2 : ℝ)) (Set.Ioo 0 9) (critHodographY c₂) := by
  intro x ⟨hx0, hx9⟩
  rcases isHodographClearedODESolOn_critHodographY c₂ x hx0 with ⟨hd, heq⟩
  have hdenom : hodographDenom (-(1 / 2 : ℝ)) x ≠ 0 := by
    intro h0
    have h9 := (hodographDenom_eq_zero_iff (by norm_num : (-1 : ℝ) < -(1 / 2)) hx0).mp h0
    rw [sonicTemp_neg_half] at h9
    linarith
  exact ⟨hdenom, hd, by rw [hodographRHS_apply, eq_div_iff hdenom, mul_comm, heq]⟩

/-- Supersonic hodograph ODE solution property of `critHodographY c₂` on `(9, ∞)`. -/
theorem isHodographODESolOn_critHodographY_Ioi (c₂ : ℝ) :
    IsHodographODESolOn (-(1 / 2 : ℝ)) (Set.Ioi 9) (critHodographY c₂) := by
  intro x (hx9 : 9 < x)
  have hx0 : 0 < x := by linarith
  rcases isHodographClearedODESolOn_critHodographY c₂ x hx0 with ⟨hd, heq⟩
  have hdenom : hodographDenom (-(1 / 2 : ℝ)) x ≠ 0 := by
    intro h0
    have h9 := (hodographDenom_eq_zero_iff (by norm_num : (-1 : ℝ) < -(1 / 2)) hx0).mp h0
    rw [sonicTemp_neg_half] at h9
    linarith
  exact ⟨hdenom, hd, by rw [hodographRHS_apply, eq_div_iff hdenom, mul_comm, heq]⟩

private lemma existsUnique_critHodographY_of_isOpen {U : Set ℝ} (hU_open : IsOpen U)
    (hU_conn : IsPreconnected U) (hU_pos : U ⊆ Set.Ioi 0)
    (hw : IsHodographODESolOn (-(1 / 2 : ℝ)) U (critHodographY 1))
    {x₀ : ℝ} (hx₀ : x₀ ∈ U) {Y : ℝ → ℝ}
    (hY : IsHodographODESolOn (-(1 / 2 : ℝ)) U Y) :
    ∃! c₂ : ℝ, ∀ x ∈ U, Y x = critHodographY c₂ x := by
  let w : ℝ → ℝ := critHodographY 1
  let Q : ℝ → ℝ := fun x ↦ (Y x - 1) / (w x - 1)
  have hw_sub_pos : ∀ x ∈ U, 0 < w x - 1 := by
    intro x hx
    have hx0 : 0 < x := hU_pos hx
    have hdenom := (hw x hx).1
    have hsub_ne : Real.sqrt x - 3 ≠ 0 := by
      intro h0
      have hd := hodographDenom_neg_half x
      rw [h0, mul_zero] at hd
      exact hdenom hd
    dsimp only [w]
    rw [critHodographY_apply, one_mul, add_sub_cancel_left]
    exact mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos (abs_pos.mpr hsub_ne) _)
  have hQ_hd : ∀ x ∈ U, HasDerivAt Q 0 x := by
    intro x hx
    rcases hY x hx with ⟨hdenom, hY_diff, hY_eq⟩
    rcases hw x hx with ⟨_, hw_diff, hw_eq⟩
    have hw_ne : w x - 1 ≠ 0 := (hw_sub_pos x hx).ne'
    refine ((hY_diff.hasDerivAt.sub_const 1).div (hw_diff.hasDerivAt.sub_const 1)
      hw_ne).congr_deriv ?_
    rw [hY_eq, hw_eq, hodographRHS_neg_half, hodographRHS_neg_half]
    have hden_prod : x * (Real.sqrt x - 3) ≠ 0 := by
      have hd := hodographDenom_neg_half x
      intro h0
      apply hdenom
      linarith
    field_simp [hw_ne, hden_prod]
    ring
  have hQ_diff : DifferentiableOn ℝ Q U :=
    fun x hx ↦ (hQ_hd x hx).differentiableAt.differentiableWithinAt
  have hQ_deriv : U.EqOn (deriv Q) 0 := fun x hx ↦ (hQ_hd x hx).deriv
  rcases hU_open.exists_is_const_of_deriv_eq_zero hU_conn hQ_diff hQ_deriv with ⟨c₂, hc₂⟩
  have hc₂_eq : ∀ x ∈ U, Y x = critHodographY c₂ x := by
    intro x hx
    have hw_ne : w x - 1 ≠ 0 := (hw_sub_pos x hx).ne'
    have hQx : (Y x - 1) / (w x - 1) = c₂ := hc₂ x hx
    have hYx : Y x - 1 = c₂ * (w x - 1) := by rw [← hQx]; field_simp [hw_ne]
    have hw_val : w x - 1 = x ^ (-(2 / 3 : ℝ)) * |Real.sqrt x - 3| ^ (4 / 3 : ℝ) := by
      change critHodographY 1 x - 1 = _
      rw [critHodographY_apply]
      ring
    rw [hw_val] at hYx
    rw [critHodographY_apply]
    linarith
  refine ⟨c₂, hc₂_eq, fun c₂' hc₂' ↦ ?_⟩
  have heq : critHodographY c₂' x₀ = critHodographY c₂ x₀ :=
    (hc₂' x₀ hx₀).symm.trans (hc₂_eq x₀ hx₀)
  have hfac_ne : x₀ ^ (-(2 / 3 : ℝ)) * |Real.sqrt x₀ - 3| ^ (4 / 3 : ℝ) ≠ 0 := by
    have hpos := hw_sub_pos x₀ hx₀
    dsimp only [w] at hpos
    rw [critHodographY_apply, one_mul, add_sub_cancel_left] at hpos
    exact hpos.ne'
  rw [critHodographY_apply, critHodographY_apply] at heq
  exact mul_right_cancel₀ hfac_ne (by linarith)

/-- Complete ODE uniqueness on `(0, 9)`: every solution `Y` of
`IsHodographODESolOn (-(1 / 2)) (Set.Ioo 0 9) Y` equals `critHodographY c₂` on `(0, 9)` for a
unique constant `c₂ : ℝ`. -/
theorem existsUnique_critHodographY_Ioo {Y : ℝ → ℝ}
    (hY : IsHodographODESolOn (-(1 / 2 : ℝ)) (Set.Ioo 0 9) Y) :
    ∃! c₂ : ℝ, ∀ x ∈ Set.Ioo 0 9, Y x = critHodographY c₂ x :=
  existsUnique_critHodographY_of_isOpen isOpen_Ioo isPreconnected_Ioo Ioo_subset_Ioi_self
    (isHodographODESolOn_critHodographY_Ioo 1) (x₀ := 1) (by norm_num) hY

/-- Complete ODE uniqueness on `(9, ∞)`: every solution `Y` of
`IsHodographODESolOn (-(1 / 2)) (Set.Ioi 9) Y` equals `critHodographY c₂` on `(9, ∞)` for a
unique constant `c₂ : ℝ`. -/
theorem existsUnique_critHodographY_Ioi {Y : ℝ → ℝ}
    (hY : IsHodographODESolOn (-(1 / 2 : ℝ)) (Set.Ioi 9) Y) :
    ∃! c₂ : ℝ, ∀ x ∈ Set.Ioi 9, Y x = critHodographY c₂ x :=
  existsUnique_critHodographY_of_isOpen isOpen_Ioi isPreconnected_Ioi
    (Ioi_subset_Ioi (by norm_num)) (isHodographODESolOn_critHodographY_Ioi 1) (x₀ := 16)
    (by norm_num) hY

/-! ### 3. Counterexamples to Unshifted Formulas at `ω = -(1 / 2 : ℝ)` -/

/-- Unshifted hodograph expression $y(x) = c_2 x^{-2/3} (3 - \sqrt{x})^{4/3}$ omitting the sonic
equilibrium constant term `1 + ...`. -/
noncomputable def paperCritY (c₂ x : ℝ) : ℝ :=
  c₂ * x ^ (-(2 / 3 : ℝ)) * (3 - Real.sqrt x) ^ (4 / 3 : ℝ)

/-- Explicit defining formula for `Papers.arxiv_1204_4386.paperCritY`. -/
theorem paperCritY_def (c₂ : ℝ) :
    paperCritY c₂ = fun x ↦ c₂ * x ^ (-(2 / 3 : ℝ)) * (3 - Real.sqrt x) ^ (4 / 3 : ℝ) := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.paperCritY`. -/
@[simp, grind =]
theorem paperCritY_apply (c₂ x : ℝ) :
    paperCritY c₂ x = c₂ * x ^ (-(2 / 3 : ℝ)) * (3 - Real.sqrt x) ^ (4 / 3 : ℝ) := rfl

/-- Unshifted inverted similarity profile $f(\eta) = 9 / ((\eta^2)^{3/4} + 1)^2$. -/
noncomputable def paperCritProfileEta (η : ℝ) : ℝ :=
  9 / ((η ^ 2) ^ (3 / 4 : ℝ) + 1) ^ 2

/-- Explicit defining formula for `Papers.arxiv_1204_4386.paperCritProfileEta`. -/
theorem paperCritProfileEta_def :
    paperCritProfileEta = fun η ↦ 9 / ((η ^ 2) ^ (3 / 4 : ℝ) + 1) ^ 2 := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.paperCritProfileEta`. -/
@[simp, grind =]
theorem paperCritProfileEta_apply (η : ℝ) :
    paperCritProfileEta η = 9 / ((η ^ 2) ^ (3 / 4 : ℝ) + 1) ^ 2 := rfl

/-- Unshifted explicit temperature distribution $T(r, t) = \frac{9t}{(r^{3/2} + t^{3/2})^2}$. -/
noncomputable def paperCritTemp (p : ℝ × ℝ) : ℝ :=
  9 * p.2 / (p.1 ^ (3 / 2 : ℝ) + p.2 ^ (3 / 2 : ℝ)) ^ 2

/-- Explicit defining formula for `Papers.arxiv_1204_4386.paperCritTemp`. -/
theorem paperCritTemp_def :
    paperCritTemp = fun p ↦ 9 * p.2 / (p.1 ^ (3 / 2 : ℝ) + p.2 ^ (3 / 2 : ℝ)) ^ 2 := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.paperCritTemp`. -/
@[simp, grind =]
theorem paperCritTemp_apply (p : ℝ × ℝ) :
    paperCritTemp p = 9 * p.2 / (p.1 ^ (3 / 2 : ℝ) + p.2 ^ (3 / 2 : ℝ)) ^ 2 := rfl

/-- Unshifted explicit heat-flux distribution $q(r, t) = \frac{9r}{(r^{3/2} + t^{3/2})^2}$. -/
noncomputable def paperCritFlux (p : ℝ × ℝ) : ℝ :=
  9 * p.1 / (p.1 ^ (3 / 2 : ℝ) + p.2 ^ (3 / 2 : ℝ)) ^ 2

/-- Explicit defining formula for `Papers.arxiv_1204_4386.paperCritFlux`. -/
theorem paperCritFlux_def :
    paperCritFlux = fun p ↦ 9 * p.1 / (p.1 ^ (3 / 2 : ℝ) + p.2 ^ (3 / 2 : ℝ)) ^ 2 := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.paperCritFlux`. -/
@[simp, grind =]
theorem paperCritFlux_apply (p : ℝ × ℝ) :
    paperCritFlux p = 9 * p.1 / (p.1 ^ (3 / 2 : ℝ) + p.2 ^ (3 / 2 : ℝ)) ^ 2 := rfl

/-- At every subsonic temperature `x ∈ (0, 9)`, `paperCritY c₂` disagrees with the hodograph ODE
right-hand side (`deriv (paperCritY c₂) x ≠ hodographRHS (-(1 / 2)) x (paperCritY c₂ x)`). -/
theorem deriv_paperCritY_ne_hodographRHS (c₂ : ℝ) {x : ℝ} (hx0 : 0 < x) (hx9 : x < 9) :
    deriv (paperCritY c₂) x ≠ hodographRHS (-(1 / 2 : ℝ)) x (paperCritY c₂ x) := by
  have hev : paperCritY c₂ =ᶠ[𝓝 x] fun z ↦ critHodographY c₂ z - 1 := by
    filter_upwards [Ioo_mem_nhds hx0 hx9] with z ⟨hz0, hz9⟩
    have hlt := sqrt_lt_three_of_lt_nine hz0.le hz9
    rw [paperCritY_apply, critHodographY_apply, abs_of_neg (by linarith), neg_sub]
    ring
  have hd_crit := (isHodographODESolOn_critHodographY_Ioo c₂ x ⟨hx0, hx9⟩).2
  have hd_paper : HasDerivAt (paperCritY c₂) (deriv (critHodographY c₂) x) x :=
    (hd_crit.1.hasDerivAt.sub_const 1).congr_of_eventuallyEq hev
  have hlt := sqrt_lt_three_of_lt_nine hx0.le hx9
  have hden_ne : x * (Real.sqrt x - 3) ≠ 0 := mul_ne_zero hx0.ne' (by linarith)
  intro heq
  rw [hd_paper.deriv, hd_crit.2, hodographRHS_neg_half, hodographRHS_neg_half,
    paperCritY_apply, critHodographY_apply, abs_of_neg (by linarith), neg_sub] at heq
  have hnum := (div_left_inj₀ hden_ne).mp heq
  linarith

/-- For every constant `c₂ : ℝ`, the unshifted formula `paperCritY c₂` fails to solve
`IsHodographODESolOn (-(1 / 2))` on `(0, 9)`. -/
theorem not_isHodographODESolOn_paperCritY (c₂ : ℝ) :
    ¬ IsHodographODESolOn (-(1 / 2 : ℝ)) (Set.Ioo 0 9) (paperCritY c₂) := by
  intro h
  exact deriv_paperCritY_ne_hodographRHS c₂ (x := 1) one_pos (by norm_num)
    (h 1 ⟨one_pos, by norm_num⟩).2.2

/-- The unshifted inverted profile `paperCritProfileEta` fails to solve
`IsDirectEtaODESolOn (-(1 / 2))` on `(0, ∞)` (violating the ODE at `η = 1`). -/
theorem not_isDirectEtaODESolOn_paperCritProfileEta :
    ¬ IsDirectEtaODESolOn (-(1 / 2 : ℝ)) (Set.Ioi 0) paperCritProfileEta := by
  intro h
  have h1 := (h 1 one_pos).2
  have hp1 : paperCritProfileEta 1 = 9 / 4 := by
    rw [paperCritProfileEta_apply]
    norm_num
  have hpow0 : (9 / 4 : ℝ) ^ (2 * -(1 / 2 : ℝ) + 1) = 1 := by
    rw [show (2 * -(1 / 2 : ℝ) + 1) = 0 by norm_num, Real.rpow_zero]
  have hpow_half : (9 / 4 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 3 / 2 := by
    rw [show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [simBeta_neg_half, hp1, hpow0, hpow_half] at h1
  norm_num at h1

private lemma hasDerivAt_paperCrit_slice {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun x : ℝ ↦ c / (x ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) ^ 2)
      (-3 * c * a ^ (1 / 2 : ℝ) / (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) ^ 3) a := by
  have hd_rpow : HasDerivAt (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * a ^ (1 / 2 : ℝ)) a := by
    convert Real.hasDerivAt_rpow_const (p := 3 / 2) (Or.inl ha.ne') using 1
    norm_num
  set D := a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)
  have hD_pos : 0 < D := add_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
  have hd_sq : HasDerivAt (fun x : ℝ ↦ (x ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) ^ 2)
      (2 * D * ((3 / 2 : ℝ) * a ^ (1 / 2 : ℝ))) a := by
    refine ((hd_rpow.add_const (b ^ (3 / 2 : ℝ))).pow 2).congr_deriv ?_
    change ↑2 * D ^ (2 - 1) * (3 / 2 * a ^ (1 / 2 : ℝ)) = _
    norm_num
  refine ((hasDerivAt_const a c).div hd_sq (pow_ne_zero 2 hD_pos.ne')).congr_deriv ?_
  have hden : (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) ^ 2 = D ^ 2 := rfl
  rw [hden]
  field_simp [hD_pos.ne']
  ring

private lemma hasDerivAt_paperCrit_num_slice {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun x : ℝ ↦ 9 * x / (x ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) ^ 2)
      (9 * (b ^ (3 / 2 : ℝ) - 2 * a ^ (3 / 2 : ℝ)) /
        (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) ^ 3) a := by
  have hd_rpow : HasDerivAt (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * a ^ (1 / 2 : ℝ)) a := by
    convert Real.hasDerivAt_rpow_const (p := 3 / 2) (Or.inl ha.ne') using 1
    norm_num
  set D := a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)
  have hD_pos : 0 < D := add_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
  have hd_sq : HasDerivAt (fun x : ℝ ↦ (x ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) ^ 2)
      (2 * D * ((3 / 2 : ℝ) * a ^ (1 / 2 : ℝ))) a := by
    refine ((hd_rpow.add_const (b ^ (3 / 2 : ℝ))).pow 2).congr_deriv ?_
    change ↑2 * D ^ (2 - 1) * (3 / 2 * a ^ (1 / 2 : ℝ)) = _
    norm_num
  have hd_num : HasDerivAt (fun x : ℝ ↦ 9 * x) 9 a := by
    simpa using (hasDerivAt_id a).const_mul (9 : ℝ)
  have ha_pow : a * a ^ (1 / 2 : ℝ) = a ^ (3 / 2 : ℝ) := by
    rw [mul_comm, ← Real.rpow_add_one ha.ne', show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
  refine (hd_num.div hd_sq (pow_ne_zero 2 hD_pos.ne')).congr_deriv ?_
  have hden : (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) ^ 2 = D ^ 2 := rfl
  rw [hden]
  have hlin : 9 * D ^ 2 - 9 * a * (2 * D * (3 / 2 * a ^ (1 / 2 : ℝ))) =
      D * (9 * (b ^ (3 / 2 : ℝ) - 2 * a ^ (3 / 2 : ℝ))) := by
    calc 9 * D ^ 2 - 9 * a * (2 * D * (3 / 2 * a ^ (1 / 2 : ℝ)))
        = D * (9 * (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) - 27 * (a * a ^ (1 / 2 : ℝ))) := by
            dsimp [D]; ring
      _ = D * (9 * (b ^ (3 / 2 : ℝ) - 2 * a ^ (3 / 2 : ℝ))) := by rw [ha_pow]; ring
  rw [hlin]
  field_simp [hD_pos.ne']

/-- The explicit pair `(paperCritTemp, paperCritFlux)` satisfies the radial energy conservation
PDE `IsEnergyConservationSolOn` on `(0, ∞) × (0, ∞)`. -/
theorem isEnergyConservationSolOn_paperCrit :
    IsEnergyConservationSolOn (Set.Ioi 0 ×ˢ Set.Ioi 0) paperCritTemp paperCritFlux := by
  intro p ⟨hr, ht⟩
  have hTt : HasDerivAt (fun s ↦ paperCritTemp (p.1, s))
      (9 * (p.1 ^ (3 / 2 : ℝ) - 2 * p.2 ^ (3 / 2 : ℝ)) /
        (p.1 ^ (3 / 2 : ℝ) + p.2 ^ (3 / 2 : ℝ)) ^ 3) p.2 := by
    have h := hasDerivAt_paperCrit_num_slice ht hr
    have hfn : (fun x : ℝ ↦ 9 * x / (x ^ (3 / 2 : ℝ) + p.1 ^ (3 / 2 : ℝ)) ^ 2) =
        fun s ↦ paperCritTemp (p.1, s) := by
      ext s; simp only [paperCritTemp_apply, add_comm]
    rwa [hfn, add_comm (p.2 ^ (3 / 2 : ℝ)) (p.1 ^ (3 / 2 : ℝ))] at h
  have hqr : HasDerivAt (fun ρ ↦ paperCritFlux (ρ, p.2))
      (9 * (p.2 ^ (3 / 2 : ℝ) - 2 * p.1 ^ (3 / 2 : ℝ)) /
        (p.1 ^ (3 / 2 : ℝ) + p.2 ^ (3 / 2 : ℝ)) ^ 3) p.1 := by
    simpa only [paperCritFlux_apply] using hasDerivAt_paperCrit_num_slice hr ht
  set D := p.1 ^ (3 / 2 : ℝ) + p.2 ^ (3 / 2 : ℝ)
  have hD_pos : 0 < D := add_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos ht _)
  refine ⟨hr.ne', hTt.differentiableAt, hqr.differentiableAt, ?_⟩
  rw [hTt.deriv, hqr.deriv, paperCritFlux_apply]
  change 9 * (p.1 ^ (3 / 2 : ℝ) - 2 * p.2 ^ (3 / 2 : ℝ)) / D ^ 3 =
    -(9 * (p.2 ^ (3 / 2 : ℝ) - 2 * p.1 ^ (3 / 2 : ℝ)) / D ^ 3) - 9 * p.1 / D ^ 2 / p.1
  field_simp [hr.ne', hD_pos.ne']
  dsimp [D]
  ring

/-- Pointwise flux-relaxation residual of `(paperCritTemp, paperCritFlux)` at every
`p ∈ (0, ∞) × (0, ∞)`: `paperCritTemp p > 0`, `q_t = -T ^ (1 / 2) * q` identically (absorbing the
entire relaxation term), while `T_r = -27 * t * r ^ (1 / 2) / (r ^ (3 / 2) + t ^ (3 / 2)) ^ 3 ≠ 0`,
leaving a nonzero Fourier conduction residual everywhere. -/
theorem paperCrit_flux_residual {p : ℝ × ℝ} (hp : p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) :
    0 < paperCritTemp p ∧
    deriv (fun s ↦ paperCritFlux (p.1, s)) p.2 =
      -(paperCritTemp p ^ (1 / 2 : ℝ)) * paperCritFlux p ∧
    deriv (fun ρ ↦ paperCritTemp (ρ, p.2)) p.1 =
      -27 * p.2 * p.1 ^ (1 / 2 : ℝ) / (p.1 ^ (3 / 2 : ℝ) + p.2 ^ (3 / 2 : ℝ)) ^ 3 ∧
    deriv (fun ρ ↦ paperCritTemp (ρ, p.2)) p.1 ≠ 0 := by
  rcases hp with ⟨hr, ht⟩
  have hr_pos : 0 < p.1 := hr
  have ht_pos : 0 < p.2 := ht
  set D := p.1 ^ (3 / 2 : ℝ) + p.2 ^ (3 / 2 : ℝ)
  have hD_pos : 0 < D := add_pos (Real.rpow_pos_of_pos hr_pos _) (Real.rpow_pos_of_pos ht_pos _)
  have hT_pos : 0 < paperCritTemp p := by
    rw [paperCritTemp_apply]
    exact div_pos (mul_pos (by norm_num) ht_pos) (sq_pos_of_pos hD_pos)
  have hqt : HasDerivAt (fun s ↦ paperCritFlux (p.1, s))
      (-3 * (9 * p.1) * p.2 ^ (1 / 2 : ℝ) / D ^ 3) p.2 := by
    have h := hasDerivAt_paperCrit_slice (c := 9 * p.1) ht_pos hr_pos
    have hfn : (fun x : ℝ ↦ 9 * p.1 / (x ^ (3 / 2 : ℝ) + p.1 ^ (3 / 2 : ℝ)) ^ 2) =
        fun s ↦ paperCritFlux (p.1, s) := by
      ext s; simp only [paperCritFlux_apply, add_comm]
    rwa [hfn, add_comm (p.2 ^ (3 / 2 : ℝ)) (p.1 ^ (3 / 2 : ℝ))] at h
  have hTr : HasDerivAt (fun ρ ↦ paperCritTemp (ρ, p.2))
      (-3 * (9 * p.2) * p.1 ^ (1 / 2 : ℝ) / D ^ 3) p.1 := by
    simpa only [paperCritTemp_apply, D] using
      hasDerivAt_paperCrit_slice (c := 9 * p.2) hr_pos ht_pos
  have hT_sqrt : paperCritTemp p ^ (1 / 2 : ℝ) = 3 * p.2 ^ (1 / 2 : ℝ) / D := by
    have h9 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← Real.sqrt_eq_rpow, paperCritTemp_apply]
    change Real.sqrt (9 * p.2 / D ^ 2) = _
    rw [Real.sqrt_div (mul_nonneg (by norm_num) ht_pos.le) (D ^ 2), Real.sqrt_sq hD_pos.le,
      Real.sqrt_mul (by norm_num) p.2, h9, Real.sqrt_eq_rpow]
  have hTr_val : deriv (fun ρ ↦ paperCritTemp (ρ, p.2)) p.1 =
      -27 * p.2 * p.1 ^ (1 / 2 : ℝ) / D ^ 3 := by
    rw [hTr.deriv]
    ring
  have hTr_ne : deriv (fun ρ ↦ paperCritTemp (ρ, p.2)) p.1 ≠ 0 := by
    rw [hTr_val]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) ht_pos.ne') (Real.rpow_pos_of_pos hr_pos _).ne')
      (pow_ne_zero 3 hD_pos.ne')
  refine ⟨hT_pos, ?_, hTr_val, hTr_ne⟩
  rw [hqt.deriv, hT_sqrt, paperCritFlux_apply]
  change -3 * (9 * p.1) * p.2 ^ (1 / 2 : ℝ) / D ^ 3 =
    -(3 * p.2 ^ (1 / 2 : ℝ) / D) * (9 * p.1 / D ^ 2)
  field_simp [hD_pos.ne']

/-- At every point `p ∈ (0, ∞) × (0, ∞)`, `(paperCritTemp, paperCritFlux)` fails to satisfy
`IsFluxRelaxationSolOn (-(1 / 2)) (1 / 2) {p}`. -/
theorem not_isFluxRelaxationSolOn_paperCrit {p : ℝ × ℝ} (hp : p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) :
    ¬ IsFluxRelaxationSolOn (-(1 / 2 : ℝ)) (1 / 2 : ℝ) {p} paperCritTemp paperCritFlux := by
  intro h
  rcases paperCrit_flux_residual hp with ⟨_, hqt_eq, _, hTr_ne⟩
  have heq := (h p rfl).2.2
  rw [hqt_eq, show (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul] at heq
  exact hTr_ne (by linarith)

/-- Consequently, `(paperCritTemp, paperCritFlux)` fails `IsHyperbolicHeatSolOn (-(1 / 2)) (1 / 2)`
on `(0, ∞) × (0, ∞)`. -/
theorem not_isHyperbolicHeatSolOn_paperCrit :
    ¬ IsHyperbolicHeatSolOn (-(1 / 2 : ℝ)) (1 / 2 : ℝ) (Set.Ioi 0 ×ˢ Set.Ioi 0)
      paperCritTemp paperCritFlux := by
  intro h
  have hp : ((1 : ℝ), (1 : ℝ)) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 := ⟨one_pos, one_pos⟩
  exact not_isFluxRelaxationSolOn_paperCrit hp
    (h.1.mono (Set.singleton_subset_iff.mpr hp))

/-! ### 4. Repaired Outer Explicit Fields, Global Two-Branch Profile, and Sonic Barrier -/

private lemma directYODE_neg_half_of_aux {J : Set ℝ} {v F : ℝ → ℝ}
    (hF : ∀ y ∈ J, F y = 9 / (v y + 1) ^ 2)
    (hv_gt : ∀ y ∈ J, -1 < v y)
    (hv_diff : ∀ y ∈ J, DifferentiableAt ℝ v y)
    (hv_ode : ∀ y ∈ J, (y - 1) * deriv v y = (3 / 4 : ℝ) * v y)
    (hJ_open : IsOpen J) :
    IsDirectYODESolOn (-(1 / 2 : ℝ)) J F := by
  have h9_sqrt : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  intro y hy
  have hv_pos : 0 < v y + 1 := by linarith [hv_gt y hy]
  have hd_v : HasDerivAt v (deriv v y) y := (hv_diff y hy).hasDerivAt
  have hd_sq : HasDerivAt (fun z ↦ (v z + 1) ^ 2) (2 * (v y + 1) * deriv v y) y := by
    refine ((hd_v.add_const 1).pow 2).congr_deriv ?_
    change ↑2 * (v y + 1) ^ (2 - 1) * deriv v y = _
    norm_num
  have hev : (fun z ↦ 9 / (v z + 1) ^ 2) =ᶠ[𝓝 y] F := by
    filter_upwards [hJ_open.mem_nhds hy] with z hz
    exact (hF z hz).symm
  have hd_F : HasDerivAt F (-18 * deriv v y / (v y + 1) ^ 3) y := by
    refine (((hasDerivAt_const y (9 : ℝ)).div hd_sq (pow_ne_zero 2 hv_pos.ne')).congr_deriv
      ?_).congr_of_eventuallyEq hev.symm
    field_simp [hv_pos.ne']
    ring
  refine ⟨hd_F.differentiableAt, ?_⟩
  have hF_val := hF y hy
  have hF_pow0 : F y ^ (2 * -(1 / 2 : ℝ) + 1) = 1 := by
    rw [show (2 * -(1 / 2 : ℝ) + 1) = 0 by norm_num, Real.rpow_zero]
  have hF_pow_half : F y ^ (-(1 / 2 : ℝ) + 1) = 3 / (v y + 1) := by
    rw [show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, hF_val,
      Real.sqrt_div (by norm_num) _, Real.sqrt_sq hv_pos.le, h9_sqrt]
  rw [hd_F.deriv, simBeta_neg_half, hF_pow0, hF_pow_half, hF_val]
  have hv_eq := hv_ode y hy
  calc -18 * deriv v y / (v y + 1) ^ 3 * (1 ^ 2 * y - 1)
      = -18 * ((y - 1) * deriv v y) / (v y + 1) ^ 3 := by ring
    _ = -18 * ((3 / 4 : ℝ) * v y) / (v y + 1) ^ 3 := by rw [hv_eq]
    _ = 1 * (9 / (v y + 1) ^ 2) / 2 * (3 / (v y + 1) - (2 * 1 + 1)) := by
          field_simp [hv_pos.ne']
          ring

/-- Two-branch global similarity profile in $y = \eta^2$ at the critical exponent $\omega = -1/2$:
$F(y) = 9 / \bigl(1 - ((1 - y)/k)^{3/4}\bigr)^2$ on $y \le 1$ and
$F(y) = 9 / \bigl(((y - 1)/c_2)^{3/4} + 1\bigr)^2$ on $y > 1$. -/
noncomputable def critGlobalProfileY (c₂ k y : ℝ) : ℝ :=
  if y ≤ 1 then 9 / (1 - ((1 - y) / k) ^ (3 / 4 : ℝ)) ^ 2
  else 9 / (((y - 1) / c₂) ^ (3 / 4 : ℝ) + 1) ^ 2

/-- Explicit defining formula for `Papers.arxiv_1204_4386.critGlobalProfileY`. -/
theorem critGlobalProfileY_def (c₂ k : ℝ) :
    critGlobalProfileY c₂ k = fun y ↦
      if y ≤ 1 then 9 / (1 - ((1 - y) / k) ^ (3 / 4 : ℝ)) ^ 2
      else 9 / (((y - 1) / c₂) ^ (3 / 4 : ℝ) + 1) ^ 2 := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.critGlobalProfileY`. -/
@[simp, grind =]
theorem critGlobalProfileY_apply (c₂ k y : ℝ) :
    critGlobalProfileY c₂ k y =
      if y ≤ 1 then 9 / (1 - ((1 - y) / k) ^ (3 / 4 : ℝ)) ^ 2
      else 9 / (((y - 1) / c₂) ^ (3 / 4 : ℝ) + 1) ^ 2 := rfl

/-- Inner-cone formula (`y ≤ 1`) for `critGlobalProfileY c₂ k`. -/
theorem critGlobalProfileY_of_le (c₂ k : ℝ) {y : ℝ} (hy : y ≤ 1) :
    critGlobalProfileY c₂ k y = 9 / (1 - ((1 - y) / k) ^ (3 / 4 : ℝ)) ^ 2 := by
  rw [critGlobalProfileY_apply]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd hy hn

/-- Outer-cone formula (`1 < y`) for `critGlobalProfileY c₂ k`. -/
theorem critGlobalProfileY_of_gt (c₂ k : ℝ) {y : ℝ} (hy : 1 < y) :
    critGlobalProfileY c₂ k y = 9 / (((y - 1) / c₂) ^ (3 / 4 : ℝ) + 1) ^ 2 := by
  rw [critGlobalProfileY_apply]
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hy (not_lt.mpr hle)

/-- Sonic cone value `critGlobalProfileY c₂ k 1 = 9`. -/
@[simp high]
theorem critGlobalProfileY_one (c₂ k : ℝ) : critGlobalProfileY c₂ k 1 = 9 := by
  rw [critGlobalProfileY_of_le c₂ k le_rfl, sub_self, zero_div, Real.zero_rpow (by norm_num)]
  norm_num

private lemma inner_base_lt_one {k y : ℝ} (hk : 1 < k) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ((1 - y) / k) ^ (3 / 4 : ℝ) < 1 := by
  have hk_pos : 0 < k := by linarith
  have hdiv_nn : 0 ≤ (1 - y) / k := div_nonneg (by linarith) hk_pos.le
  have hdiv_lt : (1 - y) / k < 1 := (div_lt_one hk_pos).mpr (by linarith)
  exact Real.rpow_lt_one hdiv_nn hdiv_lt (by norm_num)

/-- Strict positivity `0 < critGlobalProfileY c₂ k y` for `0 < c₂`, `1 < k`, and `0 ≤ y`. -/
theorem critGlobalProfileY_pos {c₂ k y : ℝ} (hc₂ : 0 < c₂) (hk : 1 < k) (hy : 0 ≤ y) :
    0 < critGlobalProfileY c₂ k y := by
  by_cases hle : y ≤ 1
  · rw [critGlobalProfileY_of_le c₂ k hle]
    have hlt := inner_base_lt_one hk hy hle
    exact div_pos (by norm_num) (sq_pos_of_pos (by linarith))
  · push Not at hle
    rw [critGlobalProfileY_of_gt c₂ k hle]
    have hpos : 0 < ((y - 1) / c₂) ^ (3 / 4 : ℝ) + 1 :=
      add_pos (Real.rpow_pos_of_pos (div_pos (by linarith) hc₂) _) one_pos
    exact div_pos (by norm_num) (sq_pos_of_pos hpos)

/-- Center temperature bound `9 < critGlobalProfileY c₂ k 0` for `1 < k`. -/
theorem nine_lt_critGlobalProfileY_zero (c₂ : ℝ) {k : ℝ} (hk : 1 < k) :
    9 < critGlobalProfileY c₂ k 0 := by
  rw [critGlobalProfileY_of_le c₂ k zero_le_one, sub_zero]
  have hk_pos : 0 < k := by linarith
  have hrpow_pos : 0 < (1 / k) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (div_pos one_pos hk_pos) _
  have hrpow_lt : (1 / k) ^ (3 / 4 : ℝ) < 1 :=
    Real.rpow_lt_one (by positivity) ((div_lt_one hk_pos).mpr hk) (by norm_num)
  have hden_pos : 0 < (1 - (1 / k) ^ (3 / 4 : ℝ)) ^ 2 := sq_pos_of_pos (by linarith)
  have hden_lt : (1 - (1 / k) ^ (3 / 4 : ℝ)) ^ 2 < 1 := by nlinarith
  rw [lt_div_iff₀ hden_pos]
  linarith

/-- Continuity of `critGlobalProfileY c₂ k` on `[0, ∞)` across the sonic point `y = 1` whenever
`0 < c₂` and `1 < k`. -/
theorem continuousOn_critGlobalProfileY {c₂ k : ℝ} (hc₂ : 0 < c₂) (hk : 1 < k) :
    ContinuousOn (critGlobalProfileY c₂ k) (Set.Ici 0) := by
  have hk_pos : 0 < k := by linarith
  intro y (hy0 : 0 ≤ y)
  rcases lt_trichotomy y 1 with hy1 | rfl | hy1
  · have h_in : ContinuousAt (fun z : ℝ ↦ 9 / (1 - ((1 - z) / k) ^ (3 / 4 : ℝ)) ^ 2) y := by
      have hpow : ContinuousAt (fun z : ℝ ↦ ((1 - z) / k) ^ (3 / 4 : ℝ)) y :=
        (((continuousAt_const.sub continuousAt_id).div_const k).rpow_const (Or.inr (by norm_num)))
      have hden_ne : (1 - ((1 - y) / k) ^ (3 / 4 : ℝ)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (by linarith [inner_base_lt_one hk hy0 hy1.le])
      exact continuousAt_const.div ((continuousAt_const.sub hpow).pow 2) hden_ne
    have hev : (fun z : ℝ ↦ 9 / (1 - ((1 - z) / k) ^ (3 / 4 : ℝ)) ^ 2) =ᶠ[𝓝 y]
        critGlobalProfileY c₂ k := by
      filter_upwards [Iio_mem_nhds hy1] with z (hz : z < 1)
      exact (critGlobalProfileY_of_le c₂ k hz.le).symm
    exact (h_in.congr hev).continuousWithinAt
  · have h_left : ContinuousWithinAt (critGlobalProfileY c₂ k) (Set.Iic 1) 1 := by
      have hpow : ContinuousWithinAt (fun z : ℝ ↦ ((1 - z) / k) ^ (3 / 4 : ℝ)) (Set.Iic 1) 1 :=
        (((continuousWithinAt_const.sub continuousWithinAt_id).div_const k).rpow_const
          (Or.inr (by norm_num)))
      have hden : ContinuousWithinAt (fun z : ℝ ↦ (1 - ((1 - z) / k) ^ (3 / 4 : ℝ)) ^ 2)
          (Set.Iic 1) 1 :=
        (continuousWithinAt_const.sub hpow).pow 2
      have hden1 : (1 - ((1 - (1 : ℝ)) / k) ^ (3 / 4 : ℝ)) ^ 2 ≠ 0 := by
        rw [sub_self, zero_div, Real.zero_rpow (by norm_num)]
        norm_num
      refine ((continuousWithinAt_const (b := (9 : ℝ))).div hden hden1).congr
        (fun z hz ↦ critGlobalProfileY_of_le c₂ k hz) ?_
      dsimp only [Pi.div_apply]
      rw [critGlobalProfileY_one, sub_self, zero_div, Real.zero_rpow (by norm_num)]
      norm_num
    have h_right : ContinuousWithinAt (critGlobalProfileY c₂ k) (Set.Ici 1) 1 := by
      have hpow : ContinuousWithinAt (fun z : ℝ ↦ ((z - 1) / c₂) ^ (3 / 4 : ℝ)) (Set.Ici 1) 1 :=
        (((continuousWithinAt_id.sub continuousWithinAt_const).div_const c₂).rpow_const
          (Or.inr (by norm_num)))
      have hden : ContinuousWithinAt (fun z : ℝ ↦ (((z - 1) / c₂) ^ (3 / 4 : ℝ) + 1) ^ 2)
          (Set.Ici 1) 1 :=
        (hpow.add continuousWithinAt_const).pow 2
      have hden1 : (((1 - 1 : ℝ) / c₂) ^ (3 / 4 : ℝ) + 1) ^ 2 ≠ 0 := by
        rw [sub_self, zero_div, Real.zero_rpow (by norm_num)]
        norm_num
      refine ((continuousWithinAt_const (b := (9 : ℝ))).div hden hden1).congr
        (fun z (hz : 1 ≤ z) ↦ ?_) ?_
      · dsimp only [Pi.div_apply]
        rcases eq_or_lt_of_le hz with rfl | hgt
        · rw [critGlobalProfileY_one, sub_self, zero_div, Real.zero_rpow (by norm_num)]
          norm_num
        · exact critGlobalProfileY_of_gt c₂ k hgt
      · dsimp only [Pi.div_apply]
        rw [critGlobalProfileY_one, sub_self, zero_div, Real.zero_rpow (by norm_num)]
        norm_num
    have h_at : ContinuousAt (critGlobalProfileY c₂ k) 1 :=
      continuousAt_iff_continuous_left_right.mpr ⟨h_left, h_right⟩
    exact h_at.continuousWithinAt
  · have h_out : ContinuousAt (fun z : ℝ ↦ 9 / (((z - 1) / c₂) ^ (3 / 4 : ℝ) + 1) ^ 2) y := by
      have hpow : ContinuousAt (fun z : ℝ ↦ ((z - 1) / c₂) ^ (3 / 4 : ℝ)) y :=
        (((continuousAt_id.sub continuousAt_const).div_const c₂).rpow_const (Or.inr (by norm_num)))
      have hpos : 0 < ((y - 1) / c₂) ^ (3 / 4 : ℝ) + 1 :=
        add_pos (Real.rpow_pos_of_pos (div_pos (by linarith) hc₂) _) one_pos
      exact continuousAt_const.div ((hpow.add continuousAt_const).pow 2) (pow_ne_zero 2 hpos.ne')
    have hev : (fun z : ℝ ↦ 9 / (((z - 1) / c₂) ^ (3 / 4 : ℝ) + 1) ^ 2) =ᶠ[𝓝 y]
        critGlobalProfileY c₂ k := by
      filter_upwards [Ioi_mem_nhds hy1] with z hz
      exact (critGlobalProfileY_of_gt c₂ k hz).symm
    exact (h_out.congr hev).continuousWithinAt

/-- Strict antitonicity of `critGlobalProfileY c₂ k` on `[0, ∞)` when `0 < c₂` and `1 < k`. -/
theorem strictAntiOn_critGlobalProfileY {c₂ k : ℝ} (hc₂ : 0 < c₂) (hk : 1 < k) :
    StrictAntiOn (critGlobalProfileY c₂ k) (Set.Ici 0) := by
  have hk_pos : 0 < k := by linarith
  have h_in : StrictAntiOn (critGlobalProfileY c₂ k) (Set.Icc 0 1) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    rw [critGlobalProfileY_of_le c₂ k hy₁.2, critGlobalProfileY_of_le c₂ k hy₂.2]
    have hb₁ := inner_base_lt_one hk hy₁.1 hy₁.2
    have hb₂ := inner_base_lt_one hk hy₂.1 hy₂.2
    have hd₁_pos : 0 < 1 - ((1 - y₁) / k) ^ (3 / 4 : ℝ) := by linarith
    have hd₂_pos : 0 < 1 - ((1 - y₂) / k) ^ (3 / 4 : ℝ) := by linarith
    have hrpow_lt : ((1 - y₂) / k) ^ (3 / 4 : ℝ) < ((1 - y₁) / k) ^ (3 / 4 : ℝ) :=
      Real.rpow_lt_rpow (div_nonneg (by linarith [hy₂.2]) hk_pos.le)
        ((div_lt_div_iff_of_pos_right hk_pos).mpr (by linarith)) (by norm_num)
    have hsq_lt : (1 - ((1 - y₁) / k) ^ (3 / 4 : ℝ)) ^ 2 <
        (1 - ((1 - y₂) / k) ^ (3 / 4 : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) hd₁_pos.le two_ne_zero
    exact div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos hd₁_pos) hsq_lt
  have h_out : StrictAntiOn (critGlobalProfileY c₂ k) (Set.Ici 1) := by
    have h_eq : ∀ y ∈ Set.Ici (1 : ℝ),
        critGlobalProfileY c₂ k y = 9 / (((y - 1) / c₂) ^ (3 / 4 : ℝ) + 1) ^ 2 := by
      intro y (hy : 1 ≤ y)
      rcases eq_or_lt_of_le hy with rfl | hgt
      · rw [critGlobalProfileY_one, sub_self, zero_div, Real.zero_rpow (by norm_num)]
        norm_num
      · exact critGlobalProfileY_of_gt c₂ k hgt
    intro y₁ hy₁ y₂ hy₂ hlt
    rw [h_eq y₁ hy₁, h_eq y₂ hy₂]
    have hrpow₁_nn : 0 ≤ ((y₁ - 1) / c₂) ^ (3 / 4 : ℝ) :=
      Real.rpow_nonneg (div_nonneg (by linarith [mem_Ici.mp hy₁]) hc₂.le) _
    have hd₁_pos : 0 < ((y₁ - 1) / c₂) ^ (3 / 4 : ℝ) + 1 := by linarith
    have hrpow_lt : ((y₁ - 1) / c₂) ^ (3 / 4 : ℝ) < ((y₂ - 1) / c₂) ^ (3 / 4 : ℝ) :=
      Real.rpow_lt_rpow (div_nonneg (by linarith [mem_Ici.mp hy₁]) hc₂.le)
        ((div_lt_div_iff_of_pos_right hc₂).mpr (by linarith)) (by norm_num)
    have hsq_lt : (((y₁ - 1) / c₂) ^ (3 / 4 : ℝ) + 1) ^ 2 <
        (((y₂ - 1) / c₂) ^ (3 / 4 : ℝ) + 1) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) hd₁_pos.le two_ne_zero
    exact div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos hd₁_pos) hsq_lt
  intro y₁ (hy₁ : 0 ≤ y₁) y₂ (hy₂ : 0 ≤ y₂) hlt
  by_cases h₂ : y₂ ≤ 1
  · exact h_in ⟨hy₁, hlt.le.trans h₂⟩ ⟨hy₂, h₂⟩ hlt
  · push Not at h₂
    by_cases h₁ : 1 ≤ y₁
    · exact h_out h₁ h₂.le hlt
    · push Not at h₁
      exact (h_out (le_refl (1 : ℝ)) h₂.le h₂).trans
        (h_in ⟨hy₁, h₁.le⟩ ⟨zero_le_one, le_rfl⟩ h₁)

/-- Decay `critGlobalProfileY c₂ k y → 0` as `y → +∞` for `0 < c₂`. -/
theorem tendsto_critGlobalProfileY_atTop {c₂ : ℝ} (hc₂ : 0 < c₂) (k : ℝ) :
    Filter.Tendsto (critGlobalProfileY c₂ k) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun y : ℝ ↦ (y - 1) / c₂) Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop_add_const_right _ (-1) Filter.tendsto_id).atTop_div_const hc₂
  have hrpow : Filter.Tendsto (fun y : ℝ ↦ ((y - 1) / c₂) ^ (3 / 4 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hlin
  have hden : Filter.Tendsto (fun y : ℝ ↦ (((y - 1) / c₂) ^ (3 / 4 : ℝ) + 1) ^ 2)
      Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop two_ne_zero).comp
      (Filter.tendsto_atTop_add_const_right _ 1 hrpow)
  have hdiv : Filter.Tendsto (fun y : ℝ ↦ 9 / (((y - 1) / c₂) ^ (3 / 4 : ℝ) + 1) ^ 2)
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 1] with y hy
  exact (critGlobalProfileY_of_gt c₂ k hy).symm

/-- Direct ODE solution property of `critGlobalProfileY c₂ k` on the inner subsonic region
`y ∈ (0, 1)` when `1 < k`. -/
theorem isDirectYODESolOn_critGlobalProfileY_Ioo (c₂ : ℝ) {k : ℝ} (hk : 1 < k) :
    IsDirectYODESolOn (-(1 / 2 : ℝ)) (Set.Ioo 0 1) (critGlobalProfileY c₂ k) := by
  have hk_pos : 0 < k := by linarith
  let v : ℝ → ℝ := fun y ↦ -(((1 - y) / k) ^ (3 / 4 : ℝ))
  have hv_hd : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt v ((3 / (4 * k)) * ((1 - y) / k) ^ (-(1 / 4 : ℝ))) y := by
    intro y ⟨_, hy1⟩
    have hdiv_pos : 0 < (1 - y) / k := div_pos (by linarith) hk_pos
    have hd_aff : HasDerivAt (fun z : ℝ ↦ (1 - z) / k) (-(1 / k)) y := by
      simpa [neg_div] using ((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)).div_const k
    refine (hd_aff.rpow_const (Or.inl hdiv_pos.ne')).neg.congr_deriv ?_
    rw [show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num]
    ring
  refine directYODE_neg_half_of_aux (v := v)
    (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    (fun y hy ↦ (hv_hd y hy).differentiableAt) (fun y hy ↦ ?_) isOpen_Ioo
  · rw [critGlobalProfileY_of_le c₂ k hy.2.le]
    dsimp [v]
    ring
  · have hlt := inner_base_lt_one hk hy.1.le hy.2.le
    dsimp [v]
    linarith
  · rw [(hv_hd y hy).deriv]
    have hdiv_pos : 0 < (1 - y) / k := div_pos (by linarith [hy.2]) hk_pos
    have hpow : ((1 - y) / k) * ((1 - y) / k) ^ (-(1 / 4 : ℝ)) =
        ((1 - y) / k) ^ (3 / 4 : ℝ) := by
      rw [mul_comm, ← Real.rpow_add_one hdiv_pos.ne',
        show -(1 / 4 : ℝ) + 1 = 3 / 4 by norm_num]
    dsimp [v]
    calc (y - 1) * (3 / (4 * k) * ((1 - y) / k) ^ (-(1 / 4 : ℝ)))
        = -(3 / 4 : ℝ) * (((1 - y) / k) * ((1 - y) / k) ^ (-(1 / 4 : ℝ))) := by
            field_simp [hk_pos.ne']
            ring
      _ = 3 / 4 * -(((1 - y) / k) ^ (3 / 4 : ℝ)) := by rw [hpow]; ring

/-- Direct ODE solution property of `critGlobalProfileY c₂ k` on the outer supersonic region
`y ∈ (1, ∞)` when `0 < c₂`. -/
theorem isDirectYODESolOn_critGlobalProfileY_Ioi {c₂ : ℝ} (hc₂ : 0 < c₂) (k : ℝ) :
    IsDirectYODESolOn (-(1 / 2 : ℝ)) (Set.Ioi 1) (critGlobalProfileY c₂ k) := by
  let v : ℝ → ℝ := fun y ↦ ((y - 1) / c₂) ^ (3 / 4 : ℝ)
  have hv_hd : ∀ y ∈ Set.Ioi (1 : ℝ),
      HasDerivAt v ((3 / (4 * c₂)) * ((y - 1) / c₂) ^ (-(1 / 4 : ℝ))) y := by
    intro y (hy1 : 1 < y)
    have hdiv_pos : 0 < (y - 1) / c₂ := div_pos (by linarith) hc₂
    have hd_aff : HasDerivAt (fun z : ℝ ↦ (z - 1) / c₂) (1 / c₂) y := by
      simpa [one_div] using ((hasDerivAt_id y).sub_const 1).div_const c₂
    refine (hd_aff.rpow_const (Or.inl hdiv_pos.ne')).congr_deriv ?_
    rw [show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num]
    ring
  refine directYODE_neg_half_of_aux (v := v)
    (fun y hy ↦ critGlobalProfileY_of_gt c₂ k hy) (fun y (hy : 1 < y) ↦ ?_)
    (fun y hy ↦ (hv_hd y hy).differentiableAt) (fun y (hy : 1 < y) ↦ ?_) isOpen_Ioi
  · dsimp [v]
    linarith [Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hy) hc₂) (3 / 4 : ℝ)]
  · rw [(hv_hd y hy).deriv]
    have hdiv_pos : 0 < (y - 1) / c₂ := div_pos (by linarith) hc₂
    have hpow : ((y - 1) / c₂) * ((y - 1) / c₂) ^ (-(1 / 4 : ℝ)) =
        ((y - 1) / c₂) ^ (3 / 4 : ℝ) := by
      rw [mul_comm, ← Real.rpow_add_one hdiv_pos.ne',
        show -(1 / 4 : ℝ) + 1 = 3 / 4 by norm_num]
    dsimp [v]
    calc (y - 1) * (3 / (4 * c₂) * ((y - 1) / c₂) ^ (-(1 / 4 : ℝ)))
        = (3 / 4 : ℝ) * (((y - 1) / c₂) * ((y - 1) / c₂) ^ (-(1 / 4 : ℝ))) := by
            field_simp [hc₂.ne']
      _ = 3 / 4 * ((y - 1) / c₂) ^ (3 / 4 : ℝ) := by rw [hpow]

/-- Repaired outer similarity profile $f(\eta) = 9 / ((\eta^2 - 1)^{3/4} + 1)^2$ for $c_2 = 1$
ahead of the sonic cone ($\eta > 1$). -/
noncomputable def repairedCritOuterProfileEta (η : ℝ) : ℝ :=
  9 / ((η ^ 2 - 1) ^ (3 / 4 : ℝ) + 1) ^ 2

/-- Explicit defining formula for `Papers.arxiv_1204_4386.repairedCritOuterProfileEta`. -/
theorem repairedCritOuterProfileEta_def :
    repairedCritOuterProfileEta = fun η ↦ 9 / ((η ^ 2 - 1) ^ (3 / 4 : ℝ) + 1) ^ 2 := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.repairedCritOuterProfileEta`. -/
@[simp, grind =]
theorem repairedCritOuterProfileEta_apply (η : ℝ) :
    repairedCritOuterProfileEta η = 9 / ((η ^ 2 - 1) ^ (3 / 4 : ℝ) + 1) ^ 2 := rfl

/-- Repaired explicit outer temperature distribution
$T(r, t) = \frac{9t}{((r^2 - t^2)^{3/4} + t^{3/2})^2}$ on the supersonic cone $0 < t < r$. -/
noncomputable def repairedCritTemp (p : ℝ × ℝ) : ℝ :=
  9 * p.2 / ((p.1 ^ 2 - p.2 ^ 2) ^ (3 / 4 : ℝ) + p.2 ^ (3 / 2 : ℝ)) ^ 2

/-- Explicit defining formula for `Papers.arxiv_1204_4386.repairedCritTemp`. -/
theorem repairedCritTemp_def :
    repairedCritTemp = fun p ↦
      9 * p.2 / ((p.1 ^ 2 - p.2 ^ 2) ^ (3 / 4 : ℝ) + p.2 ^ (3 / 2 : ℝ)) ^ 2 := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.repairedCritTemp`. -/
@[simp, grind =]
theorem repairedCritTemp_apply (p : ℝ × ℝ) :
    repairedCritTemp p =
      9 * p.2 / ((p.1 ^ 2 - p.2 ^ 2) ^ (3 / 4 : ℝ) + p.2 ^ (3 / 2 : ℝ)) ^ 2 := rfl

/-- Repaired explicit outer heat-flux distribution
$q(r, t) = \frac{9r}{((r^2 - t^2)^{3/4} + t^{3/2})^2}$ on the supersonic cone $0 < t < r$. -/
noncomputable def repairedCritFlux (p : ℝ × ℝ) : ℝ :=
  9 * p.1 / ((p.1 ^ 2 - p.2 ^ 2) ^ (3 / 4 : ℝ) + p.2 ^ (3 / 2 : ℝ)) ^ 2

/-- Explicit defining formula for `Papers.arxiv_1204_4386.repairedCritFlux`. -/
theorem repairedCritFlux_def :
    repairedCritFlux = fun p ↦
      9 * p.1 / ((p.1 ^ 2 - p.2 ^ 2) ^ (3 / 4 : ℝ) + p.2 ^ (3 / 2 : ℝ)) ^ 2 := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.repairedCritFlux`. -/
@[simp, grind =]
theorem repairedCritFlux_apply (p : ℝ × ℝ) :
    repairedCritFlux p =
      9 * p.1 / ((p.1 ^ 2 - p.2 ^ 2) ^ (3 / 4 : ℝ) + p.2 ^ (3 / 2 : ℝ)) ^ 2 := rfl

/-- Strict positivity `0 < repairedCritTemp p` on the outer cone `0 < t < r`. -/
theorem repairedCritTemp_pos {p : ℝ × ℝ}
    (hp : p ∈ {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) | p.2 < p.1}) :
    0 < repairedCritTemp p := by
  rcases hp with ⟨⟨hr, ht⟩, hlt⟩
  have hr_pos : 0 < p.1 := hr
  have ht_pos : 0 < p.2 := ht
  have hsub_pos : 0 < p.1 ^ 2 - p.2 ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hlt ht_pos.le two_ne_zero)
  have hden_pos : 0 < (p.1 ^ 2 - p.2 ^ 2) ^ (3 / 4 : ℝ) + p.2 ^ (3 / 2 : ℝ) :=
    add_pos (Real.rpow_pos_of_pos hsub_pos _) (Real.rpow_pos_of_pos ht_pos _)
  rw [repairedCritTemp_apply]
  exact div_pos (mul_pos (by norm_num) ht_pos) (sq_pos_of_pos hden_pos)

private lemma repaired_denom_identity {r t : ℝ} (ht : 0 < t) (hlt : t < r) :
    ((r ^ 2 - t ^ 2) ^ (3 / 4 : ℝ) + t ^ (3 / 2 : ℝ)) ^ 2 =
      t ^ 3 * (((r / t) ^ 2 - 1) ^ (3 / 4 : ℝ) + 1) ^ 2 := by
  have hdiv_gt : 1 < r / t := (one_lt_div ht).mpr hlt
  have hsub_pos : 0 < (r / t) ^ 2 - 1 := sub_pos.mpr (by nlinarith)
  have hdiff_eq : r ^ 2 - t ^ 2 = t ^ 2 * ((r / t) ^ 2 - 1) := by
    field_simp [ht.ne']
  have hrpow_t : (t ^ 2) ^ (3 / 4 : ℝ) = t ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
    norm_num
  have hrpow_prod : (r ^ 2 - t ^ 2) ^ (3 / 4 : ℝ) =
      t ^ (3 / 2 : ℝ) * ((r / t) ^ 2 - 1) ^ (3 / 4 : ℝ) := by
    rw [hdiff_eq, Real.mul_rpow (sq_nonneg t) hsub_pos.le, hrpow_t]
  have ht3 : (t ^ (3 / 2 : ℝ)) ^ 2 = t ^ 3 := by
    rw [← Real.rpow_natCast (t ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul ht.le, ← Real.rpow_natCast t 3]
    norm_num
  calc ((r ^ 2 - t ^ 2) ^ (3 / 4 : ℝ) + t ^ (3 / 2 : ℝ)) ^ 2
      = (t ^ (3 / 2 : ℝ)) ^ 2 * (((r / t) ^ 2 - 1) ^ (3 / 4 : ℝ) + 1) ^ 2 := by
          rw [hrpow_prod]
          ring
    _ = t ^ 3 * (((r / t) ^ 2 - 1) ^ (3 / 4 : ℝ) + 1) ^ 2 := by rw [ht3]

/-- Self-similar representation of `repairedCritTemp` on the outer supersonic cone `0 < t < r`. -/
theorem repairedCritTemp_eq_selfSimTemp {p : ℝ × ℝ}
    (hp : p ∈ {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) | p.2 < p.1}) :
    repairedCritTemp p = selfSimTemp 2 1 repairedCritOuterProfileEta p := by
  rcases hp with ⟨⟨_, ht⟩, hlt⟩
  have ht_pos : 0 < p.2 := ht
  have hdiv_gt : 1 < p.1 / p.2 := (one_lt_div ht_pos).mpr hlt
  have hsub_pos : 0 < (p.1 / p.2) ^ 2 - 1 := sub_pos.mpr (by nlinarith)
  have hden_pos : 0 < ((p.1 / p.2) ^ 2 - 1) ^ (3 / 4 : ℝ) + 1 :=
    add_pos (Real.rpow_pos_of_pos hsub_pos _) one_pos
  have ht_pow : p.2 ^ (-2 : ℝ) = (p.2 ^ 2)⁻¹ := by
    rw [Real.rpow_neg ht_pos.le, ← Real.rpow_natCast p.2 2]
    norm_num
  rw [repairedCritTemp_apply, selfSimTemp_apply, simVar_apply, Real.rpow_one,
    repairedCritOuterProfileEta_apply, repaired_denom_identity ht_pos hlt, ht_pow]
  field_simp [ht_pos.ne', hden_pos.ne']

/-- Self-similar representation of `repairedCritFlux` on the outer supersonic cone `0 < t < r`. -/
theorem repairedCritFlux_eq_selfSimFlux {p : ℝ × ℝ}
    (hp : p ∈ {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) | p.2 < p.1}) :
    repairedCritFlux p =
      selfSimFlux 2 1 (coupledFlux (-(1 / 2 : ℝ)) repairedCritOuterProfileEta) p := by
  rcases hp with ⟨⟨_, ht⟩, hlt⟩
  have ht_pos : 0 < p.2 := ht
  have hdiv_gt : 1 < p.1 / p.2 := (one_lt_div ht_pos).mpr hlt
  have hsub_pos : 0 < (p.1 / p.2) ^ 2 - 1 := sub_pos.mpr (by nlinarith)
  have hden_pos : 0 < ((p.1 / p.2) ^ 2 - 1) ^ (3 / 4 : ℝ) + 1 :=
    add_pos (Real.rpow_pos_of_pos hsub_pos _) one_pos
  have ht_pow : p.2 ^ (-2 : ℝ) = (p.2 ^ 2)⁻¹ := by
    rw [Real.rpow_neg ht_pos.le, ← Real.rpow_natCast p.2 2]
    norm_num
  rw [repairedCritFlux_apply, selfSimFlux_apply, coupledFlux_apply, simBeta_neg_half,
    simVar_apply, Real.rpow_one, repairedCritOuterProfileEta_apply,
    repaired_denom_identity ht_pos hlt, ht_pow]
  field_simp [ht_pos.ne', hden_pos.ne']

/-- The repaired outer explicit fields `(repairedCritTemp, repairedCritFlux)` solve the
dimensionless radial hyperbolic heat conduction system `IsHyperbolicHeatSolOn (-(1 / 2)) (1 / 2)`
on the supersonic cone `{p ∈ (0, ∞) × (0, ∞) | p.2 < p.1}`. -/
theorem isHyperbolicHeatSolOn_repairedCrit :
    IsHyperbolicHeatSolOn (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
      {p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 | p.2 < p.1} repairedCritTemp repairedCritFlux := by
  have himg : (fun η : ℝ ↦ η ^ 2) '' Set.Ioi 1 ⊆ Set.Ioi 1 := by
    rintro _ ⟨η, hη : 1 < η, rfl⟩
    exact one_lt_pow₀ hη two_ne_zero
  have hF_ode := (isDirectYODESolOn_critGlobalProfileY_Ioi (c₂ := 1) one_pos 2).mono himg
  have hpde := isHyperbolicHeatSolOn_of_isDirectYODESolOn (ω := -(1 / 2 : ℝ)) (I := Set.Ioi 1)
    (by norm_num) (Ioi_subset_Ioi zero_le_one) hF_ode
  rw [simEps_neg_half, simAlpha_neg_half, simBeta_neg_half, simDelta_neg_half] at hpde
  have hdom : {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) | simVar 1 p ∈ Set.Ioi 1} =
      {p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 | p.2 < p.1} := by
    ext p
    refine ⟨fun ⟨hp, hvar⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hlt⟩ ↦ ⟨hp, ?_⟩⟩
    · rw [simVar_apply, Real.rpow_one, Set.mem_Ioi, one_lt_div hp.2] at hvar
      exact hvar
    · rw [simVar_apply, Real.rpow_one, Set.mem_Ioi, one_lt_div hp.2]
      exact hlt
  rw [hdom] at hpde
  have hopen : IsOpen {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) | p.2 < p.1} :=
    (isOpen_Ioi.prod isOpen_Ioi).inter (isOpen_lt continuous_snd continuous_fst)
  have hprof_eq : ∀ η > (1 : ℝ),
      critGlobalProfileY 1 2 (η ^ 2) = repairedCritOuterProfileEta η := by
    intro η hη
    have hsq : 1 < η ^ 2 := by nlinarith
    rw [critGlobalProfileY_of_gt 1 2 hsq, div_one, repairedCritOuterProfileEta_apply]
  refine hpde.congr_of_isOpen hopen (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · have hη : 1 < simVar 1 p := by
      rw [simVar_apply, Real.rpow_one, one_lt_div hp.1.2]
      exact hp.2
    rw [selfSimTemp_apply, hprof_eq _ hη, ← selfSimTemp_apply,
      ← repairedCritTemp_eq_selfSimTemp hp]
  · have hη : 1 < simVar 1 p := by
      rw [simVar_apply, Real.rpow_one, one_lt_div hp.1.2]
      exact hp.2
    rw [selfSimFlux_apply, coupledFlux_apply, hprof_eq _ hη, ← coupledFlux_apply,
      ← selfSimFlux_apply, ← repairedCritFlux_eq_selfSimFlux hp]

/-- For `0 < c₂` and `1 < k`, the self-similar temperature and coupled heat-flux fields generated
by `fun η ↦ critGlobalProfileY c₂ k (η ^ 2)` are continuous and strictly positive on all of
`(0, ∞) × (0, ∞)` and satisfy `IsHyperbolicHeatSolOn (-(1 / 2)) (1 / 2)` everywhere off the sonic
cone `r = t`. -/
theorem isHyperbolicHeatSolOn_critGlobalProfileY {c₂ k : ℝ} (hc₂ : 0 < c₂) (hk : 1 < k) :
    let f : ℝ → ℝ := fun η ↦ critGlobalProfileY c₂ k (η ^ 2)
    let T : ℝ × ℝ → ℝ := selfSimTemp 2 1 f
    let q : ℝ × ℝ → ℝ := selfSimFlux 2 1 (coupledFlux (-(1 / 2 : ℝ)) f)
    ContinuousOn T (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
    ContinuousOn q (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
    (∀ p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0, 0 < T p ∧ 0 < q p) ∧
    IsHyperbolicHeatSolOn (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
      {p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 | p.1 ≠ p.2} T q := by
  set f : ℝ → ℝ := fun η ↦ critGlobalProfileY c₂ k (η ^ 2)
  set T : ℝ × ℝ → ℝ := selfSimTemp 2 1 f
  set q : ℝ × ℝ → ℝ := selfSimFlux 2 1 (coupledFlux (-(1 / 2 : ℝ)) f)
  have hf_cont : Continuous f := by
    have hmaps : Set.MapsTo (fun η : ℝ ↦ η ^ 2) Set.univ (Set.Ici 0) :=
      fun η _ ↦ sq_nonneg η
    rw [← continuousOn_univ]
    exact (continuousOn_critGlobalProfileY hc₂ hk).comp (continuous_pow 2).continuousOn hmaps
  have hvar_cont : ContinuousOn (simVar 1) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    rw [simVar_def]
    refine continuousOn_fst.div (continuousOn_snd.rpow_const fun _ _ ↦ Or.inr zero_le_one) ?_
    intro p ⟨_, ht⟩
    rw [Real.rpow_one]
    exact ht.ne'
  have hpow_cont : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ (-2 : ℝ)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    continuousOn_snd.rpow_const fun p ⟨_, ht⟩ ↦ Or.inl ht.ne'
  have hT_cont : ContinuousOn T (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    dsimp only [T]
    rw [selfSimTemp_def]
    exact hpow_cont.mul (hf_cont.comp_continuousOn hvar_cont)
  have hq_cont : ContinuousOn q (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    dsimp only [q]
    rw [selfSimFlux_def]
    simp_rw [coupledFlux_apply]
    exact hpow_cont.mul
      ((continuousOn_const.mul hvar_cont).mul (hf_cont.comp_continuousOn hvar_cont))
  have hTq_pos : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), 0 < T p ∧ 0 < q p := by
    intro p ⟨hr, ht⟩
    have hη_pos : 0 < simVar 1 p := by
      rw [simVar_apply, Real.rpow_one]
      exact div_pos hr ht
    have hf_pos : 0 < f (simVar 1 p) := critGlobalProfileY_pos hc₂ hk (sq_nonneg _)
    refine ⟨?_, ?_⟩
    · dsimp only [T]
      rw [selfSimTemp_apply]
      exact mul_pos (Real.rpow_pos_of_pos ht _) hf_pos
    · dsimp only [q]
      rw [selfSimFlux_apply, coupledFlux_apply, simBeta_neg_half, one_mul]
      exact mul_pos (Real.rpow_pos_of_pos ht _) (mul_pos hη_pos hf_pos)
  have himg_in : (fun η : ℝ ↦ η ^ 2) '' Set.Ioo 0 1 ⊆ Set.Ioo 0 1 := by
    rintro _ ⟨η, ⟨hη0, hη1⟩, rfl⟩
    exact ⟨sq_pos_of_pos hη0, by nlinarith⟩
  have himg_out : (fun η : ℝ ↦ η ^ 2) '' Set.Ioi 1 ⊆ Set.Ioi 1 := by
    rintro _ ⟨η, hη1 : 1 < η, rfl⟩
    exact one_lt_pow₀ hη1 two_ne_zero
  have hpde_in := isHyperbolicHeatSolOn_of_isDirectYODESolOn (ω := -(1 / 2 : ℝ))
    (I := Set.Ioo 0 1) (by norm_num) Ioo_subset_Ioi_self
    ((isDirectYODESolOn_critGlobalProfileY_Ioo c₂ hk).mono himg_in)
  have hpde_out := isHyperbolicHeatSolOn_of_isDirectYODESolOn (ω := -(1 / 2 : ℝ))
    (I := Set.Ioi 1) (by norm_num) (Ioi_subset_Ioi zero_le_one)
    ((isDirectYODESolOn_critGlobalProfileY_Ioi hc₂ k).mono himg_out)
  rw [simEps_neg_half, simAlpha_neg_half, simBeta_neg_half, simDelta_neg_half] at hpde_in hpde_out
  refine ⟨hT_cont, hq_cont, hTq_pos, ?_⟩
  rw [isHyperbolicHeatSolOn_iff] at hpde_in hpde_out ⊢
  rw [isFluxRelaxationSolOn_iff, isEnergyConservationSolOn_iff] at hpde_in hpde_out ⊢
  refine ⟨fun p ⟨⟨hr, ht⟩, hne⟩ ↦ ?_, fun p ⟨⟨hr, ht⟩, hne⟩ ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpde_in.1 p ⟨⟨hr, ht⟩, by
        rw [simVar_apply, Real.rpow_one]
        exact ⟨div_pos hr ht, (div_lt_one ht).mpr hlt⟩⟩
    · exact hpde_out.1 p ⟨⟨hr, ht⟩, by
        rw [simVar_apply, Real.rpow_one]
        exact (one_lt_div ht).mpr hgt⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpde_in.2 p ⟨⟨hr, ht⟩, by
        rw [simVar_apply, Real.rpow_one]
        exact ⟨div_pos hr ht, (div_lt_one ht).mpr hlt⟩⟩
    · exact hpde_out.2 p ⟨⟨hr, ht⟩, by
        rw [simVar_apply, Real.rpow_one]
        exact (one_lt_div ht).mpr hgt⟩

private lemma sonic_aux_eq_zero_Ioi {v : ℝ → ℝ}
    (hv_diff : ∀ y ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ v y)
    (hv_ode : ∀ y ∈ Set.Ioi (0 : ℝ), (y - 1) * deriv v y = (3 / 4 : ℝ) * v y)
    (hv1 : v 1 = 0) :
    ∀ y ∈ Set.Ioi (1 : ℝ), v y = 0 := by
  let Q : ℝ → ℝ := fun y ↦ (y - 1) ^ (-(3 / 4 : ℝ)) * v y
  have hQ_hd : ∀ y ∈ Set.Ioi (1 : ℝ), HasDerivAt Q 0 y := by
    intro y (hy1 : 1 < y)
    have hy0 : 0 < y := by linarith
    have hsub_pos : 0 < y - 1 := sub_pos.mpr hy1
    have hd_pow : HasDerivAt (fun z : ℝ ↦ (z - 1) ^ (-(3 / 4 : ℝ)))
        (1 * (-(3 / 4 : ℝ)) * (y - 1) ^ (-(3 / 4 : ℝ) - 1)) y :=
      ((hasDerivAt_id y).sub_const 1).rpow_const (Or.inl hsub_pos.ne')
    refine (hd_pow.fun_mul (hv_diff y hy0).hasDerivAt).congr_deriv ?_
    have hpow_split : (y - 1) ^ (-(3 / 4 : ℝ)) = (y - 1) ^ (-(3 / 4 : ℝ) - 1) * (y - 1) := by
      rw [← Real.rpow_add_one hsub_pos.ne', sub_add_cancel]
    rw [hpow_split]
    linear_combination (y - 1) ^ (-(3 / 4 : ℝ) - 1) * hv_ode y hy0
  have hQ_diff : DifferentiableOn ℝ Q (Set.Ioi 1) :=
    fun y hy ↦ (hQ_hd y hy).differentiableAt.differentiableWithinAt
  have hQ_deriv : (Set.Ioi (1 : ℝ)).EqOn (deriv Q) 0 := fun y hy ↦ (hQ_hd y hy).deriv
  rcases isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hQ_diff hQ_deriv with
    ⟨B, hB⟩
  have hv_eq : ∀ y ∈ Set.Ioi (1 : ℝ), v y = B * (y - 1) ^ (3 / 4 : ℝ) := by
    intro y (hy1 : 1 < y)
    have hsub_pos : 0 < y - 1 := sub_pos.mpr hy1
    have hQy : (y - 1) ^ (-(3 / 4 : ℝ)) * v y = B := hB y hy1
    calc v y = (y - 1) ^ (3 / 4 : ℝ) * ((y - 1) ^ (-(3 / 4 : ℝ)) * v y) := by
          rw [← mul_assoc, ← Real.rpow_add hsub_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      _ = B * (y - 1) ^ (3 / 4 : ℝ) := by rw [hQy, mul_comm]
  have hB0 : B = 0 := by
    by_contra hB_ne
    have hslope_fin : Filter.Tendsto (slope v 1) (nhdsWithin 1 (Set.Ioi 1)) (nhds (deriv v 1)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hv_diff 1 one_pos).hasDerivAt).mono_left
        (nhdsWithin_mono 1 fun z (hz : 1 < z) ↦ hz.ne')
    have hsub_tend : Filter.Tendsto (fun y : ℝ ↦ y - 1) (nhdsWithin 1 (Set.Ioi 1))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun y : ℝ ↦ y - 1) := continuous_id.sub continuous_const
        have ht : Filter.Tendsto (fun y : ℝ ↦ y - 1) (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 - 1)) :=
          hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rwa [sub_self] at ht
      · filter_upwards [self_mem_nhdsWithin] with y (hy : 1 < y)
        exact Set.mem_Ioi.mpr (sub_pos.mpr hy)
    have hrpow_top : Filter.Tendsto (fun y : ℝ ↦ (y - 1) ^ (-(1 / 4 : ℝ)))
        (nhdsWithin 1 (Set.Ioi 1)) Filter.atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 4 : ℝ) < 0)).comp hsub_tend
    have hnorm_slope : Filter.Tendsto (fun y : ℝ ↦ |slope v 1 y|)
        (nhdsWithin 1 (Set.Ioi 1)) Filter.atTop := by
      refine (hrpow_top.const_mul_atTop (abs_pos.mpr hB_ne)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : 1 < y)
      have hsub_pos : 0 < y - 1 := sub_pos.mpr hy
      simp only [slope_def_field]
      rw [hv_eq y hy, hv1, sub_zero, mul_div_assoc, ← Real.rpow_sub_one hsub_pos.ne',
        show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hsub_pos _)]
    exact not_tendsto_nhds_of_tendsto_atTop hnorm_slope _ hslope_fin.abs
  intro y hy
  rw [hv_eq y hy, hB0, zero_mul]

private lemma sonic_aux_eq_zero_Ioo {v : ℝ → ℝ}
    (hv_diff : ∀ y ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ v y)
    (hv_ode : ∀ y ∈ Set.Ioi (0 : ℝ), (y - 1) * deriv v y = (3 / 4 : ℝ) * v y)
    (hv1 : v 1 = 0) :
    ∀ y ∈ Set.Ioo (0 : ℝ) 1, v y = 0 := by
  let Q : ℝ → ℝ := fun y ↦ (1 - y) ^ (-(3 / 4 : ℝ)) * v y
  have hQ_hd : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Q 0 y := by
    intro y ⟨hy0, hy1⟩
    have hsub_pos : 0 < 1 - y := sub_pos.mpr hy1
    have hd_pow : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ (-(3 / 4 : ℝ)))
        ((-1) * (-(3 / 4 : ℝ)) * (1 - y) ^ (-(3 / 4 : ℝ) - 1)) y := by
      have haff : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y := by
        simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
      exact haff.rpow_const (Or.inl hsub_pos.ne')
    refine (hd_pow.fun_mul (hv_diff y hy0).hasDerivAt).congr_deriv ?_
    have hpow_split : (1 - y) ^ (-(3 / 4 : ℝ)) = (1 - y) ^ (-(3 / 4 : ℝ) - 1) * (1 - y) := by
      rw [← Real.rpow_add_one hsub_pos.ne', sub_add_cancel]
    rw [hpow_split]
    linear_combination -(1 - y) ^ (-(3 / 4 : ℝ) - 1) * hv_ode y hy0
  have hQ_diff : DifferentiableOn ℝ Q (Set.Ioo 0 1) :=
    fun y hy ↦ (hQ_hd y hy).differentiableAt.differentiableWithinAt
  have hQ_deriv : (Set.Ioo (0 : ℝ) 1).EqOn (deriv Q) 0 := fun y hy ↦ (hQ_hd y hy).deriv
  rcases isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hQ_diff hQ_deriv with
    ⟨A, hA⟩
  have hv_eq : ∀ y ∈ Set.Ioo (0 : ℝ) 1, v y = A * (1 - y) ^ (3 / 4 : ℝ) := by
    intro y hy
    have hsub_pos : 0 < 1 - y := sub_pos.mpr hy.2
    have hQy : (1 - y) ^ (-(3 / 4 : ℝ)) * v y = A := hA y hy
    calc v y = (1 - y) ^ (3 / 4 : ℝ) * ((1 - y) ^ (-(3 / 4 : ℝ)) * v y) := by
          rw [← mul_assoc, ← Real.rpow_add hsub_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      _ = A * (1 - y) ^ (3 / 4 : ℝ) := by rw [hQy, mul_comm]
  have hA0 : A = 0 := by
    by_contra hA_ne
    have hslope_fin : Filter.Tendsto (slope v 1) (nhdsWithin 1 (Set.Iio 1)) (nhds (deriv v 1)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hv_diff 1 one_pos).hasDerivAt).mono_left
        (nhdsWithin_mono 1 fun z (hz : z < 1) ↦ hz.ne)
    have hsub_tend : Filter.Tendsto (fun y : ℝ ↦ 1 - y) (nhdsWithin 1 (Set.Iio 1))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun y : ℝ ↦ 1 - y) := continuous_const.sub continuous_id
        have ht : Filter.Tendsto (fun y : ℝ ↦ 1 - y) (nhdsWithin 1 (Set.Iio 1)) (nhds (1 - 1)) :=
          hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rwa [sub_self] at ht
      · filter_upwards [self_mem_nhdsWithin] with y (hy : y < 1)
        exact Set.mem_Ioi.mpr (sub_pos.mpr hy)
    have hrpow_top : Filter.Tendsto (fun y : ℝ ↦ (1 - y) ^ (-(1 / 4 : ℝ)))
        (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 4 : ℝ) < 0)).comp hsub_tend
    have hnorm_slope : Filter.Tendsto (fun y : ℝ ↦ |slope v 1 y|)
        (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
      refine (hrpow_top.const_mul_atTop (abs_pos.mpr hA_ne)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy
      have hsub_pos : 0 < 1 - y := sub_pos.mpr hy.2
      have hy_sub : y - 1 = -(1 - y) := by ring
      simp only [slope_def_field]
      rw [hv_eq y hy, hv1, sub_zero, hy_sub, div_neg, mul_div_assoc,
        ← Real.rpow_sub_one hsub_pos.ne', show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num,
        abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hsub_pos _)]
    exact not_tendsto_nhds_of_tendsto_atTop hnorm_slope _ hslope_fin.abs
  intro y hy
  rw [hv_eq y hy, hA0, zero_mul]

/-- Sonic `C¹` regularity barrier at the critical exponent `ω = -1 / 2`: every strictly positive
solution `F` of `IsDirectYODESolOn (-(1 / 2)) (Set.Ioi 0) F` on all of `(0, ∞)` (differentiable
across the sonic point `y = 1`) is identically equal to the constant sonic equilibrium `9`. -/
theorem eq_nine_of_isDirectYODESolOn_neg_half {F : ℝ → ℝ}
    (hF : IsDirectYODESolOn (-(1 / 2 : ℝ)) (Set.Ioi 0) F)
    (hF_pos : ∀ y ∈ Set.Ioi 0, 0 < F y) :
    ∀ y ∈ Set.Ioi 0, F y = 9 := by
  let v : ℝ → ℝ := fun y ↦ 3 / Real.sqrt (F y) - 1
  have hv_hd : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivAt v (-3 * deriv F y / (2 * F y * Real.sqrt (F y))) y := by
    intro y hy
    have hFy_pos : 0 < F y := hF_pos y hy
    have hsF_pos : 0 < Real.sqrt (F y) := Real.sqrt_pos.mpr hFy_pos
    have hd_sqrt : HasDerivAt (fun z ↦ Real.sqrt (F z))
        ((1 / (2 * Real.sqrt (F y))) * deriv F y) y :=
      (Real.hasDerivAt_sqrt hFy_pos.ne').comp y (hF y hy).1.hasDerivAt
    refine (((hasDerivAt_const y (3 : ℝ)).div hd_sqrt hsF_pos.ne').sub_const 1).congr_deriv ?_
    have hsq : Real.sqrt (F y) ^ 2 = F y := Real.sq_sqrt hFy_pos.le
    field_simp [hsF_pos.ne', hFy_pos.ne']
    rw [hsq]
    ring
  have hv_diff : ∀ y ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ v y :=
    fun y hy ↦ (hv_hd y hy).differentiableAt
  have hv_ode : ∀ y ∈ Set.Ioi (0 : ℝ), (y - 1) * deriv v y = (3 / 4 : ℝ) * v y := by
    intro y hy
    have hFy_pos : 0 < F y := hF_pos y hy
    have hsF_pos : 0 < Real.sqrt (F y) := Real.sqrt_pos.mpr hFy_pos
    have heq := (hF y hy).2
    have hpow0 : F y ^ (2 * -(1 / 2 : ℝ) + 1) = 1 := by
      rw [show (2 * -(1 / 2 : ℝ) + 1) = 0 by norm_num, Real.rpow_zero]
    have hpow_half : F y ^ (-(1 / 2 : ℝ) + 1) = Real.sqrt (F y) := by
      rw [show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    rw [simBeta_neg_half, hpow0, hpow_half] at heq
    have heq' : deriv F y * (y - 1) = F y / 2 * (Real.sqrt (F y) - 3) := by linarith
    rw [(hv_hd y hy).deriv]
    dsimp [v]
    calc (y - 1) * (-3 * deriv F y / (2 * F y * Real.sqrt (F y)))
        = -3 * (deriv F y * (y - 1)) / (2 * F y * Real.sqrt (F y)) := by ring
      _ = -3 * (F y / 2 * (Real.sqrt (F y) - 3)) / (2 * F y * Real.sqrt (F y)) := by rw [heq']
      _ = 3 / 4 * (3 / Real.sqrt (F y) - 1) := by
            field_simp [hFy_pos.ne', hsF_pos.ne']
            ring
  have hv1 : v 1 = 0 := by
    have h1 := hv_ode 1 one_pos
    rw [sub_self, zero_mul] at h1
    linarith
  intro y (hy0 : 0 < y)
  have hvy : v y = 0 := by
    rcases lt_trichotomy y 1 with hy1 | rfl | hy1
    · exact sonic_aux_eq_zero_Ioo hv_diff hv_ode hv1 y ⟨hy0, hy1⟩
    · exact hv1
    · exact sonic_aux_eq_zero_Ioi hv_diff hv_ode hv1 y hy1
  have hFy_pos : 0 < F y := hF_pos y hy0
  have hsF_pos : 0 < Real.sqrt (F y) := Real.sqrt_pos.mpr hFy_pos
  dsimp [v] at hvy
  have hdiv : 3 / Real.sqrt (F y) = 1 := by linarith
  have hsF_eq : Real.sqrt (F y) = 3 := ((div_eq_one_iff_eq hsF_pos.ne').mp hdiv).symm
  calc F y = Real.sqrt (F y) ^ 2 := (Real.sq_sqrt hFy_pos.le).symm
    _ = 3 ^ 2 := by rw [hsF_eq]
    _ = 9 := by norm_num

end Papers.arxiv_1204_4386

end

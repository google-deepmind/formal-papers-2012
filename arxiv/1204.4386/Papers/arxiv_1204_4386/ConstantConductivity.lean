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

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Constant Thermal Conductivity (`ω = 0`): Wilhelm-Choi Solutions and Critical Separatrix

Formalization of the constant-conductivity (`ω = 0`) specialization of the radial hyperbolic heat
conduction model, the explicit Wilhelm-Choi hodograph family and its complete ODE uniqueness on
`(2, ∞)`, the sharp monotonicity threshold `c₁ ≤ 4 * Real.log 2`, self-similar shock-wave
solutions, turning-point analysis for `c₁ > 4 * Real.log 2` (with numerical verification of the
Figure 1a and Figure 1b curves), and the `C¹` critical separatrix (`c₁ = 4 * Real.log 2`) yielding
a global positive shock-free classical self-similar solution on `(0, ∞) × (0, ∞)` from
`choi.tex` (lines 245-257, 273, 279, 284-302).

## Main declarations

- **Exponent and hodograph specializations (`ω = 0`)**: `simAlpha_zero`, `simBeta_zero`,
  `simDelta_zero`, `simEps_zero`, `hodographDenom_zero`, `hodographRHS_zero`.
- **Wilhelm-Choi hodograph family and uniqueness on `(2, ∞)`**: `wilhelmChoiY`,
  `wilhelmChoiY_two`, `continuousOn_wilhelmChoiY_Ici`, `tendsto_wilhelmChoiY_atTop_atBot`,
  `wilhelmChoiBarrier`, `wilhelmChoiBarrier_two`, `continuousOn_wilhelmChoiBarrier_Ici`,
  `strictMonoOn_wilhelmChoiBarrier_Ici`, `tendsto_wilhelmChoiBarrier_atTop`,
  `hasDerivAt_wilhelmChoiY`, `isHodographODESolOn_wilhelmChoiY`,
  `existsUnique_wilhelmChoiY_of_isHodographODESolOn`.
- **Monotonicity threshold, shock waves, and turning points**:
  `strictAntiOn_wilhelmChoiY_Ici_iff`, `existsUnique_zero_wilhelmChoiY_of_le`,
  `exists_shockWave_wilhelmChoi`, `wilhelmChoiFig1aConst`, `wilhelmChoiY_fig1aConst_three`,
  `wilhelmChoiFig1aConst_lt_four_mul_log_two`, `strictAntiOn_wilhelmChoiY_fig1aConst_Ici`,
  `exists_turningPoint_and_not_monotone_wilhelmChoiY_of_gt`, `wilhelmChoiFig1bConst`,
  `wilhelmChoiY_fig1bConst`, `four_mul_log_two_lt_wilhelmChoiFig1bConst`,
  `erratum_fig1b_turningPoint`.
- **Smooth critical separatrix (`c₁ = 4 * Real.log 2`) and shock-free solution**:
  `wilhelmChoiSeparatrix`, `wilhelmChoiSeparatrix_of_lt`, `wilhelmChoiSeparatrix_of_ge`,
  `wilhelmChoiSeparatrix_two`, `hasDerivAt_wilhelmChoiSeparatrix_of_lt`,
  `hodographDenom_zero_mul_deriv_wilhelmChoiSeparatrix_of_lt`,
  `deriv_wilhelmChoiSeparatrix_neg_of_lt`, `hasDerivAt_wilhelmChoiSeparatrix_two`,
  `isHodographClearedODESolOn_wilhelmChoiSeparatrix`, `deriv_wilhelmChoiSeparatrix_neg`,
  `strictAntiOn_wilhelmChoiSeparatrix`, `tendsto_wilhelmChoiSeparatrix_zero_right`,
  `existsUnique_zero_wilhelmChoiSeparatrix`, `exists_smooth_positive_selfSim_zero`.

## Source correspondence

- `choi.tex` (`lines 245-257`, `273`, `279`, `284-302`):
  - Scaling exponents and hodograph equation at `ω = 0` (`lines 247-249`): `simAlpha_zero`,
    `simBeta_zero`, `simDelta_zero`, `simEps_zero`, `hodographDenom_zero`, `hodographRHS_zero`.
  - Explicit Wilhelm-Choi solution (`line 250`): `wilhelmChoiY`, `wilhelmChoiBarrier`,
    `hasDerivAt_wilhelmChoiY`, `isHodographODESolOn_wilhelmChoiY`,
    `existsUnique_wilhelmChoiY_of_isHodographODESolOn`.
  - Monotonicity, shock truncation, and Figures 1a, 1b, 2 (`lines 252-257`, `284-302`):
    `strictAntiOn_wilhelmChoiY_Ici_iff`, `existsUnique_zero_wilhelmChoiY_of_le`,
    `exists_shockWave_wilhelmChoi`, `wilhelmChoiFig1aConst`, `wilhelmChoiY_fig1aConst_three`,
    `wilhelmChoiFig1aConst_lt_four_mul_log_two`, `wilhelmChoiFig1bConst`,
    `wilhelmChoiY_fig1bConst`, `four_mul_log_two_lt_wilhelmChoiFig1bConst`,
    `exists_turningPoint_and_not_monotone_wilhelmChoiY_of_gt`, `erratum_fig1b_turningPoint`.
  - Regime summary at `ω > -1 / 2` (`lines 273`, `279`): `wilhelmChoiSeparatrix`,
    `hasDerivAt_wilhelmChoiSeparatrix_two`, `isHodographClearedODESolOn_wilhelmChoiSeparatrix`,
    `exists_smooth_positive_selfSim_zero`.
-/

@[expose] public section

namespace Papers.arxiv_1204_4386

open Filter Set
open scoped Topology

/-! ### 1. Exponent and Hodograph Specializations at `ω = 0` -/

/-- Evaluation `simAlpha 0 = 1` for constant thermal conductivity (`ω = 0`). -/
@[simp high]
theorem simAlpha_zero : simAlpha 0 = 1 := by
  rw [simAlpha_apply]
  norm_num

/-- Evaluation `simBeta 0 = 1 / 2` for constant thermal conductivity (`ω = 0`). -/
@[simp high]
theorem simBeta_zero : simBeta 0 = 1 / 2 := by
  rw [simBeta_apply]
  norm_num

/-- Evaluation `simDelta 0 = 3 / 2` for constant thermal conductivity (`ω = 0`). -/
@[simp high]
theorem simDelta_zero : simDelta 0 = 3 / 2 := by
  rw [simDelta_apply]
  norm_num

/-- Evaluation `simEps 0 = 1` for constant thermal conductivity (`ω = 0`). -/
@[simp high]
theorem simEps_zero : simEps 0 = 1 := by
  rw [simEps_apply]
  norm_num

/-- Specialization of the hodograph denominator `hodographDenom 0 x = x * (x - 2)` at `ω = 0`. -/
theorem hodographDenom_zero (x : ℝ) : hodographDenom 0 x = x * (x - 2) := by
  rw [hodographDenom_apply, zero_add, Real.rpow_one]
  ring

/-- Specialization of the hodograph right-hand side
`hodographRHS 0 x y = (y - 4 * x) / (x * (x - 2))` at `ω = 0`. -/
theorem hodographRHS_zero (x y : ℝ) :
    hodographRHS 0 x y = (y - 4 * x) / (x * (x - 2)) := by
  rw [hodographRHS_apply, hodographDenom_zero]
  norm_num [Real.rpow_one]

/-! ### 2. Wilhelm-Choi Explicit Hodograph Solution and Uniqueness on `(2, ∞)` -/

/-- Explicit Wilhelm-Choi hodograph solution family
$y(x) = 8 + \sqrt{(x - 2) / x}\bigl(c_1 - 8 \log(\sqrt{x} + \sqrt{x - 2})\bigr)$
for constant thermal conductivity (`ω = 0`). -/
noncomputable def wilhelmChoiY (c₁ x : ℝ) : ℝ :=
  8 + Real.sqrt ((x - 2) / x) * (c₁ - 8 * Real.log (Real.sqrt x + Real.sqrt (x - 2)))

/-- Explicit defining formula for `Papers.arxiv_1204_4386.wilhelmChoiY`. -/
theorem wilhelmChoiY_def (c₁ : ℝ) :
    wilhelmChoiY c₁ = fun x ↦
      8 + Real.sqrt ((x - 2) / x) * (c₁ - 8 * Real.log (Real.sqrt x + Real.sqrt (x - 2))) := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.wilhelmChoiY`. -/
@[simp, grind =]
theorem wilhelmChoiY_apply (c₁ x : ℝ) :
    wilhelmChoiY c₁ x =
      8 + Real.sqrt ((x - 2) / x) * (c₁ - 8 * Real.log (Real.sqrt x + Real.sqrt (x - 2))) := rfl

/-- Sonic boundary value `wilhelmChoiY c₁ 2 = 8` for every integration constant `c₁`. -/
@[simp high]
theorem wilhelmChoiY_two (c₁ : ℝ) : wilhelmChoiY c₁ 2 = 8 := by
  rw [wilhelmChoiY_apply]
  simp

private lemma sqrt_add_sqrt_sub_two_pos {x : ℝ} (hx : 2 ≤ x) :
    0 < Real.sqrt x + Real.sqrt (x - 2) :=
  add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg _)

/-- Continuity of `wilhelmChoiY c₁` on `[2, ∞)`. -/
theorem continuousOn_wilhelmChoiY_Ici (c₁ : ℝ) :
    ContinuousOn (wilhelmChoiY c₁) (Set.Ici 2) := by
  rw [wilhelmChoiY_def]
  have hx_ne : ∀ x ∈ Set.Ici (2 : ℝ), x ≠ 0 := fun x hx ↦ by linarith [mem_Ici.mp hx]
  have hsum_cont : ContinuousOn (fun x : ℝ ↦ Real.sqrt x + Real.sqrt (x - 2)) (Set.Ici 2) :=
    Real.continuous_sqrt.continuousOn.add
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_id.sub continuousOn_const))
  have hlog_cont : ContinuousOn (fun x : ℝ ↦ Real.log (Real.sqrt x + Real.sqrt (x - 2)))
      (Set.Ici 2) :=
    hsum_cont.log fun x hx ↦ (sqrt_add_sqrt_sub_two_pos hx).ne'
  have hrad_cont : ContinuousOn (fun x : ℝ ↦ Real.sqrt ((x - 2) / x)) (Set.Ici 2) :=
    Real.continuous_sqrt.comp_continuousOn
      ((continuousOn_id.sub continuousOn_const).div continuousOn_id hx_ne)
  exact continuousOn_const.add
    (hrad_cont.mul (continuousOn_const.sub (continuousOn_const.mul hlog_cont)))

private lemma tendsto_sqrt_add_sqrt_sub_two_atTop :
    Filter.Tendsto (fun x : ℝ ↦ Real.sqrt x + Real.sqrt (x - 2)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [Filter.eventually_ge_atTop (max 0 b ^ 2)] with x hx
  have h1 : max 0 b ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (le_max_left 0 b)]
    exact Real.sqrt_le_sqrt hx
  linarith [le_max_right 0 b, Real.sqrt_nonneg (x - 2)]

/-- Asymptotic divergence `wilhelmChoiY c₁ x → -∞` as `x → +∞` for every constant `c₁`. -/
theorem tendsto_wilhelmChoiY_atTop_atBot (c₁ : ℝ) :
    Filter.Tendsto (wilhelmChoiY c₁) Filter.atTop Filter.atBot := by
  have hdiv : Filter.Tendsto (fun x : ℝ ↦ (x - 2) / x) Filter.atTop (nhds 1) := by
    have hev : (fun x : ℝ ↦ 1 - 2 * x⁻¹) =ᶠ[Filter.atTop] fun x : ℝ ↦ (x - 2) / x := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']
    have hlim : Filter.Tendsto (fun x : ℝ ↦ 1 - 2 * x⁻¹) Filter.atTop (nhds (1 - 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    simpa using hlim.congr' hev
  have hsqrt : Filter.Tendsto (fun x : ℝ ↦ Real.sqrt ((x - 2) / x)) Filter.atTop (nhds 1) := by
    have hcomp := (Real.continuous_sqrt.continuousAt (x := 1)).tendsto.comp hdiv
    simpa only [Function.comp_def, Real.sqrt_one] using hcomp
  have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.sqrt x + Real.sqrt (x - 2)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_sqrt_add_sqrt_sub_two_atTop
  rw [Filter.tendsto_atBot]
  intro B
  have hq_half : ∀ᶠ x in Filter.atTop, (1 / 2 : ℝ) < Real.sqrt ((x - 2) / x) :=
    hsqrt.eventually (Ioi_mem_nhds (by norm_num))
  have hlog_large : ∀ᶠ x in Filter.atTop,
      max ((c₁ + 1) / 8) ((c₁ - 2 * (B - 8)) / 8) ≤ Real.log (Real.sqrt x + Real.sqrt (x - 2)) :=
    hlog.eventually_ge_atTop _
  filter_upwards [hq_half, hlog_large] with x hq hl
  have hl1 : (c₁ + 1) / 8 ≤ Real.log (Real.sqrt x + Real.sqrt (x - 2)) :=
    le_trans (le_max_left _ _) hl
  have hl2 : (c₁ - 2 * (B - 8)) / 8 ≤ Real.log (Real.sqrt x + Real.sqrt (x - 2)) :=
    le_trans (le_max_right _ _) hl
  have hneg : c₁ - 8 * Real.log (Real.sqrt x + Real.sqrt (x - 2)) < 0 := by linarith
  rw [wilhelmChoiY_apply]
  nlinarith

/-- Sonic barrier function
$B(x) = 8 \log(\sqrt{x} + \sqrt{x - 2}) + 4 \sqrt{x(x - 2)}$ governing the sign of
`deriv (wilhelmChoiY c₁) x` on `(2, ∞)`. -/
noncomputable def wilhelmChoiBarrier (x : ℝ) : ℝ :=
  8 * Real.log (Real.sqrt x + Real.sqrt (x - 2)) + 4 * Real.sqrt (x * (x - 2))

/-- Explicit defining formula for `Papers.arxiv_1204_4386.wilhelmChoiBarrier`. -/
theorem wilhelmChoiBarrier_def :
    wilhelmChoiBarrier = fun x ↦
      8 * Real.log (Real.sqrt x + Real.sqrt (x - 2)) + 4 * Real.sqrt (x * (x - 2)) := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.wilhelmChoiBarrier`. -/
@[simp, grind =]
theorem wilhelmChoiBarrier_apply (x : ℝ) :
    wilhelmChoiBarrier x =
      8 * Real.log (Real.sqrt x + Real.sqrt (x - 2)) + 4 * Real.sqrt (x * (x - 2)) := rfl

/-- Sonic threshold value `wilhelmChoiBarrier 2 = 4 * Real.log 2`. -/
@[simp high]
theorem wilhelmChoiBarrier_two : wilhelmChoiBarrier 2 = 4 * Real.log 2 := by
  rw [wilhelmChoiBarrier_apply]
  simp only [sub_self, Real.sqrt_zero, add_zero, mul_zero]
  rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Continuity of `wilhelmChoiBarrier` on `[2, ∞)`. -/
theorem continuousOn_wilhelmChoiBarrier_Ici :
    ContinuousOn wilhelmChoiBarrier (Set.Ici 2) := by
  rw [wilhelmChoiBarrier_def]
  have hsum_cont : ContinuousOn (fun x : ℝ ↦ Real.sqrt x + Real.sqrt (x - 2)) (Set.Ici 2) :=
    Real.continuous_sqrt.continuousOn.add
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_id.sub continuousOn_const))
  have hlog_cont : ContinuousOn (fun x : ℝ ↦ Real.log (Real.sqrt x + Real.sqrt (x - 2)))
      (Set.Ici 2) :=
    hsum_cont.log fun x hx ↦ (sqrt_add_sqrt_sub_two_pos hx).ne'
  have hprod_cont : ContinuousOn (fun x : ℝ ↦ Real.sqrt (x * (x - 2))) (Set.Ici 2) :=
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_id.mul (continuousOn_id.sub continuousOn_const))
  exact (continuousOn_const.mul hlog_cont).add (continuousOn_const.mul hprod_cont)

/-- Strict monotonicity of `wilhelmChoiBarrier` on `[2, ∞)`. -/
theorem strictMonoOn_wilhelmChoiBarrier_Ici :
    StrictMonoOn wilhelmChoiBarrier (Set.Ici 2) := by
  intro x hx y hy hxy
  have hx2 : 2 ≤ x := mem_Ici.mp hx
  have hsx : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt (by linarith) hxy
  have hsx2 : Real.sqrt (x - 2) < Real.sqrt (y - 2) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hlog : Real.log (Real.sqrt x + Real.sqrt (x - 2)) <
      Real.log (Real.sqrt y + Real.sqrt (y - 2)) :=
    Real.log_lt_log (sqrt_add_sqrt_sub_two_pos hx2) (by linarith)
  have hprod : Real.sqrt (x * (x - 2)) < Real.sqrt (y * (y - 2)) :=
    Real.sqrt_lt_sqrt (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  rw [wilhelmChoiBarrier_apply, wilhelmChoiBarrier_apply]
  linarith

/-- Divergence `wilhelmChoiBarrier x → +∞` as `x → +∞`. -/
theorem tendsto_wilhelmChoiBarrier_atTop :
    Filter.Tendsto wilhelmChoiBarrier Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun x : ℝ ↦ 8 * Real.log (Real.sqrt x + Real.sqrt (x - 2)))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [(Real.tendsto_log_atTop.comp
      tendsto_sqrt_add_sqrt_sub_two_atTop).eventually_ge_atTop (b / 8)] with x hx
    dsimp only [Function.comp_def] at hx
    linarith
  refine Filter.tendsto_atTop_mono (fun x ↦ ?_) hlog
  rw [wilhelmChoiBarrier_apply]
  linarith [Real.sqrt_nonneg (x * (x - 2))]

/-- Explicit derivative formula for `wilhelmChoiY c₁` at every supersonic temperature `x > 2`:
`deriv (wilhelmChoiY c₁) x = (c₁ - wilhelmChoiBarrier x) / (x * √(x * (x - 2)))`. -/
theorem hasDerivAt_wilhelmChoiY (c₁ : ℝ) {x : ℝ} (hx : 2 < x) :
    HasDerivAt (wilhelmChoiY c₁)
      ((c₁ - wilhelmChoiBarrier x) / (x * Real.sqrt (x * (x - 2)))) x := by
  have hx0 : 0 < x := by linarith
  have hx2 : 0 < x - 2 := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx2 : 0 < Real.sqrt (x - 2) := Real.sqrt_pos.mpr hx2
  have hsum_pos : 0 < Real.sqrt x + Real.sqrt (x - 2) := add_pos hsx hsx2
  have hid : HasDerivAt (fun z : ℝ ↦ z) 1 x := hasDerivAt_id x
  have hlog : HasDerivAt (fun z : ℝ ↦ Real.log (Real.sqrt z + Real.sqrt (z - 2)))
      (1 / (2 * (Real.sqrt x * Real.sqrt (x - 2)))) x := by
    have hd1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx0.ne'
    have hd2 : HasDerivAt (fun z : ℝ ↦ Real.sqrt (z - 2)) (1 / (2 * Real.sqrt (x - 2))) x := by
      change HasDerivAt (Real.sqrt ∘ fun z : ℝ ↦ z - 2) _ x
      refine (Real.hasDerivAt_sqrt hx2.ne').comp x (hid.sub_const 2) |>.congr_deriv ?_
      ring
    refine ((hd1.fun_add hd2).log hsum_pos.ne').congr_deriv ?_
    field_simp [hsx.ne', hsx2.ne', hsum_pos.ne']
    ring
  have hrad : HasDerivAt (fun z : ℝ ↦ Real.sqrt ((z - 2) / z))
      (1 / (x * (Real.sqrt x * Real.sqrt (x - 2)))) x := by
    let q : ℝ → ℝ := fun z ↦ (z - 2) / z
    have hdiv : HasDerivAt q (2 / x ^ 2) x := by
      refine ((hid.sub_const 2).fun_div hid hx0.ne').congr_deriv ?_
      field_simp [hx0.ne']
      ring
    have hsqrt_q : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (q x))) (q x) :=
      Real.hasDerivAt_sqrt (div_pos hx2 hx0).ne'
    refine (hsqrt_q.comp x hdiv).congr_deriv ?_
    dsimp only [q]
    rw [Real.sqrt_div hx2.le x]
    field_simp [hx0.ne', hsx.ne', hsx2.ne']
    rw [Real.sq_sqrt hx0.le]
  rw [wilhelmChoiY_def]
  refine ((hrad.fun_mul ((hasDerivAt_const x c₁).fun_sub (hlog.const_mul 8))).const_add 8
      |>.congr_deriv ?_)
  rw [wilhelmChoiBarrier_apply, Real.sqrt_div hx2.le x, Real.sqrt_mul hx0.le (x - 2)]
  set L := Real.log (Real.sqrt x + Real.sqrt (x - 2))
  set u := Real.sqrt x
  set v := Real.sqrt (x - 2)
  have hu_sq : u ^ 2 = x := Real.sq_sqrt hx0.le
  field_simp [hx0.ne', hsx.ne', hsx2.ne']
  ring_nf
  rw [hu_sq]

/-- For every integration constant `c₁`, `wilhelmChoiY c₁` solves the hodograph linear ODE
`IsHodographODESolOn 0` on `(2, ∞)`. -/
theorem isHodographODESolOn_wilhelmChoiY (c₁ : ℝ) :
    IsHodographODESolOn 0 (Set.Ioi 2) (wilhelmChoiY c₁) := by
  intro x (hx : 2 < x)
  have hx0 : 0 < x := by linarith
  have hx2 : 0 < x - 2 := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx2 : 0 < Real.sqrt (x - 2) := Real.sqrt_pos.mpr hx2
  have hdenom : hodographDenom 0 x ≠ 0 := by
    rw [hodographDenom_zero]
    exact mul_ne_zero hx0.ne' hx2.ne'
  have hd := hasDerivAt_wilhelmChoiY c₁ hx
  refine ⟨hdenom, hd.differentiableAt, ?_⟩
  rw [hd.deriv, hodographRHS_zero, wilhelmChoiY_apply, wilhelmChoiBarrier_apply,
    Real.sqrt_div hx2.le x, Real.sqrt_mul hx0.le (x - 2)]
  set L := Real.log (Real.sqrt x + Real.sqrt (x - 2))
  set u := Real.sqrt x
  set v := Real.sqrt (x - 2)
  have hv_sq : v ^ 2 = x - 2 := Real.sq_sqrt hx2.le
  field_simp [hx0.ne', hx2.ne', hsx.ne', hsx2.ne']
  ring_nf
  rw [hv_sq]
  ring

/-- Complete ODE uniqueness on `(2, ∞)`: every solution `Y` of
`IsHodographODESolOn 0 (Set.Ioi 2) Y` belongs to the one-parameter family `wilhelmChoiY c₁` for a
unique constant `c₁ : ℝ`. -/
theorem existsUnique_wilhelmChoiY_of_isHodographODESolOn {Y : ℝ → ℝ}
    (hY : IsHodographODESolOn 0 (Set.Ioi 2) Y) :
    ∃! c₁ : ℝ, ∀ x ∈ Set.Ioi 2, Y x = wilhelmChoiY c₁ x := by
  let Y₀ : ℝ → ℝ := wilhelmChoiY 0
  let m : ℝ → ℝ := fun x ↦ Real.sqrt (x / (x - 2))
  let Q : ℝ → ℝ := fun x ↦ m x * (Y x - Y₀ x)
  have hY₀ := isHodographODESolOn_wilhelmChoiY 0
  have hm_hd : ∀ x ∈ Set.Ioi (2 : ℝ), HasDerivAt m (-m x / (x * (x - 2))) x := by
    intro x (hx : 2 < x)
    have hx0 : 0 < x := by linarith
    have hx2 : 0 < x - 2 := by linarith
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hsx2 : 0 < Real.sqrt (x - 2) := Real.sqrt_pos.mpr hx2
    have hid : HasDerivAt (fun z : ℝ ↦ z) 1 x := hasDerivAt_id x
    have hdiv : HasDerivAt (fun z : ℝ ↦ z / (z - 2)) (-2 / (x - 2) ^ 2) x := by
      refine (hid.div (hid.sub_const 2) hx2.ne').congr_deriv ?_
      field_simp [hx2.ne']
      ring
    change HasDerivAt (Real.sqrt ∘ fun z : ℝ ↦ z / (z - 2)) _ x
    refine ((Real.hasDerivAt_sqrt (div_pos hx0 hx2).ne').comp x hdiv).congr_deriv ?_
    dsimp only [m]
    rw [Real.sqrt_div hx0.le (x - 2)]
    set u := Real.sqrt x
    set v := Real.sqrt (x - 2)
    have hu_sq : u ^ 2 = x := Real.sq_sqrt hx0.le
    have hv_sq : v ^ 2 = x - 2 := Real.sq_sqrt hx2.le
    field_simp [hx0.ne', hx2.ne', hsx.ne', hsx2.ne']
    ring_nf
    rw [hu_sq, hv_sq]
    ring
  have hQ_hd : ∀ x ∈ Set.Ioi (2 : ℝ), HasDerivAt Q 0 x := by
    intro x hx
    have hx_gt : 2 < x := hx
    have hx0 : 0 < x := by linarith
    have hx2 : 0 < x - 2 := by linarith
    rcases hY x hx with ⟨_, hY_diff, hY_eq⟩
    rcases hY₀ x hx with ⟨_, hY₀_diff, hY₀_eq⟩
    rw [hodographRHS_zero] at hY_eq hY₀_eq
    have hsub : HasDerivAt (fun z ↦ Y z - Y₀ z) ((Y x - Y₀ x) / (x * (x - 2))) x := by
      refine (hY_diff.hasDerivAt.fun_sub hY₀_diff.hasDerivAt).congr_deriv ?_
      rw [hY_eq, hY₀_eq]
      field_simp [hx0.ne', hx2.ne']
      ring
    refine ((hm_hd x hx).fun_mul hsub).congr_deriv ?_
    field_simp [hx0.ne', hx2.ne']
    ring
  have hQ_diff : DifferentiableOn ℝ Q (Set.Ioi 2) :=
    fun x hx ↦ (hQ_hd x hx).differentiableAt.differentiableWithinAt
  have hQ_deriv : (Set.Ioi (2 : ℝ)).EqOn (deriv Q) 0 :=
    fun x hx ↦ (hQ_hd x hx).deriv
  rcases isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hQ_diff hQ_deriv with
    ⟨c₁, hc₁⟩
  have hc₁_eq : ∀ x ∈ Set.Ioi (2 : ℝ), Y x = wilhelmChoiY c₁ x := by
    intro x (hx : 2 < x)
    have hx0 : 0 < x := by linarith
    have hx2 : 0 < x - 2 := by linarith
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hsx2 : 0 < Real.sqrt (x - 2) := Real.sqrt_pos.mpr hx2
    have hQx : m x * (Y x - Y₀ x) = c₁ := hc₁ x hx
    have hmul : Real.sqrt ((x - 2) / x) * m x = 1 := by
      dsimp only [m]
      rw [Real.sqrt_div hx2.le x, Real.sqrt_div hx0.le (x - 2)]
      field_simp [hsx.ne', hsx2.ne']
    have hdiff : Y x - Y₀ x = Real.sqrt ((x - 2) / x) * c₁ := by
      calc Y x - Y₀ x = (Real.sqrt ((x - 2) / x) * m x) * (Y x - Y₀ x) := by rw [hmul, one_mul]
        _ = Real.sqrt ((x - 2) / x) * (m x * (Y x - Y₀ x)) := by ring
        _ = Real.sqrt ((x - 2) / x) * c₁ := by rw [hQx]
    have hY₀_val : Y₀ x = 8 - Real.sqrt ((x - 2) / x) *
        (8 * Real.log (Real.sqrt x + Real.sqrt (x - 2))) := by
      change wilhelmChoiY 0 x = _
      rw [wilhelmChoiY_apply]
      ring
    rw [wilhelmChoiY_apply]
    linarith
  refine ⟨c₁, hc₁_eq, fun c₂ hc₂ ↦ ?_⟩
  have h3 : (3 : ℝ) ∈ Set.Ioi 2 := by norm_num
  have heq : wilhelmChoiY c₂ 3 = wilhelmChoiY c₁ 3 := (hc₂ 3 h3).symm.trans (hc₁_eq 3 h3)
  rw [wilhelmChoiY_apply, wilhelmChoiY_apply] at heq
  have hrad_pos : 0 < Real.sqrt ((3 - 2 : ℝ) / 3) := Real.sqrt_pos.mpr (by norm_num)
  have hlin : Real.sqrt ((3 - 2 : ℝ) / 3) * (c₂ - c₁) = 0 := by linarith
  rcases mul_eq_zero.mp hlin with h0 | hsub
  · exact absurd h0 hrad_pos.ne'
  · linarith

/-! ### 3. Monotonicity Classification, Shock Waves, and Turning Points -/

private lemma exists_barrier_eq_of_gt {c₁ : ℝ} (hc₁ : 4 * Real.log 2 < c₁) :
    ∃ x_turn > 2, wilhelmChoiBarrier x_turn = c₁ := by
  have hev : ∀ᶠ x in Filter.atTop, c₁ < wilhelmChoiBarrier x ∧ (2 : ℝ) < x :=
    (tendsto_wilhelmChoiBarrier_atTop.eventually_gt_atTop c₁).and (Filter.eventually_gt_atTop 2)
  rcases hev.exists with ⟨M, hMc₁, hM2⟩
  have hmem : c₁ ∈ wilhelmChoiBarrier '' Set.Icc 2 M :=
    intermediate_value_Icc hM2.le
      (continuousOn_wilhelmChoiBarrier_Ici.mono Icc_subset_Ici_self)
      ⟨by rw [wilhelmChoiBarrier_two]; exact hc₁.le, hMc₁.le⟩
  rcases hmem with ⟨x_turn, hx_mem, hx_eq⟩
  have hx_ne : x_turn ≠ 2 := by
    rintro rfl
    rw [wilhelmChoiBarrier_two] at hx_eq
    linarith
  exact ⟨x_turn, lt_of_le_of_ne hx_mem.1 hx_ne.symm, hx_eq⟩

private lemma strictMonoOn_wilhelmChoiY_Icc_of_barrier_eq {c₁ x_turn : ℝ}
    (hx_turn : 2 < x_turn) (hbar : wilhelmChoiBarrier x_turn = c₁) :
    StrictMonoOn (wilhelmChoiY c₁) (Set.Icc 2 x_turn) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 2 x_turn)
    ((continuousOn_wilhelmChoiY_Ici c₁).mono Icc_subset_Ici_self) ?_
  rw [interior_Icc]
  intro x hx
  rw [(hasDerivAt_wilhelmChoiY c₁ hx.1).deriv]
  have hlt : wilhelmChoiBarrier x < c₁ := by
    rw [← hbar]
    exact strictMonoOn_wilhelmChoiBarrier_Ici hx.1.le hx_turn.le hx.2
  have hden : 0 < x * Real.sqrt (x * (x - 2)) :=
    mul_pos (by linarith [hx.1])
      (Real.sqrt_pos.mpr (mul_pos (by linarith [hx.1]) (by linarith [hx.1])))
  exact div_pos (by linarith) hden

/-- Sharp monotonicity classification on `[2, ∞)`: `wilhelmChoiY c₁` is strictly antitone on
`[2, ∞)` if and only if `c₁ ≤ 4 * Real.log 2`. -/
theorem strictAntiOn_wilhelmChoiY_Ici_iff (c₁ : ℝ) :
    StrictAntiOn (wilhelmChoiY c₁) (Set.Ici 2) ↔ c₁ ≤ 4 * Real.log 2 := by
  constructor
  · intro hanti
    by_contra hc₁
    push Not at hc₁
    rcases exists_barrier_eq_of_gt hc₁ with ⟨x_turn, hx_turn, hbar⟩
    have hmono := strictMonoOn_wilhelmChoiY_Icc_of_barrier_eq hx_turn hbar
    have hlt : wilhelmChoiY c₁ 2 < wilhelmChoiY c₁ x_turn :=
      hmono ⟨le_rfl, hx_turn.le⟩ ⟨hx_turn.le, le_rfl⟩ hx_turn
    have hgt : wilhelmChoiY c₁ x_turn < wilhelmChoiY c₁ 2 :=
      hanti (le_rfl : (2 : ℝ) ∈ Set.Ici 2) hx_turn.le hx_turn
    linarith
  · intro hc₁
    refine strictAntiOn_of_deriv_neg (convex_Ici 2) (continuousOn_wilhelmChoiY_Ici c₁) ?_
    rw [interior_Ici]
    intro x (hx : 2 < x)
    rw [(hasDerivAt_wilhelmChoiY c₁ hx).deriv]
    have hbar : 4 * Real.log 2 < wilhelmChoiBarrier x := by
      rw [← wilhelmChoiBarrier_two]
      exact strictMonoOn_wilhelmChoiBarrier_Ici (le_rfl : (2 : ℝ) ∈ Set.Ici 2) hx.le hx
    have hden : 0 < x * Real.sqrt (x * (x - 2)) :=
      mul_pos (by linarith) (Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith)))
    exact div_neg_of_neg_of_pos (by linarith) hden

/-- For `c₁ ≤ 4 * Real.log 2`, `wilhelmChoiY c₁` has a unique zero crossing `x₀ > 2`. -/
theorem existsUnique_zero_wilhelmChoiY_of_le {c₁ : ℝ} (hc₁ : c₁ ≤ 4 * Real.log 2) :
    ∃! x₀ : ℝ, 2 < x₀ ∧ wilhelmChoiY c₁ x₀ = 0 := by
  have hanti : StrictAntiOn (wilhelmChoiY c₁) (Set.Ici 2) :=
    (strictAntiOn_wilhelmChoiY_Ici_iff c₁).mpr hc₁
  have hev : ∀ᶠ x in Filter.atTop, wilhelmChoiY c₁ x < 0 ∧ (2 : ℝ) < x :=
    ((tendsto_wilhelmChoiY_atTop_atBot c₁).eventually_lt_atBot 0).and (Filter.eventually_gt_atTop 2)
  rcases hev.exists with ⟨M, hM0, hM2⟩
  have hmem : (0 : ℝ) ∈ wilhelmChoiY c₁ '' Set.Icc 2 M :=
    intermediate_value_Icc' hM2.le
      ((continuousOn_wilhelmChoiY_Ici c₁).mono Icc_subset_Ici_self)
      ⟨hM0.le, by rw [wilhelmChoiY_two]; norm_num⟩
  rcases hmem with ⟨x₀, hx₀_mem, hx₀_eq⟩
  have hx₀_gt : 2 < x₀ := by
    refine lt_of_le_of_ne hx₀_mem.1 ?_
    rintro rfl
    rw [wilhelmChoiY_two] at hx₀_eq
    norm_num at hx₀_eq
  refine ⟨x₀, ⟨hx₀_gt, hx₀_eq⟩, fun x₁ ⟨hx₁_gt, hx₁_eq⟩ ↦ ?_⟩
  exact hanti.injOn hx₁_gt.le hx₀_gt.le (hx₁_eq.trans hx₀_eq.symm)

/-- Self-similar shock-wave construction at constant thermal conductivity (`ω = 0`): for every
`c₁ ≤ 4 * Real.log 2`, inverting `wilhelmChoiY c₁` on `[2, x₀]` and truncating at `y₀ = 8` yields a
profile `shockProfile F 8` that is continuous on `[0, √8]`, has a finite jump from `2` to `0` at
the shock front `η = √8`, and generates a classical solution of `IsHyperbolicHeatSolOn 0 1` on
`(0, ∞) × (0, ∞)` away from `simVar (1 / 2) p = √8`. -/
theorem exists_shockWave_wilhelmChoi {c₁ : ℝ} (hc₁ : c₁ ≤ 4 * Real.log 2) :
    ∃ x₀ > 2, ∃ F : ℝ → ℝ,
      wilhelmChoiY c₁ x₀ = 0 ∧
      ContinuousOn F (Set.Icc 0 8) ∧
      StrictAntiOn F (Set.Icc 0 8) ∧
      F 0 = x₀ ∧
      F 8 = 2 ∧
      IsDirectYODESolOn 0 (Set.Ioo 0 8) F ∧
      ContinuousOn (shockProfile F 8) (Set.Icc 0 (Real.sqrt 8)) ∧
      Filter.Tendsto (shockProfile F 8)
        (nhdsWithin (Real.sqrt 8) (Set.Iio (Real.sqrt 8))) (nhds 2) ∧
      Filter.Tendsto (shockProfile F 8)
        (nhdsWithin (Real.sqrt 8) (Set.Ioi (Real.sqrt 8))) (nhds 0) ∧
      ¬ ContinuousAt (shockProfile F 8) (Real.sqrt 8) ∧
      IsHyperbolicHeatSolOn 0 1
        {p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 | simVar (1 / 2) p ≠ Real.sqrt 8}
        (selfSimTemp 1 (1 / 2) (shockProfile F 8))
        (selfSimFlux (3 / 2) (1 / 2) (coupledFlux 0 (shockProfile F 8))) := by
  rcases (existsUnique_zero_wilhelmChoiY_of_le hc₁).exists with ⟨x₀, hx₀_gt, hx₀_zero⟩
  have hanti : StrictAntiOn (wilhelmChoiY c₁) (Set.Icc 2 x₀) :=
    ((strictAntiOn_wilhelmChoiY_Ici_iff c₁).mpr hc₁).mono Icc_subset_Ici_self
  have hcont : ContinuousOn (wilhelmChoiY c₁) (Set.Icc 2 x₀) :=
    (continuousOn_wilhelmChoiY_Ici c₁).mono Icc_subset_Ici_self
  rcases exists_strictAntiOn_inverse_Icc hx₀_gt hcont hanti with
    ⟨F, hF_cont, hF_anti, _, hF_maps_open, _, hF_right, hFx₀, hF2⟩
  rw [hx₀_zero, wilhelmChoiY_two] at hF_cont hF_anti hF_maps_open hF_right
  rw [hx₀_zero] at hFx₀
  rw [wilhelmChoiY_two] at hF2
  have hY_deriv_ne : ∀ x ∈ Set.Ioi (2 : ℝ), deriv (wilhelmChoiY c₁) x ≠ 0 := by
    intro x (hx : 2 < x)
    rw [(hasDerivAt_wilhelmChoiY c₁ hx).deriv]
    have hbar : 4 * Real.log 2 < wilhelmChoiBarrier x := by
      rw [← wilhelmChoiBarrier_two]
      exact strictMonoOn_wilhelmChoiBarrier_Ici (le_rfl : (2 : ℝ) ∈ Set.Ici 2) hx.le hx
    have hden : 0 < x * Real.sqrt (x * (x - 2)) :=
      mul_pos (by linarith) (Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith)))
    exact (div_neg_of_neg_of_pos (by linarith) hden).ne
  have hF_ode : IsDirectYODESolOn 0 (Set.Ioo 0 8) F :=
    isDirectYODESolOn_of_isHodographODESolOn_of_inv (by norm_num) isOpen_Ioo
      (hF_maps_open.mono_right Ioo_subset_Ioi_self)
      (hF_right.mono Ioo_subset_Icc_self)
      (hF_cont.mono Ioo_subset_Icc_self)
      (isHodographODESolOn_wilhelmChoiY c₁) hY_deriv_ne
  have hjump := shockProfile_jump_discontinuity (F := F) (y₀ := 8) (by norm_num) hF_cont
    (by rw [hF2]; norm_num)
  rw [hF2] at hjump
  have hpde := isHyperbolicHeatSolOn_shockProfile_ne_front (ω := 0) (y₀ := 8)
    (by norm_num) hF_ode
  rw [simEps_zero, simAlpha_zero, simBeta_zero, simDelta_zero] at hpde
  exact ⟨x₀, hx₀_gt, F, hx₀_zero, hF_cont, hF_anti, hFx₀, hF2, hF_ode,
    continuousOn_shockProfile_Icc (by norm_num) hF_cont,
    hjump.1, hjump.2.1, hjump.2.2, hpde⟩

/-- Integration constant $c_1 = 8 \log(\sqrt{3} + 1) - \frac{15}{2}\sqrt{3}$ selecting the
Wilhelm-Choi hodograph solution passing through `(3, 1 / 2)`. -/
noncomputable def wilhelmChoiFig1aConst : ℝ :=
  8 * Real.log (Real.sqrt 3 + 1) - (15 / 2) * Real.sqrt 3

/-- Explicit defining formula for `Papers.arxiv_1204_4386.wilhelmChoiFig1aConst`. -/
theorem wilhelmChoiFig1aConst_def :
    wilhelmChoiFig1aConst = 8 * Real.log (Real.sqrt 3 + 1) - (15 / 2) * Real.sqrt 3 := rfl

/-- Exact evaluation `wilhelmChoiY wilhelmChoiFig1aConst 3 = 1 / 2` at the benchmark point
`(3, 1 / 2)`. -/
theorem wilhelmChoiY_fig1aConst_three :
    wilhelmChoiY wilhelmChoiFig1aConst 3 = 1 / 2 := by
  rw [wilhelmChoiY_apply, wilhelmChoiFig1aConst_def]
  have hsub : (3 : ℝ) - 2 = 1 := by norm_num
  rw [hsub, Real.sqrt_one]
  have hinner : 8 * Real.log (Real.sqrt 3 + 1) - 15 / 2 * Real.sqrt 3 -
      8 * Real.log (Real.sqrt 3 + 1) = -(15 / 2) * Real.sqrt 3 := by ring
  rw [hinner]
  have hmul : Real.sqrt (1 / 3) * (-(15 / 2) * Real.sqrt 3) =
      -(15 / 2) * (Real.sqrt (1 / 3) * Real.sqrt 3) := by ring
  rw [hmul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  norm_num

/-- Strict subcritical inequality `wilhelmChoiFig1aConst < 4 * Real.log 2` for the integration
constant through `(3, 1 / 2)`. -/
theorem wilhelmChoiFig1aConst_lt_four_mul_log_two :
    wilhelmChoiFig1aConst < 4 * Real.log 2 := by
  have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hexp : (27 / 8 : ℝ) ≤ Real.exp (3 / 2) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hexp_half 3
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    exact hp
  have hsqrt_ub : Real.sqrt 3 < 7 / 4 := by
    calc Real.sqrt 3 < Real.sqrt ((7 / 4) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 7 / 4 := Real.sqrt_sq (by norm_num)
  have hlog_ub : Real.log (Real.sqrt 3 + 1) < 3 / 2 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    linarith
  have hsqrt_lb : (8 / 5 : ℝ) < Real.sqrt 3 := by
    calc (8 / 5 : ℝ) = Real.sqrt ((8 / 5) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc_neg : wilhelmChoiFig1aConst < 0 := by
    rw [wilhelmChoiFig1aConst_def]
    linarith
  have hlog2_pos : 0 < 4 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos one_lt_two)
  linarith

/-- The hodograph curve `wilhelmChoiY wilhelmChoiFig1aConst` passing through `(3, 1 / 2)` is
strictly antitone on `[2, ∞)`. -/
theorem strictAntiOn_wilhelmChoiY_fig1aConst_Ici :
    StrictAntiOn (wilhelmChoiY wilhelmChoiFig1aConst) (Set.Ici 2) :=
  (strictAntiOn_wilhelmChoiY_Ici_iff wilhelmChoiFig1aConst).mpr
    wilhelmChoiFig1aConst_lt_four_mul_log_two.le

/-- Supercritical turning-point theorem (`c₁ > 4 * Real.log 2`): `wilhelmChoiY c₁` possesses a
unique interior turning point `x_turn > 2` and a unique zero crossing `x₀ > 2` satisfying
`2 < x_turn < x₀`, `wilhelmChoiY c₁ x_turn = 4 * x_turn > 8`, strict monotonicity on `[2, x_turn]`,
strict antitonicity on `[x_turn, ∞)`, and failure of both monotonicity and antitonicity on
`(2, x₀)`. -/
theorem exists_turningPoint_and_not_monotone_wilhelmChoiY_of_gt {c₁ : ℝ}
    (hc₁ : 4 * Real.log 2 < c₁) :
    ∃ x_turn x₀ : ℝ,
      2 < x_turn ∧
      x_turn < x₀ ∧
      deriv (wilhelmChoiY c₁) x_turn = 0 ∧
      (∀ x > 2, deriv (wilhelmChoiY c₁) x = 0 ↔ x = x_turn) ∧
      wilhelmChoiY c₁ x_turn = 4 * x_turn ∧
      8 < wilhelmChoiY c₁ x_turn ∧
      wilhelmChoiY c₁ x₀ = 0 ∧
      (∀ x > 2, wilhelmChoiY c₁ x = 0 ↔ x = x₀) ∧
      StrictMonoOn (wilhelmChoiY c₁) (Set.Icc 2 x_turn) ∧
      StrictAntiOn (wilhelmChoiY c₁) (Set.Ici x_turn) ∧
      ¬ AntitoneOn (wilhelmChoiY c₁) (Set.Ioo 2 x₀) ∧
      ¬ MonotoneOn (wilhelmChoiY c₁) (Set.Ioo 2 x₀) := by
  rcases exists_barrier_eq_of_gt hc₁ with ⟨x_turn, hx_turn, hbar⟩
  have hmono : StrictMonoOn (wilhelmChoiY c₁) (Set.Icc 2 x_turn) :=
    strictMonoOn_wilhelmChoiY_Icc_of_barrier_eq hx_turn hbar
  have hd_zero : deriv (wilhelmChoiY c₁) x_turn = 0 := by
    rw [(hasDerivAt_wilhelmChoiY c₁ hx_turn).deriv, hbar, sub_self, zero_div]
  have hd_iff : ∀ x > 2, deriv (wilhelmChoiY c₁) x = 0 ↔ x = x_turn := by
    intro x hx
    rw [(hasDerivAt_wilhelmChoiY c₁ hx).deriv]
    have hden : 0 < x * Real.sqrt (x * (x - 2)) :=
      mul_pos (by linarith) (Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith)))
    rw [div_eq_zero_iff, or_iff_left hden.ne', sub_eq_zero, ← hbar]
    exact ⟨fun h ↦ strictMonoOn_wilhelmChoiBarrier_Ici.injOn hx.le hx_turn.le h.symm,
      fun h ↦ h ▸ rfl⟩
  have hval_turn : wilhelmChoiY c₁ x_turn = 4 * x_turn := by
    have hs := hodograph_turningPoint_eq_sonic
      (isHodographODESolOn_wilhelmChoiY c₁).isHodographClearedODESolOn hx_turn hd_zero
    norm_num [Real.rpow_one] at hs
    exact hs
  have hgt_eight : 8 < wilhelmChoiY c₁ x_turn := by linarith
  have hanti : StrictAntiOn (wilhelmChoiY c₁) (Set.Ici x_turn) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici x_turn)
      ((continuousOn_wilhelmChoiY_Ici c₁).mono (Ici_subset_Ici.mpr hx_turn.le)) ?_
    rw [interior_Ici]
    intro x (hx : x_turn < x)
    have hx2 : 2 < x := hx_turn.trans hx
    rw [(hasDerivAt_wilhelmChoiY c₁ hx2).deriv]
    have hlt : c₁ < wilhelmChoiBarrier x := by
      rw [← hbar]
      exact strictMonoOn_wilhelmChoiBarrier_Ici hx_turn.le hx2.le hx
    have hden : 0 < x * Real.sqrt (x * (x - 2)) :=
      mul_pos (by linarith) (Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith)))
    exact div_neg_of_neg_of_pos (by linarith) hden
  have hev : ∀ᶠ x in Filter.atTop, wilhelmChoiY c₁ x < 0 ∧ x_turn < x :=
    ((tendsto_wilhelmChoiY_atTop_atBot c₁).eventually_lt_atBot 0).and
      (Filter.eventually_gt_atTop x_turn)
  rcases hev.exists with ⟨K, hK0, hK_gt⟩
  have hmem : (0 : ℝ) ∈ wilhelmChoiY c₁ '' Set.Icc x_turn K :=
    intermediate_value_Icc' hK_gt.le
      ((continuousOn_wilhelmChoiY_Ici c₁).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hx_turn.le)))
      ⟨hK0.le, by linarith⟩
  rcases hmem with ⟨x₀, hx₀_mem, hx₀_eq⟩
  have hx₀_gt : x_turn < x₀ := by
    refine lt_of_le_of_ne hx₀_mem.1 ?_
    rintro rfl
    linarith
  have hx₀_iff : ∀ x > 2, wilhelmChoiY c₁ x = 0 ↔ x = x₀ := by
    intro x hx
    refine ⟨fun hx0 ↦ ?_, fun h ↦ h ▸ hx₀_eq⟩
    have h_gt_turn : x_turn < x := by
      by_contra hle
      push Not at hle
      have hge8 : 8 < wilhelmChoiY c₁ x := by
        rw [← wilhelmChoiY_two c₁]
        exact hmono ⟨le_rfl, hx_turn.le⟩ ⟨hx.le, hle⟩ hx
      linarith
    exact hanti.injOn h_gt_turn.le hx₀_gt.le (hx0.trans hx₀_eq.symm)
  have hnot_anti : ¬ AntitoneOn (wilhelmChoiY c₁) (Set.Ioo 2 x₀) := by
    intro ha
    have ha_mem : (2 + x_turn) / 2 ∈ Set.Ioo 2 x₀ := ⟨by linarith, by linarith⟩
    have hxt_mem : x_turn ∈ Set.Ioo 2 x₀ := ⟨hx_turn, hx₀_gt⟩
    have hlt_a : (2 + x_turn) / 2 < x_turn := by linarith
    have hle := ha ha_mem hxt_mem hlt_a.le
    have hgt := hmono ⟨by linarith, hlt_a.le⟩ ⟨hx_turn.le, le_rfl⟩ hlt_a
    linarith
  have hnot_mono : ¬ MonotoneOn (wilhelmChoiY c₁) (Set.Ioo 2 x₀) := by
    intro hm
    have hxt_mem : x_turn ∈ Set.Ioo 2 x₀ := ⟨hx_turn, hx₀_gt⟩
    have hb_mem : (x_turn + x₀) / 2 ∈ Set.Ioo 2 x₀ := ⟨by linarith, by linarith⟩
    have hlt_b : x_turn < (x_turn + x₀) / 2 := by linarith
    have hle := hm hxt_mem hb_mem hlt_b.le
    have hgt := hanti (le_rfl : x_turn ∈ Set.Ici x_turn) hlt_b.le hlt_b
    linarith
  exact ⟨x_turn, x₀, hx_turn, hx₀_gt, hd_zero, hd_iff, hval_turn, hgt_eight, hx₀_eq, hx₀_iff,
    hmono, hanti, hnot_anti, hnot_mono⟩

/-- Integration constant
$c_1 = 8 \log\bigl(\sqrt{54 / 5} + \sqrt{44 / 5}\bigr) - 8\sqrt{27 / 22}$ selecting the Wilhelm-Choi
hodograph curve with zero crossing at $x_0 = 54 / 5$. -/
noncomputable def wilhelmChoiFig1bConst : ℝ :=
  8 * Real.log (Real.sqrt (54 / 5) + Real.sqrt (44 / 5)) - 8 * Real.sqrt (27 / 22)

/-- Explicit defining formula for `Papers.arxiv_1204_4386.wilhelmChoiFig1bConst`. -/
theorem wilhelmChoiFig1bConst_def :
    wilhelmChoiFig1bConst =
      8 * Real.log (Real.sqrt (54 / 5) + Real.sqrt (44 / 5)) - 8 * Real.sqrt (27 / 22) := rfl

/-- Exact zero-crossing identity `wilhelmChoiY wilhelmChoiFig1bConst (54 / 5) = 0` at
`x₀ = 54 / 5`. -/
theorem wilhelmChoiY_fig1bConst :
    wilhelmChoiY wilhelmChoiFig1bConst (54 / 5) = 0 := by
  rw [wilhelmChoiY_apply, wilhelmChoiFig1bConst_def]
  have hsub : (54 / 5 : ℝ) - 2 = 44 / 5 := by norm_num
  have hrat : (44 / 5 : ℝ) / (54 / 5) = 22 / 27 := by norm_num
  rw [hsub, hrat]
  have hinner : 8 * Real.log (Real.sqrt (54 / 5) + Real.sqrt (44 / 5)) - 8 * Real.sqrt (27 / 22) -
      8 * Real.log (Real.sqrt (54 / 5) + Real.sqrt (44 / 5)) = -8 * Real.sqrt (27 / 22) := by ring
  rw [hinner]
  have hmul : Real.sqrt (22 / 27) * (-8 * Real.sqrt (27 / 22)) =
      -8 * (Real.sqrt (22 / 27) * Real.sqrt (27 / 22)) := by ring
  rw [hmul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 22 / 27)]
  norm_num

/-- Strict supercritical inequality `4 * Real.log 2 < wilhelmChoiFig1bConst` placing the zero
crossing `x₀ = 54 / 5` strictly inside the non-monotone turning-point regime. -/
theorem four_mul_log_two_lt_wilhelmChoiFig1bConst :
    4 * Real.log 2 < wilhelmChoiFig1bConst := by
  have hexp_neg : (7 / 9 : ℝ) ≤ Real.exp (-(2 / 9)) := by
    linarith [Real.add_one_le_exp (-(2 / 9 : ℝ))]
  rw [Real.exp_neg] at hexp_neg
  have hexp_pos : 0 < Real.exp (2 / 9) := Real.exp_pos _
  have hexp29 : Real.exp (2 / 9) ≤ 9 / 7 := by
    have hmul := mul_le_mul_of_nonneg_right hexp_neg hexp_pos.le
    rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
    linarith
  have hexp10_9 : Real.exp (10 / 9) < 87 / 20 := by
    have hp := pow_le_pow_left₀ hexp_pos.le hexp29 5
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    linarith
  have hs27 : (23 / 10 : ℝ) < Real.sqrt (27 / 5) := by
    calc (23 / 10 : ℝ) = Real.sqrt ((23 / 10) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (27 / 5) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs22 : (41 / 20 : ℝ) < Real.sqrt (22 / 5) := by
    calc (41 / 20 : ℝ) = Real.sqrt ((41 / 20) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (22 / 5) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlog_lb : (10 / 9 : ℝ) < Real.log (Real.sqrt (27 / 5) + Real.sqrt (22 / 5)) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    linarith
  have hrad_ub : Real.sqrt (27 / 22) < 10 / 9 := by
    calc Real.sqrt (27 / 22) < Real.sqrt ((10 / 9) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 10 / 9 := Real.sqrt_sq (by norm_num)
  have hsplit54 : Real.sqrt (54 / 5) = Real.sqrt 2 * Real.sqrt (27 / 5) := by
    rw [show (54 / 5 : ℝ) = 2 * (27 / 5) by norm_num, Real.sqrt_mul (by norm_num)]
  have hsplit44 : Real.sqrt (44 / 5) = Real.sqrt 2 * Real.sqrt (22 / 5) := by
    rw [show (44 / 5 : ℝ) = 2 * (22 / 5) by norm_num, Real.sqrt_mul (by norm_num)]
  have hlog_split : Real.log (Real.sqrt (54 / 5) + Real.sqrt (44 / 5)) =
      Real.log 2 / 2 + Real.log (Real.sqrt (27 / 5) + Real.sqrt (22 / 5)) := by
    rw [hsplit54, hsplit44, ← mul_add,
      Real.log_mul (Real.sqrt_pos.mpr two_pos).ne' (by positivity),
      Real.log_sqrt two_pos.le]
  rw [wilhelmChoiFig1bConst_def, hlog_split]
  linarith

/-- Turning-point non-monotonicity for `x₀ = 54 / 5`: the hodograph curve
`wilhelmChoiY wilhelmChoiFig1bConst` vanishes at `54 / 5`, attains a strict maximum above `8` at an
interior turning point `x_turn ∈ (2, 54 / 5)`, and is neither antitone nor monotone on
`(2, 54 / 5)`. -/
theorem erratum_fig1b_turningPoint :
    ∃ x_turn ∈ Set.Ioo (2 : ℝ) (54 / 5),
      deriv (wilhelmChoiY wilhelmChoiFig1bConst) x_turn = 0 ∧
      8 < wilhelmChoiY wilhelmChoiFig1bConst x_turn ∧
      wilhelmChoiY wilhelmChoiFig1bConst (54 / 5) = 0 ∧
      ¬ AntitoneOn (wilhelmChoiY wilhelmChoiFig1bConst) (Set.Ioo 2 (54 / 5)) ∧
      ¬ MonotoneOn (wilhelmChoiY wilhelmChoiFig1bConst) (Set.Ioo 2 (54 / 5)) := by
  rcases exists_turningPoint_and_not_monotone_wilhelmChoiY_of_gt
      four_mul_log_two_lt_wilhelmChoiFig1bConst with
    ⟨x_turn, x₀, hx_turn, hlt, hd0, _, _, hgt8, _, hx₀_iff, _, _, hna, hnm⟩
  have hx₀_eq : (54 / 5 : ℝ) = x₀ :=
    (hx₀_iff (54 / 5) (by norm_num)).mp wilhelmChoiY_fig1bConst
  subst hx₀_eq
  exact ⟨x_turn, ⟨hx_turn, hlt⟩, hd0, hgt8, wilhelmChoiY_fig1bConst, hna, hnm⟩

/-! ### 4. Smooth Critical Separatrix (`c₁ = 4 * Real.log 2`) and Shock-Free Solution -/

/-- Global critical separatrix on `(0, ∞)` at `c₁ = 4 * Real.log 2`, gluing the subsonic branch
$8 + \sqrt{(2 - x) / x}\bigl(4\pi - 8 \arcsin(\sqrt{x / 2})\bigr)$ on `(0, 2)` to the critical
supersonic branch `wilhelmChoiY (4 * Real.log 2) x` on `[2, ∞)`. -/
noncomputable def wilhelmChoiSeparatrix (x : ℝ) : ℝ :=
  if x < 2 then
    8 + Real.sqrt ((2 - x) / x) * (4 * Real.pi - 8 * Real.arcsin (Real.sqrt (x / 2)))
  else
    wilhelmChoiY (4 * Real.log 2) x

/-- Explicit defining formula for `Papers.arxiv_1204_4386.wilhelmChoiSeparatrix`. -/
theorem wilhelmChoiSeparatrix_def :
    wilhelmChoiSeparatrix = fun x ↦
      if x < 2 then
        8 + Real.sqrt ((2 - x) / x) * (4 * Real.pi - 8 * Real.arcsin (Real.sqrt (x / 2)))
      else
        wilhelmChoiY (4 * Real.log 2) x := rfl

/-- Evaluation formula for `Papers.arxiv_1204_4386.wilhelmChoiSeparatrix`. -/
@[simp, grind =]
theorem wilhelmChoiSeparatrix_apply (x : ℝ) :
    wilhelmChoiSeparatrix x =
      if x < 2 then
        8 + Real.sqrt ((2 - x) / x) * (4 * Real.pi - 8 * Real.arcsin (Real.sqrt (x / 2)))
      else
        wilhelmChoiY (4 * Real.log 2) x := rfl

/-- Subsonic formula (`x < 2`) for `wilhelmChoiSeparatrix`. -/
theorem wilhelmChoiSeparatrix_of_lt {x : ℝ} (hx : x < 2) :
    wilhelmChoiSeparatrix x =
      8 + Real.sqrt ((2 - x) / x) * (4 * Real.pi - 8 * Real.arcsin (Real.sqrt (x / 2))) := by
  rw [wilhelmChoiSeparatrix_apply]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd hx hn

/-- Supersonic and sonic formula (`2 ≤ x`) for `wilhelmChoiSeparatrix`. -/
theorem wilhelmChoiSeparatrix_of_ge {x : ℝ} (hx : 2 ≤ x) :
    wilhelmChoiSeparatrix x = wilhelmChoiY (4 * Real.log 2) x := by
  rw [wilhelmChoiSeparatrix_apply]
  exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hx)

/-- Value `wilhelmChoiSeparatrix 2 = 8` at the sonic point `x = 2`. -/
@[simp high]
theorem wilhelmChoiSeparatrix_two : wilhelmChoiSeparatrix 2 = 8 := by
  rw [wilhelmChoiSeparatrix_of_ge le_rfl, wilhelmChoiY_two]

/-- Explicit derivative of `wilhelmChoiSeparatrix` on the subsonic interval `(0, 2)`. -/
theorem hasDerivAt_wilhelmChoiSeparatrix_of_lt {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2) :
    HasDerivAt wilhelmChoiSeparatrix
      (-(4 * Real.pi - 8 * Real.arcsin (Real.sqrt (x / 2)) + 4 * Real.sqrt (x * (2 - x))) /
        (x * Real.sqrt (x * (2 - x)))) x := by
  have h2x : 0 < 2 - x := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs2x : 0 < Real.sqrt (2 - x) := Real.sqrt_pos.mpr h2x
  have hhalf_pos : 0 < x / 2 := by linarith
  have hsqrt_half_pos : 0 < Real.sqrt (x / 2) := Real.sqrt_pos.mpr hhalf_pos
  have hsqrt_half_lt : Real.sqrt (x / 2) < 1 := by
    calc Real.sqrt (x / 2) < Real.sqrt (1 ^ 2) := Real.sqrt_lt_sqrt hhalf_pos.le (by linarith)
      _ = 1 := Real.sqrt_sq zero_le_one
  have hid : HasDerivAt (fun z : ℝ ↦ z) 1 x := hasDerivAt_id x
  have harcsin : HasDerivAt (fun z : ℝ ↦ Real.arcsin (Real.sqrt (z / 2)))
      (1 / (2 * (Real.sqrt x * Real.sqrt (2 - x)))) x := by
    have hd_sqrt : HasDerivAt (fun z : ℝ ↦ Real.sqrt (z / 2))
        ((1 / (2 * Real.sqrt (x / 2))) * (1 / 2)) x := by
      change HasDerivAt (Real.sqrt ∘ fun z : ℝ ↦ z / 2) _ x
      exact (Real.hasDerivAt_sqrt hhalf_pos.ne').comp x (hid.div_const 2)
    have h1_sub : 1 - Real.sqrt (x / 2) ^ 2 = (2 - x) / 2 := by
      rw [Real.sq_sqrt hhalf_pos.le]
      ring
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    change HasDerivAt (Real.arcsin ∘ fun z : ℝ ↦ Real.sqrt (z / 2)) _ x
    refine ((Real.hasDerivAt_arcsin (by linarith) hsqrt_half_lt.ne).comp x hd_sqrt).congr_deriv ?_
    rw [h1_sub, Real.sqrt_div h2x.le 2, Real.sqrt_div hx0.le 2]
    field_simp [hsx.ne', hs2x.ne', hs2_pos.ne']
    rw [Real.sq_sqrt two_pos.le]
  have hrad : HasDerivAt (fun z : ℝ ↦ Real.sqrt ((2 - z) / z))
      (-1 / (x * (Real.sqrt x * Real.sqrt (2 - x)))) x := by
    let q : ℝ → ℝ := fun z ↦ (2 - z) / z
    have hdiv : HasDerivAt q (-2 / x ^ 2) x := by
      refine (((hasDerivAt_const x 2).fun_sub hid).fun_div hid hx0.ne').congr_deriv ?_
      field_simp [hx0.ne']
      ring
    have hsqrt_q : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (q x))) (q x) :=
      Real.hasDerivAt_sqrt (div_pos h2x hx0).ne'
    refine (hsqrt_q.comp x hdiv).congr_deriv ?_
    dsimp only [q]
    rw [Real.sqrt_div h2x.le x]
    field_simp [hx0.ne', hsx.ne', hs2x.ne']
    rw [Real.sq_sqrt hx0.le]
  let S_left : ℝ → ℝ := fun z ↦
    8 + Real.sqrt ((2 - z) / z) * (4 * Real.pi - 8 * Real.arcsin (Real.sqrt (z / 2)))
  have hS_hd : HasDerivAt S_left
      (-(4 * Real.pi - 8 * Real.arcsin (Real.sqrt (x / 2)) + 4 * Real.sqrt (x * (2 - x))) /
        (x * Real.sqrt (x * (2 - x)))) x := by
    refine ((hrad.fun_mul ((hasDerivAt_const x (4 * Real.pi)).fun_sub
        (harcsin.const_mul 8))).const_add 8).congr_deriv ?_
    rw [Real.sqrt_div h2x.le x, Real.sqrt_mul hx0.le (2 - x)]
    set A := Real.arcsin (Real.sqrt (x / 2))
    set u := Real.sqrt x
    set w := Real.sqrt (2 - x)
    have hu_sq : u ^ 2 = x := Real.sq_sqrt hx0.le
    field_simp [hx0.ne', hsx.ne', hs2x.ne']
    ring_nf
    rw [hu_sq]
  have hev : S_left =ᶠ[𝓝 x] wilhelmChoiSeparatrix := by
    filter_upwards [Iio_mem_nhds hx2] with z hz
    exact (wilhelmChoiSeparatrix_of_lt hz).symm
  exact hS_hd.congr_of_eventuallyEq hev.symm

/-- Cleared-denominator hodograph ODE identity
`x * (x - 2) * deriv wilhelmChoiSeparatrix x = wilhelmChoiSeparatrix x - 4 * x` on `(0, 2)`. -/
theorem hodographDenom_zero_mul_deriv_wilhelmChoiSeparatrix_of_lt {x : ℝ}
    (hx0 : 0 < x) (hx2 : x < 2) :
    x * (x - 2) * deriv wilhelmChoiSeparatrix x = wilhelmChoiSeparatrix x - 4 * x := by
  have h2x : 0 < 2 - x := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs2x : 0 < Real.sqrt (2 - x) := Real.sqrt_pos.mpr h2x
  rw [(hasDerivAt_wilhelmChoiSeparatrix_of_lt hx0 hx2).deriv, wilhelmChoiSeparatrix_of_lt hx2,
    Real.sqrt_div h2x.le x, Real.sqrt_mul hx0.le (2 - x)]
  set A := Real.arcsin (Real.sqrt (x / 2))
  set u := Real.sqrt x
  set w := Real.sqrt (2 - x)
  have hw_sq : w ^ 2 = 2 - x := Real.sq_sqrt h2x.le
  field_simp [hx0.ne', hsx.ne', hs2x.ne']
  ring_nf
  rw [hw_sq]
  ring

/-- Strict negativity `deriv wilhelmChoiSeparatrix x < 0` on the subsonic interval `(0, 2)`. -/
theorem deriv_wilhelmChoiSeparatrix_neg_of_lt {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2) :
    deriv wilhelmChoiSeparatrix x < 0 := by
  have h2x : 0 < 2 - x := by linarith
  have hhalf_pos : 0 < x / 2 := by linarith
  have hsqrt_half_lt : Real.sqrt (x / 2) < 1 := by
    calc Real.sqrt (x / 2) < Real.sqrt (1 ^ 2) := Real.sqrt_lt_sqrt hhalf_pos.le (by linarith)
      _ = 1 := Real.sqrt_sq zero_le_one
  have harcsin_lt : Real.arcsin (Real.sqrt (x / 2)) < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr hsqrt_half_lt
  have hrad_pos : 0 < Real.sqrt (x * (2 - x)) := Real.sqrt_pos.mpr (mul_pos hx0 h2x)
  rw [(hasDerivAt_wilhelmChoiSeparatrix_of_lt hx0 hx2).deriv]
  exact div_neg_of_neg_of_pos (by linarith) (mul_pos hx0 hrad_pos)

private lemma pi_div_two_sub_arcsin_sqrt_one_sub_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.pi / 2 - Real.arcsin (Real.sqrt (1 - t ^ 2)) = Real.arcsin t := by
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
  have harc_nn : 0 ≤ Real.arcsin (Real.sqrt (1 - t ^ 2)) :=
    Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
  have harc_le : Real.arcsin (Real.sqrt (1 - t ^ 2)) ≤ Real.pi / 2 :=
    Real.arcsin_le_pi_div_two _
  have hsin : Real.sin (Real.pi / 2 - Real.arcsin (Real.sqrt (1 - t ^ 2))) = t := by
    rw [Real.sin_pi_div_two_sub, Real.cos_arcsin, Real.sq_sqrt h1t, sub_sub_cancel,
      Real.sqrt_sq ht0]
  have h := congr_arg Real.arcsin hsin
  rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)] at h

private lemma tendsto_prefactor_separatrix (s : Set ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ -4 * Real.sqrt 2 / Real.sqrt x) (nhdsWithin 2 s) (nhds (-4)) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hc : ContinuousAt (fun x : ℝ ↦ -4 * Real.sqrt 2 / Real.sqrt x) 2 :=
    continuousAt_const.div Real.continuous_sqrt.continuousAt hs2_pos.ne'
  have ht : Filter.Tendsto (fun x : ℝ ↦ -4 * Real.sqrt 2 / Real.sqrt x)
      (nhdsWithin 2 s) (nhds (-4 * Real.sqrt 2 / Real.sqrt 2)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have hval : -4 * Real.sqrt 2 / Real.sqrt 2 = -4 := by field_simp [hs2_pos.ne']
  rwa [hval] at ht

private lemma tendsto_slope_separatrix_left :
    Filter.Tendsto (slope wilhelmChoiSeparatrix 2) (nhdsWithin 2 (Set.Iio 2)) (nhds (-4)) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  let tL : ℝ → ℝ := fun x ↦ Real.sqrt ((2 - x) / 2)
  have htL_cont : Continuous tL :=
    Real.continuous_sqrt.comp ((continuous_const.sub continuous_id).div_const 2)
  have htL_tend : Filter.Tendsto tL (nhdsWithin 2 (Set.Iio 2)) (nhdsWithin 0 ({0}ᶜ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : tL 2 = 0 := by simp [tL]
      have ht : Filter.Tendsto tL (nhdsWithin 2 (Set.Iio 2)) (nhds (tL 2)) :=
        htL_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0] at ht
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 2)
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
  have harc0 : HasDerivAt Real.arcsin 1 0 := by
    simpa using Real.hasDerivAt_arcsin (by norm_num : (0 : ℝ) ≠ -1) (by norm_num : (0 : ℝ) ≠ 1)
  have hslope_arc : Filter.Tendsto (fun x ↦ slope Real.arcsin 0 (tL x))
      (nhdsWithin 2 (Set.Iio 2)) (nhds 1) :=
    (hasDerivAt_iff_tendsto_slope.mp harc0).comp htL_tend
  have hprod := (tendsto_prefactor_separatrix (Set.Iio 2)).mul hslope_arc
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT two_pos] with x ⟨hx0, hx2⟩
  have h2x : 0 < 2 - x := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have ht_pos : 0 < tL x := Real.sqrt_pos.mpr (by linarith)
  have ht_le : tL x ≤ 1 := by
    dsimp only [tL]
    calc Real.sqrt ((2 - x) / 2) ≤ Real.sqrt (1 ^ 2) :=
          (Real.sqrt_lt_sqrt (by linarith) (by linarith)).le
      _ = 1 := Real.sqrt_sq zero_le_one
  have ht_sq : 1 - tL x ^ 2 = x / 2 := by
    dsimp only [tL]
    rw [Real.sq_sqrt (by linarith)]
    ring
  have harc_eq : 4 * Real.pi - 8 * Real.arcsin (Real.sqrt (x / 2)) = 8 * Real.arcsin (tL x) := by
    have hid_arc := pi_div_two_sub_arcsin_sqrt_one_sub_sq ht_pos.le ht_le
    rw [ht_sq] at hid_arc
    linarith
  have hx_sub : x - 2 = -(2 * tL x ^ 2) := by
    have h2x_eq : 2 - x = 2 * tL x ^ 2 := by
      dsimp only [tL]
      rw [Real.sq_sqrt (by linarith)]
      ring
    linarith
  have hrad_eq : Real.sqrt ((2 - x) / x) = Real.sqrt 2 * tL x / Real.sqrt x := by
    dsimp only [tL]
    rw [Real.sqrt_div h2x.le x, Real.sqrt_div h2x.le 2]
    field_simp [hs2_pos.ne', hsx.ne']
  simp only [slope_def_field]
  rw [wilhelmChoiSeparatrix_of_lt hx2, wilhelmChoiSeparatrix_two, Real.arcsin_zero, sub_zero,
    sub_zero, harc_eq, hrad_eq, add_sub_cancel_left, hx_sub]
  field_simp [hsx.ne', ht_pos.ne']
  ring

private lemma tendsto_slope_separatrix_right :
    Filter.Tendsto (slope wilhelmChoiSeparatrix 2) (nhdsWithin 2 (Set.Ioi 2)) (nhds (-4)) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  let tR : ℝ → ℝ := fun x ↦ Real.sqrt ((x - 2) / 2)
  let g : ℝ → ℝ := fun t ↦ Real.log (t + Real.sqrt (1 + t ^ 2))
  have htR_cont : Continuous tR :=
    Real.continuous_sqrt.comp ((continuous_id.sub continuous_const).div_const 2)
  have htR_tend : Filter.Tendsto tR (nhdsWithin 2 (Set.Ioi 2)) (nhdsWithin 0 ({0}ᶜ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : tR 2 = 0 := by simp [tR]
      have ht : Filter.Tendsto tR (nhdsWithin 2 (Set.Ioi 2)) (nhds (tR 2)) :=
        htR_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0] at ht
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 2 < x)
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
  have hg0 : HasDerivAt g 1 0 := by
    have hd_sq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (0 + 2 * (0 : ℝ) ^ (2 - 1)) 0 :=
      (hasDerivAt_const 0 1).fun_add (hasDerivAt_pow 2 0)
    have hd_sqrt := (Real.hasDerivAt_sqrt (by norm_num : 1 + (0 : ℝ) ^ 2 ≠ 0)).comp 0 hd_sq
    have hd_sum := ((hasDerivAt_id (0 : ℝ)).fun_add hd_sqrt).log (by norm_num)
    exact hd_sum.congr_deriv (by norm_num)
  have hslope_g : Filter.Tendsto (fun x ↦ slope g 0 (tR x))
      (nhdsWithin 2 (Set.Ioi 2)) (nhds 1) :=
    (hasDerivAt_iff_tendsto_slope.mp hg0).comp htR_tend
  have hprod := (tendsto_prefactor_separatrix (Set.Ioi 2)).mul hslope_g
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx2 : 2 < x)
  have hx0 : 0 < x := by linarith
  have hx_sub_pos : 0 < x - 2 := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have ht_pos : 0 < tR x := Real.sqrt_pos.mpr (by linarith)
  have hg_zero : g 0 = 0 := by simp [g]
  have ht_sq1 : 1 + tR x ^ 2 = x / 2 := by
    dsimp only [tR]
    rw [Real.sq_sqrt (by linarith)]
    ring
  have hsum_eq : Real.sqrt x + Real.sqrt (x - 2) =
      Real.sqrt 2 * (tR x + Real.sqrt (1 + tR x ^ 2)) := by
    rw [ht_sq1]
    dsimp only [tR]
    rw [Real.sqrt_div hx_sub_pos.le 2, Real.sqrt_div hx0.le 2]
    field_simp [hs2_pos.ne']
    ring
  have hlog_eq : 4 * Real.log 2 - 8 * Real.log (Real.sqrt x + Real.sqrt (x - 2)) =
      -8 * g (tR x) := by
    dsimp only [g]
    have harg_pos : 0 < tR x + Real.sqrt (1 + tR x ^ 2) := by positivity
    rw [hsum_eq, Real.log_mul hs2_pos.ne' harg_pos.ne', Real.log_sqrt two_pos.le]
    ring
  have hx_sub_eq : x - 2 = 2 * tR x ^ 2 := by
    dsimp only [tR]
    rw [Real.sq_sqrt (by linarith)]
    ring
  have hrad_eq : Real.sqrt ((x - 2) / x) = Real.sqrt 2 * tR x / Real.sqrt x := by
    dsimp only [tR]
    rw [Real.sqrt_div hx_sub_pos.le x, Real.sqrt_div hx_sub_pos.le 2]
    field_simp [hs2_pos.ne', hsx.ne']
  simp only [slope_def_field]
  rw [wilhelmChoiSeparatrix_of_ge hx2.le, wilhelmChoiSeparatrix_two, wilhelmChoiY_apply,
    hg_zero, sub_zero, sub_zero, hlog_eq, hrad_eq, add_sub_cancel_left, hx_sub_eq]
  field_simp [hsx.ne', ht_pos.ne']
  ring

/-- Smooth sonic continuation: `wilhelmChoiSeparatrix` is differentiable at the sonic point `x = 2`
with exact derivative `deriv wilhelmChoiSeparatrix 2 = -4`. -/
theorem hasDerivAt_wilhelmChoiSeparatrix_two :
    HasDerivAt wilhelmChoiSeparatrix (-4) 2 := by
  rw [hasDerivAt_iff_tendsto_slope,
    show ({(2 : ℝ)}ᶜ : Set ℝ) = Set.Iio 2 ∪ Set.Ioi 2 by ext z; exact ne_iff_lt_or_gt,
    nhdsWithin_union, tendsto_sup]
  exact ⟨tendsto_slope_separatrix_left, tendsto_slope_separatrix_right⟩

/-- Global cleared-denominator hodograph solution: `wilhelmChoiSeparatrix` is differentiable at
every `x > 0` and satisfies `IsHodographClearedODESolOn 0 (Set.Ioi 0) wilhelmChoiSeparatrix` across
the sonic point `x = 2`. -/
theorem isHodographClearedODESolOn_wilhelmChoiSeparatrix :
    IsHodographClearedODESolOn 0 (Set.Ioi 0) wilhelmChoiSeparatrix := by
  intro x (hx0 : 0 < x)
  rcases lt_trichotomy x 2 with hx2 | rfl | hx2
  · refine ⟨(hasDerivAt_wilhelmChoiSeparatrix_of_lt hx0 hx2).differentiableAt, ?_⟩
    rw [hodographDenom_zero, hodographDenom_zero_mul_deriv_wilhelmChoiSeparatrix_of_lt hx0 hx2]
    norm_num [Real.rpow_one]
  · refine ⟨hasDerivAt_wilhelmChoiSeparatrix_two.differentiableAt, ?_⟩
    rw [hodographDenom_zero, wilhelmChoiSeparatrix_two]
    norm_num
  · have hev : wilhelmChoiY (4 * Real.log 2) =ᶠ[𝓝 x] wilhelmChoiSeparatrix := by
      filter_upwards [Ioi_mem_nhds hx2] with z (hz : 2 < z)
      exact (wilhelmChoiSeparatrix_of_ge hz.le).symm
    rcases (isHodographODESolOn_wilhelmChoiY (4 * Real.log 2)).isHodographClearedODESolOn x hx2 with
      ⟨hd, heq⟩
    refine ⟨hev.differentiableAt_iff.mp hd, ?_⟩
    rw [← hev.deriv_eq, wilhelmChoiSeparatrix_of_ge hx2.le]
    exact heq

/-- Global strict negativity `deriv wilhelmChoiSeparatrix x < 0` at every `x > 0`. -/
theorem deriv_wilhelmChoiSeparatrix_neg {x : ℝ} (hx : 0 < x) :
    deriv wilhelmChoiSeparatrix x < 0 := by
  rcases lt_trichotomy x 2 with hx2 | rfl | hx2
  · exact deriv_wilhelmChoiSeparatrix_neg_of_lt hx hx2
  · rw [hasDerivAt_wilhelmChoiSeparatrix_two.deriv]
    norm_num
  · have hev : wilhelmChoiY (4 * Real.log 2) =ᶠ[𝓝 x] wilhelmChoiSeparatrix := by
      filter_upwards [Ioi_mem_nhds hx2] with z (hz : 2 < z)
      exact (wilhelmChoiSeparatrix_of_ge hz.le).symm
    rw [← hev.deriv_eq, (hasDerivAt_wilhelmChoiY (4 * Real.log 2) hx2).deriv]
    have hbar : 4 * Real.log 2 < wilhelmChoiBarrier x := by
      rw [← wilhelmChoiBarrier_two]
      exact strictMonoOn_wilhelmChoiBarrier_Ici (le_rfl : (2 : ℝ) ∈ Set.Ici 2) hx2.le hx2
    have hden : 0 < x * Real.sqrt (x * (x - 2)) :=
      mul_pos hx (Real.sqrt_pos.mpr (mul_pos hx (by linarith)))
    exact div_neg_of_neg_of_pos (by linarith) hden

/-- Global strict antitonicity of `wilhelmChoiSeparatrix` on `(0, ∞)`. -/
theorem strictAntiOn_wilhelmChoiSeparatrix :
    StrictAntiOn wilhelmChoiSeparatrix (Set.Ioi 0) := by
  have hcont : ContinuousOn wilhelmChoiSeparatrix (Set.Ioi 0) := fun x hx ↦
    (isHodographClearedODESolOn_wilhelmChoiSeparatrix x hx).1.continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont ?_
  rw [isOpen_Ioi.interior_eq]
  exact fun x hx ↦ deriv_wilhelmChoiSeparatrix_neg hx

/-- Divergence `wilhelmChoiSeparatrix x → +∞` as `x → 0⁺`. -/
theorem tendsto_wilhelmChoiSeparatrix_zero_right :
    Filter.Tendsto wilhelmChoiSeparatrix (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hinv : Filter.Tendsto (fun x : ℝ ↦ x⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero
  let R := max 0 ((B - 8) / Real.pi)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1),
    hinv.eventually_ge_atTop ((R ^ 2 + 1) / 2)] with x ⟨hx0, hx1⟩ hx_inv
  rw [wilhelmChoiSeparatrix_of_lt (by linarith : x < 2)]
  have hhalf_le : Real.sqrt (x / 2) ≤ Real.sqrt (1 / 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have harc_le : Real.arcsin (Real.sqrt (x / 2)) ≤ Real.pi / 4 := by
    have hsin4 : Real.sqrt (1 / 2) = Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four, Real.sqrt_div zero_le_one 2, Real.sqrt_one]
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      field_simp [hs2_pos.ne']
      rw [Real.sq_sqrt two_pos.le]
    calc Real.arcsin (Real.sqrt (x / 2)) ≤ Real.arcsin (Real.sqrt (1 / 2)) :=
          Real.arcsin_le_arcsin hhalf_le
      _ = Real.arcsin (Real.sin (Real.pi / 4)) := by rw [hsin4]
      _ = Real.pi / 4 := Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hfactor_ge : 2 * Real.pi ≤ 4 * Real.pi - 8 * Real.arcsin (Real.sqrt (x / 2)) := by linarith
  have hR_nn : 0 ≤ R := le_max_left 0 _
  have hrad_ge : R ≤ Real.sqrt ((2 - x) / x) := by
    have hq : R ^ 2 ≤ (2 - x) / x := by
      have hdiv_eq : (2 - x) / x = 2 * x⁻¹ - 1 := by field_simp [hx0.ne']
      linarith
    rw [← Real.sqrt_sq hR_nn]
    exact Real.sqrt_le_sqrt hq
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hR_bound : (B - 8) / Real.pi ≤ R := le_max_right 0 _
  have hB_le : B - 8 ≤ R * Real.pi := (div_le_iff₀ hpi_pos).mp hR_bound
  nlinarith

/-- Unique zero crossing `x₀ > 0` of `wilhelmChoiSeparatrix`, satisfying `2 < x₀`. -/
theorem existsUnique_zero_wilhelmChoiSeparatrix :
    ∃! x₀ : ℝ, 0 < x₀ ∧ wilhelmChoiSeparatrix x₀ = 0 := by
  rcases existsUnique_zero_wilhelmChoiY_of_le (le_refl (4 * Real.log 2)) with
    ⟨x₀, ⟨hx₀_gt2, hx₀_zero⟩, hx₀_uniq⟩
  have hx₀_pos : 0 < x₀ := by linarith
  have hsep_zero : wilhelmChoiSeparatrix x₀ = 0 := by
    rw [wilhelmChoiSeparatrix_of_ge hx₀_gt2.le, hx₀_zero]
  refine ⟨x₀, ⟨hx₀_pos, hsep_zero⟩, fun x₁ ⟨hx₁_pos, hx₁_zero⟩ ↦ ?_⟩
  exact strictAntiOn_wilhelmChoiSeparatrix.injOn hx₁_pos hx₀_pos (hx₁_zero.trans hsep_zero.symm)

/-- Global positive shock-free classical self-similar solution at constant thermal conductivity
(`ω = 0`): inverting `wilhelmChoiSeparatrix` yields a continuous strictly antitone profile
`F : ℝ → ℝ` on `[0, ∞)` with `∀ y ≥ 0, 0 < F y`, `2 < F 0`, and `F(y) → 0` as `y → +∞` such that
`fun η ↦ F (η ^ 2)` is everywhere continuous and differentiable on `ℝ`, and the associated
self-similar temperature and heat-flux fields
`(selfSimTemp 1 (1 / 2) (fun η ↦ F (η ^ 2)),
  selfSimFlux (3 / 2) (1 / 2) (coupledFlux 0 (fun η ↦ F (η ^ 2))))`
are continuous, everywhere differentiable, strictly positive on `(0, ∞) × (0, ∞)`, and solve
`IsHyperbolicHeatSolOn 0 1 (Set.Ioi 0 ×ˢ Set.Ioi 0)` without any shock discontinuity. -/
theorem exists_smooth_positive_selfSim_zero :
    ∃ F : ℝ → ℝ,
      ContinuousOn F (Set.Ici 0) ∧
      StrictAntiOn F (Set.Ici 0) ∧
      (∀ y ≥ 0, 0 < F y) ∧
      2 < F 0 ∧
      Filter.Tendsto F Filter.atTop (nhds 0) ∧
      Continuous (fun η ↦ F (η ^ 2)) ∧
      Differentiable ℝ (fun η ↦ F (η ^ 2)) ∧
      ContinuousOn (selfSimTemp 1 (1 / 2) (fun η ↦ F (η ^ 2))) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      ContinuousOn (selfSimFlux (3 / 2) (1 / 2) (coupledFlux 0 (fun η ↦ F (η ^ 2))))
        (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      (∀ p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0,
        DifferentiableAt ℝ (selfSimTemp 1 (1 / 2) (fun η ↦ F (η ^ 2))) p ∧
        DifferentiableAt ℝ (selfSimFlux (3 / 2) (1 / 2) (coupledFlux 0 (fun η ↦ F (η ^ 2)))) p) ∧
      (∀ p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0,
        0 < selfSimTemp 1 (1 / 2) (fun η ↦ F (η ^ 2)) p ∧
        0 < selfSimFlux (3 / 2) (1 / 2) (coupledFlux 0 (fun η ↦ F (η ^ 2))) p) ∧
      IsHyperbolicHeatSolOn 0 1 (Set.Ioi 0 ×ˢ Set.Ioi 0)
        (selfSimTemp 1 (1 / 2) (fun η ↦ F (η ^ 2)))
        (selfSimFlux (3 / 2) (1 / 2) (coupledFlux 0 (fun η ↦ F (η ^ 2)))) := by
  rcases (existsUnique_zero_wilhelmChoiY_of_le (le_refl (4 * Real.log 2))).exists with
    ⟨x_sep, hx_sep_gt2, hY_sep⟩
  have hx_sep_pos : 0 < x_sep := by linarith
  have hsep_zero : wilhelmChoiSeparatrix x_sep = 0 := by
    rw [wilhelmChoiSeparatrix_of_ge hx_sep_gt2.le, hY_sep]
  have hsep_cont : ContinuousOn wilhelmChoiSeparatrix (Set.Ioc 0 x_sep) := fun x hx ↦
    (isHodographClearedODESolOn_wilhelmChoiSeparatrix x hx.1).1.continuousAt.continuousWithinAt
  have hsep_anti : StrictAntiOn wilhelmChoiSeparatrix (Set.Ioc 0 x_sep) :=
    strictAntiOn_wilhelmChoiSeparatrix.mono Ioc_subset_Ioi_self
  rcases exists_strictAntiOn_inverse_Ioc_atTop hx_sep_pos hsep_cont hsep_anti hsep_zero
      tendsto_wilhelmChoiSeparatrix_zero_right with
    ⟨F, hF_cont, hF_anti, hF_maps, hF_maps_open, _, hF_right, hF0, hF_tend⟩
  have hF_pos : ∀ y ≥ 0, 0 < F y := fun y hy ↦ (hF_maps hy).1
  have hF0_gt2 : 2 < F 0 := hF0 ▸ hx_sep_gt2
  have hF_ode : IsDirectYODESolOn 0 (Set.Ioi 0) F :=
    isDirectYODESolOn_of_isHodographClearedODESolOn_of_inv (by norm_num) isOpen_Ioi
      (hF_maps_open.mono_right Ioo_subset_Ioi_self)
      (hF_right.mono Ioi_subset_Ici_self)
      (hF_cont.mono Ioi_subset_Ici_self)
      isHodographClearedODESolOn_wilhelmChoiSeparatrix
      fun x hx ↦ (deriv_wilhelmChoiSeparatrix_neg hx).ne
  have hf_diff : Differentiable ℝ (fun η ↦ F (η ^ 2)) := by
    intro η
    by_cases hη : η = 0
    · subst hη
      have hd0 : HasDerivAt (fun η ↦ F (η ^ 2)) 0 0 := by
        rw [hasDerivAt_iff_tendsto_slope]
        have hsq_tend : Filter.Tendsto (fun s : ℝ ↦ s ^ 2) (nhdsWithin 0 ({0}ᶜ))
            (nhdsWithin 0 (Set.Ici 0)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
              nhdsWithin_le_nhds
          · filter_upwards with s
            exact sq_nonneg s
        have hF_at_0 : Filter.Tendsto F (nhdsWithin 0 (Set.Ici 0)) (nhds x_sep) :=
          hF0 ▸ hF_cont 0 (le_refl 0)
        have hFs_tend : Filter.Tendsto (fun s : ℝ ↦ F (s ^ 2)) (nhdsWithin 0 ({0}ᶜ))
            (nhdsWithin x_sep ({x_sep}ᶜ)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨hF_at_0.comp hsq_tend, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
          have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
          exact (hF_maps_open hs2).2.ne
        have hd_sep := (isHodographClearedODESolOn_wilhelmChoiSeparatrix x_sep hx_sep_pos).1
        have hd_sep_ne : deriv wilhelmChoiSeparatrix x_sep ≠ 0 :=
          (deriv_wilhelmChoiSeparatrix_neg hx_sep_pos).ne
        have hslope_sep : Filter.Tendsto
            (fun s : ℝ ↦ slope wilhelmChoiSeparatrix x_sep (F (s ^ 2)))
            (nhdsWithin 0 ({0}ᶜ)) (nhds (deriv wilhelmChoiSeparatrix x_sep)) :=
          (hasDerivAt_iff_tendsto_slope.mp hd_sep.hasDerivAt).comp hFs_tend
        have hid0 : Filter.Tendsto (fun s : ℝ ↦ s) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        have hprod := hid0.mul (hslope_sep.inv₀ hd_sep_ne)
        rw [zero_mul] at hprod
        refine hprod.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
        have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
        have hFs_ne : F (s ^ 2) - x_sep ≠ 0 := sub_ne_zero.mpr (hF_maps_open hs2).2.ne
        have hYFs : wilhelmChoiSeparatrix (F (s ^ 2)) = s ^ 2 := hF_right hs2.le
        simp only [slope_def_field]
        rw [zero_pow two_ne_zero, sub_zero, hF0, hYFs, hsep_zero, sub_zero]
        field_simp [hs, hFs_ne]
      exact hd0.differentiableAt
    · have hs2 : 0 < η ^ 2 := sq_pos_of_ne_zero hη
      let sq : ℝ → ℝ := fun s ↦ s ^ 2
      have hsq_diff : DifferentiableAt ℝ sq η := differentiableAt_pow 2
      have hF_sq : DifferentiableAt ℝ F (sq η) := (hF_ode (η ^ 2) hs2).1
      exact hF_sq.comp η hsq_diff
  have hf_cont : Continuous (fun η ↦ F (η ^ 2)) := hf_diff.continuous
  set T := selfSimTemp 1 (1 / 2) (fun η ↦ F (η ^ 2))
  set q := selfSimFlux (3 / 2) (1 / 2) (coupledFlux 0 (fun η ↦ F (η ^ 2)))
  have hTq_diff : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ T p ∧ DifferentiableAt ℝ q p := by
    intro p ⟨hr, ht⟩
    have ht_half_pos : 0 < p.2 ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
    have hd_rpow : ∀ c : ℝ, DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.2 ^ c) p := fun c ↦ by
      have hc := (Real.differentiableAt_rpow_const_of_ne c ht.ne').comp p differentiableAt_snd
      exact hc
    have hd_inv_half : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ (z.2 ^ (1 / 2 : ℝ))⁻¹) p := by
      have hc := (differentiableAt_inv ht_half_pos.ne').comp p (hd_rpow (1 / 2))
      exact hc
    have hd_var : DifferentiableAt ℝ (simVar (1 / 2)) p := by
      rw [simVar_def]
      simpa only [div_eq_mul_inv] using differentiableAt_fst.fun_mul hd_inv_half
    have hd_fvar : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ F (simVar (1 / 2) z ^ 2)) p := by
      have hc := (hf_diff (simVar (1 / 2) p)).comp p hd_var
      exact hc
    have hd_T : DifferentiableAt ℝ T p := by
      dsimp only [T]
      rw [selfSimTemp_def]
      exact (hd_rpow (-1)).fun_mul hd_fvar
    have hd_gvar : DifferentiableAt ℝ
        (fun z : ℝ × ℝ ↦ coupledFlux 0 (fun η ↦ F (η ^ 2)) (simVar (1 / 2) z)) p := by
      simp_rw [coupledFlux_apply]
      exact (hd_var.const_mul (simBeta 0)).fun_mul hd_fvar
    have hd_q : DifferentiableAt ℝ q p := by
      dsimp only [q]
      rw [selfSimFlux_def]
      exact (hd_rpow (-(3 / 2))).fun_mul hd_gvar
    exact ⟨hd_T, hd_q⟩
  have hT_cont : ContinuousOn T (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    fun p hp ↦ (hTq_diff p hp).1.continuousAt.continuousWithinAt
  have hq_cont : ContinuousOn q (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    fun p hp ↦ (hTq_diff p hp).2.continuousAt.continuousWithinAt
  have hTq_pos : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), 0 < T p ∧ 0 < q p := by
    intro p ⟨hr, ht⟩
    have hη_pos : 0 < simVar (1 / 2) p := by
      rw [simVar_apply]
      exact div_pos hr (Real.rpow_pos_of_pos ht _)
    have hFη_pos : 0 < F (simVar (1 / 2) p ^ 2) := hF_pos _ (sq_nonneg _)
    refine ⟨?_, ?_⟩
    · dsimp only [T]
      rw [selfSimTemp_apply]
      exact mul_pos (Real.rpow_pos_of_pos ht _) hFη_pos
    · dsimp only [q]
      rw [selfSimFlux_apply, coupledFlux_apply, simBeta_zero]
      exact mul_pos (Real.rpow_pos_of_pos ht _)
        (mul_pos (mul_pos (by norm_num) hη_pos) hFη_pos)
  have himg_sub : (fun η : ℝ ↦ η ^ 2) '' Set.Ioi 0 ⊆ Set.Ioi 0 := by
    rintro _ ⟨η, hη, rfl⟩
    exact sq_pos_of_pos hη
  have hpde := isHyperbolicHeatSolOn_of_isDirectYODESolOn (ω := 0) (I := Set.Ioi 0)
    (by norm_num) Subset.rfl (hF_ode.mono himg_sub)
  rw [simEps_zero, simAlpha_zero, simBeta_zero, simDelta_zero] at hpde
  have hdom_eq : {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) | simVar (1 / 2) p ∈ Set.Ioi 0} =
      Set.Ioi 0 ×ˢ Set.Ioi 0 := by
    ext p
    refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, ?_⟩⟩
    rw [simVar_apply]
    exact div_pos hp.1 (Real.rpow_pos_of_pos hp.2 _)
  rw [hdom_eq] at hpde
  exact ⟨F, hF_cont, hF_anti, hF_pos, hF0_gt2, hF_tend, hf_cont, hf_diff, hT_cont, hq_cont,
    hTq_diff, hTq_pos, hpde⟩

end Papers.arxiv_1204_4386

end

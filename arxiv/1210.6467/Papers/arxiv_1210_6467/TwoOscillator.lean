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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_1210_6467.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Section 2: Interaction Function and Two-Oscillator Desynchronization

Formalization of the two-oscillator analysis from Section 2 (`PLASub.tex:202-270`) of Borresen
and Broomhead, *"Desynchronizing Networks Using Phase Resetting"* (`arXiv:1210.6467v2`), proving:

1. **Exponential bounds, domain positivity, and elementary identities** (`eqn:IntFun`):
   `exp_two_gt_seven`, `exp_two_lt_eight`, `exp_neg_two_lt_one_seventh`,
   `interactionFn_denom_pos`, `interactionFn_denom_pos_of_Icc`,
   `interactionFn_denom_pos_of_unit`, `interactionFn_zero`, `interactionFn_one`,
   `interactionFn_half`, `interactionFn_one_sub`.
2. **Smoothness, strict monotonicity, concavity on $[0, 1/2]$, fixed points, and stability**:
   `hasDerivAt_interactionFn`, `deriv_interactionFn_pos`, `strictMonoOn_interactionFn`,
   `interactionFn_mapsTo_Icc`, `interactionFn_mapsTo_Ioo`,
   `one_lt_deriv_interactionFn_zero`, `one_lt_deriv_interactionFn_one`,
   `deriv_interactionFn_half`, `lt_interactionFn_of_Ioo_zero_half`,
   `interactionFn_lt_of_Ioo_half_one`, `interactionFn_fixed_iff`, `tendsto_iterate_interactionFn`.
3. **Two-oscillator torus flow reduction and globally attracting period-2 orbit** (`eqn:Diff2`):
   `twoOscFlow_sub_invariant`, `twoOscHitTime_pos`, `twoOscFirstReturn_mapsTo_Ico`,
   `twoOscFirstReturn_diff_eq`, `twoOscDiffMap_half`, `twoOscDiffMap_neg_half`,
   `twoOscDiffMap_iterate_two_half`, `twoOscDiffMap_iterate_two_neg_half`,
   `twoOscDiffMap_fixed_iff`, `twoOscDiffMap_iterate_two_of_pos`,
   `twoOscDiffMap_iterate_two_of_neg`, `twoOscDiffMap_zero_unstable`,
   `tendsto_twoOscDiffMap_even_of_pos`, `tendsto_twoOscDiffMap_even_of_neg`.

## Main declarations

- `Papers.arxiv_1210_6467.exp_two_gt_seven`,
  `Papers.arxiv_1210_6467.exp_two_lt_eight`,
  `Papers.arxiv_1210_6467.exp_neg_two_lt_one_seventh`
- `Papers.arxiv_1210_6467.interactionFn_denom_pos`,
  `Papers.arxiv_1210_6467.interactionFn_denom_pos_of_Icc`,
  `Papers.arxiv_1210_6467.interactionFn_denom_pos_of_unit`,
  `Papers.arxiv_1210_6467.interactionFn_zero`,
  `Papers.arxiv_1210_6467.interactionFn_one`,
  `Papers.arxiv_1210_6467.interactionFn_half`,
  `Papers.arxiv_1210_6467.interactionFn_one_sub`
- `Papers.arxiv_1210_6467.hasDerivAt_interactionFn`,
  `Papers.arxiv_1210_6467.strictMonoOn_interactionFn`,
  `Papers.arxiv_1210_6467.interactionFn_fixed_iff`,
  `Papers.arxiv_1210_6467.tendsto_iterate_interactionFn`
- `Papers.arxiv_1210_6467.twoOscFirstReturn_mapsTo_Ico`,
  `Papers.arxiv_1210_6467.twoOscFirstReturn_diff_eq`,
  `Papers.arxiv_1210_6467.twoOscDiffMap_fixed_iff`,
  `Papers.arxiv_1210_6467.tendsto_twoOscDiffMap_even_of_pos`,
  `Papers.arxiv_1210_6467.tendsto_twoOscDiffMap_even_of_neg`

## Source correspondence

- `PLASub.tex`:
  - `eqn:IntFun` (`PLASub.tex:202-217`, `fig:IntFun`): `interactionFn` positivity, symmetry,
    derivatives, concavity on $[0, 1/2]$, fixed-point classification, and convergence to $1/2$.
  - `sec:basic` (`PLASub.tex:221-270`, `eqn:Diff2`, `fig:Map2`): two-oscillator torus return
    reduction and global convergence of `twoOscDiffMap^[2*n]` to $\pm 1/2$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1210_6467

/-! ### Exponential bounds, positivity, and symmetry of `interactionFn` -/

/-- Numerical lower bound $e^2 > 7$. -/
theorem exp_two_gt_seven : (7 : ℝ) < Real.exp 2 := by
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

/-- Numerical upper bound $e^2 < 8$. -/
theorem exp_two_lt_eight : Real.exp 2 < 8 := by
  have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have h1pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

/-- Numerical upper bound $e^{-2} < 1 / 7$. -/
theorem exp_neg_two_lt_one_seventh : Real.exp (-2) < 1 / 7 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
  simpa using exp_two_gt_seven

/-- Positivity of both logarithmic arguments inside `interactionFn x` on the maximal domain
$-1/(e^2 - 1) < x < 1/(1 - e^{-2})$. -/
theorem interactionFn_denom_pos {x : ℝ} (hx0 : -(1 / (Real.exp 2 - 1)) < x)
    (hx1 : x < 1 / (1 - Real.exp (-2))) :
    0 < 1 + (Real.exp 2 - 1) * x ∧ 0 < 1 + (Real.exp (-2) - 1) * x := by
  have he2 : (1 : ℝ) < Real.exp 2 := lt_trans (by norm_num) exp_two_gt_seven
  have hem2 : Real.exp (-2) < 1 := lt_trans exp_neg_two_lt_one_seventh (by norm_num)
  have hden1 : 0 < Real.exp 2 - 1 := sub_pos.mpr he2
  have hden2 : 0 < 1 - Real.exp (-2) := sub_pos.mpr hem2
  have hx0' : -1 < (Real.exp 2 - 1) * x := by
    have hmul := mul_lt_mul_of_pos_left hx0 hden1
    have hsimp : (Real.exp 2 - 1) * -(1 / (Real.exp 2 - 1)) = -1 := by field_simp [hden1.ne']
    linarith
  have hx1' : (1 - Real.exp (-2)) * x < 1 := by
    have hmul := mul_lt_mul_of_pos_left hx1 hden2
    have hsimp : (1 - Real.exp (-2)) * (1 / (1 - Real.exp (-2))) = 1 := by field_simp [hden2.ne']
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Positivity of both logarithmic arguments inside `interactionFn x` for $x \in [-1/7, 8/7]$. -/
theorem interactionFn_denom_pos_of_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 / 7 : ℝ) (8 / 7)) :
    0 < 1 + (Real.exp 2 - 1) * x ∧ 0 < 1 + (Real.exp (-2) - 1) * x := by
  have h8 : Real.exp 2 < 8 := exp_two_lt_eight
  have h18 : (1 / 8 : ℝ) < Real.exp (-2) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 2)]
    simpa using h8
  have hx0 : -(1 / (Real.exp 2 - 1)) < x := by
    have hpos : (0 : ℝ) < Real.exp 2 - 1 := by linarith [exp_two_gt_seven]
    have hbound : -(1 / (Real.exp 2 - 1)) < (-1 / 7 : ℝ) := by
      rw [show (-1 / 7 : ℝ) = -(1 / 7) by norm_num, neg_lt_neg_iff,
        div_lt_div_iff₀ (by norm_num) hpos]
      linarith
    exact lt_of_lt_of_le hbound hx.1
  have hx1 : x < 1 / (1 - Real.exp (-2)) := by
    have hpos : (0 : ℝ) < 1 - Real.exp (-2) := by linarith [exp_neg_two_lt_one_seventh]
    have hbound : (8 / 7 : ℝ) < 1 / (1 - Real.exp (-2)) := by
      rw [div_lt_div_iff₀ (by norm_num) hpos]
      linarith
    exact lt_of_le_of_lt hx.2 hbound
  exact interactionFn_denom_pos hx0 hx1

/-- Positivity of both logarithmic arguments inside `interactionFn x` for $x \in [0, 1]$. -/
theorem interactionFn_denom_pos_of_unit {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 + (Real.exp 2 - 1) * x ∧ 0 < 1 + (Real.exp (-2) - 1) * x :=
  interactionFn_denom_pos_of_Icc ⟨le_trans (by norm_num) hx.1, le_trans hx.2 (by norm_num)⟩

private lemma denom_one_sub_pos (x : ℝ) :
    1 + (Real.exp 2 - 1) * (1 - x) = Real.exp 2 * (1 + (Real.exp (-2) - 1) * x) := by
  rw [Real.exp_neg]; field_simp [(Real.exp_pos 2).ne']; ring

private lemma denom_one_sub_neg (x : ℝ) :
    1 + (Real.exp (-2) - 1) * (1 - x) = Real.exp (-2) * (1 + (Real.exp 2 - 1) * x) := by
  rw [Real.exp_neg]; field_simp [(Real.exp_pos 2).ne']; ring

/-- Fixed point `interactionFn 0 = 0`. -/
@[simp]
theorem interactionFn_zero : interactionFn 0 = 0 := by
  rw [interactionFn_def]; simp

/-- Fixed point `interactionFn 1 = 1`. -/
@[simp]
theorem interactionFn_one : interactionFn 1 = 1 := by
  rw [interactionFn_def]
  rw [show 1 + (Real.exp 2 - 1) * (1 : ℝ) = Real.exp 2 by ring,
    show 1 + (Real.exp (-2) - 1) * (1 : ℝ) = Real.exp (-2) by ring,
    Real.log_exp, Real.log_exp]
  ring

/-- Odd reflection symmetry $f(1 - x) = 1 - f(x)$ on $[0, 1]$. -/
theorem interactionFn_one_sub {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    interactionFn (1 - x) = 1 - interactionFn x := by
  have hpos := interactionFn_denom_pos_of_unit hx
  rw [interactionFn_def, interactionFn_def, denom_one_sub_pos x, denom_one_sub_neg x,
    Real.log_mul (Real.exp_pos 2).ne' hpos.2.ne',
    Real.log_mul (Real.exp_pos (-2)).ne' hpos.1.ne', Real.log_exp, Real.log_exp]
  ring

/-- Fixed point `interactionFn (1 / 2) = 1 / 2`. -/
theorem interactionFn_half : interactionFn (1 / 2) = 1 / 2 := by
  have h := interactionFn_one_sub (x := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

/-! ### Derivative, strict monotonicity, and concavity of `interactionFn` -/

private lemma denom_prod_identity (x : ℝ) :
    (1 + (Real.exp 2 - 1) * x) * (Real.exp 2 - (Real.exp 2 - 1) * x) =
      Real.exp 2 + (Real.exp 2 - 1) ^ 2 * x * (1 - x) := by ring

private lemma denom_neg_eq (x : ℝ) :
    1 + (Real.exp (-2) - 1) * x = Real.exp (-2) * (Real.exp 2 - (Real.exp 2 - 1) * x) := by
  rw [Real.exp_neg]; field_simp [(Real.exp_pos 2).ne']; ring

private lemma hasDerivAt_interactionFn_of_denom_pos {x : ℝ}
    (h1 : 0 < 1 + (Real.exp 2 - 1) * x) (h2 : 0 < 1 + (Real.exp (-2) - 1) * x) :
    HasDerivAt interactionFn
      ((Real.exp 2 - 1) * (Real.exp 2 + 1) /
        (4 * (1 + (Real.exp 2 - 1) * x) * (Real.exp 2 - (Real.exp 2 - 1) * x))) x := by
  have hd1 : HasDerivAt (fun y : ℝ ↦ 1 + (Real.exp 2 - 1) * y) (Real.exp 2 - 1) x := by
    simpa using ((hasDerivAt_id x).const_mul (Real.exp 2 - 1)).const_add 1
  have hd2 : HasDerivAt (fun y : ℝ ↦ 1 + (Real.exp (-2) - 1) * y) (Real.exp (-2) - 1) x := by
    simpa using ((hasDerivAt_id x).const_mul (Real.exp (-2) - 1)).const_add 1
  have hcomb := ((hd1.log h1.ne').sub (hd2.log h2.ne')).const_mul (1 / 4 : ℝ)
  have hfn : interactionFn = fun y : ℝ ↦ (1 / 4 : ℝ) *
      (Real.log (1 + (Real.exp 2 - 1) * y) - Real.log (1 + (Real.exp (-2) - 1) * y)) :=
    funext interactionFn_def
  have h2' : 0 < Real.exp 2 - (Real.exp 2 - 1) * x := by
    have heq := denom_neg_eq x
    have hep : 0 < Real.exp (-2) := Real.exp_pos (-2)
    nlinarith
  rw [hfn]
  convert hcomb using 1
  rw [denom_neg_eq x, Real.exp_neg]
  have h1ne : 1 + (Real.exp 2 - 1) * x ≠ 0 := h1.ne'
  have h2ne : Real.exp 2 - (Real.exp 2 - 1) * x ≠ 0 := h2'.ne'
  have hep : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
  field_simp [h1ne, h2ne, hep]; ring

/-- Exact derivative of `interactionFn` on $[0, 1]$ (`eqn:IntFun`). -/
theorem hasDerivAt_interactionFn {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt interactionFn
      ((Real.exp 2 - 1) * (Real.exp 2 + 1) /
        (4 * (1 + (Real.exp 2 - 1) * x) * (Real.exp 2 - (Real.exp 2 - 1) * x))) x := by
  have hpos := interactionFn_denom_pos_of_unit hx
  exact hasDerivAt_interactionFn_of_denom_pos hpos.1 hpos.2

private lemma interactionFn_continuousOn_Icc : ContinuousOn interactionFn (Set.Icc (0 : ℝ) 1) :=
  fun _ hx ↦ (hasDerivAt_interactionFn hx).continuousAt.continuousWithinAt

/-- Positivity of `deriv interactionFn x` on $[0, 1]$. -/
theorem deriv_interactionFn_pos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < deriv interactionFn x := by
  rw [(hasDerivAt_interactionFn hx).deriv]
  have hpos := interactionFn_denom_pos_of_unit hx
  have he2 : (1 : ℝ) < Real.exp 2 := lt_trans (by norm_num) exp_two_gt_seven
  have hdiff : 0 < Real.exp 2 - 1 := sub_pos.mpr he2
  have h2' : 0 < Real.exp 2 - (Real.exp 2 - 1) * x := by
    have heq := denom_neg_eq x
    have hep : 0 < Real.exp (-2) := Real.exp_pos (-2)
    nlinarith
  exact div_pos (mul_pos hdiff (by linarith)) (mul_pos (mul_pos (by norm_num) hpos.1) h2')

/-- `interactionFn` is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_interactionFn : StrictMonoOn interactionFn (Set.Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) interactionFn_continuousOn_Icc ?_
  intro x hx; rw [interior_Icc] at hx; exact deriv_interactionFn_pos (Set.Ioo_subset_Icc_self hx)

/-- `interactionFn` maps $[0, 1]$ into $[0, 1]$. -/
theorem interactionFn_mapsTo_Icc : Set.MapsTo interactionFn (Set.Icc (0 : ℝ) 1) (Set.Icc 0 1) := by
  intro x hx
  refine ⟨?_, ?_⟩
  · rw [← interactionFn_zero]
    exact strictMonoOn_interactionFn.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1
  · rw [← interactionFn_one]
    exact strictMonoOn_interactionFn.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2

/-- `interactionFn` maps $(0, 1)$ into $(0, 1)$. -/
theorem interactionFn_mapsTo_Ioo : Set.MapsTo interactionFn (Set.Ioo (0 : ℝ) 1) (Set.Ioo 0 1) := by
  intro x hx
  refine ⟨?_, ?_⟩
  · rw [← interactionFn_zero]
    exact strictMonoOn_interactionFn ⟨le_rfl, zero_le_one⟩ (Set.Ioo_subset_Icc_self hx) hx.1
  · rw [← interactionFn_one]
    exact strictMonoOn_interactionFn (Set.Ioo_subset_Icc_self hx) ⟨zero_le_one, le_rfl⟩ hx.2

/-- Instability of the synchronous fixed point $x = 0$: $f'(0) > 1$. -/
theorem one_lt_deriv_interactionFn_zero : 1 < deriv interactionFn 0 := by
  have hd := (hasDerivAt_interactionFn ⟨le_rfl, zero_le_one⟩).deriv
  have hval : (Real.exp 2 - 1) * (Real.exp 2 + 1) /
      (4 * (1 + (Real.exp 2 - 1) * 0) * (Real.exp 2 - (Real.exp 2 - 1) * 0)) =
      (Real.exp 2 - 1) * (Real.exp 2 + 1) / (4 * Real.exp 2) := by ring
  rw [hd, hval, lt_div_iff₀ (by positivity)]
  nlinarith [exp_two_gt_seven]

/-- Instability at $x = 1$: $f'(1) > 1$. -/
theorem one_lt_deriv_interactionFn_one : 1 < deriv interactionFn 1 := by
  have hd := (hasDerivAt_interactionFn ⟨zero_le_one, le_rfl⟩).deriv
  have hval : (Real.exp 2 - 1) * (Real.exp 2 + 1) /
      (4 * (1 + (Real.exp 2 - 1) * 1) * (Real.exp 2 - (Real.exp 2 - 1) * 1)) =
      (Real.exp 2 - 1) * (Real.exp 2 + 1) / (4 * Real.exp 2) := by ring
  rw [hd, hval, lt_div_iff₀ (by positivity)]
  nlinarith [exp_two_gt_seven]

/-- Closed form $f'(1/2) = (e^2 - 1)/(e^2 + 1)$ and $0 < f'(1/2) < 1$ (`PLASub.tex:234`). -/
theorem deriv_interactionFn_half :
    deriv interactionFn (1 / 2) = (Real.exp 2 - 1) / (Real.exp 2 + 1) ∧
      0 < deriv interactionFn (1 / 2) ∧ deriv interactionFn (1 / 2) < 1 := by
  have hd := (hasDerivAt_interactionFn (x := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩).deriv
  have hep : Real.exp 2 + 1 ≠ 0 := by positivity
  have hden : 4 * (1 + (Real.exp 2 - 1) * (1 / 2 : ℝ)) *
      (Real.exp 2 - (Real.exp 2 - 1) * (1 / 2 : ℝ)) = (Real.exp 2 + 1) ^ 2 := by ring
  have hform : deriv interactionFn (1 / 2) = (Real.exp 2 - 1) / (Real.exp 2 + 1) := by
    rw [hd, hden, sq]; field_simp [hep]
  have he2 : (1 : ℝ) < Real.exp 2 := lt_trans (by norm_num) exp_two_gt_seven
  refine ⟨hform, ?_, ?_⟩
  · rw [hform]; exact div_pos (sub_pos.mpr he2) (by positivity)
  · rw [hform, div_lt_one (by positivity)]; linarith

private lemma deriv_interactionFn_sub_id_strictAntiOn :
    StrictAntiOn (fun x : ℝ ↦ deriv (fun y ↦ interactionFn y - y) x) (Set.Ioo 0 (1 / 2)) := by
  have hd : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      deriv (fun y ↦ interactionFn y - y) x =
        ((Real.exp 2 - 1) * (Real.exp 2 + 1)) /
          (4 * (Real.exp 2 + (Real.exp 2 - 1) ^ 2 * x * (1 - x))) - 1 := by
    intro x hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, le_trans hx.2 (by norm_num)⟩
    have hdiff : HasDerivAt (fun y ↦ interactionFn y - y)
        ((Real.exp 2 - 1) * (Real.exp 2 + 1) /
          (4 * (1 + (Real.exp 2 - 1) * x) * (Real.exp 2 - (Real.exp 2 - 1) * x)) - 1) x :=
      (hasDerivAt_interactionFn hx01).sub (hasDerivAt_id x)
    rw [hdiff.deriv]
    congr 1
    rw [show 4 * (1 + (Real.exp 2 - 1) * x) * (Real.exp 2 - (Real.exp 2 - 1) * x) =
        4 * ((1 + (Real.exp 2 - 1) * x) * (Real.exp 2 - (Real.exp 2 - 1) * x)) by ring,
      denom_prod_identity x]
  intro x hx y hy hxy
  dsimp only
  rw [hd x (Set.Ioo_subset_Icc_self hx), hd y (Set.Ioo_subset_Icc_self hy)]
  have ha : 0 < Real.exp 2 - 1 := by linarith [exp_two_gt_seven]
  have hnum : 0 < (Real.exp 2 - 1) * (Real.exp 2 + 1) := by positivity
  have hquad : x * (1 - x) < y * (1 - y) := by
    have hdiff_eq : y * (1 - y) - x * (1 - x) = (y - x) * (1 - (x + y)) := by ring
    linarith [mul_pos (sub_pos.mpr hxy) (show 0 < 1 - (x + y) by linarith [hx.2, hy.2])]
  have hdx : 0 < 4 * (Real.exp 2 + (Real.exp 2 - 1) ^ 2 * x * (1 - x)) := by
    have hxnn : 0 ≤ x * (1 - x) := mul_nonneg hx.1.le (by linarith [hx.2])
    have hexp : 0 < Real.exp 2 := Real.exp_pos 2
    nlinarith [sq_nonneg (Real.exp 2 - 1)]
  have hden_lt : 4 * (Real.exp 2 + (Real.exp 2 - 1) ^ 2 * x * (1 - x)) <
      4 * (Real.exp 2 + (Real.exp 2 - 1) ^ 2 * y * (1 - y)) := by
    have hsq : 0 < (Real.exp 2 - 1) ^ 2 := sq_pos_of_pos ha
    nlinarith
  linarith [div_lt_div_of_pos_left hnum hdx hden_lt]

/-- On $(0, 1/2)$, $x < f(x)$ (`PLASub.tex:205-217`, `fig:IntFun`). -/
theorem lt_interactionFn_of_Ioo_zero_half {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    x < interactionFn x := by
  let g : ℝ → ℝ := fun y ↦ interactionFn y - y
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2)) :=
    (interactionFn_continuousOn_Icc.mono (Set.Icc_subset_Icc_right (by norm_num))).sub
      continuousOn_id
  have hg_anti : StrictAntiOn (deriv g) (interior (Set.Icc 0 (1 / 2))) := by
    rw [interior_Icc]; exact deriv_interactionFn_sub_id_strictAntiOn
  rcases hg_anti.strictConcaveOn_of_deriv (convex_Icc 0 (1 / 2)) hg_cont with ⟨_, hsc⟩
  have hcombo : (1 - 2 * x) * (0 : ℝ) + (2 * x) * (1 / 2 : ℝ) = x := by ring
  have hlt := hsc (x := (0 : ℝ)) ⟨le_rfl, by norm_num⟩ (y := (1 / 2 : ℝ)) ⟨by norm_num, le_rfl⟩
    (by norm_num) (a := (1 - 2 * x : ℝ)) (b := (2 * x : ℝ))
    (by linarith [hx.2]) (by linarith [hx.1]) (by ring)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_half : g (1 / 2) = 0 := by dsimp only [g]; rw [interactionFn_half, sub_self]
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcombo, hg0, hg_half] at hlt
  linarith [show g x = interactionFn x - x from rfl]

/-- On $(1/2, 1)$, $f(x) < x$ (`PLASub.tex:205-217`, `fig:IntFun`). -/
theorem interactionFn_lt_of_Ioo_half_one {x : ℝ} (hx : x ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    interactionFn x < x := by
  have hx1 : 1 - x ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  linarith [lt_interactionFn_of_Ioo_zero_half hx1,
    interactionFn_one_sub ⟨by linarith [hx.1], hx.2.le⟩]

/-- Complete classification of fixed points of `interactionFn` on $[0, 1]$. -/
theorem interactionFn_fixed_iff {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    interactionFn x = x ↔ x = 0 ∨ x = 1 / 2 ∨ x = 1 := by
  constructor
  · intro hfix
    rcases eq_or_lt_of_le hx.1 with rfl | hx0; · exact Or.inl rfl
    rcases eq_or_lt_of_le hx.2 with rfl | hx1; · exact Or.inr (Or.inr rfl)
    rcases lt_trichotomy x (1 / 2) with hlt | heq | hgt
    · exact absurd hfix (lt_interactionFn_of_Ioo_zero_half ⟨hx0, hlt⟩).ne'
    · exact Or.inr (Or.inl heq)
    · exact absurd hfix (interactionFn_lt_of_Ioo_half_one ⟨hgt, hx1⟩).ne
  · rintro (rfl | rfl | rfl)
    · exact interactionFn_zero
    · exact interactionFn_half
    · exact interactionFn_one

private lemma tendsto_interactionFn_of_tendsto {x L : ℝ}
    (hmem : ∀ n : ℕ, interactionFn^[n] x ∈ Set.Ioo (0 : ℝ) 1)
    (hL_tend : Filter.Tendsto (fun n ↦ interactionFn^[n] x) Filter.atTop (nhds L))
    (hL_mem : L ∈ Set.Icc (0 : ℝ) 1) : interactionFn L = L := by
  have hshift : Filter.Tendsto (fun n ↦ interactionFn (interactionFn^[n] x))
      Filter.atTop (nhds (interactionFn L)) :=
    (interactionFn_continuousOn_Icc L hL_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hL_tend
        (Filter.Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (hmem n)))
  have hshift' : Filter.Tendsto (fun n ↦ interactionFn (interactionFn^[n] x))
      Filter.atTop (nhds L) := by
    have heq : (fun n ↦ interactionFn (interactionFn^[n] x)) = (fun n ↦ interactionFn^[n + 1] x) :=
      funext fun n ↦ (Function.iterate_succ_apply' interactionFn n x).symm
    rw [heq]; exact (Filter.tendsto_add_atTop_iff_nat 1).mpr hL_tend
  exact tendsto_nhds_unique hshift hshift'

/-- Every orbit of `interactionFn` starting in $(0, 1)$ converges to $1/2$. -/
theorem tendsto_iterate_interactionFn {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun n ↦ interactionFn^[n] x) Filter.atTop (nhds (1 / 2)) := by
  have hmem : ∀ n : ℕ, interactionFn^[n] x ∈ Set.Ioo (0 : ℝ) 1 := by
    intro n; induction n with
    | zero => exact hx
    | succ n ih => simpa [Function.iterate_succ_apply'] using interactionFn_mapsTo_Ioo ih
  rcases le_total x (1 / 2) with hle | hge
  · have hle_half : ∀ n : ℕ, interactionFn^[n] x ≤ 1 / 2 := by
      intro n; induction n with
      | zero => exact hle
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← interactionFn_half]
        exact strictMonoOn_interactionFn.monotoneOn
          (Set.Ioo_subset_Icc_self (hmem n)) ⟨by norm_num, by norm_num⟩ ih
    have hmono : Monotone (fun n ↦ interactionFn^[n] x) := by
      refine monotone_nat_of_le_succ fun n ↦ ?_
      rw [Function.iterate_succ_apply']
      rcases eq_or_lt_of_le (hle_half n) with heq | hlt
      · rw [heq, interactionFn_half]
      · exact (lt_interactionFn_of_Ioo_zero_half ⟨(hmem n).1, hlt⟩).le
    have hbdd : BddAbove (Set.range (fun n ↦ interactionFn^[n] x)) :=
      ⟨1 / 2, by rintro y ⟨n, rfl⟩; exact hle_half n⟩
    let L : ℝ := ⨆ n : ℕ, interactionFn^[n] x
    have hL_tend : Filter.Tendsto (fun n ↦ interactionFn^[n] x) Filter.atTop (nhds L) :=
      tendsto_atTop_ciSup hmono hbdd
    have hL_mem : L ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans (hmem 0).1.le (le_ciSup hbdd 0), le_trans (ciSup_le hle_half) (by norm_num)⟩
    have hL_pos : 0 < L := lt_of_lt_of_le hx.1 (le_ciSup hbdd 0)
    have hL_le : L ≤ 1 / 2 := ciSup_le hle_half
    have hL_eq : L = 1 / 2 := by
      rcases (interactionFn_fixed_iff hL_mem).mp
          (tendsto_interactionFn_of_tendsto hmem hL_tend hL_mem) with hL0 | hLhalf | hL1
      · linarith
      · exact hLhalf
      · linarith
    simpa [hL_eq] using hL_tend
  · have hge_half : ∀ n : ℕ, 1 / 2 ≤ interactionFn^[n] x := by
      intro n; induction n with
      | zero => exact hge
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← interactionFn_half]
        exact strictMonoOn_interactionFn.monotoneOn
          ⟨by norm_num, by norm_num⟩ (Set.Ioo_subset_Icc_self (hmem n)) ih
    have hanti : Antitone (fun n ↦ interactionFn^[n] x) := by
      refine antitone_nat_of_succ_le fun n ↦ ?_
      rw [Function.iterate_succ_apply']
      rcases eq_or_lt_of_le (hge_half n) with heq | hlt
      · rw [← heq, interactionFn_half]
      · exact (interactionFn_lt_of_Ioo_half_one ⟨hlt, (hmem n).2⟩).le
    have hbdd : BddBelow (Set.range (fun n ↦ interactionFn^[n] x)) :=
      ⟨1 / 2, by rintro y ⟨n, rfl⟩; exact hge_half n⟩
    let L : ℝ := ⨅ n : ℕ, interactionFn^[n] x
    have hL_tend : Filter.Tendsto (fun n ↦ interactionFn^[n] x) Filter.atTop (nhds L) :=
      tendsto_atTop_ciInf hanti hbdd
    have hL_mem : L ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans (by norm_num) (le_ciInf hge_half), le_trans (ciInf_le hbdd 0) (hmem 0).2.le⟩
    have hL_lt : L < 1 := lt_of_le_of_lt (ciInf_le hbdd 0) hx.2
    have hL_ge : 1 / 2 ≤ L := le_ciInf hge_half
    have hL_eq : L = 1 / 2 := by
      rcases (interactionFn_fixed_iff hL_mem).mp
          (tendsto_interactionFn_of_tendsto hmem hL_tend hL_mem) with hL0 | hLhalf | hL1
      · linarith
      · exact hLhalf
      · linarith
    simpa [hL_eq] using hL_tend

/-! ### Two-oscillator 2-torus return map and phase-difference map `twoOscDiffMap` -/

/-- The diagonal flow preserves the phase difference $x_1 - x_2$ (`PLASub.tex:226-228`). -/
theorem twoOscFlow_sub_invariant (t : ℝ) (p : ℝ × ℝ) :
    (twoOscFlow t p).1 - (twoOscFlow t p).2 = p.1 - p.2 := by
  rw [twoOscFlow_apply]; ring

/-- The hitting time $t_{\mathrm{hit}}(p) = 1 - \max(p_1, p_2)$ is positive on $[0, 1)^2$. -/
theorem twoOscHitTime_pos {p : ℝ × ℝ} (hp1 : p.1 ∈ Set.Ico (0 : ℝ) 1)
    (hp2 : p.2 ∈ Set.Ico (0 : ℝ) 1) : 0 < twoOscHitTime p := by
  rw [twoOscHitTime_def]; exact sub_pos.mpr (max_lt hp1.2 hp2.2)

/-- The first-return map preserves $[0, 1)^2$ (`PLASub.tex:228-232`). -/
theorem twoOscFirstReturn_mapsTo_Ico {p : ℝ × ℝ} (hp1 : p.1 ∈ Set.Ico (0 : ℝ) 1)
    (hp2 : p.2 ∈ Set.Ico (0 : ℝ) 1) :
    (twoOscFirstReturn p).1 ∈ Set.Ico (0 : ℝ) 1 ∧
      (twoOscFirstReturn p).2 ∈ Set.Ico (0 : ℝ) 1 := by
  rw [twoOscFirstReturn_def, twoOscHitTime_def, twoOscFlow_apply, twoOscReset_def]
  rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
  · have hmax : max p.1 p.2 = p.2 := max_eq_right hlt.le
    have h1 : p.1 + (1 - p.2) ≠ 1 := by linarith
    have h2 : p.2 + (1 - p.2) = 1 := by ring
    have hf := interactionFn_mapsTo_Ioo
      (x := p.1 + (1 - p.2)) ⟨by linarith [hp1.1, hp2.2], by linarith⟩
    rw [hmax]; dsimp only; simp only [h1, h2, false_and, ↓reduceIte]
    exact ⟨⟨hf.1.le, hf.2⟩, ⟨le_rfl, zero_lt_one⟩⟩
  · have hmax : max p.1 p.2 = p.1 := max_eq_left heq.ge
    have h1 : p.1 + (1 - p.1) = 1 := by ring
    have h2 : p.2 + (1 - p.1) = 1 := by linarith
    rw [hmax]; dsimp only; simp only [h1, h2, and_self, ↓reduceIte]
    exact ⟨le_rfl, zero_lt_one⟩
  · have hmax : max p.1 p.2 = p.1 := max_eq_left hgt.le
    have h1 : p.1 + (1 - p.1) = 1 := by ring
    have h2 : p.2 + (1 - p.1) ≠ 1 := by linarith
    have hf := interactionFn_mapsTo_Ioo
      (x := p.2 + (1 - p.1)) ⟨by linarith [hp2.1, hp1.2], by linarith⟩
    rw [hmax]; dsimp only; simp only [h1, h2, and_false, ↓reduceIte]
    exact ⟨⟨le_rfl, zero_lt_one⟩, ⟨hf.1.le, hf.2⟩⟩

/-- The first-return map induces the discrete phase-difference map `twoOscDiffMap` (for all
$p \in \mathbb{R}^2$, and in particular on $[0, 1)^2$; `eqn:Diff2`, `PLASub.tex:244-251`). -/
theorem twoOscFirstReturn_diff_eq (p : ℝ × ℝ) :
    (twoOscFirstReturn p).1 - (twoOscFirstReturn p).2 = twoOscDiffMap (p.1 - p.2) := by
  rw [twoOscFirstReturn_def, twoOscHitTime_def, twoOscFlow_apply, twoOscReset_def]
  rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
  · have hmax : max p.1 p.2 = p.2 := max_eq_right hlt.le
    have h1 : p.1 + (1 - p.2) ≠ 1 := by linarith
    have h2 : p.2 + (1 - p.2) = 1 := by ring
    rw [hmax, twoOscDiffMap_of_neg (sub_neg.mpr hlt)]
    dsimp only; simp only [h1, h2, false_and, ↓reduceIte]; ring_nf
  · have hmax : max p.1 p.2 = p.1 := max_eq_left heq.ge
    have h1 : p.1 + (1 - p.1) = 1 := by ring
    have h2 : p.2 + (1 - p.1) = 1 := by linarith
    rw [hmax]; dsimp only
    rw [show (if p.1 + (1 - p.1) = 1 ∧ p.2 + (1 - p.1) = 1 then (0, 0)
        else if p.1 + (1 - p.1) = 1 then (0, interactionFn (p.2 + (1 - p.1)))
        else if p.2 + (1 - p.1) = 1 then (interactionFn (p.1 + (1 - p.1)), 0)
        else (p.1 + (1 - p.1), p.2 + (1 - p.1))) = ((0, 0) : ℝ × ℝ) by simp [h1, h2]]
    rw [heq, sub_self, sub_self, twoOscDiffMap_zero]
  · have hmax : max p.1 p.2 = p.1 := max_eq_left hgt.le
    have h1 : p.1 + (1 - p.1) = 1 := by ring
    have h2 : p.2 + (1 - p.1) ≠ 1 := by linarith
    rw [hmax, twoOscDiffMap_of_pos (sub_pos.mpr hgt)]
    dsimp only; simp only [h1, h2, and_false, ↓reduceIte]; ring_nf

/-- Half-phase anti-synchrony map evaluation $F(1/2) = -1/2$. -/
theorem twoOscDiffMap_half : twoOscDiffMap (1 / 2) = -(1 / 2) := by
  rw [twoOscDiffMap_of_pos (by norm_num)]; norm_num [interactionFn_half]

/-- Half-phase anti-synchrony map evaluation $F(-1/2) = 1/2$. -/
theorem twoOscDiffMap_neg_half : twoOscDiffMap (-(1 / 2)) = 1 / 2 := by
  rw [twoOscDiffMap_of_neg (by norm_num)]; norm_num [interactionFn_half]

/-- $d = 1/2$ is a period-2 point of `twoOscDiffMap` (`PLASub.tex:263`). -/
theorem twoOscDiffMap_iterate_two_half : twoOscDiffMap^[2] (1 / 2) = 1 / 2 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [twoOscDiffMap_half, twoOscDiffMap_neg_half]

/-- $d = -1/2$ is a period-2 point of `twoOscDiffMap` (`PLASub.tex:263`). -/
theorem twoOscDiffMap_iterate_two_neg_half : twoOscDiffMap^[2] (-(1 / 2)) = -(1 / 2) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [twoOscDiffMap_neg_half, twoOscDiffMap_half]

/-- The unique fixed point of `twoOscDiffMap` on $(-1, 1)$ is $d = 0$ (`PLASub.tex:264-265`). -/
theorem twoOscDiffMap_fixed_iff {d : ℝ} (hd : d ∈ Set.Ioo (-1 : ℝ) 1) :
    twoOscDiffMap d = d ↔ d = 0 := by
  constructor
  · intro hfix
    rcases lt_trichotomy d 0 with hneg | rfl | hpos
    · rw [twoOscDiffMap_of_neg hneg] at hfix
      have hmem : d + 1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hd.1], by linarith⟩
      linarith [(interactionFn_mapsTo_Ioo hmem).1, (interactionFn_mapsTo_Ioo hmem).2]
    · rfl
    · rw [twoOscDiffMap_of_pos hpos] at hfix
      have hmem : 1 - d ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hd.2], by linarith⟩
      linarith [(interactionFn_mapsTo_Ioo hmem).1]
  · rintro rfl; exact twoOscDiffMap_zero

/-- Second-iterate reduction $F^2(d) = f(f(d))$ on $(0, 1)$ (`PLASub.tex:257-269`). -/
theorem twoOscDiffMap_iterate_two_of_pos {d : ℝ} (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    twoOscDiffMap^[2] d = interactionFn (interactionFn d) := by
  have hf1 := interactionFn_mapsTo_Ioo (x := 1 - d) ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have hsym1 := interactionFn_one_sub (Set.Ioo_subset_Icc_self hd)
  have heq : -interactionFn (1 - d) + 1 = interactionFn d := by linarith
  rw [Function.iterate_succ_apply', Function.iterate_one, twoOscDiffMap_of_pos hd.1,
    twoOscDiffMap_of_neg (neg_neg_of_pos hf1.1), heq]

/-- Second-iterate reduction $F^2(d) = -f(f(-d))$ on $(-1, 0)$ (`PLASub.tex:257-269`). -/
theorem twoOscDiffMap_iterate_two_of_neg {d : ℝ} (hd : d ∈ Set.Ioo (-1 : ℝ) 0) :
    twoOscDiffMap^[2] d = -interactionFn (interactionFn (-d)) := by
  have hf1 := interactionFn_mapsTo_Ioo (x := d + 1) ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hnd : -d ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have hsym1 := interactionFn_one_sub (Set.Ioo_subset_Icc_self hnd)
  rw [show 1 - (-d) = d + 1 by ring] at hsym1
  rw [Function.iterate_succ_apply', Function.iterate_one, twoOscDiffMap_of_neg hd.2,
    twoOscDiffMap_of_pos hf1.1, show 1 - interactionFn (d + 1) = interactionFn (-d) by linarith]

/-- Instability of the synchronous fixed point $d = 0$: $d < F^2(d)$ for $d \in (0, 1/2)$. -/
theorem twoOscDiffMap_zero_unstable {d : ℝ} (hd : d ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    d < twoOscDiffMap^[2] d := by
  have hd01 : d ∈ Set.Ioo (0 : ℝ) 1 := ⟨hd.1, lt_trans hd.2 (by norm_num)⟩
  rw [twoOscDiffMap_iterate_two_of_pos hd01]
  have hfd_gt : d < interactionFn d := lt_interactionFn_of_Ioo_zero_half hd
  have hfd_lt : interactionFn d < 1 / 2 := by
    rw [← interactionFn_half]
    exact strictMonoOn_interactionFn (Set.Ioo_subset_Icc_self hd01) ⟨by norm_num, by norm_num⟩ hd.2
  exact lt_trans hfd_gt (lt_interactionFn_of_Ioo_zero_half ⟨lt_trans hd.1 hfd_gt, hfd_lt⟩)

/-- Even iterates $F^{2n}(d)$ converge to $1/2$ for every $d \in (0, 1)$ (`PLASub.tex:263-269`). -/
theorem tendsto_twoOscDiffMap_even_of_pos {d : ℝ} (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun n ↦ twoOscDiffMap^[2 * n] d) Filter.atTop (nhds (1 / 2)) := by
  have hmem : ∀ n : ℕ, twoOscDiffMap^[2 * n] d ∈ Set.Ioo (0 : ℝ) 1 := by
    intro n; induction n with
    | zero => simpa using hd
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, Function.iterate_add_apply,
        twoOscDiffMap_iterate_two_of_pos ih]
      exact interactionFn_mapsTo_Ioo (interactionFn_mapsTo_Ioo ih)
  have heq : ∀ n : ℕ, twoOscDiffMap^[2 * n] d = interactionFn^[2 * n] d := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, Function.iterate_add_apply,
        Function.iterate_add_apply, twoOscDiffMap_iterate_two_of_pos (hmem n), ih]
      simp [Function.iterate_succ_apply']
  simp_rw [heq]
  exact (tendsto_iterate_interactionFn hd).comp
    (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩)

/-- Even iterates $F^{2n}(d)$ converge to $-1/2$ for every $d \in (-1, 0)$
(`PLASub.tex:263-269`). -/
theorem tendsto_twoOscDiffMap_even_of_neg {d : ℝ} (hd : d ∈ Set.Ioo (-1 : ℝ) 0) :
    Filter.Tendsto (fun n ↦ twoOscDiffMap^[2 * n] d) Filter.atTop (nhds (-(1 / 2))) := by
  have hnd : -d ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have hmem : ∀ n : ℕ, twoOscDiffMap^[2 * n] d ∈ Set.Ioo (-1 : ℝ) 0 := by
    intro n; induction n with
    | zero => simpa using hd
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, Function.iterate_add_apply,
        twoOscDiffMap_iterate_two_of_neg ih]
      have hf2 := interactionFn_mapsTo_Ioo
        (interactionFn_mapsTo_Ioo (x := -(twoOscDiffMap^[2 * n] d))
          ⟨by linarith [ih.2], by linarith [ih.1]⟩)
      exact ⟨by linarith [hf2.2], by linarith [hf2.1]⟩
  have heq : ∀ n : ℕ, twoOscDiffMap^[2 * n] d = -(interactionFn^[2 * n] (-d)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, Function.iterate_add_apply,
        Function.iterate_add_apply, twoOscDiffMap_iterate_two_of_neg (hmem n), ih, neg_neg]
      simp [Function.iterate_succ_apply']
  simp_rw [heq]
  have h2 : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
  exact ((tendsto_iterate_interactionFn hnd).comp h2).neg

/-- Matching endpoint derivatives $f'(0) = f'(1)$, showing that `interactionFn` glues to a
$C^1$ circle map on $\mathcal{S}^1$ (`PLASub.tex:197-198`). -/
theorem deriv_interactionFn_zero_eq_one :
    deriv interactionFn 0 = deriv interactionFn 1 := by
  rw [(hasDerivAt_interactionFn ⟨le_rfl, zero_le_one⟩).deriv,
    (hasDerivAt_interactionFn ⟨zero_le_one, le_rfl⟩).deriv]
  ring

/-- Odd iterates $F^{2n+1}(d)$ converge to $-1/2$ for every $d \in (0, 1)$
(`PLASub.tex:263-269`). -/
theorem tendsto_twoOscDiffMap_odd_of_pos {d : ℝ} (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun n ↦ twoOscDiffMap^[2 * n + 1] d) Filter.atTop (nhds (-(1 / 2))) := by
  have h1 : twoOscDiffMap d ∈ Set.Ioo (-1 : ℝ) 0 := by
    rw [twoOscDiffMap_of_pos hd.1]
    have hf := interactionFn_mapsTo_Ioo (x := 1 - d) ⟨by linarith [hd.2], by linarith [hd.1]⟩
    exact ⟨by linarith [hf.2], by linarith [hf.1]⟩
  have heq : (fun n ↦ twoOscDiffMap^[2 * n + 1] d) =
      (fun n ↦ twoOscDiffMap^[2 * n] (twoOscDiffMap d)) :=
    funext fun n ↦ Function.iterate_succ_apply twoOscDiffMap (2 * n) d
  rw [heq]
  exact tendsto_twoOscDiffMap_even_of_neg h1

/-- Odd iterates $F^{2n+1}(d)$ converge to $1/2$ for every $d \in (-1, 0)$
(`PLASub.tex:263-269`). -/
theorem tendsto_twoOscDiffMap_odd_of_neg {d : ℝ} (hd : d ∈ Set.Ioo (-1 : ℝ) 0) :
    Filter.Tendsto (fun n ↦ twoOscDiffMap^[2 * n + 1] d) Filter.atTop (nhds (1 / 2)) := by
  have h1 : twoOscDiffMap d ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [twoOscDiffMap_of_neg hd.2]
    exact interactionFn_mapsTo_Ioo ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have heq : (fun n ↦ twoOscDiffMap^[2 * n + 1] d) =
      (fun n ↦ twoOscDiffMap^[2 * n] (twoOscDiffMap d)) :=
    funext fun n ↦ Function.iterate_succ_apply twoOscDiffMap (2 * n) d
  rw [heq]
  exact tendsto_twoOscDiffMap_even_of_pos h1

end Papers.arxiv_1210_6467

end

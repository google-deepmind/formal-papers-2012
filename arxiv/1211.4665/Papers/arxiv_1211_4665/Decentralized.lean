/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoi-To Wai, Wing-Kin Ma, "A Decentralized
   Method for Joint Admission Control and Beamforming in Coordinated Multicell Downlink",
   arXiv:1211.4665 (v1), https://arxiv.org/abs/1211.4665v1. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BlockCoordinateDescent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_1211_4665.Centralized

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Decentralized Block Coordinate Descent for Huber-Smoothed JACoB

Formalization of Section 3.2 of Wai and Ma, *A Decentralized Method for Joint Admission Control
and Beamforming in Coordinated Multicell Downlink* (`arXiv:1211.4665v1`,
`asilomar_revised_v2.tex`, `lines 427-549`):

1. **One-sided Huber smoothing (`asilomar_revised_v2.tex:453-460, 482-489`)**:
   `oneSidedHuber_nonneg`, `oneSidedHuber_monotone`, `oneSidedHuber_hasDerivAt`,
   `oneSidedHuber_differentiable`, `oneSidedHuber_convexOn`, and the epigraph minimization
   identity `oneSidedHuber_epigraph_eq` with explicit attainment at `u = min 1 (max 0 c)` and
   `v = max 0 (c - 1)`.
2. **Backhaul broadcast decomposition (`asilomar_revised_v2.tex:492-511`)**:
   `sinrResidual_eq_sum_backhaulScalar` decomposes `f_q` into per-BS scalars `\hat{\Omega}_{j,q}`;
   `sinrResidual_updateBlock_eq_bcdBlockResidual` expresses block updates via `bcdBlockResidual`;
   and `bcdSubproblem_equiv_block_huber` proves equivalence between the epigraph BCD subproblem
   `\eqref{eq:mcadm_bcd_1}` and per-BS minimization of `jacobHuberObj`.
3. **Convexity, continuous differentiability, and block compactness
   (`asilomar_revised_v2.tex:521`)**:
   `jacobHuberObj_differentiable`, `jacobHuberObj_convexOn`, `bsFeasibleSet_nonempty`,
   `bsFeasibleSet_convex`, and `bsFeasibleSet_isCompact`.
4. **Global BCD convergence (`Fact 1`, `asilomar_revised_v2.tex:517-521`)**:
   `bcd_exists_clusterPt` and `bcd_clusterPt_isMinOn` deduce cluster-point existence and global
   SDR optimality from Grippo--Sciandrone (2000) Proposition 6.
5. **Rank-one tightness of BCD subproblem updates (`Proposition 2`,
   `asilomar_revised_v2.tex:524-526`)**:
   `bcd_update_optimal_rank_le_one` proves `\mathrm{rank}(W_m^\star) \le 1` for every optimal
   block update when `\epsilon > 0`.

## Main declarations

- `Papers.arxiv_1211_4665.oneSidedHuber_hasDerivAt`,
  `Papers.arxiv_1211_4665.oneSidedHuber_convexOn`,
  `Papers.arxiv_1211_4665.oneSidedHuber_epigraph_eq`
- `Papers.arxiv_1211_4665.sinrResidual_eq_sum_backhaulScalar`,
  `Papers.arxiv_1211_4665.sinrResidual_updateBlock_eq_bcdBlockResidual`,
  `Papers.arxiv_1211_4665.bcdSubproblem_equiv_block_huber`
- `Papers.arxiv_1211_4665.jacobHuberObj_differentiable`,
  `Papers.arxiv_1211_4665.jacobHuberObj_convexOn`,
  `Papers.arxiv_1211_4665.bsFeasibleSet_isCompact`
- `Papers.arxiv_1211_4665.bcd_exists_clusterPt`,
  `Papers.arxiv_1211_4665.bcd_clusterPt_isMinOn` (`Fact 1`)
- `Papers.arxiv_1211_4665.bcd_update_optimal_rank_le_one` (`Proposition 2`)

## Source correspondence

Read against `asilomar_revised_v2.tex` (`arXiv:1211.4665v1`):

- `asilomar_revised_v2.tex:453-460`: `oneSidedHuber_nonneg`, `oneSidedHuber_monotone`,
  `oneSidedHuber_hasDerivAt`, `oneSidedHuber_differentiable`, `oneSidedHuber_convexOn`.
- `asilomar_revised_v2.tex:482-489` (`\eqref{eq:mcadm_bcd_1}`): `oneSidedHuber_epigraph_eq`,
  `isMinOn_bcdSubproblem_iff_block_huber`.
- `asilomar_revised_v2.tex:492-511`: `sinrResidual_eq_sum_backhaulScalar`,
  `sinrResidual_updateBlock_eq_bcdBlockResidual`, `bcdSubproblem_equiv_block_huber`.
- `asilomar_revised_v2.tex:517-521` (`Fact 1`): `jacobHuberObj_differentiable`,
  `jacobHuberObj_convexOn`, `bsFeasibleSet_nonempty`, `bsFeasibleSet_convex`,
  `bsFeasibleSet_isCompact`, `bcd_exists_clusterPt`, `bcd_clusterPt_isMinOn`.
- `asilomar_revised_v2.tex:524-526` (`Proposition 2`): `bcd_update_optimal_rank_le_one`,
  `bcd_epigraph_subproblem_optimal_rank_le_one`.

## Formalization Notes

None in Section 3.2; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1211_4665

open Filter Topology
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise

section OneSidedHuber

/-- Nonnegativity `h(x) ≥ 0` of the one-sided Huber function. -/
theorem oneSidedHuber_nonneg (x : ℝ) : 0 ≤ oneSidedHuber x := by
  by_cases hx0 : x ≤ 0
  · simp [oneSidedHuber_of_nonpos hx0]
  · push Not at hx0
    by_cases hx1 : x ≤ 1
    · rw [oneSidedHuber_of_pos_of_le_one hx0 hx1]
      positivity
    · push Not at hx1
      rw [oneSidedHuber_of_one_lt hx1]
      linarith

/-- Monotonicity of the one-sided Huber function `h(x)` on `ℝ`. -/
theorem oneSidedHuber_monotone : Monotone oneSidedHuber := by
  intro x y hxy
  by_cases hy0 : y ≤ 0
  · rw [oneSidedHuber_of_nonpos (hxy.trans hy0), oneSidedHuber_of_nonpos hy0]
  · push Not at hy0
    by_cases hx0 : x ≤ 0
    · rw [oneSidedHuber_of_nonpos hx0]
      exact oneSidedHuber_nonneg y
    · push Not at hx0
      by_cases hy1 : y ≤ 1
      · rw [oneSidedHuber_of_pos_of_le_one hx0 (hxy.trans hy1),
          oneSidedHuber_of_pos_of_le_one hy0 hy1]
        nlinarith
      · push Not at hy1
        rw [oneSidedHuber_of_one_lt hy1]
        by_cases hx1 : x ≤ 1
        · rw [oneSidedHuber_of_pos_of_le_one hx0 hx1]
          nlinarith
        · push Not at hx1
          rw [oneSidedHuber_of_one_lt hx1]
          linarith

/-- Continuous differentiability of `oneSidedHuber` with derivative `h'(x) = min 1 (max 0 x)`. -/
theorem oneSidedHuber_hasDerivAt :
    ∀ x : ℝ, HasDerivAt oneSidedHuber (min 1 (max 0 x)) x := by
  intro x
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have hmin : min 1 (max 0 x) = 0 := by
      rw [max_eq_left hx0.le, min_eq_right zero_le_one]
    rw [hmin]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx0] with y (hy : y < 0)
    exact oneSidedHuber_of_nonpos hy.le
  · have hmin : min 1 (max 0 (0 : ℝ)) = 0 := by norm_num
    rw [hmin, hasDerivAt_iff_tendsto_slope_zero]
    have hg : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖t‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      convert (tendsto_norm_zero.const_mul (1 / 2 : ℝ)).mono_left nhdsWithin_le_nhds
      ring
    refine squeeze_zero_norm' ?_ hg
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with t ht _
    simp only [zero_add, oneSidedHuber_of_nonpos le_rfl, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    by_cases ht0 : t ≤ 0
    · simp [oneSidedHuber_of_nonpos ht0]
    · push Not at ht0
      rw [oneSidedHuber_of_pos_of_le_one ht0 ht.2.le, abs_mul, abs_inv,
        abs_of_pos ht0, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * t ^ 2)]
      have hcalc : t⁻¹ * ((1 / 2 : ℝ) * t ^ 2) = (1 / 2 : ℝ) * t := by
        field_simp [ht0.ne']
      linarith
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have hmin : min 1 (max 0 x) = x := by
        rw [max_eq_right hx0.le, min_eq_right hx1.le]
      rw [hmin]
      have hquad : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) x x := by
        have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
          convert (hasDerivAt_id' x).pow 2 using 1
          simp
        convert hp.const_mul (1 / 2 : ℝ) using 1
        ring
      refine hquad.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
      exact oneSidedHuber_of_pos_of_le_one hy.1 hy.2.le
    · have hmin : min 1 (max 0 (1 : ℝ)) = 1 := by norm_num
      rw [hmin, hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
      have hg : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖t‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        convert (tendsto_norm_zero.const_mul (1 / 2 : ℝ)).mono_left nhdsWithin_le_nhds
        ring
      refine squeeze_zero_norm' ?_ hg
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with t ht ht0
      have h1 : oneSidedHuber (1 : ℝ) = 1 / 2 := by
        rw [oneSidedHuber_of_pos_of_le_one zero_lt_one le_rfl]
        ring
      rw [h1, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases htpos : 0 < t
      · rw [oneSidedHuber_of_one_lt (by linarith : (1 : ℝ) < 1 + t)]
        have hcalc : t⁻¹ * (1 + t - 1 / 2 - 1 / 2) - 1 = 0 := by
          field_simp [htpos.ne']
          ring
        rw [hcalc, abs_zero]
        positivity
      · push Not at htpos
        have htneg : t < 0 := lt_of_le_of_ne htpos ht0
        rw [oneSidedHuber_of_pos_of_le_one (by linarith [ht.1] : 0 < 1 + t)
          (by linarith : 1 + t ≤ 1)]
        have hcalc : t⁻¹ * ((1 / 2 : ℝ) * (1 + t) ^ 2 - 1 / 2) - 1 = (1 / 2 : ℝ) * t := by
          field_simp [htneg.ne]
          ring
        rw [hcalc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    · have hmin : min 1 (max 0 x) = 1 := by
        rw [max_eq_right hx0.le, min_eq_left hx1.le]
      rw [hmin]
      have hlin : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 x := by
        simpa using (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx1] with y (hy : 1 < y)
      exact oneSidedHuber_of_one_lt hy

/-- Fréchet/real differentiability of `oneSidedHuber` on `ℝ`. -/
theorem oneSidedHuber_differentiable : Differentiable ℝ oneSidedHuber :=
  fun x ↦ (oneSidedHuber_hasDerivAt x).differentiableAt

/-- Convexity of the one-sided Huber function `h(x)` on `ℝ`. -/
theorem oneSidedHuber_convexOn : ConvexOn ℝ Set.univ oneSidedHuber := by
  have hderiv : deriv oneSidedHuber = fun x : ℝ ↦ min 1 (max 0 x) :=
    funext fun x ↦ (oneSidedHuber_hasDerivAt x).deriv
  refine MonotoneOn.convexOn_of_deriv convex_univ
    oneSidedHuber_differentiable.continuous.continuousOn
    oneSidedHuber_differentiable.differentiableOn ?_
  rw [hderiv]
  intro x _ y _ hxy
  exact min_le_min_left 1 (max_le_max_left 0 hxy)

/-- Lower bound `h(c) ≤ (1 / 2) u^2 + v` for any `v ≥ 0` with `c ≤ u + v`. -/
private theorem oneSidedHuber_le_half_sq_add {c u v : ℝ} (hc : c ≤ u + v) (hv : 0 ≤ v) :
    oneSidedHuber c ≤ (1 / 2 : ℝ) * u ^ 2 + v := by
  refine (oneSidedHuber_monotone hc).trans ?_
  by_cases huv0 : u + v ≤ 0
  · rw [oneSidedHuber_of_nonpos huv0]
    positivity
  · push Not at huv0
    by_cases huv1 : u + v ≤ 1
    · rw [oneSidedHuber_of_pos_of_le_one huv0 huv1]
      nlinarith [hv]
    · push Not at huv1
      rw [oneSidedHuber_of_one_lt huv1]
      nlinarith [sq_nonneg (u - 1), hv]

/-- Explicit optimal epigraph attainment `u = min 1 (max 0 c)`, `v = max 0 (c - 1)` for `h(c)`. -/
theorem oneSidedHuber_eq_epigraph_witness (c : ℝ) :
    let u := min 1 (max 0 c)
    let v := max 0 (c - 1)
    c ≤ u + v ∧ 0 ≤ u ∧ 0 ≤ v ∧ oneSidedHuber c = (1 / 2 : ℝ) * u ^ 2 + v := by
  dsimp only
  refine ⟨?_, le_min zero_le_one (le_max_left 0 c), le_max_left 0 (c - 1), ?_⟩
  · by_cases hc0 : c ≤ 0
    · have hu : min 1 (max 0 c) = 0 := by rw [max_eq_left hc0, min_eq_right zero_le_one]
      have hv : max 0 (c - 1) = 0 := max_eq_left (by linarith)
      linarith
    · push Not at hc0
      by_cases hc1 : c ≤ 1
      · have hu : min 1 (max 0 c) = c := by rw [max_eq_right hc0.le, min_eq_right hc1]
        have hv : max 0 (c - 1) = 0 := max_eq_left (by linarith)
        linarith
      · push Not at hc1
        have hu : min 1 (max 0 c) = 1 := by rw [max_eq_right hc0.le, min_eq_left hc1.le]
        have hv : max 0 (c - 1) = c - 1 := max_eq_right (by linarith)
        linarith
  · by_cases hc0 : c ≤ 0
    · have hu : min 1 (max 0 c) = 0 := by rw [max_eq_left hc0, min_eq_right zero_le_one]
      have hv : max 0 (c - 1) = 0 := max_eq_left (by linarith)
      rw [oneSidedHuber_of_nonpos hc0, hu, hv]
      ring
    · push Not at hc0
      by_cases hc1 : c ≤ 1
      · have hu : min 1 (max 0 c) = c := by rw [max_eq_right hc0.le, min_eq_right hc1]
        have hv : max 0 (c - 1) = 0 := max_eq_left (by linarith)
        rw [oneSidedHuber_of_pos_of_le_one hc0 hc1, hu, hv]
        ring
      · push Not at hc1
        have hu : min 1 (max 0 c) = 1 := by rw [max_eq_right hc0.le, min_eq_left hc1.le]
        have hv : max 0 (c - 1) = c - 1 := max_eq_right (by linarith)
        rw [oneSidedHuber_of_one_lt hc1, hu, hv]
        ring

/-- **Epigraph reformulation of `oneSidedHuber` (`\eqref{eq:mcadm_bcd_1}`,
`asilomar_revised_v2.tex:482-489`)**: `h(c) = \inf \{ \tfrac{1}{2} u^2 + v \mid c \le u + v,
u, v \ge 0 \}`, attained at `u = \min(1, \max(0, c))` and `v = \max(0, c - 1)`. -/
theorem oneSidedHuber_epigraph_eq (c : ℝ) :
    oneSidedHuber c =
      sInf {val : ℝ | ∃ u v : ℝ, c ≤ u + v ∧ 0 ≤ u ∧ 0 ≤ v ∧ val = (1 / 2 : ℝ) * u ^ 2 + v} := by
  let S : Set ℝ :=
    {val : ℝ | ∃ u v : ℝ, c ≤ u + v ∧ 0 ≤ u ∧ 0 ≤ v ∧ val = (1 / 2 : ℝ) * u ^ 2 + v}
  obtain ⟨huv, hu0, hv0, heq⟩ := oneSidedHuber_eq_epigraph_witness c
  have hmem : oneSidedHuber c ∈ S := by
    refine ⟨min 1 (max 0 c), max 0 (c - 1), huv, hu0, hv0, ?_⟩
    exact heq
  have hbdd : BddBelow S := by
    refine ⟨oneSidedHuber c, ?_⟩
    rintro _ ⟨u, v, hc, _, hv, heq_val⟩
    rw [heq_val]
    exact oneSidedHuber_le_half_sq_add hc hv
  exact le_antisymm (le_csInf ⟨oneSidedHuber c, hmem⟩ fun _ ⟨u, v, hc, _, hv, heq_val⟩ ↦ by
    rw [heq_val]; exact oneSidedHuber_le_half_sq_add hc hv) (csInf_le hbdd hmem)

end OneSidedHuber

section BackhaulDecomposition

variable {M N : ℕ} {ι : Type*} [Fintype ι]

private lemma assembleBlocks_apply_of_mem {cell : ι → Fin M}
    (B : ∀ i : Fin M, cellUsers cell i → Matrix (Fin N) (Fin N) ℂ)
    {i : Fin M} (m : cellUsers cell i) :
    assembleBlocks cell B m.1 = B i m := by
  rcases m with ⟨q, hq⟩
  have hqi : cell q = i := mem_cellUsers.mp hq
  subst hqi
  rfl

variable [DecidableEq ι]

/-- **Per-BS backhaul scalar decomposition (`asilomar_revised_v2.tex:492-506`)**:
`f_q(\{W_m\}) = 1 + \sum_{j=1}^M \hat{\Omega}_{j,q}`. -/
theorem sinrResidual_eq_sum_backhaulScalar (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) (W : ι → Matrix (Fin N) (Fin N) ℂ) (q : ι) :
    sinrResidual h σSq γ cell W q = 1 + ∑ j : Fin M, backhaulScalar h σSq γ cell W j q := by
  rw [sinrResidual_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (cell q))]
  have hself : backhaulScalar h σSq γ cell W (cell q) q =
      ((channelMat h σSq (cell q) q *
        ((∑ m ∈ (cellUsers cell (cell q)).erase q, W m) -
          ((1 / γ q : ℝ) : ℂ) • W q)).trace).re := by
    simp [backhaulScalar_def]
  have hother : ∑ j ∈ Finset.univ.erase (cell q), backhaulScalar h σSq γ cell W j q =
      ∑ j ∈ Finset.univ.erase (cell q),
        ((channelMat h σSq j q * ∑ m ∈ cellUsers cell j, W m).trace).re := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : cell q ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    simp [backhaulScalar_def, hne]
  rw [hself, hother]
  ring

private lemma backhaulScalar_eq_of_eqOn_cellUsers (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) {W₁ W₂ : ι → Matrix (Fin N) (Fin N) ℂ} {j : Fin M}
    (heq : ∀ m ∈ cellUsers cell j, W₁ m = W₂ m) (q : ι) :
    backhaulScalar h σSq γ cell W₁ j q = backhaulScalar h σSq γ cell W₂ j q := by
  simp only [backhaulScalar_def]
  by_cases hqj : cell q = j
  · simp only [hqj, ↓reduceIte]
    have hsum : ∑ m ∈ (cellUsers cell j).erase q, W₁ m =
        ∑ m ∈ (cellUsers cell j).erase q, W₂ m :=
      Finset.sum_congr rfl fun m hm ↦ heq m (Finset.mem_of_mem_erase hm)
    have hq_mem : q ∈ cellUsers cell j := mem_cellUsers.mpr hqj
    rw [hsum, heq q hq_mem]
  · simp only [hqj, ↓reduceIte]
    have hsum : ∑ m ∈ cellUsers cell j, W₁ m = ∑ m ∈ cellUsers cell j, W₂ m :=
      Finset.sum_congr rfl fun m hm ↦ heq m hm
    rw [hsum]

/-- **Decentralized block update residual identity (`asilomar_revised_v2.tex:492-511`)**:
when `W` agrees with `omegaOther j q` on `j ≠ i`, replacing block `i` by `Wi` yields
`sinrResidual ... q = bcdBlockResidual h σSq γ cell i omegaOther Wi q`. -/
theorem sinrResidual_updateBlock_eq_bcdBlockResidual
    (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ) (cell : ι → Fin M)
    (i : Fin M) (W : ι → Matrix (Fin N) (Fin N) ℂ) (omegaOther : Fin M → ι → ℝ)
    (homega : ∀ j ≠ i, ∀ q, backhaulScalar h σSq γ cell W j q = omegaOther j q)
    (Wi : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) (q : ι) :
    sinrResidual h σSq γ cell
        (fun r ↦ if hr : cell r = i then Wi ⟨r, mem_cellUsers.mpr hr⟩ else W r) q =
      bcdBlockResidual h σSq γ cell i omegaOther Wi q := by
  let Wupd : ι → Matrix (Fin N) (Fin N) ℂ :=
    fun r ↦ if hr : cell r = i then Wi ⟨r, mem_cellUsers.mpr hr⟩ else W r
  rw [sinrResidual_eq_sum_backhaulScalar, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    bcdBlockResidual_def]
  have hi_eq : backhaulScalar h σSq γ cell Wupd i q =
      backhaulScalar h σSq γ cell (extendBlock cell i Wi) i q := by
    refine backhaulScalar_eq_of_eqOn_cellUsers h σSq γ cell (fun m hm ↦ ?_) q
    have hmi : cell m = i := mem_cellUsers.mp hm
    simp [Wupd, extendBlock_def, hmi]
  have hother_eq : ∑ j ∈ Finset.univ.erase i, backhaulScalar h σSq γ cell Wupd j q =
      ∑ j ∈ Finset.univ.erase i, omegaOther j q := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hW : backhaulScalar h σSq γ cell Wupd j q = backhaulScalar h σSq γ cell W j q := by
      refine backhaulScalar_eq_of_eqOn_cellUsers h σSq γ cell (fun m hm ↦ ?_) q
      have hmj : cell m = j := mem_cellUsers.mp hm
      have hne : cell m ≠ i := hmj ▸ hji
      simp [Wupd, hne]
    rw [hW, homega j hji q]
  rw [hi_eq, hother_eq]
  ring

/-- Characterization of global minimizers `(u^\star, v^\star, \mathcal{W}_i^\star)` of the
epigraph BCD subproblem `\eqref{eq:mcadm_bcd_1}` (`asilomar_revised_v2.tex:482-489`). -/
theorem isMinOn_bcdSubproblem_iff_block_huber
    (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ) (pMax : Fin M → ℝ)
    (cell : ι → Fin M) (i : Fin M) (omegaOther : Fin M → ι → ℝ) (ε : ℝ)
    (uStar vStar : ι → ℝ) (WiStar : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) :
    (IsBcdSubproblemFeasible h σSq γ pMax cell i omegaOther uStar vStar WiStar ∧
      ∀ u v Wi, IsBcdSubproblemFeasible h σSq γ pMax cell i omegaOther u v Wi →
        bcdSubproblemObj ε uStar vStar WiStar ≤ bcdSubproblemObj ε u v Wi) ↔
      (WiStar ∈ bsFeasibleSet (N := N) pMax cell i ∧
        (∀ q, uStar q =
          min 1 (max 0 (bcdBlockResidual h σSq γ cell i omegaOther WiStar q))) ∧
        (∀ q, vStar q =
          max 0 (bcdBlockResidual h σSq γ cell i omegaOther WiStar q - 1)) ∧
        IsMinOn (fun Wi ↦
          (∑ q : ι, oneSidedHuber (bcdBlockResidual h σSq γ cell i omegaOther Wi q)) +
            ∑ m : cellUsers cell i, ε * ((Wi m).trace).re)
          (bsFeasibleSet (N := N) pMax cell i) WiStar) := by
  let blockObj : (cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) → ℝ := fun Wi ↦
    (∑ q : ι, oneSidedHuber (bcdBlockResidual h σSq γ cell i omegaOther Wi q)) +
      ∑ m : cellUsers cell i, ε * ((Wi m).trace).re
  constructor
  · rintro ⟨⟨hresStar, huStar, hvStar, hpwrStar, hpsdStar⟩, hopt⟩
    have hWiMem : WiStar ∈ bsFeasibleSet (N := N) pMax cell i := ⟨hpsdStar, hpwrStar⟩
    have hq_eq : ∀ q : ι,
        uStar q = min 1 (max 0 (bcdBlockResidual h σSq γ cell i omegaOther WiStar q)) ∧
        vStar q = max 0 (bcdBlockResidual h σSq γ cell i omegaOther WiStar q - 1) := by
      intro q
      set c := bcdBlockResidual h σSq γ cell i omegaOther WiStar q
      set u0 := min 1 (max 0 c)
      set v0 := max 0 (c - 1)
      obtain ⟨hc0, hu0, hv0, heq0⟩ := oneSidedHuber_eq_epigraph_witness c
      have heq0' : oneSidedHuber c = (1 / 2 : ℝ) * u0 ^ 2 + v0 := heq0
      have hfeasAlt : IsBcdSubproblemFeasible h σSq γ pMax cell i omegaOther
          (Function.update uStar q u0) (Function.update vStar q v0) WiStar := by
        refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, hpwrStar, hpsdStar⟩
        · by_cases hrq : r = q
          · subst hrq; rw [Function.update_self, Function.update_self]; exact hc0
          · simp [Function.update_of_ne hrq, hresStar r]
        · by_cases hrq : r = q
          · subst hrq; rw [Function.update_self]; exact hu0
          · simp [Function.update_of_ne hrq, huStar r]
        · by_cases hrq : r = q
          · subst hrq; rw [Function.update_self]; exact hv0
          · simp [Function.update_of_ne hrq, hvStar r]
      have hle_obj := hopt _ _ WiStar hfeasAlt
      rw [bcdSubproblemObj_def, bcdSubproblemObj_def] at hle_obj
      have hsum_le : ∑ r : ι, ((1 / 2 : ℝ) * (uStar r) ^ 2 + vStar r) ≤
          ∑ r : ι, ((1 / 2 : ℝ) * (Function.update uStar q u0 r) ^ 2 +
            Function.update vStar q v0 r) := by linarith
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ q)] at hsum_le
      have herase_eq : ∑ r ∈ Finset.univ.erase q, ((1 / 2 : ℝ) * (uStar r) ^ 2 + vStar r) =
          ∑ r ∈ Finset.univ.erase q, ((1 / 2 : ℝ) * (Function.update uStar q u0 r) ^ 2 +
            Function.update vStar q v0 r) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hne : r ≠ q := (Finset.mem_erase.mp hr).1
        simp [Function.update_of_ne hne]
      rw [herase_eq, Function.update_self, Function.update_self, ← heq0'] at hsum_le
      have hsum_le' : (1 / 2 : ℝ) * (uStar q) ^ 2 + vStar q ≤ oneSidedHuber c :=
        le_of_add_le_add_right hsum_le
      have heq_val : (1 / 2 : ℝ) * (uStar q) ^ 2 + vStar q = (1 / 2 : ℝ) * u0 ^ 2 + v0 :=
        le_antisymm (hsum_le'.trans_eq heq0')
          (heq0'.symm.trans_le (oneSidedHuber_le_half_sq_add (hresStar q) (hvStar q)))
      have h1 :
          (1 / 2 : ℝ) * (uStar q) ^ 2 + vStar q - ((1 / 2 : ℝ) * u0 ^ 2 + v0) =
            (1 / 2 : ℝ) * (uStar q - u0) ^ 2 + (u0 - 1) * (uStar q - u0) +
              ((uStar q + vStar q) - (u0 + v0)) := by ring
      have h2 : u0 + v0 = max 0 c := by
        by_cases hc_nonpos : c ≤ 0
        · have hu' : u0 = 0 := by simp [u0, max_eq_left hc_nonpos]
          have hv' : v0 = 0 := by simp [v0, max_eq_left (by linarith : c - 1 ≤ 0)]
          rw [hu', hv', max_eq_left hc_nonpos, add_zero]
        · push Not at hc_nonpos
          by_cases hc_le1 : c ≤ 1
          · have hu' : u0 = c := by simp [u0, max_eq_right hc_nonpos.le, min_eq_right hc_le1]
            have hv' : v0 = 0 := by simp [v0, max_eq_left (by linarith : c - 1 ≤ 0)]
            rw [hu', hv', max_eq_right hc_nonpos.le, add_zero]
          · push Not at hc_le1
            have hu' : u0 = 1 := by simp [u0, max_eq_right hc_nonpos.le, min_eq_left hc_le1.le]
            have hv' : v0 = c - 1 := by simp [v0, max_eq_right (by linarith : 0 ≤ c - 1)]
            rw [hu', hv', max_eq_right hc_nonpos.le]
            ring
      have hsum_uv : u0 + v0 ≤ uStar q + vStar q := by
        rw [h2]
        exact max_le (add_nonneg (huStar q) (hvStar q)) (hresStar q)
      have hdiff : (1 / 2 : ℝ) * (uStar q - u0) ^ 2 + (u0 - 1) * (uStar q - u0) +
          ((uStar q + vStar q) - (u0 + v0)) = 0 := by
        linarith [heq_val, h1]
      have hu_eq : uStar q = u0 := by
        by_contra hne
        have hsq_pos : 0 < (1 / 2 : ℝ) * (uStar q - u0) ^ 2 := by
          have : 0 < (uStar q - u0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
          positivity
        by_cases hc_le1 : c ≤ 1
        · have hv0_zero : v0 = 0 := max_eq_left (by linarith)
          have hu0_le1 : u0 ≤ 1 := min_le_left 1 _
          have hu_le1 : uStar q ≤ 1 := by
            by_cases hc_nonpos : c ≤ 0
            · have : u0 = 0 := by simp [u0, max_eq_left hc_nonpos]
              nlinarith [huStar q, hvStar q]
            · push Not at hc_nonpos
              have : u0 = c := by simp [u0, max_eq_right hc_nonpos.le, min_eq_right hc_le1]
              nlinarith [huStar q, hvStar q]
          nlinarith [hvStar q]
        · push Not at hc_le1
          have hu0_eq1 : u0 = 1 := by
            simp [u0, max_eq_right (by linarith : (0 : ℝ) ≤ c), min_eq_left hc_le1.le]
          nlinarith
      refine ⟨hu_eq, ?_⟩
      rw [hu_eq] at hdiff
      linarith
    have hobjStar : bcdSubproblemObj ε uStar vStar WiStar = blockObj WiStar := by
      rw [bcdSubproblemObj_def]
      dsimp only [blockObj]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      obtain ⟨_, _, _, heq0⟩ :=
        oneSidedHuber_eq_epigraph_witness (bcdBlockResidual h σSq γ cell i omegaOther WiStar q)
      rw [(hq_eq q).1, (hq_eq q).2, ← heq0]
    refine ⟨hWiMem, fun q ↦ (hq_eq q).1, fun q ↦ (hq_eq q).2, fun Wi hWi ↦ ?_⟩
    let uW : ι → ℝ := fun q ↦ min 1 (max 0 (bcdBlockResidual h σSq γ cell i omegaOther Wi q))
    let vW : ι → ℝ := fun q ↦ max 0 (bcdBlockResidual h σSq γ cell i omegaOther Wi q - 1)
    have hfeasW : IsBcdSubproblemFeasible h σSq γ pMax cell i omegaOther uW vW Wi := by
      refine ⟨fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, hWi.2, hWi.1⟩
      · exact (oneSidedHuber_eq_epigraph_witness _).1
      · exact (oneSidedHuber_eq_epigraph_witness _).2.1
      · exact (oneSidedHuber_eq_epigraph_witness _).2.2.1
    have hle := hopt uW vW Wi hfeasW
    have hobjW : bcdSubproblemObj ε uW vW Wi = blockObj Wi := by
      rw [bcdSubproblemObj_def]
      dsimp only [blockObj]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      exact (oneSidedHuber_eq_epigraph_witness _).2.2.2.symm
    rw [hobjStar, hobjW] at hle
    exact hle
  · rintro ⟨hWiMem, huStar_eq, hvStar_eq, hmin⟩
    have hfeasStar : IsBcdSubproblemFeasible h σSq γ pMax cell i omegaOther uStar vStar WiStar := by
      refine ⟨fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, hWiMem.2, hWiMem.1⟩
      · rw [huStar_eq q, hvStar_eq q]; exact (oneSidedHuber_eq_epigraph_witness _).1
      · rw [huStar_eq q]; exact (oneSidedHuber_eq_epigraph_witness _).2.1
      · rw [hvStar_eq q]; exact (oneSidedHuber_eq_epigraph_witness _).2.2.1
    have hobjStar : bcdSubproblemObj ε uStar vStar WiStar = blockObj WiStar := by
      rw [bcdSubproblemObj_def]
      dsimp only [blockObj]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [huStar_eq q, hvStar_eq q]
      exact (oneSidedHuber_eq_epigraph_witness _).2.2.2.symm
    refine ⟨hfeasStar, fun u v Wi ⟨hres, hu, hv, hpwr, hpsd⟩ ↦ ?_⟩
    rw [hobjStar]
    have hblock_le : blockObj Wi ≤ bcdSubproblemObj ε u v Wi := by
      dsimp only [blockObj]
      rw [bcdSubproblemObj_def]
      refine add_le_add (Finset.sum_le_sum fun q _ ↦ ?_) le_rfl
      exact oneSidedHuber_le_half_sq_add (hres q) (hv q)
    exact (hmin ⟨hpsd, hpwr⟩).trans hblock_le

/-- **Equivalence between `\eqref{eq:mcadm_bcd_1}` and block minimization of `jacobHuberObj`
(`asilomar_revised_v2.tex:475-511`)**: given broadcast scalars `omegaOther j q` from `j ≠ i`,
solving `\eqref{eq:mcadm_bcd_1}` at BS `i` is equivalent to minimizing `jacobHuberObj` over
`Wi ∈ bsFeasibleSet pMax cell i`. -/
theorem bcdSubproblem_equiv_block_huber
    (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ) (pMax : Fin M → ℝ)
    (cell : ι → Fin M) (i : Fin M)
    (Wblk : ∀ j : Fin M, cellUsers cell j → Matrix (Fin N) (Fin N) ℂ)
    (omegaOther : Fin M → ι → ℝ)
    (homega : ∀ j ≠ i, ∀ q,
      backhaulScalar h σSq γ cell (assembleBlocks cell Wblk) j q = omegaOther j q)
    (ε : ℝ) (uStar vStar : ι → ℝ) (WiStar : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) :
    (IsBcdSubproblemFeasible h σSq γ pMax cell i omegaOther uStar vStar WiStar ∧
      ∀ u v Wi, IsBcdSubproblemFeasible h σSq γ pMax cell i omegaOther u v Wi →
        bcdSubproblemObj ε uStar vStar WiStar ≤ bcdSubproblemObj ε u v Wi) ↔
      (WiStar ∈ bsFeasibleSet (N := N) pMax cell i ∧
        (∀ q, uStar q =
          min 1 (max 0 (bcdBlockResidual h σSq γ cell i omegaOther WiStar q))) ∧
        (∀ q, vStar q =
          max 0 (bcdBlockResidual h σSq γ cell i omegaOther WiStar q - 1)) ∧
        IsMinOn (fun Wi ↦ jacobHuberObj h σSq γ cell ε
          (assembleBlocks cell (Function.update Wblk i Wi)))
          (bsFeasibleSet (N := N) pMax cell i) WiStar) := by
  rw [isMinOn_bcdSubproblem_iff_block_huber]
  have hconst_diff : ∀ Wi : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ,
      jacobHuberObj h σSq γ cell ε (assembleBlocks cell (Function.update Wblk i Wi)) =
        ((∑ q : ι, oneSidedHuber (bcdBlockResidual h σSq γ cell i omegaOther Wi q)) +
          ∑ m : cellUsers cell i, ε * ((Wi m).trace).re) +
          ∑ j ∈ Finset.univ.erase i,
            ∑ m : cellUsers cell j, ε * ((Wblk j m).trace).re := by
    intro Wi
    have hasm : assembleBlocks cell (Function.update Wblk i Wi) =
        fun r ↦ if hr : cell r = i then Wi ⟨r, mem_cellUsers.mpr hr⟩
          else assembleBlocks cell Wblk r := by
      ext r
      by_cases hr : cell r = i
      · subst hr; simp [assembleBlocks_def]
      · simp [assembleBlocks_def, hr]
    rw [jacobHuberObj_def, Finset.sum_add_distrib]
    have hhub : ∑ q : ι, oneSidedHuber (sinrResidual h σSq γ cell
        (assembleBlocks cell (Function.update Wblk i Wi)) q) =
        ∑ q : ι, oneSidedHuber (bcdBlockResidual h σSq γ cell i omegaOther Wi q) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hasm, sinrResidual_updateBlock_eq_bcdBlockResidual h σSq γ cell i
        (assembleBlocks cell Wblk) omegaOther homega Wi q]
    have htr : ∑ q : ι, ε * ((assembleBlocks cell (Function.update Wblk i Wi) q).trace).re =
        (∑ m : cellUsers cell i, ε * ((Wi m).trace).re) +
          ∑ j ∈ Finset.univ.erase i,
            ∑ m : cellUsers cell j, ε * ((Wblk j m).trace).re := by
      rw [← sum_cellUsers cell (fun q ↦
        ε * ((assembleBlocks cell (Function.update Wblk i Wi) q).trace).re),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · rw [← Finset.sum_attach (cellUsers cell i)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [assembleBlocks_apply_of_mem, Function.update_self]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [← Finset.sum_attach (cellUsers cell j)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [assembleBlocks_apply_of_mem, Function.update_of_ne hji]
    rw [hhub, htr]
    ring
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hmin Wi hWi
    have hle := hmin hWi
    rw [Set.mem_ofPred_eq] at hle ⊢
    dsimp only at hle ⊢
    rw [hconst_diff WiStar, hconst_diff Wi]
    linarith
  · intro hmin Wi hWi
    have hle := hmin hWi
    rw [Set.mem_ofPred_eq] at hle ⊢
    dsimp only at hle ⊢
    rw [hconst_diff WiStar, hconst_diff Wi] at hle
    linarith

end BackhaulDecomposition

section ConvexitySmoothnessCompactness

variable {M N : ℕ} {ι : Type*} [Fintype ι]

/-- Nonemptiness of the `i`-th BS feasible block `bsFeasibleSet` whenever `0 ≤ P_{\max,i}`. -/
theorem bsFeasibleSet_nonempty {pMax : Fin M → ℝ} {i : Fin M} (hp : 0 ≤ pMax i)
    (cell : ι → Fin M) :
    (bsFeasibleSet (N := N) pMax cell i).Nonempty := by
  refine ⟨0, fun _ ↦ Matrix.PosSemidef.zero, ?_⟩
  simpa using hp

/-- Convexity of the `i`-th BS feasible block `bsFeasibleSet` (`asilomar_revised_v2.tex:521`). -/
theorem bsFeasibleSet_convex (pMax : Fin M → ℝ) (cell : ι → Fin M) (i : Fin M) :
    Convex ℝ (bsFeasibleSet (N := N) pMax cell i) := by
  rintro Wi₁ ⟨hpsd₁, hpwr₁⟩ Wi₂ ⟨hpsd₂, hpwr₂⟩ a b ha hb hab
  refine ⟨fun m ↦ ?_, ?_⟩
  · have ha_c : (0 : ℂ) ≤ (a : ℂ) := by exact_mod_cast ha
    have hb_c : (0 : ℂ) ≤ (b : ℂ) := by exact_mod_cast hb
    simpa [Pi.add_apply, Pi.smul_apply, Complex.real_smul] using
      ((hpsd₁ m).smul ha_c).add ((hpsd₂ m).smul hb_c)
  · have htr : ∑ m : cellUsers cell i, (((a • Wi₁ + b • Wi₂) m).trace).re =
        a * (∑ m : cellUsers cell i, ((Wi₁ m).trace).re) +
          b * (∑ m : cellUsers cell i, ((Wi₂ m).trace).re) := by
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Matrix.trace_add,
        Matrix.trace_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      ∑ m : cellUsers cell i, (((a • Wi₁ + b • Wi₂) m).trace).re
        = a * (∑ m : cellUsers cell i, ((Wi₁ m).trace).re) +
            b * (∑ m : cellUsers cell i, ((Wi₂ m).trace).re) := htr
      _ ≤ a * pMax i + b * pMax i :=
            add_le_add (mul_le_mul_of_nonneg_left hpwr₁ ha) (mul_le_mul_of_nonneg_left hpwr₂ hb)
      _ = (a + b) * pMax i := by ring
      _ = pMax i := by rw [hab, one_mul]

private lemma mul_star_self_re (z : ℂ) : (z * star z).re = Complex.normSq z := by
  simp [Complex.mul_re, Complex.normSq_apply]

private lemma posSemidef_entry_norm_le_trace {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosSemidef)
    (a b : Fin N) :
    ‖A a b‖ ≤ (A.trace).re := by
  have hdiag_le : ∀ k : Fin N, (A k k).re ≤ (A.trace).re := by
    intro k
    have hnonneg : ∀ j : Fin N, 0 ≤ (A j j).re := fun j ↦
      (Complex.le_def.mp (hA.diag_nonneg (i := j))).1
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using
      Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ k)
  have ha_nonneg : 0 ≤ (A a a).re := (Complex.le_def.mp (hA.diag_nonneg (i := a))).1
  have hb_nonneg : 0 ≤ (A b b).re := (Complex.le_def.mp (hA.diag_nonneg (i := b))).1
  have hsingle : ∀ x y : Fin N,
      star (Pi.single x (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single y (1 : ℂ)) = A x y := fun x y ↦ by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hquad_pair : ∀ (α β : ℂ),
      0 ≤ (star α * α * A a a + star α * β * A a b +
        star β * α * star (A a b) + star β * β * A b b).re := by
    intro α β
    let u : Fin N → ℂ := α • Pi.single a 1 + β • Pi.single b 1
    have hq : 0 ≤ (star u ⬝ᵥ (A *ᵥ u)).re :=
      (Complex.le_def.mp (hA.dotProduct_mulVec_nonneg u)).1
    have hba : A b a = star (A a b) := by
      have hherm := congrArg star (congrFun (congrFun hA.isHermitian a) b)
      simpa [Matrix.conjTranspose_apply] using hherm
    have hexp : star u ⬝ᵥ (A *ᵥ u) =
        star α * α * A a a + star α * β * A a b +
          star β * α * star (A a b) + star β * β * A b b := by
      simp only [u, star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hsingle, hba]
      ring
    rwa [hexp] at hq
  have hsq : ‖A a b‖ ^ 2 ≤ (A a a).re * (A b b).re := by
    by_cases hb0 : (A b b).re = 0
    · have hzero : A a b = 0 := by
        by_contra hne
        have hpos : 0 < Complex.normSq (A a b) := Complex.normSq_pos.mpr hne
        let t : ℝ := ((A a a).re + 1) / (2 * Complex.normSq (A a b))
        have hb_im : (A b b).im = 0 := (Complex.le_def.mp (hA.diag_nonneg (i := b))).2.symm
        have hbb0 : A b b = 0 := Complex.ext hb0 hb_im
        have hq := hquad_pair (1 : ℂ) (-((t : ℂ) * star (A a b)))
        have hsimp_c :
            star (1 : ℂ) * (1 : ℂ) * A a a +
              star (1 : ℂ) * (-((t : ℂ) * star (A a b))) * A a b +
              star (-((t : ℂ) * star (A a b))) * (1 : ℂ) * star (A a b) +
              star (-((t : ℂ) * star (A a b))) * (-((t : ℂ) * star (A a b))) * A b b =
            A a a - ((2 * t : ℝ) : ℂ) * (A a b * star (A a b)) := by
          rw [hbb0]
          simp only [star_one, star_neg, star_mul', Complex.star_def, starRingEnd_self_apply,
            Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_ofNat]
          ring
        rw [hsimp_c, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_star_self_re, zero_mul, sub_zero] at hq
        have ht_cancel : 2 * t * Complex.normSq (A a b) = (A a a).re + 1 := by
          dsimp only [t]
          field_simp [hpos.ne']
        linarith
      simp [hzero, hb0]
    · have hb_pos : 0 < (A b b).re := lt_of_le_of_ne hb_nonneg (Ne.symm hb0)
      have hb_im : (A b b).im = 0 := (Complex.le_def.mp (hA.diag_nonneg (i := b))).2.symm
      have hbb_eq : ((A b b).re : ℂ) = A b b := Complex.ext rfl hb_im.symm
      have hbb_star : star (A b b) = A b b := by
        have hherm := congrFun (congrFun hA.isHermitian b) b
        simpa [Matrix.conjTranspose_apply] using hherm
      have hq := hquad_pair ((A b b).re : ℂ) (-star (A a b))
      have hsimp_c :
          star ((A b b).re : ℂ) * ((A b b).re : ℂ) * A a a +
            star ((A b b).re : ℂ) * (-star (A a b)) * A a b +
            star (-star (A a b)) * ((A b b).re : ℂ) * star (A a b) +
            star (-star (A a b)) * (-star (A a b)) * A b b =
          ((A b b).re : ℂ) * (((A b b).re : ℂ) * A a a - (A a b * star (A a b))) := by
        simp only [star_neg, star_star, hbb_eq, hbb_star]
        ring
      rw [hsimp_c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        mul_star_self_re] at hq
      have hsub_nonneg : 0 ≤ (A b b).re * (A a a).re - Complex.normSq (A a b) :=
        nonneg_of_mul_nonneg_right hq hb_pos
      rw [← Complex.normSq_eq_norm_sq]
      linarith
  have htr_nonneg : 0 ≤ (A.trace).re := trace_posSemidef_re_nonneg hA
  have hsq_tr : ‖A a b‖ ^ 2 ≤ (A.trace).re ^ 2 := by
    calc
      ‖A a b‖ ^ 2 ≤ (A a a).re * (A b b).re := hsq
      _ ≤ (A.trace).re * (A.trace).re :=
            mul_le_mul (hdiag_le a) (hdiag_le b) hb_nonneg htr_nonneg
      _ = (A.trace).re ^ 2 := (sq _).symm
  nlinarith [norm_nonneg (A a b)]

/-- Compactness of the `i`-th BS feasible block `bsFeasibleSet` (`asilomar_revised_v2.tex:521`). -/
theorem bsFeasibleSet_isCompact (pMax : Fin M → ℝ) (cell : ι → Fin M) (i : Fin M) :
    IsCompact (bsFeasibleSet (N := N) pMax cell i) := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
  · have hpsd_iff : ∀ W : Matrix (Fin N) (Fin N) ℂ, W.PosSemidef ↔
        (∀ j k : Fin N, star (W k j) = W j k) ∧
        (∀ x : Fin N → ℂ, 0 ≤ (star x ⬝ᵥ (W *ᵥ x)).re ∧ (star x ⬝ᵥ (W *ᵥ x)).im = 0) := by
      intro W
      refine ⟨fun hW ↦ ⟨fun j k ↦ ?_, fun x ↦ ?_⟩, fun ⟨hherm, hquad⟩ ↦ ?_⟩
      · have h := congrFun (congrFun hW.isHermitian j) k
        simpa [Matrix.conjTranspose_apply] using h
      · have hq := Complex.le_def.mp (hW.dotProduct_mulVec_nonneg x)
        exact ⟨hq.1, hq.2.symm⟩
      · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦
          Complex.le_def.mpr ⟨(hquad x).1, (hquad x).2.symm⟩
        ext j k
        simpa [Matrix.conjTranspose_apply] using hherm j k
    have hpsd_closed : IsClosed {Wi : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ |
        ∀ m, (Wi m).PosSemidef} := by
      have heq : {Wi : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ | ∀ m, (Wi m).PosSemidef} =
          (⋂ m : cellUsers cell i, ⋂ j : Fin N, ⋂ k : Fin N,
            {Wi | star (Wi m k j) = Wi m j k}) ∩
          (⋂ m : cellUsers cell i, ⋂ x : Fin N → ℂ,
            {Wi | 0 ≤ (star x ⬝ᵥ (Wi m *ᵥ x)).re ∧ (star x ⬝ᵥ (Wi m *ᵥ x)).im = 0}) := by
        ext Wi
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, hpsd_iff]
        exact ⟨fun h ↦ ⟨fun m j k ↦ (h m).1 j k, fun m x ↦ (h m).2 x⟩,
          fun ⟨h1, h2⟩ m ↦ ⟨fun j k ↦ h1 m j k, fun x ↦ h2 m x⟩⟩
      rw [heq]
      refine IsClosed.inter ?_ ?_
      · refine isClosed_iInter fun m ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ ?_
        have h1 : Continuous (fun Wi : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ ↦
            star (Wi m k j)) :=
          continuous_star.comp ((continuous_apply j).comp ((continuous_apply k).comp
            (continuous_apply m)))
        have h2 : Continuous (fun Wi : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ ↦
            Wi m j k) :=
          (continuous_apply k).comp ((continuous_apply j).comp (continuous_apply m))
        exact isClosed_eq h1 h2
      · refine isClosed_iInter fun m ↦ isClosed_iInter fun x ↦ ?_
        let qLin : (cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℝ] ℂ :=
          { toFun := fun Wi ↦ star x ⬝ᵥ (Wi m *ᵥ x)
            map_add' := fun W₁ W₂ ↦ by
              simp [Pi.add_apply, Matrix.add_mulVec, dotProduct_add]
            map_smul' := fun c W ↦ by
              have hsmul : (c • W) m = (c : ℂ) • W m := by ext a b; simp [Complex.real_smul]
              simp only [RingHom.id_apply, hsmul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
              rw [Complex.real_smul] }
        have hquad_cont : Continuous (fun Wi : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ ↦
            star x ⬝ᵥ (Wi m *ᵥ x)) := qLin.toContinuousLinearMap.continuous
        exact IsClosed.inter (isClosed_le continuous_const (Complex.continuous_re.comp hquad_cont))
          (isClosed_eq (Complex.continuous_im.comp hquad_cont) continuous_const)
    let trLin : (cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℝ] ℝ :=
      { toFun := fun Wi ↦ ∑ m : cellUsers cell i, ((Wi m).trace).re
        map_add' := fun W₁ W₂ ↦ by
          simp [Pi.add_apply, Matrix.trace_add, Complex.add_re, Finset.sum_add_distrib]
        map_smul' := fun c W ↦ by
          simp [Pi.smul_apply, Complex.real_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, ← Finset.mul_sum] }
    have htr_closed : IsClosed {Wi : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ |
        ∑ m : cellUsers cell i, ((Wi m).trace).re ≤ pMax i} :=
      isClosed_le trLin.toContinuousLinearMap.continuous continuous_const
    exact hpsd_closed.inter htr_closed
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨max 0 (pMax i), fun Wi ⟨hpsd, hpwr⟩ ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (le_max_left 0 (pMax i))]
    intro m
    rw [Matrix.norm_le_iff (le_max_left 0 (pMax i))]
    intro a b
    have h1 := posSemidef_entry_norm_le_trace (hpsd m) a b
    have h2 : ((Wi m).trace).re ≤ ∑ m' : cellUsers cell i, ((Wi m').trace).re :=
      Finset.single_le_sum (fun m' _ ↦ trace_posSemidef_re_nonneg (hpsd m')) (Finset.mem_univ m)
    exact h1.trans (h2.trans (hpwr.trans (le_max_right 0 (pMax i))))

variable [DecidableEq ι]

private noncomputable def sinrResidualLinear (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) (q : ι) : (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℝ] ℝ where
  toFun W := sinrResidual h σSq γ cell W q - 1
  map_add' W₁ W₂ := by
    simp only [sinrResidual_def, Pi.add_apply, Finset.sum_add_distrib, add_sub_add_comm,
      Matrix.mul_add, Matrix.trace_add, Complex.add_re, smul_add]
    ring
  map_smul' c W := by
    have hc : ∀ A : Matrix (Fin N) (Fin N) ℂ, ((c • A).trace).re = c * (A.trace).re := by
      intro A
      have hsmul : c • A = (c : ℂ) • A := by ext a b; simp [Complex.real_smul]
      rw [hsmul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hsum1 : ∑ j ∈ Finset.univ.erase (cell q),
        ((channelMat h σSq j q * ∑ m ∈ cellUsers cell j, (c • W) m).trace).re =
        c * ∑ j ∈ Finset.univ.erase (cell q),
          ((channelMat h σSq j q * ∑ m ∈ cellUsers cell j, W m).trace).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.smul_apply, ← Finset.smul_sum, Matrix.mul_smul, hc]
    have hself : ((channelMat h σSq (cell q) q *
        ((∑ m ∈ (cellUsers cell (cell q)).erase q, (c • W) m) -
          ((1 / γ q : ℝ) : ℂ) • (c • W) q)).trace).re =
        c * ((channelMat h σSq (cell q) q *
          ((∑ m ∈ (cellUsers cell (cell q)).erase q, W m) -
            ((1 / γ q : ℝ) : ℂ) • W q)).trace).re := by
      have hsmul_comm : ((1 / γ q : ℝ) : ℂ) • (c • W q) = c • (((1 / γ q : ℝ) : ℂ) • W q) :=
        smul_comm _ _ _
      simp only [Pi.smul_apply, ← Finset.smul_sum, hsmul_comm, ← smul_sub, Matrix.mul_smul, hc]
    simp only [sinrResidual_def, RingHom.id_apply, smul_eq_mul, hsum1, hself]
    ring

private noncomputable def traceTermLinear (ε : ℝ) (q : ι) :
    (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℝ] ℝ where
  toFun W := ε * ((W q).trace).re
  map_add' W₁ W₂ := by
    simp only [Pi.add_apply, Matrix.trace_add, Complex.add_re]
    ring
  map_smul' c W := by
    simp only [Pi.smul_apply, Complex.real_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply]
    ring

/-- **Continuous differentiability of `jacobHuberObj` (`asilomar_revised_v2.tex:521`)**:
`jacobHuberObj` is Fréchet differentiable everywhere. -/
theorem jacobHuberObj_differentiable (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) (ε : ℝ) :
    Differentiable ℝ (jacobHuberObj h σSq γ cell ε) := by
  have heq : jacobHuberObj h σSq γ cell ε = fun W ↦ ∑ q : ι,
      (oneSidedHuber ((1 : ℝ) + sinrResidualLinear h σSq γ cell q W) + traceTermLinear ε q W) := by
    ext W
    rw [jacobHuberObj_def]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [sinrResidualLinear, traceTermLinear]
  rw [heq]
  refine Differentiable.fun_sum fun q _ ↦ ?_
  have hlin1 : Differentiable ℝ (fun W ↦ (1 : ℝ) + sinrResidualLinear h σSq γ cell q W) :=
    (differentiable_const (1 : ℝ)).add
      (sinrResidualLinear h σSq γ cell q).toContinuousLinearMap.differentiable
  exact (oneSidedHuber_differentiable.comp hlin1).add
    (traceTermLinear ε q).toContinuousLinearMap.differentiable

/-- **Convexity of `jacobHuberObj` (`asilomar_revised_v2.tex:521`)**:
`jacobHuberObj` is convex on `Set.univ`. -/
theorem jacobHuberObj_convexOn (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) (ε : ℝ) :
    ConvexOn ℝ Set.univ (jacobHuberObj h σSq γ cell ε) := by
  have heq : jacobHuberObj h σSq γ cell ε = fun W ↦ ∑ q : ι,
      (oneSidedHuber ((1 : ℝ) + sinrResidualLinear h σSq γ cell q W) + traceTermLinear ε q W) := by
    ext W
    rw [jacobHuberObj_def]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [sinrResidualLinear, traceTermLinear]
  suffices hsum : ∀ s : Finset ι, ConvexOn ℝ Set.univ (fun W ↦ ∑ q ∈ s,
      (oneSidedHuber ((1 : ℝ) + sinrResidualLinear h σSq γ cell q W) + traceTermLinear ε q W)) by
    simpa [heq] using hsum Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (convexOn_const (0 : ℝ) convex_univ)
  | insert q s hq ih =>
    have hq_hub : ConvexOn ℝ Set.univ
        (fun W ↦ oneSidedHuber ((1 : ℝ) + sinrResidualLinear h σSq γ cell q W)) := by
      refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab ↦ ?_⟩
      dsimp only
      have hlin_eq : (1 : ℝ) + sinrResidualLinear h σSq γ cell q (a • W₁ + b • W₂) =
          a * ((1 : ℝ) + sinrResidualLinear h σSq γ cell q W₁) +
            b * ((1 : ℝ) + sinrResidualLinear h σSq γ cell q W₂) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        calc
          (1 : ℝ) + (a * sinrResidualLinear h σSq γ cell q W₁ +
              b * sinrResidualLinear h σSq γ cell q W₂)
            = (a + b) * 1 + (a * sinrResidualLinear h σSq γ cell q W₁ +
                b * sinrResidualLinear h σSq γ cell q W₂) := by rw [hab, one_mul]
          _ = a * ((1 : ℝ) + sinrResidualLinear h σSq γ cell q W₁) +
                b * ((1 : ℝ) + sinrResidualLinear h σSq γ cell q W₂) := by ring
      rw [hlin_eq]
      simpa [smul_eq_mul] using
        oneSidedHuber_convexOn.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    have hq_conv : ConvexOn ℝ Set.univ (fun W ↦
        oneSidedHuber ((1 : ℝ) + sinrResidualLinear h σSq γ cell q W) + traceTermLinear ε q W) :=
      hq_hub.add ((traceTermLinear ε q).convexOn convex_univ)
    convert hq_conv.add ih using 1
    ext W
    simp [Finset.sum_insert hq]

end ConvexitySmoothnessCompactness

section Fact1AndProposition2

variable {M N : ℕ} {ι : Type*} [Fintype ι]

/-- Product-set membership of per-BS blocks `B` is equivalent to `IsSdrFeasible` for
`assembleBlocks cell B`. -/
theorem assembleBlocks_mem_isSdrFeasible_iff (pMax : Fin M → ℝ) (cell : ι → Fin M)
    (B : ∀ i : Fin M, cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) :
    IsSdrFeasible pMax cell (assembleBlocks cell B) ↔
      B ∈ Set.pi Set.univ (bsFeasibleSet (N := N) pMax cell) := by
  rw [isSdrFeasible_def, Set.mem_univ_pi]
  constructor
  · rintro ⟨hpsd, hpwr⟩ i
    refine ⟨fun m ↦ ?_, ?_⟩
    · have hm := hpsd m.1
      rwa [assembleBlocks_apply_of_mem] at hm
    · have hp := hpwr i
      rw [bsTracePower_def, ← Finset.sum_attach (cellUsers cell i)] at hp
      refine (Finset.sum_le_sum fun m _ ↦ ?_).trans hp
      rw [assembleBlocks_apply_of_mem]
  · intro hB
    refine ⟨fun q ↦ (hB (cell q)).1 ⟨q, mem_cellUsers.mpr rfl⟩, fun i ↦ ?_⟩
    rw [bsTracePower_def, ← Finset.sum_attach (cellUsers cell i)]
    refine (Finset.sum_le_sum fun m _ ↦ ?_).trans (hB i).2
    rw [assembleBlocks_apply_of_mem]

private noncomputable def assembleBlocksLinear (cell : ι → Fin M) :
    (∀ i : Fin M, cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℝ]
      (ι → Matrix (Fin N) (Fin N) ℂ) where
  toFun := assembleBlocks cell
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [DecidableEq ι]

/-- **Fact 1 (existence of limit points, `asilomar_revised_v2.tex:517-521`, Grippo--Sciandrone
2000 Proposition 6)**: every cyclic BCD sequence `Wblk` for the Huber-smoothed JACoB problem
`\eqref{eq:mcadm_huber}` admits at least one SDR-feasible cluster point. -/
theorem bcd_exists_clusterPt (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (pMax : Fin M → ℝ) (cell : ι → Fin M) (ε : ℝ)
    {Wblk : ℕ → ∀ i : Fin M, cellUsers cell i → Matrix (Fin N) (Fin N) ℂ}
    (hWblk : Optimization.IsCyclicBlockCoordinateSequence
      (bsFeasibleSet (N := N) pMax cell)
      (fun B ↦ jacobHuberObj h σSq γ cell ε (assembleBlocks cell B)) Wblk) :
    ∃ WblkLim : ∀ i : Fin M, cellUsers cell i → Matrix (Fin N) (Fin N) ℂ,
      IsSdrFeasible pMax cell (assembleBlocks cell WblkLim) ∧
      MapClusterPt WblkLim atTop Wblk := by
  let F : (∀ i : Fin M, cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) → ℝ :=
    fun B ↦ jacobHuberObj h σSq γ cell ε (assembleBlocks cell B)
  have hF_conv : ConvexOn ℝ Set.univ F := by
    have heq : F = (jacobHuberObj h σSq γ cell ε) ∘ (assembleBlocksLinear cell) := rfl
    rw [heq]
    exact (jacobHuberObj_convexOn h σSq γ cell ε).comp_linearMap (assembleBlocksLinear cell)
  have hF_diff : Differentiable ℝ F :=
    (jacobHuberObj_differentiable h σSq γ cell ε).comp
      (assembleBlocksLinear cell).toContinuousLinearMap.differentiable
  obtain ⟨WblkLim, hmem, hclust, _⟩ :=
    Optimization.BlockCoordinateDescent.exists_globalMinimizer_of_cyclicBCD
      (fun i ↦ bsFeasibleSet_isCompact pMax cell i) (fun i ↦ bsFeasibleSet_convex pMax cell i)
      hF_conv hF_diff hWblk
  exact ⟨WblkLim, (assembleBlocks_mem_isSdrFeasible_iff pMax cell WblkLim).mpr hmem, hclust⟩

/-- **Fact 1 (global optimality of limit points, `asilomar_revised_v2.tex:517-521`,
Grippo--Sciandrone 2000 Proposition 6)**: every cluster point of a cyclic BCD sequence `Wblk`
for `\eqref{eq:mcadm_huber}` is SDR-feasible and globally minimizes `jacobHuberObj`. -/
theorem bcd_clusterPt_isMinOn (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (pMax : Fin M → ℝ) (cell : ι → Fin M) (ε : ℝ)
    {Wblk : ℕ → ∀ i : Fin M, cellUsers cell i → Matrix (Fin N) (Fin N) ℂ}
    (hWblk : Optimization.IsCyclicBlockCoordinateSequence
      (bsFeasibleSet (N := N) pMax cell)
      (fun B ↦ jacobHuberObj h σSq γ cell ε (assembleBlocks cell B)) Wblk)
    {WblkLim : ∀ i : Fin M, cellUsers cell i → Matrix (Fin N) (Fin N) ℂ}
    (hclust : MapClusterPt WblkLim atTop Wblk) :
    IsSdrFeasible pMax cell (assembleBlocks cell WblkLim) ∧
      ∀ W : ι → Matrix (Fin N) (Fin N) ℂ, IsSdrFeasible pMax cell W →
        jacobHuberObj h σSq γ cell ε (assembleBlocks cell WblkLim) ≤
          jacobHuberObj h σSq γ cell ε W := by
  let F : (∀ i : Fin M, cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) → ℝ :=
    fun B ↦ jacobHuberObj h σSq γ cell ε (assembleBlocks cell B)
  have hF_conv : ConvexOn ℝ Set.univ F := by
    have heq : F = (jacobHuberObj h σSq γ cell ε) ∘ (assembleBlocksLinear cell) := rfl
    rw [heq]
    exact (jacobHuberObj_convexOn h σSq γ cell ε).comp_linearMap (assembleBlocksLinear cell)
  have hF_diff : Differentiable ℝ F :=
    (jacobHuberObj_differentiable h σSq γ cell ε).comp
      (assembleBlocksLinear cell).toContinuousLinearMap.differentiable
  obtain ⟨hmem, hmin⟩ := Optimization.BlockCoordinateDescent.isMinOn_of_mapClusterPt
    (fun i ↦ bsFeasibleSet_isCompact pMax cell i) (fun i ↦ bsFeasibleSet_convex pMax cell i)
    hF_conv hF_diff hWblk hclust
  refine ⟨(assembleBlocks_mem_isSdrFeasible_iff pMax cell WblkLim).mpr hmem, fun W hW ↦ ?_⟩
  let B : ∀ i : Fin M, cellUsers cell i → Matrix (Fin N) (Fin N) ℂ := fun _ m ↦ W m.1
  have hasmB : assembleBlocks cell B = W := rfl
  have hB_mem : B ∈ Set.pi Set.univ (bsFeasibleSet (N := N) pMax cell) :=
    (assembleBlocks_mem_isSdrFeasible_iff pMax cell B).mp (by rwa [hasmB])
  simpa [F, hasmB] using hmin hB_mem

/-- **Proposition 2 (`asilomar_revised_v2.tex:524-526`)**: for `\epsilon > 0` and each base
station `i`, every optimal solution `\mathcal{W}_i^\star` of the `i`-th BS BCD update
subproblem satisfies `\mathrm{rank}(W_m^\star) \le 1` for all `m \in \mathcal{K}_i`. -/
theorem bcd_update_optimal_rank_le_one (h : Fin M → ι → (Fin N → ℂ))
    {σSq : ι → ℝ} (hσ : ∀ q, 0 ≤ σSq q) (γ : ι → ℝ)
    {pMax : Fin M → ℝ} (cell : ι → Fin M) (i : Fin M)
    (omegaOther : Fin M → ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    {WiStar : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ}
    (hfeasStar : WiStar ∈ bsFeasibleSet (N := N) pMax cell i)
    (hopt : IsMinOn (fun Wi ↦
      (∑ q : ι, oneSidedHuber (bcdBlockResidual h σSq γ cell i omegaOther Wi q)) +
        ∑ m : cellUsers cell i, ε * ((Wi m).trace).re)
      (bsFeasibleSet (N := N) pMax cell i) WiStar) :
    ∀ m : cellUsers cell i, (WiStar m).rank ≤ 1 := by
  intro m₀
  let q₀ : ι := m₀.1
  have hq₀_cell : cell q₀ = i := mem_cellUsers.mp m₀.2
  obtain ⟨W', hW'_psd, hW'_rank, hsub_psd, htr_eq, htr_lt⟩ :=
    rankOneReduction_psd (hfeasStar.1 m₀) (h i q₀)
  let WiAlt : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ := Function.update WiStar m₀ W'
  have hfeasAlt : WiAlt ∈ bsFeasibleSet (N := N) pMax cell i := by
    refine ⟨fun m ↦ ?_, ?_⟩
    · by_cases hmm : m = m₀
      · subst hmm; simpa [WiAlt] using hW'_psd
      · simp [WiAlt, Function.update_of_ne hmm, hfeasStar.1 m]
    · have htr_le : (W'.trace).re ≤ ((WiStar m₀).trace).re := by
        by_cases hne : W' = WiStar m₀
        · rw [hne]
        · exact (htr_lt hne).le
      refine (Finset.sum_le_sum fun m _ ↦ ?_).trans hfeasStar.2
      by_cases hmm : m = m₀
      · subst hmm; simpa [WiAlt] using htr_le
      · simp [WiAlt, Function.update_of_ne hmm]
  have hres_q₀ : bcdBlockResidual h σSq γ cell i omegaOther WiAlt q₀ =
      bcdBlockResidual h σSq γ cell i omegaOther WiStar q₀ := by
    simp only [bcdBlockResidual_def, backhaulScalar_def, hq₀_cell, ↓reduceIte]
    congr 1
    have hsum_eq : ∑ r ∈ (cellUsers cell i).erase q₀, extendBlock cell i WiAlt r =
        ∑ r ∈ (cellUsers cell i).erase q₀, extendBlock cell i WiStar r := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrq₀ : r ≠ q₀ := (Finset.mem_erase.mp hr).1
      by_cases hri : cell r = i
      · have hne_m : (⟨r, mem_cellUsers.mpr hri⟩ : cellUsers cell i) ≠ m₀ := fun hm ↦
          hrq₀ (show r = q₀ from congrArg Subtype.val hm)
        simp [extendBlock_def, hri, WiAlt, Function.update_of_ne hne_m]
      · simp [extendBlock_def, hri]
    have hq₀_alt : extendBlock cell i WiAlt q₀ = W' := by
      have hm₀_eq : (⟨q₀, mem_cellUsers.mpr hq₀_cell⟩ : cellUsers cell i) = m₀ := Subtype.ext rfl
      simp [extendBlock_def, hq₀_cell, hm₀_eq, WiAlt]
    have hq₀_star : extendBlock cell i WiStar q₀ = WiStar m₀ := by
      have hm₀_eq : (⟨q₀, mem_cellUsers.mpr hq₀_cell⟩ : cellUsers cell i) = m₀ := Subtype.ext rfl
      simp [extendBlock_def, hq₀_cell, hm₀_eq]
    rw [hsum_eq, hq₀_alt, hq₀_star]
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    congr 2
    simp only [channelMat_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [htr_eq]
  have hres_other : ∀ q : ι, q ≠ q₀ →
      bcdBlockResidual h σSq γ cell i omegaOther WiAlt q ≤
        bcdBlockResidual h σSq γ cell i omegaOther WiStar q := by
    intro q hqq₀
    simp only [bcdBlockResidual_def, backhaulScalar_def]
    refine add_le_add le_rfl ?_
    by_cases hqi : cell q = i
    · simp only [hqi, ↓reduceIte, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      have hself_eq : ((channelMat h σSq i q *
            (((1 / γ q : ℝ) : ℂ) • extendBlock cell i WiAlt q)).trace).re =
          ((channelMat h σSq i q *
            (((1 / γ q : ℝ) : ℂ) • extendBlock cell i WiStar q)).trace).re := by
        have hne_m : (⟨q, mem_cellUsers.mpr hqi⟩ : cellUsers cell i) ≠ m₀ := fun hm ↦
          hqq₀ (show q = q₀ from congrArg Subtype.val hm)
        simp [extendBlock_def, hqi, WiAlt, Function.update_of_ne hne_m]
      rw [hself_eq]
      refine sub_le_sub ?_ le_rfl
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum,
        Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hri : cell r = i := mem_cellUsers.mp (Finset.mem_of_mem_erase hr)
      by_cases hr_eq : r = q₀
      · subst hr_eq
        have hm₀_eq : (⟨q₀, mem_cellUsers.mpr hri⟩ : cellUsers cell i) = m₀ := Subtype.ext rfl
        simpa [extendBlock_def, hri, hm₀_eq, WiAlt] using
          trace_channelMat_mul_le_of_sub_posSemidef (h := h) (hσ q) i hsub_psd
      · have hne_m : (⟨r, mem_cellUsers.mpr hri⟩ : cellUsers cell i) ≠ m₀ := fun hm ↦
          hr_eq (show r = q₀ from congrArg Subtype.val hm)
        simp [extendBlock_def, hri, WiAlt, Function.update_of_ne hne_m]
    · simp only [hqi, ↓reduceIte, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hri : cell r = i := mem_cellUsers.mp hr
      by_cases hr_eq : r = q₀
      · subst hr_eq
        have hm₀_eq : (⟨q₀, mem_cellUsers.mpr hri⟩ : cellUsers cell i) = m₀ := Subtype.ext rfl
        simpa [extendBlock_def, hri, hm₀_eq, WiAlt] using
          trace_channelMat_mul_le_of_sub_posSemidef (h := h) (hσ q) i hsub_psd
      · have hne_m : (⟨r, mem_cellUsers.mpr hri⟩ : cellUsers cell i) ≠ m₀ := fun hm ↦
          hr_eq (show r = q₀ from congrArg Subtype.val hm)
        simp [extendBlock_def, hri, WiAlt, Function.update_of_ne hne_m]
  have hhub_le : ∑ q : ι, oneSidedHuber (bcdBlockResidual h σSq γ cell i omegaOther WiAlt q) ≤
      ∑ q : ι, oneSidedHuber (bcdBlockResidual h σSq γ cell i omegaOther WiStar q) := by
    refine Finset.sum_le_sum fun q _ ↦ ?_
    by_cases hqq₀ : q = q₀
    · subst hqq₀; rw [hres_q₀]
    · exact oneSidedHuber_monotone (hres_other q hqq₀)
  by_cases hne : W' = WiStar m₀
  · rw [← hne]
    exact hW'_rank
  · exfalso
    have htr_strict : (∑ m : cellUsers cell i, ε * ((WiAlt m).trace).re) <
        ∑ m : cellUsers cell i, ε * ((WiStar m).trace).re := by
      refine Finset.sum_lt_sum (fun m _ ↦ ?_) ⟨m₀, Finset.mem_univ m₀, ?_⟩
      · by_cases hmm : m = m₀
        · subst hmm
          simpa [WiAlt] using mul_le_mul_of_nonneg_left (htr_lt hne).le hε.le
        · simp [WiAlt, Function.update_of_ne hmm]
      · simpa [WiAlt] using mul_lt_mul_of_pos_left (htr_lt hne) hε
    have hle_opt := hopt hfeasAlt
    rw [Set.mem_ofPred_eq] at hle_opt
    linarith

/-- **Proposition 2 (epigraph form, `asilomar_revised_v2.tex:524-526`)**: for `\epsilon > 0`,
any optimal solution `(u^\star, v^\star, \mathcal{W}_i^\star)` of `\eqref{eq:mcadm_bcd_1}`
satisfies `\mathrm{rank}(W_m^\star) \le 1` for all `m \in \mathcal{K}_i`. -/
theorem bcd_epigraph_subproblem_optimal_rank_le_one (h : Fin M → ι → (Fin N → ℂ))
    {σSq : ι → ℝ} (hσ : ∀ q, 0 ≤ σSq q) (γ : ι → ℝ)
    {pMax : Fin M → ℝ} (cell : ι → Fin M) (i : Fin M)
    (omegaOther : Fin M → ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    {uStar vStar : ι → ℝ} {WiStar : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ}
    (hfeasStar : IsBcdSubproblemFeasible h σSq γ pMax cell i omegaOther uStar vStar WiStar)
    (hopt : ∀ u v Wi, IsBcdSubproblemFeasible h σSq γ pMax cell i omegaOther u v Wi →
      bcdSubproblemObj ε uStar vStar WiStar ≤ bcdSubproblemObj ε u v Wi) :
    ∀ m : cellUsers cell i, (WiStar m).rank ≤ 1 := by
  obtain ⟨hWiMem, _, _, hmin⟩ :=
    (isMinOn_bcdSubproblem_iff_block_huber h σSq γ pMax cell i omegaOther ε uStar vStar WiStar).mp
      ⟨hfeasStar, hopt⟩
  exact bcd_update_optimal_rank_le_one h hσ γ cell i omegaOther hε hWiMem hmin

end Fact1AndProposition2

end Papers.arxiv_1211_4665

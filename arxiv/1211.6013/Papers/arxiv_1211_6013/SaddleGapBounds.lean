module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehrdad Mahdavi, Tianbao Yang, Rong Jin,
   "Online Stochastic Optimization with Multiple Objectives", arXiv:1211.6013 (v1),
   https://arxiv.org/abs/1211.6013. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1211_6013.Defs
public import PaperLib.Optimization.FirstOrder.ConvexGradient

import Mathlib.Analysis.Convex.Jensen

/-!
# Saddle-Point Properties and Ergodic Gap Bounds (Section 4.1)

KKT optimality properties of saddle points of $\bar{\mathcal{L}}$ and one-step convex-concave
primal-dual gap reductions for Algorithm 1 in Mehrdad Mahdavi, Tianbao Yang, and Rong Jin,
*Online Stochastic Optimization with Multiple Objectives* (`arXiv:1211.6013v1`).

## Main declarations

- `IsSaddlePoint.le_threshold`, `IsSaddlePoint.complementary_slackness`,
  `IsSaddlePoint.isOptimalSolution`: KKT feasibility, complementary slackness, and primal
  optimality of a saddle point.
- `objective_regret_le_of_saddle_gap`, `testDual`, `constraint_violation_le_of_saddle_gap`,
  `saddle_point_obj_gap_le`: regret and constraint violation bounds from ergodic saddle-point gaps.
- `convexOn_expectedLagrangian_left`, `expectedLagrangian_ergodicPrimalAvg_le`,
  `expectedLagrangian_ergodicDualAvg_eq`, `ergodicPrimalAvg_mem_primalBall`,
  `ergodicDualAvg_mem_dualBox`: Jensen and linearity bounds at ergodic averages.
- `martingaleDiffTerm`, `abs_martingaleDiffTerm_le`, `one_step_saddle_gap_bound`: stochastic
  gradient martingale-difference decomposition and one-step projected-gradient inequality.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open scoped InnerProductSpace RealInnerProductSpace
open PaperLib.Optimization.FirstOrder

public section

namespace Papers.arxiv_1211_6013

/-! ### Saddle-Point Properties and Algebraic Gap Reductions -/

section SaddlePointProperties

variable {H : Type*} [NormedAddCommGroup H] {m : ℕ}

/-- Every saddle point `(wStar, lamStar)` of `expectedLagrangian` satisfies all expected
constraints `fbar i wStar ≤ gamma i`. -/
theorem IsSaddlePoint.le_threshold {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ}
    {gamma : Fin m → ℝ} {R : ℝ} {wStar : H} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint fbar0 fbar gamma R wStar lamStar) (i : Fin m) :
    fbar i wStar ≤ gamma i := by
  let lam : EuclideanSpace ℝ (Fin m) := lamStar + EuclideanSpace.single i (1 : ℝ)
  have hlam_nonneg : ∀ j : Fin m, 0 ≤ lam j := by
    intro j
    simp only [lam, PiLp.add_apply, PiLp.single_apply]
    split_ifs <;> linarith [hsp.2.1 j]
  have hmax := hsp.2.2.2 lam hlam_nonneg
  rw [expectedLagrangian_def, expectedLagrangian_def] at hmax
  have hsum : ∑ j : Fin m, lam j * (fbar j wStar - gamma j) =
      (∑ j : Fin m, lamStar j * (fbar j wStar - gamma j)) + (fbar i wStar - gamma i) := by
    have hterm : ∀ j : Fin m, lam j * (fbar j wStar - gamma j) =
        lamStar j * (fbar j wStar - gamma j) +
          (if j = i then fbar j wStar - gamma j else 0) := by
      intro j
      simp only [lam, PiLp.add_apply, PiLp.single_apply]
      split_ifs <;> ring
    simp [hterm, Finset.sum_add_distrib]
  linarith

/-- Every saddle point `(wStar, lamStar)` has `wStar ∈ feasibleSet fbar gamma`. -/
theorem IsSaddlePoint.mem_feasibleSet {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ}
    {gamma : Fin m → ℝ} {R : ℝ} {wStar : H} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint fbar0 fbar gamma R wStar lamStar) :
    wStar ∈ feasibleSet fbar gamma :=
  hsp.le_threshold

/-- Complementary slackness `∑ i, lamStar i * (fbar i wStar - gamma i) = 0` at a saddle point. -/
theorem IsSaddlePoint.complementary_slackness {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ}
    {gamma : Fin m → ℝ} {R : ℝ} {wStar : H} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint fbar0 fbar gamma R wStar lamStar) :
    ∑ i : Fin m, lamStar i * (fbar i wStar - gamma i) = 0 := by
  have hle : ∑ i : Fin m, lamStar i * (fbar i wStar - gamma i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hsp.2.1 i) (sub_nonpos.mpr (hsp.le_threshold i))
  have hge := hsp.2.2.2 0 (fun _ ↦ le_rfl)
  rw [expectedLagrangian_def, expectedLagrangian_def] at hge
  simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hge
  linarith

/-- At a saddle point `(wStar, lamStar)`, the expected Lagrangian equals `fbar0 wStar`. -/
theorem IsSaddlePoint.expectedLagrangian_eq {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ}
    {gamma : Fin m → ℝ} {R : ℝ} {wStar : H} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint fbar0 fbar gamma R wStar lamStar) :
    expectedLagrangian fbar0 fbar gamma wStar lamStar = fbar0 wStar := by
  rw [expectedLagrangian_def, hsp.complementary_slackness, add_zero]

/-- The primal component `wStar` of any saddle point `(wStar, lamStar)` is an optimal solution to
the constrained problem. -/
theorem IsSaddlePoint.isOptimalSolution {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ}
    {gamma : Fin m → ℝ} {R : ℝ} {wStar : H} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint fbar0 fbar gamma R wStar lamStar) :
    IsOptimalSolution fbar0 fbar gamma R wStar := by
  refine ⟨hsp.1, hsp.mem_feasibleSet, fun w hw hw_feas ↦ ?_⟩
  have hmin := hsp.2.2.1 w hw
  rw [hsp.expectedLagrangian_eq, expectedLagrangian_def] at hmin
  have hsum : ∑ i : Fin m, lamStar i * (fbar i w - gamma i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hsp.2.1 i) (sub_nonpos.mpr (hw_feas i))
  linarith

/-- Objective regret bound from the ergodic saddle-point gap at `(wStar, 0)`. -/
theorem objective_regret_le_of_saddle_gap {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ}
    {gamma : Fin m → ℝ} {R eps : ℝ} {wStar : H} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint fbar0 fbar gamma R wStar lamStar)
    {wHat : H} {lamHat : EuclideanSpace ℝ (Fin m)} (hlamHat : ∀ i : Fin m, 0 ≤ lamHat i)
    (hgap : expectedLagrangian fbar0 fbar gamma wHat 0 -
      expectedLagrangian fbar0 fbar gamma wStar lamHat ≤ eps) :
    fbar0 wHat - fbar0 wStar ≤ eps := by
  have h0 : expectedLagrangian fbar0 fbar gamma wHat 0 = fbar0 wHat := by
    simp [expectedLagrangian_def]
  have hstar : expectedLagrangian fbar0 fbar gamma wStar lamHat ≤ fbar0 wStar := by
    rw [expectedLagrangian_def]
    have hsum : ∑ i : Fin m, lamHat i * (fbar i wStar - gamma i) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hlamHat i) (sub_nonpos.mpr (hsp.le_threshold i))
    linarith
  linarith

/-- Dual test vector with `lam0 i` in coordinate `i` and `lamStar j` in coordinates `j ≠ i`. -/
@[expose] def testDual (lam0 : Fin m → ℝ) (lamStar : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ if j = i then lam0 i else lamStar j

theorem testDual_def (lam0 : Fin m → ℝ) (lamStar : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    testDual lam0 lamStar i =
      WithLp.toLp 2 fun j : Fin m ↦ if j = i then lam0 i else lamStar j := rfl

@[simp] theorem testDual_apply (lam0 : Fin m → ℝ) (lamStar : EuclideanSpace ℝ (Fin m))
    (i j : Fin m) :
    testDual lam0 lamStar i j = if j = i then lam0 i else lamStar j := rfl

theorem testDual_mem_dualBox {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ}
    {gamma lam0 : Fin m → ℝ} {R theta : ℝ} {wStar : H} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint fbar0 fbar gamma R wStar lamStar)
    (htheta : 0 ≤ theta) (hlam0_ge : ∀ k : Fin m, lamStar k + theta ≤ lam0 k) (i : Fin m) :
    testDual lam0 lamStar i ∈ dualBox lam0 := by
  intro j
  simp only [testDual_apply]
  split_ifs with hji
  · subst hji
    refine ⟨by linarith [hsp.2.1 j, hlam0_ge j], le_rfl⟩
  · refine ⟨hsp.2.1 j, by linarith [hlam0_ge j]⟩

/-- Constraint violation bound at coordinate `i` from the ergodic saddle-point gap at
`(wStar, testDual lam0 lamStar i)`. -/
theorem constraint_violation_le_of_saddle_gap {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ}
    {gamma lam0 : Fin m → ℝ} {R theta eps : ℝ} {wStar : H} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint fbar0 fbar gamma R wStar lamStar)
    (htheta : 0 < theta) (hlam0_ge : ∀ k : Fin m, lamStar k + theta ≤ lam0 k)
    (heps : 0 ≤ eps)
    {wHat : H} (hwHat : wHat ∈ primalBall R)
    {lamHat : EuclideanSpace ℝ (Fin m)} (hlamHat : ∀ k : Fin m, 0 ≤ lamHat k) (i : Fin m)
    (hgap : expectedLagrangian fbar0 fbar gamma wHat (testDual lam0 lamStar i) -
      expectedLagrangian fbar0 fbar gamma wStar lamHat ≤ eps) :
    fbar i wHat - gamma i ≤ eps / theta := by
  by_cases hviol : fbar i wHat - gamma i ≤ 0
  · exact hviol.trans (by positivity)
  · push Not at hviol
    have h1 := hsp.2.2.2 lamHat hlamHat
    have h2 := hsp.2.2.1 wHat hwHat
    have hdiff :
        expectedLagrangian fbar0 fbar gamma wHat (testDual lam0 lamStar i) -
          expectedLagrangian fbar0 fbar gamma wHat lamStar =
        (lam0 i - lamStar i) * (fbar i wHat - gamma i) := by
      rw [expectedLagrangian_def, expectedLagrangian_def, add_sub_add_left_eq_sub,
        ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin m,
          testDual lam0 lamStar i j * (fbar j wHat - gamma j) -
            lamStar j * (fbar j wHat - gamma j) =
          if j = i then (lam0 i - lamStar i) * (fbar j wHat - gamma j) else 0 := by
        intro j
        simp only [testDual_apply]
        split_ifs with hji
        · subst hji; ring
        · ring
      simp_rw [hterm]
      simp
    have htheta_mul : theta * (fbar i wHat - gamma i) ≤ eps := by
      have hle_lam : theta ≤ lam0 i - lamStar i := by linarith [hlam0_ge i]
      calc theta * (fbar i wHat - gamma i)
          ≤ (lam0 i - lamStar i) * (fbar i wHat - gamma i) :=
            mul_le_mul_of_nonneg_right hle_lam hviol.le
        _ ≤ eps := by linarith
    exact (le_div_iff₀' htheta).mpr htheta_mul

/-- Nonnegativity of `rateBound R D G delta` for `0 ≤ R`, `0 ≤ D`, `0 ≤ G`, and `0 < delta ≤ 1`. -/
theorem rateBound_nonneg {R D G delta : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hG : 0 ≤ G)
    (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1) :
    0 ≤ rateBound R D G delta := by
  rw [rateBound_def]
  have hlog : 0 ≤ Real.log (1 / delta) := Real.log_nonneg (one_le_one_div hdelta0 hdelta1)
  positivity

/-- Tightened constraint threshold
`\hat{\gamma}_i = \gamma_i - \frac{\mu'(\delta)}{\theta\sqrt{T}}` used in Theorem 2. -/
@[expose] noncomputable def tightenedThreshold (gamma : Fin m → ℝ)
    (R D G delta theta : ℝ) (T : ℕ) (i : Fin m) : ℝ :=
  gamma i - rateBound R D G delta / (theta * Real.sqrt (T : ℝ))

theorem tightenedThreshold_def (gamma : Fin m → ℝ)
    (R D G delta theta : ℝ) (T : ℕ) (i : Fin m) :
    tightenedThreshold gamma R D G delta theta T i =
      gamma i - rateBound R D G delta / (theta * Real.sqrt (T : ℝ)) := rfl

/-- Objective value gap `fbar0 wTilde - fbar0 wStar` between the saddle point `wTilde` of the
tightened problem `gammaHat` and the original saddle point `wStar` of `gamma`. -/
theorem saddle_point_obj_gap_le {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ}
    {gamma lam0 : Fin m → ℝ} {R G' delta theta : ℝ} {T : ℕ}
    {wStar wTilde : H} {lamStar lamTilde : EuclideanSpace ℝ (Fin m)}
    (hsp_star : IsSaddlePoint fbar0 fbar gamma R wStar lamStar)
    (hsp_tilde : IsSaddlePoint fbar0 fbar
      (tightenedThreshold gamma R (dualRadius lam0) G' delta theta T) R wTilde lamTilde)
    (hR : 0 ≤ R) (htheta : 0 < theta)
    (hlamTilde_ge : ∀ i : Fin m, lamTilde i + theta ≤ lam0 i)
    (hG' : 0 < G') (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1) :
    fbar0 wTilde - fbar0 wStar ≤
      ((∑ i : Fin m, lam0 i) / theta) *
        (rateBound R (dualRadius lam0) G' delta / Real.sqrt (T : ℝ)) := by
  let D := dualRadius lam0
  let eps_tight := rateBound R D G' delta / (theta * Real.sqrt (T : ℝ))
  have heps_nonneg : 0 ≤ eps_tight :=
    div_nonneg (rateBound_nonneg hR (dualRadius_nonneg lam0) hG'.le hdelta0 hdelta1)
      (mul_nonneg htheta.le (Real.sqrt_nonneg _))
  have hmin := hsp_tilde.2.2.1 wStar hsp_star.1
  rw [hsp_tilde.expectedLagrangian_eq, expectedLagrangian_def] at hmin
  have hsum : ∑ i : Fin m, lamTilde i *
      (fbar i wStar - tightenedThreshold gamma R D G' delta theta T i) ≤
      (∑ i : Fin m, lam0 i) * eps_tight := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        lamTilde i * (fbar i wStar - tightenedThreshold gamma R D G' delta theta T i) ≤
          lam0 i * eps_tight := by
      intro i _
      have hfeas_i : fbar i wStar - tightenedThreshold gamma R D G' delta theta T i ≤
          eps_tight := by
        rw [tightenedThreshold_def]
        linarith [hsp_star.le_threshold i]
      calc lamTilde i * (fbar i wStar - tightenedThreshold gamma R D G' delta theta T i)
          ≤ lamTilde i * eps_tight :=
            mul_le_mul_of_nonneg_left hfeas_i (hsp_tilde.2.1 i)
        _ ≤ lam0 i * eps_tight :=
            mul_le_mul_of_nonneg_right (by linarith [hlamTilde_ge i]) heps_nonneg
    calc ∑ i : Fin m, lamTilde i *
          (fbar i wStar - tightenedThreshold gamma R D G' delta theta T i)
        ≤ ∑ i : Fin m, lam0 i * eps_tight := Finset.sum_le_sum hterm
      _ = (∑ i : Fin m, lam0 i) * eps_tight := (Finset.sum_mul _ _ _).symm
  have hdiv_eq : ((∑ i : Fin m, lam0 i) / theta) *
      (rateBound R D G' delta / Real.sqrt (T : ℝ)) = (∑ i : Fin m, lam0 i) * eps_tight := by
    dsimp only [eps_tight]
    ring
  rw [hdiv_eq]
  linarith

end SaddlePointProperties

/-! ### Convexity and Linearity of the Expected Lagrangian -/

section LagrangianConvexity

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {m : ℕ}

private theorem sum_range_euclidean_apply (T : ℕ)
    (lamSeq : ℕ → EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (∑ t ∈ Finset.range T, lamSeq t) i = ∑ t ∈ Finset.range T, lamSeq t i := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, PiLp.add_apply, ih]

/-- For fixed `lam ≥ 0`, `w ↦ expectedLagrangian fbar0 fbar gamma w lam` is convex on `s`. -/
theorem convexOn_expectedLagrangian_left {s : Set H} (hs : Convex ℝ s)
    {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} (gamma : Fin m → ℝ)
    (hf0 : ConvexOn ℝ s fbar0) (hf : ∀ i : Fin m, ConvexOn ℝ s (fbar i))
    {lam : EuclideanSpace ℝ (Fin m)} (hlam : ∀ i : Fin m, 0 ≤ lam i) :
    ConvexOn ℝ s (fun w ↦ expectedLagrangian fbar0 fbar gamma w lam) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [expectedLagrangian_def, smul_eq_mul]
  have h0 : fbar0 (a • x + b • y) ≤ a * fbar0 x + b * fbar0 y := hf0.2 hx hy ha hb hab
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      lam i * (fbar i (a • x + b • y) - gamma i) ≤
        a * (lam i * (fbar i x - gamma i)) + b * (lam i * (fbar i y - gamma i)) := by
    intro i _
    have hfi : fbar i (a • x + b • y) ≤ a * fbar i x + b * fbar i y :=
      (hf i).2 hx hy ha hb hab
    have hsub : fbar i (a • x + b • y) - gamma i ≤
        a * (fbar i x - gamma i) + b * (fbar i y - gamma i) := by
      calc fbar i (a • x + b • y) - gamma i
          ≤ (a * fbar i x + b * fbar i y) - (a + b) * gamma i := by rw [hab, one_mul]; linarith
        _ = a * (fbar i x - gamma i) + b * (fbar i y - gamma i) := by ring
    calc lam i * (fbar i (a • x + b • y) - gamma i)
        ≤ lam i * (a * (fbar i x - gamma i) + b * (fbar i y - gamma i)) :=
          mul_le_mul_of_nonneg_left hsub (hlam i)
      _ = a * (lam i * (fbar i x - gamma i)) + b * (lam i * (fbar i y - gamma i)) := by ring
  have hsum := Finset.sum_le_sum hi
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith

/-- Jensen's inequality for `expectedLagrangian` at the ergodic primal average. -/
theorem expectedLagrangian_ergodicPrimalAvg_le {s : Set H} (hs : Convex ℝ s)
    {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} (gamma : Fin m → ℝ)
    (hf0 : ConvexOn ℝ s fbar0) (hf : ∀ i : Fin m, ConvexOn ℝ s (fbar i))
    {lam : EuclideanSpace ℝ (Fin m)} (hlam : ∀ i : Fin m, 0 ≤ lam i)
    {T : ℕ} (hT : 0 < T) {wSeq : ℕ → H} (hw : ∀ t ∈ Finset.range T, wSeq t ∈ s) :
    expectedLagrangian fbar0 fbar gamma (ergodicPrimalAvg T wSeq) lam ≤
      ((1 : ℝ) / (T : ℝ)) *
        ∑ t ∈ Finset.range T, expectedLagrangian fbar0 fbar gamma (wSeq t) lam := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hconv := convexOn_expectedLagrangian_left hs gamma hf0 hf hlam
  have hw_nonneg : ∀ t ∈ Finset.range T, (0 : ℝ) ≤ (1 : ℝ) / (T : ℝ) :=
    fun _ _ ↦ by positivity
  have hw_sum : ∑ _t ∈ Finset.range T, ((1 : ℝ) / (T : ℝ)) = 1 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hTpos.ne']
  have hj := hconv.map_sum_le hw_nonneg hw_sum hw
  have havg : ∑ t ∈ Finset.range T, ((1 : ℝ) / (T : ℝ)) • wSeq t = ergodicPrimalAvg T wSeq := by
    rw [ergodicPrimalAvg_def, Finset.smul_sum]
  rw [havg] at hj
  refine hj.trans_eq ?_
  simp only [smul_eq_mul, ← Finset.mul_sum]

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
/-- Linearity of `expectedLagrangian` at the ergodic dual average. -/
theorem expectedLagrangian_ergodicDualAvg_eq
    (fbar0 : H → ℝ) (fbar : Fin m → H → ℝ) (gamma : Fin m → ℝ)
    (w : H) {T : ℕ} (hT : 0 < T) (lamSeq : ℕ → EuclideanSpace ℝ (Fin m)) :
    expectedLagrangian fbar0 fbar gamma w (ergodicDualAvg T lamSeq) =
      ((1 : ℝ) / (T : ℝ)) *
        ∑ t ∈ Finset.range T, expectedLagrangian fbar0 fbar gamma w (lamSeq t) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  simp only [expectedLagrangian_def, ergodicDualAvg_def, PiLp.smul_apply, smul_eq_mul,
    sum_range_euclidean_apply]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
  have h0 : ((1 : ℝ) / (T : ℝ)) * ((T : ℝ) * fbar0 w) = fbar0 w := by
    field_simp [hTpos.ne']
  rw [h0]
  congr 1
  calc ∑ i : Fin m, (((1 : ℝ) / (T : ℝ)) * ∑ t ∈ Finset.range T, (lamSeq t).ofLp i) *
        (fbar i w - gamma i)
      = ∑ i : Fin m, ∑ t ∈ Finset.range T,
          ((1 : ℝ) / (T : ℝ)) * ((lamSeq t).ofLp i * (fbar i w - gamma i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ t ∈ Finset.range T, ∑ i : Fin m,
          ((1 : ℝ) / (T : ℝ)) * ((lamSeq t).ofLp i * (fbar i w - gamma i)) :=
        Finset.sum_comm
    _ = ((1 : ℝ) / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∑ i : Fin m, (lamSeq t).ofLp i * (fbar i w - gamma i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.mul_sum]

/-- The ergodic primal average of iterates in `primalBall R` lies in `primalBall R`. -/
theorem ergodicPrimalAvg_mem_primalBall {R : ℝ} {T : ℕ} (hT : 0 < T)
    {wSeq : ℕ → H} (hw : ∀ t ∈ Finset.range T, wSeq t ∈ primalBall R) :
    ergodicPrimalAvg T wSeq ∈ primalBall R := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [mem_primalBall_iff, ergodicPrimalAvg_def, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  calc ((1 : ℝ) / (T : ℝ)) * ‖∑ t ∈ Finset.range T, wSeq t‖
      ≤ ((1 : ℝ) / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖wSeq t‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ ((1 : ℝ) / (T : ℝ)) * ∑ _t ∈ Finset.range T, R := by
        gcongr with t ht
        exact mem_primalBall_iff.mp (hw t ht)
    _ = R := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hTpos.ne']

/-- The ergodic dual average of iterates in `dualBox lam0` lies in `dualBox lam0`. -/
theorem ergodicDualAvg_mem_dualBox {lam0 : Fin m → ℝ} {T : ℕ} (hT : 0 < T)
    {lamSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    (hlam : ∀ t ∈ Finset.range T, lamSeq t ∈ dualBox lam0) :
    ergodicDualAvg T lamSeq ∈ dualBox lam0 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  intro i
  simp only [ergodicDualAvg_def, PiLp.smul_apply, smul_eq_mul, sum_range_euclidean_apply]
  refine ⟨?_, ?_⟩
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t ht ↦ (hlam t ht i).1)
  · calc ((1 : ℝ) / (T : ℝ)) * ∑ t ∈ Finset.range T, lamSeq t i
        ≤ ((1 : ℝ) / (T : ℝ)) * ∑ _t ∈ Finset.range T, lam0 i := by
          gcongr with t ht
          exact (hlam t ht i).2
      _ = lam0 i := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hTpos.ne']

end LagrangianConvexity

/-! ### Martingale Difference Term and One-Step / Telescoping Saddle-Point Gap Bounds -/

section MartingaleTerm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}

/-- Martingale difference noise term at step `t` evaluated at reference pair `(w, lam)`:
`⟪w_t - w, ∇_w \bar{\mathcal{L}}(w_t, \lambda_t) - ∇_w \mathcal{L}_t(w_t, \lambda_t)⟫ -
 ⟪\lambda_t - \lambda, ∇_\lambda \bar{\mathcal{L}}(w_t, \lambda_t) -
 ∇_\lambda \mathcal{L}_t(w_t, \lambda_t)⟫`. -/
@[expose] noncomputable def martingaleDiffTerm
    (gradFbar0 : H → H) (gradFbar : Fin m → H → H) (fbar : Fin m → H → ℝ)
    (grad0 : ℕ → H → H) (grad : ℕ → Fin m → H → H) (f : ℕ → Fin m → H → ℝ)
    (gamma : Fin m → ℝ) (wSeq : ℕ → H) (lamSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (w : H) (lam : EuclideanSpace ℝ (Fin m)) (t : ℕ) : ℝ :=
  ⟪wSeq t - w, primalGrad gradFbar0 gradFbar (wSeq t) (lamSeq t) -
    primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)⟫_ℝ -
  ⟪lamSeq t - lam, dualGrad fbar gamma (wSeq t) - dualGrad (f t) gamma (wSeq t)⟫_ℝ

theorem martingaleDiffTerm_def
    (gradFbar0 : H → H) (gradFbar : Fin m → H → H) (fbar : Fin m → H → ℝ)
    (grad0 : ℕ → H → H) (grad : ℕ → Fin m → H → H) (f : ℕ → Fin m → H → ℝ)
    (gamma : Fin m → ℝ) (wSeq : ℕ → H) (lamSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (w : H) (lam : EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    martingaleDiffTerm gradFbar0 gradFbar fbar grad0 grad f gamma wSeq lamSeq w lam t =
      ⟪wSeq t - w, primalGrad gradFbar0 gradFbar (wSeq t) (lamSeq t) -
        primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)⟫_ℝ -
      ⟪lamSeq t - lam, dualGrad fbar gamma (wSeq t) - dualGrad (f t) gamma (wSeq t)⟫_ℝ :=
  rfl

/-- Pointwise bound `|martingaleDiffTerm ... t| ≤ 4 * G * (R + dualRadius lam0)`. -/
theorem abs_martingaleDiffTerm_le
    {gradFbar0 : H → H} {gradFbar : Fin m → H → H} {fbar : Fin m → H → ℝ}
    {grad0 : ℕ → H → H} {grad : ℕ → Fin m → H → H} {f : ℕ → Fin m → H → ℝ}
    {gamma lam0 : Fin m → ℝ} {R G : ℝ}
    {wSeq : ℕ → H} {lamSeq : ℕ → EuclideanSpace ℝ (Fin m)} {t : ℕ}
    (hwt : wSeq t ∈ primalBall R) (hlamt : lamSeq t ∈ dualBox lam0)
    {w : H} (hw : w ∈ primalBall R)
    {lam : EuclideanSpace ℝ (Fin m)} (hlam : lam ∈ dualBox lam0)
    (hprim_bar : ‖primalGrad gradFbar0 gradFbar (wSeq t) (lamSeq t)‖ ≤ G)
    (hprim_t : ‖primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)‖ ≤ G)
    (hdual_bar : ‖dualGrad fbar gamma (wSeq t)‖ ≤ G)
    (hdual_t : ‖dualGrad (f t) gamma (wSeq t)‖ ≤ G) :
    |martingaleDiffTerm gradFbar0 gradFbar fbar grad0 grad f gamma wSeq lamSeq w lam t| ≤
      4 * G * (R + dualRadius lam0) := by
  rw [martingaleDiffTerm_def]
  have hp_norm : ‖primalGrad gradFbar0 gradFbar (wSeq t) (lamSeq t) -
      primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)‖ ≤ 2 * G := by
    calc ‖primalGrad gradFbar0 gradFbar (wSeq t) (lamSeq t) -
          primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)‖
        ≤ ‖primalGrad gradFbar0 gradFbar (wSeq t) (lamSeq t)‖ +
          ‖primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)‖ := norm_sub_le _ _
      _ ≤ G + G := add_le_add hprim_bar hprim_t
      _ = 2 * G := by ring
  have hd_norm : ‖dualGrad fbar gamma (wSeq t) - dualGrad (f t) gamma (wSeq t)‖ ≤ 2 * G := by
    calc ‖dualGrad fbar gamma (wSeq t) - dualGrad (f t) gamma (wSeq t)‖
        ≤ ‖dualGrad fbar gamma (wSeq t)‖ + ‖dualGrad (f t) gamma (wSeq t)‖ := norm_sub_le _ _
      _ ≤ G + G := add_le_add hdual_bar hdual_t
      _ = 2 * G := by ring
  have h1 : |⟪wSeq t - w, primalGrad gradFbar0 gradFbar (wSeq t) (lamSeq t) -
      primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)⟫_ℝ| ≤ 4 * G * R := by
    calc |⟪wSeq t - w, primalGrad gradFbar0 gradFbar (wSeq t) (lamSeq t) -
          primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)⟫_ℝ|
        ≤ ‖wSeq t - w‖ * ‖primalGrad gradFbar0 gradFbar (wSeq t) (lamSeq t) -
          primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)‖ := abs_real_inner_le_norm _ _
      _ ≤ (2 * R) * (2 * G) :=
          mul_le_mul (norm_sub_le_two_mul_of_mem_primalBall hwt hw) hp_norm
            (norm_nonneg _) (by linarith [norm_nonneg (wSeq t - w),
              norm_sub_le_two_mul_of_mem_primalBall hwt hw])
      _ = 4 * G * R := by ring
  have h2 : |⟪lamSeq t - lam, dualGrad fbar gamma (wSeq t) - dualGrad (f t) gamma (wSeq t)⟫_ℝ| ≤
      4 * G * dualRadius lam0 := by
    have hlam_diff : ‖lamSeq t - lam‖ ≤ 2 * dualRadius lam0 := by
      linarith [norm_sub_le_dualRadius_of_mem_dualBox hlamt hlam, dualRadius_nonneg lam0]
    calc |⟪lamSeq t - lam, dualGrad fbar gamma (wSeq t) - dualGrad (f t) gamma (wSeq t)⟫_ℝ|
        ≤ ‖lamSeq t - lam‖ * ‖dualGrad fbar gamma (wSeq t) - dualGrad (f t) gamma (wSeq t)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (2 * dualRadius lam0) * (2 * G) :=
          mul_le_mul hlam_diff hd_norm (norm_nonneg _) (by positivity [dualRadius_nonneg lam0])
      _ = 4 * G * dualRadius lam0 := by ring
  calc |⟪wSeq t - w, primalGrad gradFbar0 gradFbar (wSeq t) (lamSeq t) -
          primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)⟫_ℝ -
        ⟪lamSeq t - lam, dualGrad fbar gamma (wSeq t) - dualGrad (f t) gamma (wSeq t)⟫_ℝ|
      ≤ |⟪wSeq t - w, primalGrad gradFbar0 gradFbar (wSeq t) (lamSeq t) -
          primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)⟫_ℝ| +
        |⟪lamSeq t - lam, dualGrad fbar gamma (wSeq t) - dualGrad (f t) gamma (wSeq t)⟫_ℝ| :=
        abs_sub _ _
    _ ≤ 4 * G * R + 4 * G * dualRadius lam0 := add_le_add h1 h2
    _ = 4 * G * (R + dualRadius lam0) := by ring

end MartingaleTerm

section SaddleGapBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}

/-- One-step convex-concave saddle-point gap inequality (lines 411–418 of `arXiv:1211.6013v1`). -/
theorem one_step_saddle_gap_bound
    {fbar0 : H → ℝ} {gradFbar0 : H → H}
    {fbar : Fin m → H → ℝ} {gradFbar : Fin m → H → H}
    {grad0 : ℕ → H → H} {grad : ℕ → Fin m → H → H} {f : ℕ → Fin m → H → ℝ}
    {gamma lam0 : Fin m → ℝ} {R eta : ℝ}
    (hR : 0 ≤ R) (hlam0 : ∀ i : Fin m, 0 ≤ lam0 i) (heta : 0 < eta)
    (hf0_conv : ConvexOn ℝ (primalBall R) fbar0)
    (hg0 : ∀ x ∈ primalBall R, HasGradientAt fbar0 (gradFbar0 x) x)
    (hf_conv : ∀ i : Fin m, ConvexOn ℝ (primalBall R) (fbar i))
    (hg : ∀ (i : Fin m) (x : H), x ∈ primalBall R → HasGradientAt (fbar i) (gradFbar i x) x)
    {wSeq : ℕ → H} {lamSeq : ℕ → EuclideanSpace ℝ (Fin m)} {t : ℕ}
    (hwt : wSeq t ∈ primalBall R) (hlamt : lamSeq t ∈ dualBox lam0)
    (hw_step : wSeq (t + 1) = primalStep R eta (grad0 t) (grad t) (wSeq t) (lamSeq t))
    (hlam_step : lamSeq (t + 1) = dualStep lam0 eta (f t) gamma (wSeq t) (lamSeq t))
    {w : H} (hw : w ∈ primalBall R)
    {lam : EuclideanSpace ℝ (Fin m)} (hlam : lam ∈ dualBox lam0) :
    expectedLagrangian fbar0 fbar gamma (wSeq t) lam -
        expectedLagrangian fbar0 fbar gamma w (lamSeq t) ≤
      (‖wSeq t - w‖ ^ 2 - ‖wSeq (t + 1) - w‖ ^ 2) / (2 * eta) +
      (‖lamSeq t - lam‖ ^ 2 - ‖lamSeq (t + 1) - lam‖ ^ 2) / (2 * eta) +
      (eta / 2) * (‖primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)‖ ^ 2 +
        ‖dualGrad (f t) gamma (wSeq t)‖ ^ 2) +
      martingaleDiffTerm gradFbar0 gradFbar fbar grad0 grad f gamma wSeq lamSeq w lam t := by
  have hconv0 := (convexOn_iff_tangent_le_of_hasGradientAt (convex_primalBall R) hg0).mp
    hf0_conv (wSeq t) hwt w hw
  have hsub0 : fbar0 (wSeq t) - fbar0 w ≤ ⟪wSeq t - w, gradFbar0 (wSeq t)⟫_ℝ := by
    have hneg : w - wSeq t = -(wSeq t - w) := (neg_sub (wSeq t) w).symm
    rw [hneg, inner_neg_right, real_inner_comm] at hconv0
    linarith
  have hsub_i : ∀ i : Fin m,
      lamSeq t i * (fbar i (wSeq t) - gamma i) - lamSeq t i * (fbar i w - gamma i) ≤
        ⟪wSeq t - w, lamSeq t i • gradFbar i (wSeq t)⟫_ℝ := by
    intro i
    have hconvi := (convexOn_iff_tangent_le_of_hasGradientAt (convex_primalBall R) (hg i)).mp
      (hf_conv i) (wSeq t) hwt w hw
    have hneg : w - wSeq t = -(wSeq t - w) := (neg_sub (wSeq t) w).symm
    rw [hneg, inner_neg_right, real_inner_comm] at hconvi
    have hdiff : (fbar i (wSeq t) - gamma i) - (fbar i w - gamma i) ≤
        ⟪wSeq t - w, gradFbar i (wSeq t)⟫_ℝ := by linarith
    calc lamSeq t i * (fbar i (wSeq t) - gamma i) - lamSeq t i * (fbar i w - gamma i)
        = lamSeq t i * ((fbar i (wSeq t) - gamma i) - (fbar i w - gamma i)) := by ring
      _ ≤ lamSeq t i * ⟪wSeq t - w, gradFbar i (wSeq t)⟫_ℝ :=
          mul_le_mul_of_nonneg_left hdiff (hlamt i).1
      _ = ⟪wSeq t - w, lamSeq t i • gradFbar i (wSeq t)⟫_ℝ := (inner_smul_right _ _ _).symm
  have hprimal_gap :
      expectedLagrangian fbar0 fbar gamma (wSeq t) (lamSeq t) -
          expectedLagrangian fbar0 fbar gamma w (lamSeq t) ≤
        ⟪wSeq t - w, primalGrad gradFbar0 gradFbar (wSeq t) (lamSeq t)⟫_ℝ := by
    rw [expectedLagrangian_def, expectedLagrangian_def, primalGrad_def, inner_add_right,
      inner_sum]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsub_i i
    rw [Finset.sum_sub_distrib] at hsum
    linarith
  have hdual_gap :
      expectedLagrangian fbar0 fbar gamma (wSeq t) lam -
          expectedLagrangian fbar0 fbar gamma (wSeq t) (lamSeq t) =
        -⟪lamSeq t - lam, dualGrad fbar gamma (wSeq t)⟫_ℝ := by
    rw [expectedLagrangian_def, expectedLagrangian_def, dualGrad_def, PiLp.inner_apply]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    have hsum : ∑ i : Fin m, (fbar i (wSeq t) - gamma i) * (lamSeq t i - lam i) =
        ∑ i : Fin m, (lamSeq t i * (fbar i (wSeq t) - gamma i) -
          lam i * (fbar i (wSeq t) - gamma i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, Finset.sum_sub_distrib]
    ring
  have hdecomp :
      ⟪wSeq t - w, primalGrad gradFbar0 gradFbar (wSeq t) (lamSeq t)⟫_ℝ -
          ⟪lamSeq t - lam, dualGrad fbar gamma (wSeq t)⟫_ℝ =
        ⟪primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t), wSeq t - w⟫_ℝ +
        ⟪-dualGrad (f t) gamma (wSeq t), lamSeq t - lam⟫_ℝ +
        martingaleDiffTerm gradFbar0 gradFbar fbar grad0 grad f gamma wSeq lamSeq w lam t := by
    rw [martingaleDiffTerm_def]
    have hp_eq : primalGrad gradFbar0 gradFbar (wSeq t) (lamSeq t) =
        primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t) +
          (primalGrad gradFbar0 gradFbar (wSeq t) (lamSeq t) -
            primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)) :=
      (add_sub_cancel _ _).symm
    have hd_eq : dualGrad fbar gamma (wSeq t) =
        dualGrad (f t) gamma (wSeq t) +
          (dualGrad fbar gamma (wSeq t) - dualGrad (f t) gamma (wSeq t)) :=
      (add_sub_cancel _ _).symm
    conv_lhs => rw [hp_eq, hd_eq, inner_add_right, inner_add_right]
    rw [real_inner_comm (wSeq t - w) (primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)),
      inner_neg_left, real_inner_comm (lamSeq t - lam) (dualGrad (f t) gamma (wSeq t))]
    abel
  have hproj_w := inner_sub_le_proj_step (nonempty_primalBall hR) (isClosed_primalBall R)
    (convex_primalBall R) (x := wSeq t) hw (primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)) heta
  dsimp only at hproj_w
  rw [← primalStep_def, ← hw_step] at hproj_w
  have hproj_lam := inner_sub_le_proj_step (nonempty_dualBox hlam0) (isClosed_dualBox lam0)
    (convex_dualBox lam0) (x := lamSeq t) hlam (-dualGrad (f t) gamma (wSeq t)) heta
  dsimp only at hproj_lam
  have hstep_lam : Optimization.metricProj (dualBox lam0)
      (lamSeq t - eta • (-dualGrad (f t) gamma (wSeq t))) = lamSeq (t + 1) := by
    rw [smul_neg, sub_neg_eq_add, ← dualStep_def, ← hlam_step]
  rw [hstep_lam, norm_neg] at hproj_lam
  linarith


end SaddleGapBounds

end Papers.arxiv_1211_6013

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

public import Papers.arxiv_1211_6013.DualMultiplierBounds
public import Papers.arxiv_1211_6013.HighProbabilityConvergence

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Errata Counterexamples and Joint Non-Vacuity Witness

Concrete counterexamples on canonical Euclidean carriers documenting the four analytical
discrepancies in Proposition 1 and Theorems 1 and 2 of Mehrdad Mahdavi, Tianbao Yang, and
Rong Jin, *Online Stochastic Optimization with Multiple Objectives* (`arXiv:1211.6013v1`),
together with a 2D non-degenerate witness jointly satisfying all problem and regularity
assumptions.

## Main declarations

- `errata_martingale_diff_factor_counterexample`: witnesses that the Azuma-Hoeffding diameter
  constant in Theorem 1 is $4G(R+D)$ rather than $2G(R+D)$.
- `errata_tightened_multiplier_monotonicity_counterexample`: witnesses that tightening a constraint
  threshold $\hat{\gamma}_i < \gamma_i$ can strictly increase the optimal dual multiplier
  $\tilde{\lambda}_i^* > \lambda_i^*$ (Theorem 2 proof, line 461).
- `errata_theorem2_tightening_gap_counterexample`: witnesses that Theorem 2
  requires $\mu'(\delta)$ in $\hat{\gamma}_i$ and the objective factor
  $1 + (\sum_{i=1}^m \lambda_i^0)/\theta$ when $\theta < 1$.
- `errata_prop1_nonunique_saddle_counterexample`: witnesses that when the max-Lagrangian dual
  multiplier $\lambda_a$ is not unique, a vector saddle point $\lambda^*$ of `\label{eqn:dual}`
  need not satisfy $\lambda_a = \sum_{i=1}^m \lambda_i^*$ even under convexity, interior
  optimality, Slater feasibility, and Assumption 3.
- `nonvacuity_joint_witness`: 2D non-degenerate instance jointly satisfying `IsOptimalSolution`,
  `IsSaddlePoint`, `HasSimplexGradLowerBound`, and `HasBoundedGradients`.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open scoped InnerProductSpace RealInnerProductSpace
open PaperLib.Optimization.FirstOrder

public section

namespace Papers.arxiv_1211_6013

/-! ### Errata Counterexamples and Joint Non-Vacuity Witness -/

section ErrataCounterexamplesAndWitness

/-- Counterexample to the Azuma-Hoeffding diameter constant `2 G (R + D)` in Theorem 1: on
`EuclideanSpace ℝ (Fin 1)` with `R = 1`, `m = 0` (`D = 0`),
and `G = 1`, taking `w_t = 1`, `w = -1` in `primalBall 1` (`‖w_t - w‖ = 2`) and stochastic
gradient `-1` versus expected gradient `1` yields
`|⟪w_t - w, gradFbar0 w_t - grad0 0 w_t⟫_ℝ| = 4 > 2 = 2 * G * (R + D)`,
matching the corrected `4 G (R + D)`. -/
theorem errata_martingale_diff_factor_counterexample :
    ∃ (w_t w : EuclideanSpace ℝ (Fin 1))
      (grad0 : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (gradFbar0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      w_t ∈ primalBall (1 : ℝ) ∧
      w ∈ primalBall (1 : ℝ) ∧
      HasBoundedGradients grad0
        (fun (_ : ℕ) (i : Fin 0) (_ : EuclideanSpace ℝ (Fin 1)) ↦ Fin.elim0 i)
        (fun (_ : ℕ) (i : Fin 0) (_ : EuclideanSpace ℝ (Fin 1)) ↦ Fin.elim0 i)
        Fin.elim0 Fin.elim0 1 1 ∧
      ‖gradFbar0 w_t‖ ≤ 1 ∧
      2 * (1 : ℝ) * (1 + dualRadius (Fin.elim0 : Fin 0 → ℝ)) <
        |⟪w_t - w, gradFbar0 w_t - grad0 0 w_t⟫_ℝ| ∧
      |⟪w_t - w, gradFbar0 w_t - grad0 0 w_t⟫_ℝ| ≤
        4 * (1 : ℝ) * (1 + dualRadius (Fin.elim0 : Fin 0 → ℝ)) := by
  let w_t : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  let grad0 : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ WithLp.toLp 2 ![-1]
  let gradFbar0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ WithLp.toLp 2 ![1]
  have hwt_norm : ‖w_t‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [w_t]
  have hw_norm : ‖w‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [w]
  have hD : dualRadius (Fin.elim0 : Fin 0 → ℝ) = 0 := by
    simp [dualRadius_def]
  have hinner : ⟪w_t - w, gradFbar0 w_t - grad0 0 w_t⟫_ℝ = 4 := by
    rw [PiLp.inner_apply]
    simp [w_t, w, gradFbar0, grad0]
    norm_num
  refine ⟨w_t, w, grad0, gradFbar0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_primalBall_iff, hwt_norm]
  · rw [mem_primalBall_iff, hw_norm]
  · refine ⟨zero_lt_one, fun t x lam _ _ ↦ ⟨?_, ?_⟩⟩
    · rw [primalGrad_def, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        EuclideanSpace.norm_eq]
      simp [grad0]
    · rw [EuclideanSpace.norm_eq]
      simp
  · rw [EuclideanSpace.norm_eq]
    simp [gradFbar0]
  · rw [hD, hinner]
    norm_num
  · rw [hD, hinner]
    norm_num

/-- Counterexample to dual multiplier monotonicity `λ̃_j^* ≤ λ_j^*` in the proof of Theorem 2
(line 461 of `arXiv:1211.6013v1`): tightening the constraint `w_0 ≤ 0` to `w_0 ≤ -ε` (`0 < ε < 1`)
for `f̄_0(w) = ½(w_0 - 1)²` on `‖w‖ ≤ 2` increases the optimal dual multiplier from `λ_0^* = 1`
to `λ̃_0^* = 1 + ε > 1`. -/
theorem errata_tightened_multiplier_monotonicity_counterexample
    {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) :
    let fbar0 : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (1 / 2) * (w 0 - 1) ^ 2
    let fbar : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ w ↦ w 0
    let gamma : Fin 1 → ℝ := fun _ ↦ 0
    let gammaHat : Fin 1 → ℝ := fun _ ↦ -eps
    let wStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let wTilde : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-eps]
    let lamTilde : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 + eps]
    IsSaddlePoint fbar0 fbar gamma 2 wStar lamStar ∧
    IsSaddlePoint fbar0 fbar gammaHat 2 wTilde lamTilde ∧
    lamStar 0 < lamTilde 0 := by
  intro fbar0 fbar gamma gammaHat wStar lamStar wTilde lamTilde
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [mem_primalBall_iff, EuclideanSpace.norm_eq]
    simp [wStar]
  · intro i
    fin_cases i
    simp [lamStar]
  · intro w _
    simp only [expectedLagrangian_def, fbar0, fbar, gamma, wStar, lamStar,
      Fin.sum_univ_one, Matrix.cons_val_zero, sub_zero]
    nlinarith [sq_nonneg (w 0)]
  · intro lam _
    simp [expectedLagrangian_def, fbar0, fbar, gamma, wStar, lamStar]
  · rw [mem_primalBall_iff, EuclideanSpace.norm_eq]
    simp [wTilde, Real.sqrt_sq heps0.le]
    linarith
  · intro i
    fin_cases i
    simp [lamTilde]
    linarith
  · intro w _
    simp only [expectedLagrangian_def, fbar0, fbar, gammaHat, wTilde, lamTilde,
      Fin.sum_univ_one, Matrix.cons_val_zero, sub_neg_eq_add]
    nlinarith [sq_nonneg (w 0 + eps)]
  · intro lam _
    simp [expectedLagrangian_def, fbar0, fbar, gammaHat, wTilde, lamTilde]
  · simp [lamStar, lamTilde, heps0]

/-- Counterexample to Theorem 2's constraint-tightening inequality and claimed objective factor
(`arXiv:1211.6013v1`, line 388 & line 463):
1. Whenever `G < G'`, `rateBound R D G' delta - rateBound R D G delta > 0`, refuting line 463's
   `≤ 0` bound.
2. With `θ = 1/4`, `λ_0^* = 1`, and `λ_0^0 = 5/4` (`λ_0^0 ≥ λ_0^* + θ`), the true objective
   multiplier `λ_0^* / θ = 4` strictly exceeds both `λ_0^0 = 5/4` and `1 + λ_0^0 = 9/4`. -/
theorem errata_theorem2_tightening_gap_counterexample :
    (∀ {R D G G' delta : ℝ},
      0 < R → 0 ≤ D → 0 < G → G < G' → 0 < delta → delta < 1 →
      0 < rateBound R D G' delta - rateBound R D G delta) ∧
    (let theta : ℝ := 1 / 4
     let lamStar0 : ℝ := 1
     let lam00 : ℝ := 5 / 4
     lamStar0 + theta ≤ lam00 ∧
     ∀ {mu' T : ℝ}, 0 < mu' → 0 < T →
       (1 + lam00) * (mu' / Real.sqrt T) < (lamStar0 / theta) * (mu' / Real.sqrt T) ∧
       lam00 * (mu' / Real.sqrt T) < (lamStar0 / theta) * (mu' / Real.sqrt T)) := by
  refine ⟨fun {R D G G' delta} hR hD _ hGG' hdelta0 _ ↦ ?_, ?_⟩
  · simp only [rateBound_def]
    have hdiff :
        (Real.sqrt 2 * G' * Real.sqrt (R ^ 2 + D ^ 2) +
          4 * G' * (R + D) * Real.sqrt (2 * Real.log (1 / delta))) -
        (Real.sqrt 2 * G * Real.sqrt (R ^ 2 + D ^ 2) +
          4 * G * (R + D) * Real.sqrt (2 * Real.log (1 / delta))) =
        (G' - G) * (Real.sqrt 2 * Real.sqrt (R ^ 2 + D ^ 2) +
          4 * (R + D) * Real.sqrt (2 * Real.log (1 / delta))) := by ring
    rw [hdiff]
    have hRD_pos : 0 < R ^ 2 + D ^ 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (R ^ 2 + D ^ 2) := Real.sqrt_pos.mpr hRD_pos
    have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hterm1 : 0 < Real.sqrt 2 * Real.sqrt (R ^ 2 + D ^ 2) := mul_pos h2_pos hsqrt_pos
    have hterm2 : 0 ≤ 4 * (R + D) * Real.sqrt (2 * Real.log (1 / delta)) := by positivity
    exact mul_pos (sub_pos.mpr hGG') (by linarith)
  · dsimp only
    refine ⟨by norm_num, fun {mu' T} hmu hT ↦ ?_⟩
    have hfactor : 0 < mu' / Real.sqrt T := div_pos hmu (Real.sqrt_pos.mpr hT)
    refine ⟨?_, ?_⟩
    · nlinarith
    · nlinarith

/-- Counterexample to unconditioned dual-multiplier equality in Proposition 1:
on `EuclideanSpace ℝ (Fin 1)` with `m = 2`, `R = 2`, `f̄_0(w) = ½(w_0 - 1)²`, `f̄_1(w) = w_0`,
`f̄_2(w) = 2 w_0`, and `γ = (0, 0)`, the interior optimum `w_* = 0` satisfies Slater strict
feasibility, convexity, differentiability, and Assumption 3 (`τ = 1`), yet `(w_*, 1/2)` is a
max-Lagrangian saddle point and `(w_*, (1, 0))`, `(w_*, (0, 1/2))` are both vector saddle points
with `1/2 ≠ 1 + 0` and `1/2 = 0 + 1/2`. -/
theorem errata_prop1_nonunique_saddle_counterexample :
    let fbar0 : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (1 / 2) * (w 0 - 1) ^ 2
    let fbar : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i w ↦ if i = 0 then w 0 else 2 * w 0
    let gamma : Fin 2 → ℝ := fun _ ↦ 0
    let wStar : EuclideanSpace ℝ (Fin 1) := 0
    let lamStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let lamStar2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
    let lamA : ℝ := 1 / 2
    let gradFbar0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun w ↦ WithLp.toLp 2 ![w 0 - 1]
    let gradFbar : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i _ ↦ if i = 0 then WithLp.toLp 2 ![1] else WithLp.toLp 2 ![2]
    ‖wStar‖ < (2 : ℝ) ∧
    (∃ w ∈ primalBall (2 : ℝ), ∀ i : Fin 2, fbar i w < gamma i) ∧
    IsOptimalSolution fbar0 fbar gamma 2 wStar ∧
    ConvexOn ℝ (primalBall (2 : ℝ)) fbar0 ∧
    (∀ i : Fin 2, ConvexOn ℝ (primalBall (2 : ℝ)) (fbar i)) ∧
    HasGradientAt fbar0 (gradFbar0 wStar) wStar ∧
    (∀ i : Fin 2, HasGradientAt (fbar i) (gradFbar i wStar) wStar) ∧
    HasSimplexGradLowerBound gradFbar wStar 1 ∧
    IsMaxSaddlePoint (by decide : 0 < 2) fbar0 fbar gamma 2 wStar lamA ∧
    IsSaddlePoint fbar0 fbar gamma 2 wStar lamStar ∧
    IsSaddlePoint fbar0 fbar gamma 2 wStar lamStar2 ∧
    lamA ≠ ∑ i : Fin 2, lamStar i ∧
    lamA = ∑ i : Fin 2, lamStar2 i := by
  intro fbar0 fbar gamma wStar lamStar lamStar2 lamA gradFbar0 gradFbar
  let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have he0 : ∀ w : EuclideanSpace ℝ (Fin 1), innerSL ℝ e0 w = w 0 := fun w ↦ by
    simp [e0, PiLp.inner_apply]
  have hproj : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) (innerSL ℝ e0) wStar := by
    have hfn : (⇑(innerSL ℝ e0) : EuclideanSpace ℝ (Fin 1) → ℝ) = fun w ↦ w 0 :=
      funext he0
    simpa [hfn] using (innerSL ℝ e0).hasFDerivAt
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ⟨zero_lt_one, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [wStar]
  · refine ⟨WithLp.toLp 2 ![-1], ?_, ?_⟩
    · rw [mem_primalBall_iff, EuclideanSpace.norm_eq]
      simp
    · intro i
      fin_cases i <;> simp [fbar, gamma]
  · exact zero_mem_primalBall zero_le_two
  · intro i
    fin_cases i <;> simp [fbar, gamma, wStar]
  · intro w _ hw_feas
    have hw0 : w 0 ≤ 0 := by simpa [fbar, gamma] using hw_feas 0
    simp only [fbar0, wStar, PiLp.zero_apply]
    nlinarith [sq_nonneg (w 0)]
  · refine ⟨convex_primalBall 2, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [fbar0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    have hid : a * ((1 / 2) * (x 0 - 1) ^ 2) + b * ((1 / 2) * (y 0 - 1) ^ 2) -
        (1 / 2) * (a * x 0 + b * y 0 - 1) ^ 2 = (1 / 2) * a * b * (x 0 - y 0) ^ 2 := by
      rw [hb_eq]
      ring
    have hnonneg : 0 ≤ (1 / 2) * a * b * (x 0 - y 0) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hb) (sq_nonneg _)
    linarith
  · intro i
    refine ⟨convex_primalBall 2, fun x _ y _ a b _ _ _ ↦ ?_⟩
    fin_cases i
    · simp [fbar]
    · simp [fbar]
      linarith
  · rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have hderiv := ((hproj.sub_const 1).pow 2).const_mul (1 / 2 : ℝ)
    have hL : (1 / 2 : ℝ) • (((2 : ℕ) • (wStar 0 - 1) ^ (2 - 1)) • innerSL ℝ e0) =
        innerSL ℝ (gradFbar0 wStar) := by
      ext w
      rw [smul_apply, smul_apply, he0, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one]
      simp [gradFbar0, wStar]
    rw [← hL]
    exact hderiv
  · intro i
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    fin_cases i
    · have hfn : fbar 0 = fun w ↦ w 0 := by
        ext w
        simp [fbar]
      have hL : innerSL ℝ e0 = innerSL ℝ (gradFbar 0 wStar) := by
        simp [gradFbar, e0]
      change HasFDerivAt (fbar 0) (innerSL ℝ (gradFbar 0 wStar)) wStar
      rw [hfn, ← hL]
      exact hproj
    · have hfn : fbar 1 = fun w ↦ 2 * w 0 := by
        ext w
        simp [fbar]
      have hL : (2 : ℝ) • innerSL ℝ e0 = innerSL ℝ (gradFbar 1 wStar) := by
        ext w
        rw [smul_apply, he0, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one]
        have h1 : (1 : Fin 2) ≠ 0 := by decide
        simp [gradFbar, h1]
        ring
      change HasFDerivAt (fbar 1) (innerSL ℝ (gradFbar 1 wStar)) wStar
      rw [hfn, ← hL]
      exact hproj.const_mul (2 : ℝ)
  · intro alpha halpha
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    have ha0 : 0 ≤ alpha 0 := halpha.1 0
    have ha1 : 0 ≤ alpha 1 := halpha.1 1
    have hsum : alpha 0 + alpha 1 = 1 := by simpa [Fin.sum_univ_two] using halpha.2
    have hcoord : (∑ i : Fin 2, alpha i • gradFbar i wStar) 0 = alpha 0 + 2 * alpha 1 := by
      rw [Fin.sum_univ_two]
      simp [gradFbar]
      ring
    simp only [Real.norm_eq_abs, sq_abs, hcoord]
    rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    have hval : 1 ≤ alpha 0 + 2 * alpha 1 := by linarith
    nlinarith
  · exact zero_mem_primalBall zero_le_two
  · norm_num [lamA]
  · intro w _
    have hsup0 : w 0 ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ fbar i w - gamma i) := by
      refine le_trans ?_
        (Finset.le_sup' (fun i : Fin 2 ↦ fbar i w - gamma i) (Finset.mem_univ (0 : Fin 2)))
      simp [fbar, gamma]
    have hsup1 : 2 * w 0 ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ fbar i w - gamma i) := by
      refine le_trans ?_
        (Finset.le_sup' (fun i : Fin 2 ↦ fbar i w - gamma i) (Finset.mem_univ (1 : Fin 2)))
      simp [fbar, gamma]
    have hsupStar :
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ fbar i wStar - gamma i) = 0 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
      · fin_cases i <;> simp [fbar, gamma, wStar]
      · refine le_trans ?_
          (Finset.le_sup' (fun i : Fin 2 ↦ fbar i wStar - gamma i) (Finset.mem_univ (0 : Fin 2)))
        simp [fbar, gamma, wStar]
    rw [hsupStar]
    simp only [fbar0, wStar, PiLp.zero_apply, zero_sub, lamA, mul_zero, add_zero]
    rcases le_total (w 0) 0 with hw | hw
    · have h1 : (1 / 2 : ℝ) * (0 - 1) ^ 2 ≤ (1 / 2) * (w 0 - 1) ^ 2 + (1 / 2) * (w 0) := by
        nlinarith [sq_nonneg (w 0)]
      linarith
    · have h1 : (1 / 2 : ℝ) * (0 - 1) ^ 2 ≤ (1 / 2) * (w 0 - 1) ^ 2 + (1 / 2) * (2 * w 0) := by
        nlinarith [sq_nonneg (w 0)]
      linarith
  · intro lam _
    have hsupStar :
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ fbar i wStar - gamma i) = 0 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
      · fin_cases i <;> simp [fbar, gamma, wStar]
      · refine le_trans ?_
          (Finset.le_sup' (fun i : Fin 2 ↦ fbar i wStar - gamma i) (Finset.mem_univ (0 : Fin 2)))
        simp [fbar, gamma, wStar]
    rw [hsupStar]
    simp
  · exact zero_mem_primalBall zero_le_two
  · intro i
    fin_cases i <;> simp [lamStar]
  · intro w _
    simp [expectedLagrangian_def, fbar0, fbar, gamma, wStar, lamStar, Fin.sum_univ_two]
    nlinarith [sq_nonneg (w 0)]
  · intro lam _
    simp [expectedLagrangian_def, fbar0, fbar, gamma, wStar, lamStar]
  · exact zero_mem_primalBall zero_le_two
  · intro i
    fin_cases i <;> simp [lamStar2]
  · intro w _
    simp [expectedLagrangian_def, fbar0, fbar, gamma, wStar, lamStar2, Fin.sum_univ_two]
    nlinarith [sq_nonneg (w 0)]
  · intro lam _
    simp [expectedLagrangian_def, fbar0, fbar, gamma, wStar, lamStar2]
  · simp [lamA, lamStar, Fin.sum_univ_two]
  · simp [lamA, lamStar2, Fin.sum_univ_two]

/-- Non-vacuity joint witness on `EuclideanSpace ℝ (Fin 2)` with `m = 1`, `R = 2`, `τ = 1`,
and `G = 12`: the quadratic objective `f̄_0(w) = ½((w_0 - 1)² + w_1²)` subject to `w_0 ≤ 0`
simultaneously satisfies `IsOptimalSolution`, `IsSaddlePoint`, `HasSimplexGradLowerBound`,
and `HasBoundedGradients` at the interior optimum `w_* = (0, 0)`, `λ_* = (1)`. -/
theorem nonvacuity_joint_witness :
    let fbar0 : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun w ↦ (1 / 2) * ((w 0 - 1) ^ 2 + (w 1) ^ 2)
    let fbar : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ w ↦ w 0
    let gamma : Fin 1 → ℝ := fun _ ↦ 0
    let lam0 : Fin 1 → ℝ := fun _ ↦ 2
    let wStar : EuclideanSpace ℝ (Fin 2) := 0
    let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let gradFbar0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun w ↦ WithLp.toLp 2 ![w 0 - 1, w 1]
    let gradFbar : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ WithLp.toLp 2 ![1, 0]
    IsOptimalSolution fbar0 fbar gamma 2 wStar ∧
    IsSaddlePoint fbar0 fbar gamma 2 wStar lamStar ∧
    HasSimplexGradLowerBound gradFbar wStar 1 ∧
    HasBoundedGradients (fun _ ↦ gradFbar0) (fun _ ↦ gradFbar)
      (fun _ ↦ fbar) gamma lam0 2 12 := by
  intro fbar0 fbar gamma lam0 wStar lamStar gradFbar0 gradFbar
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨zero_lt_one, ?_⟩, ?_⟩
  · exact zero_mem_primalBall zero_le_two
  · intro i
    fin_cases i
    simp [fbar, gamma, wStar]
  · intro w _ hw_feas
    have hw0 : w 0 ≤ 0 := hw_feas 0
    simp only [fbar0, wStar, PiLp.zero_apply]
    nlinarith [sq_nonneg (w 1)]
  · exact zero_mem_primalBall zero_le_two
  · intro i
    fin_cases i
    simp [lamStar]
  · intro w _
    simp only [expectedLagrangian_def, fbar0, fbar, gamma, wStar, lamStar,
      PiLp.zero_apply, Fin.sum_univ_one, Matrix.cons_val_zero, sub_zero]
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  · intro lam _
    simp [expectedLagrangian_def, fbar0, fbar, gamma, wStar, lamStar]
  · intro alpha halpha
    have ha0 : alpha 0 = 1 := by
      simpa using halpha.2
    rw [Finset.sum_eq_single (0 : Fin 1)]
    · rw [ha0, one_smul, EuclideanSpace.norm_eq]
      simp [gradFbar]
    · intro i _ hi
      exact False.elim (hi (Fin.eq_zero i))
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ 0))
  · have hG_eq : max ((4 : ℝ) * (1 + ∑ i : Fin 1, lam0 i))
        (Real.sqrt (∑ i : Fin 1, ((2 : ℝ)) ^ 2)) = 12 := by
      simp [lam0]
      norm_num
    rw [← hG_eq]
    refine hasBoundedGradients_of_lipschitz (by norm_num : (0 : ℝ) ≤ 4) ?_ ?_ ?_
      (fun i ↦ by simp [lam0]) (by rw [hG_eq]; norm_num)
    · intro _ w hw
      rw [mem_primalBall_iff, EuclideanSpace.norm_eq] at hw
      have hsq : (w 0) ^ 2 + (w 1) ^ 2 ≤ 4 := by
        have hsqrt := Real.sqrt_le_iff.mp hw
        simp [Fin.sum_univ_two] at hsqrt
        linarith
      have hw0 : |w 0| ≤ 2 := by
        nlinarith [sq_nonneg (w 1), sq_abs (w 0)]
      have hw1 : |w 1| ≤ 2 := by
        nlinarith [sq_nonneg (w 0), sq_abs (w 1)]
      rw [EuclideanSpace.norm_eq]
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      simp [gradFbar0, Fin.sum_univ_two]
      have h0_bound : (w 0 - 1) ^ 2 ≤ 9 := by
        rcases abs_le.mp hw0 with ⟨hlo, hhi⟩
        nlinarith
      have h1_bound : (w 1) ^ 2 ≤ 4 := by
        rcases abs_le.mp hw1 with ⟨hlo, hhi⟩
        nlinarith
      linarith
    · intro _ i w _
      fin_cases i
      rw [EuclideanSpace.norm_eq]
      simp [gradFbar]
    · intro _ i w hw
      fin_cases i
      rw [mem_primalBall_iff, EuclideanSpace.norm_eq] at hw
      have hsq : (w 0) ^ 2 + (w 1) ^ 2 ≤ 4 := by
        have hsqrt := Real.sqrt_le_iff.mp hw
        simp [Fin.sum_univ_two] at hsqrt
        linarith
      simp only [fbar, gamma, sub_zero]
      nlinarith [sq_nonneg (w 1), sq_abs (w 0)]

end ErrataCounterexamplesAndWitness

end Papers.arxiv_1211_6013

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

public import Papers.arxiv_1211_6013.SaddleGapBounds
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.Martingale.Azuma

/-!
# High-Probability Convergence Rates (Theorems 1 and 2, Section 4.1)

Telescoping $T$-step ergodic saddle-point gap bound, Azuma-Hoeffding concentration, and main
$O(1/\sqrt{T})$ high-probability regret and
constraint-violation theorems for Algorithm 1 in Mehrdad
Mahdavi, Tianbao Yang, and Rong Jin, *Online Stochastic Optimization with Multiple Objectives*
(`arXiv:1211.6013v1`).

## Main declarations

- `telescoping_saddle_gap_bound`, `step_size_tradeoff_eq`: $T$-step telescoping bound and optimal
  step-size tradeoff $\eta^* = \sqrt{R^2 + D^2} / (G \sqrt{2T})$.
- `ergodic_saddle_gap_high_prob`: high-probability saddle-point gap bound via Azuma-Hoeffding
  concentration
  (`MeasureTheory.Supermartingale.measureReal_sub_ge_le_exp_const`).
- `theorem_1_tight`, `theorem_1`: $O(1/\sqrt{T})$ high-probability objective regret and
  constraint violation bounds with corrected Azuma diameter $4G(R+D)$.
- `tightenedThreshold`, `theorem_2_repaired`: exact zero-violation high-probability guarantee for
  Algorithm 1 run with tightened thresholds $\hat{\gamma}_i$.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

public section

namespace Papers.arxiv_1211_6013

section SaddleGapBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}

/-- Telescoping $T$-step ergodic saddle-point gap inequality (lines 422–430 of
`arXiv:1211.6013v1`). -/
theorem telescoping_saddle_gap_bound
    {fbar0 : H → ℝ} {gradFbar0 : H → H}
    {fbar : Fin m → H → ℝ} {gradFbar : Fin m → H → H}
    {grad0 : ℕ → H → H} {grad : ℕ → Fin m → H → H} {f : ℕ → Fin m → H → ℝ}
    {gamma lam0 : Fin m → ℝ} {R eta G : ℝ}
    (hR : 0 ≤ R) (hlam0 : ∀ i : Fin m, 0 ≤ lam0 i) (heta : 0 < eta)
    (hf0_conv : ConvexOn ℝ (primalBall R) fbar0)
    (hg0 : ∀ x ∈ primalBall R, HasGradientAt fbar0 (gradFbar0 x) x)
    (hf_conv : ∀ i : Fin m, ConvexOn ℝ (primalBall R) (fbar i))
    (hg : ∀ (i : Fin m) (x : H), x ∈ primalBall R → HasGradientAt (fbar i) (gradFbar i x) x)
    (hbdd : HasBoundedGradients grad0 grad f gamma lam0 R G)
    {wSeq : ℕ → H} {lamSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    (hw0 : wSeq 0 = 0) (hlam0_init : lamSeq 0 = 0)
    (hw_step : ∀ t : ℕ, wSeq (t + 1) = primalStep R eta (grad0 t) (grad t) (wSeq t) (lamSeq t))
    (hlam_step : ∀ t : ℕ, lamSeq (t + 1) = dualStep lam0 eta (f t) gamma (wSeq t) (lamSeq t))
    {T : ℕ} (hT : 0 < T)
    {w : H} (hw : w ∈ primalBall R)
    {lam : EuclideanSpace ℝ (Fin m)} (hlam : lam ∈ dualBox lam0) :
    expectedLagrangian fbar0 fbar gamma (ergodicPrimalAvg T wSeq) lam -
        expectedLagrangian fbar0 fbar gamma w (ergodicDualAvg T lamSeq) ≤
      (R ^ 2 + (dualRadius lam0) ^ 2) / (2 * eta * (T : ℝ)) + eta * G ^ 2 +
      ((1 : ℝ) / (T : ℝ)) *
        ∑ t ∈ Finset.range T,
          martingaleDiffTerm gradFbar0 gradFbar fbar grad0 grad f gamma wSeq lamSeq w lam t := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hmem : ∀ t : ℕ, wSeq t ∈ primalBall R ∧ lamSeq t ∈ dualBox lam0 := by
    intro t
    induction t with
    | zero =>
      rw [hw0, hlam0_init]
      exact ⟨zero_mem_primalBall hR, zero_mem_dualBox hlam0⟩
    | succ t _ =>
      rw [hw_step t, hlam_step t]
      exact ⟨primalStep_mem hR _ _ _ _ _, dualStep_mem hlam0 _ _ _ _ _⟩
  have hstep_sum :
      ∑ t ∈ Finset.range T,
        (expectedLagrangian fbar0 fbar gamma (wSeq t) lam -
          expectedLagrangian fbar0 fbar gamma w (lamSeq t)) ≤
      ∑ t ∈ Finset.range T,
        ((‖wSeq t - w‖ ^ 2 - ‖wSeq (t + 1) - w‖ ^ 2) / (2 * eta) +
         (‖lamSeq t - lam‖ ^ 2 - ‖lamSeq (t + 1) - lam‖ ^ 2) / (2 * eta) +
         (eta / 2) * (‖primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)‖ ^ 2 +
           ‖dualGrad (f t) gamma (wSeq t)‖ ^ 2) +
         martingaleDiffTerm gradFbar0 gradFbar fbar grad0 grad f gamma wSeq lamSeq w lam t) :=
    Finset.sum_le_sum fun t _ ↦
      one_step_saddle_gap_bound hR hlam0 heta hf0_conv hg0 hf_conv hg
        (hmem t).1 (hmem t).2 (hw_step t) (hlam_step t) hw hlam
  have htel_w :
      ∑ t ∈ Finset.range T, (‖wSeq t - w‖ ^ 2 - ‖wSeq (t + 1) - w‖ ^ 2) ≤ R ^ 2 := by
    rw [Finset.sum_range_sub' (fun t ↦ ‖wSeq t - w‖ ^ 2) T]
    have h0 : ‖wSeq 0 - w‖ ^ 2 ≤ R ^ 2 := by
      rw [hw0, zero_sub, norm_neg]
      exact sq_le_sq' (by linarith [norm_nonneg w, mem_primalBall_iff.mp hw])
        (mem_primalBall_iff.mp hw)
    linarith [sq_nonneg ‖wSeq T - w‖]
  have htel_lam :
      ∑ t ∈ Finset.range T, (‖lamSeq t - lam‖ ^ 2 - ‖lamSeq (t + 1) - lam‖ ^ 2) ≤
        (dualRadius lam0) ^ 2 := by
    rw [Finset.sum_range_sub' (fun t ↦ ‖lamSeq t - lam‖ ^ 2) T]
    have h0 : ‖lamSeq 0 - lam‖ ^ 2 ≤ (dualRadius lam0) ^ 2 := by
      rw [hlam0_init, zero_sub, norm_neg]
      exact sq_le_sq' (by linarith [norm_nonneg lam, dualRadius_nonneg lam0])
        (norm_le_dualRadius_of_mem_dualBox hlam)
    linarith [sq_nonneg ‖lamSeq T - lam‖]
  have hgrad_sum :
      ∑ t ∈ Finset.range T,
        (eta / 2) * (‖primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)‖ ^ 2 +
          ‖dualGrad (f t) gamma (wSeq t)‖ ^ 2) ≤ (T : ℝ) * (eta * G ^ 2) := by
    calc ∑ t ∈ Finset.range T,
          (eta / 2) * (‖primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)‖ ^ 2 +
            ‖dualGrad (f t) gamma (wSeq t)‖ ^ 2)
        ≤ ∑ _t ∈ Finset.range T, (eta / 2) * (G ^ 2 + G ^ 2) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hb := hbdd.2 t (wSeq t) (lamSeq t) (hmem t).1 (hmem t).2
          have hp2 : ‖primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)‖ ^ 2 ≤ G ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)),
              hbdd.1]) hb.1
          have hd2 : ‖dualGrad (f t) gamma (wSeq t)‖ ^ 2 ≤ G ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (dualGrad (f t) gamma (wSeq t)), hbdd.1]) hb.2
          gcongr
      _ = (T : ℝ) * (eta * G ^ 2) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have h2eta : 0 < 2 * eta := by positivity
  have hrhs_sum :
      ∑ t ∈ Finset.range T,
        ((‖wSeq t - w‖ ^ 2 - ‖wSeq (t + 1) - w‖ ^ 2) / (2 * eta) +
         (‖lamSeq t - lam‖ ^ 2 - ‖lamSeq (t + 1) - lam‖ ^ 2) / (2 * eta) +
         (eta / 2) * (‖primalGrad (grad0 t) (grad t) (wSeq t) (lamSeq t)‖ ^ 2 +
           ‖dualGrad (f t) gamma (wSeq t)‖ ^ 2) +
         martingaleDiffTerm gradFbar0 gradFbar fbar grad0 grad f gamma wSeq lamSeq w lam t) ≤
      (R ^ 2 + (dualRadius lam0) ^ 2) / (2 * eta) + (T : ℝ) * (eta * G ^ 2) +
      ∑ t ∈ Finset.range T,
        martingaleDiffTerm gradFbar0 gradFbar fbar grad0 grad f gamma wSeq lamSeq w lam t := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div]
    have hdiv1 : (∑ t ∈ Finset.range T, (‖wSeq t - w‖ ^ 2 - ‖wSeq (t + 1) - w‖ ^ 2)) /
        (2 * eta) ≤ R ^ 2 / (2 * eta) :=
      div_le_div_of_nonneg_right htel_w h2eta.le
    have hdiv2 : (∑ t ∈ Finset.range T, (‖lamSeq t - lam‖ ^ 2 - ‖lamSeq (t + 1) - lam‖ ^ 2)) /
        (2 * eta) ≤ (dualRadius lam0) ^ 2 / (2 * eta) :=
      div_le_div_of_nonneg_right htel_lam h2eta.le
    have hadd_div : R ^ 2 / (2 * eta) + (dualRadius lam0) ^ 2 / (2 * eta) =
        (R ^ 2 + (dualRadius lam0) ^ 2) / (2 * eta) := (add_div _ _ _).symm
    linarith
  have hj_primal := expectedLagrangian_ergodicPrimalAvg_le (convex_primalBall R) gamma
    hf0_conv hf_conv (fun i ↦ (hlam i).1) hT (fun t _ ↦ (hmem t).1)
  have hj_dual := expectedLagrangian_ergodicDualAvg_eq fbar0 fbar gamma w hT lamSeq
  have havg_gap :
      expectedLagrangian fbar0 fbar gamma (ergodicPrimalAvg T wSeq) lam -
          expectedLagrangian fbar0 fbar gamma w (ergodicDualAvg T lamSeq) ≤
        ((1 : ℝ) / (T : ℝ)) *
          ∑ t ∈ Finset.range T,
            (expectedLagrangian fbar0 fbar gamma (wSeq t) lam -
              expectedLagrangian fbar0 fbar gamma w (lamSeq t)) := by
    rw [hj_dual, Finset.sum_sub_distrib, mul_sub]
    linarith
  have hscaled := mul_le_mul_of_nonneg_left (hstep_sum.trans hrhs_sum) (by positivity :
    (0 : ℝ) ≤ (1 : ℝ) / (T : ℝ))
  refine havg_gap.trans (hscaled.trans_eq ?_)
  have hterm1 : ((1 : ℝ) / (T : ℝ)) * ((R ^ 2 + (dualRadius lam0) ^ 2) / (2 * eta)) =
      (R ^ 2 + (dualRadius lam0) ^ 2) / (2 * eta * (T : ℝ)) := by
    field_simp [hTpos.ne']
  have hterm2 : ((1 : ℝ) / (T : ℝ)) * ((T : ℝ) * (eta * G ^ 2)) = eta * G ^ 2 := by
    field_simp [hTpos.ne']
  rw [mul_add, mul_add, hterm1, hterm2]

/-- Optimal step-size balance identity: for `eta = optimalStepSize R D G T`,
`(R^2 + D^2) / (2 * eta * T) + eta * G^2 = sqrt(2) * G * sqrt(R^2 + D^2) / sqrt(T)`. -/
theorem step_size_tradeoff_eq {R D G : ℝ} (hRD : 0 < R ^ 2 + D ^ 2) (hG : 0 < G)
    {T : ℕ} (hT : 0 < T) :
    let eta := optimalStepSize R D G T
    (R ^ 2 + D ^ 2) / (2 * eta * (T : ℝ)) + eta * G ^ 2 =
      Real.sqrt 2 * G * Real.sqrt (R ^ 2 + D ^ 2) / Real.sqrt (T : ℝ) := by
  intro eta
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hq : 0 < (R ^ 2 + D ^ 2) / (2 * (T : ℝ)) := div_pos hRD (by positivity)
  set s := Real.sqrt ((R ^ 2 + D ^ 2) / (2 * (T : ℝ)))
  have hsq : s ^ 2 = (R ^ 2 + D ^ 2) / (2 * (T : ℝ)) := Real.sq_sqrt hq.le
  have hspos : 0 < s := Real.sqrt_pos.mpr hq
  have heta : eta = s / G := optimalStepSize_def R D G T
  have ht1 : (R ^ 2 + D ^ 2) / (2 * eta * (T : ℝ)) = G * s := by
    have hRD_eq : R ^ 2 + D ^ 2 = 2 * (T : ℝ) * s ^ 2 := by
      rw [hsq]
      field_simp [hTpos.ne']
    rw [heta, hRD_eq]
    field_simp [hG.ne', hTpos.ne', hspos.ne']
  have ht2 : eta * G ^ 2 = G * s := by
    rw [heta]
    field_simp [hG.ne']
  rw [ht1, ht2, ← two_mul]
  have hs_eq : s = Real.sqrt (R ^ 2 + D ^ 2) / (Real.sqrt 2 * Real.sqrt (T : ℝ)) := by
    dsimp only [s]
    rw [Real.sqrt_div hRD.le, Real.sqrt_mul (by positivity)]
  rw [hs_eq]
  set s2 := Real.sqrt 2
  have hs2_ne : s2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have h2 : (2 : ℝ) = s2 * s2 := (Real.mul_self_sqrt (by positivity)).symm
  conv_lhs => rw [h2]
  field_simp [hs2_ne, Real.sqrt_ne_zero'.mpr hTpos]

end SaddleGapBounds

/-! ### Azuma-Hoeffding Concentration and Main Theorems -/

section HighProbabilityTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}

/-- High-probability ergodic saddle-point gap bound (`\label{eqn:temp-bound-1}`, lines 428–433
of `arXiv:1211.6013v1`). -/
theorem ergodic_saddle_gap_high_prob
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {fbar0 : H → ℝ} {gradFbar0 : H → H}
    {fbar : Fin m → H → ℝ} {gradFbar : Fin m → H → H}
    {grad0 : Ω → ℕ → H → H} {grad : Ω → ℕ → Fin m → H → H} {f : Ω → ℕ → Fin m → H → ℝ}
    {gamma lam0 : Fin m → ℝ} {R G delta : ℝ} {T : ℕ}
    (hT : 0 < T) (hR : 0 ≤ R) (hlam0 : ∀ i : Fin m, 0 ≤ lam0 i)
    (hRD : 0 < R ^ 2 + (dualRadius lam0) ^ 2) (hG : 0 < G)
    (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (hf0_conv : ConvexOn ℝ (primalBall R) fbar0)
    (hg0 : ∀ x ∈ primalBall R, HasGradientAt fbar0 (gradFbar0 x) x)
    (hf_conv : ∀ i : Fin m, ConvexOn ℝ (primalBall R) (fbar i))
    (hg : ∀ (i : Fin m) (x : H), x ∈ primalBall R → HasGradientAt (fbar i) (gradFbar i x) x)
    (traj : Ω → ℕ → H × EuclideanSpace ℝ (Fin m))
    (htraj : ∀ ω : Ω,
      traj ω = primalDualIter R lam0 (optimalStepSize R (dualRadius lam0) G T)
        (grad0 ω) (grad ω) (f ω) gamma)
    (hbdd_stoch : ∀ ω : Ω, HasBoundedGradients (grad0 ω) (grad ω) (f ω) gamma lam0 R G)
    (hbdd_exp : ∀ (w' : H) (lam' : EuclideanSpace ℝ (Fin m)),
      w' ∈ primalBall R → lam' ∈ dualBox lam0 →
        ‖primalGrad gradFbar0 gradFbar w' lam'‖ ≤ G ∧ ‖dualGrad fbar gamma w'‖ ≤ G)
    {w : H} (hw : w ∈ primalBall R)
    {lam : EuclideanSpace ℝ (Fin m)} (hlam : lam ∈ dualBox lam0)
    (hd_md : IsMartingaleDifference
      (fun t ω ↦ martingaleDiffTerm gradFbar0 gradFbar fbar (grad0 ω) (grad ω) (f ω)
        gamma (fun s ↦ (traj ω s).1) (fun s ↦ (traj ω s).2) w lam t) ℱ μ) :
    μ.real {ω | ¬ (expectedLagrangian fbar0 fbar gamma
        (ergodicPrimalAvg T (fun t ↦ (traj ω t).1)) lam -
      expectedLagrangian fbar0 fbar gamma w
        (ergodicDualAvg T (fun t ↦ (traj ω t).2)) ≤
      rateBound R (dualRadius lam0) G delta / Real.sqrt (T : ℝ))} ≤ delta := by
  let D := dualRadius lam0
  let p := 4 * G * (R + D)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hD_nonneg : 0 ≤ D := dualRadius_nonneg lam0
  have hRD_sum_pos : 0 < R + D := by
    by_contra hle
    have hR0 : R = 0 := by linarith
    have hD0 : D = 0 := by linarith
    dsimp only [D] at hD0
    rw [hR0, hD0] at hRD
    norm_num at hRD
  have hp_pos : 0 < p := by positivity
  have hlog_nonneg : 0 ≤ Real.log (1 / delta) := Real.log_nonneg (one_le_one_div hdelta0 hdelta1)
  let d : ℕ → Ω → ℝ := fun t ω ↦
    martingaleDiffTerm gradFbar0 gradFbar fbar (grad0 ω) (grad ω) (f ω)
      gamma (fun s ↦ (traj ω s).1) (fun s ↦ (traj ω s).2) w lam t
  have hmem_traj : ∀ (ω : Ω) (t : ℕ),
      (traj ω t).1 ∈ primalBall R ∧ (traj ω t).2 ∈ dualBox lam0 := by
    intro ω t
    rw [htraj ω]
    exact ⟨primalDualIter_fst_mem hR _ _ _ _ _ _ t, primalDualIter_snd_mem _ hlam0 _ _ _ _ _ t⟩
  have hd_bound : ∀ (t : ℕ) (ω : Ω), |d t ω| ≤ p := by
    intro t ω
    have hm := hmem_traj ω t
    have hbe := hbdd_exp (traj ω t).1 (traj ω t).2 hm.1 hm.2
    have hbs := (hbdd_stoch ω).2 t (traj ω t).1 (traj ω t).2 hm.1 hm.2
    exact abs_martingaleDiffTerm_le hm.1 hm.2 hw hlam hbe.1 hbs.1 hbe.2 hbs.2
  have hsup : Supermartingale (martingaleSum d) ℱ μ :=
    hd_md.martingale_martingaleSum.supermartingale
  let eps := p * Real.sqrt (2 * (T : ℝ) * Real.log (1 / delta))
  have heps_nonneg : 0 ≤ eps := by positivity
  have hazuma := hsup.measureReal_sub_ge_le_exp_const hp_pos.le T
    (fun k _ ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [martingaleSum_succ, add_sub_cancel_left]
      exact hd_bound k ω)
    heps_nonneg
  have hexp_eq : Real.exp (-eps ^ 2 / (2 * (T : ℝ) * p ^ 2)) = delta := by
    have heps_sq : eps ^ 2 = p ^ 2 * (2 * (T : ℝ) * Real.log (1 / delta)) := by
      dsimp only [eps]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have harg : -eps ^ 2 / (2 * (T : ℝ) * p ^ 2) = Real.log delta := by
      rw [heps_sq]
      have hdiv : -(p ^ 2 * (2 * (T : ℝ) * Real.log (1 / delta))) / (2 * (T : ℝ) * p ^ 2) =
          -Real.log (1 / delta) := by
        field_simp [hTpos.ne', hp_pos.ne']
      rw [hdiv, Real.log_div one_ne_zero hdelta0.ne', Real.log_one, zero_sub, neg_neg]
    rw [harg, Real.exp_log hdelta0]
  have hsub_event :
      {ω | ¬ (expectedLagrangian fbar0 fbar gamma
          (ergodicPrimalAvg T (fun t ↦ (traj ω t).1)) lam -
        expectedLagrangian fbar0 fbar gamma w
          (ergodicDualAvg T (fun t ↦ (traj ω t).2)) ≤
        rateBound R D G delta / Real.sqrt (T : ℝ))} ⊆
      {ω | eps ≤ martingaleSum d T ω - martingaleSum d 0 ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, martingaleSum_def, Finset.range_zero, Finset.sum_empty,
      sub_zero] at hω ⊢
    by_contra hlt
    push Not at hlt
    have htel := telescoping_saddle_gap_bound hR hlam0
      (optimalStepSize_pos hRD hG hT) hf0_conv hg0 hf_conv hg (hbdd_stoch ω)
      (wSeq := fun s ↦ (traj ω s).1) (lamSeq := fun s ↦ (traj ω s).2)
      (by rw [htraj ω]; rfl) (by rw [htraj ω]; rfl)
      (fun t ↦ by rw [htraj ω]; rfl) (fun t ↦ by rw [htraj ω]; rfl)
      hT hw hlam
    rw [step_size_tradeoff_eq hRD hG hT] at htel
    have heps_scale : ((1 : ℝ) / (T : ℝ)) * eps =
        p * Real.sqrt (2 * Real.log (1 / delta)) / Real.sqrt (T : ℝ) := by
      dsimp only [eps]
      have hsqT : Real.sqrt (2 * (T : ℝ) * Real.log (1 / delta)) =
          Real.sqrt (T : ℝ) * Real.sqrt (2 * Real.log (1 / delta)) := by
        have hrearr : 2 * (T : ℝ) * Real.log (1 / delta) =
            (T : ℝ) * (2 * Real.log (1 / delta)) := by ring
        rw [hrearr, Real.sqrt_mul hTpos.le]
      rw [hsqT]
      have hT_eq : (T : ℝ) = Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) :=
        (Real.mul_self_sqrt hTpos.le).symm
      calc ((1 : ℝ) / (T : ℝ)) * (p * (Real.sqrt (T : ℝ) * Real.sqrt (2 * Real.log (1 / delta))))
          = ((1 : ℝ) / (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ))) *
              (p * (Real.sqrt (T : ℝ) * Real.sqrt (2 * Real.log (1 / delta)))) := by
            rw [← hT_eq]
        _ = p * Real.sqrt (2 * Real.log (1 / delta)) / Real.sqrt (T : ℝ) := by
            field_simp [Real.sqrt_ne_zero'.mpr hTpos]
    have hnoise : ((1 : ℝ) / (T : ℝ)) * ∑ t ∈ Finset.range T, d t ω ≤
        p * Real.sqrt (2 * Real.log (1 / delta)) / Real.sqrt (T : ℝ) := by
      rw [← heps_scale]
      exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
    have hrate : rateBound R D G delta / Real.sqrt (T : ℝ) =
        Real.sqrt 2 * G * Real.sqrt (R ^ 2 + D ^ 2) / Real.sqrt (T : ℝ) +
          p * Real.sqrt (2 * Real.log (1 / delta)) / Real.sqrt (T : ℝ) := by
      rw [rateBound_def, add_div]
    exact hω (by linarith)
  exact (measureReal_mono hsub_event).trans (hazuma.trans_eq hexp_eq)

/-- **Theorem 1 (tight `(m + 1) * δ` union bound)**: with probability at least `1 - (m + 1) * δ`,
the ergodic primal average `wHat` satisfies both
`fbar0 wHat - fbar0 wStar ≤ rateBound R D G delta / Real.sqrt T` and
`fbar i wHat - gamma i ≤ rateBound R D G delta / (theta * Real.sqrt T)` for all `i : Fin m`. -/
theorem theorem_1_tight
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {fbar0 : H → ℝ} {gradFbar0 : H → H}
    {fbar : Fin m → H → ℝ} {gradFbar : Fin m → H → H}
    {grad0 : Ω → ℕ → H → H} {grad : Ω → ℕ → Fin m → H → H} {f : Ω → ℕ → Fin m → H → ℝ}
    {gamma lam0 : Fin m → ℝ} {R G delta theta : ℝ} {T : ℕ}
    {wStar : H} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint fbar0 fbar gamma R wStar lamStar)
    (hT : 0 < T) (hR : 0 ≤ R) (htheta : 0 < theta)
    (hlam0_ge : ∀ i : Fin m, lamStar i + theta ≤ lam0 i)
    (hRD : 0 < R ^ 2 + (dualRadius lam0) ^ 2) (hG : 0 < G)
    (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (hf0_conv : ConvexOn ℝ (primalBall R) fbar0)
    (hg0 : ∀ x ∈ primalBall R, HasGradientAt fbar0 (gradFbar0 x) x)
    (hf_conv : ∀ i : Fin m, ConvexOn ℝ (primalBall R) (fbar i))
    (hg : ∀ (i : Fin m) (x : H), x ∈ primalBall R → HasGradientAt (fbar i) (gradFbar i x) x)
    (traj : Ω → ℕ → H × EuclideanSpace ℝ (Fin m))
    (htraj : ∀ ω : Ω,
      traj ω = primalDualIter R lam0 (optimalStepSize R (dualRadius lam0) G T)
        (grad0 ω) (grad ω) (f ω) gamma)
    (hbdd_stoch : ∀ ω : Ω, HasBoundedGradients (grad0 ω) (grad ω) (f ω) gamma lam0 R G)
    (hbdd_exp : ∀ (w' : H) (lam' : EuclideanSpace ℝ (Fin m)),
      w' ∈ primalBall R → lam' ∈ dualBox lam0 →
        ‖primalGrad gradFbar0 gradFbar w' lam'‖ ≤ G ∧ ‖dualGrad fbar gamma w'‖ ≤ G)
    (hd_md_zero : IsMartingaleDifference
      (fun t ω ↦ martingaleDiffTerm gradFbar0 gradFbar fbar (grad0 ω) (grad ω) (f ω)
        gamma (fun s ↦ (traj ω s).1) (fun s ↦ (traj ω s).2) wStar 0 t) ℱ μ)
    (hd_md_coord : ∀ i : Fin m, IsMartingaleDifference
      (fun t ω ↦ martingaleDiffTerm gradFbar0 gradFbar fbar (grad0 ω) (grad ω) (f ω)
        gamma (fun s ↦ (traj ω s).1) (fun s ↦ (traj ω s).2)
        wStar (testDual lam0 lamStar i) t) ℱ μ) :
    let D := dualRadius lam0
    let wHat := fun ω : Ω ↦ ergodicPrimalAvg T (fun t ↦ (traj ω t).1)
    μ.real {ω | ¬ (fbar0 (wHat ω) - fbar0 wStar ≤ rateBound R D G delta / Real.sqrt (T : ℝ) ∧
      ∀ i : Fin m, fbar i (wHat ω) - gamma i ≤
        rateBound R D G delta / (theta * Real.sqrt (T : ℝ)))} ≤
      ((m : ℝ) + 1) * delta := by
  intro D wHat
  have hlam0_nonneg : ∀ i : Fin m, 0 ≤ lam0 i :=
    fun i ↦ by linarith [hsp.2.1 i, hlam0_ge i]
  have heps_nonneg : 0 ≤ rateBound R D G delta / Real.sqrt (T : ℝ) :=
    div_nonneg (rateBound_nonneg hR (dualRadius_nonneg lam0) hG.le hdelta0 hdelta1)
      (Real.sqrt_nonneg _)
  let E0 := {ω | ¬ (expectedLagrangian fbar0 fbar gamma (wHat ω) 0 -
    expectedLagrangian fbar0 fbar gamma wStar
      (ergodicDualAvg T (fun t ↦ (traj ω t).2)) ≤
    rateBound R D G delta / Real.sqrt (T : ℝ))}
  let Ei := fun i : Fin m ↦ {ω | ¬ (expectedLagrangian fbar0 fbar gamma
      (wHat ω) (testDual lam0 lamStar i) -
    expectedLagrangian fbar0 fbar gamma wStar
      (ergodicDualAvg T (fun t ↦ (traj ω t).2)) ≤
    rateBound R D G delta / Real.sqrt (T : ℝ))}
  have hE0 : μ.real E0 ≤ delta :=
    ergodic_saddle_gap_high_prob hT hR hlam0_nonneg hRD hG hdelta0 hdelta1
      hf0_conv hg0 hf_conv hg traj htraj hbdd_stoch hbdd_exp
      hsp.1 (zero_mem_dualBox hlam0_nonneg) hd_md_zero
  have hEi : ∀ i : Fin m, μ.real (Ei i) ≤ delta := fun i ↦
    ergodic_saddle_gap_high_prob hT hR hlam0_nonneg hRD hG hdelta0 hdelta1
      hf0_conv hg0 hf_conv hg traj htraj hbdd_stoch hbdd_exp
      hsp.1 (testDual_mem_dualBox hsp htheta.le hlam0_ge i) (hd_md_coord i)
  have hsub :
      {ω | ¬ (fbar0 (wHat ω) - fbar0 wStar ≤ rateBound R D G delta / Real.sqrt (T : ℝ) ∧
        ∀ i : Fin m, fbar i (wHat ω) - gamma i ≤
          rateBound R D G delta / (theta * Real.sqrt (T : ℝ)))} ⊆
      E0 ∪ ⋃ i : Fin m, Ei i := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, E0, Ei] at hω ⊢
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h0, hi⟩
    have hwHat : wHat ω ∈ primalBall R :=
      ergodicPrimalAvg_mem_primalBall hT fun t _ ↦ by
        rw [htraj ω]; exact primalDualIter_fst_mem hR _ _ _ _ _ _ t
    have hlamHat : ∀ k : Fin m,
        0 ≤ (ergodicDualAvg T (fun t ↦ (traj ω t).2)) k := fun k ↦
      (ergodicDualAvg_mem_dualBox hT (fun t _ ↦ by
        rw [htraj ω]; exact primalDualIter_snd_mem _ hlam0_nonneg _ _ _ _ _ t) k).1
    have hobj := objective_regret_le_of_saddle_gap hsp hlamHat h0
    have hcon : ∀ i : Fin m, fbar i (wHat ω) - gamma i ≤
        rateBound R D G delta / (theta * Real.sqrt (T : ℝ)) := by
      intro i
      have hvi := constraint_violation_le_of_saddle_gap hsp htheta hlam0_ge heps_nonneg
        hwHat hlamHat i (hi i)
      rwa [div_div, mul_comm (Real.sqrt (T : ℝ)) theta] at hvi
    exact hω ⟨hobj, hcon⟩
  calc μ.real {ω | ¬ (fbar0 (wHat ω) - fbar0 wStar ≤
        rateBound R D G delta / Real.sqrt (T : ℝ) ∧
      ∀ i : Fin m, fbar i (wHat ω) - gamma i ≤
        rateBound R D G delta / (theta * Real.sqrt (T : ℝ)))}
      ≤ μ.real (E0 ∪ ⋃ i : Fin m, Ei i) := measureReal_mono hsub
    _ ≤ μ.real E0 + μ.real (⋃ i : Fin m, Ei i) := measureReal_union_le _ _
    _ ≤ μ.real E0 + ∑ i : Fin m, μ.real (Ei i) := by
        gcongr
        exact measureReal_iUnion_fintype_le Ei
    _ ≤ delta + ∑ _i : Fin m, delta := add_le_add hE0 (Finset.sum_le_sum fun i _ ↦ hEi i)
    _ = ((m : ℝ) + 1) * delta := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Theorem 1**: with probability at least `1 - (2m + 1) * δ`, the ergodic
primal average `wHat` satisfies both
`fbar0 wHat - fbar0 wStar ≤ rateBound R D G delta / Real.sqrt T` and
`fbar i wHat - gamma i ≤ rateBound R D G delta / (theta * Real.sqrt T)` for all `i : Fin m`. -/
theorem theorem_1
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {fbar0 : H → ℝ} {gradFbar0 : H → H}
    {fbar : Fin m → H → ℝ} {gradFbar : Fin m → H → H}
    {grad0 : Ω → ℕ → H → H} {grad : Ω → ℕ → Fin m → H → H} {f : Ω → ℕ → Fin m → H → ℝ}
    {gamma lam0 : Fin m → ℝ} {R G delta theta : ℝ} {T : ℕ}
    {wStar : H} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint fbar0 fbar gamma R wStar lamStar)
    (hT : 0 < T) (hR : 0 ≤ R) (htheta : 0 < theta)
    (hlam0_ge : ∀ i : Fin m, lamStar i + theta ≤ lam0 i)
    (hRD : 0 < R ^ 2 + (dualRadius lam0) ^ 2) (hG : 0 < G)
    (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (hf0_conv : ConvexOn ℝ (primalBall R) fbar0)
    (hg0 : ∀ x ∈ primalBall R, HasGradientAt fbar0 (gradFbar0 x) x)
    (hf_conv : ∀ i : Fin m, ConvexOn ℝ (primalBall R) (fbar i))
    (hg : ∀ (i : Fin m) (x : H), x ∈ primalBall R → HasGradientAt (fbar i) (gradFbar i x) x)
    (traj : Ω → ℕ → H × EuclideanSpace ℝ (Fin m))
    (htraj : ∀ ω : Ω,
      traj ω = primalDualIter R lam0 (optimalStepSize R (dualRadius lam0) G T)
        (grad0 ω) (grad ω) (f ω) gamma)
    (hbdd_stoch : ∀ ω : Ω, HasBoundedGradients (grad0 ω) (grad ω) (f ω) gamma lam0 R G)
    (hbdd_exp : ∀ (w' : H) (lam' : EuclideanSpace ℝ (Fin m)),
      w' ∈ primalBall R → lam' ∈ dualBox lam0 →
        ‖primalGrad gradFbar0 gradFbar w' lam'‖ ≤ G ∧ ‖dualGrad fbar gamma w'‖ ≤ G)
    (hd_md_zero : IsMartingaleDifference
      (fun t ω ↦ martingaleDiffTerm gradFbar0 gradFbar fbar (grad0 ω) (grad ω) (f ω)
        gamma (fun s ↦ (traj ω s).1) (fun s ↦ (traj ω s).2) wStar 0 t) ℱ μ)
    (hd_md_coord : ∀ i : Fin m, IsMartingaleDifference
      (fun t ω ↦ martingaleDiffTerm gradFbar0 gradFbar fbar (grad0 ω) (grad ω) (f ω)
        gamma (fun s ↦ (traj ω s).1) (fun s ↦ (traj ω s).2)
        wStar (testDual lam0 lamStar i) t) ℱ μ) :
    let D := dualRadius lam0
    let wHat := fun ω : Ω ↦ ergodicPrimalAvg T (fun t ↦ (traj ω t).1)
    μ.real {ω | ¬ (fbar0 (wHat ω) - fbar0 wStar ≤ rateBound R D G delta / Real.sqrt (T : ℝ) ∧
      ∀ i : Fin m, fbar i (wHat ω) - gamma i ≤
        rateBound R D G delta / (theta * Real.sqrt (T : ℝ)))} ≤
      (2 * (m : ℝ) + 1) * delta := by
  have htight := theorem_1_tight hsp hT hR htheta hlam0_ge hRD hG hdelta0 hdelta1
    hf0_conv hg0 hf_conv hg traj htraj hbdd_stoch hbdd_exp hd_md_zero hd_md_coord
  refine htight.trans ?_
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

/-- **Theorem 2 (`\label{thm:2}`, repaired)**: when Algorithm 1 is run with tightened thresholds
`\hat{\gamma}_i = \gamma_i - \frac{\mu'(\delta)}{\theta\sqrt{T}}`, with probability at least
`1 - (2m + 1) * δ`, the ergodic primal average `wHat` satisfies all original constraints
`fbar i wHat ≤ gamma i` (`i : Fin m`) and achieves objective gap
`fbar0 wHat - fbar0 wStar ≤ (1 + (∑ i, lam0 i) / theta) * rateBound R D G' delta / Real.sqrt T`.
-/
theorem theorem_2_repaired
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {fbar0 : H → ℝ} {gradFbar0 : H → H}
    {fbar : Fin m → H → ℝ} {gradFbar : Fin m → H → H}
    {grad0 : Ω → ℕ → H → H} {grad : Ω → ℕ → Fin m → H → H} {f : Ω → ℕ → Fin m → H → ℝ}
    {gamma lam0 : Fin m → ℝ} {R G' delta theta : ℝ} {T : ℕ}
    {wStar wTilde : H} {lamStar lamTilde : EuclideanSpace ℝ (Fin m)}
    (hsp_star : IsSaddlePoint fbar0 fbar gamma R wStar lamStar)
    (hsp_tilde : IsSaddlePoint fbar0 fbar
      (tightenedThreshold gamma R (dualRadius lam0) G' delta theta T) R wTilde lamTilde)
    (hT : 0 < T) (hR : 0 ≤ R) (htheta : 0 < theta)
    (hlamTilde_ge : ∀ i : Fin m, lamTilde i + theta ≤ lam0 i)
    (hRD : 0 < R ^ 2 + (dualRadius lam0) ^ 2) (hG' : 0 < G')
    (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (hf0_conv : ConvexOn ℝ (primalBall R) fbar0)
    (hg0 : ∀ x ∈ primalBall R, HasGradientAt fbar0 (gradFbar0 x) x)
    (hf_conv : ∀ i : Fin m, ConvexOn ℝ (primalBall R) (fbar i))
    (hg : ∀ (i : Fin m) (x : H), x ∈ primalBall R → HasGradientAt (fbar i) (gradFbar i x) x)
    (traj : Ω → ℕ → H × EuclideanSpace ℝ (Fin m))
    (htraj : ∀ ω : Ω,
      traj ω = primalDualIter R lam0 (optimalStepSize R (dualRadius lam0) G' T)
        (grad0 ω) (grad ω) (f ω)
        (tightenedThreshold gamma R (dualRadius lam0) G' delta theta T))
    (hbdd_stoch : ∀ ω : Ω,
      HasBoundedGradients (grad0 ω) (grad ω) (f ω)
        (tightenedThreshold gamma R (dualRadius lam0) G' delta theta T) lam0 R G')
    (hbdd_exp : ∀ (w' : H) (lam' : EuclideanSpace ℝ (Fin m)),
      w' ∈ primalBall R → lam' ∈ dualBox lam0 →
        ‖primalGrad gradFbar0 gradFbar w' lam'‖ ≤ G' ∧
          ‖dualGrad fbar
            (tightenedThreshold gamma R (dualRadius lam0) G' delta theta T) w'‖ ≤ G')
    (hd_md_zero : IsMartingaleDifference
      (fun t ω ↦ martingaleDiffTerm gradFbar0 gradFbar fbar (grad0 ω) (grad ω) (f ω)
        (tightenedThreshold gamma R (dualRadius lam0) G' delta theta T)
        (fun s ↦ (traj ω s).1) (fun s ↦ (traj ω s).2) wTilde 0 t) ℱ μ)
    (hd_md_coord : ∀ i : Fin m, IsMartingaleDifference
      (fun t ω ↦ martingaleDiffTerm gradFbar0 gradFbar fbar (grad0 ω) (grad ω) (f ω)
        (tightenedThreshold gamma R (dualRadius lam0) G' delta theta T)
        (fun s ↦ (traj ω s).1) (fun s ↦ (traj ω s).2)
        wTilde (testDual lam0 lamTilde i) t) ℱ μ) :
    let D := dualRadius lam0
    let wHat := fun ω : Ω ↦ ergodicPrimalAvg T (fun t ↦ (traj ω t).1)
    μ.real {ω | ¬ (fbar0 (wHat ω) - fbar0 wStar ≤
        (1 + (∑ i : Fin m, lam0 i) / theta) * rateBound R D G' delta / Real.sqrt (T : ℝ) ∧
      ∀ i : Fin m, fbar i (wHat ω) ≤ gamma i)} ≤
      (2 * (m : ℝ) + 1) * delta := by
  intro D wHat
  have hthm1 := theorem_1 hsp_tilde hT hR htheta hlamTilde_ge hRD hG' hdelta0 hdelta1
    hf0_conv hg0 hf_conv hg traj htraj hbdd_stoch hbdd_exp hd_md_zero hd_md_coord
  have hobj_gap := saddle_point_obj_gap_le hsp_star hsp_tilde hR htheta
    hlamTilde_ge hG' hdelta0 hdelta1
  have hsub :
      {ω | ¬ (fbar0 (wHat ω) - fbar0 wStar ≤
          (1 + (∑ i : Fin m, lam0 i) / theta) * rateBound R D G' delta / Real.sqrt (T : ℝ) ∧
        ∀ i : Fin m, fbar i (wHat ω) ≤ gamma i)} ⊆
      {ω | ¬ (fbar0 (wHat ω) - fbar0 wTilde ≤
          rateBound R D G' delta / Real.sqrt (T : ℝ) ∧
        ∀ i : Fin m,
          fbar i (wHat ω) - tightenedThreshold gamma R D G' delta theta T i ≤
            rateBound R D G' delta / (theta * Real.sqrt (T : ℝ)))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro ⟨hobj_tilde, hcon_tilde⟩
    apply hω
    refine ⟨?_, ?_⟩
    · have hcomb :
          rateBound R D G' delta / Real.sqrt (T : ℝ) +
            ((∑ i : Fin m, lam0 i) / theta) *
              (rateBound R D G' delta / Real.sqrt (T : ℝ)) =
          (1 + (∑ i : Fin m, lam0 i) / theta) *
            rateBound R D G' delta / Real.sqrt (T : ℝ) := by ring
      linarith
    · intro i
      have hi := hcon_tilde i
      rw [tightenedThreshold_def] at hi
      linarith
  exact (measureReal_mono hsub).trans hthm1

end HighProbabilityTheorems

end Papers.arxiv_1211_6013

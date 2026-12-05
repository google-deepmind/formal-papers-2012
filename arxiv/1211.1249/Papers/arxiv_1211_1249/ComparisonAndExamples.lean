module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuemei Chen, Yingying Qi, Chunyan Yang,
   "New Existence Theorems about the Solutions of Some Stochastic Integral Equations",
   arXiv:1211.1249, https://arxiv.org/abs/1211.1249. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Papers.arxiv_1211_1249.SdeOperators
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Condition Comparison, Calibration Counterexample, and Linear/GBM SDE Examples

This module formalizes Section 5 (comparison of Theorem 1.5 and Theorem 1.6 hypotheses) and
Section 6 (linear stochastic integral equations (15) and geometric Brownian motion equation (16))
of Xuemei Chen, Yingying Qi, and Chunyan Yang, *New Existence Theorems about the Solutions of
Some Stochastic Integral Equations* (`arXiv:1211.1249`):
1. `section5_condition_incomparability`: explicit real parameter tuples proving that Theorem 1.5
   condition (6) and Theorem 1.6 condition (9) are logically incomparable in both directions.
2. `section6_calibration_counterexample`: explicit verification of the Section 6 calibration error
   (`f(s) = g(s) = 1` on `[0, 1]`, `r = 1`), where the true sup-norm bound `d_true = 1` violates
   condition (6) (`6 > 1`) despite `6 c · 0 = 0 ≤ 1`.
3. `equation_15_linear_sde_unique_zero`: global existence and uniqueness of the trivial solution
   `0 : L2ContinuousAdapted ℱ P 0 1` for the homogeneous linear SDE (15).
4. `equation_16_gbm_homogeneous_unique_zero`: specialization to the homogeneous geometric Brownian
   motion Equation (16) (`h₀ = 0`), whose unique solution is `0`.
5. `geometricBrownianMotion_isSDESolution_unique`: embedding of
   `TauCeti.Probability.geometricBrownianMotion` into `L2ContinuousAdapted ℱ P 0 1`, Itô-formula
   verification that it solves the inhomogeneous Black–Scholes SDE with initial datum `x₀`, and
   global uniqueness in `L2ContinuousAdapted ℱ P 0 1`.

## Main declarations

* `Papers.arxiv_1211_1249.section5_condition_incomparability`
* `Papers.arxiv_1211_1249.section6_calibration_counterexample`
* `Papers.arxiv_1211_1249.equation_15_linear_sde_unique_zero`
* `Papers.arxiv_1211_1249.equation_16_gbm_homogeneous_unique_zero`
* `Papers.arxiv_1211_1249.geometricBrownianMotion_isSDESolution_unique`

## Source correspondence

* `main.tex`: Section 5
  (`\section{Comparing Theorem 1.5 with Theorem 1.6}`) and Section 6
  (`\section{An Example for Theorem 1.5}`, Equations (15) and (16)).

## Formalization Notes

* Section 5 claims without quantifier discipline that condition (6) of Theorem 1.5 is weaker than
  condition (9) of Theorem 1.6; `section5_condition_incomparability` exhibits concrete tuples
  showing neither condition implies the other.
* Section 6 sets `d = sup E|X_s|^2`, `c = max {f(s)^2, g(s)^2}`, and `6 c d = r^2` for Equation (15)
  with `h₀ = 0`, confusing `L²` norms with squared `L²` norms, treating `r` as a function of the
  unknown process `X_s`, and omitting global state boundedness;
  `section6_calibration_counterexample` shows that on `[0, 1]` with `f = g = 1` and `r = 1`, the
  true sup-norm bound `d_true = 1` gives `3 · 0 + 3 · 2 · 1 · 1^2 = 6 > 1`, violating (6).
* Equation (16) omits a non-zero initial condition (`h₀ = 0`), so its unique solution is identically
  zero (`equation_16_gbm_homogeneous_unique_zero`); non-trivial geometric Brownian motion
  `x₀ exp((u - σ²/2)t + σ W_t)` requires initial datum `h₀ = x₀`
  (`geometricBrownianMotion_isSDESolution_unique`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1211_1249

/-! ### Section 5 & Section 6: Condition Comparison and Calibration Counterexample -/

section ConditionComparison

/-- **Section 5 condition incomparability**: for fixed radius `r > 0`, Theorem 1.5 condition (6)
(`3 * h0_sq + 3 * (1 + (b - a)) * (b - a) * d ^ 2 ≤ r ^ 2`) and Theorem 1.6 condition (9)
(`2 * c ^ 2 * (1 + (b - a)) * (b - a) < 1`) are logically independent:
1. At `(a, b, r, h0_sq, d, c) = (0, 1, 1, 0, 1 / 3, 1)`, condition (6) holds (`2 / 3 ≤ 1`) while
   condition (9) fails (`4 ≥ 1`).
2. At `(a, b, r, h0_sq, d, c) = (0, 1, 1, 1, 0, 0)`, condition (9) holds (`0 < 1`) while
   condition (6) fails (`3 > 1`). -/
theorem section5_condition_incomparability :
    (∃ a b r h0_sq d c : ℝ, a < b ∧ 0 < r ∧ 0 ≤ h0_sq ∧ 0 ≤ d ∧ 0 ≤ c ∧
      3 * h0_sq + 3 * (1 + (b - a)) * (b - a) * d ^ 2 ≤ r ^ 2 ∧
      ¬ (2 * c ^ 2 * (1 + (b - a)) * (b - a) < 1)) ∧
    (∃ a b r h0_sq d c : ℝ, a < b ∧ 0 < r ∧ 0 ≤ h0_sq ∧ 0 ≤ d ∧ 0 ≤ c ∧
      2 * c ^ 2 * (1 + (b - a)) * (b - a) < 1 ∧
      ¬ (3 * h0_sq + 3 * (1 + (b - a)) * (b - a) * d ^ 2 ≤ r ^ 2)) := by
  refine ⟨⟨0, 1, 1, 0, 1 / 3, 1, by norm_num⟩, ⟨0, 1, 1, 1, 0, 0, by norm_num⟩⟩

/-- **Section 6 calibration counterexample**: for `f(s) = 1`, `g(s) = 1` on `[0, 1]`
(`c = max {f(s)², g(s)²} = 1`) and `r = 1`, the true sup-norm bound on `|x| ≤ r` is `d_true = 1`,
so `3 * 0 + 3 * (1 + (1 - 0)) * (1 - 0) * d_true ^ 2 = 6 > 1 = r ^ 2`, violating condition (6)
of Theorem 1.5 even though `h₀ = 0` satisfies `6 * c * 0 = 0 ≤ r ^ 2`. -/
theorem section6_calibration_counterexample :
    let a : ℝ := 0; let b : ℝ := 1; let r : ℝ := 1
    let f : ℝ → ℝ := fun _ ↦ 1; let g : ℝ → ℝ := fun _ ↦ 1
    let c : ℝ := 1; let d_true : ℝ := 1
    (∀ s ∈ Set.Icc a b, max ((f s) ^ 2) ((g s) ^ 2) = c) ∧
      (sSup {y : ℝ | ∃ s ∈ Set.Icc a b, ∃ x : ℝ, |x| ≤ r ∧
        (y = |f s * x| ∨ y = |g s * x|)} = d_true) ∧
      6 * c * (0 : ℝ) ≤ r ^ 2 ∧
      ¬ (3 * (0 : ℝ) + 3 * (1 + (b - a)) * (b - a) * d_true ^ 2 ≤ r ^ 2) := by
  dsimp only
  refine ⟨fun _ _ ↦ by norm_num, ?_, by norm_num, by norm_num⟩
  have hne : {y : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ x : ℝ, |x| ≤ 1 ∧
      (y = |(1 : ℝ) * x| ∨ y = |(1 : ℝ) * x|)}.Nonempty :=
    ⟨1, 0, left_mem_Icc.mpr zero_le_one, 1, by norm_num, Or.inl (by norm_num)⟩
  have hbdd : BddAbove {y : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ x : ℝ, |x| ≤ 1 ∧
      (y = |(1 : ℝ) * x| ∨ y = |(1 : ℝ) * x|)} :=
    ⟨1, by rintro y ⟨_, _, x, hx, rfl | rfl⟩ <;> simpa using hx⟩
  refine le_antisymm (csSup_le hne ?_) (le_csSup hbdd ?_)
  · rintro y ⟨_, _, x, hx, rfl | rfl⟩ <;> simpa using hx
  · exact ⟨0, left_mem_Icc.mpr zero_le_one, 1, by norm_num, Or.inl (by norm_num)⟩

end ConditionComparison

/-! ### Global Picard Uniqueness Helper for Lipschitz SDEs -/

section PicardUniqueness

private lemma integral_sub_pow_timeIntervalMeasure {a u : ℝ≥0} (hau : a ≤ u) (n : ℕ) :
    ∫ s : ℝ≥0, ((s : ℝ) - (a : ℝ)) ^ n ∂(timeIntervalMeasure a u) =
      ((u : ℝ) - (a : ℝ)) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hind : (fun s : ℝ≥0 ↦
      (Set.Ioc a u).indicator (fun r : ℝ≥0 ↦ ((r : ℝ) - (a : ℝ)) ^ n) s) =
      fun s : ℝ≥0 ↦
        (Set.Ioc (a : ℝ) (u : ℝ)).indicator (fun x : ℝ ↦ (x - (a : ℝ)) ^ n) (s : ℝ) := by
    ext s
    by_cases hs : s ∈ Set.Ioc a u
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (s : ℝ) ∈ Set.Ioc (a : ℝ) (u : ℝ)
        from ⟨hs.1, hs.2⟩)]
    · rw [Set.indicator_of_notMem hs]
      symm
      exact Set.indicator_of_notMem (fun (h : (s : ℝ) ∈ Set.Ioc (a : ℝ) (u : ℝ)) ↦ hs ⟨h.1, h.2⟩) _
  have hrange : ∀ x : ℝ, x ∉ Set.range ((↑) : ℝ≥0 → ℝ) →
      (Set.Ioc (a : ℝ) (u : ℝ)).indicator (fun y : ℝ ↦ (y - (a : ℝ)) ^ n) x = 0 := fun x hx ↦
    Set.indicator_of_notMem
      (fun (hmem : x ∈ Set.Ioc (a : ℝ) (u : ℝ)) ↦ hx ⟨⟨x, (a.coe_nonneg).trans hmem.1.le⟩, rfl⟩) _
  have hcomap : ∫ s : ℝ≥0, ((s : ℝ) - (a : ℝ)) ^ n ∂(timeIntervalMeasure a u) =
      ∫ x in Set.Ioc (a : ℝ) (u : ℝ), (x - (a : ℝ)) ^ n ∂volume := by
    rw [timeIntervalMeasure_def, ← integral_indicator measurableSet_Ioc, hind,
      ← (NNReal.isClosedEmbedding_coe.measurableEmbedding).integral_map,
      (NNReal.isClosedEmbedding_coe.measurableEmbedding).map_comap,
      setIntegral_eq_integral_of_forall_compl_eq_zero hrange,
      ← integral_indicator measurableSet_Ioc]
  rw [hcomap, ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hau),
    intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ n) (a : ℝ), sub_self,
    integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.cast_add_one]

private lemma picard_step_alg (M K δ : ℝ) (n : ℕ) :
    K * (M * K ^ n / (n.factorial : ℝ) * (δ ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) =
      M * (K * δ) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ' K n, pow_succ' δ n]
  field_simp

private lemma unique_isSDESolution_of_lip {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a b : ℝ≥0} (hab : a ≤ b) (h₀ : Lp ℝ 2 P)
    (hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g)
    {f : ℝ≥0 → Ω → ℝ → ℝ}
    (hf_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ f q.1.1 q.1.2 q.2))
    (hf0 : MemLp (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 0) 2 (prodIntervalMeasure P a b))
    {σ : ℝ≥0 → Ω → ℝ → ℝ}
    (hσ_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ σ q.1.1 q.1.2 q.2))
    (hσ0 : MemLp (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 0) 2 (prodIntervalMeasure P a b))
    {c : ℝ} (hc0 : 0 ≤ c)
    (hf_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |f s ω x - f s ω y| ≤ c * |x - y|)
    (hσ_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |σ s ω x - σ s ω y| ≤ c * |x - y|)
    {X Y : L2ContinuousAdapted ℱ P a b}
    (hX : IsSDESolution hW a b h₀ f σ X)
    (hY : IsSDESolution hW a b h₀ f σ Y) :
    X = Y := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let A := sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas
  have hAX : A X = X := isFixedPt_of_isSDESolution hW hc hab hf_meas hσ_meas hX
  have hAY : A Y = Y := isFixedPt_of_isSDESolution hW hc hab hf_meas hσ_meas hY
  generalize hZ_def : X - Y = Z
  let K : ℝ := 2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ)))
  have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  have hK : 0 ≤ K := by positivity
  have hstep : ∀ t : Set.Icc a b,
      ‖Z t‖ ^ 2 ≤ K * ∫ s : ℝ≥0, ‖Z (Set.projIcc a b hab s)‖ ^ 2 ∂(timeIntervalMeasure a t.1) := by
    intro t
    have hZt : Z t = A X t - A Y t := by rw [← hZ_def, hAX, hAY]; rfl
    have hlip := norm_sdeOperator_apply_sub_sq_lip_le hW hc hab h₀ hh₀ hf_meas hf0 hσ_meas hσ0
      hc0 hc0 le_rfl le_rfl hf_lip hσ_lip X Y t
    have hae_sub : (fun p : ℝ≥0 × Ω ↦ ((toL2Adapted Z).rep p.1 p.2) ^ 2) =ᵐ[
        prodIntervalMeasure P a t.1]
        fun p : ℝ≥0 × Ω ↦ ((toL2Adapted X).rep p.1 p.2 - (toL2Adapted Y).rep p.1 p.2) ^ 2 := by
      refine ae_mono (prodIntervalMeasure_mono_right P t.2.2) ?_
      have hlin : (toL2Adapted Z : Lp ℝ 2 (prodIntervalMeasure P a b)) =
          (toL2Adapted X : Lp ℝ 2 (prodIntervalMeasure P a b)) -
            (toL2Adapted Y : Lp ℝ 2 (prodIntervalMeasure P a b)) := by
        rw [← hZ_def]; exact congrArg Subtype.val (map_sub toL2Adapted X Y)
      filter_upwards [(toL2Adapted Z).ae_eq_rep,
        Lp.coeFn_sub (toL2Adapted X : Lp ℝ 2 (prodIntervalMeasure P a b))
          (toL2Adapted Y : Lp ℝ 2 (prodIntervalMeasure P a b)),
        (toL2Adapted X).ae_eq_rep, (toL2Adapted Y).ae_eq_rep] with p h1 hsub hx hy
      have h1' : (toL2Adapted Z).rep p.1 p.2 =
          ((toL2Adapted Z : Lp ℝ 2 (prodIntervalMeasure P a b))) p := h1
      change ((toL2Adapted Z).rep p.1 p.2) ^ 2 =
        ((toL2Adapted X).rep p.1 p.2 - (toL2Adapted Y).rep p.1 p.2) ^ 2
      rw [h1', hlin, hsub, Pi.sub_apply, ← hx, ← hy]; rfl
    rw [hZt]
    refine hlip.trans_eq ?_
    rw [← integral_congr_ae hae_sub, integral_sq_toL2Adapted_Ioc hab Z t]
  have hind : ∀ n : ℕ, ∀ t : Set.Icc a b,
      ‖Z t‖ ^ 2 ≤ ‖Z‖ ^ 2 * (K * ((t.1 : ℝ) - (a : ℝ))) ^ n / (n.factorial : ℝ) := by
    intro n; induction n with
    | zero =>
      intro t; simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact pow_le_pow_left₀ (norm_nonneg _) (Z.norm_apply_le t) 2
    | succ n ih =>
      intro t
      have hae_s : (fun s : ℝ≥0 ↦ ‖Z (Set.projIcc a b hab s)‖ ^ 2) ≤ᵐ[timeIntervalMeasure a t.1]
          fun s : ℝ≥0 ↦ ‖Z‖ ^ 2 * (K * ((s : ℝ) - (a : ℝ))) ^ n / (n.factorial : ℝ) := by
        rw [EventuallyLE, timeIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun s hs ↦ ?_
        have hproj : Set.projIcc a b hab s = ⟨s, ⟨hs.1.le, hs.2.trans t.2.2⟩⟩ :=
          Set.projIcc_of_mem hab ⟨hs.1.le, hs.2.trans t.2.2⟩
        simpa [hproj] using ih ⟨s, ⟨hs.1.le, hs.2.trans t.2.2⟩⟩
      have hint1 : Integrable (fun s : ℝ≥0 ↦ ‖Z (Set.projIcc a b hab s)‖ ^ 2)
          (timeIntervalMeasure a t.1) := by
        have hproj_cont : Continuous (Set.projIcc a b hab) :=
          (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
        refine (integrable_const (‖Z‖ ^ 2)).mono'
          (((continuous_norm.comp (Z.1.continuous.comp hproj_cont)).pow 2).aestronglyMeasurable)
          (Eventually.of_forall fun s ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (Z.norm_apply_le _) 2
      have hint2 : Integrable
          (fun s : ℝ≥0 ↦ ‖Z‖ ^ 2 * (K * ((s : ℝ) - (a : ℝ))) ^ n / (n.factorial : ℝ))
          (timeIntervalMeasure a t.1) := by
        refine (integrable_const
            (‖Z‖ ^ 2 * (K * ((t.1 : ℝ) - (a : ℝ))) ^ n / (n.factorial : ℝ))).mono'
          ((by fun_prop : Continuous fun s : ℝ≥0 ↦
            ‖Z‖ ^ 2 * (K * ((s : ℝ) - (a : ℝ))) ^ n / (n.factorial : ℝ)).aestronglyMeasurable) ?_
        rw [timeIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun s hs ↦ ?_
        have hs0 : 0 ≤ (s : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1.le)
        rw [Real.norm_of_nonneg (by positivity)]; gcongr; exact hs.2
      calc ‖Z t‖ ^ 2
          ≤ K * ∫ s : ℝ≥0, ‖Z (Set.projIcc a b hab s)‖ ^ 2 ∂(timeIntervalMeasure a t.1) :=
            hstep t
        _ ≤ K * ∫ s : ℝ≥0, ‖Z‖ ^ 2 * (K * ((s : ℝ) - (a : ℝ))) ^ n / (n.factorial : ℝ)
              ∂(timeIntervalMeasure a t.1) :=
            mul_le_mul_of_nonneg_left (integral_mono_ae hint1 hint2 hae_s) hK
        _ = K * (‖Z‖ ^ 2 * K ^ n / (n.factorial : ℝ) *
              ∫ s : ℝ≥0, ((s : ℝ) - (a : ℝ)) ^ n ∂(timeIntervalMeasure a t.1)) := by
            have hrew :
                (fun s : ℝ≥0 ↦ ‖Z‖ ^ 2 * (K * ((s : ℝ) - (a : ℝ))) ^ n / (n.factorial : ℝ)) =
                fun s : ℝ≥0 ↦ (‖Z‖ ^ 2 * K ^ n / (n.factorial : ℝ)) * ((s : ℝ) - (a : ℝ)) ^ n := by
              ext s; rw [mul_pow]; ring
            rw [hrew, integral_const_mul]
        _ = K * (‖Z‖ ^ 2 * K ^ n / (n.factorial : ℝ) *
              (((t.1 : ℝ) - (a : ℝ)) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) := by
            rw [integral_sub_pow_timeIntervalMeasure t.2.1 n]
        _ = ‖Z‖ ^ 2 * (K * ((t.1 : ℝ) - (a : ℝ))) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
            picard_step_alg (‖Z‖ ^ 2) K ((t.1 : ℝ) - (a : ℝ)) n
  have hZ0 : Z = 0 := by
    apply Subtype.ext; ext1 t
    have hind_t : ∀ n : ℕ,
        ‖Z t‖ ^ 2 ≤ ‖Z‖ ^ 2 * (K * ((t.1 : ℝ) - (a : ℝ))) ^ n / (n.factorial : ℝ) :=
      fun n ↦ hind n t
    generalize ‖Z‖ ^ 2 = M_norm at hind_t
    have hlim : Tendsto
        (fun n : ℕ ↦ M_norm * (K * ((t.1 : ℝ) - (a : ℝ))) ^ n / (n.factorial : ℝ))
        atTop (𝓝 0) := by
      have h1 : Tendsto
          (fun n : ℕ ↦ M_norm * ((K * ((t.1 : ℝ) - (a : ℝ))) ^ n / (n.factorial : ℝ)))
          atTop (𝓝 (M_norm * 0)) :=
        (FloorSemiring.tendsto_pow_div_factorial_atTop
          (K * ((t.1 : ℝ) - (a : ℝ)))).const_mul M_norm
      rw [mul_zero] at h1
      exact h1.congr fun n ↦ (mul_div_assoc M_norm _ _).symm
    have ht0 : ‖Z t‖ ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hind_t)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ht0 (sq_nonneg _)))
  exact sub_eq_zero.mp (hZ_def.trans hZ0)

end PicardUniqueness

/-! ### Section 6: Linear SDE (15) and Geometric Brownian Motion Equation (16) -/

section LinearAndGbmExamples

/-- **Equation (15) linear SDE**: for any measurable bounded deterministic functions
`f, g : ℝ≥0 → ℝ` on `[0, 1]`, `0 : L2ContinuousAdapted ℱ P 0 1` is the unique `IsSDESolution`
on `[0, 1]` of `X_t = ∫_0^t f(s) X_s ds + ∫_0^t g(s) X_s dW(s)` (`h₀ = 0`). -/
theorem equation_15_linear_sde_unique_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f g : ℝ≥0 → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hbdd : ∃ M : ℝ, ∀ s ∈ Set.Ioc (0 : ℝ≥0) 1, |f s| ≤ M ∧ |g s| ≤ M) :
    IsSDESolution hW 0 1 0 (fun s _ x ↦ f s * x) (fun s _ x ↦ g s * x) 0 ∧
      ∀ X : L2ContinuousAdapted ℱ P 0 1,
        IsSDESolution hW 0 1 0 (fun s _ x ↦ f s * x) (fun s _ x ↦ g s * x) X → X = 0 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hzero : IsSDESolution hW 0 1 0 (fun s _ x ↦ f s * x) (fun s _ x ↦ g s * x) 0 := by
    rw [isSDESolution_iff]
    refine ⟨0, stronglyMeasurable_zero, fun _ _ ↦ Lp.coeFn_zero ℝ 2 P, by simp, by simp, fun t ↦ ?_⟩
    have hito0 : itoIntegralOn hW 0 1 (fun s _ ↦ g s * (0 : ℝ)) t.1 =ᵐ[P] 0 := by
      have htrunc : truncateIoc (Ω := Ω) 0 1 (fun s _ ↦ g s * (0 : ℝ)) = 0 := by
        ext s ω; simp [truncateIoc_def]
      rw [itoIntegralOn_def, htrunc]; exact (hW.itoIntegral_zero_indist hc).ae_eq_eval t.1
    filter_upwards [Lp.coeFn_zero ℝ 2 P, hito0] with ω h0 hi
    change ((0 : L2ContinuousAdapted ℱ P 0 1) t : Ω → ℝ) ω =
      ((0 : Lp ℝ 2 P) : Ω → ℝ) ω + itoIntegralOn hW 0 1 (fun s _ ↦ g s * (0 : ℝ)) t.1 ω +
        driftIntegralOn 0 (fun s _ ↦ f s * (0 : ℝ)) t.1 ω
    simp only [mul_zero, driftIntegralOn_def, integral_zero] at h0 hi ⊢
    rw [h0, hi]; simp
  refine ⟨hzero, fun X hX ↦ ?_⟩
  obtain ⟨M, hM⟩ := hbdd
  let c : ℝ := max M 0
  have hc0 : 0 ≤ c := le_max_right M 0
  have hf_unc : Measurable (Function.uncurry fun (s : ℝ≥0) (x : ℝ) ↦ f s * x) :=
    (hf_meas.comp measurable_fst).mul measurable_snd
  have hg_unc : Measurable (Function.uncurry fun (s : ℝ≥0) (x : ℝ) ↦ g s * x) :=
    (hg_meas.comp measurable_fst).mul measurable_snd
  refine unique_isSDESolution_of_lip hW hc zero_le_one 0
    ⟨0, stronglyMeasurable_zero, Lp.coeFn_zero ℝ 2 P⟩
    (measurable_predictable_of_borel ℱ hf_unc) (by simp)
    (measurable_predictable_of_borel ℱ hg_unc) (by simp) hc0 ?_ ?_ hX hzero
  · intro s hs _ x y; rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hM s hs).1.trans (le_max_left M 0)) (abs_nonneg _)
  · intro s hs _ x y; rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hM s hs).2.trans (le_max_left M 0)) (abs_nonneg _)

/-- **Equation (16) homogeneous geometric Brownian motion**: for any constants `u, σ : ℝ`,
`0 : L2ContinuousAdapted ℱ P 0 1` is the unique `IsSDESolution` on `[0, 1]` of the homogeneous
equation `X_t = ∫_0^t u X_s ds + ∫_0^t σ X_s dW(s)` (`h₀ = 0`). -/
theorem equation_16_gbm_homogeneous_unique_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (u σ : ℝ) :
    IsSDESolution hW 0 1 0 (fun _ _ x ↦ u * x) (fun _ _ x ↦ σ * x) 0 ∧
      ∀ X : L2ContinuousAdapted ℱ P 0 1,
        IsSDESolution hW 0 1 0 (fun _ _ x ↦ u * x) (fun _ _ x ↦ σ * x) X → X = 0 :=
  equation_15_linear_sde_unique_zero hW hc measurable_const measurable_const
    ⟨max |u| |σ|, fun _ _ ↦ ⟨le_max_left _ _, le_max_right _ _⟩⟩

private lemma memLp_sSup_abs_geometricBrownianMotion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (x₀ u σ : ℝ) :
    ∃ M : Ω → ℝ, MemLp M 2 P ∧
      ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
        |TauCeti.Probability.geometricBrownianMotion x₀ u σ W s ω| ≤ M ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc_exp : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ exponentialMartingale σ W t ω) := by
    filter_upwards [hc] with ω hω
    have heq : (fun t : ℝ≥0 ↦ exponentialMartingale σ W t ω) =
        fun t : ℝ≥0 ↦ Real.exp (σ * W t ω - σ ^ 2 * (t : ℝ) / 2) :=
      funext fun t ↦ exponentialMartingale_def σ W t ω
    rw [heq]; fun_prop
  have hdoob : MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |exponentialMartingale σ W t ω|) ''
      Set.Icc 0 1)) 2 P :=
    (hW.martingale_exponentialMartingale σ).memLp_sSup_abs_Icc hc_exp 1
      (hW.toIsPreBrownianReal.memLp_exponentialMartingale σ 1 (by norm_num))
  let C : ℝ := |x₀| * Real.exp |u|
  refine ⟨fun ω ↦ C * sSup ((fun t : ℝ≥0 ↦ |exponentialMartingale σ W t ω|) '' Set.Icc 0 1),
    hdoob.const_mul C, ?_⟩
  filter_upwards [hc_exp] with ω hω s hs
  rw [TauCeti.Probability.geometricBrownianMotion_eq_mul_exponentialMartingale, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (u * (s : ℝ)) ≤ Real.exp |u| := by
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_of_nonneg s.coe_nonneg]
    exact mul_le_of_le_one_right (abs_nonneg u) (NNReal.coe_le_coe.mpr hs.2)
  have hbdd_set : BddAbove ((fun t : ℝ≥0 ↦ |exponentialMartingale σ W t ω|) '' Set.Icc 0 1) :=
    (isCompact_Icc.image (continuous_abs.comp hω)).bddAbove
  have hsup_le : |exponentialMartingale σ W s ω| ≤
      sSup ((fun t : ℝ≥0 ↦ |exponentialMartingale σ W t ω|) '' Set.Icc 0 1) :=
    le_csSup hbdd_set ⟨s, hs, rfl⟩
  calc |x₀| * Real.exp (u * (s : ℝ)) * |exponentialMartingale σ W s ω|
      ≤ (|x₀| * Real.exp |u|) * |exponentialMartingale σ W s ω| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg x₀)) (abs_nonneg _)
    _ ≤ C * sSup ((fun t : ℝ≥0 ↦ |exponentialMartingale σ W t ω|) '' Set.Icc 0 1) :=
        mul_le_mul_of_nonneg_left hsup_le (by positivity)

private noncomputable def gbmCurve {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (x₀ u σ : ℝ) :
    L2ContinuousAdapted ℱ P 0 1 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let S : ℝ≥0 → Ω → ℝ := TauCeti.Probability.geometricBrownianMotion x₀ u σ W
  have hS_lp : ∀ t : ℝ≥0, MemLp (S t) 2 P := fun t ↦
    hW.toIsPreBrownianReal.memLp_geometricBrownianMotion x₀ u σ t (by norm_num)
  let curveFun : Set.Icc (0 : ℝ≥0) 1 → Lp ℝ 2 P := fun t ↦ (hS_lp t.1).toLp (S t.1)
  have hcont : Continuous curveFun := by
    rw [continuous_iff_seqContinuous]; intro t t₀ ht
    obtain ⟨M, hM_lp, hM_ae⟩ := memLp_sSup_abs_geometricBrownianMotion hW hc x₀ u σ
    have hdom_int : Integrable (fun ω ↦ (2 * M ω) ^ 2) P := (hM_lp.const_mul 2).integrable_sq
    have hdiff_lim : Tendsto (fun n ↦ ∫ ω, (S (t n).1 ω - S t₀.1 ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have hmeas_n : ∀ n, AEStronglyMeasurable (fun ω ↦ (S (t n).1 ω - S t₀.1 ω) ^ 2) P :=
        fun n ↦ ((hS_lp (t n).1).sub (hS_lp t₀.1)).integrable_sq.aestronglyMeasurable
      have hbound_n : ∀ n, ∀ᵐ ω ∂P, ‖(S (t n).1 ω - S t₀.1 ω) ^ 2‖ ≤ (2 * M ω) ^ 2 := by
        intro n; filter_upwards [hM_ae] with ω hMω
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        have habs : |S (t n).1 ω - S t₀.1 ω| ≤ 2 * M ω := by
          have h1 := hMω (t n).1 (t n).2; have h2 := hMω t₀.1 t₀.2
          have htri := abs_sub (S (t n).1 ω) (S t₀.1 ω); linarith
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (S (t n).1 ω - S t₀.1 ω) ^ 2) atTop (𝓝 0) := by
        filter_upwards [hc] with ω hω
        have hS_cont : Continuous (fun s : ℝ≥0 ↦ S s ω) := by
          have heq : (fun s : ℝ≥0 ↦ S s ω) =
              fun s : ℝ≥0 ↦ x₀ * Real.exp ((u - σ ^ 2 / 2) * (s : ℝ) + σ * W s ω) :=
            funext fun s ↦ TauCeti.Probability.geometricBrownianMotion_def x₀ u σ W s ω
          rw [heq]; fun_prop
        have ht_nn : Tendsto (fun n ↦ (t n).1) atTop (𝓝 t₀.1) :=
          continuous_subtype_val.continuousAt.tendsto.comp ht
        have h1 : Tendsto (fun n ↦ S (t n).1 ω - S t₀.1 ω) atTop (𝓝 0) := by
          simpa using (hS_cont.continuousAt.tendsto.comp ht_nn).sub_const (S t₀.1 ω)
        simpa using h1.pow 2
      simpa using tendsto_integral_of_dominated_convergence (fun ω ↦ (2 * M ω) ^ 2)
        hmeas_n hdom_int hbound_n hlim_ae
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_lim : Tendsto (fun n ↦ ‖curveFun (t n) - curveFun t₀‖ ^ 2) atTop (𝓝 0) :=
      hdiff_lim.congr fun n ↦
        norm_lp_sub_sq_eq (hS_lp (t n).1).coeFn_toLp.symm (hS_lp t₀.1).coeFn_toLp.symm
    have hsqrt : Tendsto (fun n ↦ √(‖curveFun (t n) - curveFun t₀‖ ^ 2)) atTop (𝓝 √0) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨⟨curveFun, hcont⟩, fun t ↦
    ⟨S t.1, (hW.adapted.stronglyAdapted_geometricBrownianMotion x₀ u σ) t.1,
      (hS_lp t.1).coeFn_toLp⟩⟩

private lemma gbm_isItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (x₀ u σ : ℝ) :
    IsItoProcess ℱ W P (TauCeti.Probability.geometricBrownianMotion x₀ u σ W)
      (fun t ω ↦ u * TauCeti.Probability.geometricBrownianMotion x₀ u σ W t ω)
      (fun t ω ↦ σ * TauCeti.Probability.geometricBrownianMotion x₀ u σ W t ω) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ (u - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω
  have hY_pred : IsStronglyPredictable ℱ Y :=
    (((continuous_const.mul NNReal.continuous_coe).measurable.comp
      ℱ.measurable_fst_predictable).stronglyMeasurable).add (hWp.const_mul σ)
  have hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) := by
    filter_upwards [hc] with ω hω; unfold Y; fun_prop
  have hY_ito : IsItoProcess ℱ W P Y (fun _ _ ↦ u - σ ^ 2 / 2) (fun _ _ ↦ σ) := by
    refine ⟨hW, hc, hY_pred, hY_cont, stronglyMeasurable_const,
      .of_forall fun _ _ ↦ integrableOn_const (hs := by simp [nnvolume_Ioc]),
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    filter_upwards [hW.eval_zero_ae_eq_zero,
      hW.localItoIntegral_const_indist hc (stronglyMeasurable_const (b := σ))] with ω hW0 hloc t
    have hloc_t := hloc t
    simp only [Y, NNReal.coe_zero, mul_zero, hW0, zero_add, setIntegral_const, smul_eq_mul,
      Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal] at hloc_t ⊢
    rw [hloc_t]; ring
  let F : ℝ → ℝ := fun y ↦ x₀ * Real.exp y
  have hF : ContDiff ℝ 2 F := contDiff_const.mul Real.contDiff_exp
  have hdF : deriv F = F := by ext y; simp [F]
  have hd2F : deriv (deriv F) = F := by rw [hdF, hdF]
  have hcomp := hY_ito.comp_contDiff hF
  have hFY : (fun t ω ↦ F (Y t ω)) = TauCeti.Probability.geometricBrownianMotion x₀ u σ W := by
    ext t ω; rw [TauCeti.Probability.geometricBrownianMotion_def]
  have hμ_eq : (fun t ω ↦ deriv F (Y t ω) * (u - σ ^ 2 / 2) +
      (1 / 2) * deriv (deriv F) (Y t ω) * σ ^ 2) =
      fun t ω ↦ u * TauCeti.Probability.geometricBrownianMotion x₀ u σ W t ω := by
    ext t ω
    rw [hd2F, hdF, TauCeti.Probability.geometricBrownianMotion_def]
    dsimp only [F, Y]; ring
  have hσ_eq : (fun t ω ↦ deriv F (Y t ω) * σ) =
      fun t ω ↦ σ * TauCeti.Probability.geometricBrownianMotion x₀ u σ W t ω := by
    ext t ω; rw [hdF, TauCeti.Probability.geometricBrownianMotion_def]; dsimp only [F, Y]; ring
  rwa [hFY, hμ_eq, hσ_eq] at hcomp

/-- **Black–Scholes geometric Brownian motion SDE**: for any initial value `x₀ : ℝ` and constants
`u, σ : ℝ`, the canonical geometric Brownian motion
`TauCeti.Probability.geometricBrownianMotion x₀ u σ W` induces a curve
`X_gbm : L2ContinuousAdapted ℱ P 0 1`, satisfies `IsSDESolution` for the inhomogeneous GBM SDE
`X_t = x₀ + ∫_0^t u X_s ds + ∫_0^t σ X_s dW(s)` on `[0, 1]`, and is the unique `IsSDESolution` in
`L2ContinuousAdapted ℱ P 0 1`. -/
theorem geometricBrownianMotion_isSDESolution_unique {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (x₀ u σ : ℝ) :
    ∃ X_gbm : L2ContinuousAdapted ℱ P 0 1,
      (∀ t : Set.Icc (0 : ℝ≥0) 1,
        (X_gbm t : Ω → ℝ) =ᵐ[P] TauCeti.Probability.geometricBrownianMotion x₀ u σ W t.1) ∧
      IsSDESolution hW 0 1 ((memLp_const x₀).toLp (fun _ ↦ x₀))
        (fun _ _ x ↦ u * x) (fun _ _ x ↦ σ * x) X_gbm ∧
      ∀ X : L2ContinuousAdapted ℱ P 0 1,
        IsSDESolution hW 0 1 ((memLp_const x₀).toLp (fun _ ↦ x₀))
          (fun _ _ x ↦ u * x) (fun _ _ x ↦ σ * x) X → X = X_gbm := by
  let S : ℝ≥0 → Ω → ℝ := TauCeti.Probability.geometricBrownianMotion x₀ u σ W
  let X_gbm : L2ContinuousAdapted ℱ P 0 1 := gbmCurve hW hc x₀ u σ
  let h₀ : Lp ℝ 2 P := (memLp_const x₀).toLp (fun _ ↦ x₀)
  have hX_ae : ∀ t : Set.Icc (0 : ℝ≥0) 1, (X_gbm t : Ω → ℝ) =ᵐ[P] S t.1 := fun t ↦
    (hW.toIsPreBrownianReal.memLp_geometricBrownianMotion x₀ u σ t.1 (by norm_num)).coeFn_toLp
  have hS_ito := gbm_isItoProcess hW hc hWp x₀ u σ
  obtain ⟨M, hM_lp, hM_ae⟩ := memLp_sSup_abs_geometricBrownianMotion hW hc x₀ u σ
  have hS_mem : MemLp (Function.uncurry S) 2 (prodIntervalMeasure P 0 1) := by
    have hsm : AEStronglyMeasurable (Function.uncurry S) (prodIntervalMeasure P 0 1) :=
      (hS_ito.isStronglyPredictable_X.mono ℱ.predictable_le_prod).aestronglyMeasurable
    let M' : Ω → ℝ := hM_lp.aestronglyMeasurable.mk M
    have hM'_meas : Measurable M' := hM_lp.aestronglyMeasurable.measurable_mk
    have hM'_ae : M =ᵐ[P] M' := hM_lp.aestronglyMeasurable.ae_eq_mk
    have hdom_prod : MemLp (fun p : ℝ≥0 × Ω ↦ M' p.2) 2 (prodIntervalMeasure P 0 1) :=
      (hM_lp.ae_eq hM'_ae).comp_snd (timeIntervalMeasure 0 1)
    refine hdom_prod.mono hsm ?_
    have hset : MeasurableSet {p : ℝ≥0 × Ω | ‖Function.uncurry S p‖ ≤ ‖M' p.2‖} :=
      measurableSet_le ((hS_ito.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable.norm)
        (hM'_meas.comp measurable_snd).norm
    rw [prodIntervalMeasure_def, Measure.ae_prod_iff_ae_ae hset,
      timeIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun s hs ↦ ?_
    filter_upwards [hM_ae, hM'_ae] with ω hMω hM'
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← hM',
      abs_of_nonneg ((abs_nonneg _).trans (hMω s ⟨hs.1.le, hs.2⟩))]
    exact hMω s ⟨hs.1.le, hs.2⟩
  have hσS_bi : TauCeti.BrownianIntegrable ℱ P (truncateIoc 0 1 (fun s ω ↦ σ * S s ω)) :=
    brownianIntegrable_truncateIoc
      (hS_ito.isStronglyPredictable_X.const_mul σ) (hS_mem.const_mul σ)
  have hsol : IsSDESolution hW 0 1 h₀ (fun _ _ x ↦ u * x) (fun _ _ x ↦ σ * x) X_gbm := by
    rw [isSDESolution_iff]
    refine ⟨S, hS_ito.isStronglyPredictable_X, fun t _ ↦ hX_ae t,
      hS_mem.const_mul u, hS_mem.const_mul σ, fun t ↦ ?_⟩
    have hloc_eq := hW.localItoIntegral_eq_itoIntegral_on_event_ae hc
      hS_ito.locallyBrownianIntegrable_diff hσS_bi t.1
    filter_upwards [hX_ae t, (memLp_const x₀).coeFn_toLp,
      hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x₀ u σ,
      hS_ito.eq_indist, hloc_eq] with ω hXt hh0 hS0 hS_eq hloc
    have hS_t := hS_eq t.1
    have hagree : ∀ s ∈ Set.Ioc 0 t.1, σ * S s ω = truncateIoc 0 1 (fun r ω' ↦ σ * S r ω') s ω :=
      fun s hs ↦ (truncateIoc_of_mem ⟨hs.1, hs.2.trans t.2.2⟩ (fun r ω' ↦ σ * S r ω') ω).symm
    have hdri : driftIntegralOn 0 (fun s ω' ↦ u * S s ω') t.1 ω =
        ∫ s in Set.Ioc 0 t.1, u * S s ω ∂nnvolume := by
      rw [driftIntegralOn_def, timeIntervalMeasure_def, ← nnvolume_def]
    rw [hXt]
    change TauCeti.Probability.geometricBrownianMotion x₀ u σ W t.1 ω =
      ((memLp_const x₀).toLp (fun _ ↦ x₀) : Ω → ℝ) ω +
        itoIntegralOn hW 0 1 (fun s ω' ↦ σ * S s ω') t.1 ω +
        driftIntegralOn 0 (fun s ω' ↦ u * S s ω') t.1 ω
    rw [hS_t, hS0, hh0, itoIntegralOn_def, ← hloc hagree, hdri]; dsimp only [S]; ring
  refine ⟨X_gbm, hX_ae, hsol, fun X hX ↦ ?_⟩
  let c : ℝ := max |u| |σ|
  have hc0 : 0 ≤ c := le_trans (abs_nonneg u) (le_max_left _ _)
  have hf_unc : Measurable (Function.uncurry fun (_ : ℝ≥0) (x : ℝ) ↦ u * x) :=
    measurable_const.mul measurable_snd
  have hσ_unc : Measurable (Function.uncurry fun (_ : ℝ≥0) (x : ℝ) ↦ σ * x) :=
    measurable_const.mul measurable_snd
  refine unique_isSDESolution_of_lip hW hc zero_le_one h₀
    ⟨fun _ ↦ x₀, stronglyMeasurable_const, (memLp_const x₀).coeFn_toLp⟩
    (measurable_predictable_of_borel ℱ hf_unc) (by simp)
    (measurable_predictable_of_borel ℱ hσ_unc) (by simp) hc0 ?_ ?_ hX hsol
  · intro _ _ _ x y; rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · intro _ _ _ x y; rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

end LinearAndGbmExamples

end Papers.arxiv_1211_1249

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

public import Papers.arxiv_1211_1249.FixedPointAndFredholm
public import Papers.arxiv_1211_1249.SdeOperators
public import Papers.arxiv_1211_1249.StochasticEmbeddings

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Banach Contraction Uniqueness and Weighted Picard Theorem for SDEs

This module formalizes Section 4 (Theorem 1.6) of Xuemei Chen, Yingying Qi, and Chunyan Yang,
*New Existence Theorems about the Solutions of Some Stochastic Integral Equations*
(`arXiv:1211.1249`), together with the unconditional global Picard existence and uniqueness
theorem obtained via an exponentially weighted Bielecki norm:
1. `theorem_1_6_ball_invariance_counterexample`: counterexample showing that unamended
   Theorem 1.6 in `arXiv:1211.1249` fails without a ball-invariance hypothesis on `sdeBall`.
2. `theorem_1_6_banach_ball`: repaired ball-constrained Banach contraction theorem on
   `sdeBall ℱ P a b r` under smallness `2 * c ^ 2 * (1 + (b - a)) * (b - a) < 1` and ball
   invariance `‖A 0‖ + k * r ≤ r`.
3. `theorem_1_6_banach_global`: global Banach contraction theorem on `L2ContinuousAdapted ℱ P a b`
   under the same small-interval Lipschitz condition without radius or ball-invariance assumptions.
4. `picard_sde_global_unique`: unconditional global Picard existence and uniqueness on
   `L2ContinuousAdapted ℱ P a b` for arbitrary `a ≤ b` and arbitrary Lipschitz bound `c ≥ 0`,
   removing the small-interval restriction `2 * c ^ 2 * (1 + (b - a)) * (b - a) < 1`.

## Main declarations

* `Papers.arxiv_1211_1249.theorem_1_6_ball_invariance_counterexample`
* `Papers.arxiv_1211_1249.theorem_1_6_banach_ball`
* `Papers.arxiv_1211_1249.theorem_1_6_banach_global`
* `Papers.arxiv_1211_1249.picard_sde_global_unique`

## Source correspondence

* `main.tex`: Section 1, Theorem 1.6, and Section 4 (Proof of
  Theorem 1.6), extended by the equivalent exponential-weight Picard contraction argument.

## Formalization Notes

* In `arXiv:1211.1249` (Section 1, Theorem 1.6, and Section 4), the authors restrict the integral
  operator `A = sdeOperator` to the closed ball `M = {X | ‖X‖ ≤ r}` and prove only that `A` is
  `k`-contractive (`‖A X - A Y‖ ≤ k ‖X - Y‖` with `k² = 2 c² (1 + b - a)(b - a) < 1`), omitting
  the ball-invariance condition `A(M) ⊆ M` required by Banach's fixed point theorem on `M`. Even
  when `f = 0`, `σ = 0`, `k₁ = k₂ = c = 0` (`k = 0 < 1`), taking deterministic `h₀ = 2` on
  `[0, 1/4]` with `r = 1` violates `A(M) ⊆ M` and admits no solution in `sdeBall ℱ P 0 (1/4) 1`
  (`theorem_1_6_ball_invariance_counterexample`). Adding `‖A 0‖ + k * r ≤ r` yields
  `theorem_1_6_banach_ball`, while working on all of `L2ContinuousAdapted ℱ P a b` removes both
  `r` and ball-invariance (`theorem_1_6_banach_global`).
* Section 4 and Section 5 of `arXiv:1211.1249` also treat `2 c² (1 + b - a)(b - a) < 1` as an
  essential limitation of Banach's fixed point theorem. Equipping `L2ContinuousAdapted ℱ P a b`
  with the equivalent exponentially weighted norm `sup_{t ∈ [a, b]} exp(-(α / 2)(t - a)) ‖X t‖`
  for `α = 4 c² (1 + b - a) + 1` makes `sdeOperator` a strict `(1 / √2)`-contraction on the
  entire space for arbitrary `a ≤ b` and `c ≥ 0` (`picard_sde_global_unique`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1211_1249

/-! ### Counterexample to unamended ball-constrained Theorem 1.6 -/

section Counterexample

/-- Counterexample showing that unamended Theorem 1.6 in `arXiv:1211.1249` fails without a
ball-invariance hypothesis: for `a = 0`, `b = 1 / 4`, `r = 1`, `f = 0`, `σ = 0`, `k₁ = k₂ = c = 0`,
and deterministic initial value `h₀ = 2`, all hypotheses of Theorem 1.6 hold with
`2 * c ^ 2 * (1 + (b - a)) * (b - a) = 0 < 1`, yet no `X ∈ sdeBall ℱ P 0 (1 / 4) 1` solves
Equation (4). -/
theorem theorem_1_6_ball_invariance_counterexample {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    ∃ (a b : ℝ≥0) (r : ℝ) (h₀ : Lp ℝ 2 P)
      (f σ : ℝ≥0 → Ω → ℝ → ℝ) (k₁ k₂ c : ℝ),
      a = 0 ∧ b = 1 / 4 ∧ r = 1 ∧ f = 0 ∧ σ = 0 ∧ k₁ = 0 ∧ k₂ = 0 ∧ c = 0 ∧
      ‖h₀‖ = 2 ∧
      (∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g) ∧
      Measurable[ℱ.predictable.prod inferInstance]
        (fun q : (ℝ≥0 × Ω) × ℝ ↦ f q.1.1 q.1.2 q.2) ∧
      Measurable[ℱ.predictable.prod inferInstance]
        (fun q : (ℝ≥0 × Ω) × ℝ ↦ σ q.1.1 q.1.2 q.2) ∧
      0 ≤ k₁ ∧ 0 ≤ k₂ ∧ k₁ ≤ c ∧ k₂ ≤ c ∧
      (∀ s ∈ Set.Ioc a b, ∀ ω x y, |f s ω x - f s ω y| ≤ k₁ * |x - y|) ∧
      (∀ s ∈ Set.Ioc a b, ∀ ω x y, |σ s ω x - σ s ω y| ≤ k₂ * |x - y|) ∧
      0 ≤ 2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ)) ∧
      2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ)) < 1 ∧
      ¬ ∃ X ∈ sdeBall ℱ P a b r, IsSDESolution hW a b h₀ f σ X := by
  have hP : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let h₀ : Lp ℝ 2 P := (memLp_const (2 : ℝ)).toLp (fun _ : Ω ↦ (2 : ℝ))
  have hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ 0] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g :=
    ⟨fun _ : Ω ↦ 2, stronglyMeasurable_const, (memLp_const (2 : ℝ)).coeFn_toLp⟩
  have hh₀_norm : ‖h₀‖ = 2 := by
    have hsq : ‖h₀‖ ^ 2 = 2 ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq h₀]
      have hae : (fun ω ↦ ‖(h₀ : Lp ℝ 2 P) ω‖ ^ 2) =ᵐ[P] fun _ : Ω ↦ (2 : ℝ) ^ 2 := by
        filter_upwards [(memLp_const (2 : ℝ)).coeFn_toLp] with ω hω
        rw [hω]; norm_num
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, Measure.real_def,
        measure_univ, ENNReal.toReal_one, one_mul]
    nlinarith [norm_nonneg h₀]
  have hz_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ (0 : ℝ≥0 → Ω → ℝ → ℝ) q.1.1 q.1.2 q.2) := by
    let _ : MeasurableSpace ((ℝ≥0 × Ω) × ℝ) := ℱ.predictable.prod inferInstance
    exact measurable_zero
  refine ⟨0, 1 / 4, 1, h₀, 0, 0, 0, 0, 0,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hh₀_norm, hh₀,
    hz_meas, hz_meas,
    le_rfl, le_rfl, le_rfl, le_rfl,
    fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp,
    by norm_num, by norm_num, ?_⟩
  rintro ⟨X, hXball, hsol⟩
  have hXnorm : ‖X‖ ≤ 1 := mem_sdeBall_iff.mp hXball
  have hab : (0 : ℝ≥0) ≤ 1 / 4 := by norm_num
  have hfix : Function.IsFixedPt
      (sdeOperator hW hc 0 (1 / 4) h₀ hh₀ 0 hz_meas 0 hz_meas) X :=
    isFixedPt_of_isSDESolution hW hc hab hz_meas hz_meas hsol
  have hnem0 : ∀ Y : L2Adapted ℱ P 0 (1 / 4),
      nemytskiiL2 (0 : ℝ≥0 → Ω → ℝ → ℝ) hz_meas Y = 0 := fun Y ↦ by
    rw [nemytskiiL2_eq_mkOfPredictable hz_meas Y MemLp.zero]
    exact Subtype.ext (Lp.ext (MemLp.zero.coeFn_toLp.trans
      (Lp.coeFn_zero ℝ 2 (prodIntervalMeasure P 0 (1 / 4))).symm))
  have hop_eq : sdeOperator hW hc 0 (1 / 4) h₀ hh₀ 0 hz_meas 0 hz_meas X =
      L2ContinuousAdapted.constCurve 0 (1 / 4) h₀ hh₀ := by
    simp only [sdeOperator_def, hnem0, map_zero, add_zero]
  have hXeq : X = L2ContinuousAdapted.constCurve 0 (1 / 4) h₀ hh₀ := hfix.symm.trans hop_eq
  let t₀ : Set.Icc (0 : ℝ≥0) (1 / 4) := ⟨0, left_mem_Icc.mpr hab⟩
  have hX0 : X t₀ = h₀ := congrArg (fun Y : L2ContinuousAdapted ℱ P 0 (1 / 4) ↦ Y t₀) hXeq
  have hle : ‖X t₀‖ ≤ 1 := (X.norm_apply_le t₀).trans hXnorm
  rw [hX0, hh₀_norm] at hle
  linarith

end Counterexample

/-! ### Repaired ball-constrained and global Theorem 1.6 -/

section BanachSmallInterval

private lemma isSDESolution_iff_isFixedPt_of_lipschitz {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a b : ℝ≥0} (hab : a ≤ b) {h₀ : Lp ℝ 2 P}
    {hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g}
    {f : ℝ≥0 → Ω → ℝ → ℝ}
    (hf_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ f q.1.1 q.1.2 q.2))
    (hf0 : MemLp (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 0) 2 (prodIntervalMeasure P a b))
    {σ : ℝ≥0 → Ω → ℝ → ℝ}
    (hσ_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ σ q.1.1 q.1.2 q.2))
    (hσ0 : MemLp (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 0) 2 (prodIntervalMeasure P a b))
    {k₁ k₂ : ℝ}
    (hf_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |f s ω x - f s ω y| ≤ k₁ * |x - y|)
    (hσ_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |σ s ω x - σ s ω y| ≤ k₂ * |x - y|)
    (X : L2ContinuousAdapted ℱ P a b) :
    IsSDESolution hW a b h₀ f σ X ↔
      Function.IsFixedPt (sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas) X :=
  ⟨fun hsol ↦ isFixedPt_of_isSDESolution hW hc hab hf_meas hσ_meas hsol, fun hfix ↦
    isSDESolution_of_isFixedPt hW hc hab hf_meas hσ_meas hfix
      (memLp_nemytskii_of_lipschitz hf_meas hf0 hf_lip
        (toL2Adapted X).isStronglyPredictable_rep (toL2Adapted X).memLp_rep)
      (memLp_nemytskii_of_lipschitz hσ_meas hσ0 hσ_lip
        (toL2Adapted X).isStronglyPredictable_rep (toL2Adapted X).memLp_rep)⟩

private lemma norm_sdeOperator_sub_lip_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    {k₁ k₂ c : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₁c : k₁ ≤ c) (hk₂c : k₂ ≤ c)
    (hf_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |f s ω x - f s ω y| ≤ k₁ * |x - y|)
    (hσ_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |σ s ω x - σ s ω y| ≤ k₂ * |x - y|)
    (X Y : L2ContinuousAdapted ℱ P a b) :
    ‖sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X -
        sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas Y‖ ≤
      Real.sqrt (2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ))) * ‖X - Y‖ := by
  have hc0 : 0 ≤ c := hk₁.trans hk₁c
  have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  have hsq := norm_sdeOperator_sub_sq_lip_le hW hc hab h₀ hh₀ hf_meas hf0 hσ_meas hσ0
    hk₁ hk₂ hk₁c hk₂c hf_lip hσ_lip X Y
  have hmul_nonneg : 0 ≤ 2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ)) := by
    positivity
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt hmul_nonneg]
  exact Real.sqrt_le_sqrt hsq

/-- **Repaired ball-constrained Theorem 1.6**: if `f, σ` are predictable, square-integrable at `0`,
and Lipschitz in the state variable with constants `k₁, k₂ ≤ c` satisfying
`2 * c ^ 2 * (1 + (b - a)) * (b - a) < 1`, and `sdeOperator` satisfies the ball-invariance bound
`‖A 0‖ + k * r ≤ r` on `sdeBall ℱ P a b r` (`0 ≤ r`), then Equation (4) has a unique solution in
`sdeBall ℱ P a b r`. -/
theorem theorem_1_6_banach_ball {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    {k₁ k₂ c r : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₁c : k₁ ≤ c) (hk₂c : k₂ ≤ c)
    (hf_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |f s ω x - f s ω y| ≤ k₁ * |x - y|)
    (hσ_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |σ s ω x - σ s ω y| ≤ k₂ * |x - y|)
    (hcontr : 2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ)) < 1)
    (hr : 0 ≤ r)
    (hinv : ‖sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas 0‖ +
      Real.sqrt (2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ))) * r ≤ r) :
    ∃! X, X ∈ sdeBall ℱ P a b r ∧ IsSDESolution hW a b h₀ f σ X := by
  have hc0 : 0 ≤ c := hk₁.trans hk₁c
  have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  have hk_lt : Real.sqrt (2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ))) < 1 := by
    calc Real.sqrt (2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ)))
        < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hcontr
      _ = 1 := Real.sqrt_one
  have hA_maps : Set.MapsTo (sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas)
      (sdeBall ℱ P a b r) (sdeBall ℱ P a b r) := fun X hX ↦ by
    rw [mem_sdeBall_iff] at hX ⊢
    have hsub := norm_sdeOperator_sub_lip_le hW hc hab h₀ hh₀ hf_meas hf0 hσ_meas hσ0
      hk₁ hk₂ hk₁c hk₂c hf_lip hσ_lip X 0
    rw [sub_zero] at hsub
    linarith [norm_sub_norm_le (sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X)
      (sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas 0),
      mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg
        (2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ))))]
  obtain ⟨X, ⟨hXball, hXfix⟩, hXuniq⟩ := banach_fixed_point
    (isClosed_sdeBall ℱ P a b r) (nonempty_sdeBall ℱ P a b hr) hA_maps
    (Real.sqrt_nonneg _) hk_lt fun u _ v _ ↦
      norm_sdeOperator_sub_lip_le hW hc hab h₀ hh₀ hf_meas hf0 hσ_meas hσ0
        hk₁ hk₂ hk₁c hk₂c hf_lip hσ_lip u v
  refine ⟨X, ⟨hXball, (isSDESolution_iff_isFixedPt_of_lipschitz hW hc hab
    hf_meas hf0 hσ_meas hσ0 hf_lip hσ_lip X).mpr hXfix⟩, ?_⟩
  rintro Y ⟨hYball, hYsol⟩
  exact hXuniq Y ⟨hYball, (isSDESolution_iff_isFixedPt_of_lipschitz hW hc hab
    hf_meas hf0 hσ_meas hσ0 hf_lip hσ_lip Y).mp hYsol⟩

/-- **Global Theorem 1.6**: under the small-interval Lipschitz contraction condition
`2 * c ^ 2 * (1 + (b - a)) * (b - a) < 1`, Equation (4) has a unique solution on the entire space
`L2ContinuousAdapted ℱ P a b` without any ball radius or ball-invariance hypothesis. -/
theorem theorem_1_6_banach_global {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    {k₁ k₂ c : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₁c : k₁ ≤ c) (hk₂c : k₂ ≤ c)
    (hf_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |f s ω x - f s ω y| ≤ k₁ * |x - y|)
    (hσ_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |σ s ω x - σ s ω y| ≤ k₂ * |x - y|)
    (hcontr : 2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ)) < 1) :
    ∃! X : L2ContinuousAdapted ℱ P a b, IsSDESolution hW a b h₀ f σ X := by
  have hc0 : 0 ≤ c := hk₁.trans hk₁c
  have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  have hk_lt : Real.sqrt (2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ))) < 1 := by
    calc Real.sqrt (2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ)))
        < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hcontr
      _ = 1 := Real.sqrt_one
  obtain ⟨X, ⟨-, hXfix⟩, hXuniq⟩ := banach_fixed_point isClosed_univ Set.univ_nonempty
    (Set.mapsTo_univ (sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas) Set.univ)
    (Real.sqrt_nonneg _) hk_lt fun u _ v _ ↦
      norm_sdeOperator_sub_lip_le hW hc hab h₀ hh₀ hf_meas hf0 hσ_meas hσ0
        hk₁ hk₂ hk₁c hk₂c hf_lip hσ_lip u v
  refine ⟨X, (isSDESolution_iff_isFixedPt_of_lipschitz hW hc hab
    hf_meas hf0 hσ_meas hσ0 hf_lip hσ_lip X).mpr hXfix, fun Y hYsol ↦ ?_⟩
  exact hXuniq Y ⟨Set.mem_univ Y, (isSDESolution_iff_isFixedPt_of_lipschitz hW hc hab
    hf_meas hf0 hσ_meas hσ0 hf_lip hσ_lip Y).mp hYsol⟩

end BanachSmallInterval

/-! ### Unconditional global Picard uniqueness via exponential weight -/

section WeightedPicard

private structure WeightedL2Curve {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (α : ℝ) where
  toCurve : L2ContinuousAdapted ℱ P a b

private lemma WeightedL2Curve.toCurve_injective {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} {α : ℝ} :
    Function.Injective (WeightedL2Curve.toCurve :
      WeightedL2Curve ℱ P a b α → L2ContinuousAdapted ℱ P a b)
  | ⟨_⟩, ⟨_⟩, rfl => rfl

private noncomputable instance instZeroWeightedL2Curve {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (α : ℝ) :
    Zero (WeightedL2Curve ℱ P a b α) := ⟨⟨0⟩⟩

private noncomputable instance instAddWeightedL2Curve {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (α : ℝ) :
    Add (WeightedL2Curve ℱ P a b α) := ⟨fun X Y ↦ ⟨X.toCurve + Y.toCurve⟩⟩

private noncomputable instance instNegWeightedL2Curve {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (α : ℝ) :
    Neg (WeightedL2Curve ℱ P a b α) := ⟨fun X ↦ ⟨-X.toCurve⟩⟩

private noncomputable instance instSubWeightedL2Curve {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (α : ℝ) :
    Sub (WeightedL2Curve ℱ P a b α) := ⟨fun X Y ↦ ⟨X.toCurve - Y.toCurve⟩⟩

private noncomputable instance instNSMulWeightedL2Curve {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (α : ℝ) :
    SMul ℕ (WeightedL2Curve ℱ P a b α) := ⟨fun n X ↦ ⟨n • X.toCurve⟩⟩

private noncomputable instance instZSMulWeightedL2Curve {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (α : ℝ) :
    SMul ℤ (WeightedL2Curve ℱ P a b α) := ⟨fun n X ↦ ⟨n • X.toCurve⟩⟩

private noncomputable instance instSMulRealWeightedL2Curve {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (α : ℝ) :
    SMul ℝ (WeightedL2Curve ℱ P a b α) := ⟨fun c X ↦ ⟨c • X.toCurve⟩⟩

private noncomputable instance instAddCommGroupWeightedL2Curve {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (α : ℝ) :
    AddCommGroup (WeightedL2Curve ℱ P a b α) :=
  Function.Injective.addCommGroup WeightedL2Curve.toCurve WeightedL2Curve.toCurve_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private noncomputable instance instModuleRealWeightedL2Curve {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (α : ℝ) :
    Module ℝ (WeightedL2Curve ℱ P a b α) :=
  Function.Injective.module ℝ ⟨⟨WeightedL2Curve.toCurve, rfl⟩, fun _ _ ↦ rfl⟩
    WeightedL2Curve.toCurve_injective fun _ _ ↦ rfl

private noncomputable def weightedEmbed {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} {α : ℝ} :
    WeightedL2Curve ℱ P a b α →ₗ[ℝ] C(Set.Icc a b, Lp ℝ 2 P) where
  toFun X :=
    ⟨fun t ↦ Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))) • X.toCurve t, by
      have hcont_exp : Continuous fun t : Set.Icc a b ↦
          Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))) :=
        Real.continuous_exp.comp
          (continuous_const.mul ((NNReal.continuous_coe.comp continuous_subtype_val).sub
            continuous_const))
      exact hcont_exp.smul X.toCurve.1.continuous⟩
  map_add' _ _ := ContinuousMap.ext fun _ ↦ smul_add _ _ _
  map_smul' c X := ContinuousMap.ext fun t ↦ by
    change Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))) • (c • X.toCurve t) =
      c • (Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))) • X.toCurve t)
    exact smul_comm _ _ _

private lemma weightedEmbed_injective {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} {α : ℝ} :
    Function.Injective (weightedEmbed (ℱ := ℱ) (P := P) (a := a) (b := b) (α := α)) := by
  intro X Y hXY
  apply WeightedL2Curve.toCurve_injective
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  have ht := congrArg (fun f : C(Set.Icc a b, Lp ℝ 2 P) ↦ f t) hXY
  exact smul_right_injective (Lp ℝ 2 P)
    (Real.exp_ne_zero (-(α / 2) * ((t.1 : ℝ) - (a : ℝ)))) ht

private noncomputable instance instNormedAddCommGroupWeightedL2Curve {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (α : ℝ) :
    NormedAddCommGroup (WeightedL2Curve ℱ P a b α) :=
  NormedAddCommGroup.induced (WeightedL2Curve ℱ P a b α) C(Set.Icc a b, Lp ℝ 2 P)
    weightedEmbed weightedEmbed_injective

private noncomputable instance instNormedSpaceWeightedL2Curve {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (α : ℝ) :
    NormedSpace ℝ (WeightedL2Curve ℱ P a b α) :=
  NormedSpace.induced ℝ (WeightedL2Curve ℱ P a b α) C(Set.Icc a b, Lp ℝ 2 P) weightedEmbed

private lemma weighted_norm_apply_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} {α : ℝ}
    (X : WeightedL2Curve ℱ P a b α) (t : Set.Icc a b) :
    Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))) * ‖X.toCurve t‖ ≤ ‖X‖ := by
  calc Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))) * ‖X.toCurve t‖
      = ‖Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))) • X.toCurve t‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ ‖weightedEmbed X‖ := ContinuousMap.norm_coe_le_norm (weightedEmbed X) t
    _ = ‖X‖ := rfl

private lemma weighted_norm_le_of_forall {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0} {α : ℝ}
    {X : WeightedL2Curve ℱ P a b α} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : Set.Icc a b, Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))) * ‖X.toCurve t‖ ≤ C) :
    ‖X‖ ≤ C := by
  refine (ContinuousMap.norm_le (weightedEmbed X) hC).mpr fun t ↦ ?_
  calc ‖(weightedEmbed X) t‖
      = Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))) * ‖X.toCurve t‖ := by
        change ‖Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))) • X.toCurve t‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ C := h t

private noncomputable def weightedIsometryEquiv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (α : ℝ) :
    WeightedL2Curve ℱ P a b α ≃ᵢ L2ContinuousAdapted ℱ P a b where
  toFun X := ⟨weightedEmbed X, fun t ↦ by
    obtain ⟨g, hgm, hgae⟩ := X.toCurve.2 t
    refine ⟨fun ω ↦ Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))) * g ω, hgm.const_mul _, ?_⟩
    filter_upwards [hgae, Lp.coeFn_smul (Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))))
      (X.toCurve t)] with ω h1 h2
    change (Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))) • X.toCurve t : Lp ℝ 2 P) ω = _
    rw [h2, Pi.smul_apply, smul_eq_mul, h1]⟩
  invFun Y := ⟨⟨⟨fun t ↦ Real.exp ((α / 2) * ((t.1 : ℝ) - (a : ℝ))) • Y t, by
    have hcont_exp : Continuous fun t : Set.Icc a b ↦
        Real.exp ((α / 2) * ((t.1 : ℝ) - (a : ℝ))) :=
      Real.continuous_exp.comp
        (continuous_const.mul ((NNReal.continuous_coe.comp continuous_subtype_val).sub
          continuous_const))
    exact hcont_exp.smul Y.1.continuous⟩, fun t ↦ by
    obtain ⟨g, hgm, hgae⟩ := Y.2 t
    refine ⟨fun ω ↦ Real.exp ((α / 2) * ((t.1 : ℝ) - (a : ℝ))) * g ω, hgm.const_mul _, ?_⟩
    filter_upwards [hgae, Lp.coeFn_smul (Real.exp ((α / 2) * ((t.1 : ℝ) - (a : ℝ))))
      (Y t)] with ω h1 h2
    change (Real.exp ((α / 2) * ((t.1 : ℝ) - (a : ℝ))) • Y t : Lp ℝ 2 P) ω = _
    rw [h2, Pi.smul_apply, smul_eq_mul, h1]⟩⟩
  left_inv X := by
    apply WeightedL2Curve.toCurve_injective
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change Real.exp ((α / 2) * ((t.1 : ℝ) - (a : ℝ))) •
      (Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))) • X.toCurve t) = X.toCurve t
    rw [smul_smul, ← Real.exp_add]
    have harg : (α / 2) * ((t.1 : ℝ) - (a : ℝ)) + -(α / 2) * ((t.1 : ℝ) - (a : ℝ)) = 0 := by ring
    rw [harg, Real.exp_zero, one_smul]
  right_inv Y := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))) •
      (Real.exp ((α / 2) * ((t.1 : ℝ) - (a : ℝ))) • Y t) = Y t
    rw [smul_smul, ← Real.exp_add]
    have harg : -(α / 2) * ((t.1 : ℝ) - (a : ℝ)) + (α / 2) * ((t.1 : ℝ) - (a : ℝ)) = 0 := by ring
    rw [harg, Real.exp_zero, one_smul]
  isometry_toFun := by
    let f : WeightedL2Curve ℱ P a b α →+ L2ContinuousAdapted ℱ P a b :=
      { toFun := fun X ↦ ⟨weightedEmbed X, fun t ↦ by
          obtain ⟨g, hgm, hgae⟩ := X.toCurve.2 t
          refine ⟨fun ω ↦ Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))) * g ω, hgm.const_mul _, ?_⟩
          filter_upwards [hgae, Lp.coeFn_smul (Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))))
            (X.toCurve t)] with ω h1 h2
          change (Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))) • X.toCurve t : Lp ℝ 2 P) ω = _
          rw [h2, Pi.smul_apply, smul_eq_mul, h1]⟩
        map_zero' := Subtype.ext (weightedEmbed.map_zero)
        map_add' := fun X Y ↦ Subtype.ext (weightedEmbed.map_add X Y) }
    exact AddMonoidHomClass.isometry_of_norm f fun _ ↦ rfl

private instance instCompleteSpaceWeightedL2Curve {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a b : ℝ≥0) (α : ℝ) :
    CompleteSpace (WeightedL2Curve ℱ P a b α) :=
  (weightedIsometryEquiv ℱ P a b α).completeSpace

private lemma integral_exp_timeIntervalMeasure_le {a b : ℝ≥0} (hab : a ≤ b) (t : Set.Icc a b)
    {α : ℝ} (hα : 0 < α) :
    (∫ s : ℝ≥0, Real.exp (α * (((Set.projIcc a b hab s : Set.Icc a b).1 : ℝ) - (a : ℝ)))
      ∂(timeIntervalMeasure a t.1)) ≤ (Real.exp (α * ((t.1 : ℝ) - (a : ℝ))) - 1) / α := by
  let emb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hmeas_eq : timeIntervalMeasure a t.1 =
      (volume.restrict (Set.Ioc (a : ℝ) (t.1 : ℝ))).comap ((↑) : ℝ≥0 → ℝ) := by
    rw [timeIntervalMeasure_def, emb.comap_restrict]
    congr 1
  have hae_proj : ∀ᵐ s ∂(timeIntervalMeasure a t.1),
      Real.exp (α * (((Set.projIcc a b hab s : Set.Icc a b).1 : ℝ) - (a : ℝ))) =
        Real.exp (α * ((s : ℝ) - (a : ℝ))) := by
    rw [timeIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [Set.projIcc_of_mem hab ⟨hs.1.le, hs.2.trans t.2.2⟩]
  have hsub : Set.Ioc (a : ℝ) (t.1 : ℝ) ⊆ Set.range ((↑) : ℝ≥0 → ℝ) :=
    fun x hx ↦ ⟨⟨x, (NNReal.coe_nonneg a).trans hx.1.le⟩, rfl⟩
  have hrange : (volume.restrict (Set.Ioc (a : ℝ) (t.1 : ℝ))).restrict (Set.range ((↑) : ℝ≥0 → ℝ)) =
      volume.restrict (Set.Ioc (a : ℝ) (t.1 : ℝ)) := by
    rw [Measure.restrict_restrict emb.measurableSet_range, Set.inter_eq_right.mpr hsub]
  rw [integral_congr_ae hae_proj, hmeas_eq,
    ← emb.integral_map (fun x : ℝ ↦ Real.exp (α * (x - (a : ℝ)))), emb.map_comap, hrange,
    ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr t.2.1)]
  let F : ℝ → ℝ := fun x ↦ Real.exp (α * (x - (a : ℝ))) / α
  have hderiv : ∀ x ∈ Set.uIcc (a : ℝ) (t.1 : ℝ),
      HasDerivAt F (Real.exp (α * (x - (a : ℝ)))) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ α * (y - (a : ℝ))) α x := by
      simpa using ((hasDerivAt_id x).sub_const (a : ℝ)).const_mul α
    have h2 := ((Real.hasDerivAt_exp (α * (x - (a : ℝ)))).comp x h1).div_const α
    have hval : Real.exp (α * (x - (a : ℝ))) * α / α = Real.exp (α * (x - (a : ℝ))) :=
      mul_div_cancel_right₀ _ hα.ne'
    simpa [F, hval] using h2
  have hcont_exp : Continuous fun x : ℝ ↦ Real.exp (α * (x - (a : ℝ))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_exp.intervalIntegrable _ _)]
  dsimp [F]
  rw [sub_self, mul_zero, Real.exp_zero, sub_div]

private lemma weighted_sdeOperator_contraction {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    {k₁ k₂ c α : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₁c : k₁ ≤ c) (hk₂c : k₂ ≤ c)
    (hα_ge : 4 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) + 1 ≤ α)
    (hf_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |f s ω x - f s ω y| ≤ k₁ * |x - y|)
    (hσ_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |σ s ω x - σ s ω y| ≤ k₂ * |x - y|)
    (X Y : WeightedL2Curve ℱ P a b α) :
    ‖(⟨sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X.toCurve⟩ : WeightedL2Curve ℱ P a b α) -
      ⟨sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas Y.toCurve⟩‖ ≤
      Real.sqrt (1 / 2) * ‖X - Y‖ := by
  have hP := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc0 : 0 ≤ c := hk₁.trans hk₁c
  have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  have hα : 0 < α := by linarith [show 0 ≤ 4 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) by positivity]
  let w : ℝ≥0 → ℝ := fun s ↦
    Real.exp (α * (((Set.projIcc a b hab s : Set.Icc a b).1 : ℝ) - (a : ℝ)))
  have hw_meas : Measurable w :=
    Real.continuous_exp.measurable.comp (measurable_const.mul
      (((NNReal.continuous_coe.comp continuous_subtype_val).comp continuous_projIcc).measurable.sub
        measurable_const))
  have hw_bdd : ∀ s, w s ≤ Real.exp (α * ((b : ℝ) - (a : ℝ))) := fun s ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (NNReal.coe_le_coe.mpr (Set.projIcc a b hab s).2.2) (a : ℝ)) hα.le)
  let Z : L2ContinuousAdapted ℱ P a b := X.toCurve - Y.toCurve
  refine weighted_norm_le_of_forall (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) fun t ↦ ?_
  have hae_sub : (fun p : ℝ≥0 × Ω ↦
      ((toL2Adapted X.toCurve).rep p.1 p.2 - (toL2Adapted Y.toCurve).rep p.1 p.2) ^ 2) =ᵐ[
      prodIntervalMeasure P a t.1]
      fun p : ℝ≥0 × Ω ↦ ((toL2Adapted Z).rep p.1 p.2) ^ 2 := by
    refine ae_mono (prodIntervalMeasure_mono_right P t.2.2) ?_
    have hlin : (toL2Adapted Z : Lp ℝ 2 (prodIntervalMeasure P a b)) =
        (toL2Adapted X.toCurve : Lp ℝ 2 (prodIntervalMeasure P a b)) -
          (toL2Adapted Y.toCurve : Lp ℝ 2 (prodIntervalMeasure P a b)) :=
      congrArg Subtype.val (map_sub toL2Adapted X.toCurve Y.toCurve)
    filter_upwards [(toL2Adapted Z).ae_eq_rep,
      Lp.coeFn_sub (toL2Adapted X.toCurve : Lp ℝ 2 (prodIntervalMeasure P a b))
        (toL2Adapted Y.toCurve : Lp ℝ 2 (prodIntervalMeasure P a b)),
      (toL2Adapted X.toCurve).ae_eq_rep, (toL2Adapted Y.toCurve).ae_eq_rep] with p h1 hsub hx hy
    have h1' : (toL2Adapted Z).rep p.1 p.2 =
        ((toL2Adapted Z : Lp ℝ 2 (prodIntervalMeasure P a b))) p := h1
    change ((toL2Adapted X.toCurve).rep p.1 p.2 - (toL2Adapted Y.toCurve).rep p.1 p.2) ^ 2 =
      ((toL2Adapted Z).rep p.1 p.2) ^ 2
    rw [h1', hlin, hsub, Pi.sub_apply, ← hx, ← hy]; rfl
  have hZ_eq_int : (∫ p : ℝ≥0 × Ω, ((toL2Adapted Z).rep p.1 p.2) ^ 2
      ∂(prodIntervalMeasure P a t.1)) =
      ∫ s : ℝ≥0, ‖Z (Set.projIcc a b hab s)‖ ^ 2 ∂(timeIntervalMeasure a t.1) := by
    simpa only [one_mul] using integral_mul_sq_toL2Adapted_eq hab Z (w := fun _ ↦ (1 : ℝ))
      measurable_const (M := 1) fun _ ↦ by norm_num
  have hslice_le : ∫ p : ℝ≥0 × Ω,
      ((toL2Adapted X.toCurve).rep p.1 p.2 - (toL2Adapted Y.toCurve).rep p.1 p.2) ^ 2
      ∂(prodIntervalMeasure P a t.1) ≤
      ((Real.exp (α * ((t.1 : ℝ) - (a : ℝ))) - 1) / α) * ‖X - Y‖ ^ 2 := by
    rw [integral_congr_ae hae_sub, hZ_eq_int]
    have hint_le : (∫ s : ℝ≥0, ‖Z (Set.projIcc a b hab s)‖ ^ 2 ∂(timeIntervalMeasure a t.1)) ≤
        ∫ s : ℝ≥0, w s * ‖X - Y‖ ^ 2 ∂(timeIntervalMeasure a t.1) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((integrable_const (Real.exp (α * ((b : ℝ) - (a : ℝ))) * ‖X - Y‖ ^ 2)).mono'
          ((hw_meas.mul_const (‖X - Y‖ ^ 2)).aestronglyMeasurable)
          (Eventually.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_right (hw_bdd s) (sq_nonneg _)))
        (Eventually.of_forall fun s ↦ ?_)
      let u := Set.projIcc a b hab s
      have hw_u : w s = Real.exp (α * ((u.1 : ℝ) - (a : ℝ))) := rfl
      have hexp_cancel :
          w s * Real.exp ((2 : ℕ) * (-(α / 2) * ((u.1 : ℝ) - (a : ℝ)))) = 1 := by
        rw [hw_u, ← Real.exp_add]
        have harg : α * ((u.1 : ℝ) - (a : ℝ)) +
            (2 : ℕ) * (-(α / 2) * ((u.1 : ℝ) - (a : ℝ))) = 0 := by push_cast; ring
        rw [harg, Real.exp_zero]
      have hsplit : ‖Z (Set.projIcc a b hab s)‖ ^ 2 =
          w s * (Real.exp (-(α / 2) * ((u.1 : ℝ) - (a : ℝ))) * ‖(X - Y).toCurve u‖) ^ 2 := by
        have hZu : Z (Set.projIcc a b hab s) = (X - Y).toCurve u := rfl
        rw [hZu, mul_pow, ← Real.exp_nat_mul, ← mul_assoc, hexp_cancel, one_mul]
      dsimp only
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
          (weighted_norm_apply_le (X - Y) u) 2) (Real.exp_nonneg _)
    calc (∫ s : ℝ≥0, ‖Z (Set.projIcc a b hab s)‖ ^ 2 ∂(timeIntervalMeasure a t.1))
        ≤ ∫ s : ℝ≥0, w s * ‖X - Y‖ ^ 2 ∂(timeIntervalMeasure a t.1) := hint_le
      _ = (∫ s : ℝ≥0, w s ∂(timeIntervalMeasure a t.1)) * ‖X - Y‖ ^ 2 :=
          integral_mul_const _ _
      _ ≤ ((Real.exp (α * ((t.1 : ℝ) - (a : ℝ))) - 1) / α) * ‖X - Y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (integral_exp_timeIntervalMeasure_le hab t hα) (sq_nonneg _)
  have hpt_sq := (norm_sdeOperator_apply_sub_sq_lip_le hW hc hab h₀ hh₀ hf_meas hf0 hσ_meas hσ0
    hk₁ hk₂ hk₁c hk₂c hf_lip hσ_lip X.toCurve Y.toCurve t).trans
    (mul_le_mul_of_nonneg_left hslice_le (by positivity))
  have hexp_frac :
      Real.exp (-(α * ((t.1 : ℝ) - (a : ℝ)))) *
        ((Real.exp (α * ((t.1 : ℝ) - (a : ℝ))) - 1) / α) ≤ 1 / α := by
    have h1 : (Real.exp (α * ((t.1 : ℝ) - (a : ℝ))) - 1) / α ≤
        Real.exp (α * ((t.1 : ℝ) - (a : ℝ))) / α :=
      div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hα.le
    calc Real.exp (-(α * ((t.1 : ℝ) - (a : ℝ)))) *
          ((Real.exp (α * ((t.1 : ℝ) - (a : ℝ))) - 1) / α)
        ≤ Real.exp (-(α * ((t.1 : ℝ) - (a : ℝ)))) *
            (Real.exp (α * ((t.1 : ℝ) - (a : ℝ))) / α) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ = (Real.exp (-(α * ((t.1 : ℝ) - (a : ℝ)))) *
            Real.exp (α * ((t.1 : ℝ) - (a : ℝ)))) / α := by ring
      _ = 1 / α := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hcoeff_le : 2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * (1 / α) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ hα (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg c]
  have hw_sq :
      (Real.exp (-(α / 2) * ((t.1 : ℝ) - (a : ℝ))) *
        ‖(⟨sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X.toCurve⟩ -
          (⟨sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas Y.toCurve⟩ :
            WeightedL2Curve ℱ P a b α)).toCurve t‖) ^ 2 ≤
        (Real.sqrt (1 / 2) * ‖X - Y‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hexp_eq : Real.exp ((2 : ℕ) * (-(α / 2) * ((t.1 : ℝ) - (a : ℝ)))) =
        Real.exp (-(α * ((t.1 : ℝ) - (a : ℝ)))) := by
      congr 1; push_cast; ring
    rw [hexp_eq]
    calc Real.exp (-(α * ((t.1 : ℝ) - (a : ℝ)))) *
          ‖sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X.toCurve t -
            sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas Y.toCurve t‖ ^ 2
        ≤ Real.exp (-(α * ((t.1 : ℝ) - (a : ℝ)))) *
            (2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) *
              (((Real.exp (α * ((t.1 : ℝ) - (a : ℝ))) - 1) / α) * ‖X - Y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hpt_sq (Real.exp_nonneg _)
      _ = 2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) *
            (Real.exp (-(α * ((t.1 : ℝ) - (a : ℝ)))) *
              ((Real.exp (α * ((t.1 : ℝ) - (a : ℝ))) - 1) / α)) * ‖X - Y‖ ^ 2 := by ring
      _ ≤ 2 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) * (1 / α) * ‖X - Y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_frac (by positivity)) (sq_nonneg _)
      _ ≤ (1 / 2) * ‖X - Y‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)
  rw [← Real.sqrt_sq (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  exact Real.sqrt_le_sqrt hw_sq

/-- **Unconditional global Picard existence and uniqueness theorem**: for arbitrary `a ≤ b` and
arbitrary Lipschitz constants `k₁, k₂ ≤ c` (removing the small-interval restriction
`2 * c ^ 2 * (1 + (b - a)) * (b - a) < 1`), Equation (4) has a unique solution
`X : L2ContinuousAdapted ℱ P a b`. -/
theorem picard_sde_global_unique {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    {k₁ k₂ c : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₁c : k₁ ≤ c) (hk₂c : k₂ ≤ c)
    (hf_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |f s ω x - f s ω y| ≤ k₁ * |x - y|)
    (hσ_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |σ s ω x - σ s ω y| ≤ k₂ * |x - y|) :
    ∃! X : L2ContinuousAdapted ℱ P a b, IsSDESolution hW a b h₀ f σ X := by
  let α : ℝ := 4 * c ^ 2 * (1 + ((b : ℝ) - (a : ℝ))) + 1
  let A_w : WeightedL2Curve ℱ P a b α → WeightedL2Curve ℱ P a b α :=
    fun X ↦ ⟨sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X.toCurve⟩
  have hk1 : Real.sqrt (1 / 2) < 1 := by
    calc Real.sqrt (1 / 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1 := Real.sqrt_one
  obtain ⟨Xw, ⟨-, hXw_fix⟩, hXw_uniq⟩ := banach_fixed_point isClosed_univ Set.univ_nonempty
    (Set.mapsTo_univ A_w Set.univ) (Real.sqrt_nonneg _) hk1 fun u _ v _ ↦
      weighted_sdeOperator_contraction hW hc hab h₀ hh₀ hf_meas hf0 hσ_meas hσ0
        hk₁ hk₂ hk₁c hk₂c le_rfl hf_lip hσ_lip u v
  refine ⟨Xw.toCurve, (isSDESolution_iff_isFixedPt_of_lipschitz hW hc hab
    hf_meas hf0 hσ_meas hσ0 hf_lip hσ_lip Xw.toCurve).mpr
    (congrArg WeightedL2Curve.toCurve hXw_fix), fun Y hYsol ↦ ?_⟩
  have hYfix := (isSDESolution_iff_isFixedPt_of_lipschitz hW hc hab (hh₀ := hh₀)
    hf_meas hf0 hσ_meas hσ0 hf_lip hσ_lip Y).mp hYsol
  exact congrArg WeightedL2Curve.toCurve
    (hXw_uniq ⟨Y⟩ ⟨Set.mem_univ _, WeightedL2Curve.toCurve_injective hYfix⟩)

end WeightedPicard

end Papers.arxiv_1211_1249

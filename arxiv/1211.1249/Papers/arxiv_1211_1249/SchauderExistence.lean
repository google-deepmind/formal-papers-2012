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

public import Papers.arxiv_1211_1249.AdaptedAscoli
public import Papers.arxiv_1211_1249.FixedPointAndFredholm
public import Papers.arxiv_1211_1249.SdeOperators

import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Schauder Fixed Point Existence for Stochastic Integral Equations (Section 3, Theorem 1.5)

This module formalizes Section 3 and Theorem 1.5 of Xuemei Chen, Yingying Qi, and Chunyan Yang,
*New Existence Theorems about the Solutions of Some Stochastic Integral Equations*
(`arXiv:1211.1249`), resolving two discrepancies in the source proof and exhibiting a concrete
non-Lipschitz existence witness:
1. `step3_l2_product_norm_counterexample`: exhibits `a = 0`, `b = 4`, `r = 1`, `d = 0`, `f = 0`,
   `σ = 0`, and constant initial datum `h₀ = 1 / √3`, where the ball inequality holds and
   `sdeOperator ... 0 ∈ sdeBall ℱ P 0 4 1` (pointwise `L²(P)` norm squared is `1 / 3 ≤ 1`), yet
   the product `L²((0, 4] × Ω)` norm squared is `4 / 3 > 1 = r²`.
2. `sdeOperator_image_noncompact_counterexample`: shows that for `Ω = ℝ` and
   `P = volume.restrict (Set.Icc 0 1)` with any filtration `ℱ`, `sdeBall ℱ P 0 1 1` is not
   compact (complementing `sdeBall_noncompact_counterexample`), illustrating why Section 3 Step 2
   requires pointwise relative compactness in `Lp ℝ 2 P` in addition to equicontinuity.
3. `theorem_1_5_schauder_repaired`: establishes existence of an `IsSDESolution` in
   `sdeBall ℱ P a b r` via Steps 1–3 (`isClosed_sdeBall`, `convex_sdeBall`, `isBounded_sdeBall`,
   `nonempty_sdeBall`, `continuous_sdeOperator_of_bound`, `equicontinuous_sdeOperator_of_bound`,
   `arzelaAscoli_adapted_repaired`, `schauder_fixed_point`, and `isSDESolution_of_isFixedPt`)
   under the repaired pointwise relative compactness hypothesis.
4. `theorem_1_5_non_lipschitz_witness`: exhibits the concrete non-Lipschitz bounded continuous
   drift `f(s, ω, x) = (1 / 4) √|min (max x (-1)) 1|` with `σ = 0` and `h₀ = 0` on `[0, 1]`,
   proving both that `f` fails every global Lipschitz bound and that an `IsSDESolution` exists
   in `sdeBall ℱ P 0 1 1`.

## Main declarations

* `Papers.arxiv_1211_1249.step3_l2_product_norm_counterexample`
* `Papers.arxiv_1211_1249.sdeOperator_image_noncompact_counterexample`
* `Papers.arxiv_1211_1249.theorem_1_5_schauder_repaired`
* `Papers.arxiv_1211_1249.theorem_1_5_non_lipschitz_witness`

## Source correspondence

* `main.tex`: Section 1 (Theorem 1.5, Equations (4)–(6)) and
  Section 3 (Steps 1–3).

## Formalization Notes

* Section 3, Step 2 treats `Q = [a, b] × {X_t | ‖X_t‖ ≤ r}` as compact and deduces compactness
  of `A` on `M` from continuity, boundedness, and equicontinuity without verifying pointwise
  relative compactness in `L²(P)`. Both `sdeBall_noncompact_counterexample` and
  `sdeOperator_image_noncompact_counterexample` show that closed balls in `Lp ℝ 2 P` and
  `L2ContinuousAdapted` fail to be compact in infinite dimension.
* Section 3, Step 3 derives the pointwise `L²(P)` bound `‖(A X)_t‖² ≤ r²` and concludes
  membership in `{X ∈ L²_{ad}([a, b] × Ω) | ‖X‖ ≤ r}`. As `step3_l2_product_norm_counterexample`
  shows, `‖(A X)_t‖_{L²(P)} ≤ r` implies membership in `sdeBall ℱ P a b r` in
  `L2ContinuousAdapted` (`mapsTo_sdeBall_of_bound`), whereas the `L²((a, b] × Ω)` product norm
  can exceed `r` whenever `b - a > 1`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1211_1249

/-! ### Constant random variables in `Lp ℝ 2 P` and zero-coefficient helpers -/

section Helpers

private noncomputable def constLp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (c : ℝ) : Lp ℝ 2 P :=
  (memLp_const c).toLp (fun _ ↦ c)

private lemma constLp_coeFn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (c : ℝ) : (constLp P c : Ω → ℝ) =ᵐ[P] fun _ ↦ c :=
  (memLp_const c).coeFn_toLp

private lemma constLp_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] : constLp P 0 = 0 :=
  Lp.ext ((constLp_coeFn P 0).trans (Lp.coeFn_zero ℝ 2 P).symm)

private lemma constLp_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (c₁ c₂ : ℝ) :
    constLp P c₁ - constLp P c₂ = constLp P (c₁ - c₂) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (constLp P c₁) (constLp P c₂),
    constLp_coeFn P c₁, constLp_coeFn P c₂, constLp_coeFn P (c₁ - c₂)] with ω hsub h1 h2 h12
  rw [hsub, Pi.sub_apply, h1, h2, h12]

private lemma constLp_eq_smul_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (c : ℝ) : constLp P c = c • constLp P 1 := by
  apply Lp.ext
  filter_upwards [constLp_coeFn P c, Lp.coeFn_smul c (constLp P 1),
    constLp_coeFn P 1] with ω hc hsmul h1
  rw [hc, hsmul, Pi.smul_apply, smul_eq_mul, h1, mul_one]

private lemma norm_constLp_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℝ) : ‖constLp P c‖ ^ 2 = c ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (constLp P c)]
  have hae : (fun ω ↦ ‖(constLp P c) ω‖ ^ 2) =ᵐ[P] fun _ ↦ c ^ 2 := by
    filter_upwards [constLp_coeFn P c] with ω hω
    rw [hω, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, probReal_univ, one_mul]

private lemma norm_constLp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℝ) : ‖constLp P c‖ = |c| := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_constLp_sq, Real.sqrt_sq_eq_abs]

private lemma isometry_constLp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : Isometry (constLp P) := by
  refine Isometry.of_dist_eq fun c₁ c₂ ↦ ?_
  rw [dist_eq_norm, constLp_sub, norm_constLp, Real.dist_eq]

private lemma nemytskiiL2_zero_fun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    (X : L2Adapted ℱ P a b) :
    nemytskiiL2 (fun _ _ _ ↦ (0 : ℝ)) measurable_const X = 0 := by
  rw [nemytskiiL2_eq_mkOfPredictable measurable_const X MemLp.zero]
  apply Subtype.ext; apply Lp.ext
  exact MemLp.zero.coeFn_toLp.trans (Lp.coeFn_zero ℝ 2 (prodIntervalMeasure P a b)).symm

private lemma sdeOperator_zero_coeff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (a b : ℝ≥0) (h₀ : Lp ℝ 2 P)
    (hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g)
    (X : L2ContinuousAdapted ℱ P a b) :
    sdeOperator hW hc a b h₀ hh₀ (fun _ _ _ ↦ 0) measurable_const
      (fun _ _ _ ↦ 0) measurable_const X =
      L2ContinuousAdapted.constCurve a b h₀ hh₀ := by
  rw [sdeOperator_def, nemytskiiL2_zero_fun (toL2Adapted X), map_zero, map_zero,
    add_zero, add_zero]

end Helpers

/-! ### Section 3 counterexamples (Step 2 and Step 3) -/

section Counterexamples

/-- **Counterexample to the `L²((a, b] × Ω)` product-norm interpretation in Section 3, Step 3**:
taking `a = 0`, `b = 4`, `r = 1`, `d = 0`, `f = 0`, `σ = 0`, and constant `h₀ = 1 / √3`, the ball
condition `3 ‖h₀‖² + 3 (1 + b - a)(b - a) d² ≤ r²` holds (`1 ≤ 1`) and
`sdeOperator ... 0 ∈ sdeBall ℱ P 0 4 1` (pointwise `L²(P)` norm squared is `1 / 3 ≤ 1`), yet the
`L²((0, 4] × Ω)` product norm squared is `‖toL2Adapted (sdeOperator ... 0)‖² = 4 / 3 > 1 = r²`.
-/
theorem step3_l2_product_norm_counterexample {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    let f : ℝ≥0 → Ω → ℝ → ℝ := fun _ _ _ ↦ 0
    let σ : ℝ≥0 → Ω → ℝ → ℝ := fun _ _ _ ↦ 0
    ∃ (h₀ : Lp ℝ 2 P) (hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ 0] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g),
      3 * ‖h₀‖ ^ 2 +
          3 * (1 + (((4 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ))) *
            (((4 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ)) * (0 : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2 ∧
        sdeOperator hW hc 0 4 h₀ hh₀ f measurable_const σ measurable_const 0 ∈
          sdeBall ℱ P 0 4 1 ∧
        ‖toL2Adapted (sdeOperator hW hc 0 4 h₀ hh₀ f measurable_const σ measurable_const 0)‖ ^ 2 =
          4 / 3 ∧
        (1 : ℝ) ^ 2 <
          ‖toL2Adapted (sdeOperator hW hc 0 4 h₀ hh₀ f measurable_const
            σ measurable_const 0)‖ ^ 2 := by
  have hP : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let c₀ : ℝ := 1 / Real.sqrt 3
  let h₀ : Lp ℝ 2 P := constLp P c₀
  have hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ 0] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g :=
    ⟨fun _ ↦ c₀, stronglyMeasurable_const, constLp_coeFn P c₀⟩
  have hh₀_sq : ‖h₀‖ ^ 2 = 1 / 3 := by
    rw [norm_constLp_sq]
    dsimp [c₀]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hball : 3 * ‖h₀‖ ^ 2 +
      3 * (1 + (((4 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ))) *
        (((4 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ)) * (0 : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [hh₀_sq]; norm_num
  have h0_mem : (0 : L2ContinuousAdapted ℱ P 0 4) ∈ sdeBall ℱ P 0 4 1 := by
    rw [mem_sdeBall_iff, norm_zero]; exact zero_le_one
  have hmaps : sdeOperator hW hc 0 4 h₀ hh₀ (fun _ _ _ ↦ 0) measurable_const
      (fun _ _ _ ↦ 0) measurable_const 0 ∈ sdeBall ℱ P 0 4 1 :=
    mapsTo_sdeBall_of_bound hW hc (zero_le : (0 : ℝ≥0) ≤ 4) h₀ hh₀ measurable_const
      measurable_const le_rfl zero_le_one (fun _ _ _ _ ↦ ⟨by simp, by simp⟩) hball h0_mem
  have hprod_sq :
      ‖toL2Adapted (sdeOperator hW hc 0 4 h₀ hh₀ (fun _ _ _ ↦ 0) measurable_const
        (fun _ _ _ ↦ 0) measurable_const 0)‖ ^ 2 = 4 / 3 := by
    let Y := sdeOperator hW hc 0 4 h₀ hh₀ (fun _ _ _ ↦ 0) measurable_const
      (fun _ _ _ ↦ 0) measurable_const 0
    have hY_eq : Y = L2ContinuousAdapted.constCurve 0 4 h₀ hh₀ :=
      sdeOperator_zero_coeff hW hc 0 4 h₀ hh₀ 0
    have h04 : (0 : ℝ≥0) ≤ 4 := zero_le
    have hslice := integral_sq_toL2Adapted_Ioc h04 Y ⟨4, right_mem_Icc.mpr h04⟩
    rw [(toL2Adapted Y).norm_sq_eq_integral, hslice]
    have hconst_int :
        (∫ s : ℝ≥0, ‖Y (Set.projIcc 0 4 h04 s)‖ ^ 2 ∂(timeIntervalMeasure 0 4)) =
          ∫ _ : ℝ≥0, (1 / 3 : ℝ) ∂(timeIntervalMeasure 0 4) := by
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [hY_eq, L2ContinuousAdapted.constCurve_apply, hh₀_sq]
    rw [hconst_int, integral_const, smul_eq_mul, timeIntervalMeasure_real_univ h04]
    norm_num
  refine ⟨h₀, hh₀, hball, hmaps, hprod_sq, ?_⟩
  linarith

/-- **Non-compactness of `sdeBall ℱ P 0 1 1` on `[0, 1]`**: for `Ω = ℝ` equipped with
`P = volume.restrict (Set.Icc 0 1)` and any filtration `ℱ`, the closed unit ball `sdeBall ℱ P 0 1 1`
in `L2ContinuousAdapted ℱ P 0 1` is not compact (complementing `sdeBall_noncompact_counterexample`),
showing why Section 3, Step 2 cannot deduce compactness of `closure (A '' sdeBall ℱ P a b r)` from
continuity alone without pointwise relative compactness in `Lp ℝ 2 P`. -/
theorem sdeOperator_image_noncompact_counterexample
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ)) :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    ¬ IsCompact (sdeBall ℱ P 0 1 1) := by
  dsimp only
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP : IsProbabilityMeasure P := ⟨by simp [P]⟩
  intro hcomp
  let X : ℕ → L2ContinuousAdapted ℱ P 0 1 := fun n ↦
    ⟨⟨fun t : Set.Icc (0 : ℝ≥0) 1 ↦ constLp P ((t.1 : ℝ) ^ n),
        (isometry_constLp P).continuous.comp (by fun_prop)⟩,
      fun t ↦ ⟨fun _ ↦ (t.1 : ℝ) ^ n, stronglyMeasurable_const,
        constLp_coeFn P ((t.1 : ℝ) ^ n)⟩⟩
  have hX_mem : ∀ n, X n ∈ sdeBall ℱ P 0 1 1 := fun n ↦ by
    rw [mem_sdeBall_iff]
    refine L2ContinuousAdapted.norm_le_of_forall zero_le_one fun t ↦ ?_
    change ‖constLp P ((t.1 : ℝ) ^ n)‖ ≤ 1
    rw [norm_constLp, abs_of_nonneg (pow_nonneg t.1.coe_nonneg n)]
    exact pow_le_one₀ t.1.coe_nonneg t.2.2
  obtain ⟨Y, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hX_mem
  have heval_cont : ∀ t : Set.Icc (0 : ℝ≥0) 1,
      Continuous (fun Z : L2ContinuousAdapted ℱ P 0 1 ↦ (Z t : Lp ℝ 2 P)) := fun t ↦
    (continuous_apply t).comp (continuous_coeFun.comp continuous_subtype_val)
  let t₁ : Set.Icc (0 : ℝ≥0) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hlim_t₁ : Tendsto (fun k ↦ (X (φ k) t₁ : Lp ℝ 2 P)) atTop (𝓝 (Y t₁)) :=
    ((heval_cont t₁).continuousAt.tendsto).comp hlim
  have hY_t₁_norm : ‖Y t₁‖ = 1 := by
    have hnorm_k : ∀ k, ‖X (φ k) t₁‖ = 1 := fun k ↦ by
      change ‖constLp P (((1 : ℝ≥0) : ℝ) ^ (φ k))‖ = 1
      rw [norm_constLp]; norm_num
    exact tendsto_nhds_unique (tendsto_norm.comp hlim_t₁)
      (by simp [Function.comp_def, hnorm_k])
  have htm_nonneg : ∀ m : ℕ, 0 ≤ 1 - 1 / ((m : ℝ) + 2) := fun m ↦ by
    have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h1 : 1 / ((m : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hpos]; linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith
  let tm : ℕ → Set.Icc (0 : ℝ≥0) 1 := fun m ↦
    ⟨Real.toNNReal (1 - 1 / ((m : ℝ) + 2)), ⟨zero_le, NNReal.coe_le_coe.mp (by
      rw [Real.coe_toNNReal _ (htm_nonneg m)]
      have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have h1 : (1 : ℝ) = ((1 : ℝ≥0) : ℝ) := rfl
      linarith [one_div_pos.mpr hpos])⟩⟩
  have htm_coe : ∀ m, ((tm m).1 : ℝ) = 1 - 1 / ((m : ℝ) + 2) := fun m ↦
    Real.coe_toNNReal _ (htm_nonneg m)
  have hY_tm_zero : ∀ m, Y (tm m) = 0 := fun m ↦ by
    have hlim_tm : Tendsto (fun k ↦ (X (φ k) (tm m) : Lp ℝ 2 P)) atTop (𝓝 (Y (tm m))) :=
      ((heval_cont (tm m)).continuousAt.tendsto).comp hlim
    have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h0_le : 0 ≤ ((tm m).1 : ℝ) := (tm m).1.coe_nonneg
    have hlt_one : ((tm m).1 : ℝ) < 1 := by rw [htm_coe]; linarith [one_div_pos.mpr hpos]
    have hpow_zero : Tendsto (fun k ↦ ‖X (φ k) (tm m)‖) atTop (𝓝 0) := by
      have heq : (fun k ↦ ‖X (φ k) (tm m)‖) = fun k ↦ ((tm m).1 : ℝ) ^ (φ k) := by
        ext k; change ‖constLp P (((tm m).1 : ℝ) ^ (φ k))‖ = _
        rw [norm_constLp, abs_of_nonneg (pow_nonneg h0_le _)]
      rw [heq]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one h0_le hlt_one).comp hφ.tendsto_atTop
    have hnorm0 : ‖Y (tm m)‖ = 0 :=
      tendsto_nhds_unique (tendsto_norm.comp hlim_tm) hpow_zero
    exact norm_eq_zero.mp hnorm0
  have htm_tendsto : Tendsto tm atTop (𝓝 t₁) := by
    rw [tendsto_subtype_rng, ← NNReal.tendsto_coe]
    have hsub : (fun m : ℕ ↦ ((tm m).1 : ℝ)) = fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 2) :=
      funext htm_coe
    rw [hsub]
    have hdiv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      have hshift := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
      refine hshift.congr fun m ↦ ?_
      dsimp [Function.comp_def]
      push_cast
      ring_nf
    simpa [t₁] using tendsto_const_nhds.sub hdiv
  have hY_t₁_zero : Y t₁ = 0 := by
    have hcont : Tendsto (fun m ↦ Y (tm m)) atTop (𝓝 (Y t₁)) :=
      (Y.1.continuous.continuousAt.tendsto).comp htm_tendsto
    simp only [hY_tm_zero] at hcont
    exact tendsto_nhds_unique hcont tendsto_const_nhds
  rw [hY_t₁_zero, norm_zero] at hY_t₁_norm
  exact zero_ne_one hY_t₁_norm

end Counterexamples

/-! ### Repaired Theorem 1.5 and concrete non-Lipschitz witness -/

section SchauderExistence

/-- **Repaired Theorem 1.5 (Schauder existence for stochastic integral equations)**:
if `f, σ` are predictable, continuous in the state variable on `(a, b]`, bounded by `d ≥ 0` with
`3 ‖h₀‖² + 3 (1 + b - a)(b - a) d² ≤ r²` (`0 ≤ r`), and at every `t ∈ [a, b]` the evaluation
image `{(sdeOperator ... X t : Lp ℝ 2 P) | X ∈ sdeBall ℱ P a b r}` has compact closure in
`Lp ℝ 2 P`, then there exists `X ∈ sdeBall ℱ P a b r` solving Equation (4) (`IsSDESolution`). -/
theorem theorem_1_5_schauder_repaired {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a b : ℝ≥0} (hab : a ≤ b) (h₀ : Lp ℝ 2 P)
    (hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ a] g ∧ (h₀ : Ω → ℝ) =ᵐ[P] g)
    {f : ℝ≥0 → Ω → ℝ → ℝ}
    (hf_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ f q.1.1 q.1.2 q.2))
    (hf_cont : ∀ s ∈ Set.Ioc a b, ∀ ω, Continuous (f s ω))
    {σ : ℝ≥0 → Ω → ℝ → ℝ}
    (hσ_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ σ q.1.1 q.1.2 q.2))
    (hσ_cont : ∀ s ∈ Set.Ioc a b, ∀ ω, Continuous (σ s ω))
    {d r : ℝ} (hd0 : 0 ≤ d) (hr : 0 ≤ r)
    (hd : ∀ s ∈ Set.Ioc a b, ∀ ω x, |f s ω x| ≤ d ∧ |σ s ω x| ≤ d)
    (hball : 3 * ‖h₀‖ ^ 2 + 3 * (1 + ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ)) * d ^ 2 ≤ r ^ 2)
    (hpt_comp : ∀ t : Set.Icc a b, IsCompact (closure
      ((fun X : L2ContinuousAdapted ℱ P a b ↦
        (sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas X t : Lp ℝ 2 P)) ''
        sdeBall ℱ P a b r))) :
    ∃ X ∈ sdeBall ℱ P a b r, IsSDESolution hW a b h₀ f σ X := by
  have hP : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let M : Set (L2ContinuousAdapted ℱ P a b) := sdeBall ℱ P a b r
  let A : L2ContinuousAdapted ℱ P a b → L2ContinuousAdapted ℱ P a b :=
    sdeOperator hW hc a b h₀ hh₀ f hf_meas σ hσ_meas
  have hA_cont : Continuous A :=
    continuous_sdeOperator_of_bound hW hc a b h₀ hh₀ hf_meas hf_cont hσ_meas hσ_cont hd
  have hequi_M : Equicontinuous (fun X : M ↦
      ⇑((A X.1 : L2ContinuousAdapted ℱ P a b) : C(Set.Icc a b, Lp ℝ 2 P))) :=
    equicontinuous_sdeOperator_of_bound hW hc hab h₀ hh₀ hf_meas hσ_meas hd0 hd M
  have hequi_AM : Equicontinuous (fun Y : (A '' M) ↦
      ⇑(Y.1 : C(Set.Icc a b, Lp ℝ 2 P))) := by
    classical
    let lift : (A '' M) → M := fun Y ↦ ⟨Classical.choose Y.2, (Classical.choose_spec Y.2).1⟩
    have hcomp_eq : (fun Y : (A '' M) ↦ ⇑(Y.1 : C(Set.Icc a b, Lp ℝ 2 P))) =
        (fun X : M ↦ ⇑((A X.1 : L2ContinuousAdapted ℱ P a b) : C(Set.Icc a b, Lp ℝ 2 P))) ∘
          lift := by
      funext Y
      exact congrArg (fun Z : L2ContinuousAdapted ℱ P a b ↦ ⇑(Z : C(Set.Icc a b, Lp ℝ 2 P)))
        (Classical.choose_spec Y.2).2.symm
    rw [hcomp_eq]
    exact hequi_M.comp lift
  have hAM_compact : IsCompact (closure (A '' M)) :=
    arzelaAscoli_adapted_repaired (A '' M) hequi_AM fun t ↦ by
      simpa only [Set.image_image] using hpt_comp t
  have hA_comp : IsCompactOperatorOn M A := by
    rw [isCompactOperatorOn_iff]
    exact ⟨hA_cont.continuousOn, fun S hSM _ ↦ hAM_compact.of_isClosed_subset isClosed_closure
      (closure_mono (Set.image_mono hSM))⟩
  have hA_maps : Set.MapsTo A M M :=
    mapsTo_sdeBall_of_bound hW hc hab h₀ hh₀ hf_meas hσ_meas hd0 hr hd hball
  obtain ⟨X, hXM, hX_fix⟩ := schauder_fixed_point
    (isBounded_sdeBall ℱ P a b r) (isClosed_sdeBall ℱ P a b r)
    (convex_sdeBall ℱ P a b r) (nonempty_sdeBall ℱ P a b hr) hA_comp hA_maps
  have hf_mem : MemLp (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 ((toL2Adapted X).rep p.1 p.2)) 2
      (prodIntervalMeasure P a b) :=
    memLp_nemytskii_of_bound (P := P) hf_meas (toL2Adapted X).isStronglyPredictable_rep
      fun s hs ω x ↦ (hd s hs ω x).1
  have hσ_mem : MemLp (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 ((toL2Adapted X).rep p.1 p.2)) 2
      (prodIntervalMeasure P a b) :=
    memLp_nemytskii_of_bound (P := P) hσ_meas (toL2Adapted X).isStronglyPredictable_rep
      fun s hs ω x ↦ (hd s hs ω x).2
  exact ⟨X, hXM, isSDESolution_of_isFixedPt hW hc hab hf_meas hσ_meas hX_fix hf_mem hσ_mem⟩

private noncomputable def nonLipschitzDrift (x : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.sqrt (|min (max x (-1)) 1|)

private lemma continuous_nonLipschitzDrift : Continuous nonLipschitzDrift := by
  unfold nonLipschitzDrift; fun_prop

private lemma abs_nonLipschitzDrift_le (x : ℝ) : |nonLipschitzDrift x| ≤ 1 / 4 := by
  rw [nonLipschitzDrift]
  have h1 : |min (max x (-1)) 1| ≤ 1 :=
    abs_le.mpr ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩
  have hsq : Real.sqrt (|min (max x (-1)) 1|) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt h1
  rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (Real.sqrt_nonneg _)]
  linarith

private lemma nonLipschitzDrift_not_lipschitz (L : ℝ) :
    ¬ ∀ x y : ℝ, |nonLipschitzDrift x - nonLipschitzDrift y| ≤ L * |x - y| := by
  intro hL
  have h0 : nonLipschitzDrift 0 = 0 := by simp [nonLipschitzDrift]
  have h1 : nonLipschitzDrift 1 = 1 / 4 := by
    rw [nonLipschitzDrift]
    norm_num [min_eq_left, max_eq_left]
  have hL_ge : 1 / 4 ≤ L := by
    have h := hL 1 0
    rw [h1, h0] at h
    norm_num at h
    exact h
  have hL_pos : 0 < L := by linarith
  let x : ℝ := 1 / (64 * L ^ 2)
  have hx_pos : 0 < x := by positivity
  have hx_le_one : x ≤ 1 := by
    dsimp [x]
    rw [div_le_one (by positivity)]
    nlinarith
  have hx_val : nonLipschitzDrift x = 1 / (32 * L) := by
    rw [nonLipschitzDrift, max_eq_left (by linarith), min_eq_left hx_le_one, abs_of_pos hx_pos]
    have hx_sq : x = (1 / (8 * L)) ^ 2 := by dsimp [x]; ring
    rw [hx_sq, Real.sqrt_sq (by positivity)]
    ring
  have h := hL x 0
  rw [hx_val, h0, sub_zero, sub_zero, abs_of_pos (by positivity), abs_of_pos hx_pos] at h
  have hmul : L * x = 1 / (64 * L) := by dsimp [x]; field_simp
  rw [hmul] at h
  have hlt : 1 / (64 * L) < 1 / (32 * L) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

/-- **Concrete non-Lipschitz witness for Theorem 1.5**: on `[0, 1]` with `r = 1`, `d = 1 / 4`,
`h₀ = 0`, `σ = 0`, and `f(s, ω, x) = (1 / 4) √|min (max x (-1)) 1|`, the drift `f` is predictable,
continuous in `x`, and uniformly bounded by `1 / 4` (with `3 ‖h₀‖² + 3 (1 + 1) · 1 · (1/4)² ≤ 1`),
fails every global Lipschitz bound, and admits an `IsSDESolution` in `sdeBall ℱ P 0 1 1` via
`arzelaAscoli_adapted_repaired`, `schauder_fixed_point`, and `isSDESolution_of_isFixedPt`. -/
theorem theorem_1_5_non_lipschitz_witness {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    let f : ℝ≥0 → Ω → ℝ → ℝ := fun _ _ x ↦ (1 / 4 : ℝ) * Real.sqrt (|min (max x (-1)) 1|)
    let σ : ℝ≥0 → Ω → ℝ → ℝ := fun _ _ _ ↦ 0
    (∀ s ∈ Set.Ioc (0 : ℝ≥0) 1, ∀ ω, Continuous (f s ω)) ∧
      (∀ s ∈ Set.Ioc (0 : ℝ≥0) 1, ∀ ω x, |f s ω x| ≤ 1 / 4 ∧ |σ s ω x| ≤ 1 / 4) ∧
      3 * ‖(0 : Lp ℝ 2 P)‖ ^ 2 +
          3 * (1 + (((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ))) *
            (((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ)) * (1 / 4 : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2 ∧
      (∀ (ω : Ω) (L : ℝ), ¬ ∀ x y : ℝ, |f 1 ω x - f 1 ω y| ≤ L * |x - y|) ∧
      ∃ X ∈ sdeBall ℱ P 0 1 1, IsSDESolution hW 0 1 0 f σ X := by
  have hP : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let f : ℝ≥0 → Ω → ℝ → ℝ := fun _ _ x ↦ (1 / 4 : ℝ) * Real.sqrt (|min (max x (-1)) 1|)
  let σ : ℝ≥0 → Ω → ℝ → ℝ := fun _ _ _ ↦ 0
  let hh₀ : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ 0] g ∧ ((0 : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] g :=
    ⟨0, stronglyMeasurable_zero, Lp.coeFn_zero ℝ 2 P⟩
  have hf_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ f q.1.1 q.1.2 q.2) :=
    continuous_nonLipschitzDrift.measurable.comp measurable_snd
  have hf_cont : ∀ s ∈ Set.Ioc (0 : ℝ≥0) 1, ∀ ω, Continuous (f s ω) :=
    fun _ _ _ ↦ continuous_nonLipschitzDrift
  have hd : ∀ s ∈ Set.Ioc (0 : ℝ≥0) 1, ∀ ω x, |f s ω x| ≤ 1 / 4 ∧ |σ s ω x| ≤ 1 / 4 :=
    fun _ _ _ x ↦ ⟨abs_nonLipschitzDrift_le x, by simp [σ]⟩
  have hball : 3 * ‖(0 : Lp ℝ 2 P)‖ ^ 2 +
      3 * (1 + (((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ))) *
        (((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ)) * (1 / 4 : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    simp only [norm_zero]; norm_num
  let M_det : Set (L2ContinuousAdapted ℱ P 0 1) :=
    sdeBall ℱ P 0 1 1 ∩
      {X | ∀ t : Set.Icc (0 : ℝ≥0) 1, (X t : Lp ℝ 2 P) ∈ Set.range (constLp P)}
  let A := sdeOperator hW hc 0 1 0 hh₀ f hf_meas σ measurable_const
  have hM_closed : IsClosed M_det := by
    refine (isClosed_sdeBall ℱ P 0 1 1).inter ?_
    have heq : {X : L2ContinuousAdapted ℱ P 0 1 |
        ∀ t : Set.Icc (0 : ℝ≥0) 1, (X t : Lp ℝ 2 P) ∈ Set.range (constLp P)} =
        ⋂ t : Set.Icc (0 : ℝ≥0) 1,
          (fun X : L2ContinuousAdapted ℱ P 0 1 ↦ (X t : Lp ℝ 2 P)) ⁻¹' Set.range (constLp P) := by
      ext X; simp
    rw [heq]
    refine isClosed_iInter fun t ↦ ?_
    have hcont_t : Continuous (fun X : L2ContinuousAdapted ℱ P 0 1 ↦ (X t : Lp ℝ 2 P)) :=
      (continuous_apply t).comp (continuous_coeFun.comp continuous_subtype_val)
    exact (isometry_constLp P).isClosedEmbedding.isClosed_range.preimage hcont_t
  have hM_conv : Convex ℝ M_det := by
    refine (convex_sdeBall ℱ P 0 1 1).inter ?_
    rintro X hX Y hY a b ha hb hab t
    obtain ⟨cX, hcX⟩ := hX t
    obtain ⟨cY, hcY⟩ := hY t
    refine ⟨a * cX + b * cY, ?_⟩
    have hpt : ((a • X + b • Y : L2ContinuousAdapted ℱ P 0 1) t : Lp ℝ 2 P) =
        a • (X t : Lp ℝ 2 P) + b • (Y t : Lp ℝ 2 P) := rfl
    rw [hpt, ← hcX, ← hcY]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (a • constLp P cX) (b • constLp P cY),
      Lp.coeFn_smul a (constLp P cX), Lp.coeFn_smul b (constLp P cY),
      constLp_coeFn P cX, constLp_coeFn P cY, constLp_coeFn P (a * cX + b * cY)]
      with ω hadd ha' hb' h1 h2 h12
    rw [hadd, Pi.add_apply, ha', hb', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      h1, h2, h12]
  have hM_ne : M_det.Nonempty := ⟨0, by
    rw [Set.mem_inter_iff, mem_sdeBall_iff, norm_zero]
    exact ⟨zero_le_one, fun _ ↦ ⟨0, constLp_zero P⟩⟩⟩
  have hA_det : ∀ X ∈ M_det, ∀ t : Set.Icc (0 : ℝ≥0) 1,
      ∃ c ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4), (A X t : Lp ℝ 2 P) = c • constLp P 1 := by
    intro X hX t
    obtain ⟨_, hX_det⟩ := hX
    choose cX hcX using hX_det
    have hcX_cont : Continuous cX := by
      rw [(isometry_constLp P).isClosedEmbedding.isInducing.continuous_iff]
      have heq : constLp P ∘ cX = fun u : Set.Icc (0 : ℝ≥0) 1 ↦ (X u : Lp ℝ 2 P) := funext hcX
      rw [heq]; exact X.1.continuous
    let H : ℝ≥0 → Ω → ℝ := fun s _ ↦
      if s ∈ Set.Ioc (0 : ℝ≥0) 1 then cX (Set.projIcc 0 1 zero_le_one s) else 0
    have hH_meas_t : Measurable (fun s : ℝ≥0 ↦
        if s ∈ Set.Ioc (0 : ℝ≥0) 1 then cX (Set.projIcc 0 1 zero_le_one s) else 0) :=
      Measurable.ite measurableSet_Ioc (hcX_cont.measurable.comp continuous_projIcc.measurable)
        measurable_const
    have hH_pred : IsStronglyPredictable ℱ H :=
      (hH_meas_t.comp ℱ.measurable_fst_predictable).stronglyMeasurable
    obtain ⟨C_hi, hC_hi⟩ := (isCompact_range hcX_cont).bddAbove
    obtain ⟨C_lo, hC_lo⟩ := (isCompact_range hcX_cont).bddBelow
    let M₀ : ℝ := max (|C_hi|) (|C_lo|)
    have hH_mem : MemLp (Function.uncurry H) 2 (prodIntervalMeasure P 0 1) := by
      refine MemLp.of_bound (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable M₀
        (Eventually.of_forall fun ⟨s, ω⟩ ↦ ?_)
      dsimp [H]; split_ifs with hs
      · have hmem := Set.mem_range_self (f := cX) (Set.projIcc 0 1 zero_le_one s)
        have h_up : cX (Set.projIcc 0 1 zero_le_one s) ≤ M₀ :=
          (hC_hi hmem).trans ((le_abs_self C_hi).trans (le_max_left _ _))
        have h_lo : -M₀ ≤ cX (Set.projIcc 0 1 zero_le_one s) := by
          have h1 : -M₀ ≤ -|C_lo| := neg_le_neg (le_max_right _ _)
          have h2 : -|C_lo| ≤ C_lo := neg_abs_le C_lo
          exact h1.trans (h2.trans (hC_lo hmem))
        exact abs_le.mpr ⟨h_lo, h_up⟩
      · simp [M₀]
    have hH_ae : ∀ u : Set.Icc (0 : ℝ≥0) 1, u.1 ∈ Set.Ioc 0 1 → (X u : Ω → ℝ) =ᵐ[P] H u.1 := by
      intro u hu
      have hXu : (X u : Ω → ℝ) =ᵐ[P] fun _ ↦ cX u := by
        rw [← hcX u]; exact constLp_coeFn P (cX u)
      filter_upwards [hXu] with ω hω
      dsimp [H]; rw [hω, ite_eq_left_iff.mpr fun h ↦ absurd hu h,
        Set.projIcc_of_mem zero_le_one u.2]
    have htoL2 : toL2Adapted X = L2Adapted.mkOfPredictable H hH_pred hH_mem :=
      toL2Adapted_eq_mkOfPredictable_Ioc X hH_pred hH_mem hH_ae
    have hrep_X : Function.uncurry (toL2Adapted X).rep =ᵐ[prodIntervalMeasure P 0 1]
        Function.uncurry H := by
      rw [htoL2]; exact L2Adapted.rep_mkOfPredictable_ae H hH_pred hH_mem
    have hf_mem_X : MemLp (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 ((toL2Adapted X).rep p.1 p.2)) 2
        (prodIntervalMeasure P 0 1) :=
      memLp_nemytskii_of_bound (P := P) hf_meas (toL2Adapted X).isStronglyPredictable_rep
        fun s hs ω x ↦ (hd s hs ω x).1
    have hf_rep_ae : Function.uncurry (nemytskiiL2 f hf_meas (toL2Adapted X)).rep =ᵐ[
        prodIntervalMeasure P 0 1] Function.uncurry (fun s ω ↦ f s ω (H s ω)) := by
      refine (nemytskiiL2_rep_ae hf_meas (toL2Adapted X) hf_mem_X).trans ?_
      exact hrep_X.mono fun p hp ↦ by
        change (toL2Adapted X).rep p.1 p.2 = H p.1 p.2 at hp
        change f p.1 p.2 ((toL2Adapted X).rep p.1 p.2) = f p.1 p.2 (H p.1 p.2)
        rw [hp]
    let g_time : ℝ≥0 → ℝ := fun s ↦
      nonLipschitzDrift (if s ∈ Set.Ioc (0 : ℝ≥0) 1 then cX (Set.projIcc 0 1 zero_le_one s) else 0)
    let c_out : ℝ := ∫ s, g_time s ∂(timeIntervalMeasure 0 t.1)
    have hg_meas : Measurable g_time := continuous_nonLipschitzDrift.measurable.comp hH_meas_t
    have hg_bdd : ∀ s, |g_time s| ≤ 1 / 4 := fun s ↦ abs_nonLipschitzDrift_le _
    have hc_out_mem : c_out ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := by
      have habs : |c_out| ≤ 1 / 4 := by
        calc |c_out| ≤ ∫ s, |g_time s| ∂(timeIntervalMeasure 0 t.1) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ : ℝ≥0, (1 / 4 : ℝ) ∂(timeIntervalMeasure 0 t.1) :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (integrable_const _) (Eventually.of_forall hg_bdd)
          _ = ((t.1 : ℝ) - ((0 : ℝ≥0) : ℝ)) * (1 / 4) := by
              rw [integral_const, smul_eq_mul, timeIntervalMeasure_real_univ t.2.1, mul_comm]
          _ ≤ 1 * (1 / 4) := by
              have ht1 : ((t.1 : ℝ) - ((0 : ℝ≥0) : ℝ)) ≤ 1 := by
                simpa using (NNReal.coe_le_coe.mpr t.2.2)
              linarith
          _ = 1 / 4 := one_mul _
      exact Set.mem_Icc.mpr ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
    refine ⟨c_out, hc_out_mem, ?_⟩
    rw [← constLp_eq_smul_one]
    apply Lp.ext
    have hAX_t : (A X t : Lp ℝ 2 P) =
        driftIntegralCurve 0 1 (nemytskiiL2 f hf_meas (toL2Adapted X)) t := by
      have h0 : L2ContinuousAdapted.constCurve 0 1 (0 : Lp ℝ 2 P) hh₀ = 0 :=
        Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
      have hA_eq : A X = driftIntegralCurve 0 1 (nemytskiiL2 f hf_meas (toL2Adapted X)) := by
        change sdeOperator hW hc 0 1 0 hh₀ f hf_meas (fun _ _ _ ↦ 0) measurable_const X = _
        rw [sdeOperator_def, h0, nemytskiiL2_zero_fun (toL2Adapted X), map_zero,
          zero_add, zero_add, driftIntegralCLM_apply]
      exact congrArg (fun Z : L2ContinuousAdapted ℱ P 0 1 ↦ (Z t : Lp ℝ 2 P)) hA_eq
    have hswap := (Measure.measurePreserving_swap (μ := P)
      (ν := timeIntervalMeasure 0 t.1)).quasiMeasurePreserving.ae_eq_comp
      (ae_mono (prodIntervalMeasure_mono_right P t.2.2) hf_rep_ae)
    have hae_s : ∀ᵐ ω ∂P,
        (fun s ↦ (nemytskiiL2 f hf_meas (toL2Adapted X)).rep s ω) =ᵐ[timeIntervalMeasure 0 t.1]
          g_time :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
        (((nemytskiiL2 f hf_meas (toL2Adapted X)).isStronglyPredictable_rep.measurable.mono
          ℱ.predictable_le_prod le_rfl).comp measurable_swap)
        (hg_meas.comp measurable_snd))).mp hswap
    rw [hAX_t]
    filter_upwards [driftIntegralCurve_apply_ae zero_le_one _ t,
      constLp_coeFn P c_out, hae_s] with ω hdri hc_ae hs
    rw [hdri, hc_ae, driftIntegralOn_def, integral_congr_ae hs]
  have hA_maps_det : Set.MapsTo A M_det M_det := fun X hX ↦ by
    refine ⟨mapsTo_sdeBall_of_bound hW hc zero_le_one 0 hh₀ hf_meas measurable_const
      (by norm_num) zero_le_one hd hball hX.1, fun t ↦ ?_⟩
    obtain ⟨c, _, hc_eq⟩ := hA_det X hX t
    exact ⟨c, (constLp_eq_smul_one P c).trans hc_eq.symm⟩
  have hequi_det : Equicontinuous (fun Y : (A '' M_det) ↦
      ⇑(Y.1 : C(Set.Icc (0 : ℝ≥0) 1, Lp ℝ 2 P))) := by
    classical
    let lift : (A '' M_det) → M_det := fun Y ↦ ⟨Classical.choose Y.2, (Classical.choose_spec Y.2).1⟩
    have hcomp_eq : (fun Y : (A '' M_det) ↦ ⇑(Y.1 : C(Set.Icc (0 : ℝ≥0) 1, Lp ℝ 2 P))) =
        (fun X : M_det ↦ ⇑((A X.1 : L2ContinuousAdapted ℱ P 0 1) :
          C(Set.Icc (0 : ℝ≥0) 1, Lp ℝ 2 P))) ∘ lift := by
      funext Y
      exact congrArg (fun Z : L2ContinuousAdapted ℱ P 0 1 ↦ ⇑(Z : C(Set.Icc (0 : ℝ≥0) 1, Lp ℝ 2 P)))
        (Classical.choose_spec Y.2).2.symm
    rw [hcomp_eq]
    exact (equicontinuous_sdeOperator_of_bound hW hc zero_le_one 0 hh₀ hf_meas measurable_const
      (by norm_num) hd M_det).comp lift
  have hAM_compact : IsCompact (closure (A '' M_det)) :=
    arzelaAscoli_adapted_repaired (A '' M_det) hequi_det fun t ↦ by
      let K : Set (Lp ℝ 2 P) := (fun c : ℝ ↦ c • constLp P 1) '' Set.Icc (-1 / 4 : ℝ) (1 / 4)
      have hK_comp : IsCompact K :=
        isCompact_Icc.image (continuous_id.smul continuous_const)
      refine hK_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK_comp.isClosed)
      rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
      obtain ⟨c, hc_mem, hc_eq⟩ := hA_det X hX t
      exact ⟨c, hc_mem, hc_eq.symm⟩
  have hA_comp : IsCompactOperatorOn M_det A := by
    rw [isCompactOperatorOn_iff]
    exact ⟨(continuous_sdeOperator_of_bound hW hc 0 1 0 hh₀ hf_meas hf_cont measurable_const
        (fun _ _ _ ↦ continuous_const) hd).continuousOn,
      fun S hSM _ ↦ hAM_compact.of_isClosed_subset isClosed_closure
        (closure_mono (Set.image_mono hSM))⟩
  obtain ⟨X, hXM, hX_fix⟩ := schauder_fixed_point
    ((isBounded_sdeBall ℱ P 0 1 1).subset Set.inter_subset_left)
    hM_closed hM_conv hM_ne hA_comp hA_maps_det
  have hf_mem : MemLp (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 ((toL2Adapted X).rep p.1 p.2)) 2
      (prodIntervalMeasure P 0 1) :=
    memLp_nemytskii_of_bound (P := P) hf_meas (toL2Adapted X).isStronglyPredictable_rep
      fun s hs ω x ↦ (hd s hs ω x).1
  have hσ_mem : MemLp (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 ((toL2Adapted X).rep p.1 p.2)) 2
      (prodIntervalMeasure P 0 1) :=
    memLp_nemytskii_of_bound (P := P) measurable_const (toL2Adapted X).isStronglyPredictable_rep
      fun s hs ω x ↦ (hd s hs ω x).2
  exact ⟨hf_cont, hd, hball, fun _ L ↦ nonLipschitzDrift_not_lipschitz L, X, hXM.1,
    isSDESolution_of_isFixedPt hW hc zero_le_one hf_meas measurable_const hX_fix hf_mem hσ_mem⟩

end SchauderExistence

end Papers.arxiv_1211_1249

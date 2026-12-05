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

public import Papers.arxiv_1211_1249.StochasticSpaces

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Predictable Nemytskii Operators on `L2Adapted`

This module constructs and analyzes the predictable Nemytskii composition operator
`nemytskiiL2 F hF_meas : L2Adapted ℱ P a b → L2Adapted ℱ P a b`, proving:
1. Measurability lifting `measurable_predictable_of_borel` and predictability preservation
   `isStronglyPredictable_nemytskii`.
2. Square-integrability criteria under uniform boundedness (`memLp_nemytskii_of_bound`) and
   Lipschitz growth (`memLp_nemytskii_of_lipschitz`).
3. Uniform norm bounds (`norm_nemytskiiL2_sq_le`), Lipschitz slice estimates
   (`norm_nemytskiiL2_sub_sq_Ioc_le`, `norm_nemytskiiL2_sub_sq_le`), and `L²`-continuity for
   bounded Carathéodory coefficients (`continuous_nemytskiiL2_of_bound`).

## Main declarations

* `Papers.arxiv_1211_1249.measurable_predictable_of_borel`
* `Papers.arxiv_1211_1249.isStronglyPredictable_nemytskii`
* `Papers.arxiv_1211_1249.memLp_nemytskii_of_bound`,
  `Papers.arxiv_1211_1249.memLp_nemytskii_of_lipschitz`
* `Papers.arxiv_1211_1249.nemytskiiL2`,
  `Papers.arxiv_1211_1249.nemytskiiL2_eq_mkOfPredictable`,
  `Papers.arxiv_1211_1249.nemytskiiL2_rep_ae`
* `Papers.arxiv_1211_1249.norm_nemytskiiL2_sq_le`,
  `Papers.arxiv_1211_1249.norm_nemytskiiL2_sub_sq_Ioc_le`,
  `Papers.arxiv_1211_1249.norm_nemytskiiL2_sub_sq_le`
* `Papers.arxiv_1211_1249.continuous_nemytskiiL2_of_bound`

## Source correspondence

* `main.tex`: substitution operators `X_s ↦ f(s, X_s)` and
  `X_s ↦ σ(s, X_s)` in Equation (4), Section 3, and Section 4.

## Formalization Notes

* Step 2(a) of Section 3 invokes uniform continuity on a non-compact set `Q` and omits a global
  bound in the state variable; `continuous_nemytskiiL2_of_bound` proves `L²`-continuity directly
  from pointwise continuity in `x` and a uniform bound on `(a, b] × Ω × ℝ`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1211_1249

section Nemytskii

/-- Any jointly Borel measurable deterministic coefficient `g : ℝ≥0 → ℝ → ℝ` induces a jointly
`(ℱ.predictable × borel)`-measurable function `(s, ω, x) ↦ g s x`. -/
theorem measurable_predictable_of_borel {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {g : ℝ≥0 → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g)) :
    Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ g q.1.1 q.2) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact hg.comp ((ℱ.measurable_fst_predictable.comp measurable_fst).prodMk measurable_snd)

/-- Composing a jointly `(ℱ.predictable × borel)`-measurable map with a strongly predictable
process yields a strongly predictable process. -/
theorem isStronglyPredictable_nemytskii {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {F : ℝ≥0 → Ω → ℝ → ℝ}
    (hF_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ F q.1.1 q.1.2 q.2))
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun s ω ↦ F s ω (H s ω)) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (hF_meas.comp (measurable_id.prodMk hH_pred.measurable)).stronglyMeasurable

/-- Square-integrability of `F s ω (H s ω)` on `(a, b] × Ω` when `F` is uniformly bounded. -/
theorem memLp_nemytskii_of_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {a b : ℝ≥0}
    {F : ℝ≥0 → Ω → ℝ → ℝ}
    (hF_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ F q.1.1 q.1.2 q.2))
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H)
    {C : ℝ} (hC : ∀ s ∈ Set.Ioc a b, ∀ ω x, |F s ω x| ≤ C) :
    MemLp (fun p : ℝ≥0 × Ω ↦ F p.1 p.2 (H p.1 p.2)) 2 (prodIntervalMeasure P a b) := by
  have hsm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ F p.1 p.2 (H p.1 p.2))
      (prodIntervalMeasure P a b) :=
    ((isStronglyPredictable_nemytskii hF_meas hH_pred).mono
      ℱ.predictable_le_prod).aestronglyMeasurable
  refine MemLp.of_bound hsm C ?_
  refine (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ≥0 × Ω ↦ ‖F p.1 p.2 (H p.1 p.2)‖ ≤ C)
    (measurableSet_le ((isStronglyPredictable_nemytskii hF_meas hH_pred).measurable.mono
      ℱ.predictable_le_prod le_rfl).norm measurable_const)).mpr ?_
  rw [timeIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun s hs ↦ Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using hC s hs ω (H s ω)

/-- Square-integrability of `F s ω (H s ω)` on `(a, b] × Ω` under a Lipschitz bound and
`MemLp (F · · 0) 2`. -/
theorem memLp_nemytskii_of_lipschitz {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    {F : ℝ≥0 → Ω → ℝ → ℝ}
    (hF_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ F q.1.1 q.1.2 q.2))
    (hF0 : MemLp (fun p : ℝ≥0 × Ω ↦ F p.1 p.2 0) 2 (prodIntervalMeasure P a b))
    {k : ℝ}
    (hF_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |F s ω x - F s ω y| ≤ k * |x - y|)
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H)
    (hH_mem : MemLp (Function.uncurry H) 2 (prodIntervalMeasure P a b)) :
    MemLp (fun p : ℝ≥0 × Ω ↦ F p.1 p.2 (H p.1 p.2)) 2 (prodIntervalMeasure P a b) := by
  have hsm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ F p.1 p.2 (H p.1 p.2))
      (prodIntervalMeasure P a b) :=
    ((isStronglyPredictable_nemytskii hF_meas hH_pred).mono
      ℱ.predictable_le_prod).aestronglyMeasurable
  have hbound : MemLp (fun p : ℝ≥0 × Ω ↦ k * ‖H p.1 p.2‖ + ‖F p.1 p.2 0‖) 2
      (prodIntervalMeasure P a b) := (hH_mem.norm.const_mul k).add hF0.norm
  refine hbound.mono hsm ?_
  by_cases hP : SFinite P
  · refine (Measure.ae_prod_iff_ae_ae
      (p := fun p : ℝ≥0 × Ω ↦ ‖F p.1 p.2 (H p.1 p.2)‖ ≤ ‖k * ‖H p.1 p.2‖ + ‖F p.1 p.2 0‖‖)
      (measurableSet_le
        ((isStronglyPredictable_nemytskii hF_meas hH_pred).measurable.mono
          ℱ.predictable_le_prod le_rfl).norm
        ((((hH_pred.measurable.mono ℱ.predictable_le_prod le_rfl).norm.const_mul k).add
          ((hF_meas.comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))).mono
            ℱ.predictable_le_prod le_rfl).norm)).norm)).mpr ?_
    rw [timeIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun s hs ↦ Eventually.of_forall fun ω ↦ ?_
    have htri : |F s ω (H s ω)| ≤ |F s ω (H s ω) - F s ω 0| + |F s ω 0| := by
      simpa [sub_add_cancel] using abs_add_le (F s ω (H s ω) - F s ω 0) (F s ω 0)
    have hlip0 : |F s ω (H s ω) - F s ω 0| ≤ k * |H s ω| := by
      simpa using hF_lip s hs ω (H s ω) 0
    have hle := htri.trans (add_le_add_left hlip0 _)
    calc ‖F s ω (H s ω)‖ = |F s ω (H s ω)| := Real.norm_eq_abs _
      _ ≤ k * |H s ω| + |F s ω 0| := hle
      _ ≤ ‖k * ‖H s ω‖ + ‖F s ω 0‖‖ := by
          rw [← Real.norm_eq_abs (H s ω), ← Real.norm_eq_abs (F s ω 0)]
          exact Real.le_norm_self _
  · rw [prodIntervalMeasure_def, Measure.prod_eq_zero_of_not_sfinite hP]; simp

/-- Nemytskii operator `X ↦ ((s, ω) ↦ F s ω (X.rep s ω))` on `L2Adapted ℱ P a b`, returning `0`
if the composition fails to lie in `L²(prodIntervalMeasure P a b)`. -/
noncomputable def nemytskiiL2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    (F : ℝ≥0 → Ω → ℝ → ℝ)
    (hF_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ F q.1.1 q.1.2 q.2))
    (X : L2Adapted ℱ P a b) : L2Adapted ℱ P a b := by
  classical exact
    (if hmem : MemLp (fun p : ℝ≥0 × Ω ↦ F p.1 p.2 (X.rep p.1 p.2)) 2 (prodIntervalMeasure P a b)
    then L2Adapted.mkOfPredictable (fun s ω ↦ F s ω (X.rep s ω))
      (isStronglyPredictable_nemytskii hF_meas X.isStronglyPredictable_rep) hmem
    else 0)

/-- Identification of `nemytskiiL2 F hF_meas X` with `L2Adapted.mkOfPredictable` whenever the
composition is square-integrable. -/
theorem nemytskiiL2_eq_mkOfPredictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    {F : ℝ≥0 → Ω → ℝ → ℝ}
    (hF_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ F q.1.1 q.1.2 q.2))
    (X : L2Adapted ℱ P a b)
    (hmem : MemLp (fun p : ℝ≥0 × Ω ↦ F p.1 p.2 (X.rep p.1 p.2)) 2 (prodIntervalMeasure P a b)) :
    nemytskiiL2 F hF_meas X = L2Adapted.mkOfPredictable (fun s ω ↦ F s ω (X.rep s ω))
      (isStronglyPredictable_nemytskii hF_meas X.isStronglyPredictable_rep) hmem := by
  classical dsimp [nemytskiiL2]; split_ifs with h
  · rfl
  · exact absurd hmem h

/-- Almost-everywhere evaluation of `(nemytskiiL2 F hF_meas X).rep` whenever square-integrable. -/
theorem nemytskiiL2_rep_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    {F : ℝ≥0 → Ω → ℝ → ℝ}
    (hF_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ F q.1.1 q.1.2 q.2))
    (X : L2Adapted ℱ P a b)
    (hmem : MemLp (fun p : ℝ≥0 × Ω ↦ F p.1 p.2 (X.rep p.1 p.2)) 2 (prodIntervalMeasure P a b)) :
    Function.uncurry (nemytskiiL2 F hF_meas X).rep =ᵐ[prodIntervalMeasure P a b]
      fun p : ℝ≥0 × Ω ↦ F p.1 p.2 (X.rep p.1 p.2) := by
  rw [nemytskiiL2_eq_mkOfPredictable hF_meas X hmem]
  exact L2Adapted.rep_mkOfPredictable_ae _ _ hmem

/-- Replacement of `X.rep` by any `prodIntervalMeasure P a b`-a.e. equivalent process inside
`L2Adapted.mkOfPredictable` for `nemytskiiL2`. -/
theorem nemytskiiL2_congr_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    {F : ℝ≥0 → Ω → ℝ → ℝ}
    (hF_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ F q.1.1 q.1.2 q.2))
    (X : L2Adapted ℱ P a b) {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H)
    (hH_ae : Function.uncurry H =ᵐ[prodIntervalMeasure P a b] Function.uncurry X.rep)
    (hmemX : MemLp (fun p : ℝ≥0 × Ω ↦ F p.1 p.2 (X.rep p.1 p.2)) 2 (prodIntervalMeasure P a b)) :
    nemytskiiL2 F hF_meas X = L2Adapted.mkOfPredictable (fun s ω ↦ F s ω (H s ω))
      (isStronglyPredictable_nemytskii hF_meas hH_pred)
      (hmemX.ae_eq (hH_ae.symm.mono fun p hp ↦ by
        change X.rep p.1 p.2 = H p.1 p.2 at hp
        change F p.1 p.2 (X.rep p.1 p.2) = F p.1 p.2 (H p.1 p.2)
        rw [hp])) := by
  have hae_F : (fun p : ℝ≥0 × Ω ↦ F p.1 p.2 (X.rep p.1 p.2)) =ᵐ[prodIntervalMeasure P a b]
      Function.uncurry fun s ω ↦ F s ω (H s ω) :=
    hH_ae.symm.mono fun p hp ↦ by
      change X.rep p.1 p.2 = H p.1 p.2 at hp
      change F p.1 p.2 (X.rep p.1 p.2) = F p.1 p.2 (H p.1 p.2)
      rw [hp]
  have hmemH : MemLp (Function.uncurry fun s ω ↦ F s ω (H s ω)) 2 (prodIntervalMeasure P a b) :=
    hmemX.ae_eq hae_F
  rw [nemytskiiL2_eq_mkOfPredictable hF_meas X hmemX]
  apply Subtype.ext; apply Lp.ext
  exact hmemX.coeFn_toLp.trans (hae_F.trans hmemH.coeFn_toLp.symm)

/-- Squared `L²` norm bound for `nemytskiiL2` when `|F s ω x| ≤ C` on `(a, b] × Ω × ℝ`. -/
theorem norm_nemytskiiL2_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℝ≥0} (hab : a ≤ b)
    {F : ℝ≥0 → Ω → ℝ → ℝ}
    (hF_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ F q.1.1 q.1.2 q.2))
    (X : L2Adapted ℱ P a b)
    {C : ℝ} (_hC0 : 0 ≤ C) (hC : ∀ s ∈ Set.Ioc a b, ∀ ω x, |F s ω x| ≤ C) :
    ‖nemytskiiL2 F hF_meas X‖ ^ 2 ≤ ((b : ℝ) - (a : ℝ)) * C ^ 2 := by
  have hmem : MemLp (Function.uncurry fun s ω ↦ F s ω (X.rep s ω)) 2 (prodIntervalMeasure P a b) :=
    memLp_nemytskii_of_bound (P := P) hF_meas X.isStronglyPredictable_rep hC
  rw [nemytskiiL2_eq_mkOfPredictable hF_meas X hmem, L2Adapted.norm_mkOfPredictable_sq]
  have hae : ∀ᵐ p ∂(prodIntervalMeasure P a b), (F p.1 p.2 (X.rep p.1 p.2)) ^ 2 ≤ C ^ 2 := by
    refine (Measure.ae_prod_iff_ae_ae
      (p := fun p : ℝ≥0 × Ω ↦ (F p.1 p.2 (X.rep p.1 p.2)) ^ 2 ≤ C ^ 2)
      (measurableSet_le
        (((isStronglyPredictable_nemytskii hF_meas X.isStronglyPredictable_rep).measurable.mono
          ℱ.predictable_le_prod le_rfl).pow_const 2) measurable_const)).mpr ?_
    rw [timeIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun s hs ↦ Eventually.of_forall fun ω ↦ ?_
    exact sq_le_sq' (by linarith [abs_le.mp (hC s hs ω (X.rep s ω))])
      (abs_le.mp (hC s hs ω (X.rep s ω))).2
  refine (integral_mono_ae hmem.integrable_sq (integrable_const _) hae).trans_eq ?_
  rw [integral_const, smul_eq_mul, prodIntervalMeasure_def, Measure.real_def,
    ← Set.univ_prod_univ, Measure.prod_prod,
    measure_univ (μ := P), mul_one, ← Measure.real_def, timeIntervalMeasure_real_univ hab, mul_comm]

/-- Slice `L²` Lipschitz bound for `nemytskiiL2` over `(a, t] × Ω` for `t ≤ b`. -/
theorem norm_nemytskiiL2_sub_sq_Ioc_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {a b t : ℝ≥0} (htb : t ≤ b)
    {F : ℝ≥0 → Ω → ℝ → ℝ}
    (hF_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ F q.1.1 q.1.2 q.2))
    (hF0 : MemLp (fun p : ℝ≥0 × Ω ↦ F p.1 p.2 0) 2 (prodIntervalMeasure P a b))
    {k : ℝ}
    (hF_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |F s ω x - F s ω y| ≤ k * |x - y|)
    (X Y : L2Adapted ℱ P a b) :
    ∫ p : ℝ≥0 × Ω,
        ((nemytskiiL2 F hF_meas X).rep p.1 p.2 - (nemytskiiL2 F hF_meas Y).rep p.1 p.2) ^ 2
        ∂(prodIntervalMeasure P a t) ≤
      k ^ 2 * ∫ p : ℝ≥0 × Ω, (X.rep p.1 p.2 - Y.rep p.1 p.2) ^ 2
        ∂(prodIntervalMeasure P a t) := by
  have hmemX := memLp_nemytskii_of_lipschitz hF_meas hF0 hF_lip
    X.isStronglyPredictable_rep X.memLp_rep
  have hmemY := memLp_nemytskii_of_lipschitz hF_meas hF0 hF_lip
    Y.isStronglyPredictable_rep Y.memLp_rep
  have haeX := ae_mono (prodIntervalMeasure_mono_right P htb)
    (nemytskiiL2_rep_ae hF_meas X hmemX)
  have haeY := ae_mono (prodIntervalMeasure_mono_right P htb)
    (nemytskiiL2_rep_ae hF_meas Y hmemY)
  have hae_eq : (fun p : ℝ≥0 × Ω ↦
      ((nemytskiiL2 F hF_meas X).rep p.1 p.2 - (nemytskiiL2 F hF_meas Y).rep p.1 p.2) ^ 2) =ᵐ[
      prodIntervalMeasure P a t]
      fun p ↦ (F p.1 p.2 (X.rep p.1 p.2) - F p.1 p.2 (Y.rep p.1 p.2)) ^ 2 := by
    filter_upwards [haeX, haeY] with p hx hy
    change (nemytskiiL2 F hF_meas X).rep p.1 p.2 = F p.1 p.2 (X.rep p.1 p.2) at hx
    change (nemytskiiL2 F hF_meas Y).rep p.1 p.2 = F p.1 p.2 (Y.rep p.1 p.2) at hy
    rw [hx, hy]
  rw [integral_congr_ae hae_eq]
  have hae_le : ∀ᵐ p ∂(prodIntervalMeasure P a t),
      (F p.1 p.2 (X.rep p.1 p.2) - F p.1 p.2 (Y.rep p.1 p.2)) ^ 2 ≤
        k ^ 2 * (X.rep p.1 p.2 - Y.rep p.1 p.2) ^ 2 := by
    refine (Measure.ae_prod_iff_ae_ae
      (p := fun p : ℝ≥0 × Ω ↦ (F p.1 p.2 (X.rep p.1 p.2) - F p.1 p.2 (Y.rep p.1 p.2)) ^ 2 ≤
        k ^ 2 * (X.rep p.1 p.2 - Y.rep p.1 p.2) ^ 2)
      (measurableSet_le
        ((((isStronglyPredictable_nemytskii hF_meas X.isStronglyPredictable_rep).sub
          (isStronglyPredictable_nemytskii hF_meas Y.isStronglyPredictable_rep)).measurable.mono
          ℱ.predictable_le_prod le_rfl).pow_const 2)
        ((((X.isStronglyPredictable_rep.sub Y.isStronglyPredictable_rep).measurable.mono
          ℱ.predictable_le_prod le_rfl).pow_const 2).const_mul _))).mpr ?_
    rw [timeIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun s hs ↦ Eventually.of_forall fun ω ↦ ?_
    have hdiff := hF_lip s ⟨hs.1, hs.2.trans htb⟩ ω (X.rep s ω) (Y.rep s ω)
    calc (F s ω (X.rep s ω) - F s ω (Y.rep s ω)) ^ 2
        = |F s ω (X.rep s ω) - F s ω (Y.rep s ω)| ^ 2 := (sq_abs _).symm
      _ ≤ (k * |X.rep s ω - Y.rep s ω|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      _ = k ^ 2 * (X.rep s ω - Y.rep s ω) ^ 2 := by rw [mul_pow, sq_abs]
  have hint_lhs : Integrable (fun p : ℝ≥0 × Ω ↦
      (F p.1 p.2 (X.rep p.1 p.2) - F p.1 p.2 (Y.rep p.1 p.2)) ^ 2)
      (prodIntervalMeasure P a t) :=
    ((hmemX.sub hmemY).mono_measure (prodIntervalMeasure_mono_right P htb)).integrable_sq
  have hint_rhs : Integrable (fun p : ℝ≥0 × Ω ↦ k ^ 2 * (X.rep p.1 p.2 - Y.rep p.1 p.2) ^ 2)
      (prodIntervalMeasure P a t) :=
    ((X.memLp_rep.sub Y.memLp_rep).mono_measure
      (prodIntervalMeasure_mono_right P htb)).integrable_sq.const_mul _
  exact (integral_mono_ae hint_lhs hint_rhs hae_le).trans_eq (integral_const_mul _ _)

/-- Full-interval Lipschitz bound `‖nemytskiiL2 F hF_meas X - nemytskiiL2 F hF_meas Y‖ ≤ k *
‖X - Y‖`. -/
theorem norm_nemytskiiL2_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {a b : ℝ≥0}
    {F : ℝ≥0 → Ω → ℝ → ℝ}
    (hF_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ F q.1.1 q.1.2 q.2))
    (hF0 : MemLp (fun p : ℝ≥0 × Ω ↦ F p.1 p.2 0) 2 (prodIntervalMeasure P a b))
    {k : ℝ} (hk : 0 ≤ k)
    (hF_lip : ∀ s ∈ Set.Ioc a b, ∀ ω x y, |F s ω x - F s ω y| ≤ k * |x - y|)
    (X Y : L2Adapted ℱ P a b) :
    ‖nemytskiiL2 F hF_meas X - nemytskiiL2 F hF_meas Y‖ ≤ k * ‖X - Y‖ := by
  have hsq : ‖(nemytskiiL2 F hF_meas X : Lp ℝ 2 (prodIntervalMeasure P a b)) -
      (nemytskiiL2 F hF_meas Y : Lp ℝ 2 (prodIntervalMeasure P a b))‖ ^ 2 ≤
      (k * ‖(X : Lp ℝ 2 (prodIntervalMeasure P a b)) -
        (Y : Lp ℝ 2 (prodIntervalMeasure P a b))‖) ^ 2 := by
    rw [← norm_lp_sub_sq_eq (nemytskiiL2 F hF_meas X).ae_eq_rep
        (nemytskiiL2 F hF_meas Y).ae_eq_rep, mul_pow, ← norm_lp_sub_sq_eq X.ae_eq_rep Y.ae_eq_rep]
    exact norm_nemytskiiL2_sub_sq_Ioc_le le_rfl hF_meas hF0 hF_lip X Y
  change ‖(nemytskiiL2 F hF_meas X : Lp ℝ 2 (prodIntervalMeasure P a b)) -
      (nemytskiiL2 F hF_meas Y : Lp ℝ 2 (prodIntervalMeasure P a b))‖ ≤
    k * ‖(X : Lp ℝ 2 (prodIntervalMeasure P a b)) - (Y : Lp ℝ 2 (prodIntervalMeasure P a b))‖
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hk (norm_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

private lemma tendsto_of_subseq_tendsto {E : Type*} [MetricSpace E]
    (u : ℕ → E) (a : E)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ u (φ (ψ k))) atTop (𝓝 a)) :
    Tendsto u atTop (𝓝 a) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ N : ℕ, ∃ n ≥ N, ε ≤ dist (u n) a := fun N ↦ hfreq N
  choose next hnext_ge hnext_dist using hex
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ acc ↦ next (acc + 1))
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hnext_ge (φ k + 1))
  have hdist : ∀ k, ε ≤ dist (u (φ k)) a := fun k ↦ by
    cases k with
    | zero => exact hnext_dist 0
    | succ k => exact hnext_dist (φ k + 1)
  obtain ⟨ψ, _, hlim⟩ := h φ hφ
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  exact absurd (hdist (ψ K)) (not_le_of_gt (hK K le_rfl))

/-- Continuity of the bounded Carathéodory Nemytskii operator `nemytskiiL2 F hF_meas` on
`L2Adapted ℱ P a b`. -/
theorem continuous_nemytskiiL2_of_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {a b : ℝ≥0}
    {F : ℝ≥0 → Ω → ℝ → ℝ}
    (hF_meas : Measurable[ℱ.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × ℝ ↦ F q.1.1 q.1.2 q.2))
    (hF_cont : ∀ s ∈ Set.Ioc a b, ∀ ω, Continuous (F s ω))
    {C : ℝ} (hC : ∀ s ∈ Set.Ioc a b, ∀ ω x, |F s ω x| ≤ C) :
    Continuous (nemytskiiL2 F hF_meas (P := P) (a := a) (b := b)) := by
  rw [continuous_iff_seqContinuous]; intro X X₀ hX
  refine tendsto_of_subseq_tendsto _ _ fun φ hφ ↦ ?_
  have hLp : Tendsto (fun k ↦ (X (φ k) : Lp ℝ 2 (prodIntervalMeasure P a b))) atTop
      (𝓝 (X₀ : Lp ℝ 2 (prodIntervalMeasure P a b))) :=
    (continuous_subtype_val.tendsto _).comp (hX.comp hφ.tendsto_atTop)
  obtain ⟨ψ, hψ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
  have hae_rep : ∀ᵐ p ∂prodIntervalMeasure P a b,
      Tendsto (fun k ↦ (X (φ (ψ k))).rep p.1 p.2) atTop (𝓝 (X₀.rep p.1 p.2)) := by
    have hall : ∀ᵐ p ∂prodIntervalMeasure P a b,
        ∀ k, (X (φ (ψ k))).rep p.1 p.2 = (X (φ (ψ k)) : Lp ℝ 2 (prodIntervalMeasure P a b)) p :=
      ae_all_iff.mpr fun k ↦ (X (φ (ψ k))).ae_eq_rep
    filter_upwards [hae, hall, X₀.ae_eq_rep] with p hlim hk h0
    have heq : (fun k ↦ (X (φ (ψ k))).rep p.1 p.2) =
        fun k ↦ (X (φ (ψ k)) : Lp ℝ 2 (prodIntervalMeasure P a b)) p := funext hk
    rw [heq, show X₀.rep p.1 p.2 = (X₀ : Lp ℝ 2 (prodIntervalMeasure P a b)) p from h0]
    exact hlim
  have hmem_k : ∀ k, MemLp (fun p : ℝ≥0 × Ω ↦ F p.1 p.2 ((X (φ (ψ k))).rep p.1 p.2)) 2
      (prodIntervalMeasure P a b) :=
    fun k ↦ memLp_nemytskii_of_bound (P := P) hF_meas (X (φ (ψ k))).isStronglyPredictable_rep hC
  have hmem_0 : MemLp (fun p : ℝ≥0 × Ω ↦ F p.1 p.2 (X₀.rep p.1 p.2)) 2
      (prodIntervalMeasure P a b) :=
    memLp_nemytskii_of_bound (P := P) hF_meas X₀.isStronglyPredictable_rep hC
  have hae_in : ∀ᵐ p ∂prodIntervalMeasure P a b, p.1 ∈ Set.Ioc a b := by
    change ∀ᵐ p : ℝ≥0 × Ω ∂(timeIntervalMeasure a b).prod P, p.1 ∈ Set.Ioc a b
    rw [Measure.ae_prod_iff_ae_ae
      (measurableSet_Ioc.preimage measurable_fst), timeIntervalMeasure_def,
      ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun _ hs ↦ Eventually.of_forall fun _ ↦ hs
  have hae_Fk : ∀ᵐ p ∂prodIntervalMeasure P a b, ∀ k,
      ((nemytskiiL2 F hF_meas (X (φ (ψ k)))).rep p.1 p.2 -
        (nemytskiiL2 F hF_meas X₀).rep p.1 p.2) ^ 2 =
      (F p.1 p.2 ((X (φ (ψ k))).rep p.1 p.2) - F p.1 p.2 (X₀.rep p.1 p.2)) ^ 2 := by
    have h1 := ae_all_iff.mpr fun k ↦ nemytskiiL2_rep_ae hF_meas (X (φ (ψ k))) (hmem_k k)
    filter_upwards [h1, nemytskiiL2_rep_ae hF_meas X₀ hmem_0] with p hk h0 k
    have hkp := hk k
    change (nemytskiiL2 F hF_meas (X (φ (ψ k)))).rep p.1 p.2 =
      F p.1 p.2 ((X (φ (ψ k))).rep p.1 p.2) at hkp
    change (nemytskiiL2 F hF_meas X₀).rep p.1 p.2 = F p.1 p.2 (X₀.rep p.1 p.2) at h0
    rw [hkp, h0]
  have hbound : ∀ k, ∀ᵐ p ∂prodIntervalMeasure P a b,
      ‖(F p.1 p.2 ((X (φ (ψ k))).rep p.1 p.2) - F p.1 p.2 (X₀.rep p.1 p.2)) ^ 2‖ ≤
        (2 * C) ^ 2 := fun k ↦ by
    filter_upwards [hae_in] with ⟨s, ω⟩ hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have habs : |F s ω ((X (φ (ψ k))).rep s ω) - F s ω (X₀.rep s ω)| ≤ 2 * C :=
      (abs_sub _ _).trans (by linarith [hC s hs ω ((X (φ (ψ k))).rep s ω), hC s hs ω (X₀.rep s ω)])
    exact sq_le_sq' (by linarith [abs_le.mp habs]) (abs_le.mp habs).2
  have hlim_sq : Tendsto (fun k ↦
      ‖nemytskiiL2 F hF_meas (X (φ (ψ k))) - nemytskiiL2 F hF_meas X₀‖ ^ 2) atTop (𝓝 0) := by
    have hnorm_eq : ∀ k, ‖nemytskiiL2 F hF_meas (X (φ (ψ k))) - nemytskiiL2 F hF_meas X₀‖ ^ 2 =
        ∫ p : ℝ≥0 × Ω,
          (F p.1 p.2 ((X (φ (ψ k))).rep p.1 p.2) - F p.1 p.2 (X₀.rep p.1 p.2)) ^ 2
          ∂(prodIntervalMeasure P a b) := fun k ↦ by
      have hsub := norm_lp_sub_sq_eq (nemytskiiL2 F hF_meas (X (φ (ψ k)))).ae_eq_rep
        (nemytskiiL2 F hF_meas X₀).ae_eq_rep
      change ‖(nemytskiiL2 F hF_meas (X (φ (ψ k))) : Lp ℝ 2 (prodIntervalMeasure P a b)) -
          (nemytskiiL2 F hF_meas X₀ : Lp ℝ 2 (prodIntervalMeasure P a b))‖ ^ 2 = _
      rw [← hsub]
      exact integral_congr_ae (hae_Fk.mono fun p hp ↦ hp k)
    simp_rw [hnorm_eq]
    have hf_meas : ∀ k, AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦
        (F p.1 p.2 ((X (φ (ψ k))).rep p.1 p.2) - F p.1 p.2 (X₀.rep p.1 p.2)) ^ 2)
        (prodIntervalMeasure P a b) := fun k ↦
      ((hmem_k k).aestronglyMeasurable.sub hmem_0.aestronglyMeasurable).pow 2
    have hlim_ae : ∀ᵐ p ∂prodIntervalMeasure P a b, Tendsto (fun k ↦
        (F p.1 p.2 ((X (φ (ψ k))).rep p.1 p.2) - F p.1 p.2 (X₀.rep p.1 p.2)) ^ 2) atTop (𝓝 0) := by
      filter_upwards [hae_rep, hae_in] with ⟨s, ω⟩ hlim hs
      have hc : Tendsto (fun k ↦ F s ω ((X (φ (ψ k))).rep s ω)) atTop
          (𝓝 (F s ω (X₀.rep s ω))) := ((hF_cont s hs ω).continuousAt.tendsto).comp hlim
      simpa using ((hc.sub (tendsto_const_nhds (x := F s ω (X₀.rep s ω)))).pow 2)
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * C) ^ 2)
      hf_meas (integrable_const _) hbound hlim_ae
  refine ⟨ψ, hψ, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Continuous.tendsto Real.continuous_sqrt 0).comp hlim_sq

end Nemytskii

end Papers.arxiv_1211_1249

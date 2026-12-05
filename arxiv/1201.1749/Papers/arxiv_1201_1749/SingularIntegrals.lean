module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Operator Covariant
   Transform and Local Principle", arXiv:1201.1749 (v1), https://arxiv.org/abs/1201.1749, DOI:
   https://doi.org/10.1088/1751-8113/45/24/244022. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1201_1749.HomogeneousConvolution
public import Papers.arxiv_1201_1749.LocalOperatorsEnvelope
public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund
public import PaperLib.Analysis.IntegralEquation.Compact
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.Fourier.RieszTransform.Kernel
public import TauCeti.MeasureTheory.Function.Lp.Operator.Multiplication

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# The 1D Hilbert Transform and Simonenko's Generalized Singular Integrals

Formalization of lines 684–703 of Section 4 (`\label{sec:local-invar}`) of Vladimir V. Kisil,
*Operator Covariant Transform and Local Principle* (`arXiv:1201.1749v1`): the 1D Hilbert transform
on `L²(ℝ)` as a canonical homogeneous shift-invariant singular integral, and Simonenko's definition
and algebra of generalized singular integrals.

## Main declarations

* `Papers.«arxiv-1201.1749».HomogeneousLocalization.hilbertOp1D`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.hilbertOp1D_comp_self`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.adjoint_hilbertOp1D`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.not_isLocalType_hilbertOp1D`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.hilbertOp1DEuclid`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.isShiftInvariant_hilbertOp1DEuclid`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.isHomogeneous_hilbertOp1DEuclid`,
  `hilbertOp1DEuclid` generalized singular integral (`isCompactLocalType_hilbertOp1DEuclid` /
  `isCompactGeneralizedSingularIntegral_hilbertOp1DEuclid`),
  and compact-pair separation `isCompactOperator_proj_comp_hilbertOp1D_comp_proj_of_isCompact`:
  the 1D Hilbert transform via `TauCeti.rieszTransform ℂ (1 : ℝ)`, its involutive skew-adjointness,
  transport to `Lp ℂ 2 (haarMeasure (Multiplicative (Fin 1 → ℝ)))` as a homogeneous
  shift-invariant `IsCompactGeneralizedSingularIntegral`, compactness between disjoint compact
  sets, and non-compactness between `(-∞, -1]` and `[1, ∞)`.
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.IsCompactLocalType`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.IsGeneralizedSingularIntegral`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.IsCompactGeneralizedSingularIntegral`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.scalarMulOp`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.isGeneralizedSingularIntegral_mulLp`:
  Simonenko's generalized singular integrals (lines 698–703), algebra closure laws, and the
  continuous-multiplication witness via `BoundedContinuousFunction.mulLp`.

## Source correspondence

* `localisation-covariant.tex` (`\label{sec:local-invar}`,
  lines 684–703): Euclidean singular integrals (lines 684–686) and Definition of generalized
  singular integrals (lines 698–703).

## Formalization notes

* **Non-compact separation in Simonenko's `IsLocalType` on `ℝ` (`not_isLocalType_hilbertOp1D`)**:
  although `P_{F₁} ∘ H ∘ P_{F₂}` is compact for any two disjoint *compact* sets `F₁, F₂ ⊆ ℝ`
  (`isCompactOperator_proj_comp_hilbertOp1D_comp_proj_of_isCompact`), for the disjoint closed
  non-compact half-lines `F₁ = [1, ∞)` and `F₂ = (-∞, -1]` the off-diagonal block
  `P_{[1, ∞)} ∘ H ∘ P_{(-∞, -1]}` has a uniformly separated orthonormal image sequence and fails to
  be compact (`not_isLocalType_hilbertOp1D`), confirming why `IsCompactLocalType` is required on
  non-compact groups.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise Topology InnerProductSpace

namespace Papers.arxiv_1201_1749.HomogeneousLocalization

open CovariantTransform SimonenkoLocal

/-! ### 3. The 1D Hilbert transform as a canonical singular integral (lines 684–686) -/

section HilbertTransform1D

/-- The 1D Hilbert transform `H` on `Lp ℂ 2 (volume : Measure ℝ)`, realized via
`TauCeti.rieszTransform ℂ (1 : ℝ)` (whose kernel is `(π z)⁻¹`). -/
noncomputable def hilbertOp1D :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  TauCeti.rieszTransform ℂ (1 : ℝ)

/-- Definitional unfolding of `hilbertOp1D`. -/
theorem hilbertOp1D_def : hilbertOp1D = TauCeti.rieszTransform ℂ (1 : ℝ) := rfl

/-- `hilbertOp1D` has operator norm at most `1`. -/
theorem norm_hilbertOp1D_le : ‖hilbertOp1D‖ ≤ 1 := by
  simpa [hilbertOp1D_def] using TauCeti.norm_rieszTransform_le (F := ℂ) (1 : ℝ)

/-- Skew-involution `H ∘L H = -1` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem hilbertOp1D_comp_self : hilbertOp1D.comp hilbertOp1D = -1 := by
  simpa [hilbertOp1D_def, MeasureTheory.hilbertTransform_def, ContinuousLinearMap.one_def] using
    MeasureTheory.hilbertTransform_comp_hilbertTransform

/-- The Hilbert-space adjoint of `hilbertOp1D` is `-hilbertOp1D`. -/
theorem adjoint_hilbertOp1D : ContinuousLinearMap.adjoint hilbertOp1D = -hilbertOp1D :=
  TauCeti.adjoint_rieszTransform (E := ℝ) (F := ℂ) (1 : ℝ)

/-- Between any two disjoint compact subsets `F₁, F₂ ⊆ ℝ`, `P_{F₁} ∘L H ∘L P_{F₂}` is a compact
Hilbert–Schmidt integral operator. -/
theorem isCompactOperator_proj_comp_hilbertOp1D_comp_proj_of_isCompact
    {F₁ F₂ : Set ℝ} (hF₁ : IsCompact F₁) (hF₂ : IsCompact F₂) (hdisj : Disjoint F₁ F₂) :
    IsCompactOperator
      ((indicatorProjLp volume 2 ℂ F₁ hF₁.isClosed.measurableSet).comp
        (hilbertOp1D.comp (indicatorProjLp volume 2 ℂ F₂ hF₂.isClosed.measurableSet))) := by
  classical
  by_cases h1e : F₁ = ∅
  · subst h1e
    rw [indicatorProjLp_empty, ContinuousLinearMap.zero_comp]
    change IsCompactOperator (0 : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ))
    exact isCompactOperator_zero
  by_cases h2e : F₂ = ∅
  · subst h2e
    rw [indicatorProjLp_empty, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
    change IsCompactOperator (0 : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ))
    exact isCompactOperator_zero
  have hne1 : F₁.Nonempty := Set.nonempty_iff_ne_empty.mpr h1e
  have hne2 : F₂.Nonempty := Set.nonempty_iff_ne_empty.mpr h2e
  obtain ⟨p₀, hp₀, hmin⟩ := (hF₁.prod hF₂).exists_isMinOn (hne1.prod hne2)
    (continuous_fst.sub continuous_snd).norm.continuousOn
  set δ : ℝ := ‖p₀.1 - p₀.2‖
  have hδ_pos : 0 < δ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    exact Set.disjoint_left.mp hdisj hp₀.1 (heq ▸ hp₀.2)
  let k : ℝ × ℝ → ℂ := (F₁ ×ˢ F₂).indicator
    (fun p : ℝ × ℝ ↦ ((TauCeti.rieszKernel (1 : ℝ) (p.1 - p.2) : ℝ) : ℂ))
  have hk_meas : AEStronglyMeasurable k (volume.prod volume) := by
    have hset : MeasurableSet (F₁ ×ˢ F₂) :=
      hF₁.isClosed.measurableSet.prod hF₂.isClosed.measurableSet
    exact ((Complex.continuous_ofReal.measurable.comp
      ((TauCeti.measurable_rieszKernel (1 : ℝ)).comp
        (measurable_fst.sub measurable_snd))).aestronglyMeasurable).indicator hset
  have hk_bound : ∀ p : ℝ × ℝ, ‖k p‖ ≤ (Real.pi * δ)⁻¹ := by
    intro p
    dsimp only [k]
    by_cases hp : p ∈ F₁ ×ˢ F₂
    · rw [Set.indicator_of_mem hp, Complex.norm_real, MeasureTheory.rieszKernel_real_one,
        Real.norm_eq_abs, abs_inv, abs_mul, abs_of_pos Real.pi_pos]
      have hle : δ ≤ |p.1 - p.2| := hmin hp
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hle Real.pi_pos.le)
    · rw [Set.indicator_of_notMem hp, norm_zero]; positivity
  have hk_memLp : MemLp k 2 (volume.prod volume) := by
    have hset : MeasurableSet (F₁ ×ˢ F₂) :=
      hF₁.isClosed.measurableSet.prod hF₂.isClosed.measurableSet
    have hfin : (volume.prod volume) (F₁ ×ˢ F₂) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top hF₁.measure_lt_top hF₂.measure_lt_top
    have hle_ind : eLpNorm k 2 (volume.prod volume) ≤
        eLpNorm ((F₁ ×ˢ F₂).indicator (fun _ : ℝ × ℝ ↦ (((Real.pi * δ)⁻¹ : ℝ) : ℂ)))
          2 (volume.prod volume) := by
      refine eLpNorm_mono_ae hk_meas (.of_forall fun p ↦ ?_)
      by_cases hp : p ∈ F₁ ×ˢ F₂
      · rw [Set.indicator_of_mem hp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact hk_bound p
      · have hkp : k p = 0 := Set.indicator_of_notMem hp _
        simp [hp, hkp]
    have hbound_eLp : eLpNorm ((F₁ ×ˢ F₂).indicator (fun _ : ℝ × ℝ ↦ (((Real.pi * δ)⁻¹ : ℝ) : ℂ)))
        2 (volume.prod volume) < ⊤ :=
      (memLp_indicator_const 2 hset.nullMeasurableSet _ (Or.inr hfin.ne)).eLpNorm_lt_top
    have hk_lt : eLpNorm k 2 (volume.prod volume) < ⊤ := hle_ind.trans_lt hbound_eLp
    rw [memLp_iff]
    exact hk_lt
  refine MeasureTheory.isCompactOperator_of_ae_eq_integral_of_memLp hk_memLp fun u ↦ ?_
  let u₂ := indicatorProjLp volume 2 ℂ F₂ hF₂.isClosed.measurableSet u
  have hu₂_out : ∀ᵐ y ∂volume, y ∉ F₂ → u₂ y = 0 :=
    (coeFn_indicatorProjLp (𝕜 := ℂ) hF₂.isClosed.measurableSet u).mono fun y hy hy2 ↦ by
      rw [hy, Set.indicator_of_notMem hy2]
  have hriesz := TauCeti.ae_rieszTransform_eq_integral (1 : ℝ) u₂ hF₂ hu₂_out
  filter_upwards [coeFn_indicatorProjLp (𝕜 := ℂ) hF₁.isClosed.measurableSet (hilbertOp1D u₂),
    hriesz] with x hx1 hxr
  change ((indicatorProjLp volume 2 ℂ F₁ hF₁.isClosed.measurableSet (hilbertOp1D u₂) : ℝ → ℂ) x) =
    ∫ y : ℝ, k (x, y) * u y
  rw [hx1]
  by_cases hxF₁ : x ∈ F₁
  · rw [Set.indicator_of_mem hxF₁, hilbertOp1D_def, hxr (Set.disjoint_left.mp hdisj hxF₁)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_indicatorProjLp (𝕜 := ℂ) hF₂.isClosed.measurableSet u] with y hy2
    change (TauCeti.rieszKernel (1 : ℝ) (x - y)) • u₂ y = k (x, y) * u y
    rw [hy2, Complex.real_smul]
    by_cases hyF₂ : y ∈ F₂
    · have hmem : (x, y) ∈ F₁ ×ˢ F₂ := ⟨hxF₁, hyF₂⟩
      simp [k, hmem, hyF₂]
    · have hnmem : (x, y) ∉ F₁ ×ˢ F₂ := fun h ↦ hyF₂ h.2
      simp [k, hnmem, hyF₂]
  · rw [Set.indicator_of_notMem hxF₁]
    symm
    have hzero : (fun y : ℝ ↦ k (x, y) * u y) = fun _ ↦ 0 := by
      ext y
      have hnmem : (x, y) ∉ F₁ ×ˢ F₂ := fun h ↦ hxF₁ h.1
      simp [k, hnmem]
    rw [hzero, integral_zero]

/-- On `ℝ`, `hilbertOp1D` is **not** of local type in the sense of `IsLocalType` (which allows
unbounded disjoint closed sets): for the disjoint closed half-lines `F₁ = [1, ∞)` and
`F₂ = (-∞, -1]`, the off-diagonal block `P_{[1, ∞)} ∘L H ∘L P_{(-∞, -1]}` has a uniformly
separated bounded sequence and is therefore not compact. -/
theorem not_isLocalType_hilbertOp1D : ¬ IsLocalType hilbertOp1D := by
  intro hloc
  let F₁ : Set ℝ := Set.Ici (1 : ℝ)
  let F₂ : Set ℝ := Set.Iic (-1 : ℝ)
  have hF₁c : IsClosed F₁ := isClosed_Ici
  have hF₂c : IsClosed F₂ := isClosed_Iic
  have hdisj : Disjoint F₁ F₂ := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    simp only [F₁, F₂, Set.mem_Ici, Set.mem_Iic] at hx1 hx2; linarith
  let T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (indicatorProjLp volume 2 ℂ F₁ hF₁c.measurableSet).comp
      (hilbertOp1D.comp (indicatorProjLp volume 2 ℂ F₂ hF₂c.measurableSet))
  have hT_comp : IsCompactOperator T :=
    hloc F₁ F₂ hF₁c hF₂c hdisj hF₁c.measurableSet hF₂c.measurableSet
  let J : ℕ → Set ℝ := fun n ↦ Set.Icc (-(2 : ℝ) ^ (n + 1)) (-(2 : ℝ) ^ n)
  let I : ℕ → Set ℝ := fun n ↦ Set.Icc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))
  have hvolJ : ∀ n : ℕ, volume (J n) = ENNReal.ofReal ((2 : ℝ) ^ n) := fun n ↦ by
    simp only [J, Real.volume_Icc]
    congr 1; ring
  have hvolI : ∀ n : ℕ, volume (I n) = ENNReal.ofReal ((2 : ℝ) ^ n) := fun n ↦ by
    simp only [I, Real.volume_Icc]
    congr 1; ring
  have hJ_fin : ∀ n : ℕ, volume (J n) ≠ ⊤ := fun n ↦ by rw [hvolJ]; exact ENNReal.ofReal_ne_top
  have hI_fin : ∀ n : ℕ, volume (I n) ≠ ⊤ := fun n ↦ by rw [hvolI]; exact ENNReal.ofReal_ne_top
  have hJ_sub : ∀ n : ℕ, J n ⊆ F₂ := fun n x hx ↦ by
    simp only [J, F₂, Set.mem_Icc, Set.mem_Iic] at hx ⊢
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith
  have hI_sub : ∀ n : ℕ, I n ⊆ F₁ := fun n x hx ↦ by
    simp only [I, F₁, Set.mem_Icc, Set.mem_Ici] at hx ⊢
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith
  let indJ : ∀ n : ℕ, Lp ℂ 2 (volume : Measure ℝ) := fun n ↦
    indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (J n)) (hJ_fin n) (1 : ℂ)
  let indI : ∀ n : ℕ, Lp ℂ 2 (volume : Measure ℝ) := fun n ↦
    indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (I n)) (hI_fin n) (1 : ℂ)
  let φ : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦
    ((((2 : ℝ) ^ n) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • indJ n
  have hφ_norm : ∀ n : ℕ, ‖φ n‖ = 1 := fun n ↦ by
    dsimp only [φ, indJ]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, Measure.real_def,
      show Set.Icc (-(2 : ℝ) ^ (n + 1)) (-(2 : ℝ) ^ n) = J n from rfl, hvolJ,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, norm_one, one_mul,
      ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
  have hTφ : ∀ n : ℕ, T (φ n) =
      indicatorProjLp volume 2 ℂ F₁ hF₁c.measurableSet (hilbertOp1D (φ n)) := by
    intro n
    dsimp only [T]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    congr 2
    dsimp only [φ, indJ]
    rw [map_smul]
    congr 1
    ext1
    filter_upwards [coeFn_indicatorProjLp (𝕜 := ℂ) hF₂c.measurableSet
        (indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (J n)) (hJ_fin n) (1 : ℂ)),
      indicatorConstLp_coeFn (μ := (volume : Measure ℝ)) (p := 2) (hs := measurableSet_Icc)
        (hμs := hJ_fin n) (c := (1 : ℂ))] with x hx1 hx2
    change (indicatorProjLp volume 2 ℂ F₂ hF₂c.measurableSet
      (indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (J n)) (hJ_fin n) (1 : ℂ)) :
        ℝ → ℂ) x =
      (indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (J n)) (hJ_fin n) (1 : ℂ) :
        ℝ → ℂ) x
    rw [hx1, hx2]
    change F₂.indicator (fun y ↦
      (indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (J n)) (hJ_fin n) (1 : ℂ) :
        ℝ → ℂ) y) x = (J n).indicator (fun _ ↦ (1 : ℂ)) x
    by_cases hxJ : x ∈ J n
    · rw [Set.indicator_of_mem (hJ_sub n hxJ), hx2, Set.indicator_of_mem hxJ]
    · by_cases hxF₂ : x ∈ F₂
      · rw [Set.indicator_of_mem hxF₂, hx2, Set.indicator_of_notMem hxJ]
      · rw [Set.indicator_of_notMem hxF₂, Set.indicator_of_notMem hxJ]
  have hTφ_ae : ∀ n : ℕ, ∀ᵐ x ∂volume, x ∈ F₁ →
      (T (φ n)) x = ((((2 : ℝ) ^ n) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ y in J n, (((Real.pi * (x - y))⁻¹ : ℝ) : ℂ) := by
    intro n
    have hφ_out : ∀ᵐ y ∂volume, y ∉ J n → (φ n) y = 0 := by
      filter_upwards [Lp.coeFn_smul ((((2 : ℝ) ^ n) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) (indJ n),
        indicatorConstLp_coeFn (μ := (volume : Measure ℝ)) (p := 2) (hs := measurableSet_Icc)
          (hμs := hJ_fin n) (c := (1 : ℂ))] with y hy1 hy2 hyJ
      dsimp only [φ]
      rw [hy1, Pi.smul_apply, hy2, Set.indicator_of_notMem hyJ, smul_zero]
    have hriesz := TauCeti.ae_rieszTransform_eq_integral (1 : ℝ) (φ n) isCompact_Icc hφ_out
    filter_upwards [coeFn_indicatorProjLp (𝕜 := ℂ) hF₁c.measurableSet (hilbertOp1D (φ n)),
      hriesz] with x hx1 hxr hxF₁
    rw [hTφ, hx1, Set.indicator_of_mem hxF₁, hilbertOp1D_def,
      hxr (fun hxJ ↦ Set.disjoint_left.mp hdisj hxF₁ (hJ_sub n hxJ))]
    rw [← integral_indicator measurableSet_Icc, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul ((((2 : ℝ) ^ n) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) (indJ n),
      indicatorConstLp_coeFn (μ := (volume : Measure ℝ)) (p := 2) (hs := measurableSet_Icc)
        (hμs := hJ_fin n) (c := (1 : ℂ))] with y hy1 hy2
    change (TauCeti.rieszKernel (1 : ℝ) (x - y)) • (φ n) y = _
    dsimp only [φ]
    rw [hy1, Pi.smul_apply, hy2, Complex.real_smul, MeasureTheory.rieszKernel_real_one]
    by_cases hyJ : y ∈ J n
    · rw [Set.indicator_of_mem hyJ, Set.indicator_of_mem hyJ, smul_eq_mul, mul_one]
      ring
    · rw [Set.indicator_of_notMem hyJ, smul_zero, mul_zero,
        Set.indicator_of_notMem hyJ, mul_zero]
  have hdiag_lb : ∀ n : ℕ,
      (8 * Real.pi)⁻¹ ≤
        ‖indicatorProjLp volume 2 ℂ (I n) measurableSet_Icc (T (φ n))‖ := by
    intro n
    set c : ℝ := ((2 : ℝ) ^ n) ^ (-(1 / 2 : ℝ))
    have hc_pos : 0 < c := by positivity
    have hpt : ∀ᵐ x ∂volume, x ∈ I n →
        (8 * Real.pi)⁻¹ * c ≤
          ‖(indicatorProjLp volume 2 ℂ (I n) measurableSet_Icc (T (φ n))) x‖ := by
      filter_upwards [coeFn_indicatorProjLp (𝕜 := ℂ) measurableSet_Icc (T (φ n)),
        hTφ_ae n] with x hxI hxT hx_in
      rw [hxI, Set.indicator_of_mem hx_in, hxT (hI_sub n hx_in), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le]
      have hint_real : ∫ y in J n, (((Real.pi * (x - y))⁻¹ : ℝ) : ℂ) =
          ((∫ y in J n, (Real.pi * (x - y))⁻¹ : ℝ) : ℂ) := integral_ofReal
      rw [hint_real, Complex.norm_real, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc
        fun y hy ↦ by
          have hx1 : (2 : ℝ) ^ n ≤ x := hx_in.1
          have hy2 : y ≤ -(2 : ℝ) ^ n := hy.2
          have hpos : 0 < x - y := by linarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
          positivity)]
      have hlb_int : (8 * Real.pi)⁻¹ ≤ ∫ y in J n, (Real.pi * (x - y))⁻¹ := by
        calc (8 * Real.pi)⁻¹
          _ = (8 * Real.pi * (2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n := by
              field_simp [Real.pi_ne_zero, show (2 : ℝ) ^ n ≠ 0 by positivity]
          _ = ∫ _ in J n, (8 * Real.pi * (2 : ℝ) ^ n)⁻¹ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, hvolJ,
                ENNReal.toReal_ofReal (by positivity)]
          _ ≤ ∫ y in J n, (Real.pi * (x - y))⁻¹ := by
              have hcont : ContinuousOn (fun y : ℝ ↦ (Real.pi * (x - y))⁻¹) (J n) := by
                intro y hy
                have hpos : 0 < x - y := by
                  have hx1 : (2 : ℝ) ^ n ≤ x := hx_in.1
                  have hy2 : y ≤ -(2 : ℝ) ^ n := hy.2
                  linarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
                exact (((continuous_const.mul
                  (continuous_const.sub continuous_id)).continuousAt).inv₀
                  (mul_ne_zero Real.pi_ne_zero hpos.ne')).continuousWithinAt
              have hint_on : IntegrableOn (fun y : ℝ ↦ (Real.pi * (x - y))⁻¹) (J n) volume :=
                hcont.integrableOn_Icc
              refine setIntegral_mono_on
                (integrableOn_const (hs := hJ_fin n)) hint_on measurableSet_Icc fun y hy ↦ ?_
              have hx1 : (2 : ℝ) ^ n ≤ x := hx_in.1
              have hx2 : x ≤ (2 : ℝ) ^ (n + 1) := hx_in.2
              have hy1 : -(2 : ℝ) ^ (n + 1) ≤ y := hy.1
              have hy2 : y ≤ -(2 : ℝ) ^ n := hy.2
              have hpos : 0 < x - y := by linarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
              have hle : x - y ≤ 8 * (2 : ℝ) ^ n := by
                have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
                linarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
              exact inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
      rw [mul_comm _ c]
      exact mul_le_mul_of_nonneg_left hlb_int hc_pos.le
    let g₀ : Lp ℂ 2 (volume : Measure ℝ) :=
      ((((8 * Real.pi)⁻¹ * c : ℝ) : ℂ)) • indI n
    have hg₀_norm : ‖g₀‖ = (8 * Real.pi)⁻¹ := by
      dsimp only [g₀, indI, c]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, Measure.real_def,
        show Set.Icc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) = I n from rfl, hvolI,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, norm_one, one_mul,
        mul_assoc, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, mul_one]
    have hae_le : ∀ᵐ x ∂volume, ‖g₀ x‖ ≤
        ‖(indicatorProjLp volume 2 ℂ (I n) measurableSet_Icc (T (φ n))) x‖ := by
      filter_upwards [hpt, Lp.coeFn_smul ((((8 * Real.pi)⁻¹ * c : ℝ) : ℂ)) (indI n),
        indicatorConstLp_coeFn (μ := (volume : Measure ℝ)) (p := 2) (hs := measurableSet_Icc)
          (hμs := hI_fin n) (c := (1 : ℂ))] with x hx hsm hind
      change ‖(((((8 * Real.pi)⁻¹ * c : ℝ) : ℂ) • indI n : Lp ℂ 2 volume) x)‖ ≤ _
      rw [hsm, Pi.smul_apply, hind]
      by_cases hx_in : x ∈ I n
      · rw [Set.indicator_of_mem hx_in, smul_eq_mul, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact hx hx_in
      · rw [Set.indicator_of_notMem hx_in, smul_zero, norm_zero]
        exact norm_nonneg _
    rw [← hg₀_norm]
    exact Lp.norm_le_norm_of_ae_le hae_le
  have hoff_ub : ∀ (n m : ℕ), n + 8 ≤ m →
      ‖indicatorProjLp volume 2 ℂ (I m) measurableSet_Icc (T (φ n))‖ ≤ (16 * Real.pi)⁻¹ := by
    intro n m hnm
    set c : ℝ := ((2 : ℝ) ^ n) ^ (-(1 / 2 : ℝ))
    have hc_pos : 0 < c := by positivity
    let B : ℝ := Real.pi⁻¹ * ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹
    have hB_nonneg : 0 ≤ B := by positivity
    have hpt : ∀ᵐ x ∂volume, x ∈ I m →
        ‖(indicatorProjLp volume 2 ℂ (I m) measurableSet_Icc (T (φ n))) x‖ ≤ B := by
      filter_upwards [coeFn_indicatorProjLp (𝕜 := ℂ) measurableSet_Icc (T (φ n)),
        hTφ_ae n] with x hxI hxT hx_in
      rw [hxI, Set.indicator_of_mem hx_in, hxT (hI_sub m hx_in), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le]
      have hint_real : ∫ y in J n, (((Real.pi * (x - y))⁻¹ : ℝ) : ℂ) =
          ((∫ y in J n, (Real.pi * (x - y))⁻¹ : ℝ) : ℂ) := integral_ofReal
      rw [hint_real, Complex.norm_real, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc
        fun y hy ↦ by
          have hx1 : (2 : ℝ) ^ m ≤ x := hx_in.1
          have hy2 : y ≤ -(2 : ℝ) ^ n := hy.2
          have hpos : 0 < x - y := by
            linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity,
              show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
          positivity)]
      have hub_int :
          ∫ y in J n, (Real.pi * (x - y))⁻¹ ≤ (Real.pi * (2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ n := by
        have hcont : ContinuousOn (fun y : ℝ ↦ (Real.pi * (x - y))⁻¹) (J n) := by
          intro y hy
          have hpos : 0 < x - y := by
            have hx1 : (2 : ℝ) ^ m ≤ x := hx_in.1
            have hy2 : y ≤ -(2 : ℝ) ^ n := hy.2
            linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity,
              show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
          exact (((continuous_const.mul (continuous_const.sub continuous_id)).continuousAt).inv₀
            (mul_ne_zero Real.pi_ne_zero hpos.ne')).continuousWithinAt
        have hint_on : IntegrableOn (fun y : ℝ ↦ (Real.pi * (x - y))⁻¹) (J n) volume :=
          hcont.integrableOn_Icc
        calc ∫ y in J n, (Real.pi * (x - y))⁻¹
          _ ≤ ∫ _ in J n, (Real.pi * (2 : ℝ) ^ m)⁻¹ := by
              refine setIntegral_mono_on hint_on
                (integrableOn_const (hs := hJ_fin n)) measurableSet_Icc fun y hy ↦ ?_
              have hx1 : (2 : ℝ) ^ m ≤ x := hx_in.1
              have hy2 : y ≤ -(2 : ℝ) ^ n := hy.2
              have hge : (2 : ℝ) ^ m ≤ x - y := by
                linarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
              exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hge Real.pi_pos.le)
          _ = (Real.pi * (2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ n := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, hvolJ,
                ENNReal.toReal_ofReal (by positivity)]
      have hcb : c * ((Real.pi * (2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ n) = B := by
        dsimp only [c, B]
        rw [mul_inv]
        have hr1 : ((2 : ℝ) ^ n) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) := by
          nth_rw 2 [← Real.rpow_one ((2 : ℝ) ^ n)]
          rw [← Real.rpow_add (by positivity)]
          norm_num
        calc ((2 : ℝ) ^ n) ^ (-(1 / 2 : ℝ)) * (Real.pi⁻¹ * ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ n)
          _ = Real.pi⁻¹ * (((2 : ℝ) ^ n) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ n) * ((2 : ℝ) ^ m)⁻¹ := by
              ring
          _ = Real.pi⁻¹ * ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by rw [hr1]
      exact (mul_le_mul_of_nonneg_left hub_int hc_pos.le).trans_eq hcb
    let g₁ : Lp ℂ 2 (volume : Measure ℝ) := (B : ℂ) • indI m
    have hg₁_norm : ‖g₁‖ =
        Real.pi⁻¹ * ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [g₁, indI, B]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hB_nonneg,
        norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, Measure.real_def,
        show Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)) = I m from rfl, hvolI,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, norm_one, one_mul]
      have hrm : (((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m) ^ (1 / 2 : ℝ)) =
          ((2 : ℝ) ^ m) ^ (-(1 / 2 : ℝ)) := by
        have hm1 : ((2 : ℝ) ^ m)⁻¹ = ((2 : ℝ) ^ m) ^ (-1 : ℝ) :=
          (Real.rpow_neg_one ((2 : ℝ) ^ m)).symm
        rw [hm1, ← Real.rpow_add (by positivity)]
        norm_num
      calc Real.pi⁻¹ * ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ *
              ((2 : ℝ) ^ m) ^ (1 / 2 : ℝ)
        _ = Real.pi⁻¹ * ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) *
              (((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m) ^ (1 / 2 : ℝ)) := by ring
        _ = Real.pi⁻¹ * ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ (-(1 / 2 : ℝ)) := by
            rw [hrm]
    have hae_le : ∀ᵐ x ∂volume,
        ‖(indicatorProjLp volume 2 ℂ (I m) measurableSet_Icc (T (φ n))) x‖ ≤ ‖g₁ x‖ := by
      filter_upwards [hpt, coeFn_indicatorProjLp (𝕜 := ℂ) measurableSet_Icc (T (φ n)),
        Lp.coeFn_smul (B : ℂ) (indI m),
        indicatorConstLp_coeFn (μ := (volume : Measure ℝ)) (p := 2) (hs := measurableSet_Icc)
          (hμs := hI_fin m) (c := (1 : ℂ))] with x hx hxI hsm hind
      change _ ≤ ‖(((B : ℂ) • indI m : Lp ℂ 2 volume) x)‖
      rw [hsm, Pi.smul_apply, hind]
      by_cases hx_in : x ∈ I m
      · rw [Set.indicator_of_mem hx_in, smul_eq_mul, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hB_nonneg]
        exact hx hx_in
      · rw [hxI, Set.indicator_of_notMem hx_in, norm_zero]
        exact norm_nonneg _
    have hnorm_le : ‖indicatorProjLp volume 2 ℂ (I m) measurableSet_Icc (T (φ n))‖ ≤ ‖g₁‖ :=
      Lp.norm_le_norm_of_ae_le hae_le
    refine hnorm_le.trans ?_
    rw [hg₁_norm]
    have hpow_le : ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ (-(1 / 2 : ℝ)) ≤ (16 : ℝ)⁻¹ := by
      have hm_ge : (2 : ℝ) ^ (n + 8) ≤ (2 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num) hnm
      have hm_inv : ((2 : ℝ) ^ m) ^ (-(1 / 2 : ℝ)) ≤ ((2 : ℝ) ^ (n + 8)) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hm_ge (by norm_num)
      calc ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ (-(1 / 2 : ℝ))
        _ ≤ ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (n + 8)) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hm_inv (by positivity)
        _ = ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * (((2 : ℝ) ^ n) * (2 : ℝ) ^ (8 : ℕ)) ^ (-(1 / 2 : ℝ)) := by
            rw [pow_add]
        _ = (((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ n) ^ (-(1 / 2 : ℝ))) *
              ((2 : ℝ) ^ (8 : ℕ)) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
        _ = ((2 : ℝ) ^ (8 : ℕ)) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
        _ = (16 : ℝ)⁻¹ := by
            have h256 : (2 : ℝ) ^ (8 : ℕ) = (16 : ℝ) ^ (2 : ℕ) := by norm_num
            rw [h256, ← Real.rpow_natCast (16 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
            norm_num
    calc Real.pi⁻¹ * ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ (-(1 / 2 : ℝ))
      _ = Real.pi⁻¹ * (((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ Real.pi⁻¹ * (16 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (16 * Real.pi)⁻¹ := by ring
  have hsep : ∀ (a b : ℕ), a ≠ b →
      (16 * Real.pi)⁻¹ ≤ ‖T (φ (8 * a)) - T (φ (8 * b))‖ := by
    have hlt_sep : ∀ (a b : ℕ), a < b →
        (16 * Real.pi)⁻¹ ≤ ‖T (φ (8 * b)) - T (φ (8 * a))‖ := by
      intro a b hab
      let Pm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
        indicatorProjLp volume 2 ℂ (I (8 * b)) measurableSet_Icc
      have h1 : (8 * Real.pi)⁻¹ ≤ ‖Pm (T (φ (8 * b)))‖ := hdiag_lb (8 * b)
      have h2 : ‖Pm (T (φ (8 * a)))‖ ≤ (16 * Real.pi)⁻¹ := hoff_ub (8 * a) (8 * b) (by omega)
      have h3 : ‖Pm (T (φ (8 * b))) - Pm (T (φ (8 * a)))‖ ≤ ‖T (φ (8 * b)) - T (φ (8 * a))‖ := by
        rw [← map_sub]
        exact norm_indicatorProjLp_le measurableSet_Icc _
      have h4 : ‖Pm (T (φ (8 * b)))‖ - ‖Pm (T (φ (8 * a)))‖ ≤
          ‖Pm (T (φ (8 * b))) - Pm (T (φ (8 * a)))‖ := norm_sub_norm_le _ _
      have hdiff : (8 * Real.pi)⁻¹ - (16 * Real.pi)⁻¹ = (16 * Real.pi)⁻¹ := by
        field_simp [Real.pi_ne_zero]; ring
      linarith
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · rw [norm_sub_rev]; exact hlt_sep a b hlt
    · exact absurd rfl hab
    · exact hlt_sep b a hgt
  have hcomp_cl : IsCompact (closure (T '' Metric.closedBall 0 1)) :=
    hT_comp.isCompact_closure_image_closedBall 1
  have hmem_cl : ∀ k : ℕ, T (φ (8 * k)) ∈ closure (T '' Metric.closedBall 0 1) := fun k ↦
    subset_closure ⟨φ (8 * k), by simp [Metric.mem_closedBall, hφ_norm], rfl⟩
  obtain ⟨y, _, ψ, hψ_mono, hψ_lim⟩ := hcomp_cl.tendsto_subseq hmem_cl
  have hcauchy : CauchySeq (fun k : ℕ ↦ T (φ (8 * (ψ k)))) := hψ_lim.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy (16 * Real.pi)⁻¹ (by positivity)
  have hne_idx : ψ N ≠ ψ (N + 1) := (hψ_mono (Nat.lt_succ_self N)).ne
  have hle_N := hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm] at hle_N
  linarith [hsep (ψ N) (ψ (N + 1)) hne_idx]

end HilbertTransform1D

/-! ### 4. Simonenko's generalized singular integrals (lines 698–703) -/

section GeneralizedSingularIntegrals

section CompactLocalType

variable {α 𝕜 E : Type*} [TopologicalSpace α] [MeasurableSpace α]
  {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Compact-pair local-type predicate: `P_{F₁} ∘L A ∘L P_{F₂}` is compact for every pair of
disjoint compact measurable subsets `F₁, F₂`. -/
def IsCompactLocalType (A : Lp E p μ →L[𝕜] Lp E p μ) : Prop :=
  ∀ F₁ F₂ : Set α, IsCompact F₁ → IsCompact F₂ → Disjoint F₁ F₂ →
    ∀ (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂),
      IsCompactOperator ((indicatorProjLp μ p 𝕜 F₁ hF₁).comp
        (A.comp (indicatorProjLp μ p 𝕜 F₂ hF₂)))

/-- Definitional unfolding of `IsCompactLocalType`. -/
theorem isCompactLocalType_def (A : Lp E p μ →L[𝕜] Lp E p μ) :
    IsCompactLocalType A ↔
      ∀ F₁ F₂ : Set α, IsCompact F₁ → IsCompact F₂ → Disjoint F₁ F₂ →
        ∀ (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂),
          IsCompactOperator ((indicatorProjLp μ p 𝕜 F₁ hF₁).comp
            (A.comp (indicatorProjLp μ p 𝕜 F₂ hF₂))) :=
  Iff.rfl

/-- In a `T2Space`, every operator satisfying `IsLocalType` also satisfies `IsCompactLocalType`. -/
theorem isCompactLocalType_of_isLocalType [T2Space α] {A : Lp E p μ →L[𝕜] Lp E p μ}
    (hA : IsLocalType A) : IsCompactLocalType A :=
  fun F₁ F₂ hF₁ hF₂ hdisj hF₁m hF₂m ↦
    hA F₁ F₂ hF₁.isClosed hF₂.isClosed hdisj hF₁m hF₂m

end CompactLocalType

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μG" => HomogeneousGroup.haarMeasure G
local notation "LpG" => Lp E p (HomogeneousGroup.haarMeasure G)

/-- `hilbertOp1D` satisfies `IsCompactLocalType` on `ℝ` (`L²(ℝ)`). -/
theorem isCompactLocalType_hilbertOp1D : IsCompactLocalType hilbertOp1D :=
  fun _ _ hF₁ hF₂ hdisj _ _ ↦
    isCompactOperator_proj_comp_hilbertOp1D_comp_proj_of_isCompact hF₁ hF₂ hdisj

/-- Simonenko's definition (`\S~III.1`, lines 698–703): a bounded operator `A` on
`Lp E p (haarMeasure G)` is a **generalized singular integral** if `A` is of local type and
locally equivalent at every `g : G` to some homogeneous shift-invariant operator `B`. -/
def IsGeneralizedSingularIntegral (A : LpG →L[𝕜] LpG) : Prop :=
  IsLocalType A ∧ ∀ g : G, ∃ B : LpG →L[𝕜] LpG,
    IsHomogeneous B ∧ IsShiftInvariant B ∧ LocallyEquivAt A B g

/-- Definitional unfolding of `IsGeneralizedSingularIntegral`. -/
theorem isGeneralizedSingularIntegral_def (A : LpG →L[𝕜] LpG) :
    IsGeneralizedSingularIntegral A ↔
      IsLocalType A ∧ ∀ g : G, ∃ B : LpG →L[𝕜] LpG,
        IsHomogeneous B ∧ IsShiftInvariant B ∧ LocallyEquivAt A B g :=
  Iff.rfl

/-- Compact-local-type variant of Simonenko's generalized singular integrals, requiring compactness
of off-diagonal blocks `P_{F₁} ∘L A ∘L P_{F₂}` on disjoint compact sets `F₁, F₂`. -/
def IsCompactGeneralizedSingularIntegral (A : LpG →L[𝕜] LpG) : Prop :=
  IsCompactLocalType A ∧ ∀ g : G, ∃ B : LpG →L[𝕜] LpG,
    IsHomogeneous B ∧ IsShiftInvariant B ∧ LocallyEquivAt A B g

/-- Definitional unfolding of `IsCompactGeneralizedSingularIntegral`. -/
theorem isCompactGeneralizedSingularIntegral_def (A : LpG →L[𝕜] LpG) :
    IsCompactGeneralizedSingularIntegral A ↔
      IsCompactLocalType A ∧ ∀ g : G, ∃ B : LpG →L[𝕜] LpG,
        IsHomogeneous B ∧ IsShiftInvariant B ∧ LocallyEquivAt A B g :=
  Iff.rfl

/-- Every generalized singular integral satisfies `IsCompactGeneralizedSingularIntegral`. -/
theorem IsGeneralizedSingularIntegral.isCompactGeneralizedSingularIntegral
    {A : LpG →L[𝕜] LpG} (hA : IsGeneralizedSingularIntegral A) :
    IsCompactGeneralizedSingularIntegral A := by
  have : T2Space G := HomogeneousGroup.t2Space G
  exact ⟨isCompactLocalType_of_isLocalType hA.1, hA.2⟩

/-- Every homogeneous shift-invariant operator of local type is a generalized singular integral. -/
theorem isGeneralizedSingularIntegral_of_isHomogeneous_isShiftInvariant
    {A : LpG →L[𝕜] LpG} (hloc : IsLocalType A) (hhom : IsHomogeneous A)
    (hshift : IsShiftInvariant A) : IsGeneralizedSingularIntegral A :=
  ⟨hloc, fun g ↦ ⟨A, hhom, hshift, locallyEquivAt_refl A g⟩⟩

/-- Every homogeneous shift-invariant operator of compact local type is a compact generalized
singular integral. -/
theorem isCompactGeneralizedSingularIntegral_of_isHomogeneous_isShiftInvariant
    {A : LpG →L[𝕜] LpG} (hloc : IsCompactLocalType A) (hhom : IsHomogeneous A)
    (hshift : IsShiftInvariant A) : IsCompactGeneralizedSingularIntegral A :=
  ⟨hloc, fun g ↦ ⟨A, hhom, hshift, locallyEquivAt_refl A g⟩⟩

/-- The zero operator is a generalized singular integral. -/
theorem isGeneralizedSingularIntegral_zero :
    IsGeneralizedSingularIntegral (0 : LpG →L[𝕜] LpG) :=
  isGeneralizedSingularIntegral_of_isHomogeneous_isShiftInvariant
    isLocalType_zero isHomogeneous_zero isShiftInvariant_zero

/-- The identity operator is a generalized singular integral. -/
theorem isGeneralizedSingularIntegral_one :
    IsGeneralizedSingularIntegral (1 : LpG →L[𝕜] LpG) :=
  isGeneralizedSingularIntegral_of_isHomogeneous_isShiftInvariant
    isLocalType_one isHomogeneous_one isShiftInvariant_one

/-- Every compact operator is a generalized singular integral (locally equivalent to `0` at every
point `g : G`). -/
theorem isGeneralizedSingularIntegral_of_isCompactOperator {K : LpG →L[𝕜] LpG}
    (hK : IsCompactOperator K) : IsGeneralizedSingularIntegral K :=
  ⟨isLocalType_of_isCompactOperator hK, fun g ↦
    ⟨0, isHomogeneous_zero, isShiftInvariant_zero, by
      rw [← sub_zero K] at hK
      exact locallyEquivAt_of_isCompactOperator_sub hK g⟩⟩

/-- Generalized singular integrals are closed under addition. -/
theorem isGeneralizedSingularIntegral_add {A B : LpG →L[𝕜] LpG}
    (hA : IsGeneralizedSingularIntegral A) (hB : IsGeneralizedSingularIntegral B) :
    IsGeneralizedSingularIntegral (A + B) := by
  refine ⟨isLocalType_add hA.1 hB.1, fun g ↦ ?_⟩
  obtain ⟨A₀, hA₀h, hA₀s, hA₀e⟩ := hA.2 g
  obtain ⟨B₀, hB₀h, hB₀s, hB₀e⟩ := hB.2 g
  exact ⟨A₀ + B₀, isHomogeneous_add hA₀h hB₀h, isShiftInvariant_add hA₀s hB₀s,
    locallyEquivAt_add hA₀e hB₀e⟩

/-- Generalized singular integrals are closed under negation. -/
theorem isGeneralizedSingularIntegral_neg {A : LpG →L[𝕜] LpG}
    (hA : IsGeneralizedSingularIntegral A) :
    IsGeneralizedSingularIntegral (-A) := by
  refine ⟨isLocalType_neg hA.1, fun g ↦ ?_⟩
  obtain ⟨A₀, hA₀h, hA₀s, hA₀e⟩ := hA.2 g
  exact ⟨-A₀, isHomogeneous_neg hA₀h, isShiftInvariant_neg hA₀s, locallyEquivAt_neg hA₀e⟩

/-- Generalized singular integrals are closed under subtraction. -/
theorem isGeneralizedSingularIntegral_sub {A B : LpG →L[𝕜] LpG}
    (hA : IsGeneralizedSingularIntegral A) (hB : IsGeneralizedSingularIntegral B) :
    IsGeneralizedSingularIntegral (A - B) := by
  rw [sub_eq_add_neg]
  exact isGeneralizedSingularIntegral_add hA (isGeneralizedSingularIntegral_neg hB)

/-- Generalized singular integrals are closed under scalar multiplication. -/
theorem isGeneralizedSingularIntegral_smul (c : 𝕜) {A : LpG →L[𝕜] LpG}
    (hA : IsGeneralizedSingularIntegral A) :
    IsGeneralizedSingularIntegral (c • A) := by
  refine ⟨isLocalType_smul hA.1 c, fun g ↦ ?_⟩
  obtain ⟨A₀, hA₀h, hA₀s, hA₀e⟩ := hA.2 g
  exact ⟨c • A₀, isHomogeneous_smul c hA₀h, isShiftInvariant_smul c hA₀s,
    locallyEquivAt_smul hA₀e c⟩

/-- Generalized singular integrals are closed under operator composition. -/
theorem isGeneralizedSingularIntegral_comp {A B : LpG →L[𝕜] LpG}
    (hA : IsGeneralizedSingularIntegral A) (hB : IsGeneralizedSingularIntegral B) :
    IsGeneralizedSingularIntegral (A.comp B) := by
  have : T2Space G := HomogeneousGroup.t2Space G
  have : LocallyCompactSpace G := HomogeneousGroup.locallyCompactSpace G
  have : SecondCountableTopology G := HomogeneousGroup.secondCountableTopology G
  have : OpensMeasurableSpace G := BorelSpace.opensMeasurable
  have : NormalSpace G := NormalSpace.of_regularSpace_secondCountableTopology
  refine ⟨isLocalType_comp hA.1 hB.1, fun g ↦ ?_⟩
  obtain ⟨A₀, hA₀h, hA₀s, hA₀e⟩ := hA.2 g
  obtain ⟨B₀, hB₀h, hB₀s, hB₀e⟩ := hB.2 g
  exact ⟨A₀.comp B₀, isHomogeneous_comp hA₀h hB₀h, isShiftInvariant_comp hA₀s hB₀s,
    locallyEquivAt_comp hA₀e hB₀e (Or.inl hA.1) (Or.inl hB.1)⟩

/-- Invariance of `IsGeneralizedSingularIntegral` modulo compact operators. -/
theorem isGeneralizedSingularIntegral_of_sub_isCompactOperator {A B : LpG →L[𝕜] LpG}
    (hB : IsGeneralizedSingularIntegral B) (hK : IsCompactOperator (A - B)) :
    IsGeneralizedSingularIntegral A := by
  have heq : A = (A - B) + B := (sub_add_cancel A B).symm
  rw [heq]
  exact isGeneralizedSingularIntegral_add (isGeneralizedSingularIntegral_of_isCompactOperator hK) hB

/-- Lift a bounded continuous scalar function `F : G →ᵇ ℂ` to an operator-valued bounded
continuous function `G →ᵇ (ℂ →L[ℂ] ℂ)` acting by left scalar multiplication. -/
noncomputable def scalarMulOp (F : G →ᵇ ℂ) : G →ᵇ (ℂ →L[ℂ] ℂ) :=
  (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).compLeftContinuousBounded G F

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] in
@[simp, grind =]
theorem scalarMulOp_apply (F : G →ᵇ ℂ) (x : G) (w : ℂ) :
    scalarMulOp F x w = F x * w := rfl

/-- Multiplication by any bounded continuous scalar function `F : G →ᵇ ℂ` on `Lp ℂ p μG`
(`1 ≤ p < ∞`) is a generalized singular integral, locally equivalent at every `g : G` to
`(F g) • 1`. -/
theorem isGeneralizedSingularIntegral_mulLp (hp : p ≠ ∞) (F : G →ᵇ ℂ) :
    IsGeneralizedSingularIntegral ((scalarMulOp F).mulLp μG p hp) := by
  have : T2Space G := HomogeneousGroup.t2Space G
  have hloc : IsLocalType ((scalarMulOp F).mulLp μG p hp) := isLocalType_mulLp hp (scalarMulOp F)
  refine ⟨hloc, fun g ↦ ⟨(F g) • (1 : Lp ℂ p μG →L[ℂ] Lp ℂ p μG),
    isHomogeneous_smul (F g) isHomogeneous_one,
    isShiftInvariant_smul (F g) isShiftInvariant_one, fun ε hε ↦ ?_⟩⟩
  have hcont : ContinuousAt F g := F.continuous.continuousAt
  let u : Set G := {x : G | dist (F x) (F g) < ε / 2}
  have hnhds : u ∈ 𝓝 g := Metric.tendsto_nhds.mp hcont.tendsto (ε / 2) (half_pos hε)
  have hu_open : IsOpen u := isOpen_lt (F.continuous.dist continuous_const) continuous_const
  have hu_meas : MeasurableSet u := hu_open.measurableSet
  have hbound_op : ∀ f : Lp ℂ p μG,
      ‖(((scalarMulOp F).mulLp μG p hp - (F g) • (1 : Lp ℂ p μG →L[ℂ] Lp ℂ p μG))
        (indicatorProjLp μG p ℂ u hu_meas f))‖ ≤ (ε / 2) * ‖f‖ := by
    intro f
    let g_diff : Lp ℂ p μG :=
      ((scalarMulOp F).mulLp μG p hp - (F g) • (1 : Lp ℂ p μG →L[ℂ] Lp ℂ p μG))
        (indicatorProjLp μG p ℂ u hu_meas f)
    have hae : ∀ᵐ x ∂μG, ‖g_diff x‖ ≤ (ε / 2) * ‖f x‖ := by
      filter_upwards [Lp.coeFn_sub ((scalarMulOp F).mulLp μG p hp
            (indicatorProjLp μG p ℂ u hu_meas f))
          ((F g) • (indicatorProjLp μG p ℂ u hu_meas f)),
        (scalarMulOp F).coeFn_mulLp hp (indicatorProjLp μG p ℂ u hu_meas f),
        Lp.coeFn_smul (F g) (indicatorProjLp μG p ℂ u hu_meas f),
        coeFn_indicatorProjLp (𝕜 := ℂ) hu_meas f] with x hsub hmul hsmul hind
      change ‖((scalarMulOp F).mulLp μG p hp (indicatorProjLp μG p ℂ u hu_meas f) -
        ((F g) • (1 : Lp ℂ p μG →L[ℂ] Lp ℂ p μG))
          (indicatorProjLp μG p ℂ u hu_meas f)) x‖ ≤ _
      rw [FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self,
        hsub, Pi.sub_apply, hmul, scalarMulOp_apply, hsmul, Pi.smul_apply, hind, smul_eq_mul,
        ← sub_mul, norm_mul]
      by_cases hxu : x ∈ u
      · rw [Set.indicator_of_mem hxu]
        have hdist : ‖F x - F g‖ ≤ ε / 2 := by
          rw [← dist_eq_norm]
          exact (Set.mem_ofPred.mp hxu).le
        exact mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
      · rw [Set.indicator_of_notMem hxu, norm_zero, mul_zero]
        exact mul_nonneg (half_pos hε).le (norm_nonneg _)
    have hae_mul : ∀ᵐ x ∂μG, ‖g_diff x‖ ≤ (ε / 2) * ‖f x‖ := hae
    exact Lp.norm_le_mul_norm_of_ae_le_mul hae_mul
  have hbound_left : ∀ f : Lp ℂ p μG,
      ‖(indicatorProjLp μG p ℂ u hu_meas)
        (((scalarMulOp F).mulLp μG p hp - (F g) • (1 : Lp ℂ p μG →L[ℂ] Lp ℂ p μG)) f)‖ ≤
        (ε / 2) * ‖f‖ := by
    intro f
    have hcomm : (indicatorProjLp μG p ℂ u hu_meas)
        (((scalarMulOp F).mulLp μG p hp - (F g) • (1 : Lp ℂ p μG →L[ℂ] Lp ℂ p μG)) f) =
        ((scalarMulOp F).mulLp μG p hp - (F g) • (1 : Lp ℂ p μG →L[ℂ] Lp ℂ p μG))
          (indicatorProjLp μG p ℂ u hu_meas f) := by
      refine Lp.ext ?_
      filter_upwards [coeFn_indicatorProjLp (𝕜 := ℂ) hu_meas
            (((scalarMulOp F).mulLp μG p hp - (F g) • (1 : Lp ℂ p μG →L[ℂ] Lp ℂ p μG)) f),
          Lp.coeFn_sub ((scalarMulOp F).mulLp μG p hp f) ((F g) • f),
          Lp.coeFn_sub ((scalarMulOp F).mulLp μG p hp (indicatorProjLp μG p ℂ u hu_meas f))
            ((F g) • (indicatorProjLp μG p ℂ u hu_meas f)),
          (scalarMulOp F).coeFn_mulLp hp f,
          (scalarMulOp F).coeFn_mulLp hp (indicatorProjLp μG p ℂ u hu_meas f),
          Lp.coeFn_smul (F g) f,
          Lp.coeFn_smul (F g) (indicatorProjLp μG p ℂ u hu_meas f),
          coeFn_indicatorProjLp (𝕜 := ℂ) hu_meas f]
        with x h1 hsub1 hsub2 hm1 hm2 hs1 hs2 hind
      rw [h1, Set.indicator_apply]
      change (if x ∈ u then
          (((scalarMulOp F).mulLp μG p hp f - (F g) • f : Lp ℂ p μG) x) else 0) =
        (((scalarMulOp F).mulLp μG p hp (indicatorProjLp μG p ℂ u hu_meas f) -
          (F g) • (indicatorProjLp μG p ℂ u hu_meas f) : Lp ℂ p μG) x)
      rw [hsub1, Pi.sub_apply, hm1, scalarMulOp_apply, hs1, Pi.smul_apply,
        hsub2, Pi.sub_apply, hm2, scalarMulOp_apply, hs2, Pi.smul_apply, hind]
      by_cases hxu : x ∈ u <;> simp [hxu]
    rw [hcomm]
    exact hbound_op f
  refine ⟨u, hnhds, hu_meas, ?_, ?_⟩
  · calc (((scalarMulOp F).mulLp μG p hp - (F g) • 1).comp
          (indicatorProjLp μG p ℂ u hu_meas)).essentialNorm
      _ ≤ ‖((scalarMulOp F).mulLp μG p hp - (F g) • 1).comp
          (indicatorProjLp μG p ℂ u hu_meas)‖ := ContinuousLinearMap.essentialNorm_le_norm _
      _ ≤ ε / 2 := ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le hbound_op
      _ < ε := half_lt_self hε
  · calc ((indicatorProjLp μG p ℂ u hu_meas).comp
          ((scalarMulOp F).mulLp μG p hp - (F g) • 1)).essentialNorm
      _ ≤ ‖(indicatorProjLp μG p ℂ u hu_meas).comp
          ((scalarMulOp F).mulLp μG p hp - (F g) • 1)‖ :=
          ContinuousLinearMap.essentialNorm_le_norm _
      _ ≤ ε / 2 := ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le hbound_left
      _ < ε := half_lt_self hε

end GeneralizedSingularIntegrals

/-! ### 5. Transport of `hilbertOp1D` to `Multiplicative (Fin 1 → ℝ)` -/

section HilbertTransformEuclidTransport

open scoped FourierTransform

/-- Canonical homeomorphism `Multiplicative (Fin 1 → ℝ) ≃ₜ ℝ`. -/
def euclidOneEquiv :
    Multiplicative (Fin 1 → ℝ) ≃ₜ ℝ where
  toFun g := Multiplicative.toAdd g 0
  invFun x := Multiplicative.ofAdd (fun _ ↦ x)
  left_inv g := by
    apply Multiplicative.toAdd.injective
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_apply 0).comp continuous_toAdd
  continuous_invFun := continuous_ofAdd.comp (continuous_pi fun _ ↦ continuous_id)

theorem measurePreserving_euclidOneEquiv :
    MeasurePreserving euclidOneEquiv
      (HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ))) (volume : Measure ℝ) := by
  have he : (⇑euclidOneEquiv : Multiplicative (Fin 1 → ℝ) → ℝ) =
      ⇑(ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).toHomeomorph ∘
        ⇑(HomogeneousGroup.coords (G := Multiplicative (Fin 1 → ℝ))) := by
    ext g; rfl
  have hmp_coords : MeasurePreserving
      (HomogeneousGroup.coords (G := Multiplicative (Fin 1 → ℝ)))
      (HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ))) volume := by
    constructor
    · exact HomogeneousGroup.coords.continuous.measurable
    · rw [HomogeneousGroup.haarMeasure_def, Measure.map_map
        HomogeneousGroup.coords.continuous.measurable
        HomogeneousGroup.coords.symm.continuous.measurable]
      have hid : (⇑(HomogeneousGroup.coords (G := Multiplicative (Fin 1 → ℝ))) ∘
          ⇑(HomogeneousGroup.coords (G := Multiplicative (Fin 1 → ℝ))).symm) = id :=
        funext HomogeneousGroup.coords.apply_symm_apply
      rw [hid, Measure.map_id]
  have hmp_fun : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  rw [he]
  exact hmp_fun.comp hmp_coords

theorem measurePreserving_euclidOneEquiv_symm :
    MeasurePreserving euclidOneEquiv.symm
      (volume : Measure ℝ) (HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ))) := by
  have he_symm : (⇑euclidOneEquiv.symm : ℝ → Multiplicative (Fin 1 → ℝ)) =
      ⇑(HomogeneousGroup.coords (G := Multiplicative (Fin 1 → ℝ))).symm ∘
        ⇑(MeasurableEquiv.funUnique (Fin 1) ℝ).symm := by
    ext x; rfl
  have hmp_coords_symm : MeasurePreserving
      (HomogeneousGroup.coords (G := Multiplicative (Fin 1 → ℝ))).symm
      volume (HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ))) := by
    constructor
    · exact HomogeneousGroup.coords.symm.continuous.measurable
    · rw [HomogeneousGroup.haarMeasure_def]
  rw [he_symm]
  exact hmp_coords_symm.comp (volume_preserving_funUnique (Fin 1) ℝ).symm

/-- Isometric equivalence identifying `Lp ℂ 2 (haarMeasure (Multiplicative (Fin 1 → ℝ)))` with
`Lp ℂ 2 (volume : Measure ℝ)`. -/
noncomputable def euclidOneLpEquiv :
    Lp ℂ 2 (HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure ℝ) :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
    (f := euclidOneEquiv.symm) (g := euclidOneEquiv)
    measurePreserving_euclidOneEquiv_symm measurePreserving_euclidOneEquiv
    (.of_forall fun _ ↦ by
      apply Multiplicative.toAdd.injective; ext i; fin_cases i; rfl)

/-- The 1D Hilbert transform transported canonically to
`Lp ℂ 2 (HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ)))`. -/
noncomputable def hilbertOp1DEuclid :
    Lp ℂ 2 (HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ))) →L[ℂ]
      Lp ℂ 2 (HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ))) :=
  (euclidOneLpEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp hilbertOp1D).comp
    euclidOneLpEquiv.toContinuousLinearEquiv.toContinuousLinearMap

private lemma euclidOneLpEquiv_apply_ae
    (f : Lp ℂ 2 (HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ)))) :
    (euclidOneLpEquiv f : ℝ → ℂ) =ᵐ[volume] fun x ↦ f (euclidOneEquiv.symm x) :=
  MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (f := euclidOneEquiv.symm) (g := euclidOneEquiv)
    measurePreserving_euclidOneEquiv_symm measurePreserving_euclidOneEquiv
    (.of_forall fun _ ↦ by
      apply Multiplicative.toAdd.injective; ext i; fin_cases i; rfl) f

private lemma euclidOneLpEquiv_symm_apply_ae (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (euclidOneLpEquiv.symm g : Multiplicative (Fin 1 → ℝ) → ℂ) =ᵐ[
      HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ))]
      fun u ↦ g (euclidOneEquiv u) :=
  MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ
    (f := euclidOneEquiv.symm) (g := euclidOneEquiv)
    measurePreserving_euclidOneEquiv_symm measurePreserving_euclidOneEquiv
    (.of_forall fun _ ↦ by
      apply Multiplicative.toAdd.injective; ext i; fin_cases i; rfl) g

private lemma rieszTransform_comm_translate_real (b : ℝ)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    hilbertOp1D (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ x - b)
        (measurePreserving_sub_right volume b) g) =
      Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ x - b)
        (measurePreserving_sub_right volume b) (hilbertOp1D g) := by
  let T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ x - b)
      (measurePreserving_sub_right volume b)).toContinuousLinearMap
  change hilbertOp1D (T g) = T (hilbertOp1D g)
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hcont : Continuous fun h : Lp ℂ 2 (volume : Measure ℝ) ↦ hilbertOp1D (T h) :=
    hilbertOp1D.continuous.comp T.continuous
  have hcont2 : Continuous fun h : Lp ℂ 2 (volume : Measure ℝ) ↦ T (hilbertOp1D h) :=
    T.continuous.comp hilbertOp1D.continuous
  have hfun : (fun h ↦ hilbertOp1D (T h)) = fun h ↦ T (hilbertOp1D h) := by
    refine hdense.equalizer hcont hcont2 ?_
    ext1 φ
    have hTφ : T (φ.toLp 2) = (φ.compSubConstCLM ℂ b).toLp 2 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving (φ.toLp 2)
          (measurePreserving_sub_right volume b),
        (measurePreserving_sub_right volume b).quasiMeasurePreserving.ae_eq_comp
          (φ.coeFn_toLp 2),
        (φ.compSubConstCLM ℂ b).coeFn_toLp 2] with x hx1 hx2 hx3
      simp only [Function.comp_apply] at hx1 hx2
      change (T (φ.toLp 2) : ℝ → ℂ) x = _ at hx1
      exact hx1.trans (hx2.trans hx3.symm)
    have hinner_id : ∀ (g₀ : SchwartzMap ℝ ℂ),
        inner ℂ (g₀.toLp 2) (hilbertOp1D (T (φ.toLp 2))) =
          inner ℂ (g₀.toLp 2) (T (hilbertOp1D (φ.toLp 2))) := fun g₀ ↦ by
      conv_lhs =>
        rw [hilbertOp1D_def, TauCeti.rieszTransform_def, hTφ,
          Lp.inner_fourierMultiplierCLM_apply]
      have hcoe_fourier : ∀ ψ : SchwartzMap ℝ ℂ,
          ((𝓕 (ψ.toLp 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
            fun ξ ↦ (𝓕 ψ : SchwartzMap ℝ ℂ) ξ := fun ψ ↦ by
        have heq : (𝓕 (ψ.toLp 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ)) =
            (𝓕 ψ).toLp 2 volume := SchwartzMap.toLp_fourier_eq ψ
        simpa only [heq] using (𝓕 ψ).coeFn_toLp 2
      have hLHS_ae :
          ((𝓕 ((φ.compSubConstCLM ℂ b).toLp 2 (volume : Measure ℝ)) :
              Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
            fun ξ : ℝ ↦ Real.fourierChar (-(b * ξ)) • (𝓕 (φ : ℝ → ℂ) ξ) := by
        filter_upwards [hcoe_fourier (φ.compSubConstCLM ℂ b)] with ξ hξ
        rw [hξ, SchwartzMap.fourier_coe]
        have hcomp_add : (⇑(φ.compSubConstCLM ℂ b) : ℝ → ℂ) =
            (φ : ℝ → ℂ) ∘ fun x ↦ x + (-b) := by
          ext x; simp [sub_eq_add_neg]
        change 𝓕 (⇑(φ.compSubConstCLM ℂ b)) ξ = _
        rw [hcomp_add]
        have hfc := congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume
          (φ : ℝ → ℂ) (-b)) ξ
        change 𝓕 (⇑φ ∘ fun x ↦ x + -b) ξ = _
        have heq_f : 𝓕 (⇑φ ∘ fun x ↦ x + -b) ξ =
            Fourier.fourierIntegral Real.fourierChar volume (⇑φ ∘ fun x ↦ x + -b) ξ := by
          simp only [Real.fourier_real_eq, Fourier.fourierIntegral_def]
        have heq_r : 𝓕 (⇑φ) ξ = Fourier.fourierIntegral Real.fourierChar volume (⇑φ) ξ := by
          simp only [Real.fourier_real_eq, Fourier.fourierIntegral_def]
        rw [heq_f, heq_r]
        convert hfc using 2; simp
      have hT_adj : inner ℂ (g₀.toLp 2) (T (hilbertOp1D (φ.toLp 2))) =
          inner ℂ ((Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ x + b)
            (measurePreserving_add_right volume b) (g₀.toLp 2)))
            (hilbertOp1D (φ.toLp 2)) := by
        rw [← (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ x + b)
          (measurePreserving_add_right volume b)).inner_map_map]
        congr 1
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving
            (T (hilbertOp1D (φ.toLp 2))) (measurePreserving_add_right volume b),
          (measurePreserving_add_right volume b).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving (hilbertOp1D (φ.toLp 2))
              (measurePreserving_sub_right volume b))] with x hx1 hx2
        simp only [Function.comp_apply] at hx1 hx2
        change (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ x + b)
            (measurePreserving_add_right volume b) (T (hilbertOp1D (φ.toLp 2)))) x = _ at hx1
        change (T (hilbertOp1D (φ.toLp 2)) : ℝ → ℂ) (x + b) = _ at hx2
        rw [hx1, hx2, add_sub_cancel_right]
      have hTinv_eq : Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ x + b)
          (measurePreserving_add_right volume b) (g₀.toLp 2) =
          (g₀.compSubConstCLM ℂ (-b)).toLp 2 := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving (g₀.toLp 2)
            (measurePreserving_add_right volume b),
          (measurePreserving_add_right volume b).quasiMeasurePreserving.ae_eq_comp
            (g₀.coeFn_toLp 2),
          (g₀.compSubConstCLM ℂ (-b)).coeFn_toLp 2] with x hx1 hx2 hx3
        simp only [Function.comp_apply] at hx1 hx2
        rw [Lp.compMeasurePreservingₗᵢ_apply, hx1, hx2, hx3, SchwartzMap.compSubConstCLM_apply,
          sub_neg_eq_add]
      rw [hT_adj, hTinv_eq, hilbertOp1D_def, TauCeti.rieszTransform_def,
        Lp.inner_fourierMultiplierCLM_apply]
      refine integral_congr_ae ?_
      filter_upwards [hLHS_ae,
        hcoe_fourier g₀,
        hcoe_fourier (g₀.compSubConstCLM ℂ (-b)),
        hcoe_fourier φ,
        TauCeti.coeFn_rieszSymbolLp (1 : ℝ)] with ξ hLHS_f hg₀ hgb hφf _
      rw [hLHS_f, hg₀, hgb, hφf]
      have hgb_val : 𝓕 (g₀ : ℝ → ℂ) ξ * star ((Real.fourierChar (-(b * ξ)) : Circle) : ℂ) =
          𝓕 (⇑(g₀.compSubConstCLM ℂ (-b))) ξ := by
        have hcomp_add : (⇑(g₀.compSubConstCLM ℂ (-b)) : ℝ → ℂ) =
            (g₀ : ℝ → ℂ) ∘ fun x ↦ x + b := by
          ext x; simp [sub_neg_eq_add]
        have hfc := congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume
          (g₀ : ℝ → ℂ) b) ξ
        have heq_f : 𝓕 (⇑g₀ ∘ fun x ↦ x + b) ξ =
            Fourier.fourierIntegral Real.fourierChar volume (⇑g₀ ∘ fun x ↦ x + b) ξ := by
          simp only [Real.fourier_real_eq, Fourier.fourierIntegral_def]
        have heq_r : 𝓕 (⇑g₀) ξ = Fourier.fourierIntegral Real.fourierChar volume (⇑g₀) ξ := by
          simp only [Real.fourier_real_eq, Fourier.fourierIntegral_def]
        have hchar : ((Real.fourierChar (b * ξ) : Circle) : ℂ) =
            star ((Real.fourierChar (-(b * ξ)) : Circle) : ℂ) := by
          have hneg : ((Real.fourierChar (-(b * ξ)) : Circle) : ℂ) =
              star ((Real.fourierChar (b * ξ) : Circle) : ℂ) := by
            rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.star_def]
          rw [hneg, star_involutive]
        change _ = 𝓕 (⇑(g₀.compSubConstCLM ℂ (-b))) ξ
        rw [hcomp_add, heq_f, hfc, ← heq_r]
        simp only [Circle.smul_def, smul_eq_mul, hchar]
        exact mul_comm _ _
      simp only [SchwartzMap.fourier_coe] at hgb_val ⊢
      rw [RCLike.inner_apply, RCLike.inner_apply, Circle.smul_def, smul_eq_mul, ← hgb_val,
        starRingEnd_apply, starRingEnd_apply, star_mul, star_involutive]
      ring
    refine ext_inner_left ℂ fun y ↦ ?_
    have hy1 : Continuous fun u : Lp ℂ 2 (volume : Measure ℝ) ↦
        inner ℂ u (hilbertOp1D (T (φ.toLp 2))) := continuous_id.inner continuous_const
    have hy2 : Continuous fun u : Lp ℂ 2 (volume : Measure ℝ) ↦
        inner ℂ u (T (hilbertOp1D (φ.toLp 2))) := continuous_id.inner continuous_const
    exact congrFun (hdense.equalizer hy1 hy2 (by ext1 g₀; exact hinner_id g₀)) y
  exact congrFun hfun g

private lemma rieszTransform_comm_dilation_real (t : PosReal)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    hilbertOp1D (Measure.dilateLp volume 2 t.val t.pos g) =
      Measure.dilateLp volume 2 t.val t.pos (hilbertOp1D g) := by
  let D : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (Lp.compEquivOfMapLeSmul ℂ (measurable_const_smul t.val⁻¹) ENNReal.ofReal_ne_top
      (Measure.map_addHaar_smul volume (inv_ne_zero t.pos.ne')).le
      (measurable_const_smul t.val) ENNReal.ofReal_ne_top
      (Measure.map_addHaar_smul volume t.pos.ne').le
      (fun x ↦ smul_inv_smul₀ t.pos.ne' x)
      (fun x ↦ inv_smul_smul₀ t.pos.ne' x)).toContinuousLinearMap
  have hD_eq : ∀ u : Lp ℂ 2 (volume : Measure ℝ),
      Measure.dilateLp volume 2 t.val t.pos u =
        ((t.val ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • D u := fun u ↦ by
    apply Lp.ext
    filter_upwards [Measure.coeFn_dilateLp (μ := (volume : Measure ℝ)) t.pos u,
      Lp.coeFn_smul ((t.val ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) (D u),
      Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (measurable_const_smul t.val⁻¹) ENNReal.ofReal_ne_top
        (Measure.map_addHaar_smul volume (inv_ne_zero t.pos.ne')).le u] with x hx1 hx2 hx3
    rw [hx1, hx2, Pi.smul_apply]
    have hfin : (-(↑(Module.finrank ℝ ℝ) / (2 : ℝ≥0∞).toReal)) = -(1 / 2 : ℝ) := by
      rw [Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat]
    rw [hfin]
    have hD_ae : (D u) x = u (t.val⁻¹ • x) := by
      dsimp only [D]; rw [ContinuousLinearEquiv.coe_coe, Lp.compEquivOfMapLeSmul_apply]; exact hx3
    rw [hD_ae]; rfl
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hcont1 : Continuous fun u : Lp ℂ 2 (volume : Measure ℝ) ↦
      hilbertOp1D (((t.val ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • D u) :=
    hilbertOp1D.continuous.comp
      ((continuous_const : Continuous fun _ : Lp ℂ 2 (volume : Measure ℝ) ↦
        ((t.val ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)).smul D.continuous)
  have hcont2 : Continuous fun u : Lp ℂ 2 (volume : Measure ℝ) ↦
      ((t.val ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • D (hilbertOp1D u) :=
    (continuous_const : Continuous fun _ : Lp ℂ 2 (volume : Measure ℝ) ↦
      ((t.val ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)).smul (D.continuous.comp hilbertOp1D.continuous)
  have hcoe_fourier : ∀ ψ : SchwartzMap ℝ ℂ,
      ((𝓕 (ψ.toLp 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ (𝓕 ψ : SchwartzMap ℝ ℂ) ξ := fun ψ ↦ by
    have heq : (𝓕 (ψ.toLp 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ)) =
        (𝓕 ψ).toLp 2 volume := SchwartzMap.toLp_fourier_eq ψ
    simpa only [heq] using (𝓕 ψ).coeFn_toLp 2
  have hfun : (fun u ↦ hilbertOp1D (((t.val ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • D u)) =
      fun u ↦ ((t.val ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • D (hilbertOp1D u) := by
    refine hdense.equalizer hcont1 hcont2 ?_
    ext1 φ
    let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 t.val⁻¹ (inv_ne_zero t.pos.ne'))
    let φt : SchwartzMap ℝ ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A φ
    have hDφ : D (φ.toLp 2) = φt.toLp 2 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (measurable_const_smul t.val⁻¹)
          ENNReal.ofReal_ne_top (Measure.map_addHaar_smul volume (inv_ne_zero t.pos.ne')).le
          (φ.toLp 2),
        (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero t.pos.ne')).ae_eq_comp
          (φ.coeFn_toLp 2), φt.coeFn_toLp 2] with x hx1 hx2 hx3
      simp only [Function.comp_apply] at hx1 hx2
      have hD_ae : (D (φ.toLp 2) : ℝ → ℂ) x = (φ.toLp 2 : ℝ → ℂ) (t.val⁻¹ • x) := by
        dsimp only [D]; rw [ContinuousLinearEquiv.coe_coe, Lp.compEquivOfMapLeSmul_apply]; exact hx1
      have hφt_x : φt x = φ (t.val⁻¹ • x) := rfl
      rw [hD_ae, hx2, hx3, hφt_x]
    change hilbertOp1D (((t.val ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • D (φ.toLp 2)) =
      ((t.val ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • D (hilbertOp1D (φ.toLp 2))
    rw [hDφ, map_smul]; congr 1
    rw [hilbertOp1D_def, TauCeti.rieszTransform_def]
    refine ext_inner_left ℂ fun y ↦ ?_
    have hy1 : Continuous fun u : Lp ℂ 2 (volume : Measure ℝ) ↦
        inner ℂ u (Lp.fourierMultiplierCLM ℂ (TauCeti.rieszSymbolLp (1 : ℝ)) (φt.toLp 2)) :=
      continuous_id.inner continuous_const
    have hy2 : Continuous fun u : Lp ℂ 2 (volume : Measure ℝ) ↦
        inner ℂ u (D (Lp.fourierMultiplierCLM ℂ (TauCeti.rieszSymbolLp (1 : ℝ)) (φ.toLp 2))) :=
      continuous_id.inner continuous_const
    refine congrFun (hdense.equalizer hy1 hy2 ?_) y
    ext1 g₀
    let B : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 t.val t.pos.ne')
    let g₀s : SchwartzMap ℝ ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ B g₀
    have hD_adj : inner ℂ (g₀.toLp 2)
        (D (Lp.fourierMultiplierCLM ℂ (TauCeti.rieszSymbolLp (1 : ℝ)) (φ.toLp 2))) =
        ((t.val : ℝ) : ℂ) * inner ℂ (g₀s.toLp 2)
          (Lp.fourierMultiplierCLM ℂ (TauCeti.rieszSymbolLp (1 : ℝ)) (φ.toLp 2)) := by
      rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
      let f_r := Lp.fourierMultiplierCLM ℂ (TauCeti.rieszSymbolLp (1 : ℝ)) (φ.toLp 2)
      have hae_L : (fun x : ℝ ↦ inner ℂ ((g₀.toLp 2 : ℝ → ℂ) x) ((D f_r : ℝ → ℂ) x)) =ᵐ[volume]
          fun x : ℝ ↦ inner ℂ (g₀ x) ((f_r : ℝ → ℂ) (t.val⁻¹ • x)) := by
        filter_upwards [g₀.coeFn_toLp 2,
          Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (measurable_const_smul t.val⁻¹) ENNReal.ofReal_ne_top
            (Measure.map_addHaar_smul volume (inv_ne_zero t.pos.ne')).le f_r] with x hx1 hx2
        have hx2' : (D f_r : ℝ → ℂ) x = (f_r : ℝ → ℂ) (t.val⁻¹ • x) := by
          dsimp only [D]
          rw [ContinuousLinearEquiv.coe_coe, Lp.compEquivOfMapLeSmul_apply]
          exact hx2
        rw [hx1, hx2']
      have hae_R : (fun x : ℝ ↦ ((t.val : ℝ) : ℂ) *
          inner ℂ ((g₀s.toLp 2 : ℝ → ℂ) x) ((f_r : ℝ → ℂ) x)) =ᵐ[volume]
          fun x : ℝ ↦ ((t.val : ℝ) : ℂ) * inner ℂ (g₀ (t.val • x)) ((f_r : ℝ → ℂ) x) := by
        filter_upwards [g₀s.coeFn_toLp 2] with x hx1
        rw [hx1]; rfl
      rw [integral_congr_ae hae_L, integral_congr_ae hae_R]
      have hsub := Measure.integral_comp_inv_smul volume
        (fun x : ℝ ↦ inner ℂ (g₀ (t.val • x)) ((f_r : ℝ → ℂ) x)) t.val
      simp only [Module.finrank_self, pow_one, abs_of_pos t.pos, Complex.real_smul,
        smul_eq_mul] at hsub
      rw [integral_const_mul (μ := volume) ((t.val : ℝ) : ℂ)]
      simp only [smul_eq_mul]
      rw [← hsub]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [mul_inv_cancel_left₀ t.pos.ne']
    change inner ℂ (g₀.toLp 2)
        (Lp.fourierMultiplierCLM ℂ (TauCeti.rieszSymbolLp (1 : ℝ)) (φt.toLp 2)) =
      inner ℂ (g₀.toLp 2)
        (D (Lp.fourierMultiplierCLM ℂ (TauCeti.rieszSymbolLp (1 : ℝ)) (φ.toLp 2)))
    rw [hD_adj, Lp.inner_fourierMultiplierCLM_apply, Lp.inner_fourierMultiplierCLM_apply,
      ← integral_const_mul]
    have hFφt : ((𝓕 (φt.toLp 2 (volume : Measure ℝ)) :
          Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
        fun ξ : ℝ ↦ (t.val : ℂ) * 𝓕 (φ : ℝ → ℂ) (t.val • ξ) := by
      filter_upwards [hcoe_fourier φt] with ξ hξ
      rw [hξ, SchwartzMap.fourier_coe]
      change 𝓕 (fun x ↦ φ (t.val⁻¹ • x)) ξ = _
      rw [TauCeti.fourier_comp_smul (φ : ℝ → ℂ) t.val⁻¹ ξ, Module.finrank_self, pow_one,
        abs_inv, inv_inv, abs_of_pos t.pos, Complex.real_smul, inv_inv, smul_eq_mul]
    have hFgs : ((𝓕 (g₀s.toLp 2 (volume : Measure ℝ)) :
          Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
        fun ξ : ℝ ↦ ((t.val : ℂ)⁻¹) * 𝓕 (g₀ : ℝ → ℂ) (t.val⁻¹ • ξ) := by
      filter_upwards [hcoe_fourier g₀s] with ξ hξ
      rw [hξ, SchwartzMap.fourier_coe]
      change 𝓕 (fun x ↦ g₀ (t.val • x)) ξ = _
      rw [TauCeti.fourier_comp_smul (g₀ : ℝ → ℂ) t.val ξ, Module.finrank_self, pow_one,
        abs_of_pos t.pos, Complex.real_smul, Complex.ofReal_inv, smul_eq_mul]
    have hsub2 := Measure.integral_comp_smul volume
      (fun ξ : ℝ ↦ ((t.val : ℂ)) *
        (TauCeti.rieszSymbolLp (1 : ℝ) ξ *
          inner ℂ ((𝓕 (g₀s.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) ξ)
            ((𝓕 (φ.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) ξ))) t.val
    simp only [Module.finrank_self, pow_one, abs_inv, abs_of_pos t.pos, Complex.real_smul,
      smul_eq_mul, Complex.ofReal_inv] at hsub2
    have hmul_rhs :
        ∫ (a : ℝ), (t.val : ℂ) * (TauCeti.rieszSymbolLp (1 : ℝ) a *
            inner ℂ ((𝓕 (g₀s.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) a)
              ((𝓕 (φ.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) a)) ∂volume =
        ∫ (ξ : ℝ), (t.val : ℂ) * ((t.val : ℂ) * (TauCeti.rieszSymbolLp (1 : ℝ) (t.val • ξ) *
            inner ℂ ((𝓕 (g₀s.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) (t.val • ξ))
              ((𝓕 (φ.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) (t.val • ξ)))) ∂volume := by
      have ht0 : (t.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr t.pos.ne'
      simp only [smul_eq_mul]
      calc ∫ (a : ℝ), (t.val : ℂ) * (TauCeti.rieszSymbolLp (1 : ℝ) a *
            inner ℂ ((𝓕 (g₀s.toLp 2 (volume : Measure ℝ)) : Lp ℂ 2 volume) a)
              ((𝓕 (φ.toLp 2 (volume : Measure ℝ)) : Lp ℂ 2 volume) a)) ∂volume
        _ = (t.val : ℂ) * ((t.val : ℂ)⁻¹ *
              ∫ (a : ℝ), (t.val : ℂ) * (TauCeti.rieszSymbolLp (1 : ℝ) a *
                inner ℂ ((𝓕 (g₀s.toLp 2 (volume : Measure ℝ)) : Lp ℂ 2 volume) a)
                  ((𝓕 (φ.toLp 2 (volume : Measure ℝ)) : Lp ℂ 2 volume) a)) ∂volume) := by
            rw [← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
        _ = (t.val : ℂ) * ∫ (ξ : ℝ), (t.val : ℂ) * (TauCeti.rieszSymbolLp (1 : ℝ) (t.val * ξ) *
              inner ℂ ((𝓕 (g₀s.toLp 2 (volume : Measure ℝ)) : Lp ℂ 2 volume) (t.val * ξ))
                ((𝓕 (φ.toLp 2 (volume : Measure ℝ)) : Lp ℂ 2 volume) (t.val * ξ))) ∂volume :=
            congrArg ((t.val : ℂ) * ·) hsub2.symm
        _ = _ := (integral_const_mul _ _).symm
    rw [hmul_rhs]
    refine integral_congr_ae ?_
    filter_upwards [hFφt, hcoe_fourier g₀,
      (Measure.quasiMeasurePreserving_smul volume t.pos.ne').ae_eq_comp hFgs,
      (Measure.quasiMeasurePreserving_smul volume t.pos.ne').ae_eq_comp (hcoe_fourier φ),
      TauCeti.coeFn_rieszSymbolLp (1 : ℝ),
      (Measure.quasiMeasurePreserving_smul volume t.pos.ne').ae_eq_comp
        (TauCeti.coeFn_rieszSymbolLp (1 : ℝ))]
      with ξ hφt_ξ hg₀_ξ hgs_ξ hφ_ξ hsym1 hsym2
    simp only [Function.comp_apply] at hgs_ξ hφ_ξ hsym2
    have hsym_eq : TauCeti.rieszSymbol 1 (t.val • ξ) = TauCeti.rieszSymbol 1 ξ := by
      have hsr := TauCeti.rieszSymbol_smul_right (E := ℝ) t.pos (1 : ℝ) ξ
      simpa only [smul_eq_mul] using hsr
    rw [hφt_ξ, hg₀_ξ, hgs_ξ, hφ_ξ, hsym1, hsym2, hsym_eq,
      SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    have hsmul_inv : t.val⁻¹ • (t.val • ξ) = ξ := inv_smul_smul₀ t.pos.ne' ξ
    rw [hsmul_inv, RCLike.inner_apply, RCLike.inner_apply, starRingEnd_apply, starRingEnd_apply,
      star_mul, show star ((t.val : ℂ)⁻¹) = (t.val : ℂ)⁻¹ by
        simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]]
    have ht0 : (t.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr t.pos.ne'
    calc TauCeti.rieszSymbol 1 ξ * (↑t.val * 𝓕 (⇑φ) (t.val • ξ) * star (𝓕 (⇑g₀) ξ))
      _ = 1 * (↑t.val * (TauCeti.rieszSymbol 1 ξ * (𝓕 (⇑φ) (t.val • ξ) * star (𝓕 (⇑g₀) ξ)))) := by
          ring
      _ = (↑t.val * (↑t.val)⁻¹) *
            (↑t.val * (TauCeti.rieszSymbol 1 ξ * (𝓕 (⇑φ) (t.val • ξ) * star (𝓕 (⇑g₀) ξ)))) := by
          rw [mul_inv_cancel₀ ht0]
      _ = ↑t.val * (↑t.val * (TauCeti.rieszSymbol 1 ξ *
            (𝓕 (⇑φ) (t.val • ξ) * (star (𝓕 (⇑g₀) ξ) * (↑t.val)⁻¹)))) := by ring
  rw [hD_eq, hD_eq]; exact congrFun hfun g

/-- `hilbertOp1DEuclid` is shift-invariant on `Multiplicative (Fin 1 → ℝ)`. -/
theorem isShiftInvariant_hilbertOp1DEuclid : IsShiftInvariant hilbertOp1DEuclid := by
  intro g₀; ext1 f
  let b : ℝ := euclidOneEquiv g₀
  have htr : ∀ u : Lp ℂ 2 (HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ))),
      euclidOneLpEquiv (semidirectLpRep (𝕜 := ℂ) ⟨1, g₀⟩ u) =
        Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ x - b)
          (measurePreserving_sub_right volume b) (euclidOneLpEquiv u) := fun u ↦ by
    apply Lp.ext
    filter_upwards [euclidOneLpEquiv_apply_ae (semidirectLpRep (𝕜 := ℂ) ⟨1, g₀⟩ u),
      (measurePreserving_euclidOneEquiv_symm).quasiMeasurePreserving.ae_eq_comp
        (coeFn_semidirectLpRep (𝕜 := ℂ) ⟨1, g₀⟩ u),
      Lp.coeFn_compMeasurePreserving (euclidOneLpEquiv u) (measurePreserving_sub_right volume b),
      (measurePreserving_sub_right volume b).quasiMeasurePreserving.ae_eq_comp
        (euclidOneLpEquiv_apply_ae u)] with x hx1 hx3 hx4 hx5
    simp only [Function.comp_apply] at hx3 hx4 hx5
    have hx4' : (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ x - b)
        (measurePreserving_sub_right volume b) (euclidOneLpEquiv u) : ℝ → ℂ) x =
        (euclidOneLpEquiv u : ℝ → ℂ) (x - b) := hx4
    rw [hx1, hx3, hx4', hx5]
    have h1c : ((((1 : PosReal).val ^
        (-(HomogeneousGroup.homDim (Multiplicative (Fin 1 → ℝ)) /
          (2 : ℝ≥0∞).toReal)) : ℝ) : ℂ)) = 1 := by
      have hv : (1 : PosReal).val = 1 := rfl
      rw [hv, Real.one_rpow, Complex.ofReal_one]
    change (((({ fst := (1 : PosReal), snd := g₀ } : HomogeneousSemidirect _).fst.val ^
        (-(HomogeneousGroup.homDim (Multiplicative (Fin 1 → ℝ)) /
          (2 : ℝ≥0∞).toReal)) : ℝ) : ℂ)) • _ = _
    rw [show ({ fst := (1 : PosReal), snd := g₀ } :
        HomogeneousSemidirect (Multiplicative (Fin 1 → ℝ))).fst = 1 from rfl, h1c, one_smul]
    congr 1; rw [HomogeneousSemidirect.inv_smul_eq]
    have h1val : ({ fst := (1 : PosReal), snd := g₀ } :
        HomogeneousSemidirect (Multiplicative (Fin 1 → ℝ))).fst.val⁻¹ = 1 := by
      change (1 : ℝ)⁻¹ = 1; norm_num
    rw [h1val, HomogeneousGroup.dilation_one]
    apply Multiplicative.toAdd.injective; ext i; fin_cases i
    simp [euclidOneEquiv, b, sub_eq_add_neg, add_comm]
  change hilbertOp1DEuclid (semidirectLpRep (𝕜 := ℂ) ⟨1, g₀⟩ f) =
    semidirectLpRep (𝕜 := ℂ) ⟨1, g₀⟩ (hilbertOp1DEuclid f)
  apply euclidOneLpEquiv.injective
  have hequiv_symm : ∀ v : Lp ℂ 2 (volume : Measure ℝ),
      euclidOneLpEquiv (euclidOneLpEquiv.symm v) = v := euclidOneLpEquiv.apply_symm_apply
  dsimp only [hilbertOp1DEuclid, ContinuousLinearMap.comp_apply]
  change euclidOneLpEquiv (euclidOneLpEquiv.symm (hilbertOp1D (euclidOneLpEquiv
      (semidirectLpRep (𝕜 := ℂ) ⟨1, g₀⟩ f)))) = euclidOneLpEquiv (semidirectLpRep (𝕜 := ℂ) ⟨1, g₀⟩
      (euclidOneLpEquiv.symm (hilbertOp1D (euclidOneLpEquiv f))))
  rw [hequiv_symm, htr, rieszTransform_comm_translate_real b (euclidOneLpEquiv f),
    htr, hequiv_symm]

/-- `hilbertOp1DEuclid` is homogeneous on `Multiplicative (Fin 1 → ℝ)`. -/
theorem isHomogeneous_hilbertOp1DEuclid : IsHomogeneous hilbertOp1DEuclid := by
  intro t; ext1 f
  have hdil : ∀ u : Lp ℂ 2 (HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ))),
      euclidOneLpEquiv (semidirectLpRep (𝕜 := ℂ) ⟨t, 1⟩ u) =
        Measure.dilateLp volume 2 t.val t.pos (euclidOneLpEquiv u) := fun u ↦ by
    apply Lp.ext
    filter_upwards [euclidOneLpEquiv_apply_ae (semidirectLpRep (𝕜 := ℂ) ⟨t, 1⟩ u),
      (measurePreserving_euclidOneEquiv_symm).quasiMeasurePreserving.ae_eq_comp
        (coeFn_semidirectLpRep (𝕜 := ℂ) ⟨t, 1⟩ u),
      Measure.coeFn_dilateLp (μ := (volume : Measure ℝ)) t.pos (euclidOneLpEquiv u),
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero t.pos.ne')).ae_eq_comp
        (euclidOneLpEquiv_apply_ae u)] with x hx1 hx2 hx3 hx4
    simp only [Function.comp_apply] at hx2 hx4
    rw [hx1, hx2, hx3, hx4]
    have hQ : HomogeneousGroup.homDim (Multiplicative (Fin 1 → ℝ)) = 1 := by
      simp [HomogeneousGroup.homDim_multiplicative_pi]
    rw [hQ, ENNReal.toReal_ofNat, Module.finrank_self, Nat.cast_one, Complex.real_smul,
      smul_eq_mul]
    congr 2
    apply Multiplicative.toAdd.injective
    ext i; fin_cases i
    simp only [HomogeneousSemidirect.inv_smul_eq, inv_one, one_mul]
    have hcd := HomogeneousGroup.coords_dilation t.val⁻¹ (euclidOneEquiv.symm x) 0
    have hw : HomogeneousGroup.weights (G := Multiplicative (Fin 1 → ℝ)) 0 = 1 := rfl
    change HomogeneousGroup.coords (HomogeneousGroup.dilation t.val⁻¹
      (euclidOneEquiv.symm x)) 0 = t.val⁻¹ * x
    rw [hcd, hw, Real.rpow_one]; rfl
  change hilbertOp1DEuclid (semidirectLpRep (𝕜 := ℂ) ⟨t, 1⟩ f) =
    semidirectLpRep (𝕜 := ℂ) ⟨t, 1⟩ (hilbertOp1DEuclid f)
  apply euclidOneLpEquiv.injective
  have hequiv_symm : ∀ v : Lp ℂ 2 (volume : Measure ℝ),
      euclidOneLpEquiv (euclidOneLpEquiv.symm v) = v := euclidOneLpEquiv.apply_symm_apply
  dsimp only [hilbertOp1DEuclid, ContinuousLinearMap.comp_apply]
  change euclidOneLpEquiv (euclidOneLpEquiv.symm (hilbertOp1D (euclidOneLpEquiv
      (semidirectLpRep (𝕜 := ℂ) ⟨t, 1⟩ f)))) = euclidOneLpEquiv (semidirectLpRep (𝕜 := ℂ) ⟨t, 1⟩
      (euclidOneLpEquiv.symm (hilbertOp1D (euclidOneLpEquiv f))))
  rw [hequiv_symm, hdil, rieszTransform_comm_dilation_real t (euclidOneLpEquiv f),
    hdil, hequiv_symm]

/-- `hilbertOp1DEuclid` satisfies `IsCompactLocalType` and hence is a homogeneous
shift-invariant compact generalized singular integral (`IsCompactGeneralizedSingularIntegral`) on
`Multiplicative (Fin 1 → ℝ)`. -/
theorem isCompactLocalType_hilbertOp1DEuclid :
    IsCompactLocalType hilbertOp1DEuclid := by
  classical
  intro F₁ F₂ hF₁ hF₂ hdisj hF₁m hF₂m
  let K₁ : Set ℝ := euclidOneEquiv '' F₁
  let K₂ : Set ℝ := euclidOneEquiv '' F₂
  have hK₁ : IsCompact K₁ := hF₁.image euclidOneEquiv.continuous
  have hK₂ : IsCompact K₂ := hF₂.image euclidOneEquiv.continuous
  have hKdisj : Disjoint K₁ K₂ := Set.disjoint_left.mpr fun x ⟨g₁, hg₁, hx₁⟩ ⟨g₂, hg₂, hx₂⟩ ↦
    Set.disjoint_left.mp hdisj hg₁ ((euclidOneEquiv.injective (hx₁.trans hx₂.symm)) ▸ hg₂)
  have hproj_eq : ∀ (F : Set (Multiplicative (Fin 1 → ℝ))) (hF : MeasurableSet F)
      (hK : IsCompact (euclidOneEquiv '' F)),
      indicatorProjLp (HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ))) 2 ℂ F hF =
        euclidOneLpEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((indicatorProjLp volume 2 ℂ (euclidOneEquiv '' F) hK.isClosed.measurableSet).comp
            euclidOneLpEquiv.toContinuousLinearEquiv.toContinuousLinearMap) := by
    intro F hF hK
    ext1 f
    apply euclidOneLpEquiv.injective
    apply Lp.ext
    filter_upwards [euclidOneLpEquiv_apply_ae (indicatorProjLp _ 2 ℂ F hF f),
      (measurePreserving_euclidOneEquiv_symm).quasiMeasurePreserving.ae_eq_comp
        (coeFn_indicatorProjLp (𝕜 := ℂ) hF f),
      coeFn_indicatorProjLp (𝕜 := ℂ) hK.isClosed.measurableSet (euclidOneLpEquiv f),
      euclidOneLpEquiv_apply_ae f] with x hx1 hx2 hx3 hx4
    simp only [Function.comp_apply] at hx2
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change (euclidOneLpEquiv (indicatorProjLp _ 2 ℂ F hF f) : ℝ → ℂ) x =
      (euclidOneLpEquiv (euclidOneLpEquiv.symm
        (indicatorProjLp volume 2 ℂ (euclidOneEquiv '' F) hK.isClosed.measurableSet
          (euclidOneLpEquiv f))) : ℝ → ℂ) x
    rw [euclidOneLpEquiv.apply_symm_apply]
    have hlhs : (euclidOneLpEquiv (indicatorProjLp _ 2 ℂ F hF f) : ℝ → ℂ) x =
        F.indicator (fun u ↦ (f : Multiplicative (Fin 1 → ℝ) → ℂ) u) (euclidOneEquiv.symm x) :=
      hx1.trans hx2
    have hrhs : (indicatorProjLp volume 2 ℂ (euclidOneEquiv '' F) hK.isClosed.measurableSet
          (euclidOneLpEquiv f) : ℝ → ℂ) x =
        (euclidOneEquiv '' F).indicator
          (fun y ↦ (f : Multiplicative (Fin 1 → ℝ) → ℂ) (euclidOneEquiv.symm y)) x := by
      rw [hx3, Set.indicator_apply, Set.indicator_apply, hx4]
    rw [hlhs, hrhs]
    by_cases hx : euclidOneEquiv.symm x ∈ F
    · have hxim : x ∈ euclidOneEquiv '' F :=
        ⟨euclidOneEquiv.symm x, hx, euclidOneEquiv.apply_symm_apply x⟩
      simp [hx, hxim]
    · have hxim : x ∉ euclidOneEquiv '' F := by
        rintro ⟨y, hy, rfl⟩
        exact hx (by simpa using hy)
      simp [hx, hxim]
  have hcomp_eq :
      (indicatorProjLp (HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ)))
          2 ℂ F₁ hF₁m).comp
        (hilbertOp1DEuclid.comp
          (indicatorProjLp (HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ)))
            2 ℂ F₂ hF₂m)) =
      euclidOneLpEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (((indicatorProjLp volume 2 ℂ K₁ hK₁.isClosed.measurableSet).comp
          (hilbertOp1D.comp (indicatorProjLp volume 2 ℂ K₂ hK₂.isClosed.measurableSet))).comp
          euclidOneLpEquiv.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, hproj_eq F₁ hF₁m hK₁, hproj_eq F₂ hF₂m hK₂,
      hilbertOp1DEuclid]
    change euclidOneLpEquiv.symm ((indicatorProjLp volume 2 ℂ K₁ hK₁.isClosed.measurableSet)
        (euclidOneLpEquiv (euclidOneLpEquiv.symm (hilbertOp1D (euclidOneLpEquiv
          (euclidOneLpEquiv.symm ((indicatorProjLp volume 2 ℂ K₂ hK₂.isClosed.measurableSet)
            (euclidOneLpEquiv f)))))))) =
      euclidOneLpEquiv.symm ((indicatorProjLp volume 2 ℂ K₁ hK₁.isClosed.measurableSet)
        (hilbertOp1D ((indicatorProjLp volume 2 ℂ K₂ hK₂.isClosed.measurableSet)
          (euclidOneLpEquiv f))))
    rw [euclidOneLpEquiv.apply_symm_apply, euclidOneLpEquiv.apply_symm_apply]
  rw [hcomp_eq]
  have hbase := isCompactOperator_proj_comp_hilbertOp1D_comp_proj_of_isCompact hK₁ hK₂ hKdisj
  have h1 := hbase.comp_clm euclidOneLpEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  convert h1.clm_comp euclidOneLpEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
  rfl

/-- `hilbertOp1DEuclid` is a compact generalized singular integral on
`Multiplicative (Fin 1 → ℝ)`. -/
theorem isCompactGeneralizedSingularIntegral_hilbertOp1DEuclid :
    IsCompactGeneralizedSingularIntegral hilbertOp1DEuclid :=
  isCompactGeneralizedSingularIntegral_of_isHomogeneous_isShiftInvariant
    isCompactLocalType_hilbertOp1DEuclid isHomogeneous_hilbertOp1DEuclid
    isShiftInvariant_hilbertOp1DEuclid

/-- Because `euclidOneLpEquiv` is an isometric isomorphism intertwining `hilbertOp1DEuclid` with
`hilbertOp1D`, `hilbertOp1DEuclid` also fails unbounded `IsLocalType` on
`Multiplicative (Fin 1 → ℝ)`. -/
theorem not_isLocalType_hilbertOp1DEuclid : ¬ IsLocalType hilbertOp1DEuclid := by
  classical
  intro hloc
  apply not_isLocalType_hilbertOp1D
  intro F₁ F₂ hF₁ hF₂ hdisj hF₁m hF₂m
  let G₁ : Set (Multiplicative (Fin 1 → ℝ)) := euclidOneEquiv.symm '' F₁
  let G₂ : Set (Multiplicative (Fin 1 → ℝ)) := euclidOneEquiv.symm '' F₂
  have hG₁c : IsClosed G₁ := (euclidOneEquiv.symm.isClosed_image).mpr hF₁
  have hG₂c : IsClosed G₂ := (euclidOneEquiv.symm.isClosed_image).mpr hF₂
  have hGdisj : Disjoint G₁ G₂ := Set.disjoint_left.mpr fun g ⟨x₁, hx₁, hg₁⟩ ⟨x₂, hx₂, hg₂⟩ ↦
    Set.disjoint_left.mp hdisj hx₁ ((euclidOneEquiv.symm.injective (hg₁.trans hg₂.symm)) ▸ hx₂)
  have hG₁m : MeasurableSet G₁ := hG₁c.measurableSet
  have hG₂m : MeasurableSet G₂ := hG₂c.measurableSet
  have hproj_real : ∀ (F : Set ℝ) (hF : MeasurableSet F)
      (hG : MeasurableSet (euclidOneEquiv.symm '' F)),
      indicatorProjLp volume 2 ℂ F hF =
        euclidOneLpEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((indicatorProjLp (HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ)))
              2 ℂ (euclidOneEquiv.symm '' F) hG).comp
            euclidOneLpEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    intro F hF hG
    ext1 f
    apply Lp.ext
    filter_upwards [coeFn_indicatorProjLp (𝕜 := ℂ) hF f,
      euclidOneLpEquiv_apply_ae
        (indicatorProjLp (HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ)))
          2 ℂ (euclidOneEquiv.symm '' F) hG (euclidOneLpEquiv.symm f)),
      (measurePreserving_euclidOneEquiv_symm).quasiMeasurePreserving.ae_eq_comp
        (coeFn_indicatorProjLp (𝕜 := ℂ) hG (euclidOneLpEquiv.symm f)),
      (measurePreserving_euclidOneEquiv_symm).quasiMeasurePreserving.ae_eq_comp
        (euclidOneLpEquiv_symm_apply_ae f)] with x hx1 hx2 hx3 hx4
    simp only [Function.comp_apply] at hx3 hx4
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change (indicatorProjLp volume 2 ℂ F hF f : ℝ → ℂ) x =
      (euclidOneLpEquiv (indicatorProjLp _ 2 ℂ (euclidOneEquiv.symm '' F) hG
        (euclidOneLpEquiv.symm f)) : ℝ → ℂ) x
    have hrhs : (euclidOneLpEquiv (indicatorProjLp _ 2 ℂ (euclidOneEquiv.symm '' F) hG
          (euclidOneLpEquiv.symm f)) : ℝ → ℂ) x =
        (euclidOneEquiv.symm '' F).indicator (fun _ ↦ (f : ℝ → ℂ) x)
          (euclidOneEquiv.symm x) := by
      rw [hx2, hx3, Set.indicator_apply, Set.indicator_apply, hx4, euclidOneEquiv.apply_symm_apply]
    rw [hx1, hrhs]
    by_cases hxF : x ∈ F
    · have hxG : euclidOneEquiv.symm x ∈ euclidOneEquiv.symm '' F := ⟨x, hxF, rfl⟩
      simp [hxF, hxG]
    · have hxG : euclidOneEquiv.symm x ∉ euclidOneEquiv.symm '' F := by
        rintro ⟨y, hy, heq⟩
        exact hxF ((euclidOneEquiv.symm.injective heq) ▸ hy)
      simp [hxF, hxG]
  have hcomp_eq :
      (indicatorProjLp volume 2 ℂ F₁ hF₁m).comp
        (hilbertOp1D.comp (indicatorProjLp volume 2 ℂ F₂ hF₂m)) =
      euclidOneLpEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (((indicatorProjLp (HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ)))
            2 ℂ G₁ hG₁m).comp
          (hilbertOp1DEuclid.comp
            (indicatorProjLp (HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ)))
              2 ℂ G₂ hG₂m))).comp
          euclidOneLpEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, hproj_real F₁ hF₁m hG₁m,
      hproj_real F₂ hF₂m hG₂m, hilbertOp1DEuclid]
    rfl
  rw [hcomp_eq]
  have hbase := hloc G₁ G₂ hG₁c hG₂c hGdisj hG₁m hG₂m
  have h1 := hbase.comp_clm euclidOneLpEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
  convert h1.clm_comp euclidOneLpEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  ext1 f
  rfl

end HilbertTransformEuclidTransport

end Papers.arxiv_1201_1749.HomogeneousLocalization

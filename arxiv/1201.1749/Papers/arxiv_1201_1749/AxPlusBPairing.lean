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

public import Papers.arxiv_1201_1749.AxPlusBGroup
public import Papers.arxiv_1201_1749.CovariantTransform
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Haar versus Hardy Pairings on the `ax + b` Group

Formalization of the Haar and Hardy-type pairings on `AxPlusB` from Section 2.3
(`\label{sec:inverse-covar-transf}`, lines 291–331) of Vladimir V. Kisil, *Operator Covariant
Transform and Local Principle* (`arXiv:1201.1749v1`): the left-invariant Haar pairing
`(da db) / a²`, the scaling law `a₀` of the unweighted Hardy-type pairing, a concrete refutation
of left-invariance for the unweighted Hardy pairing, and the repaired `a⁻¹`-weighted Hardy pairing
on `weightedHardyDomain`.

## Main declarations

* `Papers.«arxiv-1201.1749».CovariantTransform.AxPlusB.axPlusBHaarPairing`,
  `Papers.«arxiv-1201.1749».CovariantTransform.AxPlusB.isLeftInvariantPairing_axPlusBHaarPairing`,
  `Papers.«arxiv-1201.1749».CovariantTransform.AxPlusB.axPlusBHaarPairing_eq_integral_Ioi`:
  left-invariant Haar pairing on `Lᵖ × Lᑫ` and its `(da db) / a²` iterated-integral formula.
* `Papers.«arxiv-1201.1749».CovariantTransform.AxPlusB.axPlusBHardyPairing`,
  `Papers.«arxiv-1201.1749».CovariantTransform.AxPlusB.axPlusBHardyPairing_leftRegularAction`,
  `not_isLeftInvariantPairing_axPlusBHardyPairing`:
  scaling law `a₀` and refutation of left-invariance for the unweighted Hardy pairing.
* `Papers.«arxiv-1201.1749».CovariantTransform.AxPlusB.axPlusBWeightedHardyPairing`,
  `Papers.«arxiv-1201.1749».CovariantTransform.AxPlusB.weightedHardyDomain`,
  `isLeftInvariantPairing_axPlusBWeightedHardyPairing`:
  left invariance of the `a⁻¹`-weighted repair on `weightedHardyDomain` with non-degenerate witness
  `weightedHardySampleFun`.

## Source correspondence

* `localisation-covariant.tex` (`\label{sec:inverse-covar-transf}`,
  `arXiv:1201.1749v1`): left Haar pairing (Eq. `\label{eq:haar-pairing}`, lines 291–301) and
  Hardy-type pairing (Eq. `\label{eq:hardy-pairing}`, lines 303–308).

## Formalization notes

* **Missing `a⁻¹` weight in Eq. `\label{eq:hardy-pairing}` (lines 303–308)**: the unweighted
  slice pairing `lim_{a → 0⁺} ∫ b, f₁(a, b) * star (f₂(a, b)) db` scales by `a₀` under
  `Λ(a₀, b₀)` (`axPlusBHardyPairing_leftRegularAction`) and fails left-invariance on
  `f₀(a, b) = 1_{[0, 1]}(b)` (`not_isLeftInvariantPairing_axPlusBHardyPairing`). Multiplying
  by `a⁻¹` yields a non-degenerate left-invariant pairing `axPlusBWeightedHardyPairing` on
  `weightedHardyDomain` (`weightedHardySampleFun_mem_domain`,
  `axPlusBWeightedHardyPairing_sample_self`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1201_1749.CovariantTransform.AxPlusB

/-! ### 1. Left Haar pairing on `AxPlusB` -/

/-- The left Haar pairing on `AxPlusB` (`\label{eq:haar-pairing}`):
`∫ p, f₁ p * star (f₂ p) ∂axPlusBHaarMeasure`. -/
noncomputable def axPlusBHaarPairing (f₁ f₂ : AxPlusB → ℂ) : ℂ :=
  haarPairing axPlusBHaarMeasure f₁ f₂

theorem axPlusBHaarPairing_def (f₁ f₂ : AxPlusB → ℂ) :
    axPlusBHaarPairing f₁ f₂ = ∫ p : AxPlusB, f₁ p * star (f₂ p) ∂axPlusBHaarMeasure := rfl

/-- Left invariance of `axPlusBHaarPairing` on `Lᵖ`/`Lᑫ` pairing domains (including `L²`). -/
theorem isLeftInvariantPairing_axPlusBHaarPairing (p q : ℝ≥0∞) :
    IsLeftInvariantPairing axPlusBHaarPairing
      (lpPairingDomain axPlusBHaarMeasure p) (lpPairingDomain axPlusBHaarMeasure q) :=
  isLeftInvariantPairing_haar axPlusBHaarMeasure p q

/-- Iterated-integral form `(da db) / a²` of `axPlusBHaarPairing` for integrable products. -/
theorem axPlusBHaarPairing_eq_integral_Ioi {f₁ f₂ : AxPlusB → ℂ}
    (hf : Integrable (fun p : AxPlusB ↦ f₁ p * star (f₂ p)) axPlusBHaarMeasure) :
    axPlusBHaarPairing f₁ f₂ = ∫ a in Set.Ioi (0 : ℝ), ∫ b : ℝ,
      (if ha : 0 < a then f₁ ⟨⟨a, ha⟩, b⟩ * star (f₂ ⟨⟨a, ha⟩, b⟩) * ((a ^ 2 : ℝ)⁻¹ : ℂ)
      else 0) := by
  let w : AxPlusB → ℝ≥0 := fun p ↦ ⟨(p.fst.val ^ 2)⁻¹, by positivity⟩
  have hw_meas : Measurable w := (((PosReal.continuous_val.comp
    (continuous_fst.comp homeomorphProd.continuous)).pow 2).inv₀
      (fun p ↦ pow_ne_zero 2 p.fst.pos.ne') |>.subtype_mk _).measurable
  have hmeas_eq : axPlusBHaarMeasure = axPlusBBaseMeasure.withDensity (fun p ↦ w p) := by
    rw [axPlusBHaarMeasure_def]; congr 1 with p
    exact ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.2 (sq_nonneg p.fst.val))
  rw [axPlusBHaarPairing_def]; change ∫ p : AxPlusB, f₁ p * star (f₂ p) ∂axPlusBHaarMeasure = _
  rw [hmeas_eq, integral_withDensity_eq_integral_smul hw_meas]
  have hf_base : Integrable (fun p : AxPlusB ↦ w p • (f₁ p * star (f₂ p))) axPlusBBaseMeasure := by
    rw [← integrable_withDensity_iff_integrable_smul hw_meas]; simpa [hmeas_eq] using hf
  have hf_prod : Integrable (fun p : PosReal × ℝ ↦
      w (mk p.1 p.2) • (f₁ (mk p.1 p.2) * star (f₂ (mk p.1 p.2))))
      (PosReal.posRealVolume.prod volume) :=
    (measurableEquivProd.symm.measurableEmbedding.integrable_map_iff (g := fun p ↦
      w p • (f₁ p * star (f₂ p)))).1 hf_base
  rw [axPlusBBaseMeasure_def, integral_map measurableEquivProd.symm.measurable.aemeasurable
    hf_base.aestronglyMeasurable]
  change ∫ p : PosReal × ℝ, w (mk p.1 p.2) • (f₁ (mk p.1 p.2) * star (f₂ (mk p.1 p.2)))
      ∂(PosReal.posRealVolume.prod volume) = _
  rw [integral_prod _ hf_prod]; dsimp only
  have hsub := PosReal.integral_posRealVolume_eq_Ioi (fun a : ℝ ↦ ∫ b : ℝ, if ha : 0 < a then
    ((a ^ 2 : ℝ)⁻¹ : ℝ) • (f₁ (mk ⟨a, ha⟩ b) * star (f₂ (mk ⟨a, ha⟩ b))) else 0)
  have hlhs : (∫ x : PosReal, (∫ y : ℝ, w (mk x y) • (f₁ (mk x y) * star (f₂ (mk x y))))
        ∂PosReal.posRealVolume) =
      ∫ x : PosReal, (∫ b : ℝ, if ha : 0 < x.val then
        ((x.val ^ 2 : ℝ)⁻¹ : ℝ) • (f₁ (mk ⟨x.val, ha⟩ b) * star (f₂ (mk ⟨x.val, ha⟩ b))) else 0)
        ∂PosReal.posRealVolume :=
    integral_congr_ae (ae_of_all _ fun x ↦ by simp only [x.pos, ↓reduceDIte]; rfl)
  rw [hlhs, hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) ↦ ?_
  simp only [ha, ↓reduceDIte]; refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
  change (((a ^ 2)⁻¹ : ℝ) • (f₁ ⟨⟨a, ha⟩, b⟩ * star (f₂ ⟨⟨a, ha⟩, b⟩))) = _
  rw [Complex.real_smul]; push_cast; ring

/-! ### 2. Hardy-type pairing, scaling law, counterexample, and weighted repair -/

/-- Unweighted Hardy-type pairing `lim_{a → 0⁺} ∫ b, f₁ (a, b) * star (f₂ (a, b)) db`. -/
noncomputable def axPlusBHardyPairing (f₁ f₂ : AxPlusB → ℂ) : ℂ := Filter.limUnder (𝓝[>] (0 : ℝ))
  fun a ↦ ∫ b : ℝ, if ha : 0 < a then f₁ ⟨⟨a, ha⟩, b⟩ * star (f₂ ⟨⟨a, ha⟩, b⟩) else 0

theorem axPlusBHardyPairing_def (f₁ f₂ : AxPlusB → ℂ) : axPlusBHardyPairing f₁ f₂ =
    Filter.limUnder (𝓝[>] (0 : ℝ)) fun a ↦
      ∫ b : ℝ, if ha : 0 < a then f₁ ⟨⟨a, ha⟩, b⟩ * star (f₂ ⟨⟨a, ha⟩, b⟩) else 0 := rfl

private theorem tendsto_mul_left_nhdsGT {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun a : ℝ ↦ c * a) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  nth_rw 1 [← comap_mulLeft_nhdsGT_zero hc]; exact tendsto_comap

private theorem hardySlice_eq (f₁ f₂ : AxPlusB → ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ b : ℝ, if h : 0 < a then f₁ ⟨⟨a, h⟩, b⟩ * star (f₂ ⟨⟨a, h⟩, b⟩) else 0) =
      ∫ b : ℝ, f₁ (mk ⟨a, ha⟩ b) * star (f₂ (mk ⟨a, ha⟩ b)) := by
  simp only [ha, ↓reduceDIte]

private theorem hardySlice_leftRegularAction (a₀ : PosReal) (b₀ : ℝ) (f₁ f₂ : AxPlusB → ℂ)
    {a : ℝ} (ha : 0 < a) : (∫ b : ℝ, (leftRegularAction (mk a₀ b₀) f₁) (mk ⟨a, ha⟩ b) *
      star ((leftRegularAction (mk a₀ b₀) f₂) (mk ⟨a, ha⟩ b))) = (a₀.val : ℂ) * ∫ b : ℝ,
        f₁ (mk ⟨a₀.val⁻¹ * a, mul_pos (inv_pos.mpr a₀.pos) ha⟩ b) *
          star (f₂ (mk ⟨a₀.val⁻¹ * a, mul_pos (inv_pos.mpr a₀.pos) ha⟩ b)) := by
  let h : ℝ → ℂ := fun u ↦ f₁ (mk ⟨a₀.val⁻¹ * a, mul_pos (inv_pos.mpr a₀.pos) ha⟩ u) *
    star (f₂ (mk ⟨a₀.val⁻¹ * a, mul_pos (inv_pos.mpr a₀.pos) ha⟩ u))
  have hcomp : (fun b : ℝ ↦ (leftRegularAction (mk a₀ b₀) f₁) (mk ⟨a, ha⟩ b) *
      star ((leftRegularAction (mk a₀ b₀) f₂) (mk ⟨a, ha⟩ b))) =
      fun b : ℝ ↦ h (a₀.val⁻¹ * (b + (-b₀))) := by
    ext b; simp only [leftRegularAction_apply, inv_mul_mk]; rfl
  rw [hcomp, integral_add_right_eq_self (fun b : ℝ ↦ h (a₀.val⁻¹ * b)) (-b₀),
    Measure.integral_comp_mul_left h a₀.val⁻¹, inv_inv, abs_of_pos a₀.pos, Complex.real_smul]

/-- Slice integrability of `f₁ * star f₂` is preserved by `leftRegularAction`. -/
theorem integrable_hardySlice_leftRegularAction (g : AxPlusB) {f₁ f₂ : AxPlusB → ℂ}
    (hint : ∀ a : PosReal, Integrable (fun b : ℝ ↦ f₁ ⟨a, b⟩ * star (f₂ ⟨a, b⟩))) (a : PosReal) :
    Integrable (fun b : ℝ ↦
      (leftRegularAction g f₁) ⟨a, b⟩ * star ((leftRegularAction g f₂) ⟨a, b⟩)) := by
  obtain ⟨a₀, b₀, rfl⟩ : ∃ a₀ b₀, g = mk a₀ b₀ := ⟨g.fst, g.snd, rfl⟩
  have hcomp : (fun b : ℝ ↦ (leftRegularAction (mk a₀ b₀) f₁) ⟨a, b⟩ *
        star ((leftRegularAction (mk a₀ b₀) f₂) ⟨a, b⟩)) = fun b : ℝ ↦
      (fun u : ℝ ↦ f₁ ⟨a₀⁻¹ * a, u⟩ * star (f₂ ⟨a₀⁻¹ * a, u⟩)) (a₀.val⁻¹ * (b + (-b₀))) := by
    ext b; simp only [leftRegularAction_apply, inv_mul_mk]
  rw [hcomp]; exact ((hint (a₀⁻¹ * a)).comp_mul_left' (inv_ne_zero a₀.pos.ne')).comp_add_right (-b₀)

/-- Scaling law for `axPlusBHardyPairing`: left translation by `(a₀, b₀)` scales by `a₀`. -/
theorem axPlusBHardyPairing_leftRegularAction (g : AxPlusB) {f₁ f₂ : AxPlusB → ℂ}
    (hlim : ∃ L : ℂ, Filter.Tendsto (fun a : ℝ ↦
        ∫ b : ℝ, if ha : 0 < a then f₁ ⟨⟨a, ha⟩, b⟩ * star (f₂ ⟨⟨a, ha⟩, b⟩) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    axPlusBHardyPairing (leftRegularAction g f₁) (leftRegularAction g f₂) =
      (g.fst.val : ℂ) * axPlusBHardyPairing f₁ f₂ := by
  obtain ⟨a₀, b₀, rfl⟩ : ∃ a₀ b₀, g = mk a₀ b₀ := ⟨g.fst, g.snd, rfl⟩; obtain ⟨L, hL⟩ := hlim
  have ht : Filter.Tendsto (fun a : ℝ ↦ ∫ b : ℝ, if ha : 0 < a then
        (leftRegularAction (mk a₀ b₀) f₁) ⟨⟨a, ha⟩, b⟩ *
          star ((leftRegularAction (mk a₀ b₀) f₂) ⟨⟨a, ha⟩, b⟩) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 ((a₀.val : ℂ) * L)) := by
    refine (tendsto_const_nhds.mul (hL.comp (tendsto_mul_left_nhdsGT (inv_pos.mpr a₀.pos)))).congr'
      ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    have ha' : 0 < a₀.val⁻¹ * a := mul_pos (inv_pos.mpr a₀.pos) ha; dsimp only [Function.comp_apply]
    rw [hardySlice_eq _ _ ha, hardySlice_eq _ _ ha', hardySlice_leftRegularAction a₀ b₀ f₁ f₂ ha]
  rw [axPlusBHardyPairing_def, axPlusBHardyPairing_def, ht.limUnder_eq, hL.limUnder_eq]

/-- Combined slice-integrability and scaling-law theorem for `axPlusBHardyPairing`. -/
theorem axPlusBHardyPairing_leftRegularAction_of_integrable (g : AxPlusB) {f₁ f₂ : AxPlusB → ℂ}
    (hint : ∀ a : PosReal, Integrable (fun b : ℝ ↦ f₁ ⟨a, b⟩ * star (f₂ ⟨a, b⟩)))
    (hlim : ∃ L : ℂ, Filter.Tendsto (fun a : ℝ ↦
        ∫ b : ℝ, if ha : 0 < a then f₁ ⟨⟨a, ha⟩, b⟩ * star (f₂ ⟨⟨a, ha⟩, b⟩) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    (∀ a : PosReal, Integrable (fun b : ℝ ↦
        (leftRegularAction g f₁) ⟨a, b⟩ * star ((leftRegularAction g f₂) ⟨a, b⟩))) ∧
      axPlusBHardyPairing (leftRegularAction g f₁) (leftRegularAction g f₂) =
        (g.fst.val : ℂ) * axPlusBHardyPairing f₁ f₂ :=
  ⟨integrable_hardySlice_leftRegularAction g hint, axPlusBHardyPairing_leftRegularAction g hlim⟩

/-- Counterexample test function `f₀(a, b) = 1_{[0, 1]}(b)` on `AxPlusB`. -/
noncomputable def hardyCounterexampleFun (p : AxPlusB) : ℂ :=
  if p.snd ∈ Set.Icc (0 : ℝ) 1 then 1 else 0

theorem hardyCounterexampleFun_def (p : AxPlusB) :
    hardyCounterexampleFun p = if p.snd ∈ Set.Icc (0 : ℝ) 1 then 1 else 0 := rfl

/-- Group element `g₀ = (2, 0) ∈ AxPlusB` witnessing non-invariance of `axPlusBHardyPairing`. -/
noncomputable def hardyCounterexampleElem : AxPlusB := ⟨⟨2, by norm_num⟩, 0⟩

theorem hardyCounterexampleElem_def :
    hardyCounterexampleElem = (⟨⟨2, by norm_num⟩, 0⟩ : AxPlusB) := rfl

private theorem hardyCounterexampleFun_slice (a : PosReal) :
    Integrable (fun b : ℝ ↦
        hardyCounterexampleFun ⟨a, b⟩ * star (hardyCounterexampleFun ⟨a, b⟩)) ∧
      (∫ b : ℝ, hardyCounterexampleFun ⟨a, b⟩ * star (hardyCounterexampleFun ⟨a, b⟩)) = 1 := by
  have heq : (fun b : ℝ ↦ hardyCounterexampleFun ⟨a, b⟩ * star (hardyCounterexampleFun ⟨a, b⟩)) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) := by
    ext b; change (if b ∈ Set.Icc (0 : ℝ) 1 then (1 : ℂ) else 0) *
      star (if b ∈ Set.Icc (0 : ℝ) 1 then (1 : ℂ) else 0) = _
    by_cases hb : b ∈ Set.Icc (0 : ℝ) 1 <;> simp [hb]
  rw [heq]
  refine ⟨(integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp)), ?_⟩
  rw [integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le zero_le_one]; simp

private theorem tendsto_hardyCounterexampleFun : Filter.Tendsto (fun a : ℝ ↦ ∫ b : ℝ,
    if ha : 0 < a then hardyCounterexampleFun ⟨⟨a, ha⟩, b⟩ *
      star (hardyCounterexampleFun ⟨⟨a, ha⟩, b⟩) else 0) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_; filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  rw [hardySlice_eq _ _ ha]; exact (hardyCounterexampleFun_slice ⟨a, ha⟩).2.symm

/-- The unweighted Hardy pairing of `hardyCounterexampleFun` with itself is `1`. -/
theorem axPlusBHardyPairing_counterexample_self :
    axPlusBHardyPairing hardyCounterexampleFun hardyCounterexampleFun = 1 :=
  tendsto_hardyCounterexampleFun.limUnder_eq

/-- Under `leftRegularAction hardyCounterexampleElem`, the unweighted Hardy pairing becomes `2`. -/
theorem axPlusBHardyPairing_counterexample_shifted :
    axPlusBHardyPairing (leftRegularAction hardyCounterexampleElem hardyCounterexampleFun)
      (leftRegularAction hardyCounterexampleElem hardyCounterexampleFun) = 2 := by
  rw [axPlusBHardyPairing_leftRegularAction hardyCounterexampleElem
    ⟨1, tendsto_hardyCounterexampleFun⟩, axPlusBHardyPairing_counterexample_self]
  norm_num [hardyCounterexampleElem_def]

/-- Slice-integrable functions on `AxPlusB` whose unweighted Hardy self-limit exists. -/
def hardyCounterexampleDomain : Set (AxPlusB → ℂ) :=
  {f | (∀ a : PosReal, Integrable (fun b : ℝ ↦ f ⟨a, b⟩ * star (f ⟨a, b⟩))) ∧
    ∃ L : ℂ, Filter.Tendsto (fun a : ℝ ↦
        ∫ b : ℝ, if ha : 0 < a then f ⟨⟨a, ha⟩, b⟩ * star (f ⟨⟨a, ha⟩, b⟩) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 L)}

/-- Refutation of left-invariance of `axPlusBHardyPairing` on `hardyCounterexampleDomain`. -/
theorem not_isLeftInvariantPairing_axPlusBHardyPairing :
    ¬ IsLeftInvariantPairing axPlusBHardyPairing
      hardyCounterexampleDomain hardyCounterexampleDomain := by
  intro hpair
  have hmem : hardyCounterexampleFun ∈ hardyCounterexampleDomain :=
    ⟨fun a ↦ (hardyCounterexampleFun_slice a).1, ⟨1, tendsto_hardyCounterexampleFun⟩⟩
  have heq := hpair hardyCounterexampleElem hardyCounterexampleFun hmem hardyCounterexampleFun hmem
  rw [axPlusBHardyPairing_counterexample_shifted, axPlusBHardyPairing_counterexample_self] at heq
  norm_num at heq

/-- Repaired weighted Hardy pairing `lim_{a → 0⁺} a⁻¹ * ∫ b, f₁ (a, b) * star (f₂ (a, b)) db`. -/
noncomputable def axPlusBWeightedHardyPairing (f₁ f₂ : AxPlusB → ℂ) : ℂ := Filter.limUnder
  (𝓝[>] (0 : ℝ)) fun a ↦ (a⁻¹ : ℂ) * ∫ b : ℝ, if ha : 0 < a then f₁ ⟨⟨a, ha⟩, b⟩ *
    star (f₂ ⟨⟨a, ha⟩, b⟩) else 0

theorem axPlusBWeightedHardyPairing_def (f₁ f₂ : AxPlusB → ℂ) : axPlusBWeightedHardyPairing f₁ f₂ =
    Filter.limUnder (𝓝[>] (0 : ℝ)) fun a ↦ (a⁻¹ : ℂ) * ∫ b : ℝ, if ha : 0 < a then
      f₁ ⟨⟨a, ha⟩, b⟩ * star (f₂ ⟨⟨a, ha⟩, b⟩) else 0 := rfl

/-- Left invariance of `axPlusBWeightedHardyPairing` whenever the weighted slice limit exists. -/
theorem axPlusBWeightedHardyPairing_leftRegularAction (g : AxPlusB) {f₁ f₂ : AxPlusB → ℂ}
    (hlim : ∃ L : ℂ, Filter.Tendsto (fun a : ℝ ↦ (a⁻¹ : ℂ) * ∫ b : ℝ, if ha : 0 < a then
        f₁ ⟨⟨a, ha⟩, b⟩ * star (f₂ ⟨⟨a, ha⟩, b⟩) else 0) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    axPlusBWeightedHardyPairing (leftRegularAction g f₁) (leftRegularAction g f₂) =
      axPlusBWeightedHardyPairing f₁ f₂ := by
  obtain ⟨a₀, b₀, rfl⟩ : ∃ a₀ b₀, g = mk a₀ b₀ := ⟨g.fst, g.snd, rfl⟩; obtain ⟨L, hL⟩ := hlim
  have ht : Filter.Tendsto (fun a : ℝ ↦ (a⁻¹ : ℂ) * ∫ b : ℝ, if ha : 0 < a then
        (leftRegularAction (mk a₀ b₀) f₁) ⟨⟨a, ha⟩, b⟩ *
          star ((leftRegularAction (mk a₀ b₀) f₂) ⟨⟨a, ha⟩, b⟩) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    refine (hL.comp (tendsto_mul_left_nhdsGT (inv_pos.mpr a₀.pos))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    have ha' : 0 < a₀.val⁻¹ * a := mul_pos (inv_pos.mpr a₀.pos) ha; dsimp only [Function.comp_apply]
    rw [hardySlice_eq _ _ ha, hardySlice_eq _ _ ha', hardySlice_leftRegularAction a₀ b₀ f₁ f₂ ha]
    have hg0 : (a₀.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a₀.pos.ne'
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'; push_cast; field_simp [hg0, ha0]
  rw [axPlusBWeightedHardyPairing_def, axPlusBWeightedHardyPairing_def, ht.limUnder_eq,
    hL.limUnder_eq]

/-- Concrete left-invariant domain for `axPlusBWeightedHardyPairing`: functions on `AxPlusB`
whose horizontal slices belong to `L²(ℝ)` and admit an `L²`-limit after `a⁻¹/²` rescaling as
`a → 0⁺`. -/
def weightedHardyDomain : Set (AxPlusB → ℂ) :=
  {f | ∃ (hf : ∀ a : PosReal, MemLp (fun b : ℝ ↦ f ⟨a, b⟩) 2 volume) (φ : ℝ →₂[volume] ℂ),
    Filter.Tendsto (fun a : ℝ ↦ if ha : 0 < a then
        ((Real.sqrt a)⁻¹ : ℂ) • (hf ⟨a, ha⟩).toLp (fun b : ℝ ↦ f ⟨⟨a, ha⟩, b⟩) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 φ)}

private theorem eLpNorm_comp_affine {c b₀ : ℝ} (hc : 0 < c) (h : ℝ → ℂ) :
    eLpNorm (fun b : ℝ ↦ h (c⁻¹ * (b - b₀))) 2 volume =
      ENNReal.ofReal (Real.sqrt c) * eLpNorm h 2 volume := by
  have heq : (fun b : ℝ ↦ h (c⁻¹ * (b - b₀))) =
      (fun b : ℝ ↦ h (c⁻¹ * b)) ∘ Homeomorph.addRight (-b₀) := by ext b; simp [sub_eq_add_neg]
  have hmap_add : Measure.map (⇑(Homeomorph.addRight (-b₀))) volume = volume :=
    (measurePreserving_add_right (volume : Measure ℝ) (-b₀)).map_eq
  have hmap_mul : Measure.map (⇑(Homeomorph.mulLeft₀ c⁻¹ (inv_ne_zero hc.ne'))) volume =
      ENNReal.ofReal c • volume := by
    simpa [abs_of_pos hc] using Real.map_volume_mul_left (inv_ne_zero hc.ne')
  have heq2 : (fun b : ℝ ↦ h (c⁻¹ * b)) = h ∘ ⇑(Homeomorph.mulLeft₀ c⁻¹ (inv_ne_zero hc.ne')) := rfl
  rw [heq, ← (Homeomorph.addRight (-b₀)).measurableEmbedding.eLpNorm_map_measure, hmap_add,
    heq2, ← (Homeomorph.mulLeft₀ c⁻¹ (inv_ne_zero hc.ne')).measurableEmbedding.eLpNorm_map_measure,
    hmap_mul, eLpNorm_smul_measure_of_ne_zero (by simp [hc]), one_div, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul, ← one_div, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_pos hc]

private theorem memLp_comp_affine {c b₀ : ℝ} (hc : 0 < c) {h : ℝ → ℂ} (hh : MemLp h 2 volume) :
    MemLp (fun b : ℝ ↦ h (c⁻¹ * (b - b₀))) 2 volume := by
  rw [memLp_iff, eLpNorm_comp_affine hc h]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    hh.eLpNorm_lt_top

private theorem coeFn_smul_toLp_sub (c : ℂ) {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    (ψ : ℝ →₂[volume] ℂ) :
    (((c • hg.toLp g - ψ : ℝ →₂[volume] ℂ) : ℝ → ℂ)) =ᵐ[volume] fun x ↦ c * g x - ψ x := by
  filter_upwards [Lp.coeFn_sub (c • hg.toLp g) ψ, Lp.coeFn_smul c (hg.toLp g), hg.coeFn_toLp]
    with x hsub hsmul hx
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsmul; rw [hsub, hsmul, hx]

/-- `weightedHardyDomain` is a left-invariant set under `leftRegularAction`. -/
theorem isLeftInvariantSet_weightedHardyDomain : IsLeftInvariantSet weightedHardyDomain := by
  rintro g f ⟨hf, φ, hlim⟩
  obtain ⟨a₀, b₀, rfl⟩ : ∃ a₀ b₀, g = mk a₀ b₀ := ⟨g.fst, g.snd, rfl⟩
  have hg : 0 < a₀.val := a₀.pos
  have hshift (a : PosReal) (b : ℝ) :
      (leftRegularAction (mk a₀ b₀) f) (mk a b) = f (mk (a₀⁻¹ * a) (a₀.val⁻¹ * (b - b₀))) := by
    change f ((mk a₀ b₀)⁻¹ * mk a b) = _; rw [inv_mul_mk]; simp [sub_eq_add_neg]
  have hf' : ∀ a : PosReal, MemLp (fun b : ℝ ↦ (leftRegularAction (mk a₀ b₀) f) ⟨a, b⟩) 2 volume :=
    fun a ↦ by simp_rw [hshift]; exact memLp_comp_affine hg (hf (a₀⁻¹ * a))
  have hφ_comp :
      MemLp (fun b : ℝ ↦ ((Real.sqrt a₀.val)⁻¹ : ℂ) * φ (a₀.val⁻¹ * (b - b₀))) 2 volume :=
    (memLp_comp_affine hg (Lp.memLp φ)).const_mul _
  refine ⟨hf', hφ_comp.toLp _, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine ((tendsto_iff_norm_sub_tendsto_zero.mp hlim).comp
    (tendsto_mul_left_nhdsGT (inv_pos.mpr hg))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  have ha' : 0 < a₀.val⁻¹ * a := mul_pos (inv_pos.mpr a₀.pos) ha; dsimp only [Function.comp_apply]
  simp only [ha, ha', ↓reduceDIte, Lp.norm_def]; congr 1
  have hae1 : ((((Real.sqrt a)⁻¹ : ℂ) • (hf' ⟨a, ha⟩).toLp (fun b : ℝ ↦
        (leftRegularAction (mk a₀ b₀) f) ⟨⟨a, ha⟩, b⟩) - hφ_comp.toLp _ : ℝ →₂[volume] ℂ) :
      ℝ → ℂ) =ᵐ[volume] fun b : ℝ ↦ ((Real.sqrt a₀.val)⁻¹ : ℂ) *
        (((Real.sqrt (a₀.val⁻¹ * a))⁻¹ : ℂ) * f (mk ⟨a₀.val⁻¹ * a, ha'⟩ (a₀.val⁻¹ * (b - b₀))) -
          φ (a₀.val⁻¹ * (b - b₀))) := by
    filter_upwards [coeFn_smul_toLp_sub ((Real.sqrt a)⁻¹ : ℂ) (hf' ⟨a, ha⟩) (hφ_comp.toLp _),
      hφ_comp.coeFn_toLp] with b hb h2
    rw [hb, h2, hshift]
    have hpos : a₀⁻¹ * ⟨a, ha⟩ = ⟨a₀.val⁻¹ * a, ha'⟩ := PosReal.ext rfl
    have hsqrt : Real.sqrt (a₀.val⁻¹ * a) * Real.sqrt a₀.val = Real.sqrt a := by
      rw [← Real.sqrt_mul (mul_nonneg (inv_nonneg.mpr hg.le) ha.le), mul_right_comm,
        inv_mul_cancel₀ hg.ne', one_mul]
    have hsqrt_c : ((Real.sqrt a₀.val)⁻¹ : ℂ) * ((Real.sqrt (a₀.val⁻¹ * a))⁻¹ : ℂ) =
        ((Real.sqrt a)⁻¹ : ℂ) := by rw [← mul_inv, ← Complex.ofReal_mul, mul_comm, hsqrt]
    rw [hpos, ← hsqrt_c, mul_sub, mul_assoc, ← mul_sub]
  rw [eLpNorm_congr_ae (coeFn_smul_toLp_sub ((Real.sqrt (a₀.val⁻¹ * a))⁻¹ : ℂ)
      (hf ⟨a₀.val⁻¹ * a, ha'⟩) φ), eLpNorm_congr_ae hae1]
  have hen : ‖((Real.sqrt a₀.val)⁻¹ : ℂ)‖ₑ = ENNReal.ofReal (Real.sqrt a₀.val)⁻¹ := by
    rw [← Complex.ofReal_inv, eNorm_eq_nnNorm, Complex.nnNorm_real, ← eNorm_eq_nnNorm,
      Real.eNorm_eq_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  change _ = eLpNorm (((Real.sqrt a₀.val)⁻¹ : ℂ) • fun b : ℝ ↦ ((Real.sqrt (a₀.val⁻¹ * a))⁻¹ : ℂ) *
      f (mk ⟨a₀.val⁻¹ * a, ha'⟩ (a₀.val⁻¹ * (b - b₀))) - φ (a₀.val⁻¹ * (b - b₀))) 2 volume
  rw [eLpNorm_const_smul, eLpNorm_comp_affine hg (fun u ↦ ((Real.sqrt (a₀.val⁻¹ * a))⁻¹ : ℂ) *
      f (mk ⟨a₀.val⁻¹ * a, ha'⟩ u) - φ u), hen, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hg).ne', ENNReal.ofReal_one, one_mul]

/-- The weighted Hardy pairing `axPlusBWeightedHardyPairing` is left-invariant on
`weightedHardyDomain × weightedHardyDomain`. -/
theorem isLeftInvariantPairing_axPlusBWeightedHardyPairing :
    IsLeftInvariantPairing axPlusBWeightedHardyPairing weightedHardyDomain weightedHardyDomain := by
  rintro g f₁ ⟨hf₁, φ₁, hlim₁⟩ f₂ ⟨hf₂, φ₂, hlim₂⟩
  have hinner : Filter.Tendsto (fun a : ℝ ↦ (a⁻¹ : ℂ) * ∫ b : ℝ,
        if ha : 0 < a then f₁ ⟨⟨a, ha⟩, b⟩ * star (f₂ ⟨⟨a, ha⟩, b⟩) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℂ φ₂ φ₁)) := by
    refine (hlim₂.inner hlim₁).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    simp only [ha, ↓reduceDIte, inner_smul_left, inner_smul_right, L2.inner_def]
    have hcongr : (fun b : ℝ ↦ inner ℂ (((hf₂ ⟨a, ha⟩).toLp (fun b ↦ f₂ ⟨⟨a, ha⟩, b⟩) :
        ℝ → ℂ) b) (((hf₁ ⟨a, ha⟩).toLp (fun b ↦ f₁ ⟨⟨a, ha⟩, b⟩) : ℝ → ℂ) b)) =ᵐ[volume]
        fun b : ℝ ↦ f₁ ⟨⟨a, ha⟩, b⟩ * star (f₂ ⟨⟨a, ha⟩, b⟩) := by
      filter_upwards [(hf₁ ⟨a, ha⟩).coeFn_toLp, (hf₂ ⟨a, ha⟩).coeFn_toLp] with b hb1 hb2
      rw [RCLike.inner_apply, hb1, hb2]; rfl
    rw [integral_congr_ae hcongr, ← mul_assoc]; congr 1; rw [starRingEnd_apply, Complex.star_def,
      map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt ha.le]
  exact axPlusBWeightedHardyPairing_leftRegularAction g ⟨inner ℂ φ₂ φ₁, hinner⟩

/-- Non-degenerate witness
`weightedHardySampleFun p = (Real.sqrt p.fst.val : ℂ) * 1_{[0, 1]}(p.snd)`
in `weightedHardyDomain` with self-pairing `1`. -/
noncomputable def weightedHardySampleFun (p : AxPlusB) : ℂ :=
  if p.snd ∈ Set.Icc (0 : ℝ) 1 then (Real.sqrt p.fst.val : ℂ) else 0

theorem weightedHardySampleFun_def (p : AxPlusB) :
    weightedHardySampleFun p =
      if p.snd ∈ Set.Icc (0 : ℝ) 1 then (Real.sqrt p.fst.val : ℂ) else 0 := rfl

/-- `weightedHardySampleFun` belongs to `weightedHardyDomain`. -/
theorem weightedHardySampleFun_mem_domain : weightedHardySampleFun ∈ weightedHardyDomain := by
  have hbase : MemLp (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 2 volume :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet 1
      (Or.inr (by simp [Real.volume_Icc]))
  have hf : ∀ a : PosReal, MemLp (fun b : ℝ ↦ weightedHardySampleFun ⟨a, b⟩) 2 volume := fun a ↦ by
    have heq : (fun b : ℝ ↦ weightedHardySampleFun ⟨a, b⟩) =
        (Real.sqrt a.val : ℂ) • Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) := by
      ext b; change (if b ∈ Set.Icc (0 : ℝ) 1 then (Real.sqrt a.val : ℂ) else 0) = _
      by_cases hb : b ∈ Set.Icc (0 : ℝ) 1 <;> simp [hb]
    rw [heq]; exact hbase.const_smul (Real.sqrt a.val : ℂ)
  refine ⟨hf, hbase.toLp _, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  simp only [ha, ↓reduceDIte]; apply Lp.ext
  filter_upwards [Lp.coeFn_smul ((Real.sqrt a)⁻¹ : ℂ) ((hf ⟨a, ha⟩).toLp _),
    (hf ⟨a, ha⟩).coeFn_toLp, hbase.coeFn_toLp] with b hsmul h1 h0
  rw [Pi.smul_apply] at hsmul; rw [h0, hsmul, h1]
  change Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) b =
    ((Real.sqrt a)⁻¹ : ℂ) • (if b ∈ Set.Icc (0 : ℝ) 1 then (Real.sqrt a : ℂ) else 0)
  by_cases hb : b ∈ Set.Icc (0 : ℝ) 1
  · simp only [hb, ↓reduceIte, Set.indicator_of_mem, smul_eq_mul]
    exact (inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne')).symm
  · simp [hb]

/-- The weighted Hardy pairing of `weightedHardySampleFun` with itself is `1`. -/
theorem axPlusBWeightedHardyPairing_sample_self :
    axPlusBWeightedHardyPairing weightedHardySampleFun weightedHardySampleFun = 1 := by
  have ht : Filter.Tendsto (fun a : ℝ ↦ (a⁻¹ : ℂ) * ∫ b : ℝ, if ha : 0 < a then
        weightedHardySampleFun ⟨⟨a, ha⟩, b⟩ * star (weightedHardySampleFun ⟨⟨a, ha⟩, b⟩)
      else 0) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a); rw [hardySlice_eq _ _ ha]
    have heq : (fun b : ℝ ↦ weightedHardySampleFun (mk ⟨a, ha⟩ b) *
          star (weightedHardySampleFun (mk ⟨a, ha⟩ b))) =
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (a : ℂ)) := by
      ext b; change (if b ∈ Set.Icc (0 : ℝ) 1 then (Real.sqrt a : ℂ) else 0) *
        star (if b ∈ Set.Icc (0 : ℝ) 1 then (Real.sqrt a : ℂ) else 0) = _
      by_cases hb : b ∈ Set.Icc (0 : ℝ) 1
      · simp only [hb, ↓reduceIte, Set.indicator_of_mem, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul, Real.mul_self_sqrt ha.le]
      · simp [hb]
    rw [heq, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le zero_le_one]; simp only [sub_zero, one_smul]
    exact (inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne')).symm
  exact ht.limUnder_eq

/-- Unitary phase representation `ρ(a, b) z = exp(i * log a) * z` of `AxPlusB` on `ℂ`. -/
noncomputable def axPlusBPhaseRep : AxPlusB →* (ℂ ≃L[ℂ] ℂ) where
  toFun p :=
    { toFun := fun z ↦ Complex.exp (Complex.I * (Real.log p.fst.val : ℂ)) * z
      invFun := fun z ↦ Complex.exp (-Complex.I * (Real.log p.fst.val : ℂ)) * z
      left_inv := fun z ↦ by
        dsimp only; rw [← mul_assoc, ← Complex.exp_add]; ring_nf; simp
      right_inv := fun z ↦ by
        dsimp only; rw [← mul_assoc, ← Complex.exp_add]; ring_nf; simp
      map_add' := fun _ _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, smul_eq_mul]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  map_one' := by
    ext z
    change Complex.exp (Complex.I * (Real.log (1 : PosReal).val : ℂ)) * z = z
    simp
  map_mul' p q := by
    ext z
    change Complex.exp (Complex.I * (Real.log (p.fst.val * q.fst.val) : ℂ)) * z =
      Complex.exp (Complex.I * (Real.log p.fst.val : ℂ)) *
        (Complex.exp (Complex.I * (Real.log q.fst.val : ℂ)) * z)
    rw [Real.log_mul p.fst.pos.ne' q.fst.pos.ne', Complex.ofReal_add, ← mul_assoc,
      ← Complex.exp_add]
    congr 2; ring

/-- Unconditional concrete joint witness for `weakInverseCovariantTransform_intertwine` on
`AxPlusB` with left Haar measure `axPlusBHaarMeasure`, unitary representation
`ρ(a, b) z = e^{i log a} z`, and compactly supported indicator `1_{[1, 2] × [0, 1]}`. -/
theorem axPlusB_weakInverseCovariantTransform_intertwine_witness :
    let ρ : AxPlusB →* (ℂ ≃L[ℂ] ℂ) := axPlusBPhaseRep
    let L : Set (AxPlusB → ℂ) :=
      {φ : AxPlusB → ℂ | Integrable (fun h : AxPlusB ↦ φ h • ρ h (1 : ℂ)) axPlusBHaarMeasure}
    let L' : Set (AxPlusB → ℂ) := {ψ : AxPlusB → ℂ | MemLp ψ ∞ axPlusBHaarMeasure}
    let S : Set AxPlusB :=
      {p : AxPlusB | p.fst.val ∈ Set.Icc (1 : ℝ) 2 ∧ p.snd ∈ Set.Icc (0 : ℝ) 1}
    let f : AxPlusB → ℂ := S.indicator (fun _ ↦ (1 : ℂ))
    IsLeftInvariantPairing (haarPairing axPlusBHaarMeasure) L L' ∧
      IsLeftInvariantSet L ∧
      IsWeakInverseCovariantTransform (haarPairing axPlusBHaarMeasure) L ρ (1 : ℂ)
        (haarInverseCovariantTransform axPlusBHaarMeasure ρ (1 : ℂ)) ∧
      (∀ ℓ : StrongDual ℂ ℂ, (fun g ↦ star (ℓ (ρ g (1 : ℂ)))) ∈ L') ∧
      f ∈ L ∧
      (∀ g : AxPlusB,
        haarInverseCovariantTransform axPlusBHaarMeasure ρ (1 : ℂ) (leftRegularAction g f) =
          ρ g (haarInverseCovariantTransform axPlusBHaarMeasure ρ (1 : ℂ) f)) ∧
      haarInverseCovariantTransform axPlusBHaarMeasure ρ (1 : ℂ) f ≠ 0 := by
  intro ρ L L' S f
  have hcont_fst : Continuous fun p : AxPlusB ↦ p.fst :=
    continuous_fst.comp homeomorphProd.continuous
  have hcont_snd : Continuous fun p : AxPlusB ↦ p.snd :=
    continuous_snd.comp homeomorphProd.continuous
  have hcont_ρ : Continuous fun g : AxPlusB ↦ ρ g (1 : ℂ) := by
    have heq : (fun g : AxPlusB ↦ ρ g (1 : ℂ)) =
        fun g : AxPlusB ↦ Complex.exp (Complex.I * (Real.log g.fst.val : ℂ)) := by
      ext g; change Complex.exp (Complex.I * (Real.log g.fst.val : ℂ)) * 1 = _; ring
    rw [heq]
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (Real.continuousOn_log.comp_continuous (PosReal.continuous_val.comp hcont_fst)
        fun g ↦ g.fst.pos.ne')))
  have hρ_cont : ∀ v : ℂ, Continuous fun g : AxPlusB ↦ ρ g v := fun v ↦ by
    have heq : (fun g : AxPlusB ↦ ρ g v) = fun g : AxPlusB ↦ (ρ g (1 : ℂ)) * v := by
      ext g; change Complex.exp (Complex.I * (Real.log g.fst.val : ℂ)) * v =
        (Complex.exp (Complex.I * (Real.log g.fst.val : ℂ)) * 1) * v; ring
    rw [heq]; exact hcont_ρ.mul continuous_const
  have hρ_unit : ∀ (g : AxPlusB) (x : ℂ), ‖ρ g x‖ = ‖x‖ := fun g x ↦ by
    change ‖Complex.exp (Complex.I * (Real.log g.fst.val : ℂ)) * x‖ = ‖x‖
    rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hS_meas : MeasurableSet S := by
    change MeasurableSet {p : AxPlusB | p.fst.val ∈ Set.Icc (1 : ℝ) 2 ∧ p.snd ∈ Set.Icc (0 : ℝ) 1}
    exact (measurableSet_Icc.preimage (PosReal.continuous_val.comp hcont_fst).measurable).inter
      (measurableSet_Icc.preimage hcont_snd.measurable)
  have hS_fin : axPlusBHaarMeasure S < ∞ := by
    have hdens : ∀ p ∈ S, ENNReal.ofReal (p.fst.val ^ 2)⁻¹ ≤ 1 := fun p hp ↦ by
      rw [ENNReal.ofReal_le_one]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hp.1.1)
    rw [axPlusBHaarMeasure_def, withDensity_apply _ hS_meas]
    refine (setLIntegral_mono_ae measurable_const.aemeasurable
      (ae_of_all _ fun p hp ↦ hdens p hp)).trans_lt ?_
    rw [setLIntegral_one]
    have hpre : AxPlusB.measurableEquivProd.symm ⁻¹' S =
        (PosReal.val ⁻¹' Set.Icc (1 : ℝ) 2) ×ˢ Set.Icc (0 : ℝ) 1 := by
      ext ⟨a, b⟩; rfl
    rw [axPlusBBaseMeasure_def, Measure.map_apply AxPlusB.measurableEquivProd.symm.measurable
      hS_meas, hpre, Measure.prod_prod]
    have hpos_lt : PosReal.posRealVolume (PosReal.val ⁻¹' Set.Icc (1 : ℝ) 2) < ∞ := by
      rw [PosReal.posRealVolume_def,
        PosReal.measurableEmbedding_val.comap_apply volume (PosReal.val ⁻¹' Set.Icc (1 : ℝ) 2)]
      exact (measure_mono (Set.image_preimage_subset _ _)).trans_lt measure_Icc_lt_top
    exact ENNReal.mul_lt_top hpos_lt measure_Icc_lt_top
  have hS_int : Integrable (fun h : AxPlusB ↦ f h • ρ h (1 : ℂ)) axPlusBHaarMeasure := by
    have heq : (fun h : AxPlusB ↦ f h • ρ h (1 : ℂ)) =
        S.indicator (fun _ ↦ (1 : ℂ)) • (fun h ↦ ρ h (1 : ℂ)) := rfl
    have hmeas_int : Measurable fun h : AxPlusB ↦ f h • ρ h (1 : ℂ) :=
      heq ▸ (measurable_const.indicator hS_meas).smul hcont_ρ.measurable
    refine ⟨hmeas_int.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ h : AxPlusB, ‖f h • ρ h (1 : ℂ)‖ₑ ∂axPlusBHaarMeasure
      _ ≤ ∫⁻ h : AxPlusB, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) h ∂axPlusBHaarMeasure := by
          refine lintegral_mono fun h ↦ ?_
          by_cases hh : h ∈ S
          · simp [f, hh, ← ofReal_norm, hρ_unit h 1]
          · simp [f, hh]
      _ = axPlusBHaarMeasure S := lintegral_indicator_one hS_meas
      _ < ∞ := hS_fin
  have hmain := haar_weakInverseCovariantTransform_intertwine axPlusBHaarMeasure ρ hρ_unit
    hρ_cont (1 : ℂ) hS_int
  have hne : haarInverseCovariantTransform axPlusBHaarMeasure ρ (1 : ℂ) f ≠ 0 := by
    rw [haarInverseCovariantTransform_def]
    have hint_re : (∫ h : AxPlusB, f h • ρ h (1 : ℂ) ∂axPlusBHaarMeasure).re =
        ∫ h : AxPlusB, (f h • ρ h (1 : ℂ)).re ∂axPlusBHaarMeasure :=
      (Complex.reCLM.integral_comp_comm hS_int).symm
    have hre_pos : 0 < (∫ h : AxPlusB, f h • ρ h (1 : ℂ) ∂axPlusBHaarMeasure).re := by
      rw [hint_re]
      have hre_eq : (fun h : AxPlusB ↦ (f h • ρ h (1 : ℂ)).re) =
          S.indicator (fun h ↦ Real.cos (Real.log h.fst.val)) := by
        ext h; by_cases hh : h ∈ S
        · simp only [f, hh, Set.indicator_of_mem, smul_eq_mul, one_mul]
          change (Complex.exp (Complex.I * (Real.log h.fst.val : ℂ)) * 1).re = _
          rw [mul_one, mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re]
        · simp [f, hh]
      have hlb_fun : ∀ h : AxPlusB,
          S.indicator (fun _ ↦ Real.cos (Real.log 2)) h ≤
            S.indicator (fun h ↦ Real.cos (Real.log h.fst.val)) h := fun h ↦ by
        by_cases hh : h ∈ S
        · simp only [hh, Set.indicator_of_mem]
          have hlog_nn : 0 ≤ Real.log h.fst.val := Real.log_nonneg hh.1.1
          have hlog_le2 : Real.log h.fst.val ≤ Real.log 2 :=
            Real.log_le_log (zero_lt_one.trans_le hh.1.1) hh.1.2
          have hlog2_lt : Real.log 2 ≤ Real.pi := by
            have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
            linarith [Real.two_le_pi]
          exact Real.strictAntiOn_cos.antitoneOn ⟨hlog_nn, hlog_le2.trans hlog2_lt⟩
            ⟨Real.log_nonneg (by norm_num), hlog2_lt⟩ hlog_le2
        · simp [hh]
      have hint_lb : IntegrableOn (fun _ : AxPlusB ↦ Real.cos (Real.log 2)) S axPlusBHaarMeasure :=
        integrableOn_const (hs := hS_fin.ne)
      have hpos_c : 0 < Real.cos (Real.log 2) := by
        have h1 : Real.log 2 < 1 := by
          have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num); linarith
        exact Real.cos_pos_of_mem_Ioo
          ⟨by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Real.pi_pos],
           by linarith [Real.two_le_pi]⟩
      have hS_pos : 0 < axPlusBHaarMeasure S := by
        rw [axPlusBHaarMeasure_def, withDensity_apply _ hS_meas]
        have hw_lb : ∀ p ∈ S, ENNReal.ofReal (1 / 4 : ℝ) ≤ ENNReal.ofReal (p.fst.val ^ 2)⁻¹ :=
          fun p hp ↦ ENNReal.ofReal_le_ofReal (by
            have h12 : p.fst.val ≤ 2 := hp.1.2
            have hsq : p.fst.val ^ 2 ≤ 4 := by nlinarith [p.fst.pos]
            rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
            exact inv_anti₀ (sq_pos_of_pos p.fst.pos) hsq)
        refine lt_of_lt_of_le ?_ (setLIntegral_mono_ae
          ((((PosReal.continuous_val.comp hcont_fst).pow 2).inv₀
            fun p ↦ pow_ne_zero 2 p.fst.pos.ne').measurable.ennreal_ofReal.aemeasurable)
          (ae_of_all _ fun p hp ↦ hw_lb p hp))
        rw [setLIntegral_const]
        have hpre : AxPlusB.measurableEquivProd.symm ⁻¹' S =
            (PosReal.val ⁻¹' Set.Icc (1 : ℝ) 2) ×ˢ Set.Icc (0 : ℝ) 1 := by
          ext ⟨a, b⟩; rfl
        have hbase_pos : 0 < axPlusBBaseMeasure S := by
          rw [axPlusBBaseMeasure_def, Measure.map_apply
            AxPlusB.measurableEquivProd.symm.measurable hS_meas, hpre, Measure.prod_prod]
          have hpos_v : 0 < PosReal.posRealVolume (PosReal.val ⁻¹' Set.Icc (1 : ℝ) 2) := by
            rw [PosReal.posRealVolume_def, PosReal.measurableEmbedding_val.comap_apply volume
              (PosReal.val ⁻¹' Set.Icc (1 : ℝ) 2)]
            have him : PosReal.val '' (PosReal.val ⁻¹' Set.Icc (1 : ℝ) 2) = Set.Icc (1 : ℝ) 2 := by
              ext x; simp only [Set.mem_image, Set.mem_preimage, Set.mem_Icc]
              exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, zero_lt_one.trans_le hx.1⟩, hx,
                rfl⟩⟩
            rw [him, Real.volume_Icc]; norm_num
          have hb_pos : 0 < (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) := by
            rw [Real.volume_Icc]; norm_num
          exact ENNReal.mul_pos hpos_v.ne' hb_pos.ne'
        exact ENNReal.mul_pos (by norm_num) hbase_pos.ne'
      have hS_real_pos : 0 < axPlusBHaarMeasure.real S :=
        ENNReal.toReal_pos hS_pos.ne' hS_fin.ne
      have hint_ind : Integrable (fun h : AxPlusB ↦ (f h • ρ h (1 : ℂ)).re) axPlusBHaarMeasure :=
        Complex.reCLM.integrable_comp hS_int
      calc 0 < Real.cos (Real.log 2) * axPlusBHaarMeasure.real S := mul_pos hpos_c hS_real_pos
        _ = ∫ h : AxPlusB, S.indicator (fun _ ↦ Real.cos (Real.log 2)) h ∂axPlusBHaarMeasure := by
            rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ h : AxPlusB, (f h • ρ h (1 : ℂ)).re ∂axPlusBHaarMeasure := by
            rw [hre_eq]
            exact integral_mono (hint_lb.integrable_indicator hS_meas) (hre_eq ▸ hint_ind) hlb_fun
    intro h0; rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2, hne⟩

end Papers.arxiv_1201_1749.CovariantTransform.AxPlusB

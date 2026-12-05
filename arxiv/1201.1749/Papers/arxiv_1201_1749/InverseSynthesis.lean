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

public import Papers.arxiv_1201_1749.SingularIntegrals
public import Papers.arxiv_1201_1749.CovariantTransform
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Hardy Pairing and Inverse Covariant Operator Synthesis on Homogeneous Groups

Formalization of the final synthesis step of Section 4 (`\label{sec:local-invar}`, lines 705–737)
of Vladimir V. Kisil, *Operator Covariant Transform and Local Principle* (`arXiv:1201.1749v1`):
the Hardy-type pairing on `Ḡ = G ⋊ ℝ₊` (`\label{eq:hardy-integral}`), its `t₀ ^ Q` scaling law and
`t ^ (-Q)` weighted invariant repair, the fiducial operator action `ρ_f(t, g) F(A) = P_{(t, g)} A
P_{(t, g)}`, and operator synthesis via the inverse covariant transform `ℳ` together with its
Riemann-sum connection to `envelopeApprox`.

## Main declarations

* `Papers.«arxiv-1201.1749».HomogeneousLocalization.hardyGroupPairing`,
  `hardyGroupPairing_leftRegularAction`, `not_isLeftInvariantPairing_hardyGroupPairing`,
  `weightedHardyGroupPairing`, `isLeftInvariantPairing_weightedHardyGroupPairing`:
  the unweighted Hardy-type pairing (`\label{eq:hardy-integral}`, line 718), its scaling factor
  `h₀.fst.val ^ homDim G`, counterexample refuting left invariance on any nontrivial homogeneous
  group, and repaired `t ^ (-homDim G)`-weighted invariant pairing on `weightedHardyGroupDomain`.
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.fiducialAction`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.fiducialAction_eq_doubleOpRep`:
  the transformed fiducial operator `ρ_f(t, g) F(A) = P_{(t, g)} A P_{(t, g)}` (lines 722–727).
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.unweightedSynthesisSlice`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.unweightedSynthesisSlice_const_one`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.normalizedSynthesisSlice`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.normalizedSynthesisSlice_const_one`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.tendsto_normalizedSynthesisSlice_mulLp`:
  the synthesis integral `ℳ` (line 732), its missing `t ^ (-homDim G) * (μG F_e)⁻¹` normalization,
  and weak (matrix-element) recovery on constant and continuous-multiplication operator fields
  (Riemann-sum approximation and `envelopeApprox` bridge live in `InverseSynthesisRiemann.lean`, and
  intertwining plus the 1D Hilbert-transform counterexample live in `InverseSynthesisErrata.lean`).

## Source correspondence

* `localisation-covariant.tex` (`\label{sec:local-invar}`,
  lines 705–737): Hardy-type pairing on `Ḡ` (Eq. `\label{eq:hardy-integral}`, lines 714–720),
  fiducial operator transformation `ρ_f(t, g)` (lines 722–727), inverse covariant transform `ℳ`
  (lines 728–733), and Riemann-sum approximation `\label{eq:envelope-approx}` (lines 734–736).

## Formalization notes

* **Missing `t ^ (-Q)` weight and conjugation in Eq. `\label{eq:hardy-integral}` (line 718)
  and missing `t ^ (-Q) * (μG F_e)⁻¹` normalization in `ℳ` (line 732)**: on any nontrivial
  homogeneous group `G` (`0 < Q = homDim G`), left translation by `(t₀, g₀)` multiplies the
  pairing by `t₀ ^ Q` (`hardyGroupPairing_leftRegularAction`, refuted by
  `not_isLeftInvariantPairing_hardyGroupPairing`), and the unweighted synthesis integral
  `∫_G ⟨ψ, P_{(t, g)} 1 P_{(t, g)} f⟩ dμ(g)` equals `t ^ Q * μG(F_e) * ⟨ψ, f⟩`
  (`unweightedSynthesisSlice_const_one`), converging to `0` rather than `⟨ψ, f⟩` as `t → 0⁺`
  (`tendsto_unweightedSynthesisSlice_const_one_zero`). Multiplying by `t ^ (-Q)` restores left
  invariance of the Hardy pairing (`isLeftInvariantPairing_weightedHardyGroupPairing`), and
  multiplying by `t ^ (-Q) * (μG F_e)⁻¹` yields exact operator synthesis
  (`normalizedSynthesisSlice_const_one`, `tendsto_normalizedSynthesisSlice_mulLp`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise Topology InnerProductSpace

namespace Papers.arxiv_1201_1749.HomogeneousLocalization

open CovariantTransform SimonenkoLocal

/-! ### 1. Hardy-type pairing on `Ḡ = G ⋊ ℝ₊` and weighted repair (lines 708–720) -/

section HardyGroupPairing

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

local notation "μG" => HomogeneousGroup.haarMeasure G

/-- Unweighted Hardy-type pairing on `HomogeneousSemidirect G` (`\label{eq:hardy-integral}`,
line 718): `lim_{t → 0⁺} ∫ g, f₁(t, g) * star (f₂(t, g)) ∂μG`. -/
noncomputable def hardyGroupPairing (f₁ f₂ : HomogeneousSemidirect G → ℂ) : ℂ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) fun t ↦
    ∫ g : G, (if ht : 0 < t then f₁ ⟨⟨t, ht⟩, g⟩ * star (f₂ ⟨⟨t, ht⟩, g⟩) else 0) ∂μG

/-- Definitional unfolding of `hardyGroupPairing`. -/
theorem hardyGroupPairing_def (f₁ f₂ : HomogeneousSemidirect G → ℂ) :
    hardyGroupPairing f₁ f₂ = Filter.limUnder (𝓝[>] (0 : ℝ)) fun t ↦
      ∫ g : G, (if ht : 0 < t then f₁ ⟨⟨t, ht⟩, g⟩ * star (f₂ ⟨⟨t, ht⟩, g⟩) else 0) ∂μG := rfl

private theorem tendsto_mul_left_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  nth_rw 1 [← comap_mulLeft_nhdsGT_zero hc]
  exact tendsto_comap

private theorem hardyGroupSlice_eq (f₁ f₂ : HomogeneousSemidirect G → ℂ) {t : ℝ} (ht : 0 < t) :
    (∫ g : G, (if h : 0 < t then f₁ ⟨⟨t, h⟩, g⟩ * star (f₂ ⟨⟨t, h⟩, g⟩) else 0) ∂μG) =
      ∫ g : G, f₁ ⟨⟨t, ht⟩, g⟩ * star (f₂ ⟨⟨t, ht⟩, g⟩) ∂μG := by
  simp only [ht, ↓reduceDIte]

private theorem inv_mul_semidirect (t₀ : PosReal) (g₀ : G) (t : PosReal) (g : G) :
    (⟨t₀, g₀⟩ : HomogeneousSemidirect G)⁻¹ * ⟨t, g⟩ =
      ⟨t₀⁻¹ * t, HomogeneousGroup.dilation t₀.val⁻¹ (g₀⁻¹ * g)⟩ := by
  ext
  · rfl
  · simp only [HomogeneousSemidirect.mul_snd, HomogeneousSemidirect.inv_fst_val,
      HomogeneousSemidirect.inv_snd, ← HomogeneousGroup.dilation_mul (inv_pos.mpr t₀.pos)]

private theorem hardyGroupSlice_leftRegularAction (t₀ : PosReal) (g₀ : G)
    (f₁ f₂ : HomogeneousSemidirect G → ℂ) {t : ℝ} (ht : 0 < t) :
    (∫ g : G, (leftRegularAction (⟨t₀, g₀⟩ : HomogeneousSemidirect G) f₁) ⟨⟨t, ht⟩, g⟩ *
        star ((leftRegularAction (⟨t₀, g₀⟩ : HomogeneousSemidirect G) f₂) ⟨⟨t, ht⟩, g⟩) ∂μG) =
      ((t₀.val ^ HomogeneousGroup.homDim G : ℝ) : ℂ) *
        ∫ u : G, f₁ ⟨⟨t₀.val⁻¹ * t, mul_pos (inv_pos.mpr t₀.pos) ht⟩, u⟩ *
          star (f₂ ⟨⟨t₀.val⁻¹ * t, mul_pos (inv_pos.mpr t₀.pos) ht⟩, u⟩) ∂μG := by
  let h : G → ℂ := fun u ↦
    f₁ ⟨⟨t₀.val⁻¹ * t, mul_pos (inv_pos.mpr t₀.pos) ht⟩, u⟩ *
      star (f₂ ⟨⟨t₀.val⁻¹ * t, mul_pos (inv_pos.mpr t₀.pos) ht⟩, u⟩)
  have hcomp : (fun g : G ↦
        (leftRegularAction (⟨t₀, g₀⟩ : HomogeneousSemidirect G) f₁) ⟨⟨t, ht⟩, g⟩ *
          star ((leftRegularAction (⟨t₀, g₀⟩ : HomogeneousSemidirect G) f₂) ⟨⟨t, ht⟩, g⟩)) =
      fun g : G ↦ h (HomogeneousGroup.dilation t₀.val⁻¹ (g₀⁻¹ * g)) := by
    ext g
    simp only [leftRegularAction_apply, inv_mul_semidirect, h]
    rfl
  rw [hcomp]
  have hmp_l : MeasurePreserving (fun g : G ↦ g₀⁻¹ * g) μG μG := measurePreserving_mul_left μG g₀⁻¹
  have h1 : (∫ g : G, h (HomogeneousGroup.dilation t₀.val⁻¹ (g₀⁻¹ * g)) ∂μG) =
      ∫ z : G, h (HomogeneousGroup.dilation t₀.val⁻¹ z) ∂μG :=
    MeasurePreserving.integral_comp hmp_l (Homeomorph.mulLeft g₀⁻¹).measurableEmbedding
      (fun z : G ↦ h (HomogeneousGroup.dilation t₀.val⁻¹ z))
  rw [h1]
  have hdil := HomogeneousGroup.integral_comp_dilation (inv_pos.mpr t₀.pos) h
  rw [hdil, Real.inv_rpow t₀.pos.le, Real.rpow_neg t₀.pos.le, inv_inv, Complex.real_smul]

/-- Slice integrability of `f₁ * star f₂` on `G` is preserved by `leftRegularAction`. -/
theorem integrable_hardyGroupSlice_leftRegularAction (h₀ : HomogeneousSemidirect G)
    {f₁ f₂ : HomogeneousSemidirect G → ℂ}
    (hint : ∀ t : PosReal, Integrable (fun g : G ↦ f₁ ⟨t, g⟩ * star (f₂ ⟨t, g⟩)) μG)
    (t : PosReal) :
    Integrable (fun g : G ↦
      (leftRegularAction h₀ f₁) ⟨t, g⟩ * star ((leftRegularAction h₀ f₂) ⟨t, g⟩)) μG := by
  obtain ⟨t₀, g₀, rfl⟩ : ∃ t₀ g₀, h₀ = ⟨t₀, g₀⟩ := ⟨h₀.fst, h₀.snd, rfl⟩
  have hcomp : (fun g : G ↦
        (leftRegularAction (⟨t₀, g₀⟩ : HomogeneousSemidirect G) f₁) ⟨t, g⟩ *
          star ((leftRegularAction (⟨t₀, g₀⟩ : HomogeneousSemidirect G) f₂) ⟨t, g⟩)) =
      fun g : G ↦ (fun u : G ↦ f₁ ⟨t₀⁻¹ * t, u⟩ * star (f₂ ⟨t₀⁻¹ * t, u⟩))
        (HomogeneousGroup.dilation t₀.val⁻¹ (g₀⁻¹ * g)) := by
    ext g
    simp only [leftRegularAction_apply, inv_mul_semidirect]
  rw [hcomp]
  have hmp_d : QuasiMeasurePreserving (HomogeneousGroup.dilation t₀.val⁻¹ : G → G) μG μG :=
    QuasiMeasurePreserving.of_map_le_smul
      (HomogeneousGroup.continuous_dilation t₀.val⁻¹).measurable
      (HomogeneousGroup.map_dilation_haarMeasure (inv_pos.mpr t₀.pos)).le
  have hqmp : MeasurePreserving (fun g : G ↦ g₀⁻¹ * g) μG μG := measurePreserving_mul_left μG g₀⁻¹
  have h1 : Integrable (fun z : G ↦
      (fun u : G ↦ f₁ ⟨t₀⁻¹ * t, u⟩ * star (f₂ ⟨t₀⁻¹ * t, u⟩))
        (HomogeneousGroup.dilation t₀.val⁻¹ z)) μG := by
    have hsm : AEStronglyMeasurable (fun z : G ↦
        (fun u : G ↦ f₁ ⟨t₀⁻¹ * t, u⟩ * star (f₂ ⟨t₀⁻¹ * t, u⟩))
          (HomogeneousGroup.dilation t₀.val⁻¹ z)) μG :=
      (hint (t₀⁻¹ * t)).1.comp_quasiMeasurePreserving hmp_d
    refine ⟨hsm, ?_⟩
    rw [HasFiniteIntegral]
    have hlin := HomogeneousGroup.lintegral_comp_dilation (inv_pos.mpr t₀.pos)
      (fun u : G ↦ ‖f₁ ⟨t₀⁻¹ * t, u⟩ * star (f₂ ⟨t₀⁻¹ * t, u⟩)‖ₑ)
    rw [hlin]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hint (t₀⁻¹ * t)).2
  exact hqmp.integrable_comp_emb (Homeomorph.mulLeft g₀⁻¹).measurableEmbedding |>.mpr h1

/-- Scaling law for `hardyGroupPairing` (Eq. `\label{eq:hardy-integral}`, line 718): left
translation by `h₀ = (t₀, g₀)` scales the unweighted Hardy pairing by `t₀ ^ homDim G`. -/
theorem hardyGroupPairing_leftRegularAction (h₀ : HomogeneousSemidirect G)
    {f₁ f₂ : HomogeneousSemidirect G → ℂ}
    (hlim : ∃ L : ℂ, Filter.Tendsto (fun t : ℝ ↦
        ∫ g : G, (if ht : 0 < t then f₁ ⟨⟨t, ht⟩, g⟩ * star (f₂ ⟨⟨t, ht⟩, g⟩) else 0) ∂μG)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    hardyGroupPairing (leftRegularAction h₀ f₁) (leftRegularAction h₀ f₂) =
      ((h₀.fst.val ^ HomogeneousGroup.homDim G : ℝ) : ℂ) * hardyGroupPairing f₁ f₂ := by
  obtain ⟨t₀, g₀, rfl⟩ : ∃ t₀ g₀, h₀ = ⟨t₀, g₀⟩ := ⟨h₀.fst, h₀.snd, rfl⟩
  obtain ⟨L, hL⟩ := hlim
  have ht : Filter.Tendsto (fun t : ℝ ↦ ∫ g : G, (if ht : 0 < t then
        (leftRegularAction (⟨t₀, g₀⟩ : HomogeneousSemidirect G) f₁) ⟨⟨t, ht⟩, g⟩ *
          star ((leftRegularAction (⟨t₀, g₀⟩ : HomogeneousSemidirect G) f₂) ⟨⟨t, ht⟩, g⟩)
      else 0) ∂μG)
      (𝓝[>] (0 : ℝ)) (𝓝 (((t₀.val ^ HomogeneousGroup.homDim G : ℝ) : ℂ) * L)) := by
    refine (tendsto_const_nhds.mul
      (hL.comp (tendsto_mul_left_nhdsGT_zero (inv_pos.mpr t₀.pos)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht' : 0 < t₀.val⁻¹ * t := mul_pos (inv_pos.mpr t₀.pos) ht
    dsimp only [Function.comp_apply]
    rw [hardyGroupSlice_eq _ _ ht, hardyGroupSlice_eq _ _ ht',
      hardyGroupSlice_leftRegularAction t₀ g₀ f₁ f₂ ht]
  rw [hardyGroupPairing_def, hardyGroupPairing_def, ht.limUnder_eq, hL.limUnder_eq]

/-- Test function `f₀(t, g) = 1_{homBall 1 1}(g)` on `HomogeneousSemidirect G`. -/
noncomputable def hardyGroupSampleFun (h : HomogeneousSemidirect G) : ℂ :=
  by classical exact if h.snd ∈ HomogeneousGroup.homBall (1 : G) 1 then 1 else 0

/-- Group element `h₀ = (2, 1) ∈ HomogeneousSemidirect G` witnessing non-invariance of
`hardyGroupPairing` whenever `G` is nontrivial. -/
noncomputable def hardyGroupSampleElem : HomogeneousSemidirect G :=
  ⟨⟨2, by norm_num⟩, 1⟩

private theorem hardyGroupSampleFun_slice (t : PosReal) :
    Integrable (fun g : G ↦
        hardyGroupSampleFun ⟨t, g⟩ * star (hardyGroupSampleFun ⟨t, g⟩)) μG ∧
      (∫ g : G, hardyGroupSampleFun ⟨t, g⟩ * star (hardyGroupSampleFun ⟨t, g⟩) ∂μG) =
        ((μG (HomogeneousGroup.homBall (1 : G) 1)).toReal : ℂ) := by
  classical
  let B := HomogeneousGroup.homBall (1 : G) 1
  have hB : MeasurableSet B := (HomogeneousGroup.isOpen_homBall 1 1).measurableSet
  have heq : (fun g : G ↦ hardyGroupSampleFun ⟨t, g⟩ * star (hardyGroupSampleFun ⟨t, g⟩)) =
      B.indicator (fun _ ↦ (1 : ℂ)) := by
    ext g
    simp only [hardyGroupSampleFun, B]
    by_cases hg : g ∈ HomogeneousGroup.homBall (1 : G) 1
    · simp [hg]
    · simp [hg]
  rw [heq]
  have hB_fin : μG B ≠ ⊤ := homBall_measure_ne_top 1 zero_lt_one
  refine ⟨(integrable_indicator_iff hB).mpr (integrableOn_const (hs := hB_fin)), ?_⟩
  rw [integral_indicator hB, setIntegral_const, Complex.real_smul, mul_one, Measure.real]

private theorem tendsto_hardyGroupSampleFun :
    Filter.Tendsto (fun t : ℝ ↦ ∫ g : G, (if ht : 0 < t then
        hardyGroupSampleFun ⟨⟨t, ht⟩, g⟩ * star (hardyGroupSampleFun ⟨⟨t, ht⟩, g⟩) else 0) ∂μG)
      (𝓝[>] (0 : ℝ)) (𝓝 ((μG (HomogeneousGroup.homBall (1 : G) 1)).toReal : ℂ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [hardyGroupSlice_eq _ _ ht]
  exact (hardyGroupSampleFun_slice ⟨t, ht⟩).2.symm

/-- Slice-integrable functions on `HomogeneousSemidirect G` whose unweighted Hardy self-limit
exists. -/
def hardyGroupSampleDomain : Set (HomogeneousSemidirect G → ℂ) :=
  {f | (∀ t : PosReal, Integrable (fun g : G ↦ f ⟨t, g⟩ * star (f ⟨t, g⟩)) μG) ∧
    ∃ L : ℂ, Filter.Tendsto (fun t : ℝ ↦
        ∫ g : G, (if ht : 0 < t then f ⟨⟨t, ht⟩, g⟩ * star (f ⟨⟨t, ht⟩, g⟩) else 0) ∂μG)
      (𝓝[>] (0 : ℝ)) (𝓝 L)}

/-- Refutation of left-invariance of the unweighted Hardy pairing (`\label{eq:hardy-integral}`,
line 718) on any nontrivial homogeneous group `G`. -/
theorem not_isLeftInvariantPairing_hardyGroupPairing [Nontrivial G] :
    ¬ IsLeftInvariantPairing (hardyGroupPairing (G := G))
      hardyGroupSampleDomain hardyGroupSampleDomain := by
  intro hpair
  have hmem : hardyGroupSampleFun ∈ hardyGroupSampleDomain :=
    ⟨fun t ↦ (hardyGroupSampleFun_slice t).1,
      ⟨((μG (HomogeneousGroup.homBall (1 : G) 1)).toReal : ℂ), tendsto_hardyGroupSampleFun⟩⟩
  have heq := hpair hardyGroupSampleElem hardyGroupSampleFun hmem hardyGroupSampleFun hmem
  rw [hardyGroupPairing_leftRegularAction hardyGroupSampleElem
    ⟨((μG (HomogeneousGroup.homBall (1 : G) 1)).toReal : ℂ), tendsto_hardyGroupSampleFun⟩,
    hardyGroupPairing_def, tendsto_hardyGroupSampleFun.limUnder_eq] at heq
  have hvol_pos : 0 < (μG (HomogeneousGroup.homBall (1 : G) 1)).toReal :=
    ENNReal.toReal_pos (homBall_measure_pos 1 zero_lt_one).ne'
      (homBall_measure_ne_top 1 zero_lt_one)
  have hQ_pos : 0 < HomogeneousGroup.homDim G := HomogeneousGroup.homDim_pos
  have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ HomogeneousGroup.homDim G :=
    Real.one_lt_rpow (by norm_num) hQ_pos
  have hre := congr_arg Complex.re heq
  simp only [hardyGroupSampleElem, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre
  nlinarith

/-- Repaired left-invariant Hardy-type pairing with the compensating `t ^ (-homDim G)` weight:
`lim_{t → 0⁺} t ^ (-homDim G) * ∫ g, f₁(t, g) * star (f₂(t, g)) ∂μG`. -/
noncomputable def weightedHardyGroupPairing (f₁ f₂ : HomogeneousSemidirect G → ℂ) : ℂ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) fun t ↦
    ((t ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) *
      ∫ g : G, (if ht : 0 < t then f₁ ⟨⟨t, ht⟩, g⟩ * star (f₂ ⟨⟨t, ht⟩, g⟩) else 0) ∂μG

/-- Definitional unfolding of `weightedHardyGroupPairing`. -/
theorem weightedHardyGroupPairing_def (f₁ f₂ : HomogeneousSemidirect G → ℂ) :
    weightedHardyGroupPairing f₁ f₂ = Filter.limUnder (𝓝[>] (0 : ℝ)) fun t ↦
      ((t ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) *
        ∫ g : G, (if ht : 0 < t then f₁ ⟨⟨t, ht⟩, g⟩ * star (f₂ ⟨⟨t, ht⟩, g⟩) else 0) ∂μG := rfl

/-- Left invariance of `weightedHardyGroupPairing` whenever the weighted slice limit exists. -/
theorem weightedHardyGroupPairing_leftRegularAction (h₀ : HomogeneousSemidirect G)
    {f₁ f₂ : HomogeneousSemidirect G → ℂ}
    (hlim : ∃ L : ℂ, Filter.Tendsto (fun t : ℝ ↦
        ((t ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) *
          ∫ g : G, (if ht : 0 < t then f₁ ⟨⟨t, ht⟩, g⟩ * star (f₂ ⟨⟨t, ht⟩, g⟩) else 0) ∂μG)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    weightedHardyGroupPairing (leftRegularAction h₀ f₁) (leftRegularAction h₀ f₂) =
      weightedHardyGroupPairing f₁ f₂ := by
  obtain ⟨t₀, g₀, rfl⟩ : ∃ t₀ g₀, h₀ = ⟨t₀, g₀⟩ := ⟨h₀.fst, h₀.snd, rfl⟩
  obtain ⟨L, hL⟩ := hlim
  have ht : Filter.Tendsto (fun t : ℝ ↦ ((t ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) *
        ∫ g : G, (if ht : 0 < t then
          (leftRegularAction (⟨t₀, g₀⟩ : HomogeneousSemidirect G) f₁) ⟨⟨t, ht⟩, g⟩ *
            star ((leftRegularAction (⟨t₀, g₀⟩ : HomogeneousSemidirect G) f₂) ⟨⟨t, ht⟩, g⟩)
        else 0) ∂μG)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    refine (hL.comp (tendsto_mul_left_nhdsGT_zero (inv_pos.mpr t₀.pos))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht' : 0 < t₀.val⁻¹ * t := mul_pos (inv_pos.mpr t₀.pos) ht
    dsimp only [Function.comp_apply]
    rw [hardyGroupSlice_eq _ _ ht, hardyGroupSlice_eq _ _ ht',
      hardyGroupSlice_leftRegularAction t₀ g₀ f₁ f₂ ht]
    have hpow : ((t ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) *
        ((t₀.val ^ HomogeneousGroup.homDim G : ℝ) : ℂ) =
        (((t₀.val⁻¹ * t) ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) := by
      norm_cast
      rw [Real.mul_rpow (inv_nonneg.mpr t₀.pos.le) ht.le, Real.inv_rpow t₀.pos.le,
        Real.rpow_neg t₀.pos.le, inv_inv, mul_comm]
    rw [← mul_assoc, hpow]
  rw [weightedHardyGroupPairing_def, weightedHardyGroupPairing_def, ht.limUnder_eq, hL.limUnder_eq]

/-- Concrete left-invariant domain for `weightedHardyGroupPairing`: functions on
`HomogeneousSemidirect G` whose horizontal `G`-slices belong to `L²(G)` and converge in `L²(G)`
after `t ^ (-homDim G / 2)` rescaling as `t → 0⁺`. -/
def weightedHardyGroupDomain : Set (HomogeneousSemidirect G → ℂ) :=
  {f | ∃ (hf : ∀ t : PosReal, MemLp (fun g : G ↦ f ⟨t, g⟩) 2 μG) (φ : Lp ℂ 2 μG),
    Filter.Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        ((t ^ (-(HomogeneousGroup.homDim G / 2)) : ℝ) : ℂ) •
          (hf ⟨t, ht⟩).toLp (fun g : G ↦ f ⟨⟨t, ht⟩, g⟩) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 φ)}

private theorem eLpNorm_comp_homAction {t₀ : ℝ} (ht₀ : 0 < t₀) (g₀ : G) (h : G → ℂ) :
    eLpNorm (fun g : G ↦ h (HomogeneousGroup.dilation t₀⁻¹ (g₀⁻¹ * g))) 2 μG =
      ENNReal.ofReal (t₀ ^ (HomogeneousGroup.homDim G / 2)) * eLpNorm h 2 μG := by
  have heq : (fun g : G ↦ h (HomogeneousGroup.dilation t₀⁻¹ (g₀⁻¹ * g))) =
      (fun z : G ↦ h (HomogeneousGroup.dilation t₀⁻¹ z)) ∘ ⇑(Homeomorph.mulLeft g₀⁻¹) := rfl
  have hmap_l : Measure.map (⇑(Homeomorph.mulLeft g₀⁻¹)) μG = μG :=
    (measurePreserving_mul_left μG g₀⁻¹).map_eq
  let e_dil : G ≃ₜ G := HomogeneousGroup.dilationHomeomorph t₀⁻¹ (inv_pos.mpr ht₀)
  have heq2 : (fun z : G ↦ h (HomogeneousGroup.dilation t₀⁻¹ z)) = h ∘ ⇑e_dil := rfl
  have hmap_d : Measure.map (⇑e_dil) μG =
      ENNReal.ofReal (t₀ ^ HomogeneousGroup.homDim G) • μG := by
    change Measure.map (HomogeneousGroup.dilation t₀⁻¹) μG = _
    rw [HomogeneousGroup.map_dilation_haarMeasure (inv_pos.mpr ht₀), Real.inv_rpow ht₀.le,
      Real.rpow_neg ht₀.le, inv_inv]
  have hpow_pos : 0 < t₀ ^ HomogeneousGroup.homDim G := Real.rpow_pos_of_pos ht₀ _
  rw [heq, ← (Homeomorph.mulLeft g₀⁻¹).measurableEmbedding.eLpNorm_map_measure, hmap_l,
    heq2, ← e_dil.measurableEmbedding.eLpNorm_map_measure,
    hmap_d, eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hpow_pos).ne', one_div,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul,
    ENNReal.ofReal_rpow_of_pos hpow_pos,
    ← Real.rpow_mul ht₀.le, div_eq_mul_inv]

private theorem memLp_comp_homAction {t₀ : ℝ} (ht₀ : 0 < t₀) (g₀ : G) {h : G → ℂ}
    (hh : MemLp h 2 μG) :
    MemLp (fun g : G ↦ h (HomogeneousGroup.dilation t₀⁻¹ (g₀⁻¹ * g))) 2 μG := by
  rw [memLp_iff, eLpNorm_comp_homAction ht₀ g₀ h]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh.eLpNorm_lt_top

private theorem coeFn_smul_toLp_sub_G (c : ℂ) {g : G → ℂ} (hg : MemLp g 2 μG)
    (ψ : Lp ℂ 2 μG) :
    (((c • hg.toLp g - ψ : Lp ℂ 2 μG) : G → ℂ)) =ᵐ[μG] fun x ↦ c * g x - ψ x := by
  filter_upwards [Lp.coeFn_sub (c • hg.toLp g) ψ, Lp.coeFn_smul c (hg.toLp g), hg.coeFn_toLp]
    with x hsub hsmul hx
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsmul
  rw [hsub, hsmul, hx]

/-- `weightedHardyGroupDomain` is left-invariant under `leftRegularAction`. -/
theorem isLeftInvariantSet_weightedHardyGroupDomain :
    IsLeftInvariantSet (weightedHardyGroupDomain (G := G)) := by
  rintro h₀ f ⟨hf, φ, hlim⟩
  obtain ⟨t₀, g₀, rfl⟩ : ∃ t₀ g₀, h₀ = ⟨t₀, g₀⟩ := ⟨h₀.fst, h₀.snd, rfl⟩
  have ht₀ : 0 < t₀.val := t₀.pos
  have hshift (t : PosReal) (g : G) :
      (leftRegularAction (⟨t₀, g₀⟩ : HomogeneousSemidirect G) f) ⟨t, g⟩ =
        f ⟨t₀⁻¹ * t, HomogeneousGroup.dilation t₀.val⁻¹ (g₀⁻¹ * g)⟩ := by
    change f ((⟨t₀, g₀⟩ : HomogeneousSemidirect G)⁻¹ * ⟨t, g⟩) = _
    rw [inv_mul_semidirect]
  have hf' : ∀ t : PosReal, MemLp (fun g : G ↦
      (leftRegularAction (⟨t₀, g₀⟩ : HomogeneousSemidirect G) f) ⟨t, g⟩) 2 μG :=
    fun t ↦ by simp_rw [hshift]; exact memLp_comp_homAction ht₀ g₀ (hf (t₀⁻¹ * t))
  have hφ_comp : MemLp (fun g : G ↦
      ((t₀.val ^ (-(HomogeneousGroup.homDim G / 2)) : ℝ) : ℂ) *
        φ (HomogeneousGroup.dilation t₀.val⁻¹ (g₀⁻¹ * g))) 2 μG :=
    (memLp_comp_homAction ht₀ g₀ (Lp.memLp φ)).const_mul _
  refine ⟨hf', hφ_comp.toLp _, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine ((tendsto_iff_norm_sub_tendsto_zero.mp hlim).comp
    (tendsto_mul_left_nhdsGT_zero (inv_pos.mpr ht₀))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have ht' : 0 < t₀.val⁻¹ * t := mul_pos (inv_pos.mpr ht₀) ht
  dsimp only [Function.comp_apply]
  simp only [ht, ht', ↓reduceDIte, Lp.norm_def]
  congr 1
  let Q2 : ℝ := HomogeneousGroup.homDim G / 2
  have hae1 : ((((t ^ (-Q2) : ℝ) : ℂ) •
        (hf' ⟨t, ht⟩).toLp (fun g : G ↦
          (leftRegularAction (⟨t₀, g₀⟩ : HomogeneousSemidirect G) f) ⟨⟨t, ht⟩, g⟩) -
        hφ_comp.toLp _ : Lp ℂ 2 μG) : G → ℂ) =ᵐ[μG]
      fun g : G ↦ ((t₀.val ^ (-Q2) : ℝ) : ℂ) *
        ((((t₀.val⁻¹ * t) ^ (-Q2) : ℝ) : ℂ) *
          f ⟨⟨t₀.val⁻¹ * t, ht'⟩, HomogeneousGroup.dilation t₀.val⁻¹ (g₀⁻¹ * g)⟩ -
          φ (HomogeneousGroup.dilation t₀.val⁻¹ (g₀⁻¹ * g))) := by
    filter_upwards [coeFn_smul_toLp_sub_G ((t ^ (-Q2) : ℝ) : ℂ) (hf' ⟨t, ht⟩) (hφ_comp.toLp _),
      hφ_comp.coeFn_toLp] with g hb h2
    rw [hb, h2, hshift]
    have hpos : t₀⁻¹ * ⟨t, ht⟩ = ⟨t₀.val⁻¹ * t, ht'⟩ := PosReal.ext rfl
    have hpow_c : ((t₀.val ^ (-Q2) : ℝ) : ℂ) * (((t₀.val⁻¹ * t) ^ (-Q2) : ℝ) : ℂ) =
        ((t ^ (-Q2) : ℝ) : ℂ) := by
      norm_cast
      rw [Real.mul_rpow (inv_nonneg.mpr ht₀.le) ht.le, Real.inv_rpow ht₀.le,
        Real.rpow_neg ht₀.le, inv_inv, ← mul_assoc,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos ht₀ _).ne', one_mul]
    rw [hpos, ← hpow_c, mul_sub, mul_assoc, ← mul_sub]
  rw [eLpNorm_congr_ae (coeFn_smul_toLp_sub_G (((t₀.val⁻¹ * t) ^ (-Q2) : ℝ) : ℂ)
      (hf ⟨t₀.val⁻¹ * t, ht'⟩) φ), eLpNorm_congr_ae hae1]
  have hen : ‖((t₀.val ^ (-Q2) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (t₀.val ^ (-Q2)) := by
    rw [eNorm_eq_nnNorm, Complex.nnNorm_real, ← eNorm_eq_nnNorm,
      Real.eNorm_eq_ofReal (Real.rpow_nonneg ht₀.le _)]
  change _ = eLpNorm (((t₀.val ^ (-Q2) : ℝ) : ℂ) • fun g : G ↦
      (((t₀.val⁻¹ * t) ^ (-Q2) : ℝ) : ℂ) *
        f ⟨⟨t₀.val⁻¹ * t, ht'⟩, HomogeneousGroup.dilation t₀.val⁻¹ (g₀⁻¹ * g)⟩ -
        φ (HomogeneousGroup.dilation t₀.val⁻¹ (g₀⁻¹ * g))) 2 μG
  rw [eLpNorm_const_smul, eLpNorm_comp_homAction ht₀ g₀ (fun u ↦
      (((t₀.val⁻¹ * t) ^ (-Q2) : ℝ) : ℂ) * f ⟨⟨t₀.val⁻¹ * t, ht'⟩, u⟩ - φ u),
    hen, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht₀.le _),
    ← Real.rpow_add ht₀, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- The repaired `t ^ (-homDim G)`-weighted Hardy pairing `weightedHardyGroupPairing` is
left-invariant on `weightedHardyGroupDomain × weightedHardyGroupDomain`. -/
theorem isLeftInvariantPairing_weightedHardyGroupPairing :
    IsLeftInvariantPairing (weightedHardyGroupPairing (G := G))
      weightedHardyGroupDomain weightedHardyGroupDomain := by
  rintro h₀ f₁ ⟨hf₁, φ₁, hlim₁⟩ f₂ ⟨hf₂, φ₂, hlim₂⟩
  have hinner : Filter.Tendsto (fun t : ℝ ↦ ((t ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) *
        ∫ g : G, (if ht : 0 < t then f₁ ⟨⟨t, ht⟩, g⟩ * star (f₂ ⟨⟨t, ht⟩, g⟩) else 0) ∂μG)
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℂ φ₂ φ₁)) := by
    refine (hlim₂.inner hlim₁).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [ht, ↓reduceDIte, inner_smul_left, inner_smul_right, L2.inner_def]
    have hcongr : (fun g : G ↦ inner ℂ
        (((hf₂ ⟨t, ht⟩).toLp (fun g ↦ f₂ ⟨⟨t, ht⟩, g⟩) : G → ℂ) g)
        (((hf₁ ⟨t, ht⟩).toLp (fun g ↦ f₁ ⟨⟨t, ht⟩, g⟩) : G → ℂ) g)) =ᵐ[μG]
        fun g : G ↦ f₁ ⟨⟨t, ht⟩, g⟩ * star (f₂ ⟨⟨t, ht⟩, g⟩) := by
      filter_upwards [(hf₁ ⟨t, ht⟩).coeFn_toLp, (hf₂ ⟨t, ht⟩).coeFn_toLp] with g hg1 hg2
      rw [RCLike.inner_apply, hg1, hg2]
      rfl
    rw [integral_congr_ae hcongr, ← mul_assoc]
    congr 1
    rw [starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Real.rpow_add ht]
    congr 2; ring
  exact weightedHardyGroupPairing_leftRegularAction h₀ ⟨inner ℂ φ₂ φ₁, hinner⟩

/-- Non-degenerate witness `f(t, g) = t ^ (homDim G / 2) * 1_{homBall 1 1}(g)` in
`weightedHardyGroupDomain`. -/
noncomputable def weightedHardyGroupSampleFun (h : HomogeneousSemidirect G) : ℂ :=
  by classical
    exact if h.snd ∈ HomogeneousGroup.homBall (1 : G) 1 then
      ((h.fst.val ^ (HomogeneousGroup.homDim G / 2) : ℝ) : ℂ)
    else 0

/-- `weightedHardyGroupSampleFun` belongs to `weightedHardyGroupDomain`. -/
theorem weightedHardyGroupSampleFun_mem_domain :
    (weightedHardyGroupSampleFun (G := G)) ∈ weightedHardyGroupDomain := by
  classical
  let B := HomogeneousGroup.homBall (1 : G) 1
  have hB : MeasurableSet B := (HomogeneousGroup.isOpen_homBall 1 1).measurableSet
  have hbase : MemLp (B.indicator (fun _ ↦ (1 : ℂ))) 2 μG :=
    memLp_indicator_const 2 hB.nullMeasurableSet 1 (Or.inr (homBall_measure_ne_top 1 zero_lt_one))
  have hf : ∀ t : PosReal, MemLp (fun g : G ↦ weightedHardyGroupSampleFun ⟨t, g⟩) 2 μG := fun t ↦ by
    have heq : (fun g : G ↦ weightedHardyGroupSampleFun ⟨t, g⟩) =
        ((t.val ^ (HomogeneousGroup.homDim G / 2) : ℝ) : ℂ) •
          B.indicator (fun _ ↦ (1 : ℂ)) := by
      ext g
      simp only [weightedHardyGroupSampleFun, B]
      by_cases hg : g ∈ HomogeneousGroup.homBall (1 : G) 1
      · simp [hg]
      · simp [hg]
    rw [heq]
    exact hbase.const_smul _
  refine ⟨hf, hbase.toLp _, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [ht, ↓reduceDIte]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul ((t ^ (-(HomogeneousGroup.homDim G / 2)) : ℝ) : ℂ)
      ((hf ⟨t, ht⟩).toLp _),
    (hf ⟨t, ht⟩).coeFn_toLp, hbase.coeFn_toLp] with g hsmul h1 h0
  rw [Pi.smul_apply] at hsmul
  rw [h0, hsmul, h1]
  simp only [weightedHardyGroupSampleFun, B]
  by_cases hg : g ∈ HomogeneousGroup.homBall (1 : G) 1
  · simp only [hg, ↓reduceIte, Set.indicator_of_mem, smul_eq_mul]
    norm_cast
    rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  · simp [hg]

/-- The repaired weighted Hardy pairing of `weightedHardyGroupSampleFun` with itself is
`(μG (homBall 1 1)).toReal > 0`. -/
theorem weightedHardyGroupPairing_sample_self :
    weightedHardyGroupPairing
        (weightedHardyGroupSampleFun (G := G)) weightedHardyGroupSampleFun =
      ((μG (HomogeneousGroup.homBall (1 : G) 1)).toReal : ℂ) := by
  classical
  let B := HomogeneousGroup.homBall (1 : G) 1
  have hB : MeasurableSet B := (HomogeneousGroup.isOpen_homBall 1 1).measurableSet
  have ht : Filter.Tendsto (fun t : ℝ ↦ ((t ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) *
        ∫ g : G, (if ht : 0 < t then
          weightedHardyGroupSampleFun ⟨⟨t, ht⟩, g⟩ *
            star (weightedHardyGroupSampleFun ⟨⟨t, ht⟩, g⟩)
        else 0) ∂μG)
      (𝓝[>] (0 : ℝ)) (𝓝 ((μG B).toReal : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hardyGroupSlice_eq _ _ ht]
    have heq : (fun g : G ↦ weightedHardyGroupSampleFun ⟨⟨t, ht⟩, g⟩ *
          star (weightedHardyGroupSampleFun ⟨⟨t, ht⟩, g⟩)) =
        B.indicator (fun _ ↦ ((t ^ HomogeneousGroup.homDim G : ℝ) : ℂ)) := by
      ext g
      simp only [weightedHardyGroupSampleFun, B]
      by_cases hg : g ∈ HomogeneousGroup.homBall (1 : G) 1
      · simp only [hg, ↓reduceIte, Set.indicator_of_mem, Complex.star_def, Complex.conj_ofReal]
        norm_cast
        rw [← Real.rpow_add ht]
        congr 1; ring
      · simp [hg]
    rw [heq, integral_indicator hB, setIntegral_const, Complex.real_smul, Measure.real]
    have hpow1 : ((t ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) *
        ((t ^ HomogeneousGroup.homDim G : ℝ) : ℂ) = 1 := by
      norm_cast
      rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
    calc ((μG B).toReal : ℂ)
      _ = 1 * ((μG B).toReal : ℂ) := (one_mul _).symm
      _ = (((t ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) *
            ((t ^ HomogeneousGroup.homDim G : ℝ) : ℂ)) * ((μG B).toReal : ℂ) := by rw [hpow1]
      _ = ((t ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) *
            (((μG B).toReal : ℂ) * ((t ^ HomogeneousGroup.homDim G : ℝ) : ℂ)) := by ring
  exact ht.limUnder_eq

end HardyGroupPairing

/-! ### 2. Transformed fiducial operator `ρ_f(t, g) F(A) = P_{(t, g)} A P_{(t, g)}`
  (lines 722–727) -/

section FiducialAction

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μG" => HomogeneousGroup.haarMeasure G
local notation "LpG" => Lp E p (HomogeneousGroup.haarMeasure G)

/-- The transformed fiducial operator `[ρ_f(t, g) F](A) = P_{(t, g)} ∘L A ∘L P_{(t, g)}`
(lines 722–727). -/
noncomputable def fiducialAction (F_e : Set G) (hFe : MeasurableSet F_e)
    (h : HomogeneousSemidirect G) (A : LpG →L[𝕜] LpG) : LpG →L[𝕜] LpG :=
  (indicatorProjLp μG p 𝕜 (h • F_e) (HomogeneousSemidirect.measurableSet_smul_set h hFe)).comp
    (A.comp (indicatorProjLp μG p 𝕜 (h • F_e)
      (HomogeneousSemidirect.measurableSet_smul_set h hFe)))

/-- Definitional unfolding of `fiducialAction`. -/
theorem fiducialAction_def (F_e : Set G) (hFe : MeasurableSet F_e)
    (h : HomogeneousSemidirect G) (A : LpG →L[𝕜] LpG) :
    fiducialAction F_e hFe h A =
      (indicatorProjLp μG p 𝕜 (h • F_e) (HomogeneousSemidirect.measurableSet_smul_set h hFe)).comp
        (A.comp (indicatorProjLp μG p 𝕜 (h • F_e)
          (HomogeneousSemidirect.measurableSet_smul_set h hFe))) := rfl

/-- At `h = 1`, `fiducialAction F_e hFe 1 A` equals `fiducialProj F_e hFe A`. -/
theorem fiducialAction_one (F_e : Set G) (hFe : MeasurableSet F_e) (A : LpG →L[𝕜] LpG) :
    fiducialAction F_e hFe 1 A = fiducialProj F_e hFe A := by
  ext1 f
  simp only [fiducialAction_def, fiducialProj_def, ContinuousLinearMap.comp_apply]
  have hset1 : (1 : HomogeneousSemidirect G) • F_e = F_e := one_smul _ F_e
  have hP := indicatorProjLp_congr (E := E) (μ := μG) (p := p) (𝕜 := 𝕜) hset1
    (HomogeneousSemidirect.measurableSet_smul_set 1 hFe) hFe
  rw [hP]

/-- Intertwining between `fiducialAction` and the diagonal double representation
`doubleOpRep h h`: `doubleOpRep h h (fiducialProj F_e hFe B) = fiducialAction F_e hFe h
(doubleOpRep h h B)`. -/
theorem doubleOpRep_fiducialProj (F_e : Set G) (hFe : MeasurableSet F_e)
    (h : HomogeneousSemidirect G) (B : LpG →L[𝕜] LpG) :
    doubleOpRep h h (fiducialProj F_e hFe B) = fiducialAction F_e hFe h (doubleOpRep h h B) := by
  ext1 f
  simp only [fiducialProj_def, fiducialAction_def, doubleOpRep_apply,
    ContinuousLinearMap.comp_apply]
  have h1 := DFunLike.congr_fun
    (semidirectLpRep_comp_indicatorProjLp (𝕜 := 𝕜) (E := E) (p := p) h hFe)
  have hL : ∀ g : LpG, semidirectLpRep (𝕜 := 𝕜) h (indicatorProjLp μG p 𝕜 F_e hFe g) =
      indicatorProjLp μG p 𝕜 (h • F_e)
        (HomogeneousSemidirect.measurableSet_smul_set h hFe) (semidirectLpRep (𝕜 := 𝕜) h g) :=
    fun g ↦ h1 g
  have hR : indicatorProjLp μG p 𝕜 F_e hFe (semidirectLpRep (𝕜 := 𝕜) h⁻¹ f) =
      semidirectLpRep (𝕜 := 𝕜) h⁻¹
        (indicatorProjLp μG p 𝕜 (h • F_e)
          (HomogeneousSemidirect.measurableSet_smul_set h hFe) f) := by
    have heq' := DFunLike.congr_fun
      (semidirectLpRep_comp_indicatorProjLp (𝕜 := 𝕜) (E := E) (p := p) h⁻¹
        (HomogeneousSemidirect.measurableSet_smul_set h hFe)) f
    rw [indicatorProjLp_congr (inv_smul_smul h F_e) _ hFe] at heq'
    exact heq'.symm
  rw [hL, hR]

/-- Expressing `fiducialAction F_e hFe h A` via `doubleOpRep` and the base fiducial projection:
`fiducialAction F_e hFe h A = doubleOpRep h h (fiducialProj F_e hFe (doubleOpRep h⁻¹ h⁻¹ A))`. -/
theorem fiducialAction_eq_doubleOpRep (F_e : Set G) (hFe : MeasurableSet F_e)
    (h : HomogeneousSemidirect G) (A : LpG →L[𝕜] LpG) :
    fiducialAction F_e hFe h A =
      doubleOpRep h h (fiducialProj F_e hFe (doubleOpRep h⁻¹ h⁻¹ A)) := by
  rw [doubleOpRep_fiducialProj, ← doubleOpRep_mul, mul_inv_cancel, doubleOpRep_one_one]

/-- Operator norm bound `‖fiducialAction F_e hFe h A‖ ≤ ‖A‖`. -/
theorem opNorm_fiducialAction_le (F_e : Set G) (hFe : MeasurableSet F_e)
    (h : HomogeneousSemidirect G) (A : LpG →L[𝕜] LpG) :
    ‖fiducialAction F_e hFe h A‖ ≤ ‖A‖ := by
  rw [fiducialAction_def]
  have hP := opNorm_indicatorProjLp_le (E := E) (μ := μG) (p := p) (𝕜 := 𝕜)
    (HomogeneousSemidirect.measurableSet_smul_set h hFe)
  calc ‖(indicatorProjLp (E := E) μG p 𝕜 (h • F_e)
          (HomogeneousSemidirect.measurableSet_smul_set h hFe)).comp
          (A.comp (indicatorProjLp (E := E) μG p 𝕜 (h • F_e)
            (HomogeneousSemidirect.measurableSet_smul_set h hFe)))‖
    _ ≤ ‖indicatorProjLp (E := E) μG p 𝕜 (h • F_e)
          (HomogeneousSemidirect.measurableSet_smul_set h hFe)‖ *
        ‖A.comp (indicatorProjLp (E := E) μG p 𝕜 (h • F_e)
          (HomogeneousSemidirect.measurableSet_smul_set h hFe))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖A‖ * 1) := mul_le_mul hP
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left hP (norm_nonneg _)))
        (norm_nonneg _) zero_le_one
    _ = ‖A‖ := by ring

/-- Essential norm bound `(fiducialAction F_e hFe h A).essentialNorm ≤ A.essentialNorm`. -/
theorem essentialNorm_fiducialAction_le (F_e : Set G) (hFe : MeasurableSet F_e)
    (h : HomogeneousSemidirect G) (A : LpG →L[𝕜] LpG) :
    (fiducialAction F_e hFe h A).essentialNorm ≤ A.essentialNorm := by
  rw [fiducialAction_def]
  have hP := opNorm_indicatorProjLp_le (E := E) (μ := μG) (p := p) (𝕜 := 𝕜)
    (HomogeneousSemidirect.measurableSet_smul_set h hFe)
  calc ((indicatorProjLp (E := E) μG p 𝕜 (h • F_e)
          (HomogeneousSemidirect.measurableSet_smul_set h hFe)).comp
          (A.comp (indicatorProjLp (E := E) μG p 𝕜 (h • F_e)
            (HomogeneousSemidirect.measurableSet_smul_set h hFe)))).essentialNorm
    _ ≤ ‖indicatorProjLp (E := E) μG p 𝕜 (h • F_e)
          (HomogeneousSemidirect.measurableSet_smul_set h hFe)‖ *
        (A.comp (indicatorProjLp (E := E) μG p 𝕜 (h • F_e)
          (HomogeneousSemidirect.measurableSet_smul_set h hFe))).essentialNorm :=
        ContinuousLinearMap.essentialNorm_comp_le_left _ _
    _ ≤ 1 * (A.essentialNorm * 1) := mul_le_mul hP
        ((ContinuousLinearMap.essentialNorm_comp_le_right _ _).trans
          (mul_le_mul_of_nonneg_left hP (ContinuousLinearMap.essentialNorm_nonneg _)))
        (ContinuousLinearMap.essentialNorm_nonneg _) zero_le_one
    _ = A.essentialNorm := by ring

/-- `fiducialAction` preserves compactness of operators. -/
theorem isCompactOperator_fiducialAction (F_e : Set G) (hFe : MeasurableSet F_e)
    (h : HomogeneousSemidirect G) {A : LpG →L[𝕜] LpG} (hA : IsCompactOperator A) :
    IsCompactOperator (fiducialAction F_e hFe h A) := by
  rw [fiducialAction_def]
  have h1 : IsCompactOperator (A.comp (indicatorProjLp μG p 𝕜 (h • F_e)
      (HomogeneousSemidirect.measurableSet_smul_set h hFe))) := by
    convert hA.comp_clm _; rfl
  convert h1.clm_comp (indicatorProjLp μG p 𝕜 (h • F_e)
    (HomogeneousSemidirect.measurableSet_smul_set h hFe))
  rfl

end FiducialAction

/-! ### 3. Operator synthesis via inverse covariant transform `ℳ` (lines 728–736) -/

section OperatorSynthesis

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

local notation "μG" => HomogeneousGroup.haarMeasure G

/-- Unweighted slice integral `∫ g : G, ⟨ψ, P_{(t, g)} A(t, g) P_{(t, g)} f⟩ ∂μG` appearing in
Kisil's inverse covariant synthesis formula `ℳ` (line 732). -/
noncomputable def unweightedSynthesisSlice (F_e : Set G) (hFe : MeasurableSet F_e)
    (A_field : HomogeneousSemidirect G → (Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG))
    (t : PosReal) (f ψ : Lp ℂ 2 μG) : ℂ :=
  ∫ g : G, inner ℂ ψ (fiducialAction F_e hFe ⟨t, g⟩ (A_field ⟨t, g⟩) f) ∂μG

/-- Repaired normalized synthesis slice with the compensating `t ^ (-homDim G) * (μG F_e)⁻¹`
factor: `(t ^ (-homDim G) * (μG F_e)⁻¹) * ∫ g : G, ⟨ψ, P_{(t, g)} A(t, g) P_{(t, g)} f⟩ ∂μG`. -/
noncomputable def normalizedSynthesisSlice (F_e : Set G) (hFe : MeasurableSet F_e)
    (A_field : HomogeneousSemidirect G → (Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG))
    (t : PosReal) (f ψ : Lp ℂ 2 μG) : ℂ :=
  (((t.val ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹ : ℝ) : ℂ)) *
    unweightedSynthesisSlice F_e hFe A_field t f ψ

/-- For the constant identity operator field `A(t, g) = 1` and any finite-measure set `F_e`,
the unweighted synthesis slice equals `(t ^ homDim G * μG F_e) * ⟨ψ, f⟩`. -/
theorem unweightedSynthesisSlice_const_one (F_e : Set G) (hFe : MeasurableSet F_e)
    (hFe_fin : μG F_e ≠ ⊤) (t : PosReal) (f ψ : Lp ℂ 2 μG) :
    unweightedSynthesisSlice F_e hFe (fun _ ↦ 1) t f ψ =
      ((t.val ^ HomogeneousGroup.homDim G * (μG F_e).toReal : ℝ) : ℂ) * inner ℂ ψ f := by
  let D : Set G := HomogeneousGroup.dilation t.val '' F_e
  have hD : MeasurableSet D :=
    (HomogeneousGroup.dilationHomeomorph t.val t.pos).toMeasurableEquiv.measurableSet_image.mpr hFe
  have hμD : μG D = ENNReal.ofReal (t.val ^ HomogeneousGroup.homDim G) * μG F_e :=
    HomogeneousGroup.haarMeasure_image_dilation t.pos F_e
  have hμD_ne_top : μG D ≠ ⊤ := by
    rw [hμD]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFe_fin
  have hmem_iff : ∀ g x : G,
      x ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e ↔ g ∈ (fun u : G ↦ x * u⁻¹) '' D := by
    intro g x
    rw [Set.mem_smul_set_iff_inv_smul_mem, HomogeneousSemidirect.inv_smul_eq]
    constructor
    · intro hx
      refine ⟨HomogeneousGroup.dilation t.val (HomogeneousGroup.dilation t.val⁻¹ (g⁻¹ * x)),
        ⟨_, hx, rfl⟩, ?_⟩
      rw [HomogeneousGroup.dilation_dilation_inv t.pos]
      simp
    · rintro ⟨u, ⟨z, hz, rfl⟩, rfl⟩
      have heq : (x * (HomogeneousGroup.dilation t.val z)⁻¹)⁻¹ * x =
          HomogeneousGroup.dilation t.val z := by
        simp [mul_inv_rev, mul_assoc]
      rw [heq, HomogeneousGroup.dilation_inv_dilation t.pos]
      exact hz
  have hinner_g : ∀ g : G,
      inner ℂ ψ (fiducialAction (E := ℂ) (p := 2) (𝕜 := ℂ) F_e hFe ⟨t, g⟩ 1 f) =
        ∫ x : G, ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
          (f x * star (ψ x)) ∂μG := by
    intro g
    have hproj2 : fiducialAction (E := ℂ) (p := 2) (𝕜 := ℂ) F_e hFe ⟨t, g⟩ 1 f =
        indicatorProjLp μG 2 ℂ ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e)
          (HomogeneousSemidirect.measurableSet_smul_set ⟨t, g⟩ hFe) f := by
      simp only [fiducialAction_def, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
        indicatorProjLp_comp_self]
    rw [hproj2, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_indicatorProjLp (E := ℂ) (p := 2) (𝕜 := ℂ)
      (HomogeneousSemidirect.measurableSet_smul_set ⟨t, g⟩ hFe) f] with x hx
    rw [hx, RCLike.inner_apply, starRingEnd_apply]
    by_cases hx_mem : x ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e
    · simp only [hx_mem, Set.indicator_of_mem, one_mul]
    · simp [hx_mem]
  have hprod_int : Integrable (fun q : G × G ↦
      ((⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) q.2 *
        (f q.2 * star (ψ q.2))) (Measure.prod μG μG) := by
    have : SecondCountableTopology G := HomogeneousGroup.secondCountableTopology G
    have hset_meas :
        MeasurableSet {q : G × G | q.2 ∈ (⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e} := by
      have heq : {q : G × G | q.2 ∈ (⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e} =
          (fun q : G × G ↦ HomogeneousGroup.dilation t.val⁻¹ (q.1⁻¹ * q.2)) ⁻¹' F_e := by
        ext q
        simp [Set.mem_smul_set_iff_inv_smul_mem, HomogeneousSemidirect.inv_smul_eq]
      rw [heq]
      exact ((HomogeneousGroup.dilationHomeomorph t.val⁻¹ (inv_pos.mpr t.pos)).continuous.comp
        (continuous_fst.inv.mul continuous_snd)).measurable hFe
    have hsm_ind : AEStronglyMeasurable (fun q : G × G ↦
        ((⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) q.2)
        (Measure.prod μG μG) := by
      have hind_eq : (fun q : G × G ↦
          ((⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) q.2) =
          {q : G × G | q.2 ∈ (⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e}.indicator
            (fun _ ↦ (1 : ℂ)) := by
        ext q
        by_cases hq : q.2 ∈ (⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e <;> simp [hq]
      rw [hind_eq]
      exact AEStronglyMeasurable.indicator aestronglyMeasurable_const hset_meas
    have hsm_tail : AEStronglyMeasurable (fun q : G × G ↦ f q.2 * star (ψ q.2))
        (Measure.prod μG μG) :=
      ((Lp.aestronglyMeasurable f).comp_snd (μ := μG)).mul
        ((continuous_star.aestronglyMeasurable.comp_aemeasurable
          (Lp.aestronglyMeasurable ψ).aemeasurable).comp_snd (μ := μG))
    have hsm : AEStronglyMeasurable (fun q : G × G ↦
        ((⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) q.2 *
          (f q.2 * star (ψ q.2))) (Measure.prod μG μG) := hsm_ind.mul hsm_tail
    refine ⟨hsm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hsm.aemeasurable.eNorm]
    have hstep : ∀ x : G,
        ∫⁻ g : G, ‖((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
          (f x * star (ψ x))‖ₑ ∂μG ≤
          μG D * ‖f x * star (ψ x)‖ₑ := fun x ↦ by
      have heq_pre : (fun u : G ↦ x * u⁻¹) '' D = (fun g : G ↦ g⁻¹ * x) ⁻¹' D := by
        ext g
        simp only [Set.mem_image, Set.mem_preimage]
        refine ⟨?_, fun hg ↦ ⟨g⁻¹ * x, hg, by simp [mul_inv_rev]⟩⟩
        rintro ⟨u, hu, rfl⟩
        simpa [mul_inv_rev] using hu
      have hslice_meas : MeasurableSet ((fun u : G ↦ x * u⁻¹) '' D) := by
        rw [heq_pre]
        exact (continuous_inv.mul continuous_const).measurable hD
      have hmp_gx : MeasurePreserving (fun g : G ↦ g⁻¹ * x) μG μG :=
        (measurePreserving_mul_right μG x).comp (Measure.measurePreserving_inv μG)
      calc ∫⁻ g : G, ‖((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
            (f x * star (ψ x))‖ₑ ∂μG
        _ ≤ ∫⁻ g : G, ((fun u : G ↦ x * u⁻¹) '' D).indicator
              (fun _ ↦ ‖f x * star (ψ x)‖ₑ) g ∂μG := by
            refine lintegral_mono fun g ↦ ?_
            by_cases hg : g ∈ (fun u : G ↦ x * u⁻¹) '' D
            · have hxg : x ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e := (hmem_iff g x).mpr hg
              simp [hg, hxg]
            · have hxg : x ∉ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e :=
                fun h ↦ hg ((hmem_iff g x).mp h)
              simp [hg, hxg]
        _ = μG ((fun u : G ↦ x * u⁻¹) '' D) * ‖f x * star (ψ x)‖ₑ := by
            rw [lintegral_indicator_const hslice_meas, mul_comm]
        _ = μG D * ‖f x * star (ψ x)‖ₑ := by
            rw [heq_pre, hmp_gx.measure_preimage hD.nullMeasurableSet]
    have hinner_int : Integrable (fun x : G ↦ f x * star (ψ x)) μG := by
      have hL2 := L2.integrable_inner (𝕜 := ℂ) ψ f
      refine hL2.congr ?_
      filter_upwards with x
      rw [RCLike.inner_apply, starRingEnd_apply]
    have hlint_mono :
        (∫⁻ x : G, ∫⁻ g : G,
          ‖((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
            (f x * star (ψ x))‖ₑ ∂μG ∂μG) ≤
        ∫⁻ x : G, μG D * ‖f x * star (ψ x)‖ₑ ∂μG := lintegral_mono hstep
    exact (hlint_mono.trans_eq (lintegral_const_mul' _ _ hμD_ne_top)).trans_lt
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hμD_ne_top) hinner_int.2)
  dsimp only [unweightedSynthesisSlice]
  simp_rw [hinner_g]
  rw [integral_integral_swap hprod_int]
  have hinner_x : ∀ x : G,
      (∫ g : G, ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
        (f x * star (ψ x)) ∂μG) =
      ((t.val ^ HomogeneousGroup.homDim G * (μG F_e).toReal : ℝ) : ℂ) * (f x * star (ψ x)) := by
    intro x
    rw [integral_mul_const]
    congr 1
    have hslice_iff : ∀ g : G,
        x ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e ↔ g ∈ (fun g : G ↦ g⁻¹ * x) ⁻¹' D := by
      intro g
      rw [hmem_iff]
      simp only [Set.mem_image, Set.mem_preimage]
      refine ⟨?_, fun hg ↦ ⟨g⁻¹ * x, hg, by simp [mul_inv_rev]⟩⟩
      rintro ⟨u, hu, rfl⟩
      simpa [mul_inv_rev] using hu
    have hind_g : (fun g : G ↦
        ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x) =
        ((fun g : G ↦ g⁻¹ * x) ⁻¹' D).indicator (fun _ ↦ (1 : ℂ)) := by
      ext g
      by_cases hg : g ∈ (fun g : G ↦ g⁻¹ * x) ⁻¹' D
      · have hxg : x ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e := (hslice_iff g).mpr hg
        simp [hg, hxg]
      · have hxg : x ∉ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e :=
          fun h ↦ hg ((hslice_iff g).mp h)
        simp [hg, hxg]
    have hmeas_pre : MeasurableSet ((fun g : G ↦ g⁻¹ * x) ⁻¹' D) :=
      (continuous_inv.mul continuous_const).measurable hD
    have hmp_gx : MeasurePreserving (fun g : G ↦ g⁻¹ * x) μG μG :=
      (measurePreserving_mul_right μG x).comp (Measure.measurePreserving_inv μG)
    rw [hind_g, integral_indicator hmeas_pre, setIntegral_const, Complex.real_smul, mul_one,
      Measure.real, hmp_gx.measure_preimage hD.nullMeasurableSet, hμD, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg t.pos.le _)]
  simp_rw [hinner_x]
  rw [integral_const_mul, L2.inner_def]
  congr 1

/-- On any nontrivial homogeneous group `G`, the unweighted synthesis slice for `A(t, g) = 1`
converges to `0` (rather than `⟨ψ, f⟩`) as `t → 0⁺`, demonstrating why the `t ^ (-homDim G)`
normalization factor is required. -/
theorem tendsto_unweightedSynthesisSlice_const_one_zero [Nontrivial G]
    (F_e : Set G) (hFe : MeasurableSet F_e) (hFe_fin : μG F_e ≠ ⊤) (f ψ : Lp ℂ 2 μG) :
    Filter.Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        unweightedSynthesisSlice F_e hFe (fun _ ↦ 1) ⟨t, ht⟩ f ψ else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hQ : 0 < HomogeneousGroup.homDim G := HomogeneousGroup.homDim_pos
  have hlim : Filter.Tendsto (fun t : ℝ ↦
      ((t ^ HomogeneousGroup.homDim G * (μG F_e).toReal : ℝ) : ℂ) * inner ℂ ψ f)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : (0 : ℂ) = (((0 : ℝ) * (μG F_e).toReal : ℝ) : ℂ) * inner ℂ ψ f := by simp
    rw [h0]
    have hrpow : Filter.Tendsto (fun t : ℝ ↦ t ^ HomogeneousGroup.homDim G) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hc := (continuous_id.rpow_const (fun _ ↦ Or.inr hQ.le)).tendsto 0
      simpa [Real.zero_rpow hQ.ne'] using hc
    exact ((Complex.continuous_ofReal.tendsto _).comp
      (hrpow.mul_const (μG F_e).toReal)).mono_left nhdsWithin_le_nhds |>.mul_const _
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [ht, ↓reduceDIte]
  exact (unweightedSynthesisSlice_const_one F_e hFe hFe_fin ⟨t, ht⟩ f ψ).symm

/-- Exact recovery of the identity operator at every scale `t > 0` by
`normalizedSynthesisSlice` whenever `0 < μG F_e < ⊤`. -/
theorem normalizedSynthesisSlice_const_one (F_e : Set G) (hFe : MeasurableSet F_e)
    (hFe_pos : 0 < μG F_e) (hFe_fin : μG F_e ≠ ⊤) (t : PosReal) (f ψ : Lp ℂ 2 μG) :
    normalizedSynthesisSlice F_e hFe (fun _ ↦ 1) t f ψ = inner ℂ ψ f := by
  rw [normalizedSynthesisSlice,
    unweightedSynthesisSlice_const_one F_e hFe hFe_fin t f ψ, ← mul_assoc]
  have hvol_pos : 0 < (μG F_e).toReal := ENNReal.toReal_pos hFe_pos.ne' hFe_fin
  have hnorm1 : (((t.val ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹ : ℝ) : ℂ)) *
      ((t.val ^ HomogeneousGroup.homDim G * (μG F_e).toReal : ℝ) : ℂ) = 1 := by
    norm_cast
    rw [mul_assoc, mul_left_comm ((μG F_e).toReal)⁻¹, inv_mul_cancel₀ hvol_pos.ne', mul_one,
      ← Real.rpow_add t.pos, neg_add_cancel, Real.rpow_zero]
  rw [hnorm1, one_mul]

/-- Strong convergence of the normalized synthesis integral `ℳ` on the local-freeze operator
field `A(t, g) = Φ(g) • 1` (`Φ : G →ᵇ ℂ`) to the continuous multiplication operator
`(scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top` as `t → 0⁺`, for any compact neighborhood
`F_e` of `1`. -/
theorem tendsto_normalizedSynthesisSlice_mulLp (Φ : G →ᵇ ℂ)
    (F_e : Set G) (hFe : MeasurableSet F_e) (hFe_compact : IsCompact F_e)
    (hFe_nhds : F_e ∈ 𝓝 (1 : G)) (f ψ : Lp ℂ 2 μG) :
    Filter.Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        normalizedSynthesisSlice F_e hFe (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG))
          ⟨t, ht⟩ f ψ
      else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℂ ψ ((scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top f))) := by
  have : T2Space G := HomogeneousGroup.t2Space G
  have hFe_pos : 0 < μG F_e := IsOpen.measure_pos μG isOpen_interior
    (Set.nonempty_of_mem (mem_interior_iff_mem_nhds.mpr hFe_nhds)) |>.trans_le
      (measure_mono interior_subset)
  have hFe_fin : μG F_e ≠ ⊤ := hFe_compact.measure_lt_top.ne
  have hvol_pos : 0 < (μG F_e).toReal := ENNReal.toReal_pos hFe_pos.ne' hFe_fin
  obtain ⟨R0, hF_sub0⟩ :=
    hFe_compact.bddAbove_image HomogeneousGroup.continuous_homNorm.continuousOn
  let R : ℝ := max 1 (R0 + 1)
  have hR : 0 < R := by positivity
  have hF_sub : F_e ⊆ HomogeneousGroup.homBall (1 : G) R := fun z hz ↦ by
    rw [HomogeneousGroup.mem_homBall_iff, HomogeneousGroup.homDist_one_left]
    exact lt_of_le_of_lt (hF_sub0 ⟨z, hz, rfl⟩) (lt_of_lt_of_le (lt_add_one R0) (le_max_right _ _))
  let D : PosReal → Set G := fun t ↦ HomogeneousGroup.dilation t.val '' F_e
  have hD_meas : ∀ t : PosReal, MeasurableSet (D t) := fun t ↦
    (HomogeneousGroup.dilationHomeomorph t.val t.pos).toMeasurableEquiv.measurableSet_image.mpr
      hFe
  have hμD :
      ∀ t : PosReal, μG (D t) = ENNReal.ofReal (t.val ^ HomogeneousGroup.homDim G) * μG F_e :=
    fun t ↦ HomogeneousGroup.haarMeasure_image_dilation t.pos F_e
  have hmem_iff : ∀ (t : PosReal) (g x : G),
      x ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e ↔ g ∈ (fun u : G ↦ x * u⁻¹) '' D t := by
    intro t g x
    rw [Set.mem_smul_set_iff_inv_smul_mem, HomogeneousSemidirect.inv_smul_eq]
    constructor
    · intro hx
      refine ⟨HomogeneousGroup.dilation t.val (HomogeneousGroup.dilation t.val⁻¹ (g⁻¹ * x)),
        ⟨_, hx, rfl⟩, ?_⟩
      rw [HomogeneousGroup.dilation_dilation_inv t.pos]
      simp
    · rintro ⟨u, ⟨z, hz, rfl⟩, rfl⟩
      have heq : (x * (HomogeneousGroup.dilation t.val z)⁻¹)⁻¹ * x =
          HomogeneousGroup.dilation t.val z := by
        simp [mul_inv_rev, mul_assoc]
      rw [heq, HomogeneousGroup.dilation_inv_dilation t.pos]
      exact hz
  have hinner_int : Integrable (fun x : G ↦ f x * star (ψ x)) μG := by
    refine (L2.integrable_inner (𝕜 := ℂ) ψ f).congr ?_
    filter_upwards with x
    rw [RCLike.inner_apply, starRingEnd_apply]
  have hslice_eq : ∀ t : PosReal,
      normalizedSynthesisSlice F_e hFe (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG))
        t f ψ -
      normalizedSynthesisSlice F_e hFe (fun _ ↦ 1) t
        ((scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top f) ψ =
      ∫ x : G, ((t.val ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹ : ℝ) : ℂ) *
        ((∫ u in D t, (Φ (x * u⁻¹) - Φ x) ∂μG) * (f x * star (ψ x))) ∂μG := by
    intro t
    have : SecondCountableTopology G := HomogeneousGroup.secondCountableTopology G
    have hD_fin : μG (D t) ≠ ⊤ := by
      rw [hμD]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFe_fin
    have hset_meas :
        MeasurableSet {q : G × G | q.2 ∈ (⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e} := by
      have heq : {q : G × G | q.2 ∈ (⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e} =
          (fun q : G × G ↦ HomogeneousGroup.dilation t.val⁻¹ (q.1⁻¹ * q.2)) ⁻¹' F_e := by
        ext q
        simp [Set.mem_smul_set_iff_inv_smul_mem, HomogeneousSemidirect.inv_smul_eq]
      rw [heq]
      exact ((HomogeneousGroup.dilationHomeomorph t.val⁻¹ (inv_pos.mpr t.pos)).continuous.comp
        (continuous_fst.inv.mul continuous_snd)).measurable hFe
    have hprod_int_1 : Integrable (fun q : G × G ↦
        Φ q.1 * (((⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) q.2 *
          (f q.2 * star (ψ q.2)))) (Measure.prod μG μG) := by
      have hsm_ind : AEStronglyMeasurable (fun q : G × G ↦
          ((⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) q.2)
          (Measure.prod μG μG) := by
        have hind_eq : (fun q : G × G ↦
            ((⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) q.2) =
            {q : G × G | q.2 ∈ (⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e}.indicator
              (fun _ ↦ (1 : ℂ)) := by
          ext q
          by_cases hq : q.2 ∈ (⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e <;> simp [hq]
        rw [hind_eq]
        exact AEStronglyMeasurable.indicator aestronglyMeasurable_const hset_meas
      have hsm_tail : AEStronglyMeasurable (fun q : G × G ↦ f q.2 * star (ψ q.2))
          (Measure.prod μG μG) :=
        ((Lp.aestronglyMeasurable f).comp_snd (μ := μG)).mul
          ((continuous_star.aestronglyMeasurable.comp_aemeasurable
            (Lp.aestronglyMeasurable ψ).aemeasurable).comp_snd (μ := μG))
      have hsm : AEStronglyMeasurable (fun q : G × G ↦
          Φ q.1 * (((⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) q.2 *
            (f q.2 * star (ψ q.2)))) (Measure.prod μG μG) :=
        (Φ.continuous.aestronglyMeasurable.comp_fst (ν := μG)).mul (hsm_ind.mul hsm_tail)
      refine ⟨hsm, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod_symm _ hsm.aemeasurable.eNorm]
      have hstep : ∀ x : G,
          ∫⁻ g : G,
            ‖Φ g * (((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
              (f x * star (ψ x)))‖ₑ ∂μG ≤
            (ENNReal.ofReal ‖Φ‖ * μG (D t)) * ‖f x * star (ψ x)‖ₑ := fun x ↦ by
        have heq_pre : (fun u : G ↦ x * u⁻¹) '' D t = (fun g : G ↦ g⁻¹ * x) ⁻¹' D t := by
          ext g
          simp only [Set.mem_image, Set.mem_preimage]
          refine ⟨?_, fun hg ↦ ⟨g⁻¹ * x, hg, by simp [mul_inv_rev]⟩⟩
          rintro ⟨u, hu, rfl⟩
          simpa [mul_inv_rev] using hu
        have hslice_meas : MeasurableSet ((fun u : G ↦ x * u⁻¹) '' D t) := by
          rw [heq_pre]
          exact (continuous_inv.mul continuous_const).measurable (hD_meas t)
        have hmp_gx : MeasurePreserving (fun g : G ↦ g⁻¹ * x) μG μG :=
          (measurePreserving_mul_right μG x).comp (Measure.measurePreserving_inv μG)
        calc ∫⁻ g : G,
              ‖Φ g * (((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
                (f x * star (ψ x)))‖ₑ ∂μG
          _ ≤ ∫⁻ g : G, ((fun u : G ↦ x * u⁻¹) '' D t).indicator
                (fun _ ↦ ENNReal.ofReal ‖Φ‖ * ‖f x * star (ψ x)‖ₑ) g ∂μG := by
              refine lintegral_mono fun g ↦ ?_
              rw [eNorm_mul, eNorm_mul]
              by_cases hg : g ∈ (fun u : G ↦ x * u⁻¹) '' D t
              · have hxg : x ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e := (hmem_iff t g x).mpr hg
                rw [Set.indicator_of_mem hg, Set.indicator_of_mem hxg, eNorm_one, one_mul]
                have hΦe : ‖Φ g‖ₑ ≤ ENNReal.ofReal ‖Φ‖ :=
                  ofReal_norm (Φ g) ▸ ENNReal.ofReal_le_ofReal (Φ.norm_coe_le_norm g)
                exact mul_le_mul_left hΦe _
              · have hxg : x ∉ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e :=
                  fun h ↦ hg ((hmem_iff t g x).mp h)
                simp [hg, hxg]
          _ = (ENNReal.ofReal ‖Φ‖ * ‖f x * star (ψ x)‖ₑ) * μG ((fun u : G ↦ x * u⁻¹) '' D t) := by
              rw [lintegral_indicator_const hslice_meas, mul_comm]
          _ = (ENNReal.ofReal ‖Φ‖ * μG (D t)) * ‖f x * star (ψ x)‖ₑ := by
              rw [heq_pre, hmp_gx.measure_preimage (hD_meas t).nullMeasurableSet]
              ring
      have hlint_mono :
          (∫⁻ x : G, ∫⁻ g : G,
            ‖Φ g * (((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
              (f x * star (ψ x)))‖ₑ ∂μG ∂μG) ≤
          ∫⁻ x : G, (ENNReal.ofReal ‖Φ‖ * μG (D t)) * ‖f x * star (ψ x)‖ₑ ∂μG :=
        lintegral_mono hstep
      exact (hlint_mono.trans_eq
        (lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_fin))).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lt_top_iff_ne_top.mpr hD_fin)) hinner_int.2)
    have hprod_int_2 : Integrable (fun q : G × G ↦
        ((⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) q.2 *
          (Φ q.2 * (f q.2 * star (ψ q.2)))) (Measure.prod μG μG) := by
      have hsm_ind : AEStronglyMeasurable (fun q : G × G ↦
          ((⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) q.2)
          (Measure.prod μG μG) := by
        have hind_eq : (fun q : G × G ↦
            ((⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) q.2) =
            {q : G × G | q.2 ∈ (⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e}.indicator
              (fun _ ↦ (1 : ℂ)) := by
          ext q
          by_cases hq : q.2 ∈ (⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e <;> simp [hq]
        rw [hind_eq]
        exact AEStronglyMeasurable.indicator aestronglyMeasurable_const hset_meas
      have hsm_tail : AEStronglyMeasurable (fun q : G × G ↦ Φ q.2 * (f q.2 * star (ψ q.2)))
          (Measure.prod μG μG) :=
        (Φ.continuous.aestronglyMeasurable.comp_snd (μ := μG)).mul
          (((Lp.aestronglyMeasurable f).comp_snd (μ := μG)).mul
            ((continuous_star.aestronglyMeasurable.comp_aemeasurable
              (Lp.aestronglyMeasurable ψ).aemeasurable).comp_snd (μ := μG)))
      have hsm : AEStronglyMeasurable (fun q : G × G ↦
          ((⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) q.2 *
            (Φ q.2 * (f q.2 * star (ψ q.2)))) (Measure.prod μG μG) := hsm_ind.mul hsm_tail
      refine ⟨hsm, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod_symm _ hsm.aemeasurable.eNorm]
      have hstep : ∀ x : G,
          ∫⁻ g : G, ‖((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
            (Φ x * (f x * star (ψ x)))‖ₑ ∂μG ≤
            (ENNReal.ofReal ‖Φ‖ * μG (D t)) * ‖f x * star (ψ x)‖ₑ := fun x ↦ by
        have heq_pre : (fun u : G ↦ x * u⁻¹) '' D t = (fun g : G ↦ g⁻¹ * x) ⁻¹' D t := by
          ext g
          simp only [Set.mem_image, Set.mem_preimage]
          refine ⟨?_, fun hg ↦ ⟨g⁻¹ * x, hg, by simp [mul_inv_rev]⟩⟩
          rintro ⟨u, hu, rfl⟩
          simpa [mul_inv_rev] using hu
        have hslice_meas : MeasurableSet ((fun u : G ↦ x * u⁻¹) '' D t) := by
          rw [heq_pre]
          exact (continuous_inv.mul continuous_const).measurable (hD_meas t)
        have hmp_gx : MeasurePreserving (fun g : G ↦ g⁻¹ * x) μG μG :=
          (measurePreserving_mul_right μG x).comp (Measure.measurePreserving_inv μG)
        calc ∫⁻ g : G, ‖((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
              (Φ x * (f x * star (ψ x)))‖ₑ ∂μG
          _ ≤ ∫⁻ g : G, ((fun u : G ↦ x * u⁻¹) '' D t).indicator
                (fun _ ↦ ENNReal.ofReal ‖Φ‖ * ‖f x * star (ψ x)‖ₑ) g ∂μG := by
              refine lintegral_mono fun g ↦ ?_
              rw [eNorm_mul, eNorm_mul]
              by_cases hg : g ∈ (fun u : G ↦ x * u⁻¹) '' D t
              · have hxg : x ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e := (hmem_iff t g x).mpr hg
                rw [Set.indicator_of_mem hg, Set.indicator_of_mem hxg, eNorm_one, one_mul]
                have hΦe : ‖Φ x‖ₑ ≤ ENNReal.ofReal ‖Φ‖ :=
                  ofReal_norm (Φ x) ▸ ENNReal.ofReal_le_ofReal (Φ.norm_coe_le_norm x)
                exact mul_le_mul_left hΦe _
              · have hxg : x ∉ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e :=
                  fun h ↦ hg ((hmem_iff t g x).mp h)
                simp [hg, hxg]
          _ = (ENNReal.ofReal ‖Φ‖ * ‖f x * star (ψ x)‖ₑ) * μG ((fun u : G ↦ x * u⁻¹) '' D t) := by
              rw [lintegral_indicator_const hslice_meas, mul_comm]
          _ = (ENNReal.ofReal ‖Φ‖ * μG (D t)) * ‖f x * star (ψ x)‖ₑ := by
              rw [heq_pre, hmp_gx.measure_preimage (hD_meas t).nullMeasurableSet]
              ring
      have hlint_mono :
          (∫⁻ x : G, ∫⁻ g : G,
            ‖((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
              (Φ x * (f x * star (ψ x)))‖ₑ ∂μG ∂μG) ≤
          ∫⁻ x : G, (ENNReal.ofReal ‖Φ‖ * μG (D t)) * ‖f x * star (ψ x)‖ₑ ∂μG :=
        lintegral_mono hstep
      exact (hlint_mono.trans_eq
        (lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_fin))).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lt_top_iff_ne_top.mpr hD_fin)) hinner_int.2)
    have h1_g : ∀ g : G,
        inner ℂ ψ (fiducialAction F_e hFe ⟨t, g⟩
            (Φ g • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f) =
          ∫ x : G, Φ g * (((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
            (f x * star (ψ x))) ∂μG := by
      intro g
      have hact : fiducialAction F_e hFe ⟨t, g⟩ (Φ g • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f =
          Φ g • indicatorProjLp μG 2 ℂ ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e)
            (HomogeneousSemidirect.measurableSet_smul_set ⟨t, g⟩ hFe) f := by
        simp only [fiducialAction_def, ContinuousLinearMap.comp_apply,
          smul_apply, ContinuousLinearMap.one_def,
          ContinuousLinearMap.id_apply, map_smul]
        congr 1
        exact congrFun (congrArg DFunLike.coe (indicatorProjLp_comp_self
          (HomogeneousSemidirect.measurableSet_smul_set ⟨t, g⟩ hFe))) f
      rw [hact, inner_smul_right, L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_indicatorProjLp (𝕜 := ℂ)
        (HomogeneousSemidirect.measurableSet_smul_set ⟨t, g⟩ hFe) f] with x hx
      rw [hx, RCLike.inner_apply, starRingEnd_apply]
      by_cases hxg : x ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e
      · simp only [hxg, Set.indicator_of_mem, one_mul]
      · simp [hxg]
    have h2_g : ∀ g : G,
        inner ℂ ψ (fiducialAction F_e hFe ⟨t, g⟩ (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)
            ((scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top f)) =
          ∫ x : G, ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
            (Φ x * (f x * star (ψ x))) ∂μG := by
      intro g
      have hact : fiducialAction F_e hFe ⟨t, g⟩ (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)
            ((scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top f) =
          indicatorProjLp μG 2 ℂ ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e)
            (HomogeneousSemidirect.measurableSet_smul_set ⟨t, g⟩ hFe)
            ((scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top f) := by
        simp only [fiducialAction_def, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
          indicatorProjLp_comp_self]
      rw [hact, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_indicatorProjLp (𝕜 := ℂ)
          (HomogeneousSemidirect.measurableSet_smul_set ⟨t, g⟩ hFe)
          ((scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top f),
        (scalarMulOp Φ).coeFn_mulLp ENNReal.ofNat_ne_top f] with x hx hΦx
      rw [hx, RCLike.inner_apply, starRingEnd_apply]
      by_cases hxg : x ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e
      · simp only [hxg, Set.indicator_of_mem, one_mul, hΦx, scalarMulOp_apply]; ring
      · simp [hxg]
    dsimp only [normalizedSynthesisSlice, unweightedSynthesisSlice]
    simp_rw [h1_g, h2_g]
    have hsw1 : (∫ g : G, ∫ x : G,
          Φ g * (((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
            (f x * star (ψ x))) ∂μG ∂μG) =
        ∫ x : G, ∫ g : G,
          Φ g * (((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
            (f x * star (ψ x))) ∂μG ∂μG :=
      integral_integral_swap
        (f := fun g x ↦ Φ g * (((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator
          (fun _ ↦ (1 : ℂ)) x * (f x * star (ψ x)))) hprod_int_1
    have hsw2 : (∫ g : G, ∫ x : G,
          ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
            (Φ x * (f x * star (ψ x))) ∂μG ∂μG) =
        ∫ x : G, ∫ g : G,
          ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
            (Φ x * (f x * star (ψ x))) ∂μG ∂μG :=
      integral_integral_swap
        (f := fun g x ↦ ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator
          (fun _ ↦ (1 : ℂ)) x * (Φ x * (f x * star (ψ x)))) hprod_int_2
    rw [hsw1, hsw2, ← mul_sub,
      ← integral_sub hprod_int_1.integral_prod_right hprod_int_2.integral_prod_right,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    congr 1
    have hslice_iff : ∀ g : G,
        x ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e ↔ g ∈ (fun g : G ↦ g⁻¹ * x) ⁻¹' D t := by
      intro g
      rw [hmem_iff]
      simp only [Set.mem_image, Set.mem_preimage]
      refine ⟨?_, fun hg ↦ ⟨g⁻¹ * x, hg, by simp [mul_inv_rev]⟩⟩
      rintro ⟨u, hu, rfl⟩
      simpa [mul_inv_rev] using hu
    have hmp_gx : MeasurePreserving (fun g : G ↦ g⁻¹ * x) μG μG :=
      (measurePreserving_mul_right μG x).comp (Measure.measurePreserving_inv μG)
    have hme_gx : MeasurableEmbedding (fun g : G ↦ g⁻¹ * x) :=
      ((Homeomorph.inv G).trans (Homeomorph.mulRight x)).measurableEmbedding
    have hpre_meas : MeasurableSet ((fun g : G ↦ g⁻¹ * x) ⁻¹' D t) :=
      (continuous_inv.mul continuous_const).measurable (hD_meas t)
    have hpre_lt : μG ((fun g : G ↦ g⁻¹ * x) ⁻¹' D t) < ⊤ := by
      rw [hmp_gx.measure_preimage (hD_meas t).nullMeasurableSet]
      exact lt_top_iff_ne_top.mpr hD_fin
    have hint1 : Integrable (fun g : G ↦ Φ g * (((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator
        (fun _ ↦ (1 : ℂ)) x * (f x * star (ψ x)))) μG := by
      have heq : (fun g : G ↦ Φ g * (((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator
            (fun _ ↦ (1 : ℂ)) x * (f x * star (ψ x)))) =
          ((fun g : G ↦ g⁻¹ * x) ⁻¹' D t).indicator
            (fun g : G ↦ Φ g * (f x * star (ψ x))) := by
        ext g
        by_cases hg : g ∈ (fun g : G ↦ g⁻¹ * x) ⁻¹' D t
        · have hxg : x ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e := (hslice_iff g).mpr hg
          simp [hg, hxg]
        · have hxg : x ∉ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e :=
            fun h ↦ hg ((hslice_iff g).mp h)
          simp [hg, hxg]
      rw [heq]
      refine (IntegrableOn.of_bound hpre_lt
        (Φ.continuous.mul continuous_const).aestronglyMeasurable
        (‖Φ‖ * ‖f x * star (ψ x)‖) (.of_forall fun g ↦ ?_)).integrable_indicator hpre_meas
      change ‖Φ g * (f x * star (ψ x))‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (Φ.norm_coe_le_norm g) (norm_nonneg (f x * star (ψ x)))
    have hint2 : Integrable (fun g : G ↦ ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator
        (fun _ ↦ (1 : ℂ)) x * (Φ x * (f x * star (ψ x)))) μG := by
      have heq : (fun g : G ↦ ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator
            (fun _ ↦ (1 : ℂ)) x * (Φ x * (f x * star (ψ x)))) =
          ((fun g : G ↦ g⁻¹ * x) ⁻¹' D t).indicator
            (fun _ : G ↦ Φ x * (f x * star (ψ x))) := by
        ext g
        by_cases hg : g ∈ (fun g : G ↦ g⁻¹ * x) ⁻¹' D t
        · have hxg : x ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e := (hslice_iff g).mpr hg
          simp [hg, hxg]
        · have hxg : x ∉ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e :=
            fun h ↦ hg ((hslice_iff g).mp h)
          simp [hg, hxg]
      rw [heq]
      exact (integrableOn_const (hs := hpre_lt.ne)).integrable_indicator hpre_meas
    rw [← integral_sub hint1 hint2]
    have hrew_g : (∫ g : G, (Φ g * (((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator
          (fun _ ↦ (1 : ℂ)) x * (f x * star (ψ x))) -
        ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
          (Φ x * (f x * star (ψ x)))) ∂μG) =
        ∫ g : G, (((fun g : G ↦ g⁻¹ * x) ⁻¹' D t).indicator (fun _ ↦ (1 : ℂ)) g *
          (Φ g - Φ x)) * (f x * star (ψ x)) ∂μG := by
      refine integral_congr_ae (.of_forall fun g ↦ ?_)
      by_cases hg : g ∈ (fun g : G ↦ g⁻¹ * x) ⁻¹' D t
      · have hxg : x ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e := (hslice_iff g).mpr hg
        simp [hg, hxg]; ring
      · have hxg : x ∉ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e :=
          fun h ↦ hg ((hslice_iff g).mp h)
        simp [hg, hxg]
    rw [hrew_g, integral_mul_const]
    congr 1
    have hrew_u : (∫ g : G, ((fun g : G ↦ g⁻¹ * x) ⁻¹' D t).indicator (fun _ ↦ (1 : ℂ)) g *
          (Φ g - Φ x) ∂μG) =
        ∫ g : G, (D t).indicator (fun _ ↦ (1 : ℂ)) (g⁻¹ * x) *
          (Φ (x * (g⁻¹ * x)⁻¹) - Φ x) ∂μG := by
      refine integral_congr_ae (.of_forall fun g ↦ ?_)
      have hinv_eq : x * (g⁻¹ * x)⁻¹ = g := by simp [mul_inv_rev]
      dsimp only
      rw [hinv_eq]
      rfl
    have hsub_u : (∫ u in D t, (Φ (x * u⁻¹) - Φ x) ∂μG) =
        ∫ u : G, (D t).indicator (fun _ ↦ (1 : ℂ)) u * (Φ (x * u⁻¹) - Φ x) ∂μG := by
      rw [← integral_indicator (hD_meas t)]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ D t <;> simp [hu]
    rw [hrew_u, hmp_gx.integral_comp hme_gx
      (fun u : G ↦ (D t).indicator (fun _ ↦ (1 : ℂ)) u * (Φ (x * u⁻¹) - Φ x)), ← hsub_u]
  have hlim_x : Filter.Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      ∫ x : G, ((t ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹ : ℝ) : ℂ) *
        ((∫ u in D ⟨t, ht⟩, (Φ (x * u⁻¹) - Φ x) ∂μG) * (f x * star (ψ x))) ∂μG
      else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim_int : Filter.Tendsto (fun t : ℝ ↦ ∫ x : G, (if ht : 0 < t then
        ((t ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹ : ℝ) : ℂ) *
          ((∫ u in D ⟨t, ht⟩, (Φ (x * u⁻¹) - Φ x) ∂μG) * (f x * star (ψ x)))
        else 0) ∂μG)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : G, (0 : ℂ) ∂μG)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x : G ↦ (2 * ‖Φ‖) * ‖f x * star (ψ x)‖)
        (.of_forall fun t ↦ ?_)
        (.of_forall fun t ↦ .of_forall fun x ↦ ?_)
        (hinner_int.norm.const_mul (2 * ‖Φ‖))
        (.of_forall fun x ↦ ?_)
      · by_cases ht : 0 < t
        · simp only [ht, ↓reduceDIte]
          have : SecondCountableTopology G := HomogeneousGroup.secondCountableTopology G
          have hD_fin : μG (D ⟨t, ht⟩) ≠ ⊤ := by
            rw [hμD]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFe_fin
          have hmeas_u : AEStronglyMeasurable
              (fun x : G ↦ ∫ u in D ⟨t, ht⟩, (Φ (x * u⁻¹) - Φ x) ∂μG) μG := by
            refine (AEStronglyMeasurable.integral_prod_right' (μ := μG) (ν := μG)
              (f := fun p : G × G ↦
                (D ⟨t, ht⟩).indicator (fun _ ↦ (1 : ℂ)) p.2 * (Φ (p.1 * p.2⁻¹) - Φ p.1)) ?_)
              |>.congr (.of_forall fun x ↦ ?_)
            · exact ((AEStronglyMeasurable.indicator aestronglyMeasurable_const
                (hD_meas ⟨t, ht⟩)).comp_snd (μ := μG)).mul
                ((Φ.continuous.comp (continuous_fst.mul continuous_snd.inv)).sub
                  (Φ.continuous.comp continuous_fst)).aestronglyMeasurable
            · dsimp only
              rw [← integral_indicator (hD_meas ⟨t, ht⟩)]
              refine integral_congr_ae (.of_forall fun u ↦ ?_)
              by_cases hu : u ∈ D ⟨t, ht⟩ <;> simp [hu]
          refine (hinner_int.bdd_mul (c := 2 * ‖Φ‖ * (μG (D ⟨t, ht⟩)).toReal) hmeas_u
            (.of_forall fun x ↦ ?_)).const_mul _ |>.aestronglyMeasurable
          calc ‖∫ u in D ⟨t, ht⟩, (Φ (x * u⁻¹) - Φ x) ∂μG‖
            _ ≤ ∫ u in D ⟨t, ht⟩, ‖Φ (x * u⁻¹) - Φ x‖ ∂μG := norm_integral_le_integral_norm _
            _ ≤ ∫ _ in D ⟨t, ht⟩, (2 * ‖Φ‖) ∂μG :=
                setIntegral_mono_on
                  (IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hD_fin)
                    ((Φ.continuous.comp (continuous_const.mul continuous_inv)).sub
                      continuous_const).norm.aestronglyMeasurable
                    (2 * ‖Φ‖) (.of_forall fun u ↦ by
                      rw [Real.norm_of_nonneg (norm_nonneg _)]
                      exact (norm_sub_le _ _).trans (by
                        linarith [Φ.norm_coe_le_norm (x * u⁻¹), Φ.norm_coe_le_norm x])))
                  (integrableOn_const (hs := hD_fin)) (hD_meas ⟨t, ht⟩)
                  fun u _ ↦ (norm_sub_le _ _).trans
                    (by linarith [Φ.norm_coe_le_norm (x * u⁻¹), Φ.norm_coe_le_norm x])
            _ = 2 * ‖Φ‖ * (μG (D ⟨t, ht⟩)).toReal := by
                rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
        · simpa [ht] using aestronglyMeasurable_const
      · by_cases ht : 0 < t
        · simp only [ht, ↓reduceDIte]
          have hD_fin : μG (D ⟨t, ht⟩) ≠ ⊤ := by
            rw [hμD]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFe_fin
          have hD_vol :
              (μG (D ⟨t, ht⟩)).toReal = t ^ HomogeneousGroup.homDim G * (μG F_e).toReal := by
            rw [hμD, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)]
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg
              (mul_nonneg (Real.rpow_nonneg ht.le _) (inv_nonneg.mpr hvol_pos.le))]
          have hint_le : ‖∫ u in D ⟨t, ht⟩, (Φ (x * u⁻¹) - Φ x) ∂μG‖ ≤
              (2 * ‖Φ‖) * (μG (D ⟨t, ht⟩)).toReal := by
            calc ‖∫ u in D ⟨t, ht⟩, (Φ (x * u⁻¹) - Φ x) ∂μG‖
              _ ≤ ∫ u in D ⟨t, ht⟩, ‖Φ (x * u⁻¹) - Φ x‖ ∂μG := norm_integral_le_integral_norm _
              _ ≤ ∫ _ in D ⟨t, ht⟩, (2 * ‖Φ‖) ∂μG :=
                  setIntegral_mono_on
                    (IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hD_fin)
                      ((Φ.continuous.comp (continuous_const.mul continuous_inv)).sub
                        continuous_const).norm.aestronglyMeasurable
                      (2 * ‖Φ‖) (.of_forall fun u ↦ by
                        rw [Real.norm_of_nonneg (norm_nonneg _)]
                        exact (norm_sub_le _ _).trans (by
                          linarith [Φ.norm_coe_le_norm (x * u⁻¹), Φ.norm_coe_le_norm x])))
                    (integrableOn_const (hs := hD_fin)) (hD_meas ⟨t, ht⟩)
                    fun u _ ↦ (norm_sub_le _ _).trans
                      (by linarith [Φ.norm_coe_le_norm (x * u⁻¹), Φ.norm_coe_le_norm x])
              _ = (2 * ‖Φ‖) * (μG (D ⟨t, ht⟩)).toReal := by
                  rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
          calc t ^ (-HomogeneousGroup.homDim G) * (μG F_e).toReal⁻¹ *
                (‖∫ u in D ⟨t, ht⟩, (Φ (x * u⁻¹) - Φ x) ∂μG‖ * ‖f x * star (ψ x)‖)
            _ ≤ t ^ (-HomogeneousGroup.homDim G) * (μG F_e).toReal⁻¹ *
                  (((2 * ‖Φ‖) * (μG (D ⟨t, ht⟩)).toReal) * ‖f x * star (ψ x)‖) := by
                gcongr
            _ = (2 * ‖Φ‖) * ‖f x * star (ψ x)‖ := by
                rw [hD_vol, Real.rpow_neg ht.le]
                field_simp [hvol_pos.ne', (Real.rpow_pos_of_pos ht _).ne']
        · simp only [ht, ↓reduceDIte, norm_zero]
          positivity
      · rw [Metric.tendsto_nhds]
        intro δ hδ
        have hcont_x : ContinuousAt (fun u : G ↦ Φ (x * u⁻¹)) 1 :=
          (Φ.continuous.comp (continuous_const.mul continuous_inv)).continuousAt
        let η : ℝ := min (δ / 2) ((δ / 2) / (‖f x * star (ψ x)‖ + 1))
        have hη_pos : 0 < η := lt_min (half_pos hδ) (div_pos (half_pos hδ) (by positivity))
        have hnhds : {u : G | dist (Φ (x * u⁻¹)) (Φ x) < η} ∈ 𝓝 (1 : G) := by
          have h1 : Φ (x * (1 : G)⁻¹) = Φ x := by simp
          rw [← h1]
          exact Metric.tendsto_nhds.mp hcont_x.tendsto η hη_pos
        obtain ⟨r₀, hr₀, hball_sub⟩ := HomogeneousGroup.exists_homBall_subset_nhds hnhds
        have hIoo : Set.Ioo (0 : ℝ) (r₀ / R) ∈ 𝓝[>] (0 : ℝ) :=
          Ioo_mem_nhdsGT (div_pos hr₀ hR)
        filter_upwards [hIoo] with t ht_mem
        have ht : 0 < t := ht_mem.1
        have ht_lt : t < r₀ / R := ht_mem.2
        simp only [ht, ↓reduceDIte, dist_zero_right]
        have hD_fin : μG (D ⟨t, ht⟩) ≠ ⊤ := by
          rw [hμD]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFe_fin
        have hD_vol :
            (μG (D ⟨t, ht⟩)).toReal = t ^ HomogeneousGroup.homDim G * (μG F_e).toReal := by
          rw [hμD, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)]
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (inv_nonneg.mpr hvol_pos.le))]
        have hint_u :
            ‖∫ u in D ⟨t, ht⟩, (Φ (x * u⁻¹) - Φ x) ∂μG‖ ≤ η * (μG (D ⟨t, ht⟩)).toReal := by
          calc ‖∫ u in D ⟨t, ht⟩, (Φ (x * u⁻¹) - Φ x) ∂μG‖
            _ ≤ ∫ u in D ⟨t, ht⟩, ‖Φ (x * u⁻¹) - Φ x‖ ∂μG := norm_integral_le_integral_norm _
            _ ≤ ∫ _ in D ⟨t, ht⟩, η ∂μG := by
                refine setIntegral_mono_on
                  (IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hD_fin)
                    ((Φ.continuous.comp (continuous_const.mul continuous_inv)).sub
                      continuous_const).norm.aestronglyMeasurable
                    (2 * ‖Φ‖) (.of_forall fun u ↦ by
                      rw [Real.norm_of_nonneg (norm_nonneg _)]
                      exact (norm_sub_le _ _).trans (by
                        linarith [Φ.norm_coe_le_norm (x * u⁻¹), Φ.norm_coe_le_norm x])))
                  (integrableOn_const (hs := hD_fin)) (hD_meas ⟨t, ht⟩) fun u hu ↦ ?_
                obtain ⟨z, hz, rfl⟩ := hu
                have hz_lt : HomogeneousGroup.homNorm z < R := by
                  have hb := hF_sub hz
                  rw [HomogeneousGroup.mem_homBall_iff, HomogeneousGroup.homDist_one_left] at hb
                  exact hb
                have hdil_lt : HomogeneousGroup.homNorm (HomogeneousGroup.dilation t z) < r₀ := by
                  rw [HomogeneousGroup.homNorm_dilation ht.le]
                  calc t * HomogeneousGroup.homNorm z
                    _ ≤ t * R := mul_le_mul_of_nonneg_left hz_lt.le ht.le
                    _ < r₀ := (lt_div_iff₀ hR).mp ht_lt
                have hball_mem :
                    HomogeneousGroup.dilation t z ∈ HomogeneousGroup.homBall (1 : G) r₀ := by
                  rw [HomogeneousGroup.mem_homBall_iff, HomogeneousGroup.homDist_one_left]
                  exact hdil_lt
                have hdist : dist (Φ (x * (HomogeneousGroup.dilation t z)⁻¹)) (Φ x) < η :=
                  hball_sub hball_mem
                rw [dist_eq_norm] at hdist
                exact hdist.le
            _ = η * (μG (D ⟨t, ht⟩)).toReal := by
                rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
        calc t ^ (-HomogeneousGroup.homDim G) * (μG F_e).toReal⁻¹ *
              (‖∫ u in D ⟨t, ht⟩, (Φ (x * u⁻¹) - Φ x) ∂μG‖ * ‖f x * star (ψ x)‖)
          _ ≤ t ^ (-HomogeneousGroup.homDim G) * (μG F_e).toReal⁻¹ *
                ((η * (μG (D ⟨t, ht⟩)).toReal) * ‖f x * star (ψ x)‖) := by
              gcongr
          _ = η * ‖f x * star (ψ x)‖ := by
              rw [hD_vol, Real.rpow_neg ht.le]
              field_simp [hvol_pos.ne', (Real.rpow_pos_of_pos ht _).ne']
          _ ≤ ((δ / 2) / (‖f x * star (ψ x)‖ + 1)) * ‖f x * star (ψ x)‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
          _ ≤ δ / 2 := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
              nlinarith [half_pos hδ]
          _ < δ := half_lt_self hδ
    rw [integral_zero] at hlim_int
    refine hlim_int.congr fun t ↦ ?_
    by_cases ht : 0 < t <;> simp [ht]
  have htarget : ∀ t : PosReal,
      normalizedSynthesisSlice F_e hFe (fun _ ↦ 1) t
          ((scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top f) ψ =
        inner ℂ ψ ((scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top f) :=
    fun t ↦ normalizedSynthesisSlice_const_one F_e hFe hFe_pos hFe_fin t _ ψ
  have hrew_fn : (fun t : ℝ ↦ if ht : 0 < t then
      normalizedSynthesisSlice F_e hFe (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG))
        ⟨t, ht⟩ f ψ
      else 0) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ (if ht : 0 < t then
        ∫ x : G, ((t ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹ : ℝ) : ℂ) *
          ((∫ u in D ⟨t, ht⟩, (Φ (x * u⁻¹) - Φ x) ∂μG) * (f x * star (ψ x))) ∂μG
        else 0) + inner ℂ ψ ((scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top f) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [ht, ↓reduceDIte]
    rw [← hslice_eq ⟨t, ht⟩, htarget ⟨t, ht⟩, sub_add_cancel]
  simpa only [zero_add] using
    (hlim_x.add_const (inner ℂ ψ ((scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top f))).congr'
      (hrew_fn.mono fun _ h ↦ h.symm)

end OperatorSynthesis

end Papers.arxiv_1201_1749.HomogeneousLocalization

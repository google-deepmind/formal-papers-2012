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

public import Papers.arxiv_1201_1749.InvarianceAndUniqueness
public import PaperLib.Analysis.HomogeneousGroup.MeasureConvolution
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous

/-!
# Shift-Invariant Right Convolutions and Singular Kernels on Homogeneous Groups

Formalization of lines 681–684 of Section 4 (`\label{sec:local-invar}`) of Vladimir V. Kisil,
*Operator Covariant Transform and Local Principle* (`arXiv:1201.1749v1`): shift-invariant right
convolution operators on a homogeneous group `G` and the vanishing of any integrable (`L¹`)
convolution kernel defining a homogeneous operator (showing that homogeneous shift-invariant
convolutions must have singular kernels).

## Main declarations

* `Papers.«arxiv-1201.1749».HomogeneousLocalization.invLpIso`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.rightHaarConvCLM`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.isShiftInvariant_rightHaarConvCLM`:
  right group convolution by `K ∈ L¹(G)` on `Lp E p μG` and its left-translation invariance.
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.eq_ae_zero_of_isHomogeneous_rightHaarConvCLM`:
  on any nontrivial homogeneous group `G`, any integrable kernel `K ∈ L¹(G)` whose right convolution
  operator on `Lp ℂ p μG` (`1 ≤ p ≤ ∞`) is homogeneous vanishes almost everywhere.

## Source correspondence

* `localisation-covariant.tex` (`\label{sec:local-invar}`,
  lines 681–684): shift-invariant convolutions and singular kernels.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace

namespace Papers.arxiv_1201_1749.HomogeneousLocalization

open CovariantTransform SimonenkoLocal

/-! ### 1. Right group convolutions and shift invariance (lines 681–682) -/

section RightInvolution

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μG" => HomogeneousGroup.haarMeasure G
local notation "LpG" => Lp E p (HomogeneousGroup.haarMeasure G)

/-- Isometric involution `(J f)(x) = f(x⁻¹)` on `Lp E p (haarMeasure G)`. -/
noncomputable def invLpIso : LpG ≃ₗᵢ[𝕜] LpG :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv 𝕜
    (Measure.measurePreserving_inv μG) (Measure.measurePreserving_inv μG) (.of_forall inv_inv)

theorem coeFn_invLpIso (f : LpG) :
    (invLpIso (𝕜 := 𝕜) f : G → E) =ᵐ[μG] fun x ↦ f x⁻¹ :=
  MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜
    (Measure.measurePreserving_inv μG) (Measure.measurePreserving_inv μG) (.of_forall inv_inv) f

theorem invLpIso_invLpIso (f : LpG) :
    invLpIso (𝕜 := 𝕜) (invLpIso (𝕜 := 𝕜) f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_invLpIso (𝕜 := 𝕜) (invLpIso (𝕜 := 𝕜) f),
    (Measure.measurePreserving_inv μG).quasiMeasurePreserving.ae
      (coeFn_invLpIso (𝕜 := 𝕜) f)] with x h1 h2
  rw [h1, h2, inv_inv]

end RightInvolution

section RightConvolution

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

local notation "μG" => HomogeneousGroup.haarMeasure G

/-- Right convolution operator on `Lp E p (haarMeasure G)` with an integrable kernel `K ∈ L¹(G)`,
defined by conjugating left convolution by the reflected kernel `z ↦ K z⁻¹` with `invLpIso`. -/
noncomputable def rightHaarConvCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : G → ℂ) (hK : Integrable K μG) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp E p μG →L[ℂ] Lp E p μG :=
  (invLpIso (𝕜 := ℂ)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((HomogeneousGroup.haarConvCLM (fun z ↦ K z⁻¹) hK.comp_inv p).comp
      (invLpIso (𝕜 := ℂ)).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Almost-everywhere evaluation formula `(f * K)(x) = ∫ y, K y • f (x * y⁻¹) ∂μG` for
`rightHaarConvCLM`. -/
theorem rightHaarConvCLM_coeFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : G → ℂ) (hK : Integrable K μG) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (f : Lp E p μG) :
    (rightHaarConvCLM K hK p f : G → E) =ᵐ[μG]
      fun x ↦ ∫ y : G, K y • f (x * y⁻¹) ∂μG := by
  have hmp_inv : MeasurePreserving (fun x : G ↦ x⁻¹) μG μG :=
    Measure.measurePreserving_inv μG
  let Jf : Lp E p μG := invLpIso (𝕜 := ℂ) f
  let convJf : Lp E p μG := HomogeneousGroup.haarConvCLM (fun z ↦ K z⁻¹) hK.comp_inv p Jf
  have h1 : (rightHaarConvCLM K hK p f : G → E) =ᵐ[μG] fun x ↦ convJf x⁻¹ :=
    coeFn_invLpIso (𝕜 := ℂ) convJf
  have h2 : ∀ᵐ x ∂μG, convJf x⁻¹ = HomogeneousGroup.haarConv (fun z ↦ K z⁻¹) Jf x⁻¹ :=
    hmp_inv.quasiMeasurePreserving.ae
      (HomogeneousGroup.haarConvCLM_coeFn (fun z ↦ K z⁻¹) hK.comp_inv p Jf)
  have h3 : ∀ᵐ x ∂μG,
      HomogeneousGroup.haarConv (fun z ↦ K z⁻¹) Jf x⁻¹ =
        ∫ z : G, K z⁻¹ • f (x * z) ∂μG := by
    have hJf : (Jf : G → E) =ᵐ[μG] fun u ↦ f u⁻¹ := coeFn_invLpIso (𝕜 := ℂ) f
    filter_upwards with x
    rw [HomogeneousGroup.haarConv_def]
    refine integral_congr_ae ?_
    have hshift : (fun z : G ↦ Jf (z⁻¹ * x⁻¹)) =ᵐ[μG] fun z : G ↦ f (x * z) := by
      have hmap : MeasurePreserving (fun z : G ↦ z⁻¹ * x⁻¹) μG μG :=
        (measurePreserving_mul_right μG x⁻¹).comp hmp_inv
      filter_upwards [hmap.quasiMeasurePreserving.ae hJf] with z hz
      rw [hz, mul_inv_rev, inv_inv, inv_inv]
    filter_upwards [hshift] with z hz
    rw [hz]
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, ← integral_inv_eq_self (fun y : G ↦ K y • f (x * y⁻¹)) μG]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [inv_inv]

/-- Minkowski–Young operator-norm bound `‖rightHaarConvCLM K hK p‖ ≤ ∫ x, ‖K x‖ ∂μG`. -/
theorem opNorm_rightHaarConvCLM_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : G → ℂ) (hK : Integrable K μG) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖rightHaarConvCLM (E := E) K hK p‖ ≤ ∫ x, ‖K x‖ ∂μG := by
  let J : Lp E p μG →L[ℂ] Lp E p μG :=
    (invLpIso (G := G) (E := E) (p := p) (𝕜 := ℂ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hiso_le : ‖J‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound J zero_le_one fun f ↦ by simp [J]
  calc ‖rightHaarConvCLM (E := E) K hK p‖
    _ ≤ ‖J‖ * ‖(HomogeneousGroup.haarConvCLM (E := E) (fun z ↦ K z⁻¹) hK.comp_inv p).comp J‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖HomogeneousGroup.haarConvCLM (E := E) (fun z ↦ K z⁻¹) hK.comp_inv p‖ * ‖J‖) := by
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ((∫ z, ‖K z⁻¹‖ ∂μG) * 1) := by
        gcongr
        exact HomogeneousGroup.opNorm_haarConvCLM_le _ _ _
    _ = ∫ x, ‖K x‖ ∂μG := by
        rw [one_mul, mul_one, integral_inv_eq_self (fun z ↦ ‖K z‖) μG]

/-- Every right Haar convolution operator `rightHaarConvCLM K hK p` is shift-invariant
(commutes with left translations `ρ(1, g)`). -/
theorem isShiftInvariant_rightHaarConvCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : G → ℂ) (hK : Integrable K μG) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    IsShiftInvariant (rightHaarConvCLM (E := E) K hK p) := by
  intro g
  ext1 f
  change rightHaarConvCLM K hK p (semidirectLpRep (𝕜 := ℂ) ⟨1, g⟩ f) =
    semidirectLpRep (𝕜 := ℂ) ⟨1, g⟩ (rightHaarConvCLM K hK p f)
  refine Lp.ext ?_
  have hmp_l : MeasurePreserving (fun x : G ↦ g⁻¹ * x) μG μG :=
    measurePreserving_mul_left μG g⁻¹
  have hrep_f : (semidirectLpRep (𝕜 := ℂ) (E := E) (p := p) ⟨1, g⟩ f : G → E) =ᵐ[μG]
      fun x ↦ f (g⁻¹ * x) := by
    filter_upwards [coeFn_semidirectLpRep (𝕜 := ℂ) (E := E) (p := p) ⟨1, g⟩ f] with x hx
    rw [hx, HomogeneousSemidirect.inv_smul_eq]; simp
  have hrep_conv :
      (semidirectLpRep (𝕜 := ℂ) (E := E) (p := p) ⟨1, g⟩ (rightHaarConvCLM K hK p f) : G → E)
        =ᵐ[μG] fun x ↦ (rightHaarConvCLM K hK p f : G → E) (g⁻¹ * x) := by
    filter_upwards [coeFn_semidirectLpRep (𝕜 := ℂ) (E := E) (p := p)
      ⟨1, g⟩ (rightHaarConvCLM K hK p f)] with x hx
    rw [hx, HomogeneousSemidirect.inv_smul_eq]; simp
  have hL_eval := rightHaarConvCLM_coeFn K hK p (semidirectLpRep (𝕜 := ℂ) ⟨1, g⟩ f)
  have hR_eval := hmp_l.quasiMeasurePreserving.ae (rightHaarConvCLM_coeFn K hK p f)
  filter_upwards [hL_eval, hrep_conv, hR_eval] with x hxL hxR1 hxR2
  rw [hxL, hxR1, hxR2]
  have hmp_xy : MeasurePreserving (fun y : G ↦ x * y⁻¹) μG μG :=
    (measurePreserving_mul_left μG x).comp (Measure.measurePreserving_inv μG)
  refine integral_congr_ae ?_
  filter_upwards [hmp_xy.quasiMeasurePreserving.ae hrep_f] with y hy
  rw [hy, mul_assoc]

end RightConvolution

/-! ### 2. Homogeneous `L¹` convolution vanishing (lines 682–683) -/

section HomogeneousConvolutionSingular

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] [Nontrivial G]

local notation "μG" => HomogeneousGroup.haarMeasure G

omit [Nontrivial G] in
/-- Positive group dilations are quasi-measure-preserving with respect to Haar measure on `G`. -/
lemma quasiMeasurePreserving_dilation {r : ℝ} (hr : 0 < r) :
    QuasiMeasurePreserving (HomogeneousGroup.dilation (G := G) r) μG μG := by
  refine ⟨(HomogeneousGroup.continuous_dilation (G := G) r).measurable.aemeasurable, ?_⟩
  rw [HomogeneousGroup.map_dilation_haarMeasure hr]
  exact Measure.AbsolutelyContinuous.mk fun s _ hμs ↦ by simp [hμs]

omit [Nontrivial G] in
private noncomputable def dilateKernel (t : PosReal) (K : G → ℂ) (y : G) : ℂ :=
  ((t.val ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) * K (HomogeneousGroup.dilation t.val⁻¹ y)

omit [Nontrivial G] in
private lemma integrable_dilateKernel (t : PosReal) {K : G → ℂ} (hK : Integrable K μG) :
    Integrable (dilateKernel t K) μG := by
  have hcomp : Integrable (fun y : G ↦ K (HomogeneousGroup.dilation t.val⁻¹ y)) μG := by
    have hsm : AEStronglyMeasurable (fun y : G ↦ K (HomogeneousGroup.dilation t.val⁻¹ y)) μG :=
      hK.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_dilation (inv_pos.mpr t.pos))
    refine ⟨hsm, ?_⟩
    rw [HasFiniteIntegral,
      HomogeneousGroup.lintegral_comp_dilation (inv_pos.mpr t.pos) (fun x : G ↦ ‖K x‖ₑ)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.2
  exact hcomp.const_mul _

omit [Nontrivial G] in
private lemma rightHaarConvCLM_dilateKernel {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (t : PosReal) {K : G → ℂ} (hK : Integrable K μG) (f : Lp ℂ p μG) :
    rightHaarConvCLM (dilateKernel t K) (integrable_dilateKernel t hK) p f =
      semidirectLpRep (𝕜 := ℂ) ⟨t, 1⟩
        (rightHaarConvCLM K hK p (semidirectLpRep (𝕜 := ℂ) ⟨t⁻¹, 1⟩ f)) := by
  refine Lp.ext ?_
  have hrep1 := coeFn_semidirectLpRep (𝕜 := ℂ) (E := ℂ) (p := p) ⟨t, 1⟩
    (rightHaarConvCLM K hK p (semidirectLpRep (𝕜 := ℂ) ⟨t⁻¹, 1⟩ f))
  have hrep2 := coeFn_semidirectLpRep (𝕜 := ℂ) (E := ℂ) (p := p) ⟨t⁻¹, 1⟩ f
  have hconv1 := rightHaarConvCLM_coeFn (dilateKernel t K) (integrable_dilateKernel t hK) p f
  have hconv2 := rightHaarConvCLM_coeFn K hK p (semidirectLpRep (𝕜 := ℂ) ⟨t⁻¹, 1⟩ f)
  have hdil_inv :
      QuasiMeasurePreserving (fun x : G ↦ HomogeneousGroup.dilation t.val⁻¹ x) μG μG :=
    quasiMeasurePreserving_dilation (inv_pos.mpr t.pos)
  have hinv_act : ∀ (s : PosReal) (x : G),
      ((⟨s, 1⟩ : HomogeneousSemidirect G)⁻¹ • x) = HomogeneousGroup.dilation s.val⁻¹ x := by
    intro s x
    rw [HomogeneousSemidirect.inv_smul_eq, inv_one, one_mul]
  filter_upwards [hconv1, hrep1, hdil_inv.ae hconv2] with x hx1 hxrep1 hxconv2
  rw [hx1, hxrep1, hinv_act t x, hxconv2]
  dsimp only [dilateKernel]
  have hscale : ∀ y : G,
      (((t.val ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) *
        K (HomogeneousGroup.dilation t.val⁻¹ y)) • f (x * y⁻¹) =
      ((t.val ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) *
        (K (HomogeneousGroup.dilation t.val⁻¹ y) * f (x * y⁻¹)) := fun _ ↦ by
    rw [smul_eq_mul, mul_assoc]
  simp_rw [hscale]
  rw [integral_const_mul]
  have hsub := HomogeneousGroup.integral_comp_dilation (inv_pos.mpr t.pos)
    (fun z : G ↦ K z * f (x * (HomogeneousGroup.dilation t.val z)⁻¹))
  have heq : (fun y : G ↦ K (HomogeneousGroup.dilation t.val⁻¹ y) *
        f (x * (HomogeneousGroup.dilation t.val (HomogeneousGroup.dilation t.val⁻¹ y))⁻¹)) =
      fun y : G ↦ K (HomogeneousGroup.dilation t.val⁻¹ y) * f (x * y⁻¹) := by
    ext y; rw [HomogeneousGroup.dilation_dilation_inv t.pos]
  rw [heq] at hsub
  rw [hsub, Complex.real_smul]
  have hinv_pow : ((t.val⁻¹ ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) =
      ((t.val ^ (HomogeneousGroup.homDim G) : ℝ) : ℂ) := by
    congr 1; rw [Real.inv_rpow t.pos.le, Real.rpow_neg t.pos.le, inv_inv]
  rw [hinv_pow, ← mul_assoc]
  have hpow1 : ((t.val ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) *
      ((t.val ^ (HomogeneousGroup.homDim G) : ℝ) : ℂ) = 1 := by
    norm_cast
    rw [← Real.rpow_add t.pos, neg_add_cancel, Real.rpow_zero]
  rw [hpow1, one_mul]
  have hp_exp : ((t.val ^ (-(HomogeneousGroup.homDim G / p.toReal)) : ℝ) : ℂ) =
      ((t.val⁻¹ ^ (-(HomogeneousGroup.homDim G / p.toReal)) : ℝ) : ℂ)⁻¹ := by
    norm_cast
    rw [Real.inv_rpow t.pos.le, inv_inv]
  rw [smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hmp_z : QuasiMeasurePreserving
      (fun z : G ↦ HomogeneousGroup.dilation t.val⁻¹ x * z⁻¹) μG μG := by
    have hcomp_eq : (fun z : G ↦ HomogeneousGroup.dilation t.val⁻¹ x * z⁻¹) =
        (fun u : G ↦ HomogeneousGroup.dilation t.val⁻¹ x * u) ∘ Inv.inv := rfl
    rw [hcomp_eq]
    exact (measurePreserving_mul_left μG _).quasiMeasurePreserving.comp
      (Measure.measurePreserving_inv μG).quasiMeasurePreserving
  filter_upwards [hmp_z.ae hrep2] with z hz
  change K z * f (x * (HomogeneousGroup.dilation t.val z)⁻¹) =
    ((t.val ^ (-(HomogeneousGroup.homDim G / p.toReal)) : ℝ) : ℂ) *
      (K z • (semidirectLpRep (𝕜 := ℂ) ⟨t⁻¹, 1⟩ f : G → ℂ)
        (HomogeneousGroup.dilation t.val⁻¹ x * z⁻¹))
  rw [hz, hinv_act t⁻¹ (HomogeneousGroup.dilation t.val⁻¹ x * z⁻¹), PosReal.val_inv, inv_inv,
    smul_eq_mul, smul_eq_mul]
  have hpow_cancel : ((t.val ^ (-(HomogeneousGroup.homDim G / p.toReal)) : ℝ) : ℂ) *
      ((t.val⁻¹ ^ (-(HomogeneousGroup.homDim G / p.toReal)) : ℝ) : ℂ) = 1 := by
    rw [hp_exp, inv_mul_cancel₀]
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (inv_pos.mpr t.pos) _).ne'
  calc K z * f (x * (HomogeneousGroup.dilation t.val z)⁻¹)
    _ = K z * f (HomogeneousGroup.dilation t.val (HomogeneousGroup.dilation t.val⁻¹ x * z⁻¹)) := by
        congr 2
        rw [HomogeneousGroup.dilation_mul t.pos, HomogeneousGroup.dilation_dilation_inv t.pos,
          HomogeneousGroup.dilation_inv t.pos]
    _ = (((t.val ^ (-(HomogeneousGroup.homDim G / p.toReal)) : ℝ) : ℂ) *
          ((t.val⁻¹ ^ (-(HomogeneousGroup.homDim G / p.toReal)) : ℝ) : ℂ)) *
        (K z * f (HomogeneousGroup.dilation t.val
          (HomogeneousGroup.dilation t.val⁻¹ x * z⁻¹))) := by
        rw [hpow_cancel, one_mul]
    _ = _ := by ac_rfl

omit [Nontrivial G] in
private lemma haarMeasure_homNorm_eq_zero {r : ℝ} (hr : 0 < r) :
    μG {x : G | HomogeneousGroup.homNorm x = r} = 0 := by
  let S : ℝ → Set G := fun s ↦ {x : G | HomogeneousGroup.homNorm x = s}
  have hmeas : ∀ s : ℝ, MeasurableSet (S s) := fun s ↦
    isClosed_eq HomogeneousGroup.continuous_homNorm continuous_const |>.measurableSet
  have hdisj : Pairwise (Disjoint on S) := fun s₁ s₂ hne ↦
    Set.disjoint_left.mpr fun x h1 h2 ↦ hne (h1.symm.trans h2)
  have hsub : ∀ s ∈ Set.Icc (r / 2) (2 * r),
      S s ⊆ {x : G | HomogeneousGroup.homNorm x ≤ 2 * r} :=
    fun s hs x hx ↦ hx.le.trans hs.2
  have hfin : μG {x : G | HomogeneousGroup.homNorm x ≤ 2 * r} < ⊤ :=
    (HomogeneousGroup.isCompact_closedHomBall (2 * r)).measure_lt_top
  have hcountable : {s ∈ Set.Icc (r / 2) (2 * r) | μG (S s) ≠ 0}.Countable := by
    have hunion : {s ∈ Set.Icc (r / 2) (2 * r) | μG (S s) ≠ 0} =
        ⋃ n : ℕ, {s ∈ Set.Icc (r / 2) (2 * r) | (1 : ℝ≥0∞) / (n + 1 : ℕ) ≤ μG (S s)} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hs, hne⟩
        obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
        refine ⟨n, hs, ?_⟩
        rw [one_div]
        exact (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)).trans hn.le
      · rintro ⟨n, hs, hn⟩
        refine ⟨hs, fun h0 ↦ ?_⟩
        rw [h0] at hn
        exact absurd hn (not_le.mpr (ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top _)))
    rw [hunion]
    refine Set.countable_iUnion fun n ↦ Set.Finite.countable ?_
    by_contra hinf
    have hinf' :
        {s ∈ Set.Icc (r / 2) (2 * r) | (1 : ℝ≥0∞) / (n + 1 : ℕ) ≤ μG (S s)}.Infinite := hinf
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (n + 1)) hfin.ne)
    obtain ⟨F, hFsub, hFcard⟩ := hinf'.exists_subset_card_eq m
    have hsum1 : (m : ℝ≥0∞) * ((1 : ℝ≥0∞) / (n + 1 : ℕ)) ≤ ∑ s ∈ F, μG (S s) := by
      calc (m : ℝ≥0∞) * ((1 : ℝ≥0∞) / (n + 1 : ℕ))
        _ = ∑ _ ∈ F, ((1 : ℝ≥0∞) / (n + 1 : ℕ)) := by simp [hFcard]
        _ ≤ ∑ s ∈ F, μG (S s) := Finset.sum_le_sum fun s hs ↦ (hFsub hs).2
    have hsum2 : ∑ s ∈ F, μG (S s) ≤ μG {x : G | HomogeneousGroup.homNorm x ≤ 2 * r} := by
      rw [← measure_biUnion_finset (fun s₁ _ s₂ _ hne ↦ hdisj hne) (fun s _ ↦ hmeas s)]
      refine measure_mono ?_
      rintro x hx
      simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨s, hsF, hxs⟩ := hx
      exact hsub s (hFsub hsF).1 hxs
    have hmul_le : (m : ℝ≥0∞) ≤
        (n + 1 : ℕ) * μG {x : G | HomogeneousGroup.homNorm x ≤ 2 * r} := by
      have h1 : ((n + 1 : ℕ) : ℝ≥0∞) * ((m : ℝ≥0∞) * ((1 : ℝ≥0∞) / (n + 1 : ℕ))) ≤
          (n + 1 : ℕ) * μG {x : G | HomogeneousGroup.homNorm x ≤ 2 * r} :=
        mul_le_mul_right (hsum1.trans hsum2) _
      have hcancel :
          ((n + 1 : ℕ) : ℝ≥0∞) * ((m : ℝ≥0∞) * ((1 : ℝ≥0∞) / (n + 1 : ℕ))) = (m : ℝ≥0∞) := by
        rw [one_div, mul_left_comm,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
            (ENNReal.natCast_ne_top _), mul_one]
      rwa [hcancel] at h1
    exact not_lt_of_ge hmul_le hm
  have huncountable : ¬ (Set.Icc (r / 2) (2 * r)).Countable := by
    rw [Cardinal.Real.Icc_countable_iff]
    linarith
  have hex : ∃ s ∈ Set.Icc (r / 2) (2 * r), μG (S s) = 0 := by
    by_contra hall
    push Not at hall
    refine huncountable (hcountable.mono fun s hs ↦ ?_)
    exact ⟨hs, hall s hs⟩
  obtain ⟨s, hs, hμs⟩ := hex
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  let t := s / r
  have ht_pos : 0 < t := div_pos hs_pos hr
  have himg : S s = HomogeneousGroup.dilation t '' S r := by
    ext x; constructor
    · intro hx
      refine ⟨HomogeneousGroup.dilation t⁻¹ x, ?_, HomogeneousGroup.dilation_dilation_inv ht_pos x⟩
      change HomogeneousGroup.homNorm (HomogeneousGroup.dilation t⁻¹ x) = r
      rw [HomogeneousGroup.homNorm_dilation (inv_pos.mpr ht_pos).le, hx]
      simp only [t]; field_simp
    · rintro ⟨y, hy, rfl⟩
      change HomogeneousGroup.homNorm (HomogeneousGroup.dilation t y) = s
      rw [HomogeneousGroup.homNorm_dilation ht_pos.le, hy]
      simp only [t]; field_simp
  rw [himg, HomogeneousGroup.haarMeasure_image_dilation ht_pos (S r)] at hμs
  rcases mul_eq_zero.mp hμs with hpow | h0
  · exfalso
    have hpos : 0 < ENNReal.ofReal (t ^ HomogeneousGroup.homDim G) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht_pos _)
    exact hpos.ne' hpow
  · exact h0

omit [Nontrivial G] in
/-- Every open homogeneous ball of positive radius has finite Haar measure. -/
lemma homBall_measure_ne_top (g : G) {r : ℝ} (hr : 0 < r) :
    μG (HomogeneousGroup.homBall g r) ≠ ⊤ := by
  rw [HomogeneousGroup.haarMeasure_homBall g hr]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (HomogeneousGroup.unitBallVol_ne_top)

omit [Nontrivial G] in
/-- Every open homogeneous ball of positive radius has strictly positive Haar measure. -/
lemma homBall_measure_pos (g : G) {r : ℝ} (hr : 0 < r) :
    0 < μG (HomogeneousGroup.homBall g r) := by
  rw [HomogeneousGroup.haarMeasure_homBall g hr]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
    (HomogeneousGroup.unitBallVol_pos).ne'

private lemma tendsto_inv_add_one_zero :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  simpa only [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)))

omit [Nontrivial G] in
private lemma tendsto_dilation_inv_one (y : G) :
    Tendsto (fun n : ℕ ↦ HomogeneousGroup.dilation (((n : ℝ) + 1)⁻¹) y) atTop (𝓝 (1 : G)) := by
  have hcont : Continuous (fun s : ℝ ↦ HomogeneousGroup.dilation s y) :=
    HomogeneousGroup.coords.symm.continuous.comp (continuous_pi fun i ↦
      (continuous_id.rpow_const (fun _ ↦ Or.inr (HomogeneousGroup.weights_pos i).le)).mul
        continuous_const)
  have h0 : HomogeneousGroup.dilation (0 : ℝ) y = 1 :=
    HomogeneousGroup.coords.injective (by
      ext i
      simp [HomogeneousGroup.dilation_def,
        Real.zero_rpow (HomogeneousGroup.weights_pos i).ne'])
  rw [← h0]
  exact hcont.continuousAt.tendsto.comp tendsto_inv_add_one_zero

omit [Nontrivial G] in
private lemma aestronglyMeasurable_mul_indicator_dilated {K : G → ℂ} (hK : Integrable K μG)
    {B : Set G} (hB : MeasurableSet B) (x : G) (s : ℝ) :
    AEStronglyMeasurable
      (fun y : G ↦ K y * B.indicator (fun _ ↦ (1 : ℂ))
        (x * (HomogeneousGroup.dilation s y)⁻¹)) μG := by
  have hmeas_map : Measurable (fun y : G ↦ x * (HomogeneousGroup.dilation s y)⁻¹) :=
    (continuous_const.mul (HomogeneousGroup.continuous_dilation (G := G) s).inv).measurable
  have hind : Measurable (fun y : G ↦ B.indicator (fun _ ↦ (1 : ℂ))
      (x * (HomogeneousGroup.dilation s y)⁻¹)) :=
    (measurable_const.indicator hB).comp hmeas_map
  exact hK.1.mul hind.aestronglyMeasurable

omit [Nontrivial G] in
private lemma rightHaarConvCLM_indicator_homBall_ae {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    {K : G → ℂ} (hK : Integrable K μG)
    (hhom : IsHomogeneous (rightHaarConvCLM (E := ℂ) K hK p))
    (r : ℝ) (hr : 0 < r) :
    (rightHaarConvCLM K hK p
      (indicatorConstLp p (HomogeneousGroup.isOpen_homBall (1 : G) r).measurableSet
        (homBall_measure_ne_top 1 hr) (1 : ℂ)) : G → ℂ) =ᵐ[μG]
      (HomogeneousGroup.homBall (1 : G) r).indicator (fun _ ↦ ∫ y : G, K y ∂μG) := by
  classical
  set B : Set G := HomogeneousGroup.homBall (1 : G) r
  have hB : MeasurableSet B := (HomogeneousGroup.isOpen_homBall (1 : G) r).measurableSet
  set fB : Lp ℂ p μG := indicatorConstLp p hB (homBall_measure_ne_top 1 hr) (1 : ℂ)
  have hconv_eq : ∀ (t : PosReal),
      rightHaarConvCLM (dilateKernel t K) (integrable_dilateKernel t hK) p fB =
        rightHaarConvCLM K hK p fB := by
    intro t
    rw [rightHaarConvCLM_dilateKernel t hK fB]
    have hinv : (⟨t, 1⟩ : HomogeneousSemidirect G)⁻¹ = ⟨t⁻¹, 1⟩ := by
      refine HomogeneousSemidirect.ext rfl ?_
      simp [HomogeneousSemidirect.inv_snd, HomogeneousGroup.dilation_apply_one]
    have hcomm := DFunLike.congr_fun (hhom t)
      (semidirectLpRep (𝕜 := ℂ) (⟨t, 1⟩ : HomogeneousSemidirect G)⁻¹ fB)
    change rightHaarConvCLM K hK p
        (semidirectLpRep (𝕜 := ℂ) ⟨t, 1⟩
          (semidirectLpRep (𝕜 := ℂ) (⟨t, 1⟩ : HomogeneousSemidirect G)⁻¹ fB)) =
      semidirectLpRep (𝕜 := ℂ) ⟨t, 1⟩
        (rightHaarConvCLM K hK p
          (semidirectLpRep (𝕜 := ℂ) (⟨t, 1⟩ : HomogeneousSemidirect G)⁻¹ fB)) at hcomm
    rw [semidirectLpRep_inv, LinearIsometryEquiv.apply_symm_apply,
      ← semidirectLpRep_inv, hinv] at hcomm
    exact hcomm.symm
  have hfn : (fB : G → ℂ) =ᵐ[μG] B.indicator (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hscale_eval : ∀ (t : PosReal),
      (rightHaarConvCLM K hK p fB : G → ℂ) =ᵐ[μG]
        fun x ↦ ∫ y : G, K y * B.indicator (fun _ ↦ (1 : ℂ))
          (x * (HomogeneousGroup.dilation t.val y)⁻¹) ∂μG := by
    intro t
    have h1 := congr_arg (fun u : Lp ℂ p μG ↦ (u : G → ℂ)) (hconv_eq t)
    have heval := rightHaarConvCLM_coeFn (dilateKernel t K) (integrable_dilateKernel t hK) p fB
    filter_upwards [heval] with x hx
    rw [← h1, hx]
    dsimp only [dilateKernel]
    have hsm : ∀ y : G,
        (((t.val ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) *
          K (HomogeneousGroup.dilation t.val⁻¹ y)) • fB (x * y⁻¹) =
        ((t.val ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) *
          (K (HomogeneousGroup.dilation t.val⁻¹ y) * fB (x * y⁻¹)) := fun _ ↦ by
      rw [smul_eq_mul, mul_assoc]
    simp_rw [hsm]
    rw [integral_const_mul]
    have hsub := HomogeneousGroup.integral_comp_dilation (inv_pos.mpr t.pos)
      (fun z : G ↦ K z * fB (x * (HomogeneousGroup.dilation t.val z)⁻¹))
    have heq : (fun y : G ↦ K (HomogeneousGroup.dilation t.val⁻¹ y) *
          fB (x * (HomogeneousGroup.dilation t.val (HomogeneousGroup.dilation t.val⁻¹ y))⁻¹)) =
        fun y : G ↦ K (HomogeneousGroup.dilation t.val⁻¹ y) * fB (x * y⁻¹) := by
      ext y; rw [HomogeneousGroup.dilation_dilation_inv t.pos]
    rw [heq] at hsub
    rw [hsub, Complex.real_smul, ← mul_assoc]
    have hpow1 : ((t.val ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) *
        (((t.val⁻¹) ^ (-HomogeneousGroup.homDim G) : ℝ) : ℂ) = 1 := by
      norm_cast
      rw [Real.inv_rpow t.pos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos t.pos _).ne']
    rw [hpow1, one_mul]
    have hmp_z : QuasiMeasurePreserving
        (fun z : G ↦ x * (HomogeneousGroup.dilation t.val z)⁻¹) μG μG := by
      have hcomp_eq : (fun z : G ↦ x * (HomogeneousGroup.dilation t.val z)⁻¹) =
          ((fun u : G ↦ x * u) ∘ Inv.inv) ∘ HomogeneousGroup.dilation t.val := rfl
      rw [hcomp_eq]
      exact ((measurePreserving_mul_left μG x).quasiMeasurePreserving.comp
        (Measure.measurePreserving_inv μG).quasiMeasurePreserving).comp
        (quasiMeasurePreserving_dilation t.pos)
    refine integral_congr_ae ?_
    filter_upwards [hmp_z.ae hfn] with z hz
    exact congr_arg (K z * ·) hz
  have hseq : ∀ n : ℕ, (rightHaarConvCLM K hK p fB : G → ℂ) =ᵐ[μG]
      fun x ↦ ∫ y : G, K y * B.indicator (fun _ ↦ (1 : ℂ))
        (x * (HomogeneousGroup.dilation (((n : ℝ) + 1)⁻¹) y)⁻¹) ∂μG :=
    fun n ↦ hscale_eval ⟨((n : ℝ) + 1)⁻¹, by positivity⟩
  have hsphere_null : ∀ᵐ x ∂μG, HomogeneousGroup.homNorm x ≠ r :=
    measure_eq_zero_iff_ae_notMem.mp (haarMeasure_homNorm_eq_zero hr)
  filter_upwards [ae_all_iff.mpr hseq, hsphere_null] with x hx hne_r
  by_cases hxB : x ∈ B
  · rw [Set.indicator_of_mem hxB]
    have hlim : Tendsto
        (fun n : ℕ ↦ ∫ y : G, K y * B.indicator (fun _ ↦ (1 : ℂ))
          (x * (HomogeneousGroup.dilation (((n : ℝ) + 1)⁻¹) y)⁻¹) ∂μG)
        atTop (𝓝 (∫ y : G, K y ∂μG)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (F := fun n : ℕ ↦ fun y : G ↦ K y * B.indicator (fun _ ↦ (1 : ℂ))
          (x * (HomogeneousGroup.dilation (((n : ℝ) + 1)⁻¹) y)⁻¹))
        (f := K)
        (fun y ↦ ‖K y‖)
        (fun n ↦ aestronglyMeasurable_mul_indicator_dilated hK hB x (((n : ℝ) + 1)⁻¹))
        hK.norm
        (fun n ↦ .of_forall fun y ↦ by
          rw [norm_mul]
          by_cases hm : x * (HomogeneousGroup.dilation (((n : ℝ) + 1)⁻¹) y)⁻¹ ∈ B
          · simp [hm]
          · simp [hm, norm_nonneg])
        (.of_forall fun y ↦ ?_)
      have hpt : Tendsto (fun n : ℕ ↦ x * (HomogeneousGroup.dilation (((n : ℝ) + 1)⁻¹) y)⁻¹)
          atTop (𝓝 x) := by
        simpa using tendsto_const_nhds.mul (tendsto_dilation_inv_one (G := G) y).inv
      have hev : ∀ᶠ n : ℕ in atTop,
          x * (HomogeneousGroup.dilation (((n : ℝ) + 1)⁻¹) y)⁻¹ ∈ B :=
        hpt.eventually ((HomogeneousGroup.isOpen_homBall 1 r).mem_nhds hxB)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      simp [hn]
    exact tendsto_nhds_unique
      ((tendsto_const_nhds (x := (rightHaarConvCLM K hK p fB : G → ℂ) x)).congr
        fun n ↦ hx n) hlim
  · rw [Set.indicator_of_notMem hxB]
    have hgt_r : r < HomogeneousGroup.homNorm x := by
      have hle : ¬ HomogeneousGroup.homNorm x < r := by
        intro hlt
        exact hxB (by
          rw [HomogeneousGroup.mem_homBall_iff, HomogeneousGroup.homDist_one_left]
          exact hlt)
      exact lt_of_le_of_ne (not_lt.mp hle) hne_r.symm
    have hopen_out : IsOpen {z : G | HomogeneousGroup.homNorm z ≤ r}ᶜ :=
      (isClosed_le HomogeneousGroup.continuous_homNorm continuous_const).isOpen_compl
    have hx_out : x ∈ {z : G | HomogeneousGroup.homNorm z ≤ r}ᶜ := by
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq]
      exact not_le.mpr hgt_r
    have hlim : Tendsto
        (fun n : ℕ ↦ ∫ y : G, K y * B.indicator (fun _ ↦ (1 : ℂ))
          (x * (HomogeneousGroup.dilation (((n : ℝ) + 1)⁻¹) y)⁻¹) ∂μG)
        atTop (𝓝 0) := by
      have hzero : (0 : ℂ) = ∫ _ : G, (0 : ℂ) ∂μG := by simp
      rw [hzero]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (F := fun n : ℕ ↦ fun y : G ↦ K y * B.indicator (fun _ ↦ (1 : ℂ))
          (x * (HomogeneousGroup.dilation (((n : ℝ) + 1)⁻¹) y)⁻¹))
        (f := fun _ : G ↦ (0 : ℂ))
        (fun y ↦ ‖K y‖)
        (fun n ↦ aestronglyMeasurable_mul_indicator_dilated hK hB x (((n : ℝ) + 1)⁻¹))
        hK.norm
        (fun n ↦ .of_forall fun y ↦ by
          rw [norm_mul]
          by_cases hm : x * (HomogeneousGroup.dilation (((n : ℝ) + 1)⁻¹) y)⁻¹ ∈ B
          · simp [hm]
          · simp [hm, norm_nonneg])
        (.of_forall fun y ↦ ?_)
      have hpt : Tendsto (fun n : ℕ ↦ x * (HomogeneousGroup.dilation (((n : ℝ) + 1)⁻¹) y)⁻¹)
          atTop (𝓝 x) := by
        simpa using tendsto_const_nhds.mul (tendsto_dilation_inv_one (G := G) y).inv
      have hev : ∀ᶠ n : ℕ in atTop,
          x * (HomogeneousGroup.dilation (((n : ℝ) + 1)⁻¹) y)⁻¹ ∉ B := by
        filter_upwards [hpt.eventually (hopen_out.mem_nhds hx_out)] with n hn hmem
        apply hn
        rw [HomogeneousGroup.mem_homBall_iff, HomogeneousGroup.homDist_one_left] at hmem
        exact hmem.le
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      simp [hn]
    exact tendsto_nhds_unique
      ((tendsto_const_nhds (x := (rightHaarConvCLM K hK p fB : G → ℂ) x)).congr
        fun n ↦ hx n) hlim

omit [Nontrivial G] in
private lemma aestronglyMeasurable_inter_homBall_ratio (r : ℝ) :
    AEStronglyMeasurable (fun y : G ↦
      (((μG (HomogeneousGroup.homBall (1 : G) r ∩
          ((fun u ↦ u * y) '' HomogeneousGroup.homBall (1 : G) r))).toReal /
        (μG (HomogeneousGroup.homBall (1 : G) r)).toReal : ℝ) : ℂ)) μG := by
  have : SecondCountableTopology G := HomogeneousGroup.secondCountableTopology G
  let B := HomogeneousGroup.homBall (1 : G) r
  have hB : MeasurableSet B := (HomogeneousGroup.isOpen_homBall (1 : G) r).measurableSet
  have hprod_meas : MeasurableSet {q : G × G | q.2 ∈ B ∧ q.2 * q.1⁻¹ ∈ B} :=
    (hB.preimage measurable_snd).inter
      (hB.preimage (continuous_snd.mul continuous_fst.inv).measurable)
  have hsm_ind : StronglyMeasurable (fun q : G × G ↦
      ({q : G × G | q.2 ∈ B ∧ q.2 * q.1⁻¹ ∈ B}).indicator (fun _ ↦ (1 : ℂ)) q) :=
    stronglyMeasurable_const.indicator hprod_meas
  have hsm_int : StronglyMeasurable (fun y : G ↦
      ∫ x : G, ({q : G × G | q.2 ∈ B ∧ q.2 * q.1⁻¹ ∈ B}).indicator
        (fun _ ↦ (1 : ℂ)) (y, x) ∂μG) :=
    hsm_ind.integral_prod_right'
  have heq : ∀ y : G, ((μG (B ∩ ((fun u ↦ u * y) '' B))).toReal : ℂ) =
      ∫ x : G, ({q : G × G | q.2 ∈ B ∧ q.2 * q.1⁻¹ ∈ B}).indicator
        (fun _ ↦ (1 : ℂ)) (y, x) ∂μG := by
    intro y
    have hset : {x : G | x ∈ B ∧ x * y⁻¹ ∈ B} = B ∩ ((fun u ↦ u * y) '' B) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_image]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨x * y⁻¹, h, inv_mul_cancel_right x y⟩, ?_⟩
      rintro ⟨u, hu, rfl⟩; simpa using hu
    have hind : (fun x : G ↦ ({q : G × G | q.2 ∈ B ∧ q.2 * q.1⁻¹ ∈ B}).indicator
          (fun _ ↦ (1 : ℂ)) (y, x)) =
        (B ∩ ((fun u ↦ u * y) '' B)).indicator (fun _ ↦ (1 : ℂ)) := by
      ext x
      change ({x : G | x ∈ B ∧ x * y⁻¹ ∈ B}).indicator (fun _ ↦ (1 : ℂ)) x = _
      rw [hset]
    have himg_meas : MeasurableSet (B ∩ ((fun u ↦ u * y) '' B)) :=
      hB.inter ((Homeomorph.mulRight y).isOpenMap B
        (HomogeneousGroup.isOpen_homBall (1 : G) r)).measurableSet
    rw [hind, integral_indicator himg_meas, setIntegral_const, Measure.real, Complex.real_smul,
      mul_one]
  have hfun_eq : (fun y : G ↦
        (((μG (B ∩ ((fun u ↦ u * y) '' B))).toReal / (μG B).toReal : ℝ) : ℂ)) =
      fun y : G ↦ (∫ x : G, ({q : G × G | q.2 ∈ B ∧ q.2 * q.1⁻¹ ∈ B}).indicator
        (fun _ ↦ (1 : ℂ)) (y, x) ∂μG) * (((μG B).toReal : ℂ))⁻¹ := by
    ext y
    push_cast
    rw [div_eq_mul_inv, heq y]
  change AEStronglyMeasurable
    (fun y : G ↦ (((μG (B ∩ ((fun u ↦ u * y) '' B))).toReal / (μG B).toReal : ℝ) : ℂ)) μG
  rw [hfun_eq]
  exact hsm_int.aestronglyMeasurable.mul_const _

private lemma integral_eq_zero_of_isHomogeneous_rightHaarConvCLM {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    {K : G → ℂ} (hK : Integrable K μG)
    (hhom : IsHomogeneous (rightHaarConvCLM (E := ℂ) K hK p)) :
    ∫ y : G, K y ∂μG = 0 := by
  classical
  have : SecondCountableTopology G := HomogeneousGroup.secondCountableTopology G
  let c : ℂ := ∫ y : G, K y ∂μG
  have hc_eq : ∀ (r : ℝ) (hr : 0 < r),
      let B := HomogeneousGroup.homBall (1 : G) r
      c * ((μG B).toReal : ℂ) =
        ∫ y : G, K y * ((μG (B ∩ ((fun u ↦ u * y) '' B))).toReal : ℂ) ∂μG := by
    intro r hr B
    let hB : MeasurableSet B := (HomogeneousGroup.isOpen_homBall (1 : G) r).measurableSet
    let fB : Lp ℂ p μG := indicatorConstLp p hB (homBall_measure_ne_top (1 : G) hr) (1 : ℂ)
    have hfn : (fB : G → ℂ) =ᵐ[μG] B.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
    have h1 : (∫ x in B, (rightHaarConvCLM K hK p fB : G → ℂ) x ∂μG) =
        ∫ _ in B, c ∂μG :=
      setIntegral_congr_ae hB
        ((rightHaarConvCLM_indicator_homBall_ae hK hhom r hr).mono fun x hx hxB ↦ by
          rw [hx, Set.indicator_of_mem hxB])
    have h2 : (∫ x in B, (rightHaarConvCLM K hK p fB : G → ℂ) x ∂μG) =
        ∫ x in B, (∫ y : G, K y • fB (x * y⁻¹) ∂μG) ∂μG :=
      setIntegral_congr_ae hB ((rightHaarConvCLM_coeFn K hK p fB).mono fun x hx _ ↦ hx)
    rw [setIntegral_const, Measure.real, Complex.real_smul, mul_comm] at h1
    rw [← h1, h2]
    have hprod_int : Integrable (fun q : G × G ↦
        B.indicator (fun _ ↦ (1 : ℂ)) q.1 *
          (K q.2 * B.indicator (fun _ ↦ (1 : ℂ)) (q.1 * q.2⁻¹))) (Measure.prod μG μG) := by
      have hsm : AEStronglyMeasurable (fun q : G × G ↦
          B.indicator (fun _ ↦ (1 : ℂ)) q.1 *
            (K q.2 * B.indicator (fun _ ↦ (1 : ℂ)) (q.1 * q.2⁻¹))) (Measure.prod μG μG) :=
        ((measurable_const.indicator hB).comp measurable_fst).aestronglyMeasurable.mul
          (hK.1.comp_snd.mul (((measurable_const.indicator hB).comp
            (continuous_fst.mul continuous_snd.inv).measurable).aestronglyMeasurable))
      refine ⟨hsm, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod_symm _ hsm.eNorm]
      have hstep : ∀ y : G,
          ∫⁻ x : G, ‖B.indicator (fun _ ↦ (1 : ℂ)) x *
            (K y * B.indicator (fun _ ↦ (1 : ℂ)) (x * y⁻¹))‖ₑ ∂μG ≤
            ‖K y‖ₑ * μG B := fun y ↦ by
        calc ∫⁻ x : G, ‖B.indicator (fun _ ↦ (1 : ℂ)) x *
              (K y * B.indicator (fun _ ↦ (1 : ℂ)) (x * y⁻¹))‖ₑ ∂μG
          _ ≤ ∫⁻ x : G, B.indicator (fun _ ↦ ‖K y‖ₑ) x ∂μG := by
              refine lintegral_mono fun x ↦ ?_
              by_cases hx : x ∈ B
              · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, eNorm_mul, eNorm_mul]
                by_cases hxy : x * y⁻¹ ∈ B <;> simp [hxy]
              · simp [hx]
          _ = ‖K y‖ₑ * μG B := by rw [lintegral_indicator_const hB, mul_comm]
      exact ((lintegral_mono hstep).trans_eq
        (lintegral_mul_const' _ _ (homBall_measure_ne_top (1 : G) hr))).trans_lt
        (ENNReal.mul_lt_top hK.2 (lt_top_iff_ne_top.mpr (homBall_measure_ne_top (1 : G) hr)))
    have hrew_lhs : (∫ x in B, (∫ y : G, K y • fB (x * y⁻¹) ∂μG) ∂μG) =
        ∫ x : G, ∫ y : G, B.indicator (fun _ ↦ (1 : ℂ)) x *
          (K y * B.indicator (fun _ ↦ (1 : ℂ)) (x * y⁻¹)) ∂μG ∂μG := by
      rw [← integral_indicator hB]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
        have hmp_xy : MeasurePreserving (fun y : G ↦ x * y⁻¹) μG μG :=
          (measurePreserving_mul_left μG x).comp (Measure.measurePreserving_inv μG)
        refine integral_congr_ae ?_
        filter_upwards [hmp_xy.quasiMeasurePreserving.ae hfn] with y hy
        rw [Set.indicator_of_mem hx, one_mul, smul_eq_mul]
        exact congr_arg (K y * ·) hy
      · simp [hx]
    rw [hrew_lhs, integral_integral_swap hprod_int]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    have hinner : (∫ x : G, B.indicator (fun _ ↦ (1 : ℂ)) x *
          (K y * B.indicator (fun _ ↦ (1 : ℂ)) (x * y⁻¹)) ∂μG) =
        K y * ∫ x : G, (B ∩ ((fun u ↦ u * y) '' B)).indicator (fun _ ↦ (1 : ℂ)) x ∂μG := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      have hmem_iff : x ∈ B ∩ ((fun u ↦ u * y) '' B) ↔ x ∈ B ∧ x * y⁻¹ ∈ B := by
        simp only [Set.mem_inter_iff, Set.mem_image]
        refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨x * y⁻¹, h, inv_mul_cancel_right x y⟩⟩
        rintro ⟨u, hu, rfl⟩; simpa using hu
      by_cases hx : x ∈ B ∩ ((fun u ↦ u * y) '' B)
      · obtain ⟨hx1, hx2⟩ := hmem_iff.mp hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx1, Set.indicator_of_mem hx2,
          one_mul, mul_one]
      · rw [Set.indicator_of_notMem hx, mul_zero]
        by_cases hx1 : x ∈ B
        · have hx2 : x * y⁻¹ ∉ B := fun h2 ↦ hx (hmem_iff.mpr ⟨hx1, h2⟩)
          simp [hx1, hx2]
        · simp [hx1]
    have himg_meas : MeasurableSet (B ∩ ((fun u ↦ u * y) '' B)) :=
      hB.inter ((Homeomorph.mulRight y).isOpenMap B
        (HomogeneousGroup.isOpen_homBall (1 : G) r)).measurableSet
    rw [hinner, integral_indicator himg_meas, setIntegral_const, Measure.real, Complex.real_smul,
      mul_one]
  have htend_c : Tendsto (fun n : ℕ ↦ ∫ y : G, K y *
      (((μG (HomogeneousGroup.homBall (1 : G) (((n : ℝ) + 1)⁻¹) ∩
        ((fun u ↦ u * y) '' HomogeneousGroup.homBall (1 : G) (((n : ℝ) + 1)⁻¹)))).toReal /
        (μG (HomogeneousGroup.homBall (1 : G) (((n : ℝ) + 1)⁻¹))).toReal : ℝ) : ℂ) ∂μG)
      atTop (𝓝 0) := by
    have hzero : (0 : ℂ) = ∫ _ : G, (0 : ℂ) ∂μG := by simp
    rw [hzero]
    have hae_ne_one : ∀ᵐ y ∂μG, y ≠ (1 : G) := by
      have hnull : μG {(1 : G)} = 0 := HomogeneousGroup.haarMeasure_singleton_eq_zero (1 : G)
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy
      rwa [Set.mem_singleton_iff] at hy
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := fun n : ℕ ↦ fun y : G ↦ K y *
        (((μG (HomogeneousGroup.homBall (1 : G) (((n : ℝ) + 1)⁻¹) ∩
          ((fun u ↦ u * y) '' HomogeneousGroup.homBall (1 : G) (((n : ℝ) + 1)⁻¹)))).toReal /
          (μG (HomogeneousGroup.homBall (1 : G) (((n : ℝ) + 1)⁻¹))).toReal : ℝ) : ℂ))
      (f := fun _ : G ↦ (0 : ℂ))
      (fun y ↦ ‖K y‖)
      (fun n ↦ hK.1.mul (aestronglyMeasurable_inter_homBall_ratio (((n : ℝ) + 1)⁻¹)))
      hK.norm
      (fun n ↦ .of_forall fun y ↦ ?_)
      (hae_ne_one.mono fun y hy1 ↦ ?_)
    · let r : ℝ := ((n : ℝ) + 1)⁻¹
      have hr : 0 < r := by positivity
      let B := HomogeneousGroup.homBall (1 : G) r
      have hle : (μG (B ∩ ((fun u ↦ u * y) '' B))).toReal ≤ (μG B).toReal :=
        ENNReal.toReal_mono (homBall_measure_ne_top (1 : G) hr) (measure_mono Set.inter_subset_left)
      have hpos : 0 < (μG B).toReal :=
        ENNReal.toReal_pos (homBall_measure_pos (1 : G) hr).ne' (homBall_measure_ne_top (1 : G) hr)
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg ENNReal.toReal_nonneg hpos.le)]
      exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hpos).mpr hle)
    · have hy_pos : 0 < HomogeneousGroup.homNorm y :=
        lt_of_le_of_ne (HomogeneousGroup.homNorm_nonneg y)
          (fun h0 ↦ hy1 (HomogeneousGroup.homNorm_eq_zero_iff.mp h0.symm))
      let C : ℝ := HomogeneousGroup.quasiTriangleConst G
      have hC : 1 ≤ C := HomogeneousGroup.one_le_quasiTriangleConst
      have hev : ∀ᶠ n : ℕ in atTop,
          ((n : ℝ) + 1)⁻¹ < HomogeneousGroup.homNorm y / (2 * C) :=
        tendsto_inv_add_one_zero.eventually (gt_mem_nhds (by positivity))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      let r : ℝ := ((n : ℝ) + 1)⁻¹
      let B := HomogeneousGroup.homBall (1 : G) r
      have hdisj : B ∩ ((fun u ↦ u * y) '' B) = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
        rcases hx with ⟨hxB, u, huB, rfl⟩
        rw [HomogeneousGroup.mem_homBall_iff, HomogeneousGroup.homDist_one_left] at hxB huB
        have hy_le : HomogeneousGroup.homNorm y ≤
            C * (HomogeneousGroup.homNorm u + HomogeneousGroup.homNorm (u * y)) := by
          have h1 := HomogeneousGroup.homNorm_mul_le u⁻¹ (u * y)
          rw [inv_mul_cancel_left, HomogeneousGroup.homNorm_inv] at h1
          exact h1
        have hsum : HomogeneousGroup.homNorm u + HomogeneousGroup.homNorm (u * y) < 2 * r := by
          linarith
        have hlt1 : C * (HomogeneousGroup.homNorm u + HomogeneousGroup.homNorm (u * y)) <
            C * (2 * r) := mul_lt_mul_of_pos_left hsum (by positivity)
        have hlt2 : C * (2 * r) < HomogeneousGroup.homNorm y := by
          have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)).mp hn
          linarith
        linarith
      change (0 : ℂ) = K y *
        (((μG (B ∩ ((fun u ↦ u * y) '' B))).toReal / (μG B).toReal : ℝ) : ℂ)
      rw [hdisj, measure_empty, ENNReal.toReal_zero, zero_div, Complex.ofReal_zero, mul_zero]
  have hc_seq : ∀ n : ℕ, c = ∫ y : G, K y *
      (((μG (HomogeneousGroup.homBall (1 : G) (((n : ℝ) + 1)⁻¹) ∩
        ((fun u ↦ u * y) '' HomogeneousGroup.homBall (1 : G) (((n : ℝ) + 1)⁻¹)))).toReal /
        (μG (HomogeneousGroup.homBall (1 : G) (((n : ℝ) + 1)⁻¹))).toReal : ℝ) : ℂ) ∂μG := by
    intro n
    let r : ℝ := ((n : ℝ) + 1)⁻¹
    have hr : 0 < r := by positivity
    let B := HomogeneousGroup.homBall (1 : G) r
    have hpos : 0 < (μG B).toReal :=
      ENNReal.toReal_pos (homBall_measure_pos (1 : G) hr).ne' (homBall_measure_ne_top (1 : G) hr)
    have h1 := hc_eq r hr
    dsimp only [B, r] at h1 ⊢
    have hmul := congr_arg
      (fun z : ℂ ↦
        z * (((μG (HomogeneousGroup.homBall (1 : G) (((n : ℝ) + 1)⁻¹))).toReal : ℝ) : ℂ)⁻¹)
      h1
    have hne0 :
        (((μG (HomogeneousGroup.homBall (1 : G) (((n : ℝ) + 1)⁻¹))).toReal : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [mul_assoc, mul_inv_cancel₀ hne0, mul_one, ← integral_mul_const] at hmul
    rw [hmul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    push_cast; ring
  exact tendsto_nhds_unique (tendsto_const_nhds (x := c)) (htend_c.congr fun n ↦ (hc_seq n).symm)

private lemma rightHaarConvCLM_indicator_homBall_eq_zero {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    {K : G → ℂ} (hK : Integrable K μG)
    (hhom : IsHomogeneous (rightHaarConvCLM (E := ℂ) K hK p))
    (g : G) (r : ℝ) (hr : 0 < r) :
    rightHaarConvCLM K hK p
      (indicatorConstLp p (HomogeneousGroup.isOpen_homBall g r).measurableSet
        (homBall_measure_ne_top g hr) (1 : ℂ)) = 0 := by
  let B := HomogeneousGroup.homBall g r
  let hB : MeasurableSet B := (HomogeneousGroup.isOpen_homBall g r).measurableSet
  let B₁ := HomogeneousGroup.homBall (1 : G) r
  have hB₁ : MeasurableSet B₁ := (HomogeneousGroup.isOpen_homBall (1 : G) r).measurableSet
  have hK_int_zero := integral_eq_zero_of_isHomogeneous_rightHaarConvCLM hK hhom
  have hB₁_zero : rightHaarConvCLM K hK p
      (indicatorConstLp p hB₁ (homBall_measure_ne_top (1 : G) hr) (1 : ℂ)) = 0 := by
    refine Lp.ext ?_
    filter_upwards [rightHaarConvCLM_indicator_homBall_ae hK hhom r hr,
      Lp.coeFn_zero ℂ p μG] with x hx hz
    rw [hx, hz, hK_int_zero, Set.indicator_zero, Pi.zero_apply]
  have hshift : indicatorConstLp p hB (homBall_measure_ne_top g hr) (1 : ℂ) =
      semidirectLpRep (𝕜 := ℂ) ⟨1, g⟩
        (indicatorConstLp p hB₁ (homBall_measure_ne_top (1 : G) hr) (1 : ℂ)) := by
    refine Lp.ext ?_
    have hmp : MeasurePreserving (fun x : G ↦ g⁻¹ * x) μG μG := measurePreserving_mul_left μG g⁻¹
    filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hB)
        (hμs := homBall_measure_ne_top g hr) (c := (1 : ℂ)),
      coeFn_semidirectLpRep (𝕜 := ℂ) (E := ℂ) (p := p) ⟨1, g⟩
        (indicatorConstLp p hB₁ (homBall_measure_ne_top (1 : G) hr) (1 : ℂ)),
      hmp.quasiMeasurePreserving.ae (indicatorConstLp_coeFn (p := p) (hs := hB₁)
        (hμs := homBall_measure_ne_top (1 : G) hr) (c := (1 : ℂ)))] with x hx1 hx2 hx3
    have hact_g : (⟨1, g⟩ : HomogeneousSemidirect G)⁻¹ • x = g⁻¹ * x := by
      rw [HomogeneousSemidirect.inv_smul_eq]; simp
    have h1val : (1 : PosReal).val = 1 := rfl
    rw [hx1, hx2, hact_g, h1val, Real.one_rpow]
    change B.indicator (fun _ ↦ (1 : ℂ)) x =
      (1 : ℂ) • (indicatorConstLp p hB₁ (homBall_measure_ne_top (1 : G) hr) (1 : ℂ) : G → ℂ)
        (g⁻¹ * x)
    rw [one_smul, hx3]
    have hmem_iff : x ∈ B ↔ g⁻¹ * x ∈ B₁ := by
      simp only [B, B₁, HomogeneousGroup.mem_homBall_iff, HomogeneousGroup.homDist_def]
      rw [inv_one, one_mul]
    by_cases hx : x ∈ B
    · simp [hx, hmem_iff.mp hx]
    · simp [hx, show g⁻¹ * x ∉ B₁ from fun h ↦ hx (hmem_iff.mpr h)]
  change rightHaarConvCLM K hK p (indicatorConstLp p hB (homBall_measure_ne_top g hr) (1 : ℂ)) = 0
  rw [hshift]
  have hcomm := DFunLike.congr_fun
    (isShiftInvariant_rightHaarConvCLM (E := ℂ) K hK p g)
    (indicatorConstLp p hB₁ (homBall_measure_ne_top (1 : G) hr) (1 : ℂ))
  change rightHaarConvCLM K hK p
      (semidirectLpRep (𝕜 := ℂ) ⟨1, g⟩
        (indicatorConstLp p hB₁ (homBall_measure_ne_top (1 : G) hr) (1 : ℂ))) =
    semidirectLpRep (𝕜 := ℂ) ⟨1, g⟩
      (rightHaarConvCLM K hK p
        (indicatorConstLp p hB₁ (homBall_measure_ne_top (1 : G) hr) (1 : ℂ))) at hcomm
  rw [hcomm, hB₁_zero, map_zero]

/-- **Singular-kernel necessity (lines 682–683)**: on any nontrivial homogeneous group `G`, no
nonzero integrable (`L¹`) kernel `K` can define a homogeneous right convolution operator on
`Lp ℂ p (haarMeasure G)` (`1 ≤ p ≤ ∞`). -/
theorem eq_ae_zero_of_isHomogeneous_rightHaarConvCLM {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    {K : G → ℂ} (hK : Integrable K μG)
    (hhom : IsHomogeneous (rightHaarConvCLM (E := ℂ) K hK p)) :
    K =ᵐ[μG] 0 := by
  have : SecondCountableTopology G := HomogeneousGroup.secondCountableTopology G
  let e : G ≃ₜ (Fin (HomogeneousGroup.dim G) → ℝ) := HomogeneousGroup.coords
  have hmap_e : Measure.map e μG = volume := by
    rw [HomogeneousGroup.haarMeasure_def,
      Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
    have hcomp : (⇑e ∘ ⇑e.symm) = id := funext e.apply_symm_apply
    rw [hcomp, Measure.map_id]
  have hK' : Integrable (fun u : Fin (HomogeneousGroup.dim G) → ℝ ↦ K (e.symm u)) volume := by
    rw [HomogeneousGroup.haarMeasure_def,
      integrable_map_measure hK.1 e.symm.continuous.aemeasurable] at hK
    exact hK
  have hae_coord : (fun u : Fin (HomogeneousGroup.dim G) → ℝ ↦ K (e.symm u)) =ᵐ[volume] 0 := by
    refine hK'.ae_eq_zero_of_forall_integral_smul_eq_zero fun ψ ↦ ?_
    let φ : G → ℝ := fun x ↦ ψ (e x)
    have hφ_cont : Continuous φ := ψ.continuous.comp e.continuous
    have hφ_bound : ∀ x : G, ‖(φ x : ℂ)‖ ≤ ‖ψ‖ := fun x ↦ by
      rw [Complex.norm_real]; exact ψ.norm_coe_le_norm (e x)
    have hpair_zero : ∀ n : ℕ,
        let ε : ℝ := ((n : ℝ) + 1)⁻¹
        let B := HomogeneousGroup.homBall (1 : G) ε
        ∫ y : G, K y * ((∫ u in B, (φ (u * y) : ℂ) ∂μG) / ((μG B).toReal : ℂ)) ∂μG = 0 := by
      intro n ε B
      have hε : 0 < ε := by positivity
      have hB : MeasurableSet B := (HomogeneousGroup.isOpen_homBall (1 : G) ε).measurableSet
      let fB : Lp ℂ p μG := indicatorConstLp p hB (homBall_measure_ne_top (1 : G) hε) (1 : ℂ)
      have hfn : (fB : G → ℂ) =ᵐ[μG] B.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
      have hae0 : (fun x : G ↦ ∫ y : G, K y * B.indicator (fun _ ↦ (1 : ℂ)) (x * y⁻¹) ∂μG)
          =ᵐ[μG] 0 := by
        have h0 : (rightHaarConvCLM K hK p fB : G → ℂ) =ᵐ[μG] 0 := by
          rw [rightHaarConvCLM_indicator_homBall_eq_zero hK hhom (1 : G) ε hε]
          exact Lp.coeFn_zero ℂ p μG
        have hmp_xy : ∀ x : G, MeasurePreserving (fun y : G ↦ x * y⁻¹) μG μG := fun x ↦
          (measurePreserving_mul_left μG x).comp (Measure.measurePreserving_inv μG)
        filter_upwards [h0, rightHaarConvCLM_coeFn K hK p fB] with x hx0 hx1
        change (∫ y : G, K y * B.indicator (fun _ ↦ (1 : ℂ)) (x * y⁻¹) ∂μG) = 0
        have h1' : (∫ y : G, K y • fB (x * y⁻¹) ∂μG) = 0 := by
          rw [← hx1, hx0]; rfl
        rw [← h1']
        refine integral_congr_ae ?_
        filter_upwards [(hmp_xy x).quasiMeasurePreserving.ae hfn] with y hy
        rw [smul_eq_mul]
        exact congr_arg (K y * ·) hy.symm
      have hprod_int : Integrable (fun q : G × G ↦
          (φ q.1 : ℂ) * (K q.2 * B.indicator (fun _ ↦ (1 : ℂ)) (q.1 * q.2⁻¹)))
          (Measure.prod μG μG) := by
        have hsm : AEStronglyMeasurable (fun q : G × G ↦
            (φ q.1 : ℂ) * (K q.2 * B.indicator (fun _ ↦ (1 : ℂ)) (q.1 * q.2⁻¹)))
            (Measure.prod μG μG) :=
          ((Complex.continuous_ofReal.comp hφ_cont).aestronglyMeasurable.comp_fst).mul
            (hK.1.comp_snd.mul (((measurable_const.indicator hB).comp
              (continuous_fst.mul continuous_snd.inv).measurable).aestronglyMeasurable))
        refine ⟨hsm, ?_⟩
        rw [HasFiniteIntegral, lintegral_prod_symm _ hsm.eNorm]
        have hstep : ∀ y : G,
            ∫⁻ x : G, ‖(φ x : ℂ) *
              (K y * B.indicator (fun _ ↦ (1 : ℂ)) (x * y⁻¹))‖ₑ ∂μG ≤
              (ENNReal.ofReal ‖ψ‖ * ‖K y‖ₑ) * μG B := fun y ↦ by
          have hpre_meas : MeasurableSet ((fun x : G ↦ x * y⁻¹) ⁻¹' B) :=
            (continuous_id.mul continuous_const).measurable hB
          calc ∫⁻ x : G, ‖(φ x : ℂ) *
                (K y * B.indicator (fun _ ↦ (1 : ℂ)) (x * y⁻¹))‖ₑ ∂μG
            _ ≤ ∫⁻ x : G, ((fun x : G ↦ x * y⁻¹) ⁻¹' B).indicator
                  (fun _ ↦ ENNReal.ofReal ‖ψ‖ * ‖K y‖ₑ) x ∂μG := by
                refine lintegral_mono fun x ↦ ?_
                rw [eNorm_mul, eNorm_mul]
                by_cases hxy : x * y⁻¹ ∈ B
                · have hmem : x ∈ (fun x : G ↦ x * y⁻¹) ⁻¹' B := hxy
                  rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hxy]
                  have hφe : ‖(φ x : ℂ)‖ₑ ≤ ENNReal.ofReal ‖ψ‖ :=
                    ofReal_norm (φ x : ℂ) ▸ ENNReal.ofReal_le_ofReal (hφ_bound x)
                  simpa [mul_assoc] using mul_le_mul_left hφe ‖K y‖ₑ
                · have hmem : x ∉ (fun x : G ↦ x * y⁻¹) ⁻¹' B := hxy
                  simp [hmem, hxy]
            _ = (ENNReal.ofReal ‖ψ‖ * ‖K y‖ₑ) * μG ((fun x : G ↦ x * y⁻¹) ⁻¹' B) := by
                rw [lintegral_indicator_const hpre_meas, mul_comm]
            _ = (ENNReal.ofReal ‖ψ‖ * ‖K y‖ₑ) * μG B := by
                rw [measure_preimage_mul_right]
        have hconst_int : ∫⁻ y : G, (ENNReal.ofReal ‖ψ‖ * ‖K y‖ₑ) * μG B ∂μG < ⊤ := by
          have hrew_c : (fun y : G ↦ (ENNReal.ofReal ‖ψ‖ * ‖K y‖ₑ) * μG B) =
              fun y : G ↦ ‖K y‖ₑ * (ENNReal.ofReal ‖ψ‖ * μG B) := by
            ext y; ring
          rw [hrew_c, lintegral_mul_const' _ _
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (homBall_measure_ne_top (1 : G) hε))]
          exact ENNReal.mul_lt_top hK.2 (lt_top_iff_ne_top.mpr
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (homBall_measure_ne_top (1 : G) hε)))
        exact (lintegral_mono hstep).trans_lt hconst_int
      have htot0 : ∫ x : G, (φ x : ℂ) *
          (∫ y : G, K y * B.indicator (fun _ ↦ (1 : ℂ)) (x * y⁻¹) ∂μG) ∂μG = 0 := by
        have hae_mul : (fun x : G ↦ (φ x : ℂ) *
            (∫ y : G, K y * B.indicator (fun _ ↦ (1 : ℂ)) (x * y⁻¹) ∂μG)) =ᵐ[μG] fun _ ↦ 0 :=
          hae0.mono fun x hx ↦ by
            have hx' : (∫ y : G, K y * B.indicator (fun _ ↦ (1 : ℂ)) (x * y⁻¹) ∂μG) = 0 := hx
            change (φ x : ℂ) * (∫ y : G, K y * B.indicator (fun _ ↦ (1 : ℂ)) (x * y⁻¹) ∂μG) = 0
            rw [hx', mul_zero]
        rw [integral_congr_ae hae_mul, integral_zero]
      have hrew_x : ∀ x : G, (φ x : ℂ) *
          (∫ y : G, K y * B.indicator (fun _ ↦ (1 : ℂ)) (x * y⁻¹) ∂μG) =
          ∫ y : G, (φ x : ℂ) * (K y * B.indicator (fun _ ↦ (1 : ℂ)) (x * y⁻¹)) ∂μG :=
        fun x ↦ (integral_const_mul _ _).symm
      simp_rw [hrew_x] at htot0
      rw [integral_integral_swap hprod_int] at htot0
      have hswap_y : ∀ y : G, (∫ x : G, (φ x : ℂ) *
          (K y * B.indicator (fun _ ↦ (1 : ℂ)) (x * y⁻¹)) ∂μG) =
          K y * ∫ u in B, (φ (u * y) : ℂ) ∂μG := by
        intro y
        have hmul_comm : ∀ x : G, (φ x : ℂ) *
            (K y * B.indicator (fun _ ↦ (1 : ℂ)) (x * y⁻¹)) =
            K y * (B.indicator (fun _ ↦ (1 : ℂ)) (x * y⁻¹) * (φ x : ℂ)) := fun x ↦ by ring
        simp_rw [hmul_comm]
        rw [integral_const_mul]
        congr 1
        rw [← integral_mul_right_eq_self
          (fun x : G ↦ B.indicator (fun _ ↦ (1 : ℂ)) (x * y⁻¹) * (φ x : ℂ)) y]
        have hsimp : (fun u : G ↦ B.indicator (fun _ ↦ (1 : ℂ)) (u * y * y⁻¹) * (φ (u * y) : ℂ)) =
            B.indicator (fun u : G ↦ (φ (u * y) : ℂ)) := by
          ext u
          rw [mul_inv_cancel_right]
          by_cases hu : u ∈ B <;> simp [hu]
        rw [hsimp, integral_indicator hB]
      simp_rw [hswap_y] at htot0
      have hmul := congr_arg (fun z : ℂ ↦ z * (((μG B).toReal : ℝ) : ℂ)⁻¹) htot0
      rw [zero_mul, ← integral_mul_const] at hmul
      rw [← hmul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      change K y * ((∫ u in B, (φ (u * y) : ℂ) ∂μG) / ((μG B).toReal : ℂ)) =
        (K y * ∫ u in B, (φ (u * y) : ℂ) ∂μG) * (((μG B).toReal : ℂ))⁻¹
      rw [div_eq_mul_inv, mul_assoc]
    have havg_meas : ∀ n : ℕ, AEStronglyMeasurable
        (fun y : G ↦ (∫ u in HomogeneousGroup.homBall (1 : G) (((n : ℝ) + 1)⁻¹),
          (φ (u * y) : ℂ) ∂μG) /
          ((μG (HomogeneousGroup.homBall (1 : G) (((n : ℝ) + 1)⁻¹))).toReal : ℂ)) μG := by
      intro n
      let ε : ℝ := ((n : ℝ) + 1)⁻¹
      let B := HomogeneousGroup.homBall (1 : G) ε
      have hB : MeasurableSet B := (HomogeneousGroup.isOpen_homBall (1 : G) ε).measurableSet
      have hprod_sm : StronglyMeasurable (fun q : G × G ↦
          B.indicator (fun u : G ↦ (φ (u * q.1) : ℂ)) q.2) := by
        have heq_q : (fun q : G × G ↦ B.indicator (fun u : G ↦ (φ (u * q.1) : ℂ)) q.2) =
            ({q : G × G | q.2 ∈ B}).indicator
              (fun q : G × G ↦ (φ (q.2 * q.1) : ℂ)) := by
          ext q; by_cases hq : q.2 ∈ B <;> simp [hq]
        rw [heq_q]
        exact (Complex.continuous_ofReal.comp
          (hφ_cont.comp (continuous_snd.mul continuous_fst))).stronglyMeasurable.indicator
          (hB.preimage measurable_snd)
      have hint_sm : StronglyMeasurable (fun y : G ↦ ∫ u in B, (φ (u * y) : ℂ) ∂μG) := by
        have heq_int : (fun y : G ↦ ∫ u in B, (φ (u * y) : ℂ) ∂μG) =
            fun y : G ↦ ∫ u : G, B.indicator (fun u : G ↦ (φ (u * y) : ℂ)) u ∂μG := by
          ext y; exact (integral_indicator hB).symm
        rw [heq_int]
        exact hprod_sm.integral_prod_right'
      have hdiv_eq : (fun y : G ↦ (∫ u in B, (φ (u * y) : ℂ) ∂μG) / ((μG B).toReal : ℂ)) =
          fun y : G ↦ (∫ u in B, (φ (u * y) : ℂ) ∂μG) * (((μG B).toReal : ℂ))⁻¹ := by
        ext y; rw [div_eq_mul_inv]
      change AEStronglyMeasurable
        (fun y : G ↦ (∫ u in B, (φ (u * y) : ℂ) ∂μG) / ((μG B).toReal : ℂ)) μG
      rw [hdiv_eq]
      exact hint_sm.aestronglyMeasurable.mul_const _
    have hφ_intOn : ∀ (ε : ℝ) (hε : 0 < ε) (y : G),
        IntegrableOn (fun u : G ↦ (φ (u * y) : ℂ))
          (HomogeneousGroup.homBall (1 : G) ε) μG := by
      intro ε hε y
      exact IntegrableOn.of_bound
        (lt_top_iff_ne_top.mpr (homBall_measure_ne_top (1 : G) hε))
        ((Complex.continuous_ofReal.comp
          (hφ_cont.comp (continuous_id.mul continuous_const))).aestronglyMeasurable)
        ‖ψ‖ (.of_forall fun u ↦ hφ_bound (u * y))
    have hlim_zero : Tendsto (fun n : ℕ ↦
        let ε : ℝ := ((n : ℝ) + 1)⁻¹
        let B := HomogeneousGroup.homBall (1 : G) ε
        ∫ y : G, K y * ((∫ u in B, (φ (u * y) : ℂ) ∂μG) / ((μG B).toReal : ℂ)) ∂μG)
        atTop (𝓝 (∫ y : G, K y * (φ y : ℂ) ∂μG)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (F := fun n : ℕ ↦ fun y : G ↦
          let ε : ℝ := ((n : ℝ) + 1)⁻¹
          let B := HomogeneousGroup.homBall (1 : G) ε
          K y * ((∫ u in B, (φ (u * y) : ℂ) ∂μG) / ((μG B).toReal : ℂ)))
        (f := fun y : G ↦ K y * (φ y : ℂ))
        (fun y ↦ ‖K y‖ * ‖ψ‖)
        (fun n ↦ hK.1.mul (havg_meas n))
        (hK.norm.mul_const ‖ψ‖)
        (fun n ↦ .of_forall fun y ↦ ?_)
        (.of_forall fun y ↦ ?_)
      · let ε : ℝ := ((n : ℝ) + 1)⁻¹
        have hε : 0 < ε := by positivity
        let B := HomogeneousGroup.homBall (1 : G) ε
        have hB : MeasurableSet B := (HomogeneousGroup.isOpen_homBall (1 : G) ε).measurableSet
        have hposB : 0 < (μG B).toReal :=
          ENNReal.toReal_pos (homBall_measure_pos (1 : G) hε).ne'
            (homBall_measure_ne_top (1 : G) hε)
        rw [norm_mul, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hposB.le]
        have hint_le : ‖∫ u in B, (φ (u * y) : ℂ) ∂μG‖ ≤ ‖ψ‖ * (μG B).toReal := by
          calc ‖∫ u in B, (φ (u * y) : ℂ) ∂μG‖
            _ ≤ ∫ u in B, ‖(φ (u * y) : ℂ)‖ ∂μG := norm_integral_le_integral_norm _
            _ ≤ ∫ _ in B, ‖ψ‖ ∂μG :=
                setIntegral_mono_on (hφ_intOn ε hε y).norm
                  (integrableOn_const (hs := homBall_measure_ne_top (1 : G) hε)) hB
                  fun u _ ↦ hφ_bound (u * y)
            _ = ‖ψ‖ * (μG B).toReal := by
                rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hposB).mpr hint_le) (norm_nonneg _)
      · refine tendsto_const_nhds.mul ?_
        rw [Metric.tendsto_nhds]
        intro δ hδ
        have hcont_y : ContinuousAt (fun u : G ↦ (φ (u * y) : ℂ)) 1 :=
          (Complex.continuous_ofReal.comp
            (hφ_cont.comp (continuous_id.mul continuous_const))).continuousAt
        have hnhds : {u : G | dist (φ (u * y) : ℂ) (φ y : ℂ) < δ / 2} ∈ 𝓝 (1 : G) := by
          have h1 : (φ ((1 : G) * y) : ℂ) = (φ y : ℂ) := by rw [one_mul]
          rw [← h1]
          exact Metric.tendsto_nhds.mp hcont_y.tendsto (δ / 2) (half_pos hδ)
        obtain ⟨r₀, hr₀, hball_sub⟩ := HomogeneousGroup.exists_homBall_subset_nhds hnhds
        have hev : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)⁻¹ < r₀ :=
          tendsto_inv_add_one_zero.eventually (gt_mem_nhds hr₀)
        filter_upwards [hev] with n hn
        let ε : ℝ := ((n : ℝ) + 1)⁻¹
        have hε : 0 < ε := by positivity
        let B := HomogeneousGroup.homBall (1 : G) ε
        have hB : MeasurableSet B := (HomogeneousGroup.isOpen_homBall (1 : G) ε).measurableSet
        have hposB : 0 < (μG B).toReal :=
          ENNReal.toReal_pos (homBall_measure_pos (1 : G) hε).ne'
            (homBall_measure_ne_top (1 : G) hε)
        have hneB : (((μG B).toReal : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hposB.ne'
        have hdiff_eq : (∫ u in B, (φ (u * y) : ℂ) ∂μG) / ((μG B).toReal : ℂ) - (φ y : ℂ) =
            (∫ u in B, ((φ (u * y) : ℂ) - (φ y : ℂ)) ∂μG) / ((μG B).toReal : ℂ) := by
          have hsub_int := integral_sub (hφ_intOn ε hε y)
            (integrableOn_const (C := (φ y : ℂ)) (hs := homBall_measure_ne_top (1 : G) hε))
          change (∫ u in B, (φ (u * y) : ℂ) ∂μG) / ((μG B).toReal : ℂ) - (φ y : ℂ) =
            (∫ u in B, ((φ (u * y) : ℂ) - (φ y : ℂ)) ∂μG) / ((μG B).toReal : ℂ)
          rw [hsub_int, setIntegral_const, Measure.real, Complex.real_smul, sub_div,
            mul_div_cancel_left₀ _ hneB]
        rw [dist_eq_norm, hdiff_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hposB.le]
        have hint_diff : ‖∫ u in B, ((φ (u * y) : ℂ) - (φ y : ℂ)) ∂μG‖ ≤
            (δ / 2) * (μG B).toReal := by
          calc ‖∫ u in B, ((φ (u * y) : ℂ) - (φ y : ℂ)) ∂μG‖
            _ ≤ ∫ u in B, ‖(φ (u * y) : ℂ) - (φ y : ℂ)‖ ∂μG := norm_integral_le_integral_norm _
            _ ≤ ∫ _ in B, (δ / 2) ∂μG := by
                refine setIntegral_mono_on
                  ((hφ_intOn ε hε y).sub
                    (integrableOn_const (hs := homBall_measure_ne_top (1 : G) hε))).norm
                  (integrableOn_const (hs := homBall_measure_ne_top (1 : G) hε)) hB fun u hu ↦ ?_
                have hu' : u ∈ HomogeneousGroup.homBall (1 : G) r₀ := by
                  rw [HomogeneousGroup.mem_homBall_iff] at hu ⊢
                  exact hu.trans hn
                have hdist : dist (φ (u * y) : ℂ) (φ y : ℂ) < δ / 2 := hball_sub hu'
                rw [dist_eq_norm] at hdist
                exact hdist.le
            _ = (δ / 2) * (μG B).toReal := by
                rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
        exact ((div_le_iff₀ hposB).mpr hint_diff).trans_lt (half_lt_self hδ)
    have hK_pair : ∫ y : G, K y * (φ y : ℂ) ∂μG = 0 :=
      tendsto_nhds_unique (hlim_zero.congr fun n ↦ hpair_zero n) (tendsto_const_nhds (x := (0 : ℂ)))
    have hmap_int : ∫ u : Fin (HomogeneousGroup.dim G) → ℝ, ψ u • K (e.symm u) ∂volume =
        ∫ y : G, K y * (φ y : ℂ) ∂μG := by
      have hsm_u : AEStronglyMeasurable
          (fun u : Fin (HomogeneousGroup.dim G) → ℝ ↦ ψ u • K (e.symm u))
          (Measure.map e μG) := by
        rw [hmap_e]
        exact ψ.continuous.aestronglyMeasurable.smul hK'.1
      rw [← hmap_e, integral_map e.continuous.aemeasurable hsm_u]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [e.symm_apply_apply, Complex.real_smul, mul_comm, φ]
    rw [hmap_int, hK_pair]
  have hmp_e : MeasurePreserving e μG volume :=
    ⟨e.continuous.measurable, hmap_e⟩
  filter_upwards [hmp_e.quasiMeasurePreserving.ae hae_coord] with x hx
  change K x = 0
  have hx' : K (e.symm (e x)) = 0 := hx
  rwa [e.symm_apply_apply] at hx'

end HomogeneousConvolutionSingular

end Papers.arxiv_1201_1749.HomogeneousLocalization


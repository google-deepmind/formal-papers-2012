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

public import Papers.arxiv_1201_1749.InverseSynthesis
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Riemann-Sum Approximation and `envelopeApprox` Bridge for Synthesis `ℳ`

Continuation of Section 4 (`\label{sec:local-invar}`, lines 734–736) of Vladimir V. Kisil,
*Operator Covariant Transform and Local Principle* (`arXiv:1201.1749v1`): finite Riemann sums
of `t ^ (-Q) * (μG F_e)⁻¹`-normalized fiducial matrix elements, continuity and integrability of
the integrand, fixed-scale and joint `(t → 0⁺, mesh → 0)` Riemann-sum convergence to
`normalizedSynthesisSlice` (`ℳ`) and `(scalarMulOp Φ).mulLp`, and the bridge to
`SimonenkoLocal.envelopeApprox` (`\label{eq:envelope-approx}`).

## Main declarations

* `inner_envelopeApprox_eq_sum_fiducialAction`: `envelopeApprox` / `fiducialAction` identity.
* `normalizedRiemannSumSlice`, `normalizedRiemannSumSlice_def`,
  `normalizedRiemannSumSlice_eq_inner_sum`: Haar-weighted Riemann sum over `{u j}_{j ∈ s}`.
* `norm_sub_normalizedRiemannSumSlice_le`: cellwise discretization bound on compact `K`.
* `continuous_inner_fiducialAction_smul_one`: continuity of
  `g ↦ ⟨ψ, fiducialAction F_e hFe ⟨t, g⟩ (Φ g • 1) f⟩`.
* `exists_normalizedRiemannSumSlice_sub_integral_lt`,
  `exists_normalizedRiemannSumSlice_sub_normalizedSynthesisSlice_lt`: fixed-`t` Riemann-sum
  approximations on compact `K` (`x j ∈ u j`) and globally for `normalizedSynthesisSlice`.
* `exists_normalizedRiemannSumSlice_sub_mulLp_lt`, `normalizedSynthesisSlice_riemann_sum`:
  joint `(t → 0⁺, mesh → 0)` synthesis convergence and `envelopeApprox` bridge.

## Source correspondence & notes

* `localisation-covariant.tex` (`\label{sec:local-invar}`,
  lines 734–736): Riemann-sum realization of `ℳ` leading to `\label{eq:envelope-approx}`.
* See `Papers/arxiv-1201.1749/README.md` (`## Formalization Notes`) for the
  `t ^ (-homDim G) * (μG F_e)⁻¹` normalization factor needed for Riemann sums and synthesis `ℳ` to
  recover `1` and `(scalarMulOp Φ).mulLp`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise Topology InnerProductSpace

namespace Papers.arxiv_1201_1749.HomogeneousLocalization

open CovariantTransform SimonenkoLocal

section RiemannSynthesis

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

local notation "μG" => HomogeneousGroup.haarMeasure G

/-- Unweighted matrix-element bridge to `SimonenkoLocal.envelopeApprox`
(`\label{eq:envelope-approx}`, lines 734–736). -/
theorem inner_envelopeApprox_eq_sum_fiducialAction {ι : Type*} (s : Finset ι)
    (F_e : Set G) (hFe : MeasurableSet F_e)
    (A_field : HomogeneousSemidirect G → (Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG))
    (t : PosReal) (g : ι → G) (f ψ : Lp ℂ 2 μG) :
    inner ℂ ψ
      (envelopeApprox (fun j ↦ (⟨t, g j⟩ : HomogeneousSemidirect G) • F_e)
        (fun j ↦ HomogeneousSemidirect.measurableSet_smul_set ⟨t, g j⟩ hFe)
        (fun x ↦ A_field ⟨t, x⟩) g s f) =
    ∑ j ∈ s, inner ℂ ψ (fiducialAction F_e hFe ⟨t, g j⟩ (A_field ⟨t, g j⟩) f) := by
  rw [envelopeApprox_def, sum_apply, inner_sum]; rfl

/-- Normalized Haar-weighted Riemann sum approximating `normalizedSynthesisSlice` over
a finite measurable partition `{u j}_{j ∈ s}` with sample points `x : ι → G`. -/
noncomputable def normalizedRiemannSumSlice {ι : Type*} (s : Finset ι)
    (u : ι → Set G) (x : ι → G) (F_e : Set G) (hFe : MeasurableSet F_e)
    (A_field : HomogeneousSemidirect G → (Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG))
    (t : PosReal) (f ψ : Lp ℂ 2 μG) : ℂ :=
  ((t.val ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹ : ℝ) : ℂ) *
    ∑ j ∈ s, ((μG (u j)).toReal : ℂ) *
      inner ℂ ψ (fiducialAction F_e hFe ⟨t, x j⟩ (A_field ⟨t, x j⟩) f)

/-- Definitional unfolding of `normalizedRiemannSumSlice`. -/
theorem normalizedRiemannSumSlice_def {ι : Type*} (s : Finset ι)
    (u : ι → Set G) (x : ι → G) (F_e : Set G) (hFe : MeasurableSet F_e)
    (A_field : HomogeneousSemidirect G → (Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG))
    (t : PosReal) (f ψ : Lp ℂ 2 μG) :
    normalizedRiemannSumSlice s u x F_e hFe A_field t f ψ =
      ((t.val ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹ : ℝ) : ℂ) *
        ∑ j ∈ s, ((μG (u j)).toReal : ℂ) *
          inner ℂ ψ (fiducialAction F_e hFe ⟨t, x j⟩ (A_field ⟨t, x j⟩) f) := rfl

/-- Every `normalizedRiemannSumSlice` equals `⟨ψ, ∑ j ∈ s, c_{t, j} • fiducialAction ...⟩`. -/
theorem normalizedRiemannSumSlice_eq_inner_sum {ι : Type*} (s : Finset ι)
    (u : ι → Set G) (x : ι → G) (F_e : Set G) (hFe : MeasurableSet F_e)
    (A_field : HomogeneousSemidirect G → (Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG))
    (t : PosReal) (f ψ : Lp ℂ 2 μG) :
    normalizedRiemannSumSlice s u x F_e hFe A_field t f ψ =
      inner ℂ ψ (∑ j ∈ s,
        (((t.val ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹ *
          (μG (u j)).toReal : ℝ) : ℂ)) •
          fiducialAction F_e hFe ⟨t, x j⟩ (A_field ⟨t, x j⟩) f) := by
  rw [inner_sum, normalizedRiemannSumSlice, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right]; push_cast; ring

private lemma inner_fiducialAction_smul_one_eq (F_e : Set G) (hFe : MeasurableSet F_e)
    (t : PosReal) (g : G) (c : ℂ) (f ψ : Lp ℂ 2 μG) :
    inner ℂ ψ (fiducialAction F_e hFe ⟨t, g⟩
        (c • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f) =
      c * ∫ x : G, ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) x *
        (f x * star (ψ x)) ∂μG := by
  have hact : fiducialAction F_e hFe ⟨t, g⟩ (c • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f =
      c • indicatorProjLp μG 2 ℂ ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e)
        (HomogeneousSemidirect.measurableSet_smul_set ⟨t, g⟩ hFe) f := by
    simp only [fiducialAction_def, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, map_smul]
    congr 1; exact congrFun (congrArg DFunLike.coe (indicatorProjLp_comp_self
      (HomogeneousSemidirect.measurableSet_smul_set ⟨t, g⟩ hFe))) f
  rw [hact, inner_smul_right, L2.inner_def]; congr 1; refine integral_congr_ae ?_
  filter_upwards [coeFn_indicatorProjLp (𝕜 := ℂ)
    (HomogeneousSemidirect.measurableSet_smul_set ⟨t, g⟩ hFe) f] with x hx
  rw [hx, RCLike.inner_apply, starRingEnd_apply]
  by_cases hxg : x ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e <;> simp [hxg]

private lemma integrable_inner_fiducialAction_smul_one (Φ : G →ᵇ ℂ)
    (F_e : Set G) (hFe : MeasurableSet F_e) (hFe_fin : μG F_e ≠ ⊤)
    (t : PosReal) (f ψ : Lp ℂ 2 μG) :
    Integrable (fun g : G ↦ inner ℂ ψ (fiducialAction F_e hFe ⟨t, g⟩
      (Φ g • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f)) μG := by
  have : SecondCountableTopology G := HomogeneousGroup.secondCountableTopology G
  let D : Set G := HomogeneousGroup.dilation t.val '' F_e
  have hD : MeasurableSet D :=
    (HomogeneousGroup.dilationHomeomorph t.val t.pos).toMeasurableEquiv.measurableSet_image.mpr
      hFe
  have hD_fin : μG D ≠ ⊤ := by
    rw [HomogeneousGroup.haarMeasure_image_dilation t.pos F_e]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFe_fin
  have hinner_int : Integrable (fun z : G ↦ f z * star (ψ z)) μG := by
    refine (L2.integrable_inner (𝕜 := ℂ) ψ f).congr ?_
    filter_upwards with z; rw [RCLike.inner_apply, starRingEnd_apply]
  rw [show (fun g : G ↦ inner ℂ ψ (fiducialAction F_e hFe ⟨t, g⟩
        (Φ g • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f)) =
      fun g : G ↦ Φ g * ∫ z : G,
        ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) z *
          (f z * star (ψ z)) ∂μG from
    funext fun g ↦ inner_fiducialAction_smul_one_eq F_e hFe t g (Φ g) f ψ]
  let S : Set (G × G) := {q : G × G | q.2 ∈ (⟨t, q.1⟩ : HomogeneousSemidirect G) • F_e}
  have hS : MeasurableSet S := by
    have heq : S = (fun q : G × G ↦ HomogeneousGroup.dilation t.val⁻¹ (q.1⁻¹ * q.2)) ⁻¹' F_e := by
      ext q; simp [S, Set.mem_smul_set_iff_inv_smul_mem, HomogeneousSemidirect.inv_smul_eq]
    have hdil :=
      (HomogeneousGroup.dilationHomeomorph (G := G) t.val⁻¹ (inv_pos.mpr t.pos)).continuous
    rw [heq]; exact (hdil.comp (continuous_fst.inv.mul continuous_snd)).measurable hFe
  have hsm_prod : AEStronglyMeasurable
      (fun q : G × G ↦ S.indicator (fun _ ↦ (1 : ℂ)) q * (f q.2 * star (ψ q.2)))
      (Measure.prod μG μG) :=
    (AEStronglyMeasurable.indicator aestronglyMeasurable_const hS).mul
      (hinner_int.aestronglyMeasurable.comp_snd (μ := μG))
  refine ⟨Φ.continuous.aestronglyMeasurable.mul <|
      (AEStronglyMeasurable.integral_prod_right' (μ := μG) (ν := μG) hsm_prod).congr
        (.of_forall fun g ↦ integral_congr_ae (.of_forall fun z ↦ by
          by_cases hzg : z ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e <;> simp [S, hzg])), ?_⟩
  rw [HasFiniteIntegral]
  have hmem_iff : ∀ g z : G,
      z ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e ↔ g ∈ (fun x : G ↦ x⁻¹ * z) ⁻¹' D := by
    intro g z; rw [Set.mem_smul_set_iff_inv_smul_mem, HomogeneousSemidirect.inv_smul_eq]
    exact ⟨fun hz ↦ ⟨_, hz, HomogeneousGroup.dilation_dilation_inv t.pos _⟩,
      fun ⟨u, hu, heq⟩ ↦ by
        change HomogeneousGroup.dilation t.val u = g⁻¹ * z at heq
        rwa [← heq, HomogeneousGroup.dilation_inv_dilation t.pos]⟩
  have hpt : ∀ g : G,
      ‖Φ g * ∫ z : G, ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) z *
        (f z * star (ψ z)) ∂μG‖ₑ ≤ ENNReal.ofReal ‖Φ‖ *
        ∫⁻ z : G, ‖S.indicator (fun _ ↦ (1 : ℂ)) (g, z) * (f z * star (ψ z))‖ₑ ∂μG := fun g ↦ by
    rw [eNorm_mul]
    refine mul_le_mul' (ofReal_norm (Φ g) ▸ ENNReal.ofReal_le_ofReal (Φ.norm_coe_le_norm g)) ?_
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z ↦ ?_)
    by_cases hzg : z ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e <;> simp [S, hzg]
  have htonelli : (∫⁻ g : G, ∫⁻ z : G,
        ‖S.indicator (fun _ ↦ (1 : ℂ)) (g, z) * (f z * star (ψ z))‖ₑ ∂μG ∂μG) =
      μG D * ∫⁻ z : G, ‖f z * star (ψ z)‖ₑ ∂μG := by
    rw [← lintegral_prod _ hsm_prod.aemeasurable.eNorm,
      lintegral_prod_symm _ hsm_prod.aemeasurable.eNorm]
    have hinner_g : ∀ z : G,
        (∫⁻ g : G, ‖S.indicator (fun _ ↦ (1 : ℂ)) (g, z) * (f z * star (ψ z))‖ₑ ∂μG) =
          μG D * ‖f z * star (ψ z)‖ₑ := fun z ↦ by
      have hpre_meas : MeasurableSet ((fun x : G ↦ x⁻¹ * z) ⁻¹' D) :=
        (continuous_inv.mul continuous_const).measurable hD
      have hμ_eq : μG ((fun x : G ↦ x⁻¹ * z) ⁻¹' D) = μG D :=
        ((measurePreserving_mul_right μG z).comp
          (Measure.measurePreserving_inv μG)).measure_preimage hD.nullMeasurableSet
      calc (∫⁻ g : G, ‖S.indicator (fun _ ↦ (1 : ℂ)) (g, z) * (f z * star (ψ z))‖ₑ ∂μG)
        _ = ∫⁻ g : G, ((fun x : G ↦ x⁻¹ * z) ⁻¹' D).indicator
              (fun _ ↦ ‖f z * star (ψ z)‖ₑ) g ∂μG := lintegral_congr fun g ↦ by
            by_cases hg : g ∈ (fun x : G ↦ x⁻¹ * z) ⁻¹' D
            · simp [S, hg, (hmem_iff g z).mpr hg]
            · have hzg := mt (hmem_iff g z).mp hg; simp [S, hg, hzg]
        _ = ‖f z * star (ψ z)‖ₑ * μG ((fun x : G ↦ x⁻¹ * z) ⁻¹' D) :=
            lintegral_indicator_const (μ := μG) hpre_meas ‖f z * star (ψ z)‖ₑ
        _ = μG D * ‖f z * star (ψ z)‖ₑ := by rw [hμ_eq, mul_comm]
    simp_rw [hinner_g]; exact lintegral_const_mul' _ _ hD_fin
  exact ((lintegral_mono hpt).trans_eq (by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, htonelli])).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hD_fin) hinner_int.2))

/-- Exact Riemann-sum cellwise discretization bound for `normalizedSynthesisSlice` (`ℳ`). -/
theorem norm_sub_normalizedRiemannSumSlice_le (Φ : G →ᵇ ℂ) (K : Set G) (hK : IsCompact K)
    {ι : Type*} (s : Finset ι) (u : ι → Set G) (hu : ∀ j, MeasurableSet (u j))
    (x : ι → G) (hdisj : (s : Set ι).Pairwise (Disjoint on u)) (hcov : (⋃ j ∈ s, u j) = K)
    (F_e : Set G) (hFe : MeasurableSet F_e) (hFe_pos : 0 < μG F_e) (hFe_fin : μG F_e ≠ ⊤)
    (t : PosReal) (f ψ : Lp ℂ 2 μG) :
    ‖((t.val ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹ : ℝ) : ℂ) *
        (∫ g in K, inner ℂ ψ (fiducialAction F_e hFe ⟨t, g⟩
          (Φ g • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f) ∂μG) -
      normalizedRiemannSumSlice s u x F_e hFe
        (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ‖ ≤
      (t.val ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹) *
        ∑ j ∈ s, ∫ g in u j,
          ‖inner ℂ ψ (fiducialAction F_e hFe ⟨t, g⟩
              (Φ g • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f) -
            inner ℂ ψ (fiducialAction F_e hFe ⟨t, x j⟩
              (Φ (x j) • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f)‖ ∂μG := by
  classical
  let φ : G → ℂ := fun g ↦
    inner ℂ ψ (fiducialAction F_e hFe ⟨t, g⟩ (Φ g • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f)
  have hu_fin : ∀ j ∈ s, μG (u j) < ⊤ := fun j hj ↦
    (measure_mono (hcov ▸ Set.subset_biUnion_of_mem hj)).trans_lt hK.measure_lt_top
  have hφ_intOn : IntegrableOn φ K μG :=
    (integrable_inner_fiducialAction_smul_one Φ F_e hFe hFe_fin t f ψ).integrableOn
  have hK_split : (∫ g in K, φ g ∂μG) = ∑ j ∈ s, ∫ g in u j, φ g ∂μG := by
    rw [← hcov]; exact integral_biUnion_finset s (fun j _ ↦ hu j) hdisj
      (fun j hj ↦ hφ_intOn.mono_set (hcov ▸ Set.subset_biUnion_of_mem hj))
  have hsub_sum : (∫ g in K, φ g ∂μG) - ∑ j ∈ s, ((μG (u j)).toReal : ℂ) * φ (x j) =
      ∑ j ∈ s, ∫ g in u j, (φ g - φ (x j)) ∂μG := by
    rw [hK_split, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hconst : ∫ _ in u j, φ (x j) ∂μG = ((μG (u j)).toReal : ℂ) * φ (x j) := by
      rw [setIntegral_const, Complex.real_smul, Measure.real]
    rw [← hconst]; exact (integral_sub (hφ_intOn.mono_set (hcov ▸ Set.subset_biUnion_of_mem hj))
      (integrableOn_const (hs := (hu_fin j hj).ne))).symm
  dsimp only [normalizedRiemannSumSlice]
  change ‖_ * (∫ g in K, φ g ∂μG) - _ * ∑ j ∈ s, ((μG (u j)).toReal : ℂ) * φ (x j)‖ ≤ _
  rw [← mul_sub, hsub_sum, norm_mul, Complex.norm_real]
  have hpref_nonneg : 0 ≤ t.val ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg t.pos.le _)
      (inv_nonneg.mpr (ENNReal.toReal_pos hFe_pos.ne' hFe_fin).le)
  rw [Real.norm_of_nonneg hpref_nonneg]
  exact mul_le_mul_of_nonneg_left
    ((norm_sum_le s _).trans (Finset.sum_le_sum fun j _ ↦ norm_integral_le_integral_norm _))
    hpref_nonneg

/-- Continuity of `g ↦ ⟨ψ, fiducialAction F_e hFe ⟨t, g⟩ (Φ g • 1) f⟩` on `G` for any
finite-measure measurable `F_e`, `Φ : G →ᵇ ℂ`, `t : PosReal`, and `f, ψ ∈ L²(μG)`. -/
theorem continuous_inner_fiducialAction_smul_one (Φ : G →ᵇ ℂ)
    (F_e : Set G) (hFe : MeasurableSet F_e) (hFe_fin : μG F_e ≠ ⊤)
    (t : PosReal) (f ψ : Lp ℂ 2 μG) :
    Continuous (fun g : G ↦ inner ℂ ψ (fiducialAction F_e hFe ⟨t, g⟩
      (Φ g • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f)) := by
  have : LocallyCompactSpace G := HomogeneousGroup.locallyCompactSpace G
  have : SecondCountableTopology G := HomogeneousGroup.secondCountableTopology G
  have : T2Space G := HomogeneousGroup.t2Space G
  let D : Set G := HomogeneousGroup.dilation t.val '' F_e
  have hD : MeasurableSet D :=
    (HomogeneousGroup.dilationHomeomorph t.val t.pos).toMeasurableEquiv.measurableSet_image.mpr
      hFe
  have hD_fin : μG D ≠ ⊤ := by
    rw [HomogeneousGroup.haarMeasure_image_dilation t.pos F_e]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFe_fin
  let h : G → ℂ := fun z ↦ f z * star (ψ z)
  have hh_int : Integrable h μG := by
    refine (L2.integrable_inner (𝕜 := ℂ) ψ f).congr ?_
    filter_upwards with z; rw [RCLike.inner_apply, starRingEnd_apply]
  let I : G → ℂ := fun g ↦ ∫ u in D, h (g * u) ∂μG
  have hφ_eq : (fun g : G ↦ inner ℂ ψ (fiducialAction F_e hFe ⟨t, g⟩
        (Φ g • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f)) = fun g ↦ Φ g * I g := by
    ext g; rw [inner_fiducialAction_smul_one_eq]; congr 1
    have hmp := measurePreserving_mul_left μG g
    have hme := (Homeomorph.mulLeft g).measurableEmbedding
    have hind : (fun u : G ↦
        ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) (g * u) *
          h (g * u)) = fun u : G ↦ D.indicator (fun _ ↦ (1 : ℂ)) u * h (g * u) := by
      ext u
      have hmem : g * u ∈ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e ↔ u ∈ D := by
        rw [Set.mem_smul_set_iff_inv_smul_mem, HomogeneousSemidirect.inv_smul_eq,
          inv_mul_cancel_left]
        exact ⟨fun hu ↦ ⟨_, hu, HomogeneousGroup.dilation_dilation_inv t.pos u⟩,
          fun ⟨v, hv, heq⟩ ↦ by
            change HomogeneousGroup.dilation t.val v = u at heq
            rwa [← heq, HomogeneousGroup.dilation_inv_dilation t.pos]⟩
      by_cases hu : u ∈ D
      · simp [hu, hmem.mpr hu]
      · have hgu : g * u ∉ (⟨t, g⟩ : HomogeneousSemidirect G) • F_e := fun hx ↦ hu (hmem.mp hx)
        simp [hu, hgu]
    rw [← hmp.integral_comp hme (fun z ↦
      ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e).indicator (fun _ ↦ (1 : ℂ)) z * h z), hind]
    dsimp only [I]; rw [← integral_indicator hD]
    exact integral_congr_ae (.of_forall fun u ↦ by by_cases hu : u ∈ D <;> simp [hu])
  rw [hφ_eq]; refine Φ.continuous.mul (continuous_iff_continuousAt.mpr fun g₀ ↦ ?_)
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨h₀, hh₀_le, hh₀_int⟩ :=
    hh_int.exists_boundedContinuous_integral_sub_le (ε := ε / 4) (by positivity)
  let I₀ : G → ℂ := fun g ↦ ∫ u in D, h₀ (g * u) ∂μG
  have hI₀_cont : Continuous I₀ := MeasureTheory.continuous_of_dominated (bound := fun _ ↦ ‖h₀‖)
    (fun g ↦
      (h₀.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.restrict)
    (fun g ↦ .of_forall fun u ↦ h₀.norm_coe_le_norm (g * u)) (integrableOn_const (hs := hD_fin))
    (.of_forall fun u ↦ h₀.continuous.comp (continuous_id.mul continuous_const))
  have hnear : ∀ᶠ g in 𝓝 g₀, dist (I₀ g) (I₀ g₀) < ε / 3 :=
    Metric.tendsto_nhds.mp (hI₀_cont.continuousAt (x := g₀)) (ε / 3) (by positivity)
  have hI_diff : ∀ g : G, dist (I g) (I₀ g) ≤ ε / 4 := fun g ↦ by
    have hmp := measurePreserving_mul_left μG g
    have hme := (Homeomorph.mulLeft g).measurableEmbedding
    have hg_int := (hmp.integrable_comp_emb hme).mpr hh_int
    have hg₀_int := (hmp.integrable_comp_emb hme).mpr hh₀_int
    rw [dist_eq_norm]
    calc ‖I g - I₀ g‖
      _ = ‖∫ u in D, (h (g * u) - h₀ (g * u)) ∂μG‖ := by
          dsimp only [I, I₀]
          rw [← integral_sub (f := fun u ↦ h (g * u)) (g := fun u ↦ h₀ (g * u))
            hg_int.integrableOn hg₀_int.integrableOn]
      _ ≤ ∫ u in D, ‖h (g * u) - h₀ (g * u)‖ ∂μG := norm_integral_le_integral_norm _
      _ ≤ ∫ u : G, ‖h (g * u) - h₀ (g * u)‖ ∂μG :=
          setIntegral_le_integral (hg_int.sub hg₀_int).norm (.of_forall fun _ ↦ norm_nonneg _)
      _ = ∫ z : G, ‖h z - h₀ z‖ ∂μG := hmp.integral_comp hme (fun z ↦ ‖h z - h₀ z‖)
      _ ≤ ε / 4 := hh₀_le
  filter_upwards [hnear] with g hg
  have h0 := dist_comm (I g₀) (I₀ g₀) ▸ hI_diff g₀
  linarith [dist_triangle4 (I g) (I₀ g) (I₀ g₀) (I g₀), hI_diff g]

/-- Fixed-`t` Riemann-sum approximation on any compact set `K ⊆ G` with nonempty cells
`x j ∈ u j`. -/
theorem exists_normalizedRiemannSumSlice_sub_integral_lt (Φ : G →ᵇ ℂ) (K : Set G)
    (hK : IsCompact K) (F_e : Set G) (hFe : MeasurableSet F_e)
    (hFe_pos : 0 < μG F_e) (hFe_fin : μG F_e ≠ ⊤)
    (t : PosReal) (f ψ : Lp ℂ 2 μG) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (u : Fin n → Set G) (_ : ∀ j, MeasurableSet (u j)) (x : Fin n → G),
      (Set.univ : Set (Fin n)).Pairwise (Disjoint on u) ∧
      (⋃ j : Fin n, u j) = K ∧ (∀ j : Fin n, x j ∈ u j) ∧
      ‖((t.val ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹ : ℝ) : ℂ) *
          (∫ g in K, inner ℂ ψ (fiducialAction F_e hFe ⟨t, g⟩
            (Φ g • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f) ∂μG) -
        normalizedRiemannSumSlice Finset.univ u x F_e hFe
          (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ‖ ≤ ε := by
  classical
  have : T2Space G := HomogeneousGroup.t2Space G
  let φ : G → ℂ := fun g ↦
    inner ℂ ψ (fiducialAction F_e hFe ⟨t, g⟩ (Φ g • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f)
  have hφ_cont := continuous_inner_fiducialAction_smul_one Φ F_e hFe hFe_fin t f ψ
  let c_t : ℝ := t.val ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹
  have hc_pos : 0 < c_t := mul_pos (Real.rpow_pos_of_pos t.pos _)
    (inv_pos.mpr (ENNReal.toReal_pos hFe_pos.ne' hFe_fin))
  let δ : ℝ := ε / (c_t * ((μG K).toReal + 1))
  have hδ : 0 < δ := div_pos hε (mul_pos hc_pos (by positivity))
  let W : G → Set G := fun z ↦ φ ⁻¹' Metric.ball (φ z) (δ / 2)
  have hW_open : ∀ z : G, IsOpen (W z) := fun z ↦ Metric.isOpen_ball.preimage hφ_cont
  obtain ⟨s₀, hs₀_cov⟩ := hK.elim_finite_subcover W hW_open fun z _ ↦
    Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (half_pos hδ)⟩
  let e : Fin s₀.card ≃ s₀ := (Finset.equivFin s₀).symm
  let B : Fin s₀.card → Set G := fun j ↦ K ∩ W (e j).1
  let v : Fin s₀.card → Set G := fun j ↦ B j \ ⋃ k < j, B k
  have hv_meas : ∀ j, MeasurableSet (v j) := fun j ↦
    (hK.isClosed.measurableSet.inter (hW_open _).measurableSet).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦
        hK.isClosed.measurableSet.inter (hW_open _).measurableSet)
  have hv_disj : (Set.univ : Set (Fin s₀.card)).Pairwise (Disjoint on v) := by
    intro j _ k _ hjk; rcases lt_or_gt_of_ne hjk with hlt | hlt
    · exact Set.disjoint_left.mpr fun z hzj hzk ↦ hzk.2 (Set.mem_iUnion₂.mpr ⟨j, hlt, hzj.1⟩)
    · exact Set.disjoint_left.mpr fun z hzj hzk ↦ hzj.2 (Set.mem_iUnion₂.mpr ⟨k, hlt, hzk.1⟩)
  have hv_union : (⋃ j : Fin s₀.card, v j) = K := by
    ext z; constructor
    · rintro ⟨_, ⟨j, rfl⟩, hz⟩; exact hz.1.1
    · intro hzK; obtain ⟨c, hcs₀, hzc⟩ := Set.mem_iUnion₂.mp (hs₀_cov hzK)
      have hex : ∃ (m : ℕ) (hm : m < s₀.card), z ∈ B ⟨m, hm⟩ :=
        ⟨(e.symm ⟨c, hcs₀⟩).1, (e.symm ⟨c, hcs₀⟩).2, hzK, by simpa [B] using hzc⟩
      refine Set.mem_iUnion.mpr ⟨⟨Nat.find hex, (Nat.find_spec hex).1⟩, (Nat.find_spec hex).2, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      exact fun k hk hzk ↦ Nat.find_min hex hk ⟨k.2, hzk⟩
  let T : Finset (Fin s₀.card) := Finset.univ.filter fun j ↦ (v j).Nonempty
  let σ : Fin T.card ≃ T := (Finset.equivFin T).symm
  let u : Fin T.card → Set G := fun j ↦ v (σ j).1
  have hu : ∀ j, MeasurableSet (u j) := fun j ↦ hv_meas (σ j).1
  have hdisj : (Set.univ : Set (Fin T.card)).Pairwise (Disjoint on u) := fun j _ k _ hjk ↦
    hv_disj (Set.mem_univ _) (Set.mem_univ _) (fun h ↦ hjk (σ.injective (Subtype.ext h)))
  have hunion : (⋃ j : Fin T.card, u j) = K := by
    ext z; constructor
    · rintro ⟨_, ⟨j, rfl⟩, hz⟩; exact hv_union ▸ Set.mem_iUnion.mpr ⟨(σ j).1, hz⟩
    · intro hzK; obtain ⟨k, hzk⟩ := Set.mem_iUnion.mp (hv_union ▸ hzK)
      exact Set.mem_iUnion.mpr
        ⟨σ.symm ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨z, hzk⟩⟩⟩, by simpa [u] using hzk⟩
  have hu_ne : ∀ j : Fin T.card, (u j).Nonempty := fun j ↦ (Finset.mem_filter.mp (σ j).2).2
  let x : Fin T.card → G := fun j ↦ (hu_ne j).some
  have hx_mem : ∀ j : Fin T.card, x j ∈ u j := fun j ↦ (hu_ne j).some_mem
  have hosc : ∀ j : Fin T.card, ∀ g ∈ u j, ‖φ g - φ (x j)‖ ≤ δ := fun j g hg ↦ by
    have htri := norm_sub_le_norm_sub_add_norm_sub (φ g) (φ (e (σ j).1).1) (φ (x j))
    rw [norm_sub_rev (φ (e (σ j).1).1) (φ (x j))] at htri
    linarith [mem_ball_iff_norm.mp hg.1.2, mem_ball_iff_norm.mp (hx_mem j).1.2]
  have hdisj' :
      ((Finset.univ : Finset (Fin T.card)) : Set (Fin T.card)).Pairwise (Disjoint on u) := by
    simpa using hdisj
  have hcov' : (⋃ j ∈ (Finset.univ : Finset (Fin T.card)), u j) = K := by simpa using hunion
  refine ⟨T.card, u, hu, x, hdisj, hunion, hx_mem, ?_⟩
  have hu_fin : ∀ j : Fin T.card, μG (u j) ≠ ⊤ := fun j ↦
    ((measure_mono (hcov' ▸ Set.subset_biUnion_of_mem (Finset.mem_univ j))).trans_lt
      hK.measure_lt_top).ne
  have hcell : ∀ j : Fin T.card, ∫ g in u j, ‖φ g - φ (x j)‖ ∂μG ≤ δ * (μG (u j)).toReal :=
    fun j ↦ (setIntegral_mono_on (((integrable_inner_fiducialAction_smul_one Φ F_e hFe hFe_fin
      t f ψ).integrableOn.sub (integrableOn_const (hs := hu_fin j))).norm)
      (integrableOn_const (hs := hu_fin j)) (hu j) (hosc j)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real])
  have hsum_vol : ∑ j : Fin T.card, (μG (u j)).toReal = (μG K).toReal := by
    rw [← ENNReal.toReal_sum (fun j _ ↦ hu_fin j),
      ← measure_biUnion_finset hdisj' (fun j _ ↦ hu j), hcov']
  calc ‖((t.val ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹ : ℝ) : ℂ) *
          (∫ g in K, φ g ∂μG) - normalizedRiemannSumSlice Finset.univ u x F_e hFe
            (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ‖
    _ ≤ c_t * ∑ j : Fin T.card, ∫ g in u j, ‖φ g - φ (x j)‖ ∂μG :=
        norm_sub_normalizedRiemannSumSlice_le Φ K hK Finset.univ u hu x hdisj' hcov'
          F_e hFe hFe_pos hFe_fin t f ψ
    _ ≤ c_t * ∑ j : Fin T.card, δ * (μG (u j)).toReal :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hcell j) hc_pos.le
    _ = ε * ((μG K).toReal / ((μG K).toReal + 1)) := by
        rw [← Finset.mul_sum, hsum_vol]; dsimp only [δ]; field_simp [hc_pos.ne']
    _ ≤ ε := (mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr
        (by linarith [ENNReal.toReal_nonneg (a := μG K)])) hε.le).trans_eq (mul_one ε)

/-- Global fixed-`t` Riemann-sum approximation of `normalizedSynthesisSlice`. -/
theorem exists_normalizedRiemannSumSlice_sub_normalizedSynthesisSlice_lt (Φ : G →ᵇ ℂ)
    (F_e : Set G) (hFe : MeasurableSet F_e) (hFe_pos : 0 < μG F_e) (hFe_fin : μG F_e ≠ ⊤)
    (t : PosReal) (f ψ : Lp ℂ 2 μG) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Set G) (_ : IsCompact K) (n : ℕ) (u : Fin n → Set G)
      (_ : ∀ j, MeasurableSet (u j)) (x : Fin n → G),
      (Set.univ : Set (Fin n)).Pairwise (Disjoint on u) ∧
      (⋃ j : Fin n, u j) = K ∧ (∀ j : Fin n, x j ∈ u j) ∧
      ‖normalizedSynthesisSlice F_e hFe
          (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ -
        normalizedRiemannSumSlice Finset.univ u x F_e hFe
          (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ‖ < ε := by
  have : T2Space G := HomogeneousGroup.t2Space G
  let φ : G → ℂ := fun g ↦
    inner ℂ ψ (fiducialAction F_e hFe ⟨t, g⟩ (Φ g • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f)
  have hφ_int := integrable_inner_fiducialAction_smul_one Φ F_e hFe hFe_fin t f ψ
  let B_m : ℕ → Set G := fun m ↦ {g : G | HomogeneousGroup.homNorm g ≤ (m : ℝ)}
  have hB_compact : ∀ m : ℕ, IsCompact (B_m m) :=
    fun m ↦ HomogeneousGroup.isCompact_closedHomBall (m : ℝ)
  have hB_meas : ∀ m : ℕ, MeasurableSet (B_m m) :=
    fun m ↦ (hB_compact m).isClosed.measurableSet
  have hlim_int : Tendsto (fun m : ℕ ↦ ∫ g in B_m m, φ g ∂μG) atTop (𝓝 (∫ g : G, φ g ∂μG)) := by
    have hlim_ind : Tendsto (fun m : ℕ ↦ ∫ g : G, (B_m m).indicator φ g ∂μG)
        atTop (𝓝 (∫ g : G, φ g ∂μG)) := by
      refine tendsto_integral_of_dominated_convergence (fun g ↦ ‖φ g‖)
        (fun m ↦ hφ_int.aestronglyMeasurable.indicator (hB_meas m)) hφ_int.norm
        (fun m ↦ .of_forall fun g ↦ norm_indicator_le_norm_self _ _) (.of_forall fun g ↦ ?_)
      obtain ⟨m₀, hm₀⟩ := exists_nat_ge (HomogeneousGroup.homNorm g)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩)
      have hgm : g ∈ B_m m := hm₀.trans (Nat.cast_le.mpr hm); simp [hgm]
    exact hlim_ind.congr fun m ↦ integral_indicator (hB_meas m)
  let c_t : ℂ := ((t.val ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹ : ℝ) : ℂ)
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp (hlim_int.const_mul c_t) (ε / 2) (half_pos hε)).exists
  obtain ⟨n, u, hu, x, hdisj, hunion, hx_mem, hriem⟩ :=
    exists_normalizedRiemannSumSlice_sub_integral_lt Φ (B_m m) (hB_compact m)
      F_e hFe hFe_pos hFe_fin t f ψ (ε := ε / 3) (by positivity)
  refine ⟨B_m m, hB_compact m, n, u, hu, x, hdisj, hunion, hx_mem, ?_⟩
  rw [dist_comm, dist_eq_norm] at hm
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (normalizedSynthesisSlice F_e hFe (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ)
    (c_t * ∫ g in B_m m, φ g ∂μG) (normalizedRiemannSumSlice Finset.univ u x F_e hFe
      (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ)
  linarith [show ‖normalizedSynthesisSlice F_e hFe
    (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ - c_t * ∫ g in B_m m, φ g ∂μG‖ <
      ε / 2 from hm]

/-- Joint `(t → 0⁺, Riemann mesh → 0)` synthesis convergence. -/
theorem exists_normalizedRiemannSumSlice_sub_mulLp_lt (Φ : G →ᵇ ℂ)
    (F_e : Set G) (hFe : MeasurableSet F_e) (hFe_compact : IsCompact F_e)
    (hFe_nhds : F_e ∈ 𝓝 (1 : G)) (f ψ : Lp ℂ 2 μG) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : PosReal, t.val < δ →
      ∃ (K : Set G) (_ : IsCompact K) (n : ℕ) (u : Fin n → Set G)
        (_ : ∀ j, MeasurableSet (u j)) (x : Fin n → G),
        (Set.univ : Set (Fin n)).Pairwise (Disjoint on u) ∧
        (⋃ j : Fin n, u j) = K ∧ (∀ j : Fin n, x j ∈ u j) ∧
        ‖normalizedSynthesisSlice F_e hFe
            (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ -
          normalizedRiemannSumSlice Finset.univ u x F_e hFe
            (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ‖ < ε ∧
        ‖normalizedRiemannSumSlice Finset.univ u x F_e hFe
            (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ -
          inner ℂ ψ ((scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top f)‖ < ε := by
  have hFe_pos : 0 < μG F_e := IsOpen.measure_pos μG isOpen_interior
    (Set.nonempty_of_mem (mem_interior_iff_mem_nhds.mpr hFe_nhds)) |>.trans_le
      (measure_mono interior_subset)
  have hFe_fin : μG F_e ≠ ⊤ := hFe_compact.measure_lt_top.ne
  obtain ⟨U, hU_open, h0, hU_sub⟩ := mem_nhdsWithin.mp (Metric.tendsto_nhds.mp
    (tendsto_normalizedSynthesisSlice_mulLp Φ F_e hFe hFe_compact hFe_nhds f ψ)
    (ε / 2) (half_pos hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0
  refine ⟨δ, hδ, fun t ht_lt ↦ ?_⟩
  have hslice_lt : ‖normalizedSynthesisSlice F_e hFe
      (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ -
      inner ℂ ψ ((scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top f)‖ < ε / 2 := by
    have ht_ball : t.val ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos t.pos] using ht_lt
    simpa [t.pos, dist_eq_norm] using hU_sub ⟨hball ht_ball, t.pos⟩
  obtain ⟨K, hK, n, u, hu, x, hdisj, hunion, hx_mem, hriem_lt⟩ :=
    exists_normalizedRiemannSumSlice_sub_normalizedSynthesisSlice_lt Φ F_e hFe hFe_pos hFe_fin
      t f ψ (half_pos hε)
  refine ⟨K, hK, n, u, hu, x, hdisj, hunion, hx_mem, hriem_lt.trans (half_lt_self hε), ?_⟩
  rw [norm_sub_rev] at hriem_lt
  linarith [norm_sub_le_norm_sub_add_norm_sub
    (normalizedRiemannSumSlice Finset.univ u x F_e hFe
      (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ)
    (normalizedSynthesisSlice F_e hFe
      (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ)
    (inner ℂ ψ ((scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top f))]

private lemma inner_mulLp_proj_sub_envelopeApprox_le (Φ : G →ᵇ ℂ) (K : Set G) (hK : IsCompact K)
    {ι : Type*} (s : Finset ι) (u : ι → Set G) (hu : ∀ j, MeasurableSet (u j))
    (x : ι → G) (hdisj : (s : Set ι).Pairwise (Disjoint on u)) (hcov : (⋃ j ∈ s, u j) = K)
    {ε : ℝ} (hε : 0 < ε) (hosc : ∀ j ∈ s, ∀ y ∈ u j, ‖Φ y - Φ (x j)‖ ≤ ε)
    (f ψ : Lp ℂ 2 μG) :
    ‖inner ℂ ψ ((indicatorProjLp μG 2 ℂ K (have : T2Space G := HomogeneousGroup.t2Space G;
        hK.isClosed.measurableSet)).comp ((scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top) f) -
      inner ℂ ψ (envelopeApprox u hu (fun z ↦ Φ z • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) x s f)‖ ≤
      ε * (‖f‖ * ‖ψ‖) := by
  classical
  have : T2Space G := HomogeneousGroup.t2Space G
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  let M : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG := (scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top
  have hP_K : indicatorProjLp (E := ℂ) μG 2 ℂ K hK_meas =
      ∑ j ∈ s, indicatorProjLp μG 2 ℂ (u j) (hu j) :=
    (indicatorProjLp_congr hcov.symm hK_meas _).trans
      (indicatorProjLp_biUnion_of_disjoint s u hu hdisj)
  have hcomm : ∀ j ∈ s, (indicatorProjLp μG 2 ℂ (u j) (hu j)).comp M =
      (indicatorProjLp μG 2 ℂ (u j) (hu j)).comp
        (M.comp (indicatorProjLp μG 2 ℂ (u j) (hu j))) := fun j _ ↦ by
    dsimp only [M]
    rw [← indicatorProjLp_comp_mulLp (E := ℂ) (μ := μG) (p := 2) ENNReal.ofNat_ne_top
        (scalarMulOp Φ) (hu j),
      ← ContinuousLinearMap.comp_assoc, indicatorProjLp_comp_self]
  have hsub_op : (indicatorProjLp μG 2 ℂ K hK_meas).comp M -
      envelopeApprox u hu (fun z ↦ Φ z • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) x s =
      ∑ j ∈ s, (indicatorProjLp μG 2 ℂ (u j) (hu j)).comp
        ((M - Φ (x j) • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)).comp
          (indicatorProjLp μG 2 ℂ (u j) (hu j))) := by
    rw [hP_K, ContinuousLinearMap.finsetSum_comp, envelopeApprox_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [hcomm j hj, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
  have hop_le : ‖(indicatorProjLp μG 2 ℂ K hK_meas).comp M -
      envelopeApprox u hu (fun z ↦ Φ z • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) x s‖ ≤ ε := by
    rw [hsub_op]
    refine norm_sum_indicatorProjLp_comp_le s u u hu hu hdisj hdisj
      (fun j ↦ M - Φ (x j) • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) hε.le fun j hj ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun g ↦ ?_
    let Pj : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG := indicatorProjLp μG 2 ℂ (u j) (hu j)
    have h1 : ‖(M - Φ (x j) • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) (Pj g)‖ ≤ ε * ‖Pj g‖ := by
      change ‖M (Pj g) - Φ (x j) • Pj g‖ ≤ ε * ‖Pj g‖
      refine Lp.norm_le_mul_norm_of_ae_le_mul (E := ℂ) (F := ℂ) (c := ε) ?_
      filter_upwards [Lp.coeFn_sub (M (Pj g)) (Φ (x j) • Pj g),
        (scalarMulOp Φ).coeFn_mulLp (μ := μG) (p := 2) ENNReal.ofNat_ne_top (Pj g),
        Lp.coeFn_smul (Φ (x j)) (Pj g), coeFn_indicatorProjLp (𝕜 := ℂ) (hu j) g]
        with z hzsub hzF hzsmul hzg
      rw [hzsub, Pi.sub_apply, hzF, scalarMulOp_apply, hzsmul, Pi.smul_apply, smul_eq_mul,
        ← sub_mul, norm_mul]
      by_cases hzu : z ∈ u j
      · exact mul_le_mul_of_nonneg_right (hosc j hj z hzu) (norm_nonneg _)
      · rw [hzg, Set.indicator_of_notMem hzu, norm_zero, mul_zero, mul_zero]
    exact ((norm_indicatorProjLp_le (𝕜 := ℂ) (hu j) _).trans h1).trans
      (mul_le_mul_of_nonneg_left (norm_indicatorProjLp_le (𝕜 := ℂ) (hu j) g) hε.le)
  rw [← inner_sub_right]
  change ‖inner ℂ ψ (((indicatorProjLp μG 2 ℂ K hK_meas).comp M -
    envelopeApprox u hu (fun z ↦ Φ z • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) x s) f)‖ ≤ _
  exact ((norm_inner_le_norm ψ _).trans (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_mul_of_nonneg_right hop_le (norm_nonneg f))) (norm_nonneg ψ))).trans_eq (by ring)

/-- Quantitative Riemann-sum and `envelopeApprox` bridge (`\label{eq:envelope-approx}`,
lines 734–736): connects `envelopeApprox` on `{u j}` to `P_K ∘ (scalarMulOp Φ).mulLp`,
`fiducialAction`, `normalizedRiemannSumSlice`, `normalizedSynthesisSlice`, and the joint
`(t → 0⁺, mesh → 0)` Riemann-sum limit to `⟨ψ, (scalarMulOp Φ).mulLp f⟩`. -/
theorem normalizedSynthesisSlice_riemann_sum (Φ : G →ᵇ ℂ) (K : Set G) (hK : IsCompact K)
    {ι : Type*} (s : Finset ι) (u : ι → Set G) (hu : ∀ j, MeasurableSet (u j))
    (x : ι → G) (hdisj : (s : Set ι).Pairwise (Disjoint on u)) (hcov : (⋃ j ∈ s, u j) = K)
    {ε : ℝ} (hε : 0 < ε) (hosc : ∀ j ∈ s, ∀ y ∈ u j, ‖Φ y - Φ (x j)‖ ≤ ε)
    (f ψ : Lp ℂ 2 μG) :
    ‖inner ℂ ψ
        ((indicatorProjLp μG 2 ℂ K (have : T2Space G := HomogeneousGroup.t2Space G;
            hK.isClosed.measurableSet)).comp
          ((scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top) f) -
      inner ℂ ψ
        (envelopeApprox u hu (fun z ↦ Φ z • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) x s f)‖ ≤
      ε * (‖f‖ * ‖ψ‖) ∧
    (∀ (F_e : Set G) (hFe : MeasurableSet F_e), IsCompact F_e → F_e ∈ 𝓝 (1 : G) →
      (∀ t : PosReal, inner ℂ ψ (envelopeApprox
        (fun j ↦ (⟨t, x j⟩ : HomogeneousSemidirect G) • F_e)
        (fun j ↦ HomogeneousSemidirect.measurableSet_smul_set ⟨t, x j⟩ hFe)
        (fun z ↦ Φ z • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) x s f) =
        ∑ j ∈ s, inner ℂ ψ (fiducialAction F_e hFe ⟨t, x j⟩
          (Φ (x j) • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f)) ∧
      (∀ t : PosReal,
        ‖((t.val ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹ : ℝ) : ℂ) *
            (∫ g in K, inner ℂ ψ (fiducialAction F_e hFe ⟨t, g⟩
              (Φ g • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f) ∂μG) -
          normalizedRiemannSumSlice s u x F_e hFe
            (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ‖ ≤
          (t.val ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹) *
            ∑ j ∈ s, ∫ g in u j,
              ‖inner ℂ ψ (fiducialAction F_e hFe ⟨t, g⟩
                  (Φ g • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f) -
                inner ℂ ψ (fiducialAction F_e hFe ⟨t, x j⟩
                  (Φ (x j) • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) f)‖ ∂μG) ∧
      Filter.Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          normalizedSynthesisSlice F_e hFe
            (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) ⟨t, ht⟩ f ψ
        else 0)
        (𝓝[>] (0 : ℝ))
        (𝓝 (inner ℂ ψ ((scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top f))) ∧
      (∀ {η : ℝ}, 0 < η → ∃ δ > 0, ∀ t : PosReal, t.val < δ →
        ∃ (K' : Set G) (_ : IsCompact K') (n : ℕ) (u' : Fin n → Set G)
          (_ : ∀ j, MeasurableSet (u' j)) (x' : Fin n → G),
          (Set.univ : Set (Fin n)).Pairwise (Disjoint on u') ∧
          (⋃ j : Fin n, u' j) = K' ∧ (∀ j : Fin n, x' j ∈ u' j) ∧
          ‖normalizedSynthesisSlice F_e hFe
              (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ -
            normalizedRiemannSumSlice Finset.univ u' x' F_e hFe
              (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ‖ < η ∧
          ‖normalizedRiemannSumSlice Finset.univ u' x' F_e hFe
              (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ -
            inner ℂ ψ ((scalarMulOp Φ).mulLp μG 2 ENNReal.ofNat_ne_top f)‖ < η)) := by
  refine ⟨inner_mulLp_proj_sub_envelopeApprox_le Φ K hK s u hu x hdisj hcov hε hosc f ψ,
    fun F_e hFe hFe_compact hFe_nhds ↦ ?_⟩
  have hFe_pos : 0 < μG F_e := IsOpen.measure_pos μG isOpen_interior
    (Set.nonempty_of_mem (mem_interior_iff_mem_nhds.mpr hFe_nhds)) |>.trans_le
      (measure_mono interior_subset)
  exact ⟨fun t ↦ inner_envelopeApprox_eq_sum_fiducialAction s F_e hFe
      (fun h ↦ Φ h.snd • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t x f ψ,
    fun t ↦ norm_sub_normalizedRiemannSumSlice_le Φ K hK s u hu x hdisj hcov
      F_e hFe hFe_pos hFe_compact.measure_lt_top.ne t f ψ,
    tendsto_normalizedSynthesisSlice_mulLp Φ F_e hFe hFe_compact hFe_nhds f ψ,
    fun hη ↦ exists_normalizedRiemannSumSlice_sub_mulLp_lt Φ F_e hFe hFe_compact hFe_nhds
      f ψ hη⟩

end RiemannSynthesis

end Papers.arxiv_1201_1749.HomogeneousLocalization

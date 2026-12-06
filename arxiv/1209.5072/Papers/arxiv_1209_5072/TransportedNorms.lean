module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "The Real and Complex
   Techniques in Harmonic Analysis from the Point of View of Covariant Transform",
   arXiv:1209.5072, https://arxiv.org/abs/1209.5072. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Papers.arxiv_1209_5072.BoundaryHilbert

/-!
# Transported Norms, Wavelet Orthogonality Relations, and Non-Vacuity Witnesses

This module formalizes Section 8 (`sec:transport-norm`) of Vladimir V. Kisil, *The Real and
Complex Techniques in Harmonic Analysis from the Point of View of Covariant Transform*
(`arXiv:1209.5072`), together with unconditional joint non-vacuity witnesses for all custom
predicates across the paper formalization.

## Main declarations

* `Papers.arxiv_1209_5072.covariantRangeEquiv`,
  `Papers.arxiv_1209_5072.covariantTransportedNorm`,
  `Papers.arxiv_1209_5072.covariantTransportedNorm_apply`,
  `Papers.arxiv_1209_5072.covariantTransportedNorm_leftRegular`: Equation (8.1)
  (`eq:transported-norm`) and Proposition 8.1 proving that an injective linear covariant transform
  is an isometry onto its image equipped with the transported norm and that isometric
  representations induce left-invariant transported norms.
* `Papers.arxiv_1209_5072.waveletTransformIsometry`,
  `Papers.arxiv_1209_5072.lintegral_waveletTransform_affQuasiRegL2_isometry_of_eq_calderon`,
  `Papers.arxiv_1209_5072.bandlimitedHardyWaveletL2`,
  `Papers.arxiv_1209_5072.symmetricBandlimitedWaveletL2`,
  `Papers.arxiv_1209_5072.lintegral_waveletTransform_symmetricBandlimitedWaveletL2`:
  Example 8.2 realizing the normalized wavelet transform of an irreducible unitary representation
  as a linear isometry into $L^2(G, \mu)$ and establishing the $L^2(\mathbb{R}) \to
  L^2(\mathrm{Aff}, dg)$ multiple-of-isometry identity on `AffGroup`.
* `Papers.arxiv_1209_5072.hardyUpperHalfPlaneNorm`,
  `Papers.arxiv_1209_5072.hardyUpperHalfPlaneNorm2`,
  `Papers.arxiv_1209_5072.hardyUpperHalfPlaneNorm_leftRegularFun`,
  `Papers.arxiv_1209_5072.hardyUpperHalfPlaneNorm2_poissonWaveletL2`,
  `Papers.arxiv_1209_5072.hardyUpperHalfPlaneNorm2_conjPoissonWaveletL2`: Example 8.3
  (`eq:Hardy-norm-Aff`) and Corollary 8.10 (`co:analytic-extension`) proving exact equality of the
  upper-half-plane Hardy $H^2$-norm with $\|f\|_{L^2(\mathbb{R})}$ for both the Poisson and
  conjugate-Poisson covariant transforms on all of $L^2(\mathbb{R})$.
* `Papers.arxiv_1209_5072.contravariantSeminorm`,
  `Papers.arxiv_1209_5072.contravariantSeminorm_comp_covariant`,
  `Papers.arxiv_1209_5072.contravariantSeminorm_inverseWaveletL2`,
  `Papers.arxiv_1209_5072.supNorm_nontangentialLimit_covariantTransform_BUC`,
  `Papers.arxiv_1209_5072.carlesonSquare`,
  `Papers.arxiv_1209_5072.carlesonMeasureNorm`,
  `Papers.arxiv_1209_5072.lintegral_planarAffQuasiRegOne_unitSquare`: Equation (8.3)
  (`eq:trans-norm-inverse`), Proposition 8.4, Examples 8.5–8.7, Carleson squares $Q_{a, b}$, and
  Carleson measure norms transported from $L^\infty(\mathrm{Aff})$.
* `Papers.arxiv_1209_5072.contravariantSeminorm_add_covariant`,
  `Papers.arxiv_1209_5072.wavelet_orthogonality_relation`,
  `Papers.arxiv_1209_5072.waveletOrthogonalityConst`,
  `Papers.arxiv_1209_5072.waveletOrthogonalityConst_sesquilinear`: Proposition 8.8
  (`pr:isometry-relation`, `eq:unitarity-property`) and Corollary 8.9 (`eq:orthogonality-wavelets`,
  the Duflo–Moore / Grossmann–Morlet wavelet orthogonality relation and its sesquilinearity).
* `Papers.arxiv_1209_5072.non_vacuous_hardy_subspaces`,
  `Papers.arxiv_1209_5072.non_vacuous_admissible_wavelets`,
  `Papers.arxiv_1209_5072.non_vacuous_left_invariant_pairings_and_carleson`,
  `Papers.arxiv_1209_5072.non_vacuous_nucleus_and_atom`: unconditional joint non-vacuity
  theorems inhabiting all custom predicates in the paper formalization.

## Source correspondence

* `sec:transport-norm` (`epal-real-complex-tech.tex:2412-2691`): `eq:transported-norm`,
  Proposition 8.1, Examples 8.2–8.3, `eq:Hardy-norm-Aff`, `eq:trans-norm-inverse`,
  Proposition 8.4, Examples 8.5–8.7, `pr:isometry-relation`, `eq:unitarity-property`,
  `eq:orthogonality-wavelets`, `co:analytic-extension`.
-/

public section

noncomputable section

namespace Papers.arxiv_1209_5072

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real FourierTransform ComplexConjugate InnerProductSpace
  BoundedContinuousFunction

/-! ### Section 8.1: Transported Norm via Covariant Transform (`eq:transported-norm`, Prop. 8.1) -/

/-- Linear equivalence $V \simeq_l \mathcal{W}_F(V)$ induced by an injective linear covariant
transform (`eq:transported-norm`). -/
def covariantRangeEquiv {𝕜 G V U : Type*} [Ring 𝕜] [Inv G]
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup U] [Module 𝕜 U]
    (ρ : G → V →ₗ[𝕜] V) (F : V →ₗ[𝕜] U)
    (hinj : Function.Injective (covariantTransformLinear ρ F)) :
    V ≃ₗ[𝕜] LinearMap.range (covariantTransformLinear ρ F) :=
  LinearEquiv.ofInjective (covariantTransformLinear ρ F) hinj

@[simp]
theorem covariantRangeEquiv_apply_coe {𝕜 G V U : Type*} [Ring 𝕜] [Inv G]
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup U] [Module 𝕜 U]
    (ρ : G → V →ₗ[𝕜] V) (F : V →ₗ[𝕜] U)
    (hinj : Function.Injective (covariantTransformLinear ρ F)) (v : V) :
    ((covariantRangeEquiv ρ F hinj v) : G → U) = covariantTransformLinear ρ F v := by
  rfl

@[simp]
theorem covariantRangeEquiv_symm_apply {𝕜 G V U : Type*} [Ring 𝕜] [Inv G]
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup U] [Module 𝕜 U]
    (ρ : G → V →ₗ[𝕜] V) (F : V →ₗ[𝕜] U)
    (hinj : Function.Injective (covariantTransformLinear ρ F)) (v : V) :
    (covariantRangeEquiv ρ F hinj).symm ⟨covariantTransformLinear ρ F v, ⟨v, rfl⟩⟩ = v :=
  (covariantRangeEquiv ρ F hinj).symm_apply_apply v

/-- **Equation (8.1) (`eq:transported-norm`)**: Norm $\|u\|_F := \|v\|$ transported from
$(V, \|\cdot\|)$ to the image space $\mathcal{W}_F(V)$ along an injective linear covariant
transform $u = \mathcal{W}_F v$. -/
def covariantTransportedNorm {𝕜 G V U : Type*} [NormedField 𝕜] [Inv G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [AddCommGroup U] [Module 𝕜 U]
    (ρ : G → V →ₗ[𝕜] V) (F : V →ₗ[𝕜] U)
    (hinj : Function.Injective (covariantTransformLinear ρ F)) :
    Seminorm 𝕜 (LinearMap.range (covariantTransformLinear ρ F)) :=
  (normSeminorm 𝕜 V).comp (covariantRangeEquiv ρ F hinj).symm.toLinearMap

/-- **Proposition 8.1(1) (`epal-real-complex-tech.tex:2429-2433`)**: The transported norm
`covariantTransportedNorm` makes $\mathcal{W}_F : V \to \mathcal{W}_F(V)$ norm-preserving and is
strictly positive-definite ($\|u\|_F = 0 \leftrightarrow u = 0$). -/
theorem covariantTransportedNorm_apply {𝕜 G V U : Type*} [NormedField 𝕜] [Inv G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [AddCommGroup U] [Module 𝕜 U]
    (ρ : G → V →ₗ[𝕜] V) (F : V →ₗ[𝕜] U)
    (hinj : Function.Injective (covariantTransformLinear ρ F)) (v : V) :
    covariantTransportedNorm ρ F hinj ⟨covariantTransformLinear ρ F v, ⟨v, rfl⟩⟩ = ‖v‖ := by
  rw [covariantTransportedNorm, Seminorm.comp_apply, LinearEquiv.coe_toLinearMap,
    covariantRangeEquiv_symm_apply, coe_normSeminorm]

theorem covariantTransportedNorm_eq_zero_iff {𝕜 G V U : Type*} [NormedField 𝕜] [Inv G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [AddCommGroup U] [Module 𝕜 U]
    (ρ : G → V →ₗ[𝕜] V) (F : V →ₗ[𝕜] U)
    (hinj : Function.Injective (covariantTransformLinear ρ F))
    (u : LinearMap.range (covariantTransformLinear ρ F)) :
    covariantTransportedNorm ρ F hinj u = 0 ↔ u = 0 := by
  rcases u with ⟨_, ⟨v, rfl⟩⟩
  rw [covariantTransportedNorm_apply, norm_eq_zero]
  exact ⟨fun hv ↦ Subtype.ext (show covariantTransformLinear ρ F v = 0 by rw [hv, map_zero]),
    fun hu ↦ hinj (by simpa using congrArg Subtype.val hu)⟩

/-- **Proposition 8.1(2) (`epal-real-complex-tech.tex:2433-2436`)**: If a continuous representation
$\rho$ acts on $(V, \|\cdot\|)$ by isometries, then the transported norm
`covariantTransportedNorm` on $\mathcal{W}_F(V)$ is invariant under `leftRegularFun g`. -/
theorem covariantTransportedNorm_leftRegular {𝕜 G V U : Type*} [NormedField 𝕜]
    [Group G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [AddCommGroup U] [Module 𝕜 U] (ρ : ContRepresentation 𝕜 G V) (F : V →ₗ[𝕜] U)
    (hinj : Function.Injective (covariantTransformLinear (fun h ↦ (ρ h).toLinearMap) F))
    (hiso : ∀ (g : G) (v : V), ‖ρ g v‖ = ‖v‖) (g : G)
    (u : LinearMap.range (covariantTransformLinear (fun h ↦ (ρ h).toLinearMap) F)) :
    covariantTransportedNorm (fun h ↦ (ρ h).toLinearMap) F hinj
        ⟨leftRegularFun g u.1, leftRegularFun_mem_range_covariantTransformLinear ρ F g u.2⟩ =
      covariantTransportedNorm (fun h ↦ (ρ h).toLinearMap) F hinj u := by
  rcases u with ⟨_, ⟨v, rfl⟩⟩
  have hinter : leftRegularFun g
      (covariantTransformLinear (fun h ↦ (ρ h).toLinearMap) F v) =
      covariantTransformLinear (fun h ↦ (ρ h).toLinearMap) F (ρ g v) := by
    ext h
    simp only [covariantTransformLinear_apply, leftRegularFun_apply, mul_inv_rev, inv_inv,
      ContinuousLinearMap.coe_coe, map_mul, mul_apply_eq_comp]
  have hsub : (⟨leftRegularFun g (covariantTransformLinear (fun h ↦ (ρ h).toLinearMap) F v),
      leftRegularFun_mem_range_covariantTransformLinear ρ F g ⟨v, rfl⟩⟩ :
      LinearMap.range (covariantTransformLinear (fun h ↦ (ρ h).toLinearMap) F)) =
      ⟨covariantTransformLinear (fun h ↦ (ρ h).toLinearMap) F (ρ g v), ⟨ρ g v, rfl⟩⟩ :=
    Subtype.ext hinter
  rw [hsub, covariantTransportedNorm_apply, covariantTransportedNorm_apply, hiso g v]

/-! ### Section 8.2: Example 8.2 — Wavelet Isometries on $L^2(G, \mu)$ and `AffGroup` -/

/-- **Example 8.2 (`epal-real-complex-tech.tex:2441-2451`)**: Normalized wavelet transform
$(\alpha(v_0))^{-1/2} \mathcal{W}_{v_0} : H \to_{li} L^2(G, \mu)$ as an exact linear isometry for
any admissible mother wavelet $v_0$ of a strongly continuous, topologically irreducible unitary
representation $\rho$. -/
def waveletTransformIsometry {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (hirr : ρ.IsTopIrreducible) {v₀ : H} (hv₀ : IsAdmissibleWavelet ρ μ v₀) :
    H →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearMap :=
    (((Real.sqrt (waveletDufloMooreConst hρ hsc hirr hv₀))⁻¹ : ℝ) : ℂ) •
      (waveletTransformCLM hρ hsc hirr hv₀).toLinearMap
  norm_map' v := by
    have hpos := waveletDufloMooreConst_pos hρ hsc hirr hv₀
    have hsqrt_pos : 0 < Real.sqrt (waveletDufloMooreConst hρ hsc hirr hv₀) :=
      Real.sqrt_pos.mpr hpos
    change ‖(((Real.sqrt (waveletDufloMooreConst hρ hsc hirr hv₀))⁻¹ : ℝ) : ℂ) •
      waveletTransformCLM hρ hsc hirr hv₀ v‖ = ‖v‖
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
    have hsq : (Real.sqrt (waveletDufloMooreConst hρ hsc hirr hv₀))⁻¹ ^ 2 *
        ‖waveletTransformCLM hρ hsc hirr hv₀ v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_waveletTransformCLM_sq hρ hsc hirr hv₀ v, inv_pow, Real.sq_sqrt hpos.le,
        ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    rw [← mul_pow] at hsq
    exact (sq_eq_sq₀ (mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) (norm_nonneg _))
      (norm_nonneg _)).mp hsq

theorem coeFn_waveletTransformIsometry {G H : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary)
    (hsc : ρ.IsJointlyContinuous) (hirr : ρ.IsTopIrreducible) {v₀ : H}
    (hv₀ : IsAdmissibleWavelet ρ μ v₀) (v : H) :
    ⇑(waveletTransformIsometry hρ hsc hirr hv₀ v) =ᵐ[μ]
      fun g : G ↦ (((Real.sqrt (waveletDufloMooreConst hρ hsc hirr hv₀))⁻¹ : ℝ) : ℂ) *
        waveletTransform ρ v₀ v g := by
  let c : ℂ := ((Real.sqrt (waveletDufloMooreConst hρ hsc hirr hv₀))⁻¹ : ℝ)
  change ⇑(c • waveletTransformCLM hρ hsc hirr hv₀ v) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_smul c (waveletTransformCLM hρ hsc hirr hv₀ v),
    coeFn_waveletTransformCLM hρ hsc hirr hv₀ v] with g h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

/-- **Example 8.2 on `AffGroup` (`epal-real-complex-tech.tex:2451-2456`)**: Whenever a mother
wavelet $v_0 \in L^2(\mathbb{R})$ has equal finite positive and negative Calderón constants
$C_\psi = \text{`calderonPosConst v₀`} = \text{`calderonNegConst v₀`} < \infty$, the affine wavelet
transform $\mathcal{W}_{v_0}^{\rho_2}$ is a multiple of an $L^2$-isometry on all of
$L^2(\mathbb{R})$:
$\int_{\mathrm{Aff}}^- \|\mathcal{W}_{v_0}^{\rho_2} f(g)\|_e^2\,dg = C_\psi \int_{\mathbb{R}}^-
\|f(x)\|_e^2\,dx$. -/
theorem lintegral_waveletTransform_affQuasiRegL2_isometry_of_eq_calderon
    {v₀ : Lp ℂ 2 (volume : Measure ℝ)} (hfin : calderonPosConst v₀ < ∞)
    (heq : calderonPosConst v₀ = calderonNegConst v₀) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫⁻ g : AffGroup, ‖waveletTransform affQuasiRegL2 v₀ f g‖ₑ ^ 2 ∂AffGroup.leftHaar =
      calderonPosConst v₀ * ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 ∂volume := by
  have hneg_fin : calderonNegConst v₀ < ∞ := heq ▸ hfin
  rw [lintegral_waveletTransform_affQuasiRegL2_eq v₀ f hfin hneg_fin, ← heq, ← mul_add]
  congr 1
  have hdisj : Disjoint (Ioi (0 : ℝ)) (Iio (0 : ℝ)) :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ (hx₂.trans hx₁).false
  rw [← lintegral_union measurableSet_Iio hdisj]
  have hae_univ : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] (univ : Set ℝ) := by
    have hcompl : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ = {(0 : ℝ)} := by
      ext x
      simp only [mem_compl_iff, mem_union, mem_Ioi, mem_Iio, not_or, not_lt, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
    rw [ae_eq_univ, hcompl, measure_singleton]
  rw [setLIntegral_congr hae_univ, setLIntegral_univ]
  have hsq_eq : ∀ u : Lp ℂ 2 (volume : Measure ℝ),
      ∫⁻ x : ℝ, ‖u x‖ₑ ^ 2 ∂volume = eLpNorm u 2 volume ^ 2 := fun u ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable u)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    norm_num
  have hplanch : eLpNorm (𝓕 f : Lp ℂ 2 volume) 2 volume = eLpNorm f 2 volume := by
    have hn := Lp.norm_fourier_eq f
    have hlt₁ := Lp.eLpNorm_lt_top (𝓕 f : Lp ℂ 2 volume)
    have hlt₂ := Lp.eLpNorm_lt_top f
    rw [Lp.norm_def, Lp.norm_def] at hn
    exact (ENNReal.toReal_eq_toReal_iff' hlt₁.ne hlt₂.ne).mp hn
  rw [hsq_eq, hplanch, ← hsq_eq]

private lemma memLp_indicator_Ioo_one_two :
    MemLp ((Ioo (1 : ℝ) 2).indicator (1 : ℝ → ℂ)) 2 volume :=
  memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet (1 : ℂ)
    (Or.inr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))

/-- Bandlimited positive-frequency Shannon-type Hardy mother wavelet
$\psi_+ \in H^2(\mathbb{R})$ defined by $\widehat{\psi_+} = \mathbf{1}_{(1, 2)}$ (`ex:ax+b`,
`ex:duflo-moor`). -/
def bandlimitedHardyWaveletL2 : Lp ℂ 2 (volume : Measure ℝ) :=
  𝓕⁻ (memLp_indicator_Ioo_one_two.toLp ((Ioo (1 : ℝ) 2).indicator (1 : ℝ → ℂ)))

theorem fourier_bandlimitedHardyWaveletL2 :
    ⇑(𝓕 bandlimitedHardyWaveletL2 : Lp ℂ 2 volume) =ᵐ[volume]
      (Ioo (1 : ℝ) 2).indicator (1 : ℝ → ℂ) := by
  rw [bandlimitedHardyWaveletL2, FourierTransform.fourier_fourierInv_eq]
  exact memLp_indicator_Ioo_one_two.coeFn_toLp

theorem bandlimitedHardyWaveletL2_mem_hardySpaceL2 :
    bandlimitedHardyWaveletL2 ∈ hardySpaceL2 := by
  rw [mem_hardySpaceL2_iff_fourier_mem_posFreqL2, mem_posFreqL2_iff]
  filter_upwards [fourier_bandlimitedHardyWaveletL2] with lam hlam hle
  rw [hlam, indicator_of_notMem
    (fun (hm : lam ∈ Ioo (1 : ℝ) 2) ↦ not_lt_of_ge hle (zero_lt_one.trans hm.1))]

theorem bandlimitedHardyWaveletL2_ne_zero_and_calderon :
    bandlimitedHardyWaveletL2 ≠ 0 ∧
      0 < calderonPosConst bandlimitedHardyWaveletL2 ∧
      calderonPosConst bandlimitedHardyWaveletL2 < ∞ ∧
      calderonNegConst bandlimitedHardyWaveletL2 = 0 := by
  have hne : bandlimitedHardyWaveletL2 ≠ 0 := by
    intro h0
    have hf0 : (𝓕 bandlimitedHardyWaveletL2 : Lp ℂ 2 volume) = 0 := by
      rw [h0, FourierTransform.fourier_zero]
    have hae0 : (Ioo (1 : ℝ) 2).indicator (1 : ℝ → ℂ) =ᵐ[volume] 0 :=
      fourier_bandlimitedHardyWaveletL2.symm.trans (hf0 ▸ Lp.coeFn_zero ℂ 2 volume)
    have hvol0 : volume (Ioo (1 : ℝ) 2) = 0 := by
      rw [← lintegral_indicator_one measurableSet_Ioo]
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hae0] with x hx
      by_cases hm : x ∈ Ioo (1 : ℝ) 2 <;> simp [hm] at hx ⊢
    rw [Real.volume_Ioo] at hvol0
    norm_num at hvol0
  have hpos_gt : 0 < calderonPosConst bandlimitedHardyWaveletL2 := by
    rw [calderonPosConst_def]
    calc
      (0 : ℝ≥0∞) < ENNReal.ofReal (2⁻¹ : ℝ) * volume (Ioo (1 : ℝ) 2) := by
        rw [Real.volume_Ioo]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      _ = ∫⁻ _ in Ioo (1 : ℝ) 2, ENNReal.ofReal (2⁻¹ : ℝ) ∂volume :=
        (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ lam in Ioo (1 : ℝ) 2,
            ‖(𝓕 bandlimitedHardyWaveletL2 : Lp ℂ 2 volume) lam‖ₑ ^ 2 /
              ENNReal.ofReal lam ∂volume := by
        refine setLIntegral_mono_ae' measurableSet_Ioo ?_
        filter_upwards [fourier_bandlimitedHardyWaveletL2] with lam hlam hmem
        rcases mem_Ioo.mp hmem with ⟨h1, h2⟩
        have hpos_lam : 0 < lam := zero_lt_one.trans h1
        rw [hlam, indicator_of_mem hmem, Pi.one_apply, eNorm_one, one_pow,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos hpos_lam]
        exact ENNReal.ofReal_le_ofReal (by rw [one_div]; exact inv_anti₀ hpos_lam h2.le)
      _ ≤ _ := lintegral_mono_set (fun x hx ↦ zero_lt_one.trans hx.1)
  have hpos_lt : calderonPosConst bandlimitedHardyWaveletL2 < ∞ := by
    rw [calderonPosConst_def]
    have hle : ∫⁻ lam in Ioi (0 : ℝ),
        ‖(𝓕 bandlimitedHardyWaveletL2 : Lp ℂ 2 volume) lam‖ₑ ^ 2 /
          ENNReal.ofReal lam ∂volume ≤
        ∫⁻ lam in Ioi (0 : ℝ), (Ioo (1 : ℝ) 2).indicator 1 lam ∂volume := by
      refine setLIntegral_mono_ae' measurableSet_Ioi ?_
      filter_upwards [fourier_bandlimitedHardyWaveletL2] with lam hlam _
      rw [hlam]
      by_cases hm : lam ∈ Ioo (1 : ℝ) 2
      · rw [indicator_of_mem hm, indicator_of_mem hm, Pi.one_apply, eNorm_one, one_pow]
        exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right'
          (by simpa using ENNReal.ofReal_le_ofReal hm.1.le))
      · rw [indicator_of_notMem hm, indicator_of_notMem hm, eNorm_zero]
        simp
    refine hle.trans_lt ?_
    refine (setLIntegral_le_lintegral _ _).trans_lt ?_
    rw [lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hneg_eq : calderonNegConst bandlimitedHardyWaveletL2 = 0 := by
    rw [calderonNegConst_def]
    have hae_z : (fun lam : ℝ ↦
        ‖(𝓕 bandlimitedHardyWaveletL2 : Lp ℂ 2 volume) lam‖ₑ ^ 2 / ENNReal.ofReal (-lam))
        =ᵐ[volume.restrict (Iio (0 : ℝ))] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Iio,
        fourier_bandlimitedHardyWaveletL2.filter_mono ae_restrict_le] with lam hlam hf
      have hnot : lam ∉ Ioo (1 : ℝ) 2 := fun hm ↦ (hlam.trans (zero_lt_one.trans hm.1)).false
      simp [hf, indicator_of_notMem hnot]
    exact (lintegral_congr_ae hae_z).trans lintegral_zero
  exact ⟨hne, hpos_gt, hpos_lt, hneg_eq⟩

/-- Real-symmetric bandlimited mother wavelet $\psi_{\mathrm{sym}} = \psi_+ + J \psi_+ \in
L^2(\mathbb{R})$ with Fourier support $(-2, -1) \cup (1, 2)$ (`ex:ax+b`, Example 8.2). -/
def symmetricBandlimitedWaveletL2 : Lp ℂ 2 (volume : Measure ℝ) :=
  bandlimitedHardyWaveletL2 + reflectionL2 bandlimitedHardyWaveletL2

/-- Concrete unconditional realization of Example 8.2 on `AffGroup`:
`symmetricBandlimitedWaveletL2` is an admissible mother wavelet on $L^2(\mathbb{R})$ with positive
finite Calderón constant $C_\psi$, and $\mathcal{W}_{\psi_{\mathrm{sym}}}^{\rho_2}$ is a strictly
positive multiple of an isometry $L^2(\mathbb{R}) \to L^2(\mathrm{Aff}, dg)$. -/
theorem lintegral_waveletTransform_symmetricBandlimitedWaveletL2 :
    IsAdmissibleWavelet affQuasiRegL2 AffGroup.leftHaar symmetricBandlimitedWaveletL2 ∧
      0 < calderonPosConst symmetricBandlimitedWaveletL2 ∧
      calderonPosConst symmetricBandlimitedWaveletL2 < ∞ ∧
      ∀ f : Lp ℂ 2 (volume : Measure ℝ),
        ∫⁻ g : AffGroup,
          ‖waveletTransform affQuasiRegL2 symmetricBandlimitedWaveletL2 f g‖ₑ ^ 2
            ∂AffGroup.leftHaar =
          calderonPosConst symmetricBandlimitedWaveletL2 * ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 ∂volume := by
  rcases bandlimitedHardyWaveletL2_ne_zero_and_calderon with ⟨hne_b, hpos_b, hfin_b, _⟩
  have hfour_sym : ⇑(𝓕 symmetricBandlimitedWaveletL2 : Lp ℂ 2 volume) =ᵐ[volume]
      fun lam : ℝ ↦ (Ioo (1 : ℝ) 2).indicator (1 : ℝ → ℂ) lam +
        (Ioo (1 : ℝ) 2).indicator (1 : ℝ → ℂ) (-lam) := by
    rw [symmetricBandlimitedWaveletL2, FourierTransform.fourier_add, fourier_reflectionL2]
    filter_upwards [Lp.coeFn_add (𝓕 bandlimitedHardyWaveletL2 : Lp ℂ 2 volume)
        (reflectionL2 (𝓕 bandlimitedHardyWaveletL2)),
      fourier_bandlimitedHardyWaveletL2,
      coeFn_reflectionL2 (𝓕 bandlimitedHardyWaveletL2),
      ae_eq_comp_qmp quasiMeasurePreserving_neg_real fourier_bandlimitedHardyWaveletL2]
      with lam hadd hp hr hn
    rw [hadd, Pi.add_apply, hp, hr, hn]
  have hpos_eq : calderonPosConst symmetricBandlimitedWaveletL2 =
      calderonPosConst bandlimitedHardyWaveletL2 := by
    rw [calderonPosConst_def, calderonPosConst_def]
    refine setLIntegral_congr_fun_ae measurableSet_Ioi ?_
    filter_upwards [hfour_sym, fourier_bandlimitedHardyWaveletL2] with lam h1 h2 hlam
    have hnot : -lam ∉ Ioo (1 : ℝ) 2 := fun hm ↦ by linarith [mem_Ioi.mp hlam, hm.1]
    rw [h1, h2, indicator_of_notMem hnot, add_zero]
  have hneg_eq : calderonNegConst symmetricBandlimitedWaveletL2 =
      calderonPosConst bandlimitedHardyWaveletL2 := by
    rw [calderonNegConst_def, calderonPosConst_def]
    have heq_neg : ∫⁻ lam in Iio (0 : ℝ),
        ‖(𝓕 symmetricBandlimitedWaveletL2 : Lp ℂ 2 volume) lam‖ₑ ^ 2 /
          ENNReal.ofReal (-lam) ∂volume =
        ∫⁻ lam : ℝ, (Ioo (1 : ℝ) 2).indicator
          (fun u : ℝ ↦ (1 : ℝ≥0∞) / ENNReal.ofReal u) (-lam) ∂volume := by
      rw [← lintegral_indicator measurableSet_Iio]
      refine lintegral_congr_ae ?_
      filter_upwards [hfour_sym] with lam h1
      by_cases hlt : lam < 0
      · have hnot_pos : lam ∉ Ioo (1 : ℝ) 2 := fun hm ↦ by linarith [hm.1]
        rw [indicator_of_mem (mem_Iio.mpr hlt), h1, indicator_of_notMem hnot_pos, zero_add]
        by_cases hm : -lam ∈ Ioo (1 : ℝ) 2
        · simp [indicator_of_mem hm]
        · simp [indicator_of_notMem hm]
      · have hnot_neg : -lam ∉ Ioo (1 : ℝ) 2 := fun hm ↦ hlt (by linarith [hm.1])
        have hnot_iio : lam ∉ Iio (0 : ℝ) := hlt
        rw [indicator_of_notMem hnot_iio, indicator_of_notMem hnot_neg]
    have hmeas_ind : Measurable
        ((Ioo (1 : ℝ) 2).indicator fun u : ℝ ↦ (1 : ℝ≥0∞) / ENNReal.ofReal u) :=
      (measurable_const.div measurable_id.ennreal_ofReal).indicator measurableSet_Ioo
    have hchg := AffGroup.lintegral_real_mul_left (a := -1) (by norm_num) hmeas_ind
    simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
      at hchg
    rw [heq_neg, hchg, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae ?_
    filter_upwards [fourier_bandlimitedHardyWaveletL2] with lam h2
    by_cases hm : lam ∈ Ioo (1 : ℝ) 2
    · have hi : lam ∈ Ioi (0 : ℝ) := zero_lt_one.trans hm.1
      simp [indicator_of_mem hm, indicator_of_mem hi, h2]
    · by_cases hi : lam ∈ Ioi (0 : ℝ)
      · simp [indicator_of_notMem hm, indicator_of_mem hi, h2]
      · simp [indicator_of_notMem hm, indicator_of_notMem hi]
  have hne_sym : symmetricBandlimitedWaveletL2 ≠ 0 := by
    intro h0
    have hp := congrArg (Lp.paleyWienerProj (Ioi (0 : ℝ))) h0
    rw [symmetricBandlimitedWaveletL2, map_add, map_zero,
      Lp.paleyWienerProj_eq_self_iff.mpr
        (Lp.mem_paleyWienerSubmodule.mp bandlimitedHardyWaveletL2_mem_hardySpaceL2)] at hp
    have hrefl_orth : reflectionL2 bandlimitedHardyWaveletL2 ∈ hardySpaceL2ᗮ := by
      rw [← antiHardySpaceL2_eq_hardySpaceL2_orthogonal,
        mem_antiHardySpaceL2_iff_fourier_mem_negFreqL2, fourier_reflectionL2,
        reflectionL2_mem_negFreqL2_iff]
      exact mem_hardySpaceL2_iff_fourier_mem_posFreqL2.mp
        bandlimitedHardyWaveletL2_mem_hardySpaceL2
    have hp_zero : Lp.paleyWienerProj (Ioi (0 : ℝ))
        (reflectionL2 bandlimitedHardyWaveletL2) = 0 := by
      rw [Lp.paleyWienerProj_def]
      exact hardySpaceL2.starProjection_apply_eq_zero_iff.mpr hrefl_orth
    rw [hp_zero, add_zero] at hp
    exact hne_b hp
  have hpos_sym : 0 < calderonPosConst symmetricBandlimitedWaveletL2 := hpos_eq.symm ▸ hpos_b
  have hfin_sym : calderonPosConst symmetricBandlimitedWaveletL2 < ∞ := hpos_eq.symm ▸ hfin_b
  have heq_sym : calderonPosConst symmetricBandlimitedWaveletL2 =
      calderonNegConst symmetricBandlimitedWaveletL2 := hpos_eq.trans hneg_eq.symm
  exact ⟨isAdmissibleWavelet_affQuasiRegL2_of_calderon hne_sym hfin_sym (heq_sym ▸ hfin_sym),
    hpos_sym, hfin_sym,
    lintegral_waveletTransform_affQuasiRegL2_isometry_of_eq_calderon hfin_sym heq_sym⟩

/-! ### Section 8.3: Example 8.3 & Corollary 8.10 — Hardy Norm (`eq:Hardy-norm-Aff`) -/

/-- **Equation (8.2) (`eq:Hardy-norm-Aff`, `epal-real-complex-tech.tex:2469-2472`)**:
Upper-half-plane Hardy $p$-norm
$\|u\|_p = \sup_{a > 0} \left(\int_{-\infty}^\infty \|u(a, b)\|_e^p\,\frac{db}{a}\right)^{1/p}$
on functions $u : \mathrm{Aff} \to \mathbb{C}$. -/
def hardyUpperHalfPlaneNorm (p : ℝ) (u : AffGroup → ℂ) : ℝ≥0∞ :=
  ⨆ a : {a : ℝ // 0 < a},
    (∫⁻ b : ℝ, ‖u ⟨a.1, a.2, b⟩‖ₑ ^ p / ENNReal.ofReal a.1 ∂volume) ^ (1 / p)

/-- Upper-half-plane Hardy $H^2$-norm $\|u\|_2$ (`eq:Hardy-norm-Aff`, `co:analytic-extension`). -/
def hardyUpperHalfPlaneNorm2 (u : AffGroup → ℂ) : ℝ≥0∞ :=
  hardyUpperHalfPlaneNorm 2 u

/-- Left-invariance of `hardyUpperHalfPlaneNorm` under `leftRegularFun g₀` for every $p > 0$ and
measurable $u : \mathrm{Aff} \to \mathbb{C}$ (Proposition 8.1(2) & Example 8.3). -/
theorem hardyUpperHalfPlaneNorm_leftRegularFun {p : ℝ} {u : AffGroup → ℂ} (hu : Measurable u)
    (g₀ : AffGroup) :
    hardyUpperHalfPlaneNorm p (leftRegularFun g₀ u) = hardyUpperHalfPlaneNorm p u := by
  unfold hardyUpperHalfPlaneNorm
  let e : {a : ℝ // 0 < a} ≃ {a : ℝ // 0 < a} :=
    { toFun := fun a ↦ ⟨a.1 / g₀.scale, div_pos a.2 g₀.scale_pos⟩
      invFun := fun y ↦ ⟨y.1 * g₀.scale, mul_pos y.2 g₀.scale_pos⟩
      left_inv := fun a ↦ Subtype.ext (div_mul_cancel₀ a.1 g₀.scale_ne_zero)
      right_inv := fun y ↦ Subtype.ext (mul_div_cancel_right₀ y.1 g₀.scale_ne_zero) }
  conv_rhs =>
    rw [← e.iSup_comp (g := fun y : {a : ℝ // 0 < a} ↦
      (∫⁻ b : ℝ, ‖u ⟨y.1, y.2, b⟩‖ₑ ^ p / ENNReal.ofReal y.1 ∂volume) ^ (1 / p))]
  refine iSup_congr fun a ↦ ?_
  congr 1
  have ha' : 0 < a.1 / g₀.scale := div_pos a.2 g₀.scale_pos
  have hmul_inv : ∀ b : ℝ, g₀⁻¹ * (⟨a.1, a.2, b⟩ : AffGroup) =
      ⟨a.1 / g₀.scale, ha', (b - g₀.shift) / g₀.scale⟩ := fun b ↦ by
    ext
    · simp [div_eq_inv_mul]
    · simp only [AffGroup.mul_shift, AffGroup.inv_scale, AffGroup.inv_shift]
      field_simp [g₀.scale_ne_zero]; ring
  simp_rw [leftRegularFun_apply, hmul_inv]
  let H : ℝ → ℝ≥0∞ := fun y ↦ ‖u ⟨a.1 / g₀.scale, ha', y⟩‖ₑ ^ p
  have hH_meas : Measurable H := by
    have hslice_cont : Continuous fun y : ℝ ↦ (⟨a.1 / g₀.scale, ha', y⟩ : AffGroup) :=
      AffGroup.continuous_mk continuous_const continuous_id fun _ ↦ ha'
    exact ((hu.comp hslice_cont.measurable).eNorm).pow_const p
  have hshift := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun s : ℝ ↦ H (g₀.scale⁻¹ * s) / ENNReal.ofReal a.1) (-g₀.shift)
  simp only [sub_eq_add_neg]
  have hrew : (fun b : ℝ ↦ H ((b + -g₀.shift) / g₀.scale) / ENNReal.ofReal a.1) =
      fun b : ℝ ↦ H (g₀.scale⁻¹ * (b + -g₀.shift)) / ENNReal.ofReal a.1 := by
    ext b; rw [div_eq_inv_mul]
  change (∫⁻ b : ℝ, H ((b + -g₀.shift) / g₀.scale) / ENNReal.ofReal a.1 ∂volume) =
    ∫⁻ b : ℝ, H b / ENNReal.ofReal (a.1 / g₀.scale) ∂volume
  rw [hrew, hshift]
  have hdiv_meas : Measurable fun s : ℝ ↦ H s / ENNReal.ofReal a.1 :=
    hH_meas.div measurable_const
  have hmul := AffGroup.lintegral_real_mul_left (inv_ne_zero g₀.scale_ne_zero) hdiv_meas
  rw [inv_inv, abs_of_pos g₀.scale_pos] at hmul
  rw [hmul, ← lintegral_const_mul _ hdiv_meas]
  refine lintegral_congr fun b ↦ ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, mul_comm (ENNReal.ofReal g₀.scale) (H b),
    mul_assoc]
  congr 1
  have hg_ne : ENNReal.ofReal g₀.scale ≠ 0 := (ENNReal.ofReal_pos.mpr g₀.scale_pos).ne'
  rw [ENNReal.ofReal_div_of_pos g₀.scale_pos,
    ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl hg_ne), div_eq_mul_inv]

private lemma slice_lintegral_eq_norm_of_ae {a : ℝ} (ha : 0 < a) {S : Lp ℂ 2 (volume : Measure ℝ)}
    {u : AffGroup → ℂ}
    (hae : ⇑S =ᵐ[volume] fun b : ℝ ↦ ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * u ⟨a, ha, b⟩) :
    (∫⁻ b : ℝ, ‖u ⟨a, ha, b⟩‖ₑ ^ (2 : ℝ) / ENNReal.ofReal a ∂volume) ^ (1 / (2 : ℝ)) =
      ENNReal.ofReal ‖S‖ := by
  have hcongr : (fun b : ℝ ↦ ‖u ⟨a, ha, b⟩‖ₑ ^ (2 : ℝ) / ENNReal.ofReal a) =ᵐ[volume]
      fun b : ℝ ↦ ‖S b‖ₑ ^ (2 : ℝ) := by
    filter_upwards [hae] with b hb
    rw [hb, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    have hc : ‖((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) = (ENNReal.ofReal a)⁻¹ := by
      have hr_pos : 0 < a ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ha _
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        ENNReal.ofReal_rpow_of_pos hr_pos, ← Real.rpow_mul ha.le]
      norm_num
      rw [Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos ha]
    rw [hc, div_eq_mul_inv, mul_comm]
  have heLp := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable S)
  simp only [ENNReal.toReal_ofNat] at heLp
  rw [lintegral_congr_ae hcongr, ← heLp, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top S).ne]

private lemma norm_poissonSliceL2_le {a : ℝ} (ha : 0 < a) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖poissonSliceL2 ha g‖ ≤ ‖g‖ := by
  rw [poissonSliceL2_def]
  have hiso : ‖(𝓕⁻ ((memLp_exp_damping_mul ha (𝓕 g)).toLp _) : Lp ℂ 2 volume)‖ =
      ‖(memLp_exp_damping_mul ha (𝓕 g)).toLp _‖ :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map _
  rw [hiso, ← Lp.norm_fourier_eq g]
  have hsq_le : ‖(memLp_exp_damping_mul ha (𝓕 g)).toLp
      (fun lam : ℝ ↦ ((Real.exp (-2 * Real.pi * a * |lam|) : ℝ) : ℂ) *
        (𝓕 g : Lp ℂ 2 volume) lam)‖ ^ 2 ≤ ‖(𝓕 g : Lp ℂ 2 volume)‖ ^ 2 := by
    rw [norm_toLp_two_sq]
    have hg_sq : ‖(𝓕 g : Lp ℂ 2 volume)‖ ^ 2 = ∫ lam : ℝ, ‖(𝓕 g : Lp ℂ 2 volume) lam‖ ^ 2 := by
      have hto : (Lp.memLp (𝓕 g : Lp ℂ 2 volume)).toLp _ = (𝓕 g : Lp ℂ 2 volume) :=
        Lp.ext (Lp.memLp (𝓕 g : Lp ℂ 2 volume)).coeFn_toLp
      conv_lhs => rw [← hto]
      rw [norm_toLp_two_sq]
    rw [hg_sq]
    refine integral_mono ((memLp_exp_damping_mul ha (𝓕 g)).integrable_norm_pow two_ne_zero)
      ((Lp.memLp (𝓕 g : Lp ℂ 2 volume)).integrable_norm_pow two_ne_zero) fun lam ↦ ?_
    dsimp only
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp : Real.exp (-2 * Real.pi * a * |lam|) ≤ 1 := by
      have hprod : 0 ≤ 2 * Real.pi * a * |lam| := by positivity
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hexp_sq : Real.exp (-2 * Real.pi * a * |lam|) ^ 2 ≤ 1 := by
      nlinarith [Real.exp_pos (-2 * Real.pi * a * |lam|), hexp]
    exact (mul_le_mul_of_nonneg_right hexp_sq (sq_nonneg _)).trans_eq (one_mul _)
  nlinarith [norm_nonneg ((memLp_exp_damping_mul ha (𝓕 g)).toLp
    (fun lam : ℝ ↦ ((Real.exp (-2 * Real.pi * a * |lam|) : ℝ) : ℂ) * (𝓕 g : Lp ℂ 2 volume) lam)),
    norm_nonneg (𝓕 g : Lp ℂ 2 volume)]

private lemma iSup_norm_poissonSliceL2 (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (⨆ a : {a : ℝ // 0 < a}, ENNReal.ofReal ‖poissonSliceL2 a.2 g‖) = ENNReal.ofReal ‖g‖ := by
  refine le_antisymm (iSup_le fun a ↦ ENNReal.ofReal_le_ofReal (norm_poissonSliceL2_le a.2 g)) ?_
  have hg_eq : g = MeasureTheory.hilbertTransform (-MeasureTheory.hilbertTransform g) := by
    have hcomp : MeasureTheory.hilbertTransform (MeasureTheory.hilbertTransform g) = -g :=
      DFunLike.congr_fun MeasureTheory.hilbertTransform_comp_hilbertTransform g
    rw [map_neg, hcomp, neg_neg]
  have hlim : Tendsto (fun a : ℝ ↦ if ha : 0 < a then ENNReal.ofReal ‖poissonSliceL2 ha g‖ else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal ‖g‖)) := by
    have ht := tendsto_conjPoissonSliceL2_hilbertTransform (-MeasureTheory.hilbertTransform g)
    rw [← hg_eq] at ht
    have hnorm := (ENNReal.continuous_ofReal.comp continuous_norm).continuousAt.tendsto.comp ht
    refine hnorm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha_pos : 0 < a := ha
    simp only [ha_pos, ↓reduceDIte, Function.comp_apply, conjPoissonSliceL2_def, ← hg_eq]
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha_pos : 0 < a := ha
  simp only [ha_pos, ↓reduceDIte]
  exact le_iSup (fun s : {a : ℝ // 0 < a} ↦ ENNReal.ofReal ‖poissonSliceL2 s.2 g‖) ⟨a, ha_pos⟩

/-- **Example 8.3 (`eq:Hardy-norm-Aff`, `epal-real-complex-tech.tex:2461-2477`)**: For every
$f \in L^2(\mathbb{R})$, the upper-half-plane Hardy $H^2$-norm of its Poisson covariant transform
$\mathcal{W}_p f$ equals $\|f\|_{L^2(\mathbb{R})}$. -/
theorem hardyUpperHalfPlaneNorm2_poissonWaveletL2 (f : Lp ℂ 2 (volume : Measure ℝ)) :
    hardyUpperHalfPlaneNorm2 (waveletTransform affQuasiRegL2 poissonWaveletL2 f) =
      ENNReal.ofReal ‖f‖ := by
  unfold hardyUpperHalfPlaneNorm2 hardyUpperHalfPlaneNorm
  have hcongr : ∀ a : {a : ℝ // 0 < a},
      (∫⁻ b : ℝ,
          ‖waveletTransform affQuasiRegL2 poissonWaveletL2 f ⟨a.1, a.2, b⟩‖ₑ ^ (2 : ℝ) /
            ENNReal.ofReal a.1 ∂volume) ^ (1 / (2 : ℝ)) =
        ENNReal.ofReal ‖poissonSliceL2 a.2 f‖ :=
    fun a ↦ slice_lintegral_eq_norm_of_ae a.2 (coeFn_poissonSliceL2 a.2 f)
  simp_rw [hcongr]
  exact iSup_norm_poissonSliceL2 f

/-- **Corollary 8.10 (`co:analytic-extension`, `epal-real-complex-tech.tex:2666-2690`)**: The
covariant transform $\mathcal{W}_q$ with the conjugate Poisson kernel `conjPoissonWaveletL2`
satisfies $\|\mathcal{W}_q f\|_2 = \|f\|_{L^2(\mathbb{R})}$ for all $f \in L^2(\mathbb{R})$. -/
theorem hardyUpperHalfPlaneNorm2_conjPoissonWaveletL2 (f : Lp ℂ 2 (volume : Measure ℝ)) :
    hardyUpperHalfPlaneNorm2 (waveletTransform affQuasiRegL2 conjPoissonWaveletL2 f) =
      ENNReal.ofReal ‖f‖ := by
  unfold hardyUpperHalfPlaneNorm2 hardyUpperHalfPlaneNorm
  have hcongr : ∀ a : {a : ℝ // 0 < a},
      (∫⁻ b : ℝ,
          ‖waveletTransform affQuasiRegL2 conjPoissonWaveletL2 f ⟨a.1, a.2, b⟩‖ₑ ^ (2 : ℝ) /
            ENNReal.ofReal a.1 ∂volume) ^ (1 / (2 : ℝ)) =
        ENNReal.ofReal ‖conjPoissonSliceL2 a.2 f‖ :=
    fun a ↦ slice_lintegral_eq_norm_of_ae a.2 (coeFn_conjPoissonSliceL2 a.2 f)
  simp_rw [hcongr, conjPoissonSliceL2_def]
  rw [iSup_norm_poissonSliceL2 (MeasureTheory.hilbertTransform f),
    MeasureTheory.norm_hilbertTransform_apply]

/-! ### Section 8.4: Contravariant Transported Seminorms, Boundary Limits, and Carleson Norms -/

/-- **Equation (8.3) (`eq:trans-norm-inverse`, `epal-real-complex-tech.tex:2479-2484`)**: Seminorm
$\|u\|_M := \|\mathcal{M} u\|_V$ transported from $(V, \|\cdot\|)$ to $L$ along a linear
contravariant transform $\mathcal{M} : L \to_l V$. -/
def contravariantSeminorm {𝕜 L V : Type*} [NormedField 𝕜] [AddCommGroup L] [Module 𝕜 L]
    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] (M : L →ₗ[𝕜] V) : Seminorm 𝕜 L :=
  (normSeminorm 𝕜 V).comp M

/-- **Proposition 8.4(1) (`epal-real-complex-tech.tex:2487-2488`)**: $\mathcal{M}$ is
norm-preserving from $(L, \|\cdot\|_M)$ to $(V, \|\cdot\|)$. -/
@[simp]
theorem contravariantSeminorm_apply {𝕜 L V : Type*} [NormedField 𝕜] [AddCommGroup L] [Module 𝕜 L]
    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] (M : L →ₗ[𝕜] V) (u : L) :
    contravariantSeminorm M u = ‖M u‖ := by
  rw [contravariantSeminorm, Seminorm.comp_apply, coe_normSeminorm]

/-- **Proposition 8.4(2) (`epal-real-complex-tech.tex:2489-2494`)**: If $\mathcal{M} \circ
\mathcal{W}_F = c I$ on $V$, then the contravariant seminorm $\|\cdot\|_M$ and covariant
transported norm $\|\cdot\|_F$ on $\mathcal{W}_F(V)$ differ by the constant multiplier $\|c\|$. -/
theorem contravariantSeminorm_comp_covariant {𝕜 G V U : Type*} [NormedField 𝕜] [Inv G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [AddCommGroup U] [Module 𝕜 U]
    (ρ : G → V →ₗ[𝕜] V) (F : V →ₗ[𝕜] U) (M : (G → U) →ₗ[𝕜] V) {c : 𝕜}
    (hcomp : M.comp (covariantTransformLinear ρ F) = c • LinearMap.id) :
    (∀ v : V, contravariantSeminorm M (covariantTransformLinear ρ F v) = ‖c‖ * ‖v‖) ∧
      ∀ (hinj : Function.Injective (covariantTransformLinear ρ F))
        (u : LinearMap.range (covariantTransformLinear ρ F)),
        contravariantSeminorm M u.1 = ‖c‖ * covariantTransportedNorm ρ F hinj u := by
  have hval : ∀ v : V, contravariantSeminorm M (covariantTransformLinear ρ F v) = ‖c‖ * ‖v‖ := by
    intro v
    have hv := LinearMap.congr_fun hcomp v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv
    rw [contravariantSeminorm_apply, hv, norm_smul]
  refine ⟨hval, fun hinj u ↦ ?_⟩
  rcases u with ⟨_, ⟨v, rfl⟩⟩
  rw [hval v, covariantTransportedNorm_apply]

/-- **Example 8.5 (`epal-real-complex-tech.tex:2498-2506`)**: For admissible wavelets $v_0, w_0$ of
an irreducible unitary representation $\rho$, `contravariantSeminorm` of `inverseWaveletL2` on
$\mathcal{W}_{v_0}(H)$ coincides up to a constant factor with $\|v\|_H$ (and hence with the
$L^2(G, \mu)$ Haar norm). -/
theorem contravariantSeminorm_inverseWaveletL2 {G H : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary)
    (hsc : ρ.IsJointlyContinuous) (hirr : ρ.IsTopIrreducible) {v₀ w₀ : H}
    (hv₀ : IsAdmissibleWavelet ρ μ v₀) (hw₀ : IsAdmissibleWavelet ρ μ w₀) :
    ∃ k : ℂ, ∀ v : H,
      contravariantSeminorm (inverseWaveletL2 hρ hsc hirr hw₀).toLinearMap
          (waveletTransformCLM hρ hsc hirr hv₀ v) = ‖k‖ * ‖v‖ := by
  obtain ⟨⟨k, hk, _⟩, _⟩ := inverseWaveletL2_comp_waveletTransformCLM hρ hsc hirr hv₀ hw₀
  refine ⟨k, fun v ↦ ?_⟩
  have hv := DFunLike.congr_fun hk v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at hv
  rw [contravariantSeminorm_apply, ContinuousLinearMap.coe_coe, hv, norm_smul]

/-- **Example 8.6 (`epal-real-complex-tech.tex:2508-2519`)**: For any fiducial functional
$F : \mathcal{B}(\mathbb{R}) \to_L \mathbb{R}$ satisfying the vanishing condition
`eq:zero-limit-fiducial` of Proposition 7.11, taking the non-tangential boundary limit
`limUnder (nontangentialConeFilter t)` on $\mathcal{W}_F(f)$ recovers the supremum norm up to
$|F(1)|$ (and is isometric when $F(1) = \pm 1$). -/
theorem supNorm_nontangentialLimit_covariantTransform_BUC (F : BUCReal →L[ℝ] ℝ)
    (hzero : ∀ f : BUCReal, f.1 0 = 0 →
      Tendsto (fun a : ℝ ↦ if ha : 0 < a then F (affQuasiRegBUC ⟨a⁻¹, inv_pos.mpr ha, 0⟩ f) else 0)
        (𝓝[>] 0) (𝓝 0))
    (f : BUCReal) :
    (⨆ t : ℝ,
      ‖limUnder (nontangentialConeFilter t)
        (covariantTransform (fun g ↦ ⇑(affQuasiRegBUC g)) F f)‖ₑ) =
      ENNReal.ofReal |F oneBUC| * ‖f‖ₑ := by
  have hnt := (tendsto_nontangential_covariantTransform_BUC F hzero).2 f
  have hval : ∀ t : ℝ,
      limUnder (nontangentialConeFilter t)
        (covariantTransform (fun g ↦ ⇑(affQuasiRegBUC g)) F f) =
        F oneBUC * f.1 t := fun t ↦ by
    have : (nontangentialConeFilter t).NeBot := nontangentialConeFilter_neBot t
    exact (hnt t).limUnder_eq
  simp_rw [hval, eNorm_mul, ← ofReal_norm, Real.norm_eq_abs]
  rw [← ENNReal.mul_iSup]
  congr 1
  change (⨆ t : ℝ, ENNReal.ofReal |f.1 t|) = ENNReal.ofReal ‖f.1‖
  refine le_antisymm
    (iSup_le fun t ↦ ENNReal.ofReal_le_ofReal
      (Real.norm_eq_abs (f.1 t) ▸ f.1.norm_coe_le_norm t)) ?_
  rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup_le fun t ↦ ENNReal.ofReal_le_ofReal
        (Real.norm_eq_abs (f.1 t) ▸ f.1.norm_coe_le_norm t)))]
  rw [ENNReal.toReal_ofReal (norm_nonneg f.1)]
  refine (BoundedContinuousFunction.norm_le (ENNReal.toReal_nonneg)).mpr fun t ↦ ?_
  have hle_t := le_iSup (fun s : ℝ ↦ ENNReal.ofReal |f.1 s|) t
  have htop : (⨆ s : ℝ, ENNReal.ofReal |f.1 s|) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup_le fun s ↦ ENNReal.ofReal_le_ofReal
        (Real.norm_eq_abs (f.1 s) ▸ f.1.norm_coe_le_norm s))
  have htr := ENNReal.toReal_mono htop hle_t
  rwa [ENNReal.toReal_ofReal (abs_nonneg _), ← Real.norm_eq_abs] at htr

/-- **Example 8.7 (`epal-real-complex-tech.tex:2524-2545`)**: Carleson square
$Q_{a, b} = (b, b + a) \times (0, a) \subseteq \mathbb{R}^2_+$ associated to $(a, b) \in
\mathrm{Aff}$. -/
def carlesonSquare (g : AffGroup) : Set (ℝ × ℝ) :=
  Ioo g.shift (g.shift + g.scale) ×ˢ Ioo 0 g.scale

/-- Planar upper-half-plane action $[\rho_1^{\mathbb{R}^2_+}(a, b) f](x, y) =
a^{-1} f((x - b) / a, y / a)$ (`epal-real-complex-tech.tex:2528`) and unit-square mother wavelet
$\mathbf{1}_{(0, 1) \times (0, 1)}$. -/
def planarAffQuasiRegOne (g : AffGroup) (f : ℝ × ℝ → ℝ≥0∞) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal g.scale⁻¹ * f ((p.1 - g.shift) / g.scale, p.2 / g.scale)

/-- Planar unit-square mother wavelet $\mathbf{1}_{(0, 1) \times (0, 1)}$
(`epal-real-complex-tech.tex:2528`). -/
def unitSquareWavelet : ℝ × ℝ → ℝ≥0∞ :=
  (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator 1

/-- Pairing any measure $\mu$ on $\mathbb{R}^2$ against `planarAffQuasiRegOne g unitSquareWavelet`
yields the normalized Carleson-square mass $\tilde{\mu}(a, b) = a^{-1} \mu(Q_{a, b})$
(`epal-real-complex-tech.tex:2530-2534`). -/
theorem lintegral_planarAffQuasiRegOne_unitSquare (μ : Measure (ℝ × ℝ)) (g : AffGroup) :
    ∫⁻ p : ℝ × ℝ, planarAffQuasiRegOne g unitSquareWavelet p ∂μ =
      ENNReal.ofReal g.scale⁻¹ * μ (carlesonSquare g) := by
  have hm_sq : MeasurableSet (carlesonSquare g) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hcongr : (fun p : ℝ × ℝ ↦ planarAffQuasiRegOne g unitSquareWavelet p) =
      (carlesonSquare g).indicator fun _ ↦ ENNReal.ofReal g.scale⁻¹ := by
    ext p
    unfold planarAffQuasiRegOne unitSquareWavelet carlesonSquare
    have hmem : ((p.1 - g.shift) / g.scale, p.2 / g.scale) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ↔
        p ∈ Ioo g.shift (g.shift + g.scale) ×ˢ Ioo 0 g.scale := by
      simp only [mem_prod, mem_Ioo, div_pos_iff_of_pos_right g.scale_pos, div_lt_one g.scale_pos]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
    by_cases hp : p ∈ Ioo g.shift (g.shift + g.scale) ×ˢ Ioo 0 g.scale
    · rw [indicator_of_mem (hmem.mpr hp), indicator_of_mem hp, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem (mt hmem.mp hp), indicator_of_notMem hp, mul_zero]
  rw [hcongr, lintegral_indicator hm_sq, setLIntegral_const]

/-- **Carleson norm** $\|\mu\|_{\mathcal{C}} = \sup_{(a, b) \in \mathrm{Aff}} a^{-1} \mu(Q_{a, b})$
transported from $L^\infty(\mathrm{Aff})$ (`epal-real-complex-tech.tex:2535-2542`). -/
def carlesonMeasureNorm (μ : Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  ⨆ g : AffGroup, ENNReal.ofReal g.scale⁻¹ * μ (carlesonSquare g)

/-- Carleson measure predicate (`epal-real-complex-tech.tex:2535-2538`): boundedness of
$(a, b) \mapsto a^{-1} \mu(Q_{a, b})$ on `AffGroup`. -/
def IsCarlesonMeasure (μ : Measure (ℝ × ℝ)) : Prop :=
  carlesonMeasureNorm μ < ∞

theorem carlesonMeasureNorm_eq_iSup_covariant (μ : Measure (ℝ × ℝ)) :
    carlesonMeasureNorm μ =
      ⨆ g : AffGroup, ∫⁻ p : ℝ × ℝ, planarAffQuasiRegOne g unitSquareWavelet p ∂μ := by
  unfold carlesonMeasureNorm
  simp_rw [lintegral_planarAffQuasiRegOne_unitSquare]

/-! ### Section 8.5: Proposition 8.8 (`pr:isometry-relation`) & Corollary 8.9 (Orthogonality) -/

/-- **Proposition 8.8 (`pr:isometry-relation`, `eq:unitarity-property`,
`epal-real-complex-tech.tex:2551-2583`)**: Let $\mathcal{W}_1, \mathcal{W}_2 : V \to_l L$ be two
linear covariant transforms (in particular, with common range $W = \mathcal{W}_1(V) =
\mathcal{W}_2(V)$) and $\mathcal{M} : L \to_l V$ a contravariant transform satisfying
$\mathcal{M} \circ \mathcal{W}_1 = c_1 I$ and $\mathcal{M} \circ \mathcal{W}_2 = c_2 I$. Then
$\|\mathcal{W}_1 v_1 + \mathcal{W}_2 v_2\|_M = \|c_1 v_1 + c_2 v_2\|$ for all $v_1, v_2 \in V$. -/
theorem contravariantSeminorm_add_covariant {𝕜 V L : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [AddCommGroup L] [Module 𝕜 L]
    (W₁ W₂ : V →ₗ[𝕜] L) (M : L →ₗ[𝕜] V) {c₁ c₂ : 𝕜}
    (h₁ : M.comp W₁ = c₁ • LinearMap.id) (h₂ : M.comp W₂ = c₂ • LinearMap.id) (v₁ v₂ : V) :
    contravariantSeminorm M (W₁ v₁ + W₂ v₂) = ‖c₁ • v₁ + c₂ • v₂‖ := by
  have hv₁ := LinearMap.congr_fun h₁ v₁
  have hv₂ := LinearMap.congr_fun h₂ v₂
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv₁ hv₂
  rw [contravariantSeminorm_apply, map_add, hv₁, hv₂]

/-- Explicit fiducial specialization of Proposition 8.8 (`pr:isometry-relation`) to two fiducial
operators $F_1, F_2 : V \to_l U$ sharing the same image space $\mathcal{W}_{F_1}(V) =
\mathcal{W}_{F_2}(V)$. -/
theorem contravariantSeminorm_add_covariant_on_commonRange {𝕜 G V U : Type*} [NormedField 𝕜]
    [Group G] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
    [AddCommGroup U] [Module 𝕜 U] (ρ : ContRepresentation 𝕜 G V) (F₁ F₂ : V →ₗ[𝕜] U)
    (hrange : LinearMap.range (covariantTransformLinear (fun g ↦ (ρ g).toLinearMap) F₁) =
      LinearMap.range (covariantTransformLinear (fun g ↦ (ρ g).toLinearMap) F₂))
    (M : LinearMap.range (covariantTransformLinear (fun g ↦ (ρ g).toLinearMap) F₁) →ₗ[𝕜] V)
    {c₁ c₂ : 𝕜}
    (h₁ : ∀ v : V, M ⟨covariantTransformLinear (fun g ↦ (ρ g).toLinearMap) F₁ v, ⟨v, rfl⟩⟩ =
      c₁ • v)
    (h₂ : ∀ v : V, M ⟨covariantTransformLinear (fun g ↦ (ρ g).toLinearMap) F₂ v,
      hrange.symm ▸ ⟨v, rfl⟩⟩ = c₂ • v)
    (v₁ v₂ : V) :
    let u₁ : LinearMap.range (covariantTransformLinear (fun g ↦ (ρ g).toLinearMap) F₁) :=
      ⟨covariantTransformLinear (fun g ↦ (ρ g).toLinearMap) F₁ v₁, ⟨v₁, rfl⟩⟩
    let u₂ : LinearMap.range (covariantTransformLinear (fun g ↦ (ρ g).toLinearMap) F₁) :=
      ⟨covariantTransformLinear (fun g ↦ (ρ g).toLinearMap) F₂ v₂, hrange.symm ▸ ⟨v₂, rfl⟩⟩
    contravariantSeminorm M (u₁ + u₂) = ‖c₁ • v₁ + c₂ • v₂‖ := by
  intro u₁ u₂
  rw [contravariantSeminorm_apply, map_add, h₁ v₁, h₂ v₂]

/-- **Corollary 8.9 — Wavelet Orthogonality Relation (`eq:orthogonality-wavelets`,
`epal-real-complex-tech.tex:2585-2616`, `AliAntGaz00` Thm. 8.2.1)**: Let $\rho$ be a strongly
continuous, topologically irreducible unitary representation of $G$ on a nontrivial Hilbert space
$H$ with left Haar measure $\mu$. For any two admissible mother wavelets $f, f' \in H$, there
exists a unique scalar $c \in \mathbb{C}$ such that for all $v, v' \in H$,
$\int_G (\mathcal{W}_f^\rho v)(g) \overline{(\mathcal{W}_{f'}^\rho v')(g)}\,d\mu(g) =
c \⟪v', v\⟫_{\mathbb{C}}$. -/
theorem wavelet_orthogonality_relation {G H : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary)
    (hsc : ρ.IsJointlyContinuous) (hirr : ρ.IsTopIrreducible) {f f' : H}
    (hf : IsAdmissibleWavelet ρ μ f) (hf' : IsAdmissibleWavelet ρ μ f') :
    ∃! c : ℂ, ∀ v v' : H,
      ∫ g : G, waveletTransform ρ f v g * star (waveletTransform ρ f' v' g) ∂μ =
        c * ⟪v', v⟫_ℂ := by
  obtain ⟨⟨c, hc_op, hc_uniq⟩, _⟩ :=
    inverseWaveletL2_comp_waveletTransformCLM hρ hsc hirr hf hf'
  have hident : ∀ (k : ℂ),
      ((inverseWaveletL2 hρ hsc hirr hf').comp (waveletTransformCLM hρ hsc hirr hf) =
        k • ContinuousLinearMap.id ℂ H) ↔
      (∀ v v' : H,
        ∫ g : G, waveletTransform ρ f v g * star (waveletTransform ρ f' v' g) ∂μ =
          k * ⟪v', v⟫_ℂ) := by
    intro k
    have hint_eq : ∀ v v' : H,
        ∫ g : G, waveletTransform ρ f v g * star (waveletTransform ρ f' v' g) ∂μ =
          ⟪v', ((inverseWaveletL2 hρ hsc hirr hf').comp
            (waveletTransformCLM hρ hsc hirr hf)) v⟫_ℂ := by
      intro v v'
      rw [ContinuousLinearMap.comp_apply, inverseWaveletL2_def,
        ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_waveletTransformCLM hρ hsc hirr hf v,
        coeFn_waveletTransformCLM hρ hsc hirr hf' v'] with g hg hg'
      rw [RCLike.inner_apply, hg, hg', starRingEnd_apply, mul_comm]
    constructor
    · intro h_op v v'
      rw [hint_eq v v', h_op, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
    · intro h_int
      ext v
      refine ext_inner_left ℂ fun v' ↦ ?_
      rw [← hint_eq v v', h_int v v', smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
  exact ⟨c, (hident c).mp hc_op, fun k hk ↦ hc_uniq k ((hident k).mpr hk)⟩

/-- Canonical wavelet orthogonality constant $c(f', f) \in \mathbb{C}$ associated to admissible
mother wavelets $f, f' \in H$ (`eq:orthogonality-wavelets`). -/
def waveletOrthogonalityConst {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (hirr : ρ.IsTopIrreducible) {f f' : H} (hf : IsAdmissibleWavelet ρ μ f)
    (hf' : IsAdmissibleWavelet ρ μ f') : ℂ :=
  Classical.choose (wavelet_orthogonality_relation hρ hsc hirr hf hf')

theorem integral_waveletTransform_mul_star_eq {G H : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary)
    (hsc : ρ.IsJointlyContinuous) (hirr : ρ.IsTopIrreducible) {f f' : H}
    (hf : IsAdmissibleWavelet ρ μ f) (hf' : IsAdmissibleWavelet ρ μ f') (v v' : H) :
    ∫ g : G, waveletTransform ρ f v g * star (waveletTransform ρ f' v' g) ∂μ =
      waveletOrthogonalityConst hρ hsc hirr hf hf' * ⟪v', v⟫_ℂ :=
  (Classical.choose_spec (wavelet_orthogonality_relation hρ hsc hirr hf hf')).1 v v'

/-- Conjugate symmetry and diagonal positivity of `waveletOrthogonalityConst`
(`eq:orthogonality-wavelets`). -/
theorem waveletOrthogonalityConst_self_and_symm {G H : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary)
    (hsc : ρ.IsJointlyContinuous) (hirr : ρ.IsTopIrreducible) {f f' : H}
    (hf : IsAdmissibleWavelet ρ μ f) (hf' : IsAdmissibleWavelet ρ μ f') :
    waveletOrthogonalityConst hρ hsc hirr hf hf =
        (waveletDufloMooreConst hρ hsc hirr hf : ℂ) ∧
      waveletOrthogonalityConst hρ hsc hirr hf' hf =
        star (waveletOrthogonalityConst hρ hsc hirr hf hf') := by
  have : Nontrivial H := (ContRepresentation.isTopIrreducible_iff.mp hirr).1
  obtain ⟨u, hu_ne⟩ := exists_ne (0 : H)
  have hu_inner_ne : ⟪u, u⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hu_ne
  constructor
  · have h1 := integral_waveletTransform_mul_star_eq hρ hsc hirr hf hf u u
    have hcongr : (fun g : G ↦ waveletTransform ρ f u g * star (waveletTransform ρ f u g)) =
        fun g : G ↦ ((‖waveletTransform ρ f u g‖ ^ 2 : ℝ) : ℂ) := by
      ext g
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hcongr] at h1
    have hint_sq := (memLp_and_integral_waveletTransform_eq hρ hsc hirr hf u).1.integrable_norm_pow
      two_ne_zero
    have hreal := Complex.ofRealCLM.integral_comp_comm hint_sq
    change ∫ g : G, ((‖waveletTransform ρ f u g‖ ^ 2 : ℝ) : ℂ) ∂μ =
      ((∫ g : G, ‖waveletTransform ρ f u g‖ ^ 2 ∂μ : ℝ) : ℂ) at hreal
    rw [hreal, (memLp_and_integral_waveletTransform_eq hρ hsc hirr hf u).2,
      Complex.ofReal_mul, Complex.ofReal_pow, inner_self_eq_norm_sq_to_K] at h1
    have hn_ne : (‖u‖ : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu_ne))
    exact mul_right_cancel₀ hn_ne h1.symm
  · have h1 := integral_waveletTransform_mul_star_eq hρ hsc hirr hf' hf u u
    have h2 := congrArg star (integral_waveletTransform_mul_star_eq hρ hsc hirr hf hf' u u)
    have hstar_int : star (∫ g : G, waveletTransform ρ f u g *
          star (waveletTransform ρ f' u g) ∂μ) =
        ∫ g : G, waveletTransform ρ f' u g * star (waveletTransform ρ f u g) ∂μ := by
      rw [RCLike.star_def, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      dsimp only
      rw [map_mul, ← RCLike.star_def, star_star, RCLike.star_def, mul_comm]
    rw [hstar_int, star_mul', RCLike.star_def, inner_conj_symm] at h2
    exact mul_right_cancel₀ hu_inner_ne (h1.symm.trans h2)

/-- **Sesquilinearity of the wavelet orthogonality constant (`epal-real-complex-tech.tex:2594`)**:
`waveletOrthogonalityConst` is $\mathbb{C}$-linear in $f'$ and conjugate-linear in $f$ across all
admissible linear combinations. -/
theorem waveletOrthogonalityConst_sesquilinear {G H : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary)
    (hsc : ρ.IsJointlyContinuous) (hirr : ρ.IsTopIrreducible) {f f₁' f₂' : H} {a b : ℂ}
    (hf : IsAdmissibleWavelet ρ μ f) (hf₁' : IsAdmissibleWavelet ρ μ f₁')
    (hf₂' : IsAdmissibleWavelet ρ μ f₂')
    (hcomb : IsAdmissibleWavelet ρ μ (a • f₁' + b • f₂')) :
    waveletOrthogonalityConst hρ hsc hirr hf hcomb =
      a * waveletOrthogonalityConst hρ hsc hirr hf hf₁' +
        b * waveletOrthogonalityConst hρ hsc hirr hf hf₂' := by
  have : Nontrivial H := (ContRepresentation.isTopIrreducible_iff.mp hirr).1
  obtain ⟨u, hu_ne⟩ := exists_ne (0 : H)
  have hu_inner_ne : ⟪u, u⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hu_ne
  have h_lhs := integral_waveletTransform_mul_star_eq hρ hsc hirr hf hcomb u u
  have h_1 := integral_waveletTransform_mul_star_eq hρ hsc hirr hf hf₁' u u
  have h_2 := integral_waveletTransform_mul_star_eq hρ hsc hirr hf hf₂' u u
  have hfun : (fun g : G ↦ waveletTransform ρ f u g *
        star (waveletTransform ρ (a • f₁' + b • f₂') u g)) =
      fun g : G ↦ a * (waveletTransform ρ f u g * star (waveletTransform ρ f₁' u g)) +
        b * (waveletTransform ρ f u g * star (waveletTransform ρ f₂' u g)) := by
    ext g
    simp only [waveletTransform_def, inner_add_left, inner_smul_left, star_add, star_mul',
      RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hint₁ : Integrable
      (fun g : G ↦ waveletTransform ρ f u g * star (waveletTransform ρ f₁' u g)) μ := by
    have hm := (memLp_and_integral_waveletTransform_eq hρ hsc hirr hf u).1.integrable_mul
      (memLp_and_integral_waveletTransform_eq hρ hsc hirr hf₁' u).1.star
    exact hm
  have hint₂ : Integrable
      (fun g : G ↦ waveletTransform ρ f u g * star (waveletTransform ρ f₂' u g)) μ :=
    (memLp_and_integral_waveletTransform_eq hρ hsc hirr hf u).1.integrable_mul
      (memLp_and_integral_waveletTransform_eq hρ hsc hirr hf₂' u).1.star
  rw [hfun, integral_add (hint₁.const_mul a) (hint₂.const_mul b),
    integral_const_mul, integral_const_mul, h_1, h_2] at h_lhs
  have hrhs : a * (waveletOrthogonalityConst hρ hsc hirr hf hf₁' * ⟪u, u⟫_ℂ) +
      b * (waveletOrthogonalityConst hρ hsc hirr hf hf₂' * ⟪u, u⟫_ℂ) =
      (a * waveletOrthogonalityConst hρ hsc hirr hf hf₁' +
        b * waveletOrthogonalityConst hρ hsc hirr hf hf₂') * ⟪u, u⟫_ℂ := by ring
  rw [hrhs] at h_lhs
  exact mul_right_cancel₀ hu_inner_ne h_lhs.symm

/-! ### Section 8.6: Unconditional Joint Non-Vacuity Witnesses -/

/-- Unconditional joint non-vacuity witness for generalized Hardy spaces (`de:hardy-space`):
`hardySpaceL2` is simultaneously a proper, nontrivial, irreducible, and primary generalized Hardy
subspace of $L^2(\mathbb{R})$ under `affQuasiRegL2`. -/
theorem non_vacuous_hardy_subspaces :
    IsIrreducibleHardySubspace affQuasiRegL2 hardySpaceL2 ∧
      IsPrimaryHardySubspace affQuasiRegL2 hardySpaceL2 ∧
      hardySpaceL2 ≠ ⊥ ∧ hardySpaceL2 ≠ ⊤ := by
  refine ⟨isIrreducibleHardySubspace_hardySpaceL2,
    isIrreducibleHardySubspace_hardySpaceL2.isPrimaryHardySubspace, ?_, ?_⟩
  · intro hbot
    have := nontrivial_hardySpaceL2
    obtain ⟨u, hu⟩ := exists_ne (0 : hardySpaceL2)
    have hm : u.1 ∈ (⊥ : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))) := hbot ▸ u.2
    exact hu (Subtype.ext ((Submodule.mem_bot ℂ).mp hm))
  · intro htop
    have := nontrivial_antiHardySpaceL2
    obtain ⟨u, hu⟩ := exists_ne (0 : antiHardySpaceL2)
    have hmem : u.1 ∈ hardySpaceL2 := by rw [htop]; trivial
    have horth : u.1 ∈ hardySpaceL2ᗮ := by
      rw [← antiHardySpaceL2_eq_hardySpaceL2_orthogonal]; exact u.2
    exact hu (Subtype.ext
      (inner_self_eq_zero.mp (((hardySpaceL2.mem_orthogonal u.1).mp horth) u.1 hmem)))

/-- Unconditional joint non-vacuity witness for `IsAdmissibleWavelet` both on $L^2(\mathbb{R})$
(via `mexicanHatL2` and `symmetricBandlimitedWaveletL2`) and on the topologically irreducible
unitary subrepresentation `affQuasiRegHardyL2` (satisfying all standing hypotheses of Lemma 7.2,
Example 7.4, Example 8.2, and Corollary 8.9). -/
theorem non_vacuous_admissible_wavelets :
    IsAdmissibleWavelet affQuasiRegL2 AffGroup.leftHaar mexicanHatL2 ∧
      ∃ ψ : hardySpaceL2,
        affQuasiRegHardyL2.IsUnitary ∧
          affQuasiRegHardyL2.IsJointlyContinuous ∧
          affQuasiRegHardyL2.IsTopIrreducible ∧
          IsAdmissibleWavelet affQuasiRegHardyL2 AffGroup.leftHaar ψ := by
  refine ⟨isAdmissible_mexicanHatL2,
    ⟨⟨bandlimitedHardyWaveletL2, bandlimitedHardyWaveletL2_mem_hardySpaceL2⟩,
      isUnitary_affQuasiRegHardyL2, isJointlyContinuous_affQuasiRegHardyL2,
      isTopIrreducible_affQuasiRegHardyL2, ?_⟩⟩
  rcases bandlimitedHardyWaveletL2_ne_zero_and_calderon with ⟨hne, _, hfin, _⟩
  have hadm_L2 := isAdmissibleWavelet_affQuasiRegL2_of_hardy
    bandlimitedHardyWaveletL2_mem_hardySpaceL2 hne hfin
  rw [isAdmissibleWavelet_def] at hadm_L2 ⊢
  refine ⟨fun h0 ↦ hne (congrArg Subtype.val h0), ?_⟩
  have heq : waveletTransform affQuasiRegHardyL2
      ⟨bandlimitedHardyWaveletL2, bandlimitedHardyWaveletL2_mem_hardySpaceL2⟩
      ⟨bandlimitedHardyWaveletL2, bandlimitedHardyWaveletL2_mem_hardySpaceL2⟩ =
      waveletTransform affQuasiRegL2 bandlimitedHardyWaveletL2 bandlimitedHardyWaveletL2 := by
    ext g
    rw [waveletTransform_def, waveletTransform_def, Submodule.coe_inner,
      coe_affQuasiRegHardyL2_apply]
  rw [heq]
  exact hadm_L2.2

/-- Unconditional joint non-vacuity witness for `IsLeftInvariantPairing` and `IsCarlesonMeasure`. -/
theorem non_vacuous_left_invariant_pairings_and_carleson :
    IsLeftInvariantPairing (haarPairing AffGroup.leftHaar) ∧
      IsLeftInvariantPairing hardyPairingAff ∧
      IsLeftInvariantPairing (supPairing (G := AffGroup)) ∧
      IsLeftInvariantPairing hardySupPairingAffNN ∧
      ∃ μ : Measure (ℝ × ℝ), μ ≠ 0 ∧ IsCarlesonMeasure μ ∧ carlesonMeasureNorm μ ≠ 0 := by
  refine ⟨isLeftInvariantPairing_haarPairing AffGroup.leftHaar,
    isLeftInvariantPairing_hardyPairingAff,
    isLeftInvariantPairing_supPairing,
    isLeftInvariantPairing_hardySupPairingAffNN,
    Measure.dirac ((1 / 2 : ℝ), (1 / 2 : ℝ)), ?_, ?_, ?_⟩
  · intro h0
    have h1 : (Measure.dirac ((1 / 2 : ℝ), (1 / 2 : ℝ))) univ = 0 := by rw [h0]; simp
    simp at h1
  · unfold IsCarlesonMeasure carlesonMeasureNorm
    refine lt_of_le_of_lt (iSup_le fun g ↦ ?_) (show (2 : ℝ≥0∞) < ∞ from ENNReal.ofNat_lt_top)
    have hm_sq : MeasurableSet (carlesonSquare g) := measurableSet_Ioo.prod measurableSet_Ioo
    rw [Measure.dirac_apply' _ hm_sq]
    by_cases hp : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ carlesonSquare g
    · rw [indicator_of_mem hp, Pi.one_apply, mul_one]
      have hsc_gt : (1 / 2 : ℝ) < g.scale := hp.2.2
      calc
        ENNReal.ofReal g.scale⁻¹ ≤ ENNReal.ofReal ((1 / 2 : ℝ)⁻¹) :=
          ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) hsc_gt.le)
        _ = 2 := by norm_num
    · rw [indicator_of_notMem hp, mul_zero]; exact zero_le
  · unfold carlesonMeasureNorm
    intro h0
    have hg : ENNReal.ofReal (1 : AffGroup).scale⁻¹ *
        (Measure.dirac ((1 / 2 : ℝ), (1 / 2 : ℝ))) (carlesonSquare ⟨1, one_pos, 0⟩) ≤ 0 :=
      (le_iSup (fun g : AffGroup ↦ ENNReal.ofReal g.scale⁻¹ *
        (Measure.dirac ((1 / 2 : ℝ), (1 / 2 : ℝ))) (carlesonSquare g))
        ⟨1, one_pos, 0⟩).trans h0.le
    have hm_sq : MeasurableSet (carlesonSquare ⟨1, one_pos, 0⟩) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    have hmem : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ carlesonSquare ⟨1, one_pos, 0⟩ := by
      simp [carlesonSquare]; norm_num
    rw [Measure.dirac_apply' _ hm_sq, indicator_of_mem hmem] at hg
    simp at hg

/-- Explicit Haar step nucleus $r_0(x) = -\frac{1}{4}\mathbf{1}_{[-1, 0]}(x) +
\frac{1}{4}\mathbf{1}_{(0, 1]}(x)$ (`ex:atomic-decomposition`). -/
def haarNucleusFun : ℝ → ℂ :=
  (Icc (-1 : ℝ) 0).indicator (fun _ ↦ (-4⁻¹ : ℂ)) +
    (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (4⁻¹ : ℂ))

/-- Unconditional joint non-vacuity witness for `IsNucleus` and `IsHardyAtom` with nonzero
$L^1$-norm (`ex:atomic-decomposition`). -/
theorem non_vacuous_nucleus_and_atom :
    AEStronglyMeasurable haarNucleusFun volume ∧
      IsNucleus haarNucleusFun ∧
      (∫ x : ℝ, ‖haarNucleusFun x‖) = 1 / 2 ∧
      ∀ g : AffGroup, IsHardyAtom g (affQuasiRegFun 1 g haarNucleusFun) := by
  have hm : AEStronglyMeasurable haarNucleusFun volume :=
    (stronglyMeasurable_const.indicator measurableSet_Icc).add
      (stronglyMeasurable_const.indicator measurableSet_Ioc) |>.aestronglyMeasurable
  have hdisj : ∀ x : ℝ, ¬ (x ∈ Icc (-1 : ℝ) 0 ∧ x ∈ Ioc (0 : ℝ) 1) :=
    fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h1.2 h2.1
  have hnuc : IsNucleus haarNucleusFun := by
    rw [isNucleus_def]
    refine ⟨fun x hx ↦ ?_, Eventually.of_forall fun x ↦ ?_, ?_⟩
    · have hx₁ : x ∉ Icc (-1 : ℝ) 0 := fun h ↦ hx ⟨h.1, h.2.trans zero_le_one⟩
      have hx₂ : x ∉ Ioc (0 : ℝ) 1 := fun h ↦ hx ⟨(by linarith [h.1]), h.2⟩
      simp [haarNucleusFun, indicator_of_notMem hx₁, indicator_of_notMem hx₂]
    · dsimp only [haarNucleusFun, Pi.add_apply]
      by_cases h1 : x ∈ Icc (-1 : ℝ) 0
      · have h2 : x ∉ Ioc (0 : ℝ) 1 := fun hc ↦ hdisj x ⟨h1, hc⟩
        rw [indicator_of_mem h1, indicator_of_notMem h2, add_zero]; norm_num
      · rw [indicator_of_notMem h1, zero_add]
        by_cases h2 : x ∈ Ioc (0 : ℝ) 1
        · rw [indicator_of_mem h2]; norm_num
        · rw [indicator_of_notMem h2]; norm_num
    · have hi₁ : Integrable ((Icc (-1 : ℝ) 0).indicator fun _ : ℝ ↦ (-4⁻¹ : ℂ)) volume :=
        integrable_indicator_iff measurableSet_Icc |>.mpr
          (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      have hi₂ : Integrable ((Ioc (0 : ℝ) 1).indicator fun _ : ℝ ↦ (4⁻¹ : ℂ)) volume :=
        integrable_indicator_iff measurableSet_Ioc |>.mpr
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      simp_rw [haarNucleusFun, Pi.add_apply]
      rw [integral_add hi₁ hi₂, integral_indicator measurableSet_Icc,
        integral_indicator measurableSet_Ioc, setIntegral_const, setIntegral_const,
        Real.volume_real_Icc_of_le (by norm_num), Real.volume_real_Ioc_of_le zero_le_one]
      simp
  have hnorm_int : (∫ x : ℝ, ‖haarNucleusFun x‖) = 1 / 2 := by
    have hcongr : (fun x : ℝ ↦ ‖haarNucleusFun x‖) =
        (Icc (-1 : ℝ) 1).indicator fun _ ↦ (4⁻¹ : ℝ) := by
      ext x
      dsimp only [haarNucleusFun, Pi.add_apply]
      by_cases h1 : x ∈ Icc (-1 : ℝ) 0
      · have h2 : x ∉ Ioc (0 : ℝ) 1 := fun hc ↦ hdisj x ⟨h1, hc⟩
        have hm11 : x ∈ Icc (-1 : ℝ) 1 := ⟨h1.1, h1.2.trans zero_le_one⟩
        rw [indicator_of_mem h1, indicator_of_notMem h2, indicator_of_mem hm11, add_zero]
        norm_num
      · by_cases h2 : x ∈ Ioc (0 : ℝ) 1
        · have hm11 : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [h2.1], h2.2⟩
          rw [indicator_of_notMem h1, indicator_of_mem h2, indicator_of_mem hm11, zero_add]
          norm_num
        · have hm11 : x ∉ Icc (-1 : ℝ) 1 := fun ⟨ha, hb⟩ ↦ by
            rcases le_or_gt x 0 with hle | hgt
            · exact h1 ⟨ha, hle⟩
            · exact h2 ⟨hgt, hb⟩
          rw [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_notMem hm11, add_zero,
            norm_zero]
    rw [hcongr, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
    norm_num
  exact ⟨hm, hnuc, hnorm_int,
    fun g ↦ (isHardyAtom_affQuasiRegFun_iff_isNucleus g haarNucleusFun).mpr hnuc⟩

end Papers.arxiv_1209_5072

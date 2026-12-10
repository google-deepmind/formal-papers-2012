module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "The Real and Complex
   Techniques in Harmonic Analysis from the Point of View of Covariant Transform",
   arXiv:1209.5072v4, https://arxiv.org/abs/1209.5072. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Papers.arxiv_1209_5072.HardyDecomposition

/-!
# The Covariant Transform, Wavelets, and Calderón Admissibility

This module formalizes the first half of Section 4 (Definition 4.1, Remark 4.2, Examples 4.4–4.5)
of Vladimir V. Kisil, *The Real and Complex Techniques in Harmonic Analysis from the Point of View
of Covariant Transform* (`arXiv:1209.5072v4`).

## Main declarations

* `Papers.arxiv_1209_5072.covariantTransform`,
  `Papers.arxiv_1209_5072.covariantTransformLinear`,
  `Papers.arxiv_1209_5072.covariantTransform_posHomogeneous`: general fiducial covariant
  transform (Definition 4.1, Eq. (4.1)) and positive homogeneity (Remark 4.2).
* `Papers.arxiv_1209_5072.waveletTransform`, `Papers.arxiv_1209_5072.IsAdmissibleWavelet`,
  `Papers.arxiv_1209_5072.admissibleWavelet_norm_sq_pos_and_integrable`: group-theoretical
  wavelet transform (Example 4.4, Eq. (4.2)) and square-integrable admissibility (Eq. (4.3)).
* `Papers.arxiv_1209_5072.calderonPosConst`, `Papers.arxiv_1209_5072.calderonNegConst`,
  `Papers.arxiv_1209_5072.lintegral_waveletTransform_affQuasiRegL2_eq`,
  `Papers.arxiv_1209_5072.isAdmissibleWavelet_affQuasiRegL2_of_calderon`,
  `Papers.arxiv_1209_5072.isAdmissibleWavelet_affQuasiRegL2_of_hardy`,
  `Papers.arxiv_1209_5072.calderonConsts_lt_top_of_integral_eq_zero`,
  `Papers.arxiv_1209_5072.mexicanHatL2`, `Papers.arxiv_1209_5072.isAdmissible_mexicanHatL2`:
  Calderón admissibility on `AffGroup` (Eq. (4.4)), zero-mean sufficiency for decaying wavelets
  (Eq. (4.5)), and the Mexican hat wavelet (Example 4.5).

## Source correspondence

* Section 4.1–4.3 (`epal-real-complex-tech.tex:1057-1215`): Definition 4.1, Remark 4.2,
  Examples 4.4–4.5, and Eqs. (4.1)–(4.5).
-/

public section

noncomputable section

namespace Papers.arxiv_1209_5072

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real FourierTransform ComplexConjugate InnerProductSpace

theorem memLp_two_of_integrable_norm_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hfm : AEStronglyMeasurable f μ)
    (hf : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hfm).mpr hf

theorem memLp_two_of_bdd_integrable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : Integrable f μ) (C : ℝ)
    (hbdd : ∀ x, ‖f x‖ ≤ C) : MemLp f 2 μ := by
  refine memLp_two_of_integrable_norm_sq hf.aestronglyMeasurable ?_
  refine (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.norm.pow 2)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hbdd x) (norm_nonneg _)

/-! ### Section 4.1: Definition 4.1 and Remark 4.2 -/

/-- **Definition 4.1** (`\label{de:covariant-transform}`, `\label{eq:coheret-transf-gen}`): Given a
group action or representation $\rho$ of $G$ on $V$ and a (not necessarily linear) fiducial
operator $F : V \to U$, the **covariant transform** $\mathcal{W}_F^\rho : V \to (G \to U)$ maps
$v \mapsto (g \mapsto F(\rho(g^{-1}) v))$. -/
def covariantTransform {G V U : Type*} [Inv G] (ρ : G → V → V) (F : V → U) (v : V) (g : G) : U :=
  F (ρ g⁻¹ v)

theorem covariantTransform_def {G V U : Type*} [Inv G] (ρ : G → V → V) (F : V → U) (v : V) :
    covariantTransform ρ F v = fun g ↦ F (ρ g⁻¹ v) := by rfl

@[simp, grind =]
theorem covariantTransform_apply {G V U : Type*} [Inv G] (ρ : G → V → V) (F : V → U) (v : V)
    (g : G) : covariantTransform ρ F v g = F (ρ g⁻¹ v) := by rfl

/-- Linear map packaging of `covariantTransform` when each $\rho(g)$ and the fiducial operator
$F$ are $𝕜$-linear. -/
def covariantTransformLinear {𝕜 G V U : Type*} [Semiring 𝕜] [Inv G]
    [AddCommMonoid V] [Module 𝕜 V] [AddCommMonoid U] [Module 𝕜 U]
    (ρ : G → V →ₗ[𝕜] V) (F : V →ₗ[𝕜] U) : V →ₗ[𝕜] (G → U) where
  toFun := covariantTransform (fun g ↦ ρ g) F
  map_add' v₁ v₂ := by ext g; simp [covariantTransform]
  map_smul' c v := by ext g; simp [covariantTransform]

@[simp]
theorem covariantTransformLinear_apply {𝕜 G V U : Type*} [Semiring 𝕜] [Inv G]
    [AddCommMonoid V] [Module 𝕜 V] [AddCommMonoid U] [Module 𝕜 U]
    (ρ : G → V →ₗ[𝕜] V) (F : V →ₗ[𝕜] U) (v : V) (g : G) :
    covariantTransformLinear ρ F v g = F (ρ g⁻¹ v) := by rfl

/-- **Remark 4.2**: If $\rho(g^{-1})$ and $F$ are positively homogeneous ($F(t v) = t F(v)$ for
$t > 0$), then `covariantTransform ρ F` is positively homogeneous
(`epal-real-complex-tech.tex:1088`). -/
theorem covariantTransform_posHomogeneous {G V U : Type*} [Inv G] [SMul ℝ V] [SMul ℝ U]
    (ρ : G → V → V) (F : V → U) {t : ℝ} (ht : 0 < t)
    (hρ : ∀ g : G, ∀ v : V, ρ g (t • v) = t • ρ g v)
    (hF : ∀ s > (0 : ℝ), ∀ v : V, F (s • v) = s • F v) (v : V) (g : G) :
    covariantTransform ρ F (t • v) g = t • covariantTransform ρ F v g := by
  rw [covariantTransform_apply, hρ g⁻¹ v, hF t ht, covariantTransform_apply]

/-! ### Section 4.2: Example 4.4 — Group-Theoretical Wavelet Transform -/

/-- **Example 4.4** (`\label{ex:wavelet}`, `\label{eq:wavelet-transf}`): Wavelet transform
(representation coefficients) $\mathcal{W}_{v_0}^\rho(v)(g) = \⟪v_0, \rho(g^{-1}) v\⟫_{\mathbb{C}}$
associated with mother wavelet $v_0 \in H$. -/
def waveletTransform {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ρ : ContRepresentation ℂ G H) (v₀ v : H) (g : G) : ℂ :=
  ⟪v₀, ρ g⁻¹ v⟫_ℂ

theorem waveletTransform_def {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ρ : ContRepresentation ℂ G H) (v₀ v : H) (g : G) :
    waveletTransform ρ v₀ v g = ⟪v₀, ρ g⁻¹ v⟫_ℂ := by rfl

theorem waveletTransform_eq_covariantTransform {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ρ : ContRepresentation ℂ G H) (v₀ : H) :
    waveletTransform ρ v₀ = covariantTransform (fun g ↦ ρ g) (fun v ↦ ⟪v₀, v⟫_ℂ) := by rfl

/-- **Eq. (4.2)** (`\label{eq:wavelet-transf}`): When $\rho$ is unitary,
$\⟪v_0, \rho(g^{-1}) v\⟫_{\mathbb{C}} = \⟪\rho(g) v_0, v\⟫_{\mathbb{C}}$. -/
theorem waveletTransform_eq_inner_of_isUnitary {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ρ : ContRepresentation ℂ G H}
    (hρ : ρ.IsUnitary) (v₀ v : H) (g : G) :
    waveletTransform ρ v₀ v g = ⟪ρ g v₀, v⟫_ℂ := by
  let L : H →ₗᵢ[ℂ] H :=
    { toLinearMap := (ρ g).toLinearMap
      norm_map' := hρ.norm_map g }
  have hcancel : ρ g (ρ g⁻¹ v) = v := by
    change ((ρ g) * (ρ g⁻¹)) v = v
    rw [← map_mul, mul_inv_cancel, map_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply]
  rw [waveletTransform_def, ← L.inner_map_map v₀ (ρ g⁻¹ v)]
  change ⟪ρ g v₀, ρ g (ρ g⁻¹ v)⟫_ℂ = ⟪ρ g v₀, v⟫_ℂ
  rw [hcancel]

/-- **Eq. (4.3)** (`\label{eq:square-integrable}`): **Admissible mother wavelet**: $v_0 \in H$ is
nonzero and its diagonal matrix coefficient $g \mapsto \⟪v_0, \rho(g^{-1}) v_0\⟫_{\mathbb{C}}$
belongs to $L^2(G, \mu)$. -/
def IsAdmissibleWavelet {G H : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ρ : ContRepresentation ℂ G H) (μ : Measure G)
    (v₀ : H) : Prop :=
  v₀ ≠ 0 ∧ MemLp (waveletTransform ρ v₀ v₀) 2 μ

theorem isAdmissibleWavelet_def {G H : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ρ : ContRepresentation ℂ G H) (μ : Measure G)
    (v₀ : H) :
    IsAdmissibleWavelet ρ μ v₀ ↔ v₀ ≠ 0 ∧ MemLp (waveletTransform ρ v₀ v₀) 2 μ :=
  Iff.rfl

/-- **Eq. (4.3)** (`\label{eq:square-integrable}`): For a strongly continuous unitary
representation on an open-positive measure space $(G, \mu)$, an admissible wavelet satisfies the
strict positivity and finiteness condition
$0 < \int_G |\langle v_0, \rho(g) v_0 \rangle|^2\,d\mu(g) < \infty$. -/
theorem admissibleWavelet_norm_sq_pos_and_integrable {G H : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
    [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {v₀ : H} (hv₀ : IsAdmissibleWavelet ρ μ v₀) :
    0 < ∫ g, ‖waveletTransform ρ v₀ v₀ g‖ ^ 2 ∂μ ∧
      Integrable (fun g ↦ ‖waveletTransform ρ v₀ v₀ g‖ ^ 2) μ := by
  rcases hv₀ with ⟨hne, hmem⟩
  have hint : Integrable (fun g ↦ ‖waveletTransform ρ v₀ v₀ g‖ ^ 2) μ :=
    hmem.integrable_norm_pow two_ne_zero
  refine ⟨?_, hint⟩
  have hcont : Continuous (fun g : G ↦ ‖waveletTransform ρ v₀ v₀ g‖ ^ 2) := by
    have heq : waveletTransform ρ v₀ v₀ = fun g : G ↦ ⟪ρ g v₀, v₀⟫_ℂ :=
      funext fun g ↦ waveletTransform_eq_inner_of_isUnitary hρ v₀ v₀ g
    rw [heq]
    exact (hsc.continuous_inner_apply v₀ v₀).norm.pow 2
  have hone : (0 : ℝ) < ‖waveletTransform ρ v₀ v₀ 1‖ ^ 2 := by
    rw [waveletTransform_def, inv_one, map_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_norm, ← pow_mul]
    exact pow_pos (norm_pos_iff.mpr hne) 4
  have hpos_int := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).not.mpr fun hae0 ↦ by
    have hpt := hcont.ae_eq_iff_eq μ continuous_zero |>.mp hae0
    exact hone.ne' (congrFun hpt 1)
  exact lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hpos_int)

/-! ### Section 4.3: Example 4.5 — Calderón Admissibility and Mexican Hat Wavelet -/

/-- **Eq. (4.4)** (`\label{eq:ax+b-admiss-cond}`): Positive-frequency Calderón integral
$\int_0^\infty \frac{|\hat{v}_0(\lambda)|^2}{\lambda}\,d\lambda \in \mathbb{R}_{\ge 0}^\infty$. -/
def calderonPosConst (v₀ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ≥0∞ :=
  ∫⁻ lam in Ioi (0 : ℝ), ‖(𝓕 v₀ : Lp ℂ 2 volume) lam‖ₑ ^ 2 / ENNReal.ofReal lam ∂volume

theorem calderonPosConst_def (v₀ : Lp ℂ 2 (volume : Measure ℝ)) :
    calderonPosConst v₀ =
      ∫⁻ lam in Ioi (0 : ℝ), ‖(𝓕 v₀ : Lp ℂ 2 volume) lam‖ₑ ^ 2 / ENNReal.ofReal lam ∂volume := by
  rfl

/-- Negative-frequency Calderón integral $\int_{-\infty}^0 \frac{|\hat{v}_0(\lambda)|^2}{-\lambda}
\,d\lambda \in \mathbb{R}_{\ge 0}^\infty$. -/
def calderonNegConst (v₀ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ≥0∞ :=
  ∫⁻ lam in Iio (0 : ℝ), ‖(𝓕 v₀ : Lp ℂ 2 volume) lam‖ₑ ^ 2 / ENNReal.ofReal (-lam) ∂volume

theorem calderonNegConst_def (v₀ : Lp ℂ 2 (volume : Measure ℝ)) :
    calderonNegConst v₀ =
      ∫⁻ lam in Iio (0 : ℝ), ‖(𝓕 v₀ : Lp ℂ 2 volume) lam‖ₑ ^ 2 / ENNReal.ofReal (-lam) ∂volume := by
  rfl

/-- Logarithmic scale change of variables: for $\lambda > 0$ and $\varphi : \mathbb{R} \to
\mathbb{R}_{\ge 0}^\infty$, $\int_{\mathbb{R}}^- \varphi(e^u \lambda)\,du =
\int_{(0, \infty)}^- \varphi(\xi) / \xi\,d\xi$. -/
theorem lintegral_exp_mul_pos {lam : ℝ} (hlam : 0 < lam) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ u : ℝ, φ (Real.exp u * lam) ∂volume =
      ∫⁻ ξ in Ioi (0 : ℝ), φ ξ / ENNReal.ofReal ξ ∂volume := by
  have hshift := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun u : ℝ ↦ φ (Real.exp u)) (Real.log lam)
  have hcongr : (fun u : ℝ ↦ φ (Real.exp (u + Real.log lam))) =
      fun u : ℝ ↦ φ (Real.exp u * lam) := by
    ext u
    rw [Real.exp_add, Real.exp_log hlam]
  rw [hcongr] at hshift
  rw [hshift]
  have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    simp
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt)
    Real.exp_injective.injOn (fun ξ : ℝ ↦ φ ξ / ENNReal.ofReal ξ)
  rw [himg, Measure.restrict_univ] at hjac
  rw [hjac]
  refine lintegral_congr fun u ↦ ?_
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hexp_ne : ENNReal.ofReal (Real.exp u) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hexp_pos
  rw [abs_of_pos hexp_pos, div_eq_mul_inv, ← mul_assoc, mul_comm _ (φ (Real.exp u)), mul_assoc,
    ENNReal.mul_inv_cancel hexp_ne ENNReal.ofReal_ne_top, mul_one]

/-- Logarithmic scale change of variables for negative frequencies $\lambda < 0$. -/
theorem lintegral_exp_mul_neg {lam : ℝ} (hlam : lam < 0) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ u : ℝ, φ (Real.exp u * lam) ∂volume =
      ∫⁻ ξ in Iio (0 : ℝ), φ ξ / ENNReal.ofReal (-ξ) ∂volume := by
  have hpos : 0 < -lam := neg_pos.mpr hlam
  have heq : (fun u : ℝ ↦ φ (Real.exp u * lam)) =
      fun u : ℝ ↦ (fun η : ℝ ↦ φ (-η)) (Real.exp u * (-lam)) := by
    ext u; simp [mul_neg]
  rw [heq, lintegral_exp_mul_pos hpos (fun η ↦ φ (-η))]
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Iio]
  have hm_ind : Measurable ((Iio (0 : ℝ)).indicator fun ξ : ℝ ↦ φ ξ / ENNReal.ofReal (-ξ)) :=
    (hφ.div (ENNReal.measurable_ofReal.comp measurable_neg)).indicator measurableSet_Iio
  have hneg := AffGroup.lintegral_real_mul_left (a := -1) (by norm_num) hm_ind
  simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at hneg
  rw [← hneg]
  refine lintegral_congr fun η ↦ ?_
  by_cases hη : 0 < η
  · have hneg_mem : -η ∈ Iio (0 : ℝ) := neg_lt_zero.mpr hη
    rw [indicator_of_mem hη, indicator_of_mem hneg_mem, neg_neg]
  · have hneg_not : -η ∉ Iio (0 : ℝ) := fun hlt ↦ hη (neg_lt_zero.mp hlt)
    rw [indicator_of_notMem hη, indicator_of_notMem hneg_not]

/-- **Example 4.5, Eq. (4.4)** (`\label{ex:ax+b}`, `\label{eq:ax+b-admiss-cond}`): **Calderón
wavelet energy identity**: For any $v_0, v \in L^2(\mathbb{R})$ with finite positive and negative
Calderón integrals `calderonPosConst v₀ < ∞` and `calderonNegConst v₀ < ∞`, the affine wavelet
transform $\mathcal{W}_{v_0}^{\rho_2} v$ belongs to $L^2(\mathrm{Aff}, dg)$ with squared
$L^2$-norm $C_+(v_0) \|\hat{v}_+\|_2^2 + C_-(v_0) \|\hat{v}_-\|_2^2$. -/
theorem lintegral_waveletTransform_affQuasiRegL2_eq
    (v₀ v : Lp ℂ 2 (volume : Measure ℝ))
    (hpos : calderonPosConst v₀ < ∞) (hneg : calderonNegConst v₀ < ∞) :
    ∫⁻ g : AffGroup, ‖waveletTransform affQuasiRegL2 v₀ v g‖ₑ ^ 2 ∂AffGroup.leftHaar =
      calderonPosConst v₀ * ∫⁻ lam in Ioi (0 : ℝ), ‖(𝓕 v : Lp ℂ 2 volume) lam‖ₑ ^ 2 ∂volume +
        calderonNegConst v₀ *
          ∫⁻ lam in Iio (0 : ℝ), ‖(𝓕 v : Lp ℂ 2 volume) lam‖ₑ ^ 2 ∂volume := by
  let hv₀ : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 v₀
  let hv : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 v
  let w₀ : ℝ → ℂ := (Lp.aestronglyMeasurable hv₀).mk hv₀
  let w : ℝ → ℂ := (Lp.aestronglyMeasurable hv).mk hv
  have hw₀_ae : ⇑hv₀ =ᵐ[volume] w₀ := (Lp.aestronglyMeasurable hv₀).ae_eq_mk
  have hw_ae : ⇑hv =ᵐ[volume] w := (Lp.aestronglyMeasurable hv).ae_eq_mk
  have hw₀_meas : Measurable w₀ := (Lp.aestronglyMeasurable hv₀).stronglyMeasurable_mk.measurable
  have hw_meas : Measurable w := (Lp.aestronglyMeasurable hv).stronglyMeasurable_mk.measurable
  have hcont_wt : Continuous (waveletTransform affQuasiRegL2 v₀ v) := by
    have heq : waveletTransform affQuasiRegL2 v₀ v = fun g ↦ ⟪affQuasiRegL2 g v₀, v⟫_ℂ :=
      funext fun g ↦ waveletTransform_eq_inner_of_isUnitary isUnitary_affQuasiRegL2 v₀ v g
    rw [heq]
    exact isJointlyContinuous_affQuasiRegL2.continuous_inner_apply v₀ v
  rw [AffGroup.lintegral_leftHaar_eq_log _ (hcont_wt.measurable.eNorm.pow_const 2)]
  let Ψ : ℝ → ℝ → ℝ≥0∞ := fun u lam ↦ ‖w₀ (Real.exp u * lam)‖ₑ ^ 2 * ‖w lam‖ₑ ^ 2
  have hΨ_meas : Measurable (Function.uncurry Ψ) := by
    change Measurable fun p : ℝ × ℝ ↦ ‖w₀ (Real.exp p.1 * p.2)‖ₑ ^ 2 * ‖w p.2‖ₑ ^ 2
    fun_prop
  have htonelli : ∫⁻ u : ℝ, ∫⁻ lam : ℝ, Ψ u lam ∂volume ∂volume =
      calderonPosConst v₀ * ∫⁻ lam in Ioi (0 : ℝ), ‖hv lam‖ₑ ^ 2 ∂volume +
        calderonNegConst v₀ * ∫⁻ lam in Iio (0 : ℝ), ‖hv lam‖ₑ ^ 2 ∂volume := by
    rw [lintegral_lintegral_swap hΨ_meas.aemeasurable]
    have hpos_eq : calderonPosConst v₀ =
        ∫⁻ ξ in Ioi (0 : ℝ), ‖w₀ ξ‖ₑ ^ 2 / ENNReal.ofReal ξ ∂volume := by
      unfold calderonPosConst
      refine setLIntegral_congr_fun_ae measurableSet_Ioi ?_
      filter_upwards [hw₀_ae] with ξ hξ _
      simp [hv₀, hξ]
    have hneg_eq : calderonNegConst v₀ =
        ∫⁻ ξ in Iio (0 : ℝ), ‖w₀ ξ‖ₑ ^ 2 / ENNReal.ofReal (-ξ) ∂volume := by
      unfold calderonNegConst
      refine setLIntegral_congr_fun_ae measurableSet_Iio ?_
      filter_upwards [hw₀_ae] with ξ hξ _
      simp [hv₀, hξ]
    have hsplit : ∀ᵐ lam : ℝ ∂volume,
        ∫⁻ u : ℝ, Ψ u lam ∂volume =
          (Ioi (0 : ℝ)).indicator (fun x ↦ calderonPosConst v₀ * ‖hv x‖ₑ ^ 2) lam +
            (Iio (0 : ℝ)).indicator (fun x ↦ calderonNegConst v₀ * ‖hv x‖ₑ ^ 2) lam := by
      have hne0 : ∀ᵐ lam : ℝ ∂(volume : Measure ℝ), lam ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0, hw_ae] with lam hlam0 hw_eq
      dsimp only [Ψ]
      have hm_u : Measurable fun u : ℝ ↦ ‖w₀ (Real.exp u * lam)‖ₑ ^ 2 := by fun_prop
      rw [lintegral_mul_const _ hm_u, ← hw_eq]
      rcases lt_trichotomy lam 0 with hlt | rfl | hgt
      · rw [lintegral_exp_mul_neg hlt (hw₀_meas.eNorm.pow_const 2), ← hneg_eq,
          indicator_of_notMem (not_lt.mpr hlt.le), indicator_of_mem hlt, zero_add]
      · exact (hlam0 rfl).elim
      · rw [lintegral_exp_mul_pos hgt (fun y ↦ ‖w₀ y‖ₑ ^ 2), ← hpos_eq,
          indicator_of_mem hgt, indicator_of_notMem (not_lt.mpr hgt.le), add_zero]
    have hm_hv : AEMeasurable
        ((Ioi (0 : ℝ)).indicator fun x : ℝ ↦ calderonPosConst v₀ * ‖hv x‖ₑ ^ 2) volume :=
      (((Lp.aestronglyMeasurable hv).aemeasurable.eNorm.pow_const 2).const_mul _).indicator
        measurableSet_Ioi
    rw [lintegral_congr_ae hsplit, lintegral_add_left' hm_hv,
      lintegral_indicator measurableSet_Ioi, lintegral_indicator measurableSet_Iio,
      lintegral_const_mul' _ _ (ne_of_lt hpos), lintegral_const_mul' _ _ (ne_of_lt hneg)]
  have htot_lt : ∫⁻ u : ℝ, ∫⁻ lam : ℝ, Ψ u lam ∂volume ∂volume < ∞ := by
    rw [htonelli]
    have hv_lt : ∫⁻ lam : ℝ, ‖hv lam‖ₑ ^ 2 ∂volume < ∞ := by
      have hm := hasFiniteIntegral_iff_eNorm.mp
        ((Lp.memLp hv).integrable_norm_pow two_ne_zero).hasFiniteIntegral
      have heq : (fun lam : ℝ ↦ ‖hv lam‖ₑ ^ 2) = fun lam : ℝ ↦ ‖‖hv lam‖ ^ 2‖ₑ := by
        ext lam
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
          ENNReal.ofReal_pow (norm_nonneg _)]
      rwa [heq]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top hpos ((setLIntegral_le_lintegral _ _).trans_lt hv_lt),
        ENNReal.mul_lt_top hneg ((setLIntegral_le_lintegral _ _).trans_lt hv_lt)⟩
  have hae_u : ∀ᵐ u : ℝ ∂volume, ∫⁻ lam : ℝ, Ψ u lam ∂volume < ∞ :=
    ae_lt_top (Measurable.lintegral_prod_right' hΨ_meas) htot_lt.ne
  have hrow : ∀ᵐ u : ℝ ∂volume,
      ∫⁻ b : ℝ, ENNReal.ofReal (Real.exp (-u)) *
          ‖waveletTransform affQuasiRegL2 v₀ v (AffGroup.logHomeomorph (u, b))‖ₑ ^ 2 ∂volume =
        ∫⁻ lam : ℝ, Ψ u lam ∂volume := by
    filter_upwards [hae_u] with u hu_lt
    let h_u : ℝ → ℂ := fun lam ↦ star (w₀ (Real.exp u * lam)) * w lam
    have hh_u_meas : Measurable h_u := by dsimp only [h_u]; fun_prop
    have hh_u_l2 : MemLp h_u 2 volume := by
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hh_u_meas.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      have hcongr_norm : (fun x : ℝ ↦ ‖h_u x‖ₑ ^ (2 : ℝ)) = fun x : ℝ ↦ Ψ u x := by
        ext x
        dsimp only [h_u, Ψ]
        rw [eNorm_mul, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, mul_pow]
        have hst : ‖star (w₀ (Real.exp u * x))‖ₑ = ‖w₀ (Real.exp u * x)‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, norm_star]
        rw [hst]
      rw [hcongr_norm]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hu_lt.ne
    have hh_u_l1 : Integrable h_u volume := by
      have hm₀ : MemLp (fun lam : ℝ ↦ w₀ (Real.exp u * lam)) 2 volume := by
        have hm := (Lp.memLp (affCoadjointL2 ⟨Real.exp u, Real.exp_pos u, 0⟩ hv₀)).const_smul
          (((Real.exp u ^ (1 / 2 : ℝ))⁻¹ : ℝ) : ℂ)
        refine hm.ae_eq ?_
        filter_upwards [coeFn_affCoadjointL2 ⟨Real.exp u, Real.exp_pos u, 0⟩ hv₀,
          ae_eq_comp_qmp (quasiMeasurePreserving_scaleMul (Real.exp u) (Real.exp_ne_zero u))
            hw₀_ae] with lam h1 h2
        dsimp only [Pi.smul_apply, smul_eq_mul] at h2 ⊢
        rw [h1, ← h2]
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, ← mul_assoc,
          ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.rpow_pos_of_pos (Real.exp_pos u) _).ne',
          Complex.ofReal_one, one_mul]
      exact hm₀.star.integrable_mul ((Lp.memLp hv).ae_eq hw_ae)
    have hwt_b : ∀ b : ℝ,
        waveletTransform affQuasiRegL2 v₀ v (AffGroup.logHomeomorph (u, b)) =
          ((Real.exp u ^ (1 / 2 : ℝ) : ℝ) : ℂ) * 𝓕 h_u (-b) := by
      intro b
      rw [waveletTransform_eq_inner_of_isUnitary isUnitary_affQuasiRegL2,
        ← Lp.inner_fourier_eq, fourier_affQuasiRegL2, L2.inner_def]
      change ∫ lam : ℝ,
          ⟪affCoadjointL2 (AffGroup.logHomeomorph (u, b)) hv₀ lam, hv lam⟫_ℂ =
        ((Real.exp u ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ∫ lam : ℝ, (Real.fourierChar (-inner ℝ lam (-b)) : ℂ) * h_u lam
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_affCoadjointL2 (AffGroup.logHomeomorph (u, b)) hv₀,
        ae_eq_comp_qmp (quasiMeasurePreserving_scaleMul (Real.exp u) (Real.exp_ne_zero u)) hw₀_ae,
        hw_ae] with lam h1 h2 h3
      rw [RCLike.inner_apply, h1, AffGroup.logHomeomorph_scale, AffGroup.logHomeomorph_shift,
        h2, h3, map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hexp : starRingEnd ℂ (-2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (lam : ℂ)) =
          2 * (Real.pi : ℂ) * Complex.I * (b * lam : ℝ) := by
        simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      have hchar : (Real.fourierChar (-inner ℝ lam (-b)) : ℂ) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b * lam : ℝ)) := by
        have hin : -inner ℝ lam (-b) = b * lam := by rw [RCLike.inner_apply, conj_trivial]; ring
        rw [hin, Real.fourierChar_apply]
        congr 1; push_cast; ring
      rw [hexp, hchar]
      dsimp only [h_u]
      change _ = _ * (_ * (starRingEnd ℂ (w₀ (Real.exp u * lam)) * w lam))
      ring
    have hfactor : ∀ b : ℝ, ENNReal.ofReal (Real.exp (-u)) *
        ‖waveletTransform affQuasiRegL2 v₀ v (AffGroup.logHomeomorph (u, b))‖ₑ ^ 2 =
        ‖𝓕 h_u (-b)‖ₑ ^ 2 := by
      intro b
      rw [hwt_b b, eNorm_mul, mul_pow, ← mul_assoc]
      have hc : ‖((Real.exp u ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (Real.exp u) := by
        have hpos_r : 0 < Real.exp u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (Real.exp_pos u) _
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_r,
          ← ENNReal.ofReal_pow hpos_r.le, sq, ← Real.rpow_add (Real.exp_pos u)]
        norm_num
      rw [hc, ← ENNReal.ofReal_mul (Real.exp_nonneg (-u)), ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, ENNReal.ofReal_one, one_mul]
    simp_rw [hfactor]
    have hfour_meas : Measurable fun x : ℝ ↦ ‖𝓕 h_u x‖ₑ ^ 2 :=
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hh_u_l1).measurable.eNorm.pow_const 2
    have hneg_b := AffGroup.lintegral_real_mul_left (a := -1) (by norm_num) hfour_meas
    simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
      at hneg_b
    rw [hneg_b]
    have hplanch : eLpNorm (𝓕 (hh_u_l2.toLp h_u) : Lp ℂ 2 volume) 2 volume =
        eLpNorm (hh_u_l2.toLp h_u) 2 volume := by
      have hn := Lp.norm_fourier_eq (hh_u_l2.toLp h_u)
      have hlt₁ := Lp.eLpNorm_lt_top (𝓕 (hh_u_l2.toLp h_u) : Lp ℂ 2 volume)
      have hlt₂ := Lp.eLpNorm_lt_top (hh_u_l2.toLp h_u)
      rw [Lp.norm_def, Lp.norm_def] at hn
      exact (ENNReal.toReal_eq_toReal_iff' hlt₁.ne hlt₂.ne).mp hn
    have hsq_eq : ∀ f : Lp ℂ 2 (volume : Measure ℝ),
        ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 ∂volume = eLpNorm f 2 volume ^ 2 := fun f ↦ by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable f)]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
      norm_num
    have h_lhs : ∫⁻ x : ℝ, ‖𝓕 h_u x‖ₑ ^ 2 ∂volume =
        ∫⁻ x : ℝ, ‖(𝓕 (hh_u_l2.toLp h_u) : Lp ℂ 2 volume) x‖ₑ ^ 2 ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [hh_u_l1.coeFn_fourier_toLp hh_u_l2] with x hx
      rw [hx]
    have h_rhs : ∫⁻ x : ℝ, ‖(hh_u_l2.toLp h_u) x‖ₑ ^ 2 ∂volume =
        ∫⁻ lam : ℝ, Ψ u lam ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [hh_u_l2.coeFn_toLp] with lam hlam
      rw [hlam]
      dsimp only [h_u, Ψ]
      rw [eNorm_mul, mul_pow]
      have hst : ‖star (w₀ (Real.exp u * lam))‖ₑ = ‖w₀ (Real.exp u * lam)‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, norm_star]
      rw [hst]
    rw [h_lhs, hsq_eq, hplanch, ← hsq_eq, h_rhs]
  rw [lintegral_congr_ae hrow, htonelli]

/-- **Example 4.5** (`\label{ex:ax+b}`, `\label{eq:ax+b-admiss-cond}`): Any nonzero
$v_0 \in L^2(\mathbb{R})$ with `calderonPosConst v₀ < ∞` and `calderonNegConst v₀ < ∞` is an
admissible mother wavelet for `affQuasiRegL2` with respect to `AffGroup.leftHaar`. -/
theorem isAdmissibleWavelet_affQuasiRegL2_of_calderon {v₀ : Lp ℂ 2 (volume : Measure ℝ)}
    (hv₀ : v₀ ≠ 0) (hpos : calderonPosConst v₀ < ∞) (hneg : calderonNegConst v₀ < ∞) :
    IsAdmissibleWavelet affQuasiRegL2 AffGroup.leftHaar v₀ := by
  have hcont_wt : Continuous (waveletTransform affQuasiRegL2 v₀ v₀) := by
    have heq : waveletTransform affQuasiRegL2 v₀ v₀ = fun g ↦ ⟪affQuasiRegL2 g v₀, v₀⟫_ℂ :=
      funext fun g ↦ waveletTransform_eq_inner_of_isUnitary isUnitary_affQuasiRegL2 v₀ v₀ g
    rw [heq]; exact isJointlyContinuous_affQuasiRegL2.continuous_inner_apply v₀ v₀
  refine ⟨hv₀, ?_⟩
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hcont_wt.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hcongr : (fun g : AffGroup ↦ ‖waveletTransform affQuasiRegL2 v₀ v₀ g‖ₑ ^ (2 : ℝ)) =
      fun g : AffGroup ↦ ‖waveletTransform affQuasiRegL2 v₀ v₀ g‖ₑ ^ (2 : ℕ) := by
    ext g; rw [← ENNReal.rpow_natCast _ 2]; norm_cast
  rw [hcongr]
  have hident := lintegral_waveletTransform_affQuasiRegL2_eq v₀ v₀ hpos hneg
  have hv_lt : ∫⁻ lam : ℝ, ‖(𝓕 v₀ : Lp ℂ 2 volume) lam‖ₑ ^ 2 ∂volume < ∞ := by
    have hm := hasFiniteIntegral_iff_eNorm.mp
      ((Lp.memLp (𝓕 v₀ : Lp ℂ 2 volume)).integrable_norm_pow two_ne_zero).hasFiniteIntegral
    have heq : (fun lam : ℝ ↦ ‖(𝓕 v₀ : Lp ℂ 2 volume) lam‖ₑ ^ 2) =
        fun lam : ℝ ↦ ‖‖(𝓕 v₀ : Lp ℂ 2 volume) lam‖ ^ 2‖ₑ := by
      ext lam
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _)]
    rwa [heq]
  have hlt : ∫⁻ g : AffGroup, ‖waveletTransform affQuasiRegL2 v₀ v₀ g‖ₑ ^ 2 ∂AffGroup.leftHaar <
      ∞ := by
    rw [hident]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top hpos ((setLIntegral_le_lintegral _ _).trans_lt hv_lt),
        ENNReal.mul_lt_top hneg ((setLIntegral_le_lintegral _ _).trans_lt hv_lt)⟩
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

/-- **Eq. (4.4)** (`\label{eq:ax+b-admiss-cond}`): For any nonzero $v_0 \in H^2(\mathbb{R})$,
`calderonPosConst v₀ < ∞` alone guarantees admissibility on `AffGroup` because
`calderonNegConst v₀ = 0`. -/
theorem isAdmissibleWavelet_affQuasiRegL2_of_hardy {v₀ : Lp ℂ 2 (volume : Measure ℝ)}
    (hmem : v₀ ∈ hardySpaceL2) (hv₀ : v₀ ≠ 0) (hpos : calderonPosConst v₀ < ∞) :
    IsAdmissibleWavelet affQuasiRegL2 AffGroup.leftHaar v₀ := by
  have hneg0 : calderonNegConst v₀ = 0 := by
    unfold calderonNegConst
    have hpos_freq : ∀ᵐ lam : ℝ ∂volume, lam ≤ 0 → (𝓕 v₀ : Lp ℂ 2 volume) lam = 0 :=
      mem_posFreqL2_iff.mp (mem_hardySpaceL2_iff_fourier_mem_posFreqL2.mp hmem)
    have hae_z : (fun lam : ℝ ↦ ‖(𝓕 v₀ : Lp ℂ 2 volume) lam‖ₑ ^ 2 / ENNReal.ofReal (-lam))
        =ᵐ[volume.restrict (Iio (0 : ℝ))] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Iio,
        hpos_freq.filter_mono ae_restrict_le] with lam hlam hzero
      simp [hzero hlam.le]
    exact (lintegral_congr_ae hae_z).trans lintegral_zero
  exact isAdmissibleWavelet_affQuasiRegL2_of_calderon hv₀ hpos
    (by rw [hneg0]; exact ENNReal.zero_lt_top)

private lemma norm_exp_ofReal_mul_I_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((s : ℂ) * Complex.I)) s := fun s _ ↦ by
    have h1 := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
    simpa [mul_comm] using h1.cexp
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ Complex.I * Complex.exp ((s : ℂ) * Complex.I)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s : ℝ ↦ Complex.I * Complex.exp ((s : ℂ) * Complex.I)) (a := 0) (b := t) (C := 1)
    fun s _ ↦ by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  rwa [hftc, sub_zero, one_mul] at hb

private lemma norm_fourierChar_sub_one_le (x lam : ℝ) :
    ‖(Real.fourierChar (-inner ℝ x lam) : ℂ) - 1‖ ≤ 2 * Real.pi * |lam| * |x| := by
  have hin : -inner ℝ x lam = -(lam * x) := by rw [RCLike.inner_apply, conj_trivial]
  rw [hin, Real.fourierChar_apply]
  have harg : ((2 * Real.pi * -(lam * x) : ℝ) : ℂ) * Complex.I =
      ((-2 * Real.pi * lam * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg]
  have hb := norm_exp_ofReal_mul_I_sub_one_le (-2 * Real.pi * lam * x)
  have habs : |-2 * Real.pi * lam * x| = 2 * Real.pi * |lam| * |x| := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
  rwa [habs] at hb

/-- **Eq. (4.5)** (`\label{eq:admissibility-weaker}`): **Sufficiency of the zero-mean condition**:
If $v \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ satisfies $\int_{\mathbb{R}} |x| \|v(x)\|\,dx <
\infty$ and $\int_{\mathbb{R}} v(x)\,dx = 0$, then both Calderón integrals of $v$ are finite. -/
theorem calderonConsts_lt_top_of_integral_eq_zero {v : ℝ → ℂ} (hv₁ : Integrable v volume)
    (hv₂ : MemLp v 2 volume) (hvx : Integrable (fun x : ℝ ↦ |x| * ‖v x‖) volume)
    (hmean : ∫ x : ℝ, v x = 0) :
    calderonPosConst (hv₂.toLp v) < ∞ ∧ calderonNegConst (hv₂.toLp v) < ∞ := by
  let M : ℝ := 2 * Real.pi * ∫ x : ℝ, |x| * ‖v x‖
  have hlip : ∀ lam : ℝ, ‖𝓕 v lam‖ ≤ M * |lam| := by
    intro lam
    have hrew : 𝓕 v lam = ∫ x : ℝ, ((Real.fourierChar (-inner ℝ x lam) : ℂ) - 1) * v x := by
      have hsub : (fun x : ℝ ↦ ((Real.fourierChar (-inner ℝ x lam) : ℂ) - 1) * v x) =
          fun x : ℝ ↦ (Real.fourierChar (-inner ℝ x lam) : ℂ) * v x - v x := by
        ext x; ring
      have hc_cont : Continuous fun x : ℝ ↦ (Real.fourierChar (-inner ℝ x lam) : ℂ) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)
      have hint_char : Integrable (fun x : ℝ ↦ (Real.fourierChar (-inner ℝ x lam) : ℂ) * v x)
          volume := by
        refine hv₁.norm.mono' (hc_cont.aestronglyMeasurable.mul hv₁.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ ?_)
        rw [norm_mul, Circle.norm_coe, one_mul]
      change (∫ x : ℝ, (Real.fourierChar (-inner ℝ x lam) : ℂ) * v x) = _
      rw [hsub, integral_sub hint_char hv₁, hmean, sub_zero]
    rw [hrew]
    calc
      ‖∫ x : ℝ, ((Real.fourierChar (-inner ℝ x lam) : ℂ) - 1) * v x‖
        ≤ ∫ x : ℝ, ‖((Real.fourierChar (-inner ℝ x lam) : ℂ) - 1) * v x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, (2 * Real.pi * |lam|) * (|x| * ‖v x‖) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hvx.const_mul (2 * Real.pi * |lam|)) (Eventually.of_forall fun x ↦ ?_)
          change ‖((Real.fourierChar (-inner ℝ x lam) : ℂ) - 1) * v x‖ ≤
            (2 * Real.pi * |lam|) * (|x| * ‖v x‖)
          rw [norm_mul]
          calc
            ‖(Real.fourierChar (-inner ℝ x lam) : ℂ) - 1‖ * ‖v x‖
              ≤ (2 * Real.pi * |lam| * |x|) * ‖v x‖ :=
                mul_le_mul_of_nonneg_right (norm_fourierChar_sub_one_le x lam) (norm_nonneg _)
            _ = (2 * Real.pi * |lam|) * (|x| * ‖v x‖) := by ring
      _ = M * |lam| := by rw [integral_const_mul]; ring
  have hfour_ae := hv₁.coeFn_fourier_toLp hv₂
  have hv_four_lt : ∫⁻ lam : ℝ, ‖(𝓕 (hv₂.toLp v) : Lp ℂ 2 volume) lam‖ₑ ^ 2 ∂volume < ∞ := by
    have hm := hasFiniteIntegral_iff_eNorm.mp
      ((Lp.memLp (𝓕 (hv₂.toLp v) : Lp ℂ 2 volume)).integrable_norm_pow
        two_ne_zero).hasFiniteIntegral
    have heq : (fun lam : ℝ ↦ ‖(𝓕 (hv₂.toLp v) : Lp ℂ 2 volume) lam‖ₑ ^ 2) =
        fun lam : ℝ ↦ ‖‖(𝓕 (hv₂.toLp v) : Lp ℂ 2 volume) lam‖ ^ 2‖ₑ := by
      ext lam
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _)]
    rwa [heq]
  constructor
  · unfold calderonPosConst
    have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := by
      ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun hx ↦ le_or_gt x 1 |>.imp (fun hle ↦ ⟨hx, hle⟩) id,
        fun h ↦ h.elim And.left fun hgt ↦ zero_lt_one.trans hgt⟩
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) :=
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂
    rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · have hle₁ : ∫⁻ lam in Ioc (0 : ℝ) 1,
          ‖(𝓕 (hv₂.toLp v) : Lp ℂ 2 volume) lam‖ₑ ^ 2 / ENNReal.ofReal lam ∂volume ≤
          ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (M ^ 2) ∂volume := by
        refine setLIntegral_mono_ae' measurableSet_Ioc ?_
        filter_upwards [ae_of_ae_eq hfour_ae] with lam hlam ⟨h0, h1⟩
        rw [hlam, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_div_of_pos h0]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : ‖𝓕 v lam‖ ^ 2 ≤ (M * lam) ^ 2 := by
          have hb := hlip lam
          rw [abs_of_pos h0] at hb
          exact pow_le_pow_left₀ (norm_nonneg _) hb 2
        calc
          ‖𝓕 v lam‖ ^ 2 / lam ≤ (M * lam) ^ 2 / lam := div_le_div_of_nonneg_right hsq h0.le
          _ = M ^ 2 * lam := by field_simp [h0.ne']
          _ ≤ M ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg M)
          _ = M ^ 2 := mul_one _
      refine hle₁.trans_lt ?_
      rw [setLIntegral_const, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    · have hle₂ : ∫⁻ lam in Ioi (1 : ℝ),
          ‖(𝓕 (hv₂.toLp v) : Lp ℂ 2 volume) lam‖ₑ ^ 2 / ENNReal.ofReal lam ∂volume ≤
          ∫⁻ lam in Ioi (1 : ℝ), ‖(𝓕 (hv₂.toLp v) : Lp ℂ 2 volume) lam‖ₑ ^ 2 ∂volume := by
        refine setLIntegral_mono' measurableSet_Ioi fun lam hlam ↦ ?_
        exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right'
          (by simpa using ENNReal.ofReal_le_ofReal hlam.le))
      exact hle₂.trans_lt ((setLIntegral_le_lintegral _ _).trans_lt hv_four_lt)
  · unfold calderonNegConst
    have hsplit : Iio (0 : ℝ) = Ico (-1 : ℝ) 0 ∪ Iio (-1 : ℝ) := by
      ext x; simp only [mem_Iio, mem_union, mem_Ico]
      exact ⟨fun hx ↦ le_or_gt (-1) x |>.imp (fun hge ↦ ⟨hge, hx⟩) id,
        fun h ↦ h.elim And.right fun hlt ↦ hlt.trans (by norm_num)⟩
    have hdisj : Disjoint (Ico (-1 : ℝ) 0) (Iio (-1 : ℝ)) :=
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ not_lt_of_ge hx₁.1 hx₂
    rw [hsplit, lintegral_union measurableSet_Iio hdisj]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · have hle₁ : ∫⁻ lam in Ico (-1 : ℝ) 0,
          ‖(𝓕 (hv₂.toLp v) : Lp ℂ 2 volume) lam‖ₑ ^ 2 / ENNReal.ofReal (-lam) ∂volume ≤
          ∫⁻ _ in Ico (-1 : ℝ) 0, ENNReal.ofReal (M ^ 2) ∂volume := by
        refine setLIntegral_mono_ae' measurableSet_Ico ?_
        filter_upwards [ae_of_ae_eq hfour_ae] with lam hlam ⟨hm1, h0⟩
        have hpos_neg : 0 < -lam := neg_pos.mpr h0
        rw [hlam, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_div_of_pos hpos_neg]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : ‖𝓕 v lam‖ ^ 2 ≤ (M * (-lam)) ^ 2 := by
          have hb := hlip lam
          rw [abs_of_neg h0] at hb
          exact pow_le_pow_left₀ (norm_nonneg _) hb 2
        calc
          ‖𝓕 v lam‖ ^ 2 / (-lam) ≤ (M * (-lam)) ^ 2 / (-lam) :=
            div_le_div_of_nonneg_right hsq hpos_neg.le
          _ = M ^ 2 * (-lam) := by field_simp [hpos_neg.ne']
          _ ≤ M ^ 2 * 1 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg M)
          _ = M ^ 2 := mul_one _
      refine hle₁.trans_lt ?_
      rw [setLIntegral_const, Real.volume_Ico]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    · have hle₂ : ∫⁻ lam in Iio (-1 : ℝ),
          ‖(𝓕 (hv₂.toLp v) : Lp ℂ 2 volume) lam‖ₑ ^ 2 / ENNReal.ofReal (-lam) ∂volume ≤
          ∫⁻ lam in Iio (-1 : ℝ), ‖(𝓕 (hv₂.toLp v) : Lp ℂ 2 volume) lam‖ₑ ^ 2 ∂volume := by
        refine setLIntegral_mono' measurableSet_Iio fun lam hlam ↦ ?_
        have h1 : (1 : ℝ) ≤ -lam := by linarith [mem_Iio.mp hlam]
        exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right'
          (by simpa using ENNReal.ofReal_le_ofReal h1))
      exact hle₂.trans_lt ((setLIntegral_le_lintegral _ _).trans_lt hv_four_lt)

/-- **Example 4.5** (`\label{ex:ax+b}`): Pointwise **Mexican hat wavelet**
$\psi(x) = (1 - x^2) e^{-x^2 / 2}$. -/
def mexicanHatFun (x : ℝ) : ℂ :=
  (((1 - x ^ 2) * Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ)

private lemma exp_neg_half_sq_le (x : ℝ) :
    (1 + x ^ 2 / 6) ^ 3 * Real.exp (-(x ^ 2 / 2)) ≤ 1 := by
  have h1 : 1 + x ^ 2 / 6 ≤ Real.exp (x ^ 2 / 6) := by
    linarith [Real.add_one_le_exp (x ^ 2 / 6)]
  have hpow : (1 + x ^ 2 / 6) ^ 3 ≤ Real.exp (x ^ 2 / 6) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1 3
  rw [← Real.exp_nat_mul] at hpow
  have hexp_eq : (3 : ℕ) * (x ^ 2 / 6) = x ^ 2 / 2 := by push_cast; ring
  rw [hexp_eq] at hpow
  calc
    (1 + x ^ 2 / 6) ^ 3 * Real.exp (-(x ^ 2 / 2))
      ≤ Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma integrable_mexicanHat_aux :
    Integrable mexicanHatFun volume ∧ MemLp mexicanHatFun 2 volume ∧
      Integrable (fun x : ℝ ↦ |x| * ‖mexicanHatFun x‖) volume := by
  have hbound : ∀ x : ℝ, (1 + |x|) * (1 + x ^ 2) * Real.exp (-(x ^ 2 / 2)) ≤
      432 * (1 + x ^ 2)⁻¹ := by
    intro x
    have hpos : 0 < 1 + x ^ 2 := by positivity
    rw [mul_comm (432 : ℝ), le_inv_mul_iff₀' hpos]
    have hcube := exp_neg_half_sq_le x
    have hpoly : (1 + x ^ 2) * ((1 + |x|) * (1 + x ^ 2)) ≤ 432 * (1 + x ^ 2 / 6) ^ 3 := by
      have habs : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
      have hlhs : (1 + x ^ 2) * ((1 + |x|) * (1 + x ^ 2)) ≤ 2 * (1 + x ^ 2) ^ 3 := by
        have h1 : 1 + |x| ≤ 2 * (1 + x ^ 2) := by linarith [sq_nonneg x]
        calc
          (1 + x ^ 2) * ((1 + |x|) * (1 + x ^ 2))
            ≤ (1 + x ^ 2) * ((2 * (1 + x ^ 2)) * (1 + x ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity))
                (by positivity)
          _ = 2 * (1 + x ^ 2) ^ 3 := by ring
      have hrhs : (1 + x ^ 2) ^ 3 ≤ 216 * (1 + x ^ 2 / 6) ^ 3 := by
        have hbase : 1 + x ^ 2 ≤ 6 * (1 + x ^ 2 / 6) := by linarith
        calc
          (1 + x ^ 2) ^ 3 ≤ (6 * (1 + x ^ 2 / 6)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hbase 3
          _ = 216 * (1 + x ^ 2 / 6) ^ 3 := by ring
      linarith
    calc
      ((1 + |x|) * (1 + x ^ 2) * Real.exp (-(x ^ 2 / 2))) * (1 + x ^ 2)
        = ((1 + x ^ 2) * ((1 + |x|) * (1 + x ^ 2))) * Real.exp (-(x ^ 2 / 2)) := by ring
      _ ≤ (432 * (1 + x ^ 2 / 6) ^ 3) * Real.exp (-(x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
      _ = 432 * ((1 + x ^ 2 / 6) ^ 3 * Real.exp (-(x ^ 2 / 2))) := by ring
      _ ≤ 432 * 1 := mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = 432 := mul_one _
  have hnorm : ∀ x : ℝ, ‖mexicanHatFun x‖ ≤ (1 + x ^ 2) * Real.exp (-(x ^ 2 / 2)) := by
    intro x
    rw [mexicanHatFun, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    exact (abs_sub _ _).trans (by simp [abs_of_nonneg (sq_nonneg x)])
  have hdom := integrable_inv_one_add_sq.const_mul 432
  have hm_cont : Continuous mexicanHatFun := by unfold mexicanHatFun; fun_prop
  have hint₁ : Integrable mexicanHatFun volume := by
    refine hdom.mono' hm_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    calc
      ‖mexicanHatFun x‖ ≤ (1 + x ^ 2) * Real.exp (-(x ^ 2 / 2)) := hnorm x
      _ ≤ (1 + |x|) * ((1 + x ^ 2) * Real.exp (-(x ^ 2 / 2))) :=
          le_mul_of_one_le_left (by positivity) (by linarith [abs_nonneg x])
      _ = (1 + |x|) * (1 + x ^ 2) * Real.exp (-(x ^ 2 / 2)) := by ring
      _ ≤ 432 * (1 + x ^ 2)⁻¹ := hbound x
  have hint_x : Integrable (fun x : ℝ ↦ |x| * ‖mexicanHatFun x‖) volume := by
    refine hdom.mono' (continuous_abs.mul hm_cont.norm).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg x) (norm_nonneg _))]
    calc
      |x| * ‖mexicanHatFun x‖ ≤ |x| * ((1 + x ^ 2) * Real.exp (-(x ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left (hnorm x) (abs_nonneg x)
      _ ≤ (1 + |x|) * ((1 + x ^ 2) * Real.exp (-(x ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 + |x|) * (1 + x ^ 2) * Real.exp (-(x ^ 2 / 2)) := by ring
      _ ≤ 432 * (1 + x ^ 2)⁻¹ := hbound x
  have hbdd : ∀ x : ℝ, ‖mexicanHatFun x‖ ≤ 432 := fun x ↦ by
    have hinv : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
    calc
      ‖mexicanHatFun x‖ ≤ (1 + x ^ 2) * Real.exp (-(x ^ 2 / 2)) := hnorm x
      _ ≤ (1 + |x|) * ((1 + x ^ 2) * Real.exp (-(x ^ 2 / 2))) :=
          le_mul_of_one_le_left (by positivity) (by linarith [abs_nonneg x])
      _ = (1 + |x|) * (1 + x ^ 2) * Real.exp (-(x ^ 2 / 2)) := by ring
      _ ≤ 432 * (1 + x ^ 2)⁻¹ := hbound x
      _ ≤ 432 * 1 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 432 := mul_one _
  exact ⟨hint₁, memLp_two_of_bdd_integrable hint₁ 432 hbdd, hint_x⟩

/-- **Example 4.5** (`\label{ex:ax+b}`): $L^2(\mathbb{R})$ Mexican hat mother wavelet
$\psi(x) = (1 - x^2) e^{-x^2 / 2}$. -/
def mexicanHatL2 : Lp ℂ 2 (volume : Measure ℝ) :=
  integrable_mexicanHat_aux.2.1.toLp mexicanHatFun

/-- **Eq. (4.5)** (`\label{eq:admissibility-weaker}`): The Mexican hat wavelet has zero integral
$\int_{\mathbb{R}} (1 - x^2) e^{-x^2/2}\,dx = 0$. -/
theorem integral_mexicanHatFun_eq_zero : ∫ x : ℝ, mexicanHatFun x = 0 := by
  let F : ℝ → ℝ := fun x ↦ x * Real.exp (-(x ^ 2 / 2))
  let f : ℝ → ℝ := fun x ↦ (1 - x ^ 2) * Real.exp (-(x ^ 2 / 2))
  have hderiv : ∀ x : ℝ, HasDerivAt F (f x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-x) x := by
      refine (((hasDerivAt_pow 2 x).div_const 2).neg).congr_deriv ?_
      ring
    exact ((hasDerivAt_id x).mul h1.exp).congr_deriv (by dsimp only [f, id_eq]; ring)
  have hf_int : Integrable f volume := by
    have hc : Continuous f := by dsimp only [f]; fun_prop
    refine integrable_mexicanHat_aux.1.norm.mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have hn : ‖mexicanHatFun x‖ = ‖f x‖ := by
      change ‖(f x : ℂ)‖ = ‖f x‖
      exact Complex.norm_real (f x)
    rw [hn]
  have hlim_top : Tendsto F atTop (𝓝 0) := by
    have hden_top : Tendsto (fun x : ℝ ↦ 1 + x ^ 2) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    refine squeeze_zero_norm (a := fun x : ℝ ↦ 216 / (1 + x ^ 2)) (fun x ↦ ?_)
      ((tendsto_const_nhds (x := (216 : ℝ))).div_atTop hden_top)
    have hc := exp_neg_half_sq_le x
    have hpos : 0 < 1 + x ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |x| * Real.exp (-(x ^ 2 / 2))
        ≤ ((1 + x ^ 2 / 6) ^ 3 * Real.exp (-(x ^ 2 / 2))) * (216 / (1 + x ^ 2)) := by
          have hpoly : |x| * (1 + x ^ 2) ≤ 216 * (1 + x ^ 2 / 6) ^ 3 := by
            have habs : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
            have hcube : (1 + x ^ 2) ^ 2 ≤ 216 * (1 + x ^ 2 / 6) ^ 3 := by
              have hb : 1 + x ^ 2 ≤ 6 * (1 + x ^ 2 / 6) := by linarith
              nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
            nlinarith [sq_nonneg x]
          rw [mul_div_assoc', le_div_iff₀ hpos]
          calc
            |x| * Real.exp (-(x ^ 2 / 2)) * (1 + x ^ 2)
              = (|x| * (1 + x ^ 2)) * Real.exp (-(x ^ 2 / 2)) := by ring
            _ ≤ (216 * (1 + x ^ 2 / 6) ^ 3) * Real.exp (-(x ^ 2 / 2)) :=
                mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
            _ = (1 + x ^ 2 / 6) ^ 3 * Real.exp (-(x ^ 2 / 2)) * 216 := by ring
      _ ≤ 1 * (216 / (1 + x ^ 2)) :=
          mul_le_mul_of_nonneg_right hc (div_nonneg (by positivity) hpos.le)
      _ = 216 / (1 + x ^ 2) := one_mul _
  have hlim_bot : Tendsto F atBot (𝓝 0) := by
    have hodd : (fun x : ℝ ↦ -F (-x)) = F := by
      ext x; dsimp only [F]; simp [even_two.neg_pow]
    rw [← hodd]
    simpa using (hlim_top.comp tendsto_neg_atBot_atTop).neg
  have hIoi := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (fun x _ ↦ hderiv x)
    hf_int.integrableOn hlim_top
  have hIic := integral_Iic_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (fun x _ ↦ hderiv x)
    hf_int.integrableOn hlim_bot
  have htot : ∫ x : ℝ, f x = (∫ x in Iic (0 : ℝ), f x) + ∫ x in Ioi (0 : ℝ), f x := by
    rw [← compl_Iic, integral_add_compl measurableSet_Iic hf_int]
  have hF0 : F 0 = 0 := by simp [F]
  rw [show mexicanHatFun = fun x ↦ Complex.ofRealCLM (f x) from rfl,
    Complex.ofRealCLM.integral_comp_comm hf_int, htot, hIic, hIoi, hF0]
  simp

/-- **Example 4.5** (`\label{ex:ax+b}`): The Mexican hat wavelet `mexicanHatL2` is an admissible
mother wavelet on `AffGroup`. -/
theorem isAdmissible_mexicanHatL2 :
    IsAdmissibleWavelet affQuasiRegL2 AffGroup.leftHaar mexicanHatL2 := by
  have hne : mexicanHatL2 ≠ 0 := by
    intro h0
    have hcont : Continuous mexicanHatFun := by unfold mexicanHatFun; fun_prop
    have hae : mexicanHatFun =ᵐ[volume] 0 := by
      have hzero : ⇑mexicanHatL2 =ᵐ[volume] (0 : ℝ → ℂ) := by
        rw [h0]; exact Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
      exact integrable_mexicanHat_aux.2.1.coeFn_toLp.symm.trans hzero
    have hpt := hcont.ae_eq_iff_eq volume continuous_zero |>.mp hae
    have hval := congrFun hpt 0
    simp [mexicanHatFun] at hval
  obtain ⟨hpos, hneg⟩ := calderonConsts_lt_top_of_integral_eq_zero
    integrable_mexicanHat_aux.1 integrable_mexicanHat_aux.2.1 integrable_mexicanHat_aux.2.2
    integral_mexicanHatFun_eq_zero
  exact isAdmissibleWavelet_affQuasiRegL2_of_calderon hne hpos hneg

end Papers.arxiv_1209_5072

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Huszár, David Duvenaud,
   "Optimally-Weighted Herding is Bayesian Quadrature", arXiv:1204.1664v3,
   https://arxiv.org/abs/1204.1664. Original paper copyright (c) 2012-2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.PositiveDefinite.CharacteristicKernel
public import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
public import PaperLib.MeasureTheory.OptimalTransport.IntegralProbabilityMetric.Basic

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Maximum Mean Discrepancy and Kernel Herding

Formalization of Sections 1 and 2 of Huszár and Duvenaud (UAI 2012; `arXiv:1204.1664v3`, 2016),
*Optimally-Weighted Herding is Bayesian Quadrature*, built directly on canonical reproducing kernel
Hilbert space (`RKHS ℝ H X ℝ`), kernel mean embedding (`RKHS.featureMap`, `RKHS.meanEmbedding`,
`RKHS.mmd`), integral probability metric (`MeasureTheory.ipmDist`, `MeasureTheory.rkhsUnitBall`),
and characteristic kernel (`MeasureTheory.SignedMeasure.IsCharacteristicKernel`) infrastructure.

## Main declarations

* `Papers.arxiv_1204_1664.scalarKernel`, `Papers.arxiv_1204_1664.featureVec`,
  `Papers.arxiv_1204_1664.meanElement`: scalar kernel `k(x, y) = RKHS.kernel H x y 1`,
  canonical feature map `RKHS.featureMap H`, and Bochner mean element `RKHS.meanEmbedding H`.
* `Papers.arxiv_1204_1664.targetIntegral`, `Papers.arxiv_1204_1664.weightedQuadrature`,
  `Papers.arxiv_1204_1664.empiricalMean`: target expectation `Z_{f,p} = ∫ f dp`, weighted
  quadrature estimator `∑ i, w i * f (x i)`, and uniform empirical mean `N⁻¹ ∑ n, f (x n)`.
* `Papers.arxiv_1204_1664.functionalMMD`, `Papers.arxiv_1204_1664.rkhsSphereMMDSq`,
  `Papers.arxiv_1204_1664.rkhsBallMMDSq`: functional MMD via `MeasureTheory.ipmDist`, squared
  RKHS MMD over the unit sphere and unit ball, equivalence with `RKHS.mmd H p q ^ 2 =
  ‖meanElement H p - meanElement H q‖ ^ 2`, double-integral kernel expansion, and non-vacuous
  characteristic kernel separation on probability measures
  (`mmd_eq_zero_iff_eq_of_isCharacteristicKernel`).
* `Papers.arxiv_1204_1664.weightedMeanElement`, `Papers.arxiv_1204_1664.herdingMeanElement`,
  `Papers.arxiv_1204_1664.weightedMMDSq`, `Papers.arxiv_1204_1664.herdingErrorSq`,
  `Papers.arxiv_1204_1664.herdingError`: weighted and uniform herding mean elements and MMD
  objectives, bridged literally to `TauCeti.Probability.empiricalFiniteMeasure`
  (`herdingError_eq_mmd_empirical`).
* `Papers.arxiv_1204_1664.herdingStepScore`, `Papers.arxiv_1204_1664.herdingPaperCriterion`,
  `Papers.arxiv_1204_1664.herdingErrorSq_snoc_eq_sub_herdingStepScore`,
  `Papers.arxiv_1204_1664.isMinOn_herdingError_iff_isMaxOn_herdingStepScore`: repaired greedy
  herding step criterion under constant kernel diagonal (counterexample in
  `Papers.arxiv_1204_1664.HerdingCounterexample`).

## Source correspondence

* `herding-bmc.tex` (`arXiv:1204.1664v3`, Sections 1 and 2):
  - Eq. (1): `targetIntegral`, `empiricalMean`, `weightedQuadrature`,
    `targetIntegral_eq_inner_meanElement`.
  - Eq. (2) and Eqs. (3)–(5): `functionalMMD`,
    `functionalMMD_rkhsUnitBall_eq_mmd`, `rkhsSphereMMDSq`, `rkhsBallMMDSq`,
    `rkhsSphereMMDSq_eq_norm_meanElement_sub_sq`, `rkhsBallMMDSq_eq_norm_meanElement_sub_sq`,
    `norm_meanElement_sub_sq_eq_double_integral`, `mmd_eq_zero_iff_eq_of_isCharacteristicKernel`.
  - Eqs. (6)–(7): `herdingError`, `herdingErrorSq`,
    `herdingError_eq_mmd_empirical`, `herdingErrorSq_eq_kernel_expansion`.
  - Eq. (8): `herdingStepScore`, `herdingPaperCriterion`,
    `herdingErrorSq_snoc_eq_sub_herdingStepScore`,
    `isMinOn_herdingErrorSq_iff_isMaxOn_herdingStepScore`,
    `isMinOn_herdingError_iff_isMaxOn_herdingStepScore`.

## Formalization notes

* In Equation (7) (Section 2.1, `herding-bmc.tex:110`), the printed kernel expansion omits the
  factor of `2` on the cross term `-(1 / N) ∑ ∫ k(x, x_n) p(x) dx`;
  `herdingErrorSq_eq_kernel_expansion` restores the exact factor of `2`.
* In Equation (8) (Section 2.1, `herding-bmc.tex:117-122`), the printed greedy criterion
  omits a factor of `2` on the penalty term `(n + 1)⁻¹ ∑ k(x, x_m)` relative to `2 E_p[k(x, x')]`.
  The repaired equivalence is proved here (`isMinOn_herdingError_iff_isMaxOn_herdingStepScore`),
  and a two-point counterexample is proved in `Papers.arxiv_1204_1664.HerdingCounterexample`.
-/

public section

open MeasureTheory Set Function
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_1204_1664

/-! ### 1. Scalar RKHS kernel and canonical feature map -/

section ScalarRKHS

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- The scalar reproducing kernel `k(x, y) = RKHS.kernel H x y 1` of a real scalar RKHS `H` on
`X`. -/
noncomputable def scalarKernel (x y : X) : ℝ :=
  RKHS.kernel H x y 1

/-- Unfolding equation for `scalarKernel`. -/
theorem scalarKernel_def (x y : X) :
    scalarKernel H x y = RKHS.kernel H x y 1 := by rfl

/-- Canonical feature vector `Φ(x) = RKHS.featureMap H x = RKHS.kerFun H x 1 ∈ H`. -/
noncomputable abbrev featureVec (x : X) : H :=
  RKHS.featureMap H x

/-- Unfolding equation for `featureVec`. -/
theorem featureVec_def (x : X) :
    featureVec H x = RKHS.kerFun H x 1 := by rfl

/-- Reproducing property on the right: `⟪f, featureVec H x⟫_ℝ = f x`. -/
theorem inner_featureVec_right (f : H) (x : X) :
    ⟪f, featureVec H x⟫_ℝ = f x :=
  RKHS.inner_featureMap f x

/-- Reproducing property on the left: `⟪featureVec H x, f⟫_ℝ = f x`. -/
theorem inner_featureVec_left (x : X) (f : H) :
    ⟪featureVec H x, f⟫_ℝ = f x :=
  RKHS.featureMap_inner x f

/-- Pointwise evaluation of `featureVec H x` at `y : X` equals `scalarKernel H y x`. -/
theorem featureVec_apply (x y : X) :
    featureVec H x y = scalarKernel H y x := by
  rw [featureVec_def, scalarKernel_def, RKHS.kerFun_apply]

/-- Inner product of two feature vectors equals `scalarKernel H x y`. -/
theorem inner_featureVec_featureVec (x y : X) :
    ⟪featureVec H x, featureVec H y⟫_ℝ = scalarKernel H x y :=
  RKHS.featureMap_inner_featureMap x y

/-- The scalar kernel of a real RKHS is positive semidefinite. -/
theorem posSemidef_scalarKernel : Matrix.PosSemidef (scalarKernel H) :=
  (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (H := H) (K := scalarKernel H)
    (fun _ _ ↦ by rfl)).1

/-- The scalar kernel of a real RKHS is symmetric: `scalarKernel H x y = scalarKernel H y x`. -/
theorem scalarKernel_comm (x y : X) :
    scalarKernel H x y = scalarKernel H y x := by
  rw [← inner_featureVec_featureVec, real_inner_comm, inner_featureVec_featureVec]

/-- Diagonal kernel evaluations are nonnegative: `0 ≤ scalarKernel H x x`. -/
theorem scalarKernel_self_nonneg (x : X) :
    0 ≤ scalarKernel H x x := by
  rw [← inner_featureVec_featureVec]
  exact real_inner_self_nonneg

/-- Squared norm of a feature vector equals `scalarKernel H x x`. -/
theorem norm_featureVec_sq (x : X) :
    ‖featureVec H x‖ ^ 2 = scalarKernel H x x :=
  RKHS.norm_featureMap_sq x

end ScalarRKHS

/-! ### 2. Target integral, weighted quadrature, and empirical mean -/

section IntegralsAndQuadrature

/-- Target expectation integral `Z_{f,p} = ∫ x, f x ∂p` (Equation 1). -/
noncomputable def targetIntegral {X : Type*} [MeasurableSpace X]
    (f : X → ℝ) (p : Measure X) : ℝ :=
  ∫ x, f x ∂p

/-- Unfolding equation for `targetIntegral`. -/
theorem targetIntegral_def {X : Type*} [MeasurableSpace X]
    (f : X → ℝ) (p : Measure X) :
    targetIntegral f p = ∫ x, f x ∂p := by rfl

/-- Weighted quadrature estimate `∑ i, w i * f (x i)` at locations `x : ι → X` with weights `w`. -/
def weightedQuadrature {X ι : Type*} [Fintype ι]
    (w : ι → ℝ) (x : ι → X) (f : X → ℝ) : ℝ :=
  ∑ i : ι, w i * f (x i)

/-- Unfolding equation for `weightedQuadrature`. -/
theorem weightedQuadrature_def {X ι : Type*} [Fintype ι]
    (w : ι → ℝ) (x : ι → X) (f : X → ℝ) :
    weightedQuadrature w x f = ∑ i : ι, w i * f (x i) := by rfl

/-- Uniform empirical mean `(N : ℝ)⁻¹ * ∑ n : Fin N, f (x n)`. -/
noncomputable def empiricalMean {X : Type*} {N : ℕ}
    (x : Fin N → X) (f : X → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, f (x n)

/-- Unfolding equation for `empiricalMean`. -/
theorem empiricalMean_def {X : Type*} {N : ℕ}
    (x : Fin N → X) (f : X → ℝ) :
    empiricalMean x f = (N : ℝ)⁻¹ * ∑ n : Fin N, f (x n) := by rfl

/-- Uniform empirical mean coincides with `weightedQuadrature` at uniform weights `N⁻¹`. -/
theorem empiricalMean_eq_weightedQuadrature {X : Type*} {N : ℕ}
    (x : Fin N → X) (f : X → ℝ) :
    empiricalMean x f = weightedQuadrature (fun _ : Fin N ↦ (N : ℝ)⁻¹) x f := by
  simp [empiricalMean_def, weightedQuadrature_def, Finset.mul_sum]

end IntegralsAndQuadrature

/-! ### 3. Kernel mean element and weighted empirical mean element -/

section MeanElements

variable (H : Type*) {X : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- Bochner kernel mean element `μ_p = RKHS.meanEmbedding H p = ∫ x, featureVec H x ∂p ∈ H`. -/
noncomputable abbrev meanElement (p : Measure X) : H :=
  RKHS.meanEmbedding H p

/-- Unfolding equation for `meanElement`. -/
theorem meanElement_def (p : Measure X) :
    meanElement H p = ∫ x, featureVec H x ∂p := by rfl

/-- Every function `f : H` is `p`-integrable whenever `featureVec H` is `p`-integrable. -/
theorem integrable_eval_of_integrable_featureVec {p : Measure X}
    (hp : Integrable (featureVec H) p) (f : H) :
    Integrable (fun x ↦ f x) p :=
  RKHS.integrable_coe_of_integrable_featureMap f hp

/-- Reproducing identity for expectations: `targetIntegral f p = ⟪f, meanElement H p⟫_ℝ`. -/
theorem targetIntegral_eq_inner_meanElement {p : Measure X}
    (hp : Integrable (featureVec H) p) (f : H) :
    targetIntegral f p = ⟪f, meanElement H p⟫_ℝ :=
  (RKHS.inner_meanEmbedding f hp).symm

/-- `⟪meanElement H p, featureVec H x⟫_ℝ = ∫ y, scalarKernel H y x ∂p`. -/
theorem inner_meanElement_featureVec {p : Measure X}
    (hp : Integrable (featureVec H) p) (x : X) :
    ⟪meanElement H p, featureVec H x⟫_ℝ = ∫ y, scalarKernel H y x ∂p := by
  rw [real_inner_comm, ← targetIntegral_eq_inner_meanElement H hp (featureVec H x),
    targetIntegral_def]
  exact integral_congr_ae (ae_of_all _ fun y ↦ featureVec_apply H x y)

/-- `⟪featureVec H x, meanElement H p⟫_ℝ = ∫ y, scalarKernel H x y ∂p`. -/
theorem inner_featureVec_meanElement {p : Measure X}
    (hp : Integrable (featureVec H) p) (x : X) :
    ⟪featureVec H x, meanElement H p⟫_ℝ = ∫ y, scalarKernel H x y ∂p := by
  rw [real_inner_comm, inner_meanElement_featureVec H hp x]
  exact integral_congr_ae (ae_of_all _ fun y ↦ scalarKernel_comm H y x)

/-- Double-integral formula: `⟪meanElement H p, meanElement H q⟫_ℝ = ∫∫ k(x, y) dp(x) dq(y)`. -/
theorem inner_meanElement_meanElement {p q : Measure X}
    (hp : Integrable (featureVec H) p) (hq : Integrable (featureVec H) q) :
    ⟪meanElement H p, meanElement H q⟫_ℝ = ∫ y, ∫ x, scalarKernel H x y ∂p ∂q := by
  simpa [scalarKernel_def] using RKHS.inner_meanEmbedding_eq_double_integral hp hq

omit [MeasurableSpace X] in
/-- Weighted empirical mean element `∑ i, w i • featureVec H (x i) ∈ H`. -/
noncomputable def weightedMeanElement {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (x : ι → X) : H :=
  ∑ i : ι, w i • featureVec H (x i)

omit [MeasurableSpace X] in
/-- Unfolding equation for `weightedMeanElement`. -/
theorem weightedMeanElement_def {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (x : ι → X) :
    weightedMeanElement H w x = ∑ i : ι, w i • featureVec H (x i) := by rfl

omit [MeasurableSpace X] in
/-- Reproducing identity for weighted quadrature:
`weightedQuadrature w x f = ⟪f, weightedMeanElement H w x⟫_ℝ`. -/
theorem weightedQuadrature_eq_inner_weightedMeanElement {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (x : ι → X) (f : H) :
    weightedQuadrature w x f = ⟪f, weightedMeanElement H w x⟫_ℝ := by
  simp [weightedMeanElement_def, weightedQuadrature_def, inner_sum, real_inner_smul_right]

/-- Integration error identity:
`targetIntegral f p - weightedQuadrature w x f = ⟪f, meanElement H p - weightedMeanElement H w x⟫`.
-/
theorem targetIntegral_sub_weightedQuadrature_eq_inner {ι : Type*} [Fintype ι]
    {p : Measure X} (hp : Integrable (featureVec H) p)
    (w : ι → ℝ) (x : ι → X) (f : H) :
    targetIntegral f p - weightedQuadrature w x f =
      ⟪f, meanElement H p - weightedMeanElement H w x⟫_ℝ := by
  rw [targetIntegral_eq_inner_meanElement H hp f,
    weightedQuadrature_eq_inner_weightedMeanElement H w x f, ← inner_sub_right]

omit [MeasurableSpace X] in
/-- Uniform herding empirical mean element `N⁻¹ ∑_{n=1}^N Φ(x_n) ∈ H`. -/
noncomputable def herdingMeanElement {N : ℕ} (x : Fin N → X) : H :=
  weightedMeanElement H (fun _ : Fin N ↦ (N : ℝ)⁻¹) x

omit [MeasurableSpace X] in
/-- Unfolding equation for `herdingMeanElement`. -/
theorem herdingMeanElement_def {N : ℕ} (x : Fin N → X) :
    herdingMeanElement H x = weightedMeanElement H (fun _ : Fin N ↦ (N : ℝ)⁻¹) x := by rfl

/-- The uniform herding mean element equals the kernel mean embedding of the empirical measure
`TauCeti.Probability.empiricalFiniteMeasure x = N⁻¹ ∑ δ_{x_n}`. -/
theorem herdingMeanElement_eq_meanElement_empirical [MeasurableSingletonClass X]
    {N : ℕ} (x : Fin N → X) :
    herdingMeanElement H x =
      meanElement H (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) := by
  rw [herdingMeanElement_def, weightedMeanElement_def]
  change (∑ i : Fin N, (N : ℝ)⁻¹ • RKHS.featureMap H (x i)) =
    RKHS.meanEmbedding H (TauCeti.Probability.empiricalFiniteMeasure x : Measure X)
  rw [RKHS.meanEmbedding_empirical, Finset.smul_sum]

end MeanElements

/-! ### 4. Maximum Mean Discrepancy and characteristic kernels -/

section MMD

/-- Functional Maximum Mean Discrepancy `MMD_F(p, q)` (Equation 2), defined via the canonical
integral probability metric `MeasureTheory.ipmDist`. -/
noncomputable def functionalMMD {X : Type*} [MeasurableSpace X]
    (F : Set (X → ℝ)) (p q : Measure X) : ℝ :=
  MeasureTheory.ipmDist F p q

/-- Unfolding equation for `functionalMMD`. -/
theorem functionalMMD_def {X : Type*} [MeasurableSpace X]
    (F : Set (X → ℝ)) (p q : Measure X) :
    functionalMMD F p q = MeasureTheory.ipmDist F p q := by rfl

variable (H : Type*) {X : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]

/-- Squared RKHS MMD over the unit sphere `{f : H | ‖f‖ = 1}` (Equation 3). -/
noncomputable def rkhsSphereMMDSq (p q : Measure X) : ℝ :=
  sSup ((fun f : H ↦ |targetIntegral f p - targetIntegral f q| ^ 2) '' {f : H | ‖f‖ = 1})

/-- Unfolding equation for `rkhsSphereMMDSq`. -/
theorem rkhsSphereMMDSq_def (p q : Measure X) :
    rkhsSphereMMDSq H p q =
      sSup ((fun f : H ↦ |targetIntegral f p - targetIntegral f q| ^ 2) ''
        {f : H | ‖f‖ = 1}) := by rfl

/-- Squared RKHS MMD over the closed unit ball `{f : H | ‖f‖ ≤ 1}`. -/
noncomputable def rkhsBallMMDSq (p q : Measure X) : ℝ :=
  sSup ((fun f : H ↦ |targetIntegral f p - targetIntegral f q| ^ 2) '' {f : H | ‖f‖ ≤ 1})

/-- Unfolding equation for `rkhsBallMMDSq`. -/
theorem rkhsBallMMDSq_def (p q : Measure X) :
    rkhsBallMMDSq H p q =
      sSup ((fun f : H ↦ |targetIntegral f p - targetIntegral f q| ^ 2) ''
        {f : H | ‖f‖ ≤ 1}) := by rfl

omit [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] in
/-- In any real pre-inner-product space `E`, `sup_{‖f‖ ≤ 1} |⟪f, v⟫_ℝ| ^ 2 = ‖v‖ ^ 2`. -/
theorem sSup_abs_inner_sq_unitBall {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) :
    sSup ((fun f : E ↦ |⟪f, v⟫_ℝ| ^ 2) '' {f : E | ‖f‖ ≤ 1}) = ‖v‖ ^ 2 := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · by_cases hv : ‖v‖ = 0
    · exact ⟨0, by simp, by simp [hv]⟩
    · refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ hv], ?_⟩
      dsimp only
      have hval : ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ := by rw [sq, inv_mul_cancel_left₀ hv]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hval, abs_norm]
  · rintro _ ⟨f, hf, rfl⟩
    have h1 : |⟪f, v⟫_ℝ| ≤ ‖v‖ :=
      (abs_real_inner_le_norm f v).trans (mul_le_of_le_one_left (norm_nonneg v) hf)
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2

omit [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] in
/-- In any nontrivial real inner-product space `E`, `sup_{‖f‖ = 1} |⟪f, v⟫_ℝ| ^ 2 = ‖v‖ ^ 2`. -/
theorem sSup_abs_inner_sq_unitSphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] (v : E) :
    sSup ((fun f : E ↦ |⟪f, v⟫_ℝ| ^ 2) '' {f : E | ‖f‖ = 1}) = ‖v‖ ^ 2 := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · by_cases hv : v = 0
    · obtain ⟨w, hw⟩ := exists_ne (0 : E)
      have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ hwn], by simp [hv]⟩
    · have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ hvn], ?_⟩
      dsimp only
      have hval : ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ := by rw [sq, inv_mul_cancel_left₀ hvn]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hval, abs_norm]
  · rintro _ ⟨f, hf : ‖f‖ = 1, rfl⟩
    have h1 : |⟪f, v⟫_ℝ| ≤ ‖v‖ := by simpa [hf] using abs_real_inner_le_norm f v
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2

variable [CompleteSpace H]

/-- Bridge between Equation (2) and Equation (3): functional MMD over `MeasureTheory.rkhsUnitBall`
equals the canonical RKHS MMD `RKHS.mmd H p q = ‖meanElement H p - meanElement H q‖`. -/
theorem functionalMMD_rkhsUnitBall_eq_mmd {p q : Measure X}
    (hp : Integrable (featureVec H) p) (hq : Integrable (featureVec H) q) :
    functionalMMD (MeasureTheory.rkhsUnitBall (X := X) (H := H)) p q = RKHS.mmd H p q := by
  rw [functionalMMD_def]
  have hle : MeasureTheory.ipmEDist (MeasureTheory.rkhsUnitBall (X := X) (H := H)) p q ≤
      ENNReal.ofReal (RKHS.mmd H p q) := by
    refine MeasureTheory.ipmEDist_le_ofReal ?_
    intro g hg
    rw [MeasureTheory.mem_rkhsUnitBall_iff] at hg
    rcases hg with ⟨f, hf, rfl⟩
    refine ⟨integrable_eval_of_integrable_featureVec H hp f,
      integrable_eval_of_integrable_featureVec H hq f, ?_⟩
    exact (RKHS.abs_integral_sub_le_norm_mul_mmd f hp hq).trans
      (mul_le_of_le_one_left (RKHS.mmd_nonneg p q) hf)
  have hge : ENNReal.ofReal (RKHS.mmd H p q) ≤
      MeasureTheory.ipmEDist (MeasureTheory.rkhsUnitBall (X := X) (H := H)) p q := by
    set Δ : H := meanElement H p - meanElement H q
    by_cases hΔ : Δ = 0
    · simp [RKHS.mmd_def, Δ, hΔ]
    · set u : H := ‖Δ‖⁻¹ • Δ
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hΔ)]
      have hu_mem : (⇑u : X → ℝ) ∈ MeasureTheory.rkhsUnitBall (X := X) (H := H) :=
        MeasureTheory.mem_rkhsUnitBall_iff.mpr ⟨u, hu_norm.le, rfl⟩
      have hu_val : |∫ x, u x ∂p - ∫ x, u x ∂q| = RKHS.mmd H p q := by
        rw [← RKHS.inner_meanEmbedding u hp, ← RKHS.inner_meanEmbedding u hq, ← inner_sub_right]
        change |⟪u, Δ⟫_ℝ| = ‖Δ‖
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hΔ), one_mul, abs_norm]
      rw [← hu_val]
      exact MeasureTheory.le_ipmEDist hu_mem
        (integrable_eval_of_integrable_featureVec H hp u)
        (integrable_eval_of_integrable_featureVec H hq u)
  rw [MeasureTheory.ipmDist_def, le_antisymm hle hge, ENNReal.toReal_ofReal (RKHS.mmd_nonneg p q)]

/-- `rkhsBallMMDSq H p q = ‖meanElement H p - meanElement H q‖ ^ 2`. -/
theorem rkhsBallMMDSq_eq_norm_meanElement_sub_sq {p q : Measure X}
    (hp : Integrable (featureVec H) p) (hq : Integrable (featureVec H) q) :
    rkhsBallMMDSq H p q = ‖meanElement H p - meanElement H q‖ ^ 2 := by
  have hfun : (fun f : H ↦ |targetIntegral f p - targetIntegral f q| ^ 2) =
      fun f : H ↦ |⟪f, meanElement H p - meanElement H q⟫_ℝ| ^ 2 := by
    ext f
    rw [targetIntegral_eq_inner_meanElement H hp f, targetIntegral_eq_inner_meanElement H hq f,
      ← inner_sub_right]
  rw [rkhsBallMMDSq_def, hfun, sSup_abs_inner_sq_unitBall]

/-- `rkhsSphereMMDSq H p q = ‖meanElement H p - meanElement H q‖ ^ 2` for nontrivial `H`. -/
theorem rkhsSphereMMDSq_eq_norm_meanElement_sub_sq [Nontrivial H] {p q : Measure X}
    (hp : Integrable (featureVec H) p) (hq : Integrable (featureVec H) q) :
    rkhsSphereMMDSq H p q = ‖meanElement H p - meanElement H q‖ ^ 2 := by
  have hfun : (fun f : H ↦ |targetIntegral f p - targetIntegral f q| ^ 2) =
      fun f : H ↦ |⟪f, meanElement H p - meanElement H q⟫_ℝ| ^ 2 := by
    ext f
    rw [targetIntegral_eq_inner_meanElement H hp f, targetIntegral_eq_inner_meanElement H hq f,
      ← inner_sub_right]
  rw [rkhsSphereMMDSq_def, hfun, sSup_abs_inner_sq_unitSphere]

/-- Double-integral expansion of `‖meanElement H p - meanElement H q‖ ^ 2` (Equations 4–5). -/
theorem norm_meanElement_sub_sq_eq_double_integral {p q : Measure X}
    (hp : Integrable (featureVec H) p) (hq : Integrable (featureVec H) q) :
    ‖meanElement H p - meanElement H q‖ ^ 2 =
      (∫ y, ∫ x, scalarKernel H x y ∂p ∂p) -
        2 * (∫ y, ∫ x, scalarKernel H x y ∂p ∂q) +
        (∫ y, ∫ x, scalarKernel H x y ∂q ∂q) := by
  change RKHS.mmd H p q ^ 2 = _
  simpa [scalarKernel_def] using RKHS.mmd_sq_eq_double_integral hp hq

/-- `rkhsBallMMDSq H p q = 0 ↔ meanElement H p = meanElement H q`. -/
theorem rkhsBallMMDSq_eq_zero_iff_meanElement_eq {p q : Measure X}
    (hp : Integrable (featureVec H) p) (hq : Integrable (featureVec H) q) :
    rkhsBallMMDSq H p q = 0 ↔ meanElement H p = meanElement H q := by
  rw [rkhsBallMMDSq_eq_norm_meanElement_sub_sq H hp hq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Separation of measures in any class `S` on which `meanElement H` is injective (e.g.,
probability measures for a characteristic kernel). -/
theorem rkhsBallMMDSq_eq_zero_iff_eq_of_injOn {S : Set (Measure X)}
    (hinj : Set.InjOn (meanElement H (X := X)) S) {p q : Measure X}
    (hpS : p ∈ S) (hqS : q ∈ S)
    (hp : Integrable (featureVec H) p) (hq : Integrable (featureVec H) q) :
    rkhsBallMMDSq H p q = 0 ↔ p = q := by
  rw [rkhsBallMMDSq_eq_zero_iff_meanElement_eq H hp hq]
  exact ⟨fun h ↦ hinj hpS hqS h, fun h ↦ by rw [h]⟩

/-- **Characteristic kernel separation (Section 2.1, line 103)**: if the bounded measurable
reproducing kernel `scalarKernel H` is characteristic
(`MeasureTheory.SignedMeasure.IsCharacteristicKernel`), then for any two probability measures
`P, Q : ProbabilityMeasure X`, `RKHS.mmd H (P : Measure X) (Q : Measure X) = 0 ↔ P = Q`. -/
theorem mmd_eq_zero_iff_eq_of_isCharacteristicKernel
    (hchar : MeasureTheory.SignedMeasure.IsCharacteristicKernel (scalarKernel H))
    (hmeas : Measurable (Function.uncurry (scalarKernel H)))
    (hsm : StronglyMeasurable (featureVec H))
    {C : ℝ} (hbdd : ∀ x y : X, |scalarKernel H x y| ≤ C)
    (P Q : ProbabilityMeasure X) :
    RKHS.mmd H (P : Measure X) (Q : Measure X) = 0 ↔ P = Q := by
  have hC0 : ∀ x : X, ‖featureVec H x‖ ≤ Real.sqrt (max C 0) := fun x ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_featureVec_sq]
    exact (le_abs_self _).trans ((hbdd x x).trans (le_max_left C 0))
  have hp : Integrable (featureVec H) (P : Measure X) :=
    Integrable.of_bound hsm.aestronglyMeasurable (Real.sqrt (max C 0)) (ae_of_all _ hC0)
  have hq : Integrable (featureVec H) (Q : Measure X) :=
    Integrable.of_bound hsm.aestronglyMeasurable (Real.sqrt (max C 0)) (ae_of_all _ hC0)
  constructor
  · intro hmmd
    set s : SignedMeasure X :=
      (P : Measure X).toSignedMeasure - (Q : Measure X).toSignedMeasure
    have hzero : MeasureTheory.SignedMeasure.isZeroMass s :=
      MeasureTheory.SignedMeasure.isZeroMass_sub_of_probMeasure P Q
    have hquad_eq : MeasureTheory.SignedMeasure.kernelQuadForm (scalarKernel H) s =
        RKHS.mmd H (P : Measure X) (Q : Measure X) ^ 2 := by
      rw [MeasureTheory.SignedMeasure.kernelQuadForm_toSignedMeasure_sub hmeas hbdd
          (P : Measure X) (Q : Measure X),
        RKHS.mmd_sq_eq_double_integral hp hq]
      simp_rw [← scalarKernel_def]
      have hsymm :
          (∫ x, ∫ y, scalarKernel H x y ∂(Q : Measure X) ∂(P : Measure X)) =
            ∫ y, ∫ x, scalarKernel H x y ∂(P : Measure X) ∂(Q : Measure X) := by
        calc
          (∫ x, ∫ y, scalarKernel H x y ∂(Q : Measure X) ∂(P : Measure X))
              = ∫ x, ∫ y, scalarKernel H y x ∂(Q : Measure X) ∂(P : Measure X) :=
            integral_congr_ae (ae_of_all _ fun x ↦
              integral_congr_ae (ae_of_all _ fun y ↦ scalarKernel_comm H x y))
          _ = ⟪meanElement H (Q : Measure X), meanElement H (P : Measure X)⟫_ℝ :=
            (inner_meanElement_meanElement H hq hp).symm
          _ = ⟪meanElement H (P : Measure X), meanElement H (Q : Measure X)⟫_ℝ :=
            real_inner_comm _ _
          _ = ∫ y, ∫ x, scalarKernel H x y ∂(P : Measure X) ∂(Q : Measure X) :=
            inner_meanElement_meanElement H hp hq
      have hsymm2 :
          (∫ x, ∫ y, scalarKernel H x y ∂(P : Measure X) ∂(Q : Measure X)) =
            ∫ y, ∫ x, scalarKernel H x y ∂(P : Measure X) ∂(Q : Measure X) := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_))
        exact scalarKernel_comm H y x
      have hpp :
          (∫ x, ∫ y, scalarKernel H x y ∂(P : Measure X) ∂(P : Measure X)) =
            ∫ y, ∫ x, scalarKernel H x y ∂(P : Measure X) ∂(P : Measure X) := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_))
        exact scalarKernel_comm H y x
      have hqq :
          (∫ x, ∫ y, scalarKernel H x y ∂(Q : Measure X) ∂(Q : Measure X)) =
            ∫ y, ∫ x, scalarKernel H x y ∂(Q : Measure X) ∂(Q : Measure X) := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_))
        exact scalarKernel_comm H y x
      rw [hsymm, hsymm2, hpp, hqq]
      ring
    have hs0 : s = 0 := by
      by_contra hne
      rw [MeasureTheory.SignedMeasure.isCharacteristicKernel_def] at hchar
      have hpos : 0 < MeasureTheory.SignedMeasure.kernelQuadForm (scalarKernel H) s :=
        hchar s hzero hne
      rw [hquad_eq, hmmd, zero_pow two_ne_zero] at hpos
      exact lt_irrefl 0 hpos
    have hmeq : (P : Measure X) = (Q : Measure X) := by
      have hsub : (P : Measure X).toSignedMeasure = (Q : Measure X).toSignedMeasure :=
        sub_eq_zero.mp hs0
      ext A hA
      have hval := congrArg (fun m : SignedMeasure X ↦ m A) hsub
      simp only [Measure.toSignedMeasure_apply_measurable hA] at hval
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hval
    exact Subtype.ext hmeq
  · rintro rfl
    exact RKHS.mmd_self _

end MMD

/-! ### 5. Weighted MMD, herding MMD, and greedy herding criterion -/

section HerdingCriterion

variable (H : Type*) {X : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- Squared weighted MMD `‖meanElement H p - weightedMeanElement H w x‖ ^ 2`. -/
noncomputable def weightedMMDSq {ι : Type*} [Fintype ι]
    (p : Measure X) (w : ι → ℝ) (x : ι → X) : ℝ :=
  ‖meanElement H p - weightedMeanElement H w x‖ ^ 2

/-- Unfolding equation for `weightedMMDSq`. -/
theorem weightedMMDSq_def {ι : Type*} [Fintype ι]
    (p : Measure X) (w : ι → ℝ) (x : ι → X) :
    weightedMMDSq H p w x = ‖meanElement H p - weightedMeanElement H w x‖ ^ 2 := by rfl

/-- Squared weighted MMD equals worst-case squared error over the closed unit ball of `H`. -/
theorem weightedMMDSq_eq_sSup_unitBall {ι : Type*} [Fintype ι]
    {p : Measure X} (hp : Integrable (featureVec H) p) (w : ι → ℝ) (x : ι → X) :
    weightedMMDSq H p w x =
      sSup ((fun f : H ↦ |targetIntegral f p - weightedQuadrature w x f| ^ 2) ''
        {f : H | ‖f‖ ≤ 1}) := by
  have hfun : (fun f : H ↦ |targetIntegral f p - weightedQuadrature w x f| ^ 2) =
      fun f : H ↦ |⟪f, meanElement H p - weightedMeanElement H w x⟫_ℝ| ^ 2 := by
    ext f
    rw [targetIntegral_sub_weightedQuadrature_eq_inner H hp w x f]
  rw [hfun, sSup_abs_inner_sq_unitBall, weightedMMDSq_def]

/-- Squared weighted MMD equals worst-case squared error over the unit sphere of `H`. -/
theorem weightedMMDSq_eq_sSup_unitSphere [Nontrivial H] {ι : Type*} [Fintype ι]
    {p : Measure X} (hp : Integrable (featureVec H) p) (w : ι → ℝ) (x : ι → X) :
    weightedMMDSq H p w x =
      sSup ((fun f : H ↦ |targetIntegral f p - weightedQuadrature w x f| ^ 2) ''
        {f : H | ‖f‖ = 1}) := by
  have hfun : (fun f : H ↦ |targetIntegral f p - weightedQuadrature w x f| ^ 2) =
      fun f : H ↦ |⟪f, meanElement H p - weightedMeanElement H w x⟫_ℝ| ^ 2 := by
    ext f
    rw [targetIntegral_sub_weightedQuadrature_eq_inner H hp w x f]
  rw [hfun, sSup_abs_inner_sq_unitSphere, weightedMMDSq_def]

/-- `⟪meanElement H p, weightedMeanElement H w x⟫_ℝ = ∑ i, w i * ∫ u, k(u, x_i) ∂p`. -/
theorem inner_meanElement_weightedMeanElement {ι : Type*} [Fintype ι]
    {p : Measure X} (hp : Integrable (featureVec H) p) (w : ι → ℝ) (x : ι → X) :
    ⟪meanElement H p, weightedMeanElement H w x⟫_ℝ =
      ∑ i : ι, w i * ∫ u, scalarKernel H u (x i) ∂p := by
  rw [weightedMeanElement_def, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, inner_meanElement_featureVec H hp (x i)]

omit [MeasurableSpace X] in
/-- `‖weightedMeanElement H w x‖ ^ 2 = ∑ i, ∑ j, w i * w j * scalarKernel H (x i) (x j)`. -/
theorem norm_weightedMeanElement_sq {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (x : ι → X) :
    ‖weightedMeanElement H w x‖ ^ 2 =
      ∑ i : ι, ∑ j : ι, w i * w j * scalarKernel H (x i) (x j) := by
  rw [← real_inner_self_eq_norm_sq, weightedMeanElement_def, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, inner_featureVec_featureVec, mul_assoc]

/-- Kernel expansion of `weightedMMDSq H p w x`. -/
theorem weightedMMDSq_eq_kernel_expansion {ι : Type*} [Fintype ι]
    {p : Measure X} (hp : Integrable (featureVec H) p) (w : ι → ℝ) (x : ι → X) :
    weightedMMDSq H p w x =
      (∫ y, ∫ u, scalarKernel H u y ∂p ∂p) -
        2 * (∑ i : ι, w i * ∫ u, scalarKernel H u (x i) ∂p) +
        ∑ i : ι, ∑ j : ι, w i * w j * scalarKernel H (x i) (x j) := by
  rw [weightedMMDSq_def, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
    inner_meanElement_meanElement H hp hp, inner_meanElement_weightedMeanElement H hp w x,
    norm_weightedMeanElement_sq H w x]

/-- Squared uniform kernel herding error `‖meanElement H p - herdingMeanElement H x‖ ^ 2`. -/
noncomputable def herdingErrorSq {N : ℕ} (p : Measure X) (x : Fin N → X) : ℝ :=
  ‖meanElement H p - herdingMeanElement H x‖ ^ 2

/-- Unfolding equation for `herdingErrorSq`. -/
theorem herdingErrorSq_def {N : ℕ} (p : Measure X) (x : Fin N → X) :
    herdingErrorSq H p x = ‖meanElement H p - herdingMeanElement H x‖ ^ 2 := by rfl

/-- Unsquared uniform kernel herding error `‖meanElement H p - herdingMeanElement H x‖`. -/
noncomputable def herdingError {N : ℕ} (p : Measure X) (x : Fin N → X) : ℝ :=
  ‖meanElement H p - herdingMeanElement H x‖

/-- Unfolding equation for `herdingError`. -/
theorem herdingError_def {N : ℕ} (p : Measure X) (x : Fin N → X) :
    herdingError H p x = ‖meanElement H p - herdingMeanElement H x‖ := by rfl

/-- `herdingErrorSq H p x = weightedMMDSq H p (fun _ ↦ N⁻¹) x`. -/
theorem herdingErrorSq_eq_weightedMMDSq {N : ℕ} (p : Measure X) (x : Fin N → X) :
    herdingErrorSq H p x = weightedMMDSq H p (fun _ : Fin N ↦ (N : ℝ)⁻¹) x := by rfl

/-- `herdingError H p x ^ 2 = herdingErrorSq H p x`. -/
theorem herdingError_sq {N : ℕ} (p : Measure X) (x : Fin N → X) :
    herdingError H p x ^ 2 = herdingErrorSq H p x := by rfl

/-- Equation (6): `herdingError H p x` equals `RKHS.mmd H p (empiricalFiniteMeasure x)`. -/
theorem herdingError_eq_mmd_empirical [MeasurableSingletonClass X]
    {N : ℕ} (p : Measure X) (x : Fin N → X) :
    herdingError H p x =
      RKHS.mmd H p (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) := by
  rw [herdingError_def, herdingMeanElement_eq_meanElement_empirical, RKHS.mmd_def]

/-- Kernel expansion of `herdingErrorSq H p x` (Equation 7). -/
theorem herdingErrorSq_eq_kernel_expansion {N : ℕ}
    {p : Measure X} (hp : Integrable (featureVec H) p) (x : Fin N → X) :
    herdingErrorSq H p x =
      (∫ y, ∫ u, scalarKernel H u y ∂p ∂p) -
        2 * ((N : ℝ)⁻¹ * ∑ n : Fin N, ∫ u, scalarKernel H u (x n) ∂p) +
        ((N : ℝ) ^ 2)⁻¹ * ∑ n : Fin N, ∑ m : Fin N, scalarKernel H (x n) (x m) := by
  rw [herdingErrorSq_eq_weightedMMDSq, weightedMMDSq_eq_kernel_expansion H hp]
  have h1 :
      (∑ i : Fin N, (N : ℝ)⁻¹ * ∫ u, scalarKernel H u (x i) ∂p) =
        (N : ℝ)⁻¹ * ∑ n : Fin N, ∫ u, scalarKernel H u (x n) ∂p := by
    rw [Finset.mul_sum]
  have h2 :
      (∑ i : Fin N, ∑ j : Fin N, (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * scalarKernel H (x i) (x j)) =
        ((N : ℝ) ^ 2)⁻¹ * ∑ n : Fin N, ∑ m : Fin N, scalarKernel H (x n) (x m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [h1, h2]

/-- Exact greedy kernel herding step score
`2 ∫ k(u, xNew) dp(u) - 2 (n + 1)⁻¹ ∑_{m=1}^n k(xNew, x_m)`. -/
noncomputable def herdingStepScore (p : Measure X) {n : ℕ}
    (x : Fin n → X) (xNew : X) : ℝ :=
  2 * (∫ u, scalarKernel H u xNew ∂p) -
    2 * ((n : ℝ) + 1)⁻¹ * ∑ m : Fin n, scalarKernel H xNew (x m)

/-- Unfolding equation for `herdingStepScore`. -/
theorem herdingStepScore_def (p : Measure X) {n : ℕ}
    (x : Fin n → X) (xNew : X) :
    herdingStepScore H p x xNew =
      2 * (∫ u, scalarKernel H u xNew ∂p) -
        2 * ((n : ℝ) + 1)⁻¹ * ∑ m : Fin n, scalarKernel H xNew (x m) := by rfl

/-- Printed greedy herding criterion from Equation (8) of `arXiv:1204.1664v3`,
`2 ∫ k(u, xNew) dp(u) - (n + 1)⁻¹ ∑_{m=1}^n k(xNew, x_m)`, omitting the factor `2` on the
sample penalty sum. -/
noncomputable def herdingPaperCriterion (p : Measure X) {n : ℕ}
    (x : Fin n → X) (xNew : X) : ℝ :=
  2 * (∫ u, scalarKernel H u xNew ∂p) -
    ((n : ℝ) + 1)⁻¹ * ∑ m : Fin n, scalarKernel H xNew (x m)

/-- Unfolding equation for `herdingPaperCriterion`. -/
theorem herdingPaperCriterion_def (p : Measure X) {n : ℕ}
    (x : Fin n → X) (xNew : X) :
    herdingPaperCriterion H p x xNew =
      2 * (∫ u, scalarKernel H u xNew ∂p) -
        ((n : ℝ) + 1)⁻¹ * ∑ m : Fin n, scalarKernel H xNew (x m) := by rfl

/-- Exact step recurrence for `herdingErrorSq H p (Fin.snoc x xNew)` under constant kernel
diagonal `∀ u, scalarKernel H u u = c`. -/
theorem herdingErrorSq_snoc_eq_sub_herdingStepScore
    {p : Measure X} (hp : Integrable (featureVec H) p)
    {c : ℝ} (hconst : ∀ u : X, scalarKernel H u u = c)
    {n : ℕ} (x : Fin n → X) (xNew : X) :
    herdingErrorSq H p (Fin.snoc x xNew) =
      ((∫ y, ∫ u, scalarKernel H u y ∂p ∂p) -
        2 * ((n : ℝ) + 1)⁻¹ * (∑ m : Fin n, ∫ u, scalarKernel H u (x m) ∂p) +
        (((n : ℝ) + 1) ^ 2)⁻¹ *
          ((∑ i : Fin n, ∑ j : Fin n, scalarKernel H (x i) (x j)) + c)) -
        ((n : ℝ) + 1)⁻¹ * herdingStepScore H p x xNew := by
  rw [herdingErrorSq_eq_kernel_expansion H hp (Fin.snoc x xNew)]
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_add_one n
  have hsum1 :
      (∑ i : Fin (n + 1), ∫ u, scalarKernel H u (Fin.snoc (α := fun _ ↦ X) x xNew i) ∂p) =
        (∑ m : Fin n, ∫ u, scalarKernel H u (x m) ∂p) +
          ∫ u, scalarKernel H u xNew ∂p := by
    rw [Fin.sum_univ_castSucc]
    simp
  have hsum2 :
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          scalarKernel H (Fin.snoc (α := fun _ ↦ X) x xNew i)
            (Fin.snoc (α := fun _ ↦ X) x xNew j)) =
        (∑ i : Fin n, ∑ j : Fin n, scalarKernel H (x i) (x j)) +
          2 * (∑ m : Fin n, scalarKernel H xNew (x m)) + c := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.sum_univ_castSucc, Finset.sum_add_distrib]
    have hsymm :
        (∑ i : Fin n, scalarKernel H (x i) xNew) =
          ∑ m : Fin n, scalarKernel H xNew (x m) :=
      Finset.sum_congr rfl fun i _ ↦ scalarKernel_comm H (x i) xNew
    rw [hsymm, hconst xNew]
    ring
  rw [hcast, hsum1, hsum2, herdingStepScore_def]
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- Repaired greedy equivalence for squared herding error (Equation 8). -/
theorem isMinOn_herdingErrorSq_iff_isMaxOn_herdingStepScore
    {p : Measure X} (hp : Integrable (featureVec H) p)
    {c : ℝ} (hconst : ∀ u : X, scalarKernel H u u = c)
    {n : ℕ} (x : Fin n → X) (s : Set X) (xNew : X) :
    IsMinOn (fun z : X ↦ herdingErrorSq H p (Fin.snoc x z)) s xNew ↔
      IsMaxOn (herdingStepScore H p x) s xNew := by
  simp only [IsMinOn, IsMaxOn, IsMinFilter, IsMaxFilter, Filter.eventually_principal]
  have hpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  refine forall₂_congr fun z _ ↦ ?_
  rw [herdingErrorSq_snoc_eq_sub_herdingStepScore H hp hconst x xNew,
    herdingErrorSq_snoc_eq_sub_herdingStepScore H hp hconst x z,
    sub_le_sub_iff_left, mul_le_mul_iff_right₀ hpos]

/-- Repaired greedy equivalence for unsquared herding error (Equation 8). -/
theorem isMinOn_herdingError_iff_isMaxOn_herdingStepScore
    {p : Measure X} (hp : Integrable (featureVec H) p)
    {c : ℝ} (hconst : ∀ u : X, scalarKernel H u u = c)
    {n : ℕ} (x : Fin n → X) (s : Set X) (xNew : X) :
    IsMinOn (fun z : X ↦ herdingError H p (Fin.snoc x z)) s xNew ↔
      IsMaxOn (herdingStepScore H p x) s xNew := by
  rw [← isMinOn_herdingErrorSq_iff_isMaxOn_herdingStepScore H hp hconst x s xNew]
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, ← herdingError_sq]
  refine forall₂_congr fun z _ ↦ ?_
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

end HerdingCriterion

end Papers.arxiv_1204_1664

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

public import PaperLib.Statistics.GaussianProcess.Posterior
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Papers.arxiv_1204_1664.HerdingMMD

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Bayesian Quadrature Weights, Posterior Variance, and Weighted MMD Equivalence

Formalization of Sections 3.1, 3.2, and the RKHS/MMD half of Section 4 (Proposition 1) of Huszár
and Duvenaud (UAI 2012; `arXiv:1204.1664v3`, 2016), *Optimally-Weighted Herding is Bayesian
Quadrature*. Bridges sample Gram matrices, GP posterior mean, and GP posterior covariance to the
canonical `ProbabilityTheory.gpGramMatrix`, `ProbabilityTheory.gpPosteriorMean`, and
`ProbabilityTheory.gpPosteriorCov` interfaces (at zero prior mean and zero observation noise),
derives the closed-form BQ estimator and weights, proves the orthogonal projection identity
`bqMeanElement H p x = RKHS.sampleProj H x (meanElement H p)`, equates BQ posterior variance with
weighted MMD (Proposition 1), and establishes the Pythagorean decomposition and unique global
optimality of BQ weights.

## Main declarations

* `Papers.arxiv_1204_1664.kernelGramMatrix`, `Papers.arxiv_1204_1664.kernelCrossVec`,
  `Papers.arxiv_1204_1664.gpPosteriorMean`, `Papers.arxiv_1204_1664.gpPosteriorCov`:
  bridged to `ProbabilityTheory.gpGramMatrix`, `gpCrossCov`, `gpPosteriorMean`, `gpPosteriorCov`,
  with exact sample interpolation (`gpPosteriorMean_sample_eq`), orthogonal projection identity
  (`gpPosteriorMean_eq_sampleProj_apply`), and residual covariance representation
  (`gpPosteriorCov_eq_inner_residual`).
* `Papers.arxiv_1204_1664.kernelExpectationVec`, `Papers.arxiv_1204_1664.bqWeights`,
  `Papers.arxiv_1204_1664.bqMeanElement`, `Papers.arxiv_1204_1664.bqEstimator`:
  BQ expectation vector `z_i = ∫ k(u, x_i) dp`, weights `w_BQ = K⁻¹ z`, mean element
  `μ_{q_BQ} = RKHS.sampleProj H x (meanElement H p)`, and integral estimator
  `E_GP[Z] = ∫ m(u) dp(u) = z^T K⁻¹ y`.
* `Papers.arxiv_1204_1664.bqVarianceSq`, `Papers.arxiv_1204_1664.bqVariance`:
  BQ posterior variance `ε²_BQ = ∫∫ k dp dp - z^T K⁻¹ z = ∫∫ cov(u, y) dp(u) dp(y)`, Proposition 1
  (`bqVarianceSq_eq_norm_meanElement_sub_bqMeanElement_sq`,
  `bqVarianceSq_eq_weightedMMDSq_bqWeights`), Pythagorean decomposition
  (`weightedMMDSq_eq_bqVarianceSq_add_norm_sq`, `weightedMMDSq_eq_bqVarianceSq_add_gram_quad`),
  and unique optimality (`bqVarianceSq_le_weightedMMDSq`, `weightedMMDSq_eq_bqVarianceSq_iff`).

## Source correspondence

* `herding-bmc.tex` (`arXiv:1204.1664v3`, Sections 3 and 4):
  - Section 3.1, Eqs. (9)–(11): `kernelGramMatrix`, `kernelCrossVec`, `gpPosteriorMean`,
    `gpPosteriorCov`, `gpPosteriorMean_eq_probabilityTheory`, `gpPosteriorCov_eq_probabilityTheory`,
    `gpPosteriorMean_sample_eq`, `gpPosteriorMean_eq_sampleProj_apply`,
    `gpPosteriorCov_eq_inner_residual`.
  - Section 3.1, Eqs. (12)–(20):
    `kernelExpectationVec`, `bqWeights`, `bqWeights_apply_eq_sum`, `bqMeanElement`,
    `bqMeanElement_eq_sampleProj_meanElement`, `bqEstimator`,
    `integral_gpPosteriorMean_eq_bqEstimator`, `bqEstimator_eq_weightedQuadrature`.
  - Section 3.2, Eqs. (21)–(22): `bqVarianceSq`, `bqVariance`,
    `double_integral_gpPosteriorCov_eq_bqVarianceSq`.
  - Section 4, Proposition 1: `bqVarianceSq_eq_norm_meanElement_sub_bqMeanElement_sq`,
    `bqVarianceSq_eq_weightedMMDSq_bqWeights`, `bqVarianceSq_eq_norm_meanElement_sub_sampleProj_sq`,
    `weightedMMDSq_eq_bqVarianceSq_add_norm_sq`, `weightedMMDSq_eq_bqVarianceSq_add_gram_quad`,
    `bqVarianceSq_le_weightedMMDSq`, `weightedMMDSq_eq_bqVarianceSq_iff`.
-/

public section

open MeasureTheory Set Function Matrix
open scoped InnerProductSpace RealInnerProductSpace ComplexOrder

namespace Papers.arxiv_1204_1664

/-! ### 1. Kernel Gram matrix, cross-covariance vector, and GP posterior mean and covariance -/

section GPPosterior

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- Sample kernel Gram matrix `K_{ij} = scalarKernel H (x i) (x j)`, reusing the canonical
`ProbabilityTheory.gpGramMatrix`. -/
noncomputable abbrev kernelGramMatrix {ι : Type*} (x : ι → X) : Matrix ι ι ℝ :=
  ProbabilityTheory.gpGramMatrix (scalarKernel H) x

/-- Unfolding equation for `kernelGramMatrix`. -/
theorem kernelGramMatrix_def {ι : Type*} (x : ι → X) :
    kernelGramMatrix H x = Matrix.of fun i j ↦ scalarKernel H (x i) (x j) :=
  ProbabilityTheory.gpGramMatrix_def (scalarKernel H) x

/-- Entrywise evaluation of `kernelGramMatrix`. -/
theorem kernelGramMatrix_apply {ι : Type*} (x : ι → X) (i j : ι) :
    kernelGramMatrix H x i j = scalarKernel H (x i) (x j) :=
  ProbabilityTheory.gpGramMatrix_apply (scalarKernel H) x i j

/-- `kernelGramMatrix H x` coincides with `Matrix.gram ℝ (fun i ↦ featureVec H (x i))`. -/
theorem kernelGramMatrix_eq_gram {ι : Type*} (x : ι → X) :
    kernelGramMatrix H x = Matrix.gram ℝ (fun i ↦ featureVec H (x i)) := by
  ext i j
  rw [kernelGramMatrix_apply, Matrix.gram_apply, inner_featureVec_featureVec]

/-- `kernelGramMatrix H x` is symmetric. -/
theorem isSymm_kernelGramMatrix {ι : Type*} (x : ι → X) :
    (kernelGramMatrix H x).IsSymm :=
  ProbabilityTheory.isSymm_gpGramMatrix (scalarKernel_comm H) x

/-- The inverse `(kernelGramMatrix H x)⁻¹` is symmetric. -/
theorem isSymm_kernelGramMatrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) :
    (kernelGramMatrix H x)⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_kernelGramMatrix H x).eq]

/-- `kernelGramMatrix H x` is positive semidefinite. -/
theorem posSemidef_kernelGramMatrix {ι : Type*} [Finite ι] (x : ι → X) :
    (kernelGramMatrix H x).PosSemidef := by
  rw [kernelGramMatrix_eq_gram]
  exact Matrix.posSemidef_gram ℝ (fun i ↦ featureVec H (x i))

/-- `kernelGramMatrix H x` is positive definite iff sample feature vectors are linearly
independent. -/
theorem posDef_kernelGramMatrix_iff {ι : Type*} [Finite ι] (x : ι → X) :
    (kernelGramMatrix H x).PosDef ↔ LinearIndependent ℝ (fun i ↦ featureVec H (x i)) := by
  rw [kernelGramMatrix_eq_gram, Matrix.posDef_gram_iff_linearIndependent]

/-- `‖weightedMeanElement H w x‖ ^ 2 = dotProduct w (kernelGramMatrix H x *ᵥ w)`. -/
theorem norm_weightedMeanElement_sq_eq_dotProduct_mulVec {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (x : ι → X) :
    ‖weightedMeanElement H w x‖ ^ 2 = dotProduct w (kernelGramMatrix H x *ᵥ w) := by
  rw [norm_weightedMeanElement_sq]
  simp only [dotProduct, mulVec, kernelGramMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Cross-covariance vector `i ↦ scalarKernel H xStar (x i)` between `xStar` and `x`. -/
noncomputable def kernelCrossVec {ι : Type*} (x : ι → X) (xStar : X) : ι → ℝ :=
  fun i ↦ scalarKernel H xStar (x i)

/-- Unfolding equation for `kernelCrossVec`. -/
theorem kernelCrossVec_def {ι : Type*} (x : ι → X) (xStar : X) :
    kernelCrossVec H x xStar = fun i ↦ scalarKernel H xStar (x i) := by rfl

/-- Componentwise evaluation of `kernelCrossVec`. -/
@[simp]
theorem kernelCrossVec_apply {ι : Type*} (x : ι → X) (xStar : X) (i : ι) :
    kernelCrossVec H x xStar i = scalarKernel H xStar (x i) := by rfl

/-- Symmetry bridge: `kernelCrossVec H x xStar` equals
`ProbabilityTheory.gpCrossCov (scalarKernel H) x xStar`. -/
theorem kernelCrossVec_eq_gpCrossCov {ι : Type*} (x : ι → X) (xStar : X) :
    kernelCrossVec H x xStar = ProbabilityTheory.gpCrossCov (scalarKernel H) x xStar := by
  ext i
  rw [kernelCrossVec_apply, ProbabilityTheory.gpCrossCov_apply]
  exact scalarKernel_comm H xStar (x i)

/-- `kernelCrossVec H x (x i)` equals the `i`-th column of `kernelGramMatrix H x`. -/
theorem kernelCrossVec_sample_eq_mulVec_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (i : ι) :
    kernelCrossVec H x (x i) = kernelGramMatrix H x *ᵥ Pi.single i 1 := by
  ext j
  rw [Matrix.mulVec_single_one, Matrix.col_apply, kernelCrossVec_apply, kernelGramMatrix_apply,
    scalarKernel_comm]

/-- When `(kernelGramMatrix H x).det ≠ 0`, `K⁻¹ *ᵥ kernelCrossVec H x (x i) = Pi.single i 1`. -/
theorem kernelGramMatrix_inv_mulVec_kernelCrossVec_sample {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → X} (hdet : (kernelGramMatrix H x).det ≠ 0) (i : ι) :
    (kernelGramMatrix H x)⁻¹ *ᵥ kernelCrossVec H x (x i) = Pi.single i 1 := by
  rw [kernelCrossVec_sample_eq_mulVec_single, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-- Symmetry of the bilinear form `(u, v) ↦ u ⬝ᵥ (K⁻¹ *ᵥ v)`. -/
theorem dotProduct_kernelGramMatrix_inv_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (u v : ι → ℝ) :
    dotProduct u ((kernelGramMatrix H x)⁻¹ *ᵥ v) =
      dotProduct ((kernelGramMatrix H x)⁻¹ *ᵥ u) v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_kernelGramMatrix_inv H x).eq]

/-- Any `weightedMeanElement H w x` belongs to `RKHS.sampleSubspace H x`. -/
theorem weightedMeanElement_mem_sampleSubspace {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (x : ι → X) :
    weightedMeanElement H w x ∈ RKHS.sampleSubspace H x := by
  rw [weightedMeanElement_def]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  exact Submodule.smul_mem _ (w i) (RKHS.kerFun_one_mem_sampleSubspace x i)

/-- **Orthogonal projection formula onto `RKHS.sampleSubspace H x`**: when `kernelGramMatrix H x`
is invertible, `RKHS.sampleProj H x g = weightedMeanElement H (K⁻¹ *ᵥ (i ↦ ⟪g, Φ(x_i)⟫)) x`. -/
theorem sampleProj_eq_weightedMeanElement {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → X} (hK : IsUnit (kernelGramMatrix H x)) (g : H) :
    RKHS.sampleProj H x g =
      weightedMeanElement H
        ((kernelGramMatrix H x)⁻¹ *ᵥ fun i ↦ ⟪g, featureVec H (x i)⟫_ℝ) x := by
  rw [RKHS.sampleProj_def]
  let c : ι → ℝ := fun i ↦ ⟪g, featureVec H (x i)⟫_ℝ
  let w : ι → ℝ := (kernelGramMatrix H x)⁻¹ *ᵥ c
  let u : H := weightedMeanElement H w x
  have hu_mem : u ∈ RKHS.sampleSubspace H x := weightedMeanElement_mem_sampleSubspace H w x
  have hdet : IsUnit (kernelGramMatrix H x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hK
  have hKw : kernelGramMatrix H x *ᵥ w = c := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have Dinner (i : ι) : ⟪featureVec H (x i), g - u⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_comm g (featureVec H (x i))]
    have hu_i : ⟪featureVec H (x i), u⟫_ℝ = (kernelGramMatrix H x *ᵥ w) i := by
      simp only [u, weightedMeanElement_def, inner_sum, real_inner_smul_right,
        inner_featureVec_featureVec, mulVec, dotProduct, kernelGramMatrix_apply, mul_comm]
    rw [hu_i, hKw]
    exact sub_self (c i)
  have horth (v : H) (hv : v ∈ RKHS.sampleSubspace H x) : ⟪v, g - u⟫_ℝ = 0 := by
    rw [RKHS.sampleSubspace_def] at hv
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact Dinner i
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [inner_add_left, hy₁, hy₂, add_zero]
    | smul a y _ hy => rw [real_inner_smul_left, hy, mul_zero]
  let p : H := (RKHS.sampleSubspace H x).starProjection g
  have hp_mem : p ∈ RKHS.sampleSubspace H x :=
    (RKHS.sampleSubspace H x).starProjection_apply_mem g
  have hpu_mem : p - u ∈ RKHS.sampleSubspace H x := Submodule.sub_mem _ hp_mem hu_mem
  have h1 : ⟪g - p, p - u⟫_ℝ = 0 :=
    (RKHS.sampleSubspace H x).starProjection_inner_eq_zero g (p - u) hpu_mem
  have h2 : ⟪p - u, g - u⟫_ℝ = 0 := horth (p - u) hpu_mem
  have hself : ⟪p - u, p - u⟫_ℝ = 0 := by
    calc
      ⟪p - u, p - u⟫_ℝ = ⟪p - u, (g - u) - (g - p)⟫_ℝ := by congr 1; abel
      _ = ⟪p - u, g - u⟫_ℝ - ⟪g - p, p - u⟫_ℝ := by
        rw [inner_sub_right, real_inner_comm (p - u) (g - p)]
      _ = 0 := by rw [h2, h1, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- Zero-mean noise-free Gaussian process posterior mean `m(x_⋆) = k(x_⋆, X) K⁻¹ y` (Eq. 10). -/
noncomputable def gpPosteriorMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (y : ι → ℝ) (xStar : X) : ℝ :=
  dotProduct (kernelCrossVec H x xStar) ((kernelGramMatrix H x)⁻¹ *ᵥ y)

/-- Unfolding equation for `gpPosteriorMean`. -/
theorem gpPosteriorMean_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (y : ι → ℝ) (xStar : X) :
    gpPosteriorMean H x y xStar =
      dotProduct (kernelCrossVec H x xStar) ((kernelGramMatrix H x)⁻¹ *ᵥ y) := by rfl

/-- Bridge to canonical `ProbabilityTheory.gpPosteriorMean` at zero prior mean and zero noise. -/
theorem gpPosteriorMean_eq_probabilityTheory {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (y : ι → ℝ) (xStar : X) :
    gpPosteriorMean H x y xStar =
      ProbabilityTheory.gpPosteriorMean (0 : X → ℝ) (scalarKernel H) x 0 y xStar := by
  rw [gpPosteriorMean_def, ProbabilityTheory.gpPosteriorMean_apply,
    kernelCrossVec_eq_gpCrossCov, ProbabilityTheory.nuggetMatrix_def]
  have hsub : (y - fun _ : ι ↦ (0 : ℝ)) = y := by ext i; simp
  simp [kernelGramMatrix, hsub]

/-- Pointwise evaluation of `weightedMeanElement H v x` at `u : X`. -/
theorem weightedMeanElement_apply {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (x : ι → X) (u : X) :
    weightedMeanElement H v x u = dotProduct (kernelCrossVec H x u) v := by
  rw [← inner_featureVec_right H (weightedMeanElement H v x) u,
    weightedMeanElement_def, sum_inner, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_featureVec_featureVec, scalarKernel_comm,
    kernelCrossVec_apply, mul_comm]

/-- `gpPosteriorMean H x y xStar` is the evaluation of `weightedMeanElement H (K⁻¹ *ᵥ y) x`. -/
theorem gpPosteriorMean_eq_weightedMeanElement_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (y : ι → ℝ) (xStar : X) :
    gpPosteriorMean H x y xStar =
      weightedMeanElement H ((kernelGramMatrix H x)⁻¹ *ᵥ y) x xStar :=
  (weightedMeanElement_apply H ((kernelGramMatrix H x)⁻¹ *ᵥ y) x xStar).symm

/-- Exact interpolation of `gpPosteriorMean` at sample locations when `K.det ≠ 0`. -/
theorem gpPosteriorMean_sample_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → X} (hdet : (kernelGramMatrix H x).det ≠ 0) (y : ι → ℝ) (i : ι) :
    gpPosteriorMean H x y (x i) = y i := by
  rw [gpPosteriorMean_def, dotProduct_kernelGramMatrix_inv_mulVec,
    kernelGramMatrix_inv_mulVec_kernelCrossVec_sample H hdet i]
  simp [dotProduct, Pi.single_apply]

/-- For `f : H`, `gpPosteriorMean H x (fun i ↦ f (x i)) xStar = RKHS.sampleProj H x f xStar`. -/
theorem gpPosteriorMean_eq_sampleProj_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → X} (hK : IsUnit (kernelGramMatrix H x)) (f : H) (xStar : X) :
    gpPosteriorMean H x (fun i ↦ f (x i)) xStar = RKHS.sampleProj H x f xStar := by
  have hproj := sampleProj_eq_weightedMeanElement H hK f
  simp only [inner_featureVec_right] at hproj
  rw [hproj, ← gpPosteriorMean_eq_weightedMeanElement_apply]

/-- Zero-noise Gaussian process posterior covariance `k(x_⋆, x_⋆') - k(x_⋆, X) K⁻¹ k(X, x_⋆')`
(Equation 11). -/
noncomputable def gpPosteriorCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (xStar xStar' : X) : ℝ :=
  scalarKernel H xStar xStar' -
    dotProduct (kernelCrossVec H x xStar)
      ((kernelGramMatrix H x)⁻¹ *ᵥ kernelCrossVec H x xStar')

/-- Unfolding equation for `gpPosteriorCov`. -/
theorem gpPosteriorCov_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (xStar xStar' : X) :
    gpPosteriorCov H x xStar xStar' =
      scalarKernel H xStar xStar' -
        dotProduct (kernelCrossVec H x xStar)
          ((kernelGramMatrix H x)⁻¹ *ᵥ kernelCrossVec H x xStar') := by rfl

/-- Bridge to canonical `ProbabilityTheory.gpPosteriorCov` at zero observation noise. -/
theorem gpPosteriorCov_eq_probabilityTheory {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (xStar xStar' : X) :
    gpPosteriorCov H x xStar xStar' =
      ProbabilityTheory.gpPosteriorCov (scalarKernel H) x 0 xStar xStar' := by
  rw [gpPosteriorCov_def, ProbabilityTheory.gpPosteriorCov_apply,
    kernelCrossVec_eq_gpCrossCov, kernelCrossVec_eq_gpCrossCov,
    ProbabilityTheory.nuggetMatrix_def]
  simp [kernelGramMatrix]

/-- Symmetry of `gpPosteriorCov`. -/
theorem gpPosteriorCov_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (xStar xStar' : X) :
    gpPosteriorCov H x xStar xStar' = gpPosteriorCov H x xStar' xStar := by
  rw [gpPosteriorCov_def, gpPosteriorCov_def, scalarKernel_comm H xStar xStar',
    dotProduct_kernelGramMatrix_inv_mulVec, dotProduct_comm]

/-- Posterior covariance vanishes when the first query point is a sample site (`K.det ≠ 0`). -/
theorem gpPosteriorCov_sample_left_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → X} (hdet : (kernelGramMatrix H x).det ≠ 0) (i : ι) (xStar' : X) :
    gpPosteriorCov H x (x i) xStar' = 0 := by
  rw [gpPosteriorCov_def, dotProduct_kernelGramMatrix_inv_mulVec,
    kernelGramMatrix_inv_mulVec_kernelCrossVec_sample H hdet i]
  simp [dotProduct, Pi.single_apply, scalarKernel_comm]

/-- Posterior covariance vanishes when the second query point is a sample site (`K.det ≠ 0`). -/
theorem gpPosteriorCov_sample_right_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → X} (hdet : (kernelGramMatrix H x).det ≠ 0) (xStar : X) (i : ι) :
    gpPosteriorCov H x xStar (x i) = 0 := by
  rw [gpPosteriorCov_comm, gpPosteriorCov_sample_left_eq_zero H hdet i xStar]

/-- Residual inner-product representation of `gpPosteriorCov` when `K` is invertible. -/
theorem gpPosteriorCov_eq_inner_residual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → X} (hK : IsUnit (kernelGramMatrix H x)) (xStar xStar' : X) :
    gpPosteriorCov H x xStar xStar' =
      ⟪featureVec H xStar - RKHS.sampleProj H x (featureVec H xStar),
        featureVec H xStar' - RKHS.sampleProj H x (featureVec H xStar')⟫_ℝ := by
  have horth1 :
      ⟪RKHS.sampleProj H x (featureVec H xStar),
        featureVec H xStar' - RKHS.sampleProj H x (featureVec H xStar')⟫_ℝ = 0 := by
    rw [RKHS.sampleProj_def H x (featureVec H xStar'), real_inner_comm]
    exact (RKHS.sampleSubspace H x).starProjection_inner_eq_zero (featureVec H xStar') _
      (RKHS.sampleProj_mem x (featureVec H xStar))
  rw [inner_sub_left, horth1, sub_zero, inner_sub_right, inner_featureVec_featureVec]
  have hproj := sampleProj_eq_weightedMeanElement H hK (featureVec H xStar')
  have hcross :
      (fun i ↦ ⟪featureVec H xStar', featureVec H (x i)⟫_ℝ) = kernelCrossVec H x xStar' := by
    ext i
    rw [inner_featureVec_featureVec, kernelCrossVec_apply]
  rw [hcross] at hproj
  rw [hproj, inner_featureVec_left, weightedMeanElement_apply, gpPosteriorCov_def]

/-- Nonnegativity of `gpPosteriorCov H x xStar xStar` when `K` is invertible. -/
theorem gpPosteriorCov_self_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → X} (hK : IsUnit (kernelGramMatrix H x)) (xStar : X) :
    0 ≤ gpPosteriorCov H x xStar xStar := by
  rw [gpPosteriorCov_eq_inner_residual H hK xStar xStar]
  exact real_inner_self_nonneg

end GPPosterior

/-! ### 2. Bayesian quadrature weights, mean element, and integral estimator -/

section BQEstimator

variable (H : Type*) {X : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- Vector of kernel expectations `z_i = ∫ u, scalarKernel H u (x i) ∂p` (Equation 17). -/
noncomputable def kernelExpectationVec {ι : Type*} (p : Measure X) (x : ι → X) : ι → ℝ :=
  fun i ↦ ∫ u, scalarKernel H u (x i) ∂p

/-- Unfolding equation for `kernelExpectationVec`. -/
theorem kernelExpectationVec_def {ι : Type*} (p : Measure X) (x : ι → X) :
    kernelExpectationVec H p x = fun i ↦ ∫ u, scalarKernel H u (x i) ∂p := by rfl

/-- Componentwise evaluation of `kernelExpectationVec`. -/
@[simp]
theorem kernelExpectationVec_apply {ι : Type*} (p : Measure X) (x : ι → X) (i : ι) :
    kernelExpectationVec H p x i = ∫ u, scalarKernel H u (x i) ∂p := by rfl

/-- `kernelExpectationVec H p x i = ⟪meanElement H p, featureVec H (x i)⟫_ℝ`. -/
theorem kernelExpectationVec_apply_eq_inner_meanElement {ι : Type*}
    {p : Measure X} (hp : Integrable (featureVec H) p) (x : ι → X) (i : ι) :
    kernelExpectationVec H p x i = ⟪meanElement H p, featureVec H (x i)⟫_ℝ :=
  (inner_meanElement_featureVec H hp (x i)).symm

/-- Bayesian quadrature weight vector `w_BQ = K⁻¹ z` (Equation 20). -/
noncomputable def bqWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Measure X) (x : ι → X) : ι → ℝ :=
  (kernelGramMatrix H x)⁻¹ *ᵥ kernelExpectationVec H p x

/-- Unfolding equation for `bqWeights`. -/
theorem bqWeights_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Measure X) (x : ι → X) :
    bqWeights H p x = (kernelGramMatrix H x)⁻¹ *ᵥ kernelExpectationVec H p x := by rfl

/-- Componentwise expansion `bqWeights H p x n = ∑ m, z_m * K⁻¹_{n m}`. -/
theorem bqWeights_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Measure X) (x : ι → X) (n : ι) :
    bqWeights H p x n =
      ∑ m : ι, kernelExpectationVec H p x m * (kernelGramMatrix H x)⁻¹ n m := by
  simp only [bqWeights_def, mulVec, dotProduct, mul_comm]

/-- Bayesian quadrature empirical mean element `μ_{q_BQ} = ∑ i, w_BQ^{(i)} Φ(x_i) ∈ H`. -/
noncomputable def bqMeanElement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Measure X) (x : ι → X) : H :=
  weightedMeanElement H (bqWeights H p x) x

/-- Unfolding equation for `bqMeanElement`. -/
theorem bqMeanElement_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Measure X) (x : ι → X) :
    bqMeanElement H p x = weightedMeanElement H (bqWeights H p x) x := by rfl

/-- `bqMeanElement H p x` lies in `RKHS.sampleSubspace H x`. -/
theorem bqMeanElement_mem_sampleSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Measure X) (x : ι → X) :
    bqMeanElement H p x ∈ RKHS.sampleSubspace H x :=
  weightedMeanElement_mem_sampleSubspace H (bqWeights H p x) x

/-- **Orthogonal projection identity**:
`bqMeanElement H p x = RKHS.sampleProj H x (meanElement H p)`. -/
theorem bqMeanElement_eq_sampleProj_meanElement {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) :
    bqMeanElement H p x = RKHS.sampleProj H x (meanElement H p) := by
  rw [sampleProj_eq_weightedMeanElement H hK (meanElement H p), bqMeanElement_def, bqWeights_def]
  congr 2
  ext i
  exact kernelExpectationVec_apply_eq_inner_meanElement H hp x i

/-- Bayesian quadrature integral estimator `E_GP[Z] = z^T K⁻¹ y` (Equations 16 and 18). -/
noncomputable def bqEstimator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Measure X) (x : ι → X) (y : ι → ℝ) : ℝ :=
  dotProduct (kernelExpectationVec H p x) ((kernelGramMatrix H x)⁻¹ *ᵥ y)

/-- Unfolding equation for `bqEstimator`. -/
theorem bqEstimator_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Measure X) (x : ι → X) (y : ι → ℝ) :
    bqEstimator H p x y =
      dotProduct (kernelExpectationVec H p x) ((kernelGramMatrix H x)⁻¹ *ᵥ y) := by rfl

/-- `bqEstimator H p x y = dotProduct (bqWeights H p x) y`. -/
theorem bqEstimator_eq_dotProduct_bqWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Measure X) (x : ι → X) (y : ι → ℝ) :
    bqEstimator H p x y = dotProduct (bqWeights H p x) y := by
  rw [bqEstimator_def, dotProduct_kernelGramMatrix_inv_mulVec, bqWeights_def]

/-- `bqEstimator H p x (fun i ↦ f (x i)) = weightedQuadrature (bqWeights H p x) x f` (Eq. 19). -/
theorem bqEstimator_eq_weightedQuadrature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Measure X) (x : ι → X) (f : X → ℝ) :
    bqEstimator H p x (fun i ↦ f (x i)) = weightedQuadrature (bqWeights H p x) x f := by
  rw [bqEstimator_eq_dotProduct_bqWeights, weightedQuadrature_def, dotProduct]

/-- Integrating the GP posterior mean against `p` yields `bqEstimator H p x y` (Eqs. 14–16). -/
theorem integral_gpPosteriorMean_eq_bqEstimator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} (hp : Integrable (featureVec H) p) (x : ι → X) (y : ι → ℝ) :
    (∫ u, gpPosteriorMean H x y u ∂p) = bqEstimator H p x y := by
  let v : ι → ℝ := (kernelGramMatrix H x)⁻¹ *ᵥ y
  have hfun : (fun u ↦ gpPosteriorMean H x y u) = weightedMeanElement H v x := by
    ext u
    exact gpPosteriorMean_eq_weightedMeanElement_apply H x y u
  rw [hfun, ← targetIntegral_def, targetIntegral_eq_inner_meanElement H hp,
    real_inner_comm, inner_meanElement_weightedMeanElement H hp, bqEstimator_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [kernelExpectationVec_apply, mul_comm]

/-- For `f : H`, `bqEstimator H p x (fun i ↦ f (x i)) = ⟪f, bqMeanElement H p x⟫_ℝ`. -/
theorem bqEstimator_eval_eq_inner_bqMeanElement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Measure X) (x : ι → X) (f : H) :
    bqEstimator H p x (fun i ↦ f (x i)) = ⟪f, bqMeanElement H p x⟫_ℝ := by
  rw [bqEstimator_eq_weightedQuadrature, weightedQuadrature_eq_inner_weightedMeanElement,
    bqMeanElement_def]

end BQEstimator

/-! ### 3. BQ posterior variance, Proposition 1 (MMD equivalence), and Pythagorean optimality -/

section BQVariance

variable (H : Type*) {X : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- Bayesian quadrature posterior variance `ε²_BQ = ∫∫ k dp dp - z^T K⁻¹ z` (Equation 22). -/
noncomputable def bqVarianceSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Measure X) (x : ι → X) : ℝ :=
  (∫ y, ∫ u, scalarKernel H u y ∂p ∂p) -
    dotProduct (kernelExpectationVec H p x)
      ((kernelGramMatrix H x)⁻¹ *ᵥ kernelExpectationVec H p x)

/-- Unfolding equation for `bqVarianceSq`. -/
theorem bqVarianceSq_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Measure X) (x : ι → X) :
    bqVarianceSq H p x =
      (∫ y, ∫ u, scalarKernel H u y ∂p ∂p) -
        dotProduct (kernelExpectationVec H p x)
          ((kernelGramMatrix H x)⁻¹ *ᵥ kernelExpectationVec H p x) := by rfl

/-- Bayesian quadrature posterior standard deviation `ε_BQ = √(ε²_BQ)`. -/
noncomputable def bqVariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Measure X) (x : ι → X) : ℝ :=
  Real.sqrt (bqVarianceSq H p x)

/-- Unfolding equation for `bqVariance`. -/
theorem bqVariance_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Measure X) (x : ι → X) :
    bqVariance H p x = Real.sqrt (bqVarianceSq H p x) := by rfl

/-- `⟪meanElement H p, bqMeanElement H p x⟫_ℝ = z^T K⁻¹ z`. -/
theorem inner_meanElement_bqMeanElement {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} (hp : Integrable (featureVec H) p) (x : ι → X) :
    ⟪meanElement H p, bqMeanElement H p x⟫_ℝ =
      dotProduct (kernelExpectationVec H p x)
        ((kernelGramMatrix H x)⁻¹ *ᵥ kernelExpectationVec H p x) := by
  rw [bqMeanElement_def, inner_meanElement_weightedMeanElement H hp,
    dotProduct_kernelGramMatrix_inv_mulVec, ← bqWeights_def, dotProduct]
  rfl

/-- Double-integral identity: `∫∫ gpPosteriorCov H x u y ∂p ∂p = bqVarianceSq H p x`. -/
theorem double_integral_gpPosteriorCov_eq_bqVarianceSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} (hp : Integrable (featureVec H) p) (x : ι → X) :
    (∫ y, ∫ u, gpPosteriorCov H x u y ∂p ∂p) = bqVarianceSq H p x := by
  have dinner (y : X) :
      (∫ u, gpPosteriorCov H x u y ∂p) =
        (meanElement H p - bqMeanElement H p x) y := by
    let g : H :=
      featureVec H y -
        weightedMeanElement H ((kernelGramMatrix H x)⁻¹ *ᵥ kernelCrossVec H x y) x
    have hfun : (fun u ↦ gpPosteriorCov H x u y) = g := by
      ext u
      rw [gpPosteriorCov_def, ← weightedMeanElement_apply, ← featureVec_apply H y u,
        RKHS.coe_sub, Pi.sub_apply]
    rw [hfun, ← targetIntegral_def, targetIntegral_eq_inner_meanElement H hp g]
    dsimp [g]
    rw [inner_sub_left, inner_featureVec_left,
      real_inner_comm (meanElement H p)
        (weightedMeanElement H ((kernelGramMatrix H x)⁻¹ *ᵥ kernelCrossVec H x y) x),
      inner_meanElement_weightedMeanElement H hp, RKHS.coe_sub, Pi.sub_apply]
    congr 1
    have hdot :
        (∑ i : ι, ((kernelGramMatrix H x)⁻¹ *ᵥ kernelCrossVec H x y) i *
            ∫ u, scalarKernel H u (x i) ∂p) =
          dotProduct (kernelExpectationVec H p x)
            ((kernelGramMatrix H x)⁻¹ *ᵥ kernelCrossVec H x y) := by
      simp only [dotProduct, kernelExpectationVec_apply, mul_comm]
    rw [hdot, dotProduct_kernelGramMatrix_inv_mulVec, ← bqWeights_def,
      bqMeanElement_def, weightedMeanElement_apply, dotProduct_comm]
  simp_rw [dinner]
  rw [← targetIntegral_def,
    targetIntegral_eq_inner_meanElement H hp (meanElement H p - bqMeanElement H p x),
    inner_sub_left, inner_meanElement_meanElement H hp hp,
    real_inner_comm (meanElement H p) (bqMeanElement H p x),
    inner_meanElement_bqMeanElement H hp x, bqVarianceSq_def]

/-- The residual `meanElement H p - bqMeanElement H p x` is orthogonal to `RKHS.sampleSubspace`. -/
theorem inner_meanElement_sub_bqMeanElement_eq_zero_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) {v : H} (hv : v ∈ RKHS.sampleSubspace H x) :
    ⟪meanElement H p - bqMeanElement H p x, v⟫_ℝ = 0 := by
  rw [bqMeanElement_eq_sampleProj_meanElement H hK hp, RKHS.sampleProj_def]
  exact (RKHS.sampleSubspace H x).starProjection_inner_eq_zero (meanElement H p) v hv

/-- `‖bqMeanElement H p x‖ ^ 2 = ⟪meanElement H p, bqMeanElement H p x⟫_ℝ`. -/
theorem norm_bqMeanElement_sq_eq_inner_meanElement {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) :
    ‖bqMeanElement H p x‖ ^ 2 = ⟪meanElement H p, bqMeanElement H p x⟫_ℝ := by
  have horth := inner_meanElement_sub_bqMeanElement_eq_zero_of_mem H hK hp
    (bqMeanElement_mem_sampleSubspace H p x)
  rw [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq] at horth
  exact horth.symm

/-- **Proposition 1 (mean-element discrepancy form)**:
`bqVarianceSq H p x = ‖meanElement H p - bqMeanElement H p x‖ ^ 2`. -/
theorem bqVarianceSq_eq_norm_meanElement_sub_bqMeanElement_sq {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) :
    bqVarianceSq H p x = ‖meanElement H p - bqMeanElement H p x‖ ^ 2 := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
    inner_meanElement_meanElement H hp hp,
    norm_bqMeanElement_sq_eq_inner_meanElement H hK hp,
    inner_meanElement_bqMeanElement H hp x, bqVarianceSq_def]
  ring

/-- **Proposition 1 (weighted MMD form)**:
`bqVarianceSq H p x = weightedMMDSq H p (bqWeights H p x) x`. -/
theorem bqVarianceSq_eq_weightedMMDSq_bqWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) :
    bqVarianceSq H p x = weightedMMDSq H p (bqWeights H p x) x := by
  rw [weightedMMDSq_def, ← bqMeanElement_def]
  exact bqVarianceSq_eq_norm_meanElement_sub_bqMeanElement_sq H hK hp

/-- `bqVarianceSq H p x = ‖meanElement H p - RKHS.sampleProj H x (meanElement H p)‖ ^ 2`. -/
theorem bqVarianceSq_eq_norm_meanElement_sub_sampleProj_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) :
    bqVarianceSq H p x =
      ‖meanElement H p - RKHS.sampleProj H x (meanElement H p)‖ ^ 2 := by
  rw [bqVarianceSq_eq_norm_meanElement_sub_bqMeanElement_sq H hK hp,
    bqMeanElement_eq_sampleProj_meanElement H hK hp]

/-- Nonnegativity of `bqVarianceSq H p x`. -/
theorem bqVarianceSq_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) :
    0 ≤ bqVarianceSq H p x := by
  rw [bqVarianceSq_eq_norm_meanElement_sub_bqMeanElement_sq H hK hp]
  exact sq_nonneg _

/-- `bqVariance H p x = ‖meanElement H p - bqMeanElement H p x‖`. -/
theorem bqVariance_eq_norm_meanElement_sub_bqMeanElement {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) :
    bqVariance H p x = ‖meanElement H p - bqMeanElement H p x‖ := by
  rw [bqVariance_def, bqVarianceSq_eq_norm_meanElement_sub_bqMeanElement_sq H hK hp,
    Real.sqrt_sq (norm_nonneg _)]

/-- `bqVariance H p x ^ 2 = bqVarianceSq H p x`. -/
theorem bqVariance_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) :
    bqVariance H p x ^ 2 = bqVarianceSq H p x :=
  Real.sq_sqrt (bqVarianceSq_nonneg H hK hp)

/-- **Pythagorean decomposition**: for any weight vector `w : ι → ℝ`,
`weightedMMDSq H p w x = bqVarianceSq H p x + ‖bqMeanElement H p x - weightedMeanElement H w x‖²`.
-/
theorem weightedMMDSq_eq_bqVarianceSq_add_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) (w : ι → ℝ) :
    weightedMMDSq H p w x =
      bqVarianceSq H p x + ‖bqMeanElement H p x - weightedMeanElement H w x‖ ^ 2 := by
  have hmem : bqMeanElement H p x - weightedMeanElement H w x ∈ RKHS.sampleSubspace H x :=
    Submodule.sub_mem _ (bqMeanElement_mem_sampleSubspace H p x)
      (weightedMeanElement_mem_sampleSubspace H w x)
  have horth := inner_meanElement_sub_bqMeanElement_eq_zero_of_mem H hK hp hmem
  have hsplit :
      meanElement H p - weightedMeanElement H w x =
        (meanElement H p - bqMeanElement H p x) +
          (bqMeanElement H p x - weightedMeanElement H w x) := by abel
  rw [weightedMMDSq_def, hsplit, norm_add_sq_real, horth, mul_zero, add_zero,
    bqVarianceSq_eq_norm_meanElement_sub_bqMeanElement_sq H hK hp]

/-- **Gram quadratic-form decomposition**:
`weightedMMDSq H p w x = bqVarianceSq H p x + (w - w_BQ)^T K (w - w_BQ)`. -/
theorem weightedMMDSq_eq_bqVarianceSq_add_gram_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) (w : ι → ℝ) :
    weightedMMDSq H p w x =
      bqVarianceSq H p x +
        dotProduct (w - bqWeights H p x)
          (kernelGramMatrix H x *ᵥ (w - bqWeights H p x)) := by
  rw [weightedMMDSq_eq_bqVarianceSq_add_norm_sq H hK hp w,
    norm_sub_rev (bqMeanElement H p x) (weightedMeanElement H w x)]
  congr 1
  have hsub :
      weightedMeanElement H w x - bqMeanElement H p x =
        weightedMeanElement H (w - bqWeights H p x) x := by
    simp only [bqMeanElement_def, weightedMeanElement_def, ← Finset.sum_sub_distrib,
      sub_smul, Pi.sub_apply]
  rw [hsub, norm_weightedMeanElement_sq_eq_dotProduct_mulVec]

/-- Global optimality of BQ weights: `bqVarianceSq H p x ≤ weightedMMDSq H p w x` for all `w`. -/
theorem bqVarianceSq_le_weightedMMDSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) (w : ι → ℝ) :
    bqVarianceSq H p x ≤ weightedMMDSq H p w x := by
  rw [weightedMMDSq_eq_bqVarianceSq_add_norm_sq H hK hp w]
  linarith [sq_nonneg ‖bqMeanElement H p x - weightedMeanElement H w x‖]

/-- Unique optimality of BQ weights when `kernelGramMatrix H x` is positive definite. -/
theorem weightedMMDSq_eq_bqVarianceSq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hpos : (kernelGramMatrix H x).PosDef)
    (hp : Integrable (featureVec H) p) (w : ι → ℝ) :
    weightedMMDSq H p w x = bqVarianceSq H p x ↔ w = bqWeights H p x := by
  have hK : IsUnit (kernelGramMatrix H x) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hpos.det_pos.ne')
  rw [weightedMMDSq_eq_bqVarianceSq_add_gram_quad H hK hp w, add_eq_left]
  constructor
  · intro hzero
    by_contra hne
    have hlt := hpos.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    simp only [star_trivial] at hlt
    linarith
  · rintro rfl
    simp

end BQVariance

end Papers.arxiv_1204_1664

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

public import PaperLib.Statistics.GaussianProcess.Calibration
public import Mathlib.Probability.CondVar
public import Papers.arxiv_1204_1664.BayesianQuadrature
public import Papers.arxiv_1204_1664.HerdingCounterexample
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import PaperLib.Probability.Moments.ConditionalVariance
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration

/-!
# Gaussian Process Prior & Posterior Derivation of Bayesian Quadrature

Formalization of the probabilistic Gaussian process prior and posterior derivation of Bayesian
Quadrature (Sections 3.1 Eqs. 9–19, 3.2 Eqs. 21–22, line 247 constancy of posterior variance, and
Section 4 Proposition 1 & line 279 Bayes optimality) of Huszár and Duvenaud (UAI 2012;
`arXiv:1204.1664v3`, 2016), directly on a zero-mean Gaussian process `f : X → Ω → ℝ` satisfying
`ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P`.

## Main declarations

* `Papers.arxiv_1204_1664.gp_condDistrib_eq`,
  `Papers.arxiv_1204_1664.gp_residual_indepFun_obs`: finite-dimensional GP posterior
  conditional distribution and residual independence/variance (Section 3.1, Eqs. 9–11).
* `Papers.arxiv_1204_1664.gpIntegral`, `Papers.arxiv_1204_1664.gp_integral_zero_mean`,
  `Papers.arxiv_1204_1664.gp_integral_sub_bqEstimator_orth_measurable`,
  `Papers.arxiv_1204_1664.gp_integral_expectation_eq_bqEstimator`,
  `Papers.arxiv_1204_1664.condExp_gpIntegral_eq_bqEstimator`,
  `Papers.arxiv_1204_1664.condExp_gpIntegral_eq_bqEstimator_of_measurable_eval`: GP integral
  random variable `Z_{f,p} = ∫ x, f x ω ∂p`, zero prior expectation, $L^2(P)$-orthogonality of
  the BQ residual to all measurable functions of the observations, unbiasedness, and exact
  conditional expectation
  `P[gpIntegral p f | m_obs] =ᵐ[P] fun ω ↦ bqEstimator H p x (fun i ↦ f (x i) ω)`
  (Section 3.1, Eqs. 12–19).
* `Papers.arxiv_1204_1664.gp_integral_sub_bqEstimator_sq_expectation_eq_bqVarianceSq`,
  `Papers.arxiv_1204_1664.gp_integral_sub_bqEstimator_sq_mul_measurable`,
  `Papers.arxiv_1204_1664.condVar_gpIntegral_eq_bqVarianceSq`,
  `Papers.arxiv_1204_1664.condVar_gpIntegral_eq_weightedMMDSq`,
  `Papers.arxiv_1204_1664.gp_integral_sub_weightedQuadrature_sq_expectation_eq_weightedMMDSq`,
  `Papers.arxiv_1204_1664.gp_bayes_risk_decomp`,
  `Papers.arxiv_1204_1664.bqVarianceSq_le_measurable_gp_mse`,
  `Papers.arxiv_1204_1664.measurable_gp_mse_eq_bqVarianceSq_iff`,
  `Papers.arxiv_1204_1664.bqVarianceSq_eq_iInf_measurable_gp_mse`: GP posterior MSE and
  conditional variance identities `Var[gpIntegral p f; P | m_obs] =ᵐ[P] fun _ ↦ bqVarianceSq H p x`,
  Proposition 1 in both conditional-variance and prior-MSE forms on `f ~ GP(0, k)`, Pythagorean
  Bayes risk decomposition, unique a.s. optimality of `bqEstimator`, and infimum minimax
  characterization (Section 3.2, Eqs. 21–22, line 247, & Section 4).
* `Papers.arxiv_1204_1664.gp_bq_nonvacuity_witness`: explicit joint non-vacuity witness via
  `ProbabilityTheory.gaussianProcessLaw` on `FinTwoRKHS` and `counterexampleMeasure`.
-/

public section

open MeasureTheory ProbabilityTheory Set Function Matrix
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal Complex ProbabilityTheory

namespace Papers.arxiv_1204_1664

/-! ### 1. Finite-dimensional Gaussian process conditioning (Section 3.1, Eqs. 9–11) -/

section FiniteGPConditioning

variable {H X Ω ι τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

omit [IsProbabilityMeasure P] in
private lemma gp_joint_hasLaw {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (x : ι → X) (xStar : τ → X) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (Sum.elim (fun a ↦ f (xStar a) ω) (fun i ↦ f (x i) ω)))
      (multivariateGaussian 0
        (Matrix.of fun p q : τ ⊕ ι ↦ scalarKernel H (Sum.elim xStar x p) (Sum.elim xStar x q)))
      P := by
  have hlaw := hf.hasLaw_toLp (Sum.elim xStar x)
  have hmean : (WithLp.toLp 2 fun i : τ ⊕ ι ↦ (0 : X → ℝ) (Sum.elim xStar x i)) = 0 := by
    ext i; rfl
  have hfun : (fun ω ↦ WithLp.toLp 2 fun i : τ ⊕ ι ↦ f (Sum.elim xStar x i) ω) =
      fun ω ↦ WithLp.toLp 2 (Sum.elim (fun a ↦ f (xStar a) ω) (fun i ↦ f (x i) ω)) := by
    ext ω (a | i) <;> rfl
  rwa [hmean, hfun] at hlaw

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] [Fintype τ]
  [DecidableEq τ] in
private lemma gp_joint_posSemidef {ι' τ' : Type*} [Finite ι'] [Finite τ']
    (x : ι' → X) (xStar : τ' → X) :
    (Matrix.of fun p q : τ' ⊕ ι' ↦
      scalarKernel H (Sum.elim xStar x p) (Sum.elim xStar x q)).PosSemidef := by
  have hgram :
      (Matrix.of fun p q : τ' ⊕ ι' ↦
        scalarKernel H (Sum.elim xStar x p) (Sum.elim xStar x q)) =
        Matrix.gram ℝ (fun p : τ' ⊕ ι' ↦ featureVec H (Sum.elim xStar x p)) := by
    ext p q
    rw [Matrix.of_apply, Matrix.gram_apply, inner_featureVec_featureVec]
  rw [hgram]
  exact Matrix.posSemidef_gram ℝ _

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] [Fintype τ]
  [DecidableEq τ] in
private noncomputable def gpJointCovMatrix (x : ι → X) (xStar : τ → X) :
    Matrix (τ ⊕ ι) (τ ⊕ ι) ℝ :=
  Matrix.of fun p q : τ ⊕ ι ↦ scalarKernel H (Sum.elim xStar x p) (Sum.elim xStar x q)

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] [Fintype τ]
  [DecidableEq τ] in
private lemma gpJointCovMatrix_submatrix_inr (x : ι → X) (xStar : τ → X) :
    (gpJointCovMatrix (H := H) x xStar).submatrix Sum.inr Sum.inr = kernelGramMatrix H x := by
  ext i j; simp [gpJointCovMatrix]

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] [Fintype τ]
  [DecidableEq τ] in
private lemma gpJointCovMatrix_submatrix_inr_posDef {x : ι → X}
    (hK : (kernelGramMatrix H x).PosDef) (xStar : τ → X) :
    ((gpJointCovMatrix (H := H) x xStar).submatrix Sum.inr Sum.inr).PosDef :=
  (gpJointCovMatrix_submatrix_inr (H := H) x xStar).symm ▸ hK

omit [IsProbabilityMeasure P] [DecidableEq τ] in
private lemma gaussianCondMean_gp_eq {x : ι → X} (hK : (kernelGramMatrix H x).PosDef)
    (xStar : τ → X) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace.gaussianCondMean (0 : EuclideanSpace ℝ (τ ⊕ ι))
        (gpJointCovMatrix (H := H) x xStar) y =
      WithLp.toLp 2 fun a ↦ gpPosteriorMean H x y.ofLp (xStar a) := by
  let S := gpJointCovMatrix (H := H) x xStar
  have hS22 := gpJointCovMatrix_submatrix_inr (H := H) x xStar
  have hS22_pd := gpJointCovMatrix_submatrix_inr_posDef (H := H) hK xStar
  rw [EuclideanSpace.gaussianCondMean_of_posDef 0 hS22_pd y]
  ext a
  have happly : ((S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
      (y - (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (τ ⊕ ι))).2)) a =
      ((S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹) *ᵥ
        (y - (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (τ ⊕ ι))).2).ofLp) a := by
    simp [Matrix.toLin'_apply]
  have hm1 : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (τ ⊕ ι))).1 a = 0 := rfl
  have hm2 : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (τ ⊕ ι))).2 = 0 := by
    ext i; rfl
  change (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (τ ⊕ ι))).1 a +
      ((S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
        (y - (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (τ ⊕ ι))).2)) a =
    gpPosteriorMean H x y.ofLp (xStar a)
  rw [hm1, zero_add, happly, hm2, sub_zero, hS22, gpPosteriorMean_def]
  simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.submatrix_apply, S, gpJointCovMatrix,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, dotProduct, Finset.sum_mul, Finset.mul_sum,
    kernelCrossVec_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

omit [IsProbabilityMeasure P] [Fintype τ] [DecidableEq τ] in
private lemma gaussianCondCov_gp_eq {x : ι → X} (hK : (kernelGramMatrix H x).PosDef)
    (xStar : τ → X) :
    Matrix.gaussianCondCov (gpJointCovMatrix (H := H) x xStar) =
      Matrix.of fun a b ↦ gpPosteriorCov H x (xStar a) (xStar b) := by
  let S := gpJointCovMatrix (H := H) x xStar
  have hS22 := gpJointCovMatrix_submatrix_inr (H := H) x xStar
  have hS22_pd := gpJointCovMatrix_submatrix_inr_posDef (H := H) hK xStar
  rw [Matrix.gaussianCondCov_of_posDef hS22_pd, hS22]
  ext a b
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, gpJointCovMatrix, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, Matrix.mul_apply, gpPosteriorCov_def, dotProduct, Matrix.mulVec,
    kernelCrossVec_apply, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [scalarKernel_comm H (x j) (xStar b)]
  ring

omit [IsProbabilityMeasure P] [Fintype τ] [DecidableEq τ] in
private lemma gp_residual_vec_indepFun_obs [Finite τ] {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef) (xStar : τ → X) :
    IndepFun
      (fun ω ↦ WithLp.toLp 2 fun a ↦ f (xStar a) ω -
        gpPosteriorMean H x (fun i ↦ f (x i) ω) (xStar a))
      (fun ω ↦ WithLp.toLp 2 fun i ↦ f (x i) ω) P := by
  have : Fintype τ := Fintype.ofFinite τ
  classical
  let S := gpJointCovMatrix (H := H) x xStar
  have hS22_pd := gpJointCovMatrix_submatrix_inr_posDef (H := H) hK xStar
  have hind_vec := (gp_joint_hasLaw hf x xStar).indepFun_gaussianResidual
  have hres_eq :
      (fun ω ↦ WithLp.toLp 2 fun a ↦ f (xStar a) ω -
        gpPosteriorMean H x (fun i ↦ f (x i) ω) (xStar a)) =
      fun ω ↦ (EuclideanSpace.sumEquivProd
        (WithLp.toLp 2 (Sum.elim (fun a ↦ f (xStar a) ω) (fun i ↦ f (x i) ω)))).1 -
        (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (τ ⊕ ι))).1 -
        (S.submatrix Sum.inl Sum.inr *
          (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin
          ((EuclideanSpace.sumEquivProd
            (WithLp.toLp 2 (Sum.elim (fun a ↦ f (xStar a) ω) (fun i ↦ f (x i) ω)))).2 -
            (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (τ ⊕ ι))).2) := by
    ext ω a
    simp only [PiLp.sub_apply]
    have hmean := congrArg (fun v : EuclideanSpace ℝ τ ↦ v a)
      (gaussianCondMean_gp_eq (H := H) hK xStar (WithLp.toLp 2 fun i ↦ f (x i) ω))
    rw [EuclideanSpace.gaussianCondMean_of_posDef 0 hS22_pd] at hmean
    simp only [PiLp.add_apply] at hmean
    have h1 : (EuclideanSpace.sumEquivProd
        (WithLp.toLp 2 (Sum.elim (fun b : τ ↦ f (xStar b) ω)
          (fun i ↦ f (x i) ω)))).1 a = f (xStar a) ω := rfl
    have h2 : (EuclideanSpace.sumEquivProd
        (WithLp.toLp 2 (Sum.elim (fun b : τ ↦ f (xStar b) ω)
          (fun i ↦ f (x i) ω)))).2 = WithLp.toLp 2 fun i ↦ f (x i) ω := by
      ext i; rfl
    have h0 : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (τ ⊕ ι))).1 a = 0 := rfl
    have hpseudo : (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse =
        (S.submatrix Sum.inr Sum.inr)⁻¹ :=
      Matrix.covariancePseudoInverse_of_posDef hS22_pd
    rw [h1, h2, hpseudo, h0]
    rw [h0, zero_add] at hmean
    rw [hmean, sub_zero]
  have hobs_eq : (fun ω ↦ WithLp.toLp 2 fun i ↦ f (x i) ω) =
      fun ω ↦ (EuclideanSpace.sumEquivProd
        (WithLp.toLp 2 (Sum.elim (fun a ↦ f (xStar a) ω) (fun i ↦ f (x i) ω)))).2 := by
    ext ω i; rfl
  rw [hres_eq, hobs_eq]
  exact hind_vec

/-- **Finite-dimensional GP posterior conditional distribution (Section 3.1, Eqs. 9–11)**:
under a zero-mean Gaussian process `f` with kernel `scalarKernel H` and positive-definite sample
Gram matrix `kernelGramMatrix H x`, the regular conditional distribution of the test vector
`(f (xStar a))_{a : τ}` given `(f (x i))_{i : ι}` equals almost everywhere the multivariate
Gaussian with mean `gpPosteriorMean H x y` and covariance `gpPosteriorCov H x`. -/
theorem gp_condDistrib_eq {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef) (xStar : τ → X) :
    ProbabilityTheory.condDistrib (fun ω ↦ WithLp.toLp 2 fun a ↦ f (xStar a) ω)
        (fun ω ↦ WithLp.toLp 2 fun i ↦ f (x i) ω) P =ᵐ[
      P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ f (x i) ω)]
      fun y ↦ ProbabilityTheory.multivariateGaussian
        (WithLp.toLp 2 fun a ↦ gpPosteriorMean H x y.ofLp (xStar a))
        (Matrix.of fun a b ↦ gpPosteriorCov H x (xStar a) (xStar b)) := by
  have hcd := TauCeti.Probability.condDistrib_multivariateGaussian
    (fun ω ↦ WithLp.toLp 2 (Sum.elim (fun a ↦ f (xStar a) ω) (fun i ↦ f (x i) ω))) 0
    (gp_joint_hasLaw hf x xStar) (gp_joint_posSemidef (H := H) x xStar)
  have hfst : (fun ω ↦ (EuclideanSpace.sumEquivProd
      (WithLp.toLp 2 (Sum.elim (fun a ↦ f (xStar a) ω) (fun i ↦ f (x i) ω)))).1) =
      fun ω ↦ WithLp.toLp 2 fun a ↦ f (xStar a) ω := by
    ext ω a; simp [EuclideanSpace.sumEquivProd]
  have hsnd : (fun ω ↦ (EuclideanSpace.sumEquivProd
      (WithLp.toLp 2 (Sum.elim (fun a ↦ f (xStar a) ω) (fun i ↦ f (x i) ω)))).2) =
      fun ω ↦ WithLp.toLp 2 fun i ↦ f (x i) ω := by
    ext ω i; simp [EuclideanSpace.sumEquivProd]
  rw [hfst, hsnd] at hcd
  filter_upwards [hcd] with y hy
  have hmean_eq := gaussianCondMean_gp_eq (H := H) hK xStar y
  have hcov_eq := gaussianCondCov_gp_eq (H := H) hK xStar
  dsimp only [gpJointCovMatrix] at hmean_eq hcov_eq
  rw [hy, EuclideanSpace.gaussianCondKernel_apply, hmean_eq, hcov_eq]

omit [Fintype τ] [DecidableEq τ] in
/-- **GP posterior residual independence, mean zero, and posterior variance (Section 3.1,
Eqs. 9–11)**: at any query location `xStar : X`, the centered GP residual
`ω ↦ f xStar ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) xStar` is independent of the observed
vector `ω ↦ WithLp.toLp 2 fun i ↦ f (x i) ω`, has expectation `0`, and has variance
`gpPosteriorCov H x xStar xStar`. -/
theorem gp_residual_indepFun_obs {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef) (xStar : X) :
    IndepFun (fun ω ↦ f xStar ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) xStar)
        (fun ω ↦ WithLp.toLp 2 fun i ↦ f (x i) ω) P ∧
      (∫ ω, (f xStar ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) xStar) ∂P = 0) ∧
      Var[fun ω ↦ f xStar ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) xStar; P] =
        gpPosteriorCov H x xStar xStar := by
  let xStar' : Unit → X := fun _ ↦ xStar
  have hind_vec := gp_residual_vec_indepFun_obs hf hK xStar'
  have hres_eq : (fun ω ↦ f xStar ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) xStar) =
      (fun v : EuclideanSpace ℝ Unit ↦ v ()) ∘
        fun ω ↦ WithLp.toLp 2 fun a : Unit ↦
          f (xStar' a) ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) (xStar' a) := rfl
  have hind : IndepFun (fun ω ↦ f xStar ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) xStar)
      (fun ω ↦ WithLp.toLp 2 fun i ↦ f (x i) ω) P := by
    rw [hres_eq]
    exact hind_vec.comp (by fun_prop) measurable_id
  let c : ι → ℝ := (kernelGramMatrix H x)⁻¹ *ᵥ kernelCrossVec H x xStar
  have hres_lin : (fun ω ↦ f xStar ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) xStar) =
      fun ω ↦ f xStar ω - ∑ i : ι, c i * f (x i) ω := by
    ext ω
    rw [gpPosteriorMean_def, dotProduct_kernelGramMatrix_inv_mulVec, dotProduct]
  have hmem_star : MemLp (f xStar) 2 P := (hf.isGaussianProcess.hasGaussianLaw_eval xStar).memLp_two
  have hmem_obs : ∀ i : ι, MemLp (fun ω ↦ c i * f (x i) ω) 2 P := fun i ↦
    (hf.isGaussianProcess.hasGaussianLaw_eval (x i)).memLp_two.const_mul (c i)
  have hmem_sum : MemLp (fun ω ↦ ∑ i : ι, c i * f (x i) ω) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ hmem_obs i
  have hint_star : Integrable (f xStar) P := hmem_star.integrable one_le_two
  have hint_obs : ∀ i : ι, Integrable (fun ω ↦ c i * f (x i) ω) P := fun i ↦
    (hmem_obs i).integrable one_le_two
  have hint_sum : Integrable (fun ω ↦ ∑ i : ι, c i * f (x i) ω) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_obs i
  have hmean_zero :
      ∫ ω, (f xStar ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) xStar) ∂P = 0 := by
    rw [hres_lin, integral_sub hint_star hint_sum, hf.integral_eq xStar,
      integral_finsetSum Finset.univ fun i _ ↦ hint_obs i]
    simp_rw [integral_const_mul, hf.integral_eq]
    simp
  have hvar_eq :
      Var[fun ω ↦ f xStar ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) xStar; P] =
        gpPosteriorCov H x xStar xStar := by
    rw [hres_lin, variance_fun_sub hmem_star hmem_sum, hf.variance_eq xStar,
      covariance_fun_sum_right hmem_obs hmem_star,
      variance_fun_sum hmem_obs]
    simp_rw [covariance_const_mul_right, covariance_const_mul_left,
      hf.covariance_eq, scalarKernel_comm H xStar (x _)]
    have hKc : kernelGramMatrix H x *ᵥ c = kernelCrossVec H x xStar := by
      dsimp [c]
      have hdet : IsUnit (kernelGramMatrix H x).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hquad :
        (∑ i : ι, ∑ j : ι, c j * (c i * scalarKernel H (x i) (x j))) =
          dotProduct c (kernelCrossVec H x xStar) := by
      rw [← hKc]
      simp only [dotProduct, Matrix.mulVec, kernelGramMatrix_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hcross_eq :
        (∑ x_1 : ι, c x_1 * scalarKernel H (x x_1) xStar) =
          dotProduct c (kernelCrossVec H x xStar) := by
      simp only [dotProduct, kernelCrossVec_apply, scalarKernel_comm H xStar (x _)]
    rw [hcross_eq, hquad, gpPosteriorCov_def, dotProduct_kernelGramMatrix_inv_mulVec]
    ring
  exact ⟨hind, hmean_zero, hvar_eq⟩

omit [IsProbabilityMeasure P] [Fintype τ] [DecidableEq τ] in
private lemma gp_residual_pair_indepFun_obs {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef) (u v : X) :
    IndepFun
      (fun ω ↦ (f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u) *
        (f v ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) v))
      (fun ω ↦ WithLp.toLp 2 fun i ↦ f (x i) ω) P := by
  have hind_vec := gp_residual_vec_indepFun_obs hf hK ![u, v]
  have hprod_eq :
      (fun ω ↦ (f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u) *
        (f v ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) v)) =
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 * w 1) ∘
        fun ω ↦ WithLp.toLp 2 fun a : Fin 2 ↦
          f (![u, v] a) ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) (![u, v] a) := by
    ext ω
    simp
  have hmeas_mul : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 * w 1) := by fun_prop
  rw [hprod_eq]
  exact hind_vec.comp hmeas_mul measurable_id

end FiniteGPConditioning

/-! ### 2. GP integral random variable, expectation, and posterior orthogonality
(Section 3.1, Eqs. 12–19) -/

section GPIntegralAndOrthogonality

/-- Random linear functional `Z_{f,p}(ω) = ∫ x, f x ω ∂p` induced by a stochastic process
`f : X → Ω → ℝ` and target measure `p`. -/
noncomputable def gpIntegral {X Ω : Type*} [MeasurableSpace X]
    (p : Measure X) (f : X → Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ x, f x ω ∂p

/-- Unfolding equation for `gpIntegral`. -/
theorem gpIntegral_def {X Ω : Type*} [MeasurableSpace X]
    (p : Measure X) (f : X → Ω → ℝ) (ω : Ω) :
    gpIntegral p f ω = ∫ x, f x ω ∂p := by rfl

variable {H X Ω ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [MeasurableSpace X] [MeasurableSpace Ω] {p : Measure X} [IsFiniteMeasure p]
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsFiniteMeasure p] [IsProbabilityMeasure P] in
private lemma integrable_sqrt_scalarKernel_of_integrable_featureVec
    (hp : Integrable (featureVec H) p) :
    Integrable (fun u ↦ Real.sqrt (scalarKernel H u u)) p := by
  have hfun : (fun u ↦ ‖featureVec H u‖) = fun u ↦ Real.sqrt (scalarKernel H u u) := by
    ext u
    rw [← Real.sqrt_sq (norm_nonneg (featureVec H u)), norm_featureVec_sq]
  exact hfun ▸ hp.norm

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
  [MeasurableSpace X] [IsFiniteMeasure p] [IsProbabilityMeasure P] in
private lemma integral_norm_mul_le_sqrt_mul_sqrt {u v : Ω → ℝ}
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    (∫ ω, ‖u ω * v ω‖ ∂P) ≤
      Real.sqrt (∫ ω, u ω ^ 2 ∂P) * Real.sqrt (∫ ω, v ω ^ 2 ∂P) := by
  have hu_sq : Integrable (fun ω ↦ u ω ^ 2) P := hu.integrable_sq
  have hv_sq : Integrable (fun ω ↦ v ω ^ 2) P := hv.integrable_sq
  have huv : Integrable (fun ω ↦ ‖u ω * v ω‖) P := (hu.integrable_mul hv).norm
  have hu_nonneg : 0 ≤ ∫ ω, u ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hv_nonneg : 0 ≤ ∫ ω, v ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases ha0 : ∫ ω, u ω ^ 2 ∂P = 0
  · have hu_ae : (fun ω ↦ u ω ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hu_sq).mp ha0
    have huv_ae : (fun ω ↦ ‖u ω * v ω‖) =ᵐ[P] (fun _ ↦ 0) := by
      filter_upwards [hu_ae] with ω hω
      have h0 : u ω = 0 := sq_eq_zero_iff.mp hω
      simp [h0]
    rw [integral_congr_ae huv_ae, integral_zero, ha0, Real.sqrt_zero, zero_mul]
  by_cases hb0 : ∫ ω, v ω ^ 2 ∂P = 0
  · have hv_ae : (fun ω ↦ v ω ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hv_sq).mp hb0
    have huv_ae : (fun ω ↦ ‖u ω * v ω‖) =ᵐ[P] (fun _ ↦ 0) := by
      filter_upwards [hv_ae] with ω hω
      have h0 : v ω = 0 := sq_eq_zero_iff.mp hω
      simp [h0]
    rw [integral_congr_ae huv_ae, integral_zero, hb0, Real.sqrt_zero, mul_zero]
  set a : ℝ := Real.sqrt (∫ ω, u ω ^ 2 ∂P)
  set b : ℝ := Real.sqrt (∫ ω, v ω ^ 2 ∂P)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (lt_of_le_of_ne hu_nonneg (Ne.symm ha0))
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (lt_of_le_of_ne hv_nonneg (Ne.symm hb0))
  have ha_sq : a ^ 2 = ∫ ω, u ω ^ 2 ∂P := Real.sq_sqrt hu_nonneg
  have hb_sq : b ^ 2 = ∫ ω, v ω ^ 2 ∂P := Real.sq_sqrt hv_nonneg
  have hpt : ∀ ω, ‖u ω * v ω‖ / (a * b) ≤ (u ω ^ 2 / a ^ 2 + v ω ^ 2 / b ^ 2) / 2 := by
    intro ω
    have hsq : 0 ≤ (|u ω| / a - |v ω| / b) ^ 2 := sq_nonneg _
    have hexp :
        (|u ω| / a - |v ω| / b) ^ 2 =
          u ω ^ 2 / a ^ 2 + v ω ^ 2 / b ^ 2 - 2 * (‖u ω * v ω‖ / (a * b)) := by
      rw [Real.norm_eq_abs, abs_mul, ← sq_abs (u ω), ← sq_abs (v ω)]
      ring
    linarith
  have hint_rhs :
      Integrable (fun ω ↦ (u ω ^ 2 / a ^ 2 + v ω ^ 2 / b ^ 2) / 2) P :=
    ((hu_sq.div_const _).add (hv_sq.div_const _)).div_const _
  have hle := integral_mono (huv.div_const (a * b)) hint_rhs hpt
  rw [integral_div, integral_div, integral_add (hu_sq.div_const _) (hv_sq.div_const _),
    integral_div, integral_div, ← ha_sq, ← hb_sq,
    div_self (sq_pos_of_pos ha_pos).ne', div_self (sq_pos_of_pos hb_pos).ne'] at hle
  have hdiv : (∫ ω, ‖u ω * v ω‖ ∂P) / (a * b) ≤ 1 := by linarith
  exact (div_le_one (mul_pos ha_pos hb_pos)).mp hdiv

omit [MeasurableSpace X] [IsFiniteMeasure p] in
private lemma integral_norm_le_sqrt_scalarKernel {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P) (x : X) :
    (∫ ω, ‖f x ω‖ ∂P) ≤ Real.sqrt (scalarKernel H x x) := by
  have hmem : MemLp (f x) 2 P := (hf.isGaussianProcess.hasGaussianLaw_eval x).memLp_two
  have hcs := integral_norm_mul_le_sqrt_mul_sqrt (P := P) hmem (memLp_const (1 : ℝ))
  have hvar : (∫ ω, f x ω ^ 2 ∂P) = scalarKernel H x x := by
    have hv := ProbabilityTheory.variance_eq_integral (hf.isGaussianProcess.aemeasurable x)
    rw [hf.variance_eq x, hf.integral_eq x] at hv
    simpa using hv.symm
  simpa [hvar] using hcs

omit [IsFiniteMeasure p] in
private lemma integrable_uncurry_of_isMeanCovGaussianProcess {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hint_diag : Integrable (fun x ↦ Real.sqrt (scalarKernel H x x)) p) :
    Integrable (Function.uncurry f) (p.prod P) := by
  refine (integrable_prod_iff hf_meas).mpr ⟨?_, ?_⟩
  · exact ae_of_all _ fun x ↦
      (hf.isGaussianProcess.hasGaussianLaw_eval x).memLp_two.integrable one_le_two
  · refine hint_diag.mono' hf_meas.norm.integral_prod_right' (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact integral_norm_le_sqrt_scalarKernel hf x

/-- **Zero prior expectation of the GP integral (Section 3.1, Eq. 12)**: for a zero-mean
Gaussian process `f` with kernel `scalarKernel H` such that `uncurry f` is `(p.prod P)`-measurable
and `x ↦ √(k(x, x))` is `p`-integrable, `𝔼_{f ∼ GP(0, k)}[∫ f(x) dp(x)] = 0`. -/
theorem gp_integral_zero_mean {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hint_diag : Integrable (fun x ↦ Real.sqrt (scalarKernel H x x)) p) :
    ∫ ω, gpIntegral p f ω ∂P = 0 := by
  have hint_prod := integrable_uncurry_of_isMeanCovGaussianProcess hf hf_meas hint_diag
  simp_rw [gpIntegral_def]
  rw [← MeasureTheory.integral_integral_swap hint_prod]
  simp_rw [hf.integral_eq]
  simp

section PosteriorResidualHelpers

variable [Fintype ι] [DecidableEq ι]

omit [MeasurableSpace X] [IsFiniteMeasure p] [IsProbabilityMeasure P] in
private lemma memLp_gpResidual {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (x : ι → X) (u : X) :
    MemLp (fun ω ↦ f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u) 2 P := by
  let c : ι → ℝ := (kernelGramMatrix H x)⁻¹ *ᵥ kernelCrossVec H x u
  have hlin : (fun ω ↦ f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u) =
      fun ω ↦ f u ω - ∑ i : ι, c i * f (x i) ω := by
    ext ω
    rw [gpPosteriorMean_def, dotProduct_kernelGramMatrix_inv_mulVec, dotProduct]
  rw [hlin]
  exact (hf.isGaussianProcess.hasGaussianLaw_eval u).memLp_two.sub
    (memLp_finsetSum Finset.univ fun i _ ↦
      (hf.isGaussianProcess.hasGaussianLaw_eval (x i)).memLp_two.const_mul (c i))

omit [MeasurableSpace X] [IsFiniteMeasure p] in
private lemma integral_gpResidual_sq {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef) (u : X) :
    (∫ ω, (f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u) ^ 2 ∂P) =
      gpPosteriorCov H x u u := by
  have hres := gp_residual_indepFun_obs (H := H) hf hK u
  have hmem := memLp_gpResidual (H := H) hf x u
  have hv := ProbabilityTheory.variance_eq_integral hmem.aemeasurable
  rw [hres.2.2, hres.2.1] at hv
  simpa using hv.symm

omit [MeasurableSpace X] [MeasurableSpace Ω] [IsFiniteMeasure p] [IsProbabilityMeasure P] in
private lemma gpPosteriorCov_self_le_scalarKernel {x : ι → X}
    (hK : (kernelGramMatrix H x).PosDef) (u : X) :
    gpPosteriorCov H x u u ≤ scalarKernel H u u := by
  rw [gpPosteriorCov_def]
  have hnonneg :
      0 ≤ dotProduct (kernelCrossVec H x u)
        ((kernelGramMatrix H x)⁻¹ *ᵥ kernelCrossVec H x u) := by
    simpa using hK.inv.posSemidef.dotProduct_mulVec_nonneg (kernelCrossVec H x u)
  linarith

omit [IsFiniteMeasure p] [IsProbabilityMeasure P] in
private lemma aestronglyMeasurable_uncurry_gpResidual {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p) (x : ι → X) :
    AEStronglyMeasurable
      (Function.uncurry fun u ω ↦ f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u)
      (p.prod P) := by
  have hpost :
      (Function.uncurry fun u ω ↦ gpPosteriorMean H x (fun i ↦ f (x i) ω) u) =
        fun q : X × Ω ↦ ∑ i : ι, scalarKernel H q.1 (x i) *
          ∑ j : ι, (kernelGramMatrix H x)⁻¹ i j * f (x j) q.2 := by
    ext ⟨u, ω⟩
    simp only [Function.uncurry_apply_pair, gpPosteriorMean_def, dotProduct,
      kernelCrossVec_apply, mulVec]
  rw [show (Function.uncurry fun u ω ↦ f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u) =
      Function.uncurry f -
        Function.uncurry fun u ω ↦ gpPosteriorMean H x (fun i ↦ f (x i) ω) u by rfl]
  refine hf_meas.sub ?_
  rw [hpost]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  have hk_meas : AEStronglyMeasurable (fun u ↦ scalarKernel H u (x i)) p := by
    have hfun : (fun u ↦ scalarKernel H u (x i)) = fun u ↦ (featureVec H (x i)) u := by
      ext u; exact (featureVec_apply H (x i) u).symm
    rw [hfun]
    exact (integrable_eval_of_integrable_featureVec H hp (featureVec H (x i))).aestronglyMeasurable
  refine hk_meas.comp_fst.mul (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_)
  exact ((hf.isGaussianProcess.aemeasurable (x j)).aestronglyMeasurable.const_mul _).comp_snd

private lemma gpIntegral_sub_bqEstimator_ae_eq {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p) (x : ι → X) :
    ∀ᵐ ω ∂P,
      gpIntegral p f ω - bqEstimator H p x (fun i ↦ f (x i) ω) =
        ∫ u, (f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u) ∂p := by
  have hint_prod := integrable_uncurry_of_isMeanCovGaussianProcess hf hf_meas
    (integrable_sqrt_scalarKernel_of_integrable_featureVec (H := H) hp)
  filter_upwards [hint_prod.prod_left_ae] with ω hω
  have hω' : Integrable (fun u ↦ f u ω) p := hω
  have hpost_int :
      Integrable (fun u ↦ gpPosteriorMean H x (fun i ↦ f (x i) ω) u) p := by
    have hfun : (fun u ↦ gpPosteriorMean H x (fun i ↦ f (x i) ω) u) =
        fun u ↦ (weightedMeanElement H
          ((kernelGramMatrix H x)⁻¹ *ᵥ fun i ↦ f (x i) ω) x) u := by
      ext u
      exact gpPosteriorMean_eq_weightedMeanElement_apply H x (fun i ↦ f (x i) ω) u
    rw [hfun]
    exact integrable_eval_of_integrable_featureVec H hp _
  rw [gpIntegral_def, ← integral_gpPosteriorMean_eq_bqEstimator H hp x (fun i ↦ f (x i) ω),
    ← integral_sub hω' hpost_int]

omit [IsFiniteMeasure p] [IsProbabilityMeasure P] in
private lemma memLp_bqEstimator {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (x : ι → X) :
    MemLp (fun ω ↦ bqEstimator H p x (fun i ↦ f (x i) ω)) 2 P := by
  have hfun : (fun ω ↦ bqEstimator H p x (fun i ↦ f (x i) ω)) =
      fun ω ↦ ∑ i : ι, bqWeights H p x i * f (x i) ω := by
    ext ω
    rw [bqEstimator_eq_dotProduct_bqWeights, dotProduct]
  rw [hfun]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    (hf.isGaussianProcess.hasGaussianLaw_eval (x i)).memLp_two.const_mul _

omit [MeasurableSpace Ω] [IsFiniteMeasure p] [IsProbabilityMeasure P] in
private lemma measurable_bqEstimator (x : ι → X) :
    Measurable (bqEstimator H p x) := by
  have hcont : Continuous (bqEstimator H p x) := by
    have heq : bqEstimator H p x = fun y : ι → ℝ ↦ ∑ i : ι, bqWeights H p x i * y i := by
      ext y
      rw [bqEstimator_eq_dotProduct_bqWeights, dotProduct]
    rw [heq]
    fun_prop
  exact hcont.measurable

/-- **$L^2(P)$-orthogonality of the BQ integral residual to measurable functions of the
observations (Section 3.1, Eqs. 12–19)**: for any Borel-measurable functional `g : (ι → ℝ) → ℝ`
whose evaluation `ω ↦ g (fun i ↦ f (x i) ω)` belongs to `L^2(P)`, the BQ error
`gpIntegral p f ω - bqEstimator H p x (fun i ↦ f (x i) ω)` is orthogonal in `L^2(P)` to
`ω ↦ g (fun i ↦ f (x i) ω)`. -/
theorem gp_integral_sub_bqEstimator_orth_measurable {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef)
    {g : (ι → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_mem : MemLp (fun ω ↦ g (fun i ↦ f (x i) ω)) 2 P) :
    ∫ ω, (gpIntegral p f ω - bqEstimator H p x (fun i ↦ f (x i) ω)) *
      g (fun i ↦ f (x i) ω) ∂P = 0 := by
  let R : X → Ω → ℝ := fun u ω ↦ f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u
  let G : Ω → ℝ := fun ω ↦ g (fun i ↦ f (x i) ω)
  have hae : ∀ᵐ ω ∂P,
      (gpIntegral p f ω - bqEstimator H p x (fun i ↦ f (x i) ω)) * G ω =
        ∫ u, R u ω * G ω ∂p := by
    filter_upwards [gpIntegral_sub_bqEstimator_ae_eq (H := H) hf hf_meas hp x] with ω hω
    rw [hω, ← MeasureTheory.integral_mul_const]
  rw [integral_congr_ae hae]
  have hmeas_RG : AEStronglyMeasurable (Function.uncurry fun u ω ↦ R u ω * G ω) (p.prod P) :=
    (aestronglyMeasurable_uncurry_gpResidual (H := H) hf hf_meas hp x).mul
      hg_mem.aestronglyMeasurable.comp_snd
  have hint_diag := integrable_sqrt_scalarKernel_of_integrable_featureVec (H := H) hp
  have hint_RG : Integrable (Function.uncurry fun u ω ↦ R u ω * G ω) (p.prod P) := by
    refine (integrable_prod_iff hmeas_RG).mpr ⟨?_, ?_⟩
    · exact ae_of_all _ fun u ↦ (memLp_gpResidual (H := H) hf x u).integrable_mul hg_mem
    · refine (hint_diag.mul_const (Real.sqrt (∫ ω, G ω ^ 2 ∂P))).mono'
        hmeas_RG.norm.integral_prod_right' (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hcs := integral_norm_mul_le_sqrt_mul_sqrt (P := P)
        (memLp_gpResidual (H := H) hf x u) hg_mem
      have hvar_le : Real.sqrt (∫ ω, R u ω ^ 2 ∂P) ≤ Real.sqrt (scalarKernel H u u) := by
        rw [integral_gpResidual_sq (H := H) hf hK u]
        exact Real.sqrt_le_sqrt (gpPosteriorCov_self_le_scalarKernel (H := H) hK u)
      exact hcs.trans (mul_le_mul_of_nonneg_right hvar_le (Real.sqrt_nonneg _))
  rw [← MeasureTheory.integral_integral_swap hint_RG]
  have hinner (u : X) : (∫ ω, R u ω * G ω ∂P) = 0 := by
    have hres := gp_residual_indepFun_obs (H := H) hf hK u
    have hG_eq : G = (fun v : EuclideanSpace ℝ ι ↦ g v.ofLp) ∘
        fun ω ↦ WithLp.toLp 2 fun i ↦ f (x i) ω := rfl
    have hind : IndepFun (R u) G P := by
      rw [hG_eq]
      exact hres.1.comp measurable_id (hg_meas.comp (WithLp.measurable_ofLp 2 _))
    have hmul := ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
      (memLp_gpResidual (H := H) hf x u).aestronglyMeasurable hg_mem.aestronglyMeasurable
    rw [hmul, hres.2.1, zero_mul]
  simp_rw [hinner]
  simp

/-- **Equal prior expectations of `gpIntegral` and `bqEstimator` (Section 3.1, Eqs. 12–19)**:
`𝔼_{f ∼ GP(0, k)}[Z_{f,p}] = 𝔼_{f ∼ GP(0, k)}[𝔼_GP[Z_{f,p} | f(X)]]`. -/
theorem gp_integral_expectation_eq_bqEstimator {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef) :
    (∫ ω, gpIntegral p f ω ∂P) =
      ∫ ω, bqEstimator H p x (fun i ↦ f (x i) ω) ∂P := by
  have horth := gp_integral_sub_bqEstimator_orth_measurable (H := H) hf hf_meas hp hK
    (g := fun _ : ι → ℝ ↦ (1 : ℝ)) measurable_const (memLp_const (1 : ℝ))
  simp only [mul_one] at horth
  have hint_prod := integrable_uncurry_of_isMeanCovGaussianProcess hf hf_meas
    (integrable_sqrt_scalarKernel_of_integrable_featureVec (H := H) hp)
  have hint_Z : Integrable (gpIntegral p f) P := hint_prod.integral_prod_right
  have hint_bq : Integrable (fun ω ↦ bqEstimator H p x (fun i ↦ f (x i) ω)) P :=
    (memLp_bqEstimator (H := H) hf x).integrable one_le_two
  rw [integral_sub hint_Z hint_bq, sub_eq_zero] at horth
  exact horth

/-- **Exact conditional expectation of `gpIntegral` given the observations (Section 3.1,
Eqs. 12–19)**:
`P[gpIntegral p f | MeasurableSpace.comap (fun ω (i : ι) ↦ f (x i) ω) inferInstance] =ᵐ[P]
  fun ω ↦ bqEstimator H p x (fun i ↦ f (x i) ω)`. -/
theorem condExp_gpIntegral_eq_bqEstimator {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef)
    (hobs : Measurable (fun ω (i : ι) ↦ f (x i) ω)) :
    P[gpIntegral p f | MeasurableSpace.comap (fun ω (i : ι) ↦ f (x i) ω) inferInstance] =ᵐ[P]
      fun ω ↦ bqEstimator H p x (fun i ↦ f (x i) ω) := by
  let obs : Ω → ι → ℝ := fun ω i ↦ f (x i) ω
  have hm : MeasurableSpace.comap obs inferInstance ≤ ‹MeasurableSpace Ω› := hobs.comap_le
  have hint_prod := integrable_uncurry_of_isMeanCovGaussianProcess hf hf_meas
    (integrable_sqrt_scalarKernel_of_integrable_featureVec (H := H) hp)
  have hint_Z : Integrable (gpIntegral p f) P := hint_prod.integral_prod_right
  have hbq_mem : MemLp (fun ω ↦ bqEstimator H p x (obs ω)) 2 P :=
    memLp_bqEstimator (H := H) hf x
  have hbq_int : Integrable (fun ω ↦ bqEstimator H p x (obs ω)) P :=
    hbq_mem.integrable one_le_two
  have hbq_sm : StronglyMeasurable[MeasurableSpace.comap obs inferInstance]
      (fun ω ↦ bqEstimator H p x (obs ω)) :=
    (measurable_bqEstimator (H := H) x).stronglyMeasurable.comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hint_Z
    (fun s _ _ ↦ hbq_int.integrableOn) (fun s hs _ ↦ ?_) hbq_sm.aestronglyMeasurable).symm
  obtain ⟨t, ht, rfl⟩ := hs
  have hmeas_ind : Measurable (t.indicator fun _ : ι → ℝ ↦ (1 : ℝ)) :=
    measurable_const.indicator ht
  have hmem_ind : MemLp (fun ω ↦ (t.indicator fun _ : ι → ℝ ↦ (1 : ℝ)) (obs ω)) 2 P := by
    refine MemLp.of_bound (hmeas_ind.comp hobs).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : obs ω ∈ t <;> simp [hω]
  have horth := gp_integral_sub_bqEstimator_orth_measurable (H := H) hf hf_meas hp hK
    hmeas_ind hmem_ind
  have hsub_pt (ω : Ω) :
      (gpIntegral p f ω - bqEstimator H p x (obs ω)) *
        (t.indicator fun _ : ι → ℝ ↦ (1 : ℝ)) (obs ω) =
      (obs ⁻¹' t).indicator (gpIntegral p f) ω -
        (obs ⁻¹' t).indicator (fun ω ↦ bqEstimator H p x (obs ω)) ω := by
    by_cases hω : obs ω ∈ t <;> simp [hω]
  have hs0 : MeasurableSet (obs ⁻¹' t) := ht.preimage hobs
  have horth' :
      ∫ ω, ((obs ⁻¹' t).indicator (gpIntegral p f) ω -
        (obs ⁻¹' t).indicator (fun ω ↦ bqEstimator H p x (obs ω)) ω) ∂P = 0 :=
    (integral_congr_ae (ae_of_all _ hsub_pt)).symm.trans horth
  rw [integral_sub (hint_Z.indicator hs0) (hbq_int.indicator hs0),
    integral_indicator hs0, integral_indicator hs0, sub_eq_zero] at horth'
  exact horth'.symm

end PosteriorResidualHelpers

end GPIntegralAndOrthogonality

/-! ### 3. GP posterior variance of `gpIntegral`, Proposition 1, and Bayes optimality
(Section 3.2, Eqs. 21–22, line 247, & Section 4, Proposition 1) -/

section GPVarianceAndOptimality

variable {H X Ω ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [MeasurableSpace X] [MeasurableSpace Ω] {p : Measure X} [IsFiniteMeasure p]
  {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]

omit [MeasurableSpace X] [IsFiniteMeasure p] in
private lemma integral_gpEval_mul_gpEval {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P) (a b : X) :
    (∫ ω, f a ω * f b ω ∂P) = scalarKernel H a b := by
  have ha := (hf.isGaussianProcess.hasGaussianLaw_eval a).memLp_two
  have hb := (hf.isGaussianProcess.hasGaussianLaw_eval b).memLp_two
  have hcov := covariance_eq_sub ha hb
  rw [hf.covariance_eq a b, hf.integral_eq a, hf.integral_eq b] at hcov
  simpa using hcov.symm

omit [MeasurableSpace X] [IsFiniteMeasure p] in
private lemma integral_gpResidual_mul_gpResidual {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef) (u v : X) :
    (∫ ω, (f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u) *
      (f v ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) v) ∂P) =
      gpPosteriorCov H x u v := by
  let R : X → Ω → ℝ := fun w ω ↦ f w ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) w
  let cu : ι → ℝ := (kernelGramMatrix H x)⁻¹ *ᵥ kernelCrossVec H x u
  let cv : ι → ℝ := (kernelGramMatrix H x)⁻¹ *ᵥ kernelCrossVec H x v
  have hRu : R u = fun ω ↦ f u ω - ∑ i : ι, cu i * f (x i) ω := by
    ext ω
    dsimp [R, cu]
    rw [gpPosteriorMean_def, dotProduct_kernelGramMatrix_inv_mulVec, dotProduct]
  have hRv : R v = fun ω ↦ f v ω - ∑ j : ι, cv j * f (x j) ω := by
    ext ω
    dsimp [R, cv]
    rw [gpPosteriorMean_def, dotProduct_kernelGramMatrix_inv_mulVec, dotProduct]
  have hRv_mem : MemLp (R v) 2 P := memLp_gpResidual (H := H) hf x v
  have hstep1 : (∫ ω, R u ω * R v ω ∂P) = ∫ ω, f u ω * R v ω ∂P := by
    have hfun : (fun ω ↦ R u ω * R v ω) =
        fun ω ↦ f u ω * R v ω - ∑ i : ι, cu i * (f (x i) ω * R v ω) := by
      ext ω
      rw [hRu]
      simp [sub_mul, Finset.sum_mul, mul_assoc]
    have h1 : Integrable (fun ω ↦ f u ω * R v ω) P :=
      (hf.isGaussianProcess.hasGaussianLaw_eval u).memLp_two.integrable_mul hRv_mem
    have h2 : ∀ i : ι, Integrable (fun ω ↦ cu i * (f (x i) ω * R v ω)) P := fun i ↦
      ((hf.isGaussianProcess.hasGaussianLaw_eval (x i)).memLp_two.integrable_mul
        hRv_mem).const_mul (cu i)
    rw [hfun, integral_sub h1 (integrable_finsetSum Finset.univ fun i _ ↦ h2 i),
      integral_finsetSum Finset.univ fun i _ ↦ h2 i]
    have horth_i (i : ι) : (∫ ω, f (x i) ω * R v ω ∂P) = 0 := by
      have hres := gp_residual_indepFun_obs (H := H) hf hK v
      have hfi_eq : f (x i) = (fun w : EuclideanSpace ℝ ι ↦ w.ofLp i) ∘
          fun ω ↦ WithLp.toLp 2 fun j ↦ f (x j) ω := rfl
      have hind : IndepFun (f (x i)) (R v) P := by
        rw [hfi_eq]
        exact hres.1.symm.comp
          ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)) measurable_id
      have hmul := ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
        (hf.isGaussianProcess.hasGaussianLaw_eval (x i)).memLp_two.aestronglyMeasurable
        hRv_mem.aestronglyMeasurable
      rw [hmul, hf.integral_eq (x i), Pi.zero_apply, zero_mul]
    simp_rw [integral_const_mul, horth_i]
    simp
  have hstep2 : (∫ ω, f u ω * R v ω ∂P) = gpPosteriorCov H x u v := by
    have hfun : (fun ω ↦ f u ω * R v ω) =
        fun ω ↦ f u ω * f v ω - ∑ j : ι, cv j * (f u ω * f (x j) ω) := by
      ext ω
      rw [hRv]
      simp [mul_sub, Finset.mul_sum, mul_left_comm]
    have h1 : Integrable (fun ω ↦ f u ω * f v ω) P :=
      (hf.isGaussianProcess.hasGaussianLaw_eval u).memLp_two.integrable_mul
        (hf.isGaussianProcess.hasGaussianLaw_eval v).memLp_two
    have h2 : ∀ j : ι, Integrable (fun ω ↦ cv j * (f u ω * f (x j) ω)) P := fun j ↦
      ((hf.isGaussianProcess.hasGaussianLaw_eval u).memLp_two.integrable_mul
        (hf.isGaussianProcess.hasGaussianLaw_eval (x j)).memLp_two).const_mul (cv j)
    rw [hfun, integral_sub h1 (integrable_finsetSum Finset.univ fun j _ ↦ h2 j),
      integral_finsetSum Finset.univ fun j _ ↦ h2 j,
      integral_gpEval_mul_gpEval (H := H) hf u v]
    simp_rw [integral_const_mul, integral_gpEval_mul_gpEval (H := H) hf u (x _)]
    rw [gpPosteriorCov_def, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kernelCrossVec_apply, mul_comm]
  exact hstep1.trans hstep2

omit [MeasurableSpace X] [IsFiniteMeasure p] in
private lemma integral_norm_gpResidual_mul_le {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef) (u v : X) :
    (∫ ω, ‖(f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u) *
      (f v ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) v)‖ ∂P) ≤
      Real.sqrt (scalarKernel H u u) * Real.sqrt (scalarKernel H v v) := by
  have hcs := integral_norm_mul_le_sqrt_mul_sqrt (P := P)
    (memLp_gpResidual (H := H) hf x u) (memLp_gpResidual (H := H) hf x v)
  have hu_le :
      Real.sqrt (∫ ω, (f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u) ^ 2 ∂P) ≤
        Real.sqrt (scalarKernel H u u) := by
    rw [integral_gpResidual_sq (H := H) hf hK u]
    exact Real.sqrt_le_sqrt (gpPosteriorCov_self_le_scalarKernel (H := H) hK u)
  have hv_le :
      Real.sqrt (∫ ω, (f v ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) v) ^ 2 ∂P) ≤
        Real.sqrt (scalarKernel H v v) := by
    rw [integral_gpResidual_sq (H := H) hf hK v]
    exact Real.sqrt_le_sqrt (gpPosteriorCov_self_le_scalarKernel (H := H) hK v)
  exact hcs.trans (mul_le_mul hu_le hv_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma integrable_uncurry_gpResidual_mul {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef) (v : X) :
    Integrable
      (Function.uncurry fun ω u ↦
        (f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u) *
          (f v ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) v))
      (P.prod p) := by
  let R : X → Ω → ℝ := fun u ω ↦ f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u
  have hR_meas : AEStronglyMeasurable (Function.uncurry R) (p.prod P) :=
    aestronglyMeasurable_uncurry_gpResidual (H := H) hf hf_meas hp x
  have hR_swap : AEStronglyMeasurable (fun q : Ω × X ↦ R q.2 q.1) (P.prod p) :=
    hR_meas.prod_swap
  have hint_diag := integrable_sqrt_scalarKernel_of_integrable_featureVec (H := H) hp
  have hmeas : AEStronglyMeasurable (Function.uncurry fun ω u ↦ R u ω * R v ω) (P.prod p) :=
    hR_swap.mul (memLp_gpResidual (H := H) hf x v).aestronglyMeasurable.comp_fst
  refine (integrable_prod_iff' hmeas).mpr ⟨?_, ?_⟩
  · exact ae_of_all _ fun u ↦
      (memLp_gpResidual (H := H) hf x u).integrable_mul (memLp_gpResidual (H := H) hf x v)
  · refine (hint_diag.mul_const (Real.sqrt (scalarKernel H v v))).mono'
      hmeas.norm.prod_swap.integral_prod_right' (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact integral_norm_gpResidual_mul_le (H := H) hf hK u v

private lemma integrable_uncurry_gpResidual_prod {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef) :
    Integrable
      (Function.uncurry fun (ω : Ω) (v : X) ↦
        ∫ u, (f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u) *
          (f v ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) v) ∂p)
      (P.prod p) := by
  let R : X → Ω → ℝ := fun u ω ↦ f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u
  have hR_meas : AEStronglyMeasurable (Function.uncurry R) (p.prod P) :=
    aestronglyMeasurable_uncurry_gpResidual (H := H) hf hf_meas hp x
  have hR_swap : AEStronglyMeasurable (fun q : Ω × X ↦ R q.2 q.1) (P.prod p) :=
    hR_meas.prod_swap
  have hint_diag := integrable_sqrt_scalarKernel_of_integrable_featureVec (H := H) hp
  have hint_inner := integrable_uncurry_gpResidual_mul (H := H) hf hf_meas hp hK
  let Φ : Ω → X → ℝ := fun ω v ↦ ∫ u, R u ω * R v ω ∂p
  have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ) (P.prod p) := by
    let e : (Ω × X) × X ≃ᵐ (Ω × X) × X :=
      MeasurableEquiv.prodAssoc.trans
        (((MeasurableEquiv.refl Ω).prodCongr MeasurableEquiv.prodComm).trans
          MeasurableEquiv.prodAssoc.symm)
    have he_mp : MeasurePreserving e ((P.prod p).prod p) ((P.prod p).prod p) := by
      have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := Ω) (β := X) (γ := X))
          ((P.prod p).prod p) (P.prod (p.prod p)) :=
        measurePreserving_prodAssoc P p p
      have h2 : MeasurePreserving ((MeasurableEquiv.refl Ω).prodCongr
          (MeasurableEquiv.prodComm (α := X) (β := X)))
          (P.prod (p.prod p)) (P.prod (p.prod p)) :=
        (MeasurePreserving.id P).prod Measure.measurePreserving_swap
      have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := Ω) (β := X) (γ := X)).symm
          (P.prod (p.prod p)) ((P.prod p).prod p) :=
        (measurePreserving_prodAssoc P p p).symm
      exact h3.comp (h2.comp h1)
    have hfst_meas :
        AEStronglyMeasurable (fun t : (Ω × X) × X ↦ R t.1.2 t.1.1) ((P.prod p).prod p) :=
      hR_swap.comp_fst
    have hsnd_meas :
        AEStronglyMeasurable (fun t : (Ω × X) × X ↦ R t.2 t.1.1) ((P.prod p).prod p) := by
      have hcomp : (fun t : (Ω × X) × X ↦ R t.2 t.1.1) =
          (fun t : (Ω × X) × X ↦ R t.1.2 t.1.1) ∘ e := by
        ext ⟨⟨ω, v⟩, u⟩; rfl
      rw [hcomp]
      exact hfst_meas.comp_measurePreserving he_mp
    have h3 : AEStronglyMeasurable
        (Function.uncurry fun (q : Ω × X) (u : X) ↦ R u q.1 * R q.2 q.1) ((P.prod p).prod p) :=
      hsnd_meas.mul hfst_meas
    change AEStronglyMeasurable (fun q : Ω × X ↦ ∫ u, R u q.1 * R q.2 q.1 ∂p) (P.prod p)
    exact h3.integral_prod_right'
  refine (integrable_prod_iff' hΦ_meas).mpr ⟨?_, ?_⟩
  · exact ae_of_all _ fun v ↦ (hint_inner v).integral_prod_left
  · refine (hint_diag.const_mul (∫ u, Real.sqrt (scalarKernel H u u) ∂p)).mono'
      hΦ_meas.norm.prod_swap.integral_prod_right' (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have h1 : (∫ ω, ‖Φ ω v‖ ∂P) ≤ ∫ ω, ∫ u, ‖R u ω * R v ω‖ ∂p ∂P := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (hint_inner v).norm.integral_prod_left (ae_of_all _ fun ω ↦ ?_)
      exact norm_integral_le_integral_norm _
    rw [MeasureTheory.integral_integral_swap (f := fun ω u ↦ ‖R u ω * R v ω‖)
      (hint_inner v).norm] at h1
    have h2 : (∫ u, ∫ ω, ‖R u ω * R v ω‖ ∂P ∂p) ≤
        ∫ u, Real.sqrt (scalarKernel H u u) * Real.sqrt (scalarKernel H v v) ∂p := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (hint_diag.mul_const _) (ae_of_all _ fun u ↦ ?_)
      exact integral_norm_gpResidual_mul_le (H := H) hf hK u v
    exact h1.trans (h2.trans_eq (MeasureTheory.integral_mul_const _ _))

private lemma gpIntegral_sub_bqEstimator_sq_ae_eq {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p) (x : ι → X) :
    ∀ᵐ ω ∂P,
      (gpIntegral p f ω - bqEstimator H p x (fun i ↦ f (x i) ω)) ^ 2 =
        ∫ v, ∫ u, (f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u) *
          (f v ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) v) ∂p ∂p := by
  filter_upwards [gpIntegral_sub_bqEstimator_ae_eq (H := H) hf hf_meas hp x] with ω hω
  rw [hω, sq, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only
  rw [← MeasureTheory.integral_mul_const]

/-- **GP posterior variance of `Z_{f,p}` equals `bqVarianceSq H p x` (Section 3.2, Eqs. 21–22)**:
under `f ∼ GP(0, k)`, the expected squared Bayesian quadrature estimation error
`𝔼_{f ∼ GP(0, k)}[(Z_{f,p} - 𝔼_GP[Z_{f,p} | f(X)])²]` equals
`bqVarianceSq H p x = ∫∫ k dp dp - zᵀ K⁻¹ z`. -/
theorem gp_integral_sub_bqEstimator_sq_expectation_eq_bqVarianceSq {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef) :
    ∫ ω, (gpIntegral p f ω - bqEstimator H p x (fun i ↦ f (x i) ω)) ^ 2 ∂P =
      bqVarianceSq H p x := by
  let R : X → Ω → ℝ := fun u ω ↦ f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u
  rw [integral_congr_ae (gpIntegral_sub_bqEstimator_sq_ae_eq (H := H) hf hf_meas hp x)]
  have hint_outer := integrable_uncurry_gpResidual_prod (H := H) hf hf_meas hp hK
  have hint_inner := integrable_uncurry_gpResidual_mul (H := H) hf hf_meas hp hK
  have hswap_inner (v : X) :
      (∫ ω, ∫ u, R u ω * R v ω ∂p ∂P) = ∫ u, ∫ ω, R u ω * R v ω ∂P ∂p :=
    MeasureTheory.integral_integral_swap (f := fun ω u ↦ R u ω * R v ω) (hint_inner v)
  rw [MeasureTheory.integral_integral_swap
    (f := fun ω v ↦ ∫ u, R u ω * R v ω ∂p) hint_outer]
  have hint_uv (u v : X) : (∫ ω, R u ω * R v ω ∂P) = gpPosteriorCov H x u v :=
    integral_gpResidual_mul_gpResidual (H := H) hf hK u v
  simp_rw [hswap_inner, hint_uv]
  exact double_integral_gpPosteriorCov_eq_bqVarianceSq H hp x

private lemma memLp_gpIntegral_sub_bqEstimator {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef) :
    MemLp (fun ω ↦ gpIntegral p f ω - bqEstimator H p x (fun i ↦ f (x i) ω)) 2 P := by
  have hint_prod := integrable_uncurry_of_isMeanCovGaussianProcess hf hf_meas
    (integrable_sqrt_scalarKernel_of_integrable_featureVec (H := H) hp)
  have haesm_Z : AEStronglyMeasurable (gpIntegral p f) P :=
    hint_prod.integral_prod_right.aestronglyMeasurable
  have haesm_bq : AEStronglyMeasurable (fun ω ↦ bqEstimator H p x (fun i ↦ f (x i) ω)) P :=
    (memLp_bqEstimator (H := H) hf x).aestronglyMeasurable
  have hsq_int : Integrable
      (fun ω ↦ (gpIntegral p f ω - bqEstimator H p x (fun i ↦ f (x i) ω)) ^ 2) P := by
    have hprod := (integrable_uncurry_gpResidual_prod (H := H) hf hf_meas hp hK).integral_prod_left
    have hae : (fun ω ↦ ∫ v, Function.uncurry (fun ω v ↦
        ∫ u, (f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u) *
          (f v ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) v) ∂p) (ω, v) ∂p) =ᵐ[P]
        fun ω ↦ (gpIntegral p f ω - bqEstimator H p x (fun i ↦ f (x i) ω)) ^ 2 := by
      filter_upwards [gpIntegral_sub_bqEstimator_sq_ae_eq (H := H) hf hf_meas hp x] with ω hω
      exact hω.symm
    exact hprod.congr hae
  exact (memLp_two_iff_integrable_sq (haesm_Z.sub haesm_bq)).mpr hsq_int

/-- **Product identity for the squared BQ residual and bounded measurable functionals of the
observations (Section 3.2, Eqs. 21–22 & line 247)**: for any Borel-measurable bounded functional
`g : (ι → ℝ) → ℝ`,
`𝔼[(Z_{f,p} - bqEstimator(f(X)))² · g(f(X))] = bqVarianceSq H p x · 𝔼[g(f(X))]`. -/
theorem gp_integral_sub_bqEstimator_sq_mul_measurable {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef)
    {g : (ι → ℝ) → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ y, |g y| ≤ C) :
    ∫ ω, (gpIntegral p f ω - bqEstimator H p x (fun i ↦ f (x i) ω)) ^ 2 *
        g (fun i ↦ f (x i) ω) ∂P =
      bqVarianceSq H p x * ∫ ω, g (fun i ↦ f (x i) ω) ∂P := by
  obtain ⟨C, hC⟩ := hg_bdd
  let R : X → Ω → ℝ := fun u ω ↦ f u ω - gpPosteriorMean H x (fun i ↦ f (x i) ω) u
  let G : Ω → ℝ := fun ω ↦ g (fun i ↦ f (x i) ω)
  have hG_aem : AEStronglyMeasurable G P :=
    (hg_meas.comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ hf.isGaussianProcess.aemeasurable (x i))).aestronglyMeasurable
  have hint_outer := integrable_uncurry_gpResidual_prod (H := H) hf hf_meas hp hK
  have hint_inner := integrable_uncurry_gpResidual_mul (H := H) hf hf_meas hp hK
  let Φ : Ω → X → ℝ := fun ω v ↦ ∫ u, R u ω * R v ω ∂p
  have hae_sq : ∀ᵐ ω ∂P,
      (gpIntegral p f ω - bqEstimator H p x (fun i ↦ f (x i) ω)) ^ 2 * G ω =
        ∫ v, (∫ u, R u ω * R v ω * G ω ∂p) ∂p := by
    filter_upwards [gpIntegral_sub_bqEstimator_sq_ae_eq (H := H) hf hf_meas hp x] with ω hω
    rw [hω, ← MeasureTheory.integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only [R]
    rw [← MeasureTheory.integral_mul_const]
  rw [integral_congr_ae hae_sq]
  have hint_outer_G :
      Integrable (Function.uncurry fun (ω : Ω) (v : X) ↦ ∫ u, R u ω * R v ω * G ω ∂p)
        (P.prod p) := by
    have heq :
        (Function.uncurry fun (ω : Ω) (v : X) ↦ ∫ u, R u ω * R v ω * G ω ∂p) =
          fun q : Ω × X ↦ G q.1 * Function.uncurry Φ q := by
      ext ⟨ω, v⟩
      simp only [Function.uncurry_apply_pair, Φ]
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      ring
    rw [heq]
    exact hint_outer.bdd_mul hG_aem.comp_fst (ae_of_all _ fun q ↦ by
      rw [Real.norm_eq_abs]
      exact hC _)
  have hint_inner_G (v : X) :
      Integrable (Function.uncurry fun ω u ↦ R u ω * R v ω * G ω) (P.prod p) := by
    have heq :
        (Function.uncurry fun ω u ↦ R u ω * R v ω * G ω) =
          fun q : Ω × X ↦ G q.1 * (R q.2 q.1 * R v q.1) := by
      ext ⟨ω, u⟩
      simp only [Function.uncurry_apply_pair]
      ring
    rw [heq]
    exact (hint_inner v).bdd_mul hG_aem.comp_fst (ae_of_all _ fun q ↦ by
      rw [Real.norm_eq_abs]
      exact hC _)
  have hswap_inner (v : X) :
      (∫ ω, ∫ u, R u ω * R v ω * G ω ∂p ∂P) =
        ∫ u, ∫ ω, R u ω * R v ω * G ω ∂P ∂p :=
    MeasureTheory.integral_integral_swap (f := fun ω u ↦ R u ω * R v ω * G ω) (hint_inner_G v)
  have hinner_eq (u v : X) :
      (∫ ω, R u ω * R v ω * G ω ∂P) =
        gpPosteriorCov H x u v * ∫ ω, G ω ∂P := by
    have hind_pair := gp_residual_pair_indepFun_obs (H := H) hf hK u v
    have hG_comp : G = (fun y : ι → ℝ ↦ g y) ∘ fun ω ↦ (WithLp.toLp 2 fun i ↦ f (x i) ω).ofLp :=
      rfl
    have hind : IndepFun (fun ω ↦ R u ω * R v ω) G P := by
      rw [hG_comp]
      exact hind_pair.comp measurable_id (hg_meas.comp (WithLp.measurable_ofLp 2 _))
    have hRuv_aem : AEStronglyMeasurable (fun ω ↦ R u ω * R v ω) P :=
      ((memLp_gpResidual (H := H) hf x u).aestronglyMeasurable.mul
        (memLp_gpResidual (H := H) hf x v).aestronglyMeasurable)
    have hmul := ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind hRuv_aem hG_aem
    rw [hmul, integral_gpResidual_mul_gpResidual (H := H) hf hK u v]
  rw [MeasureTheory.integral_integral_swap
    (f := fun ω v ↦ ∫ u, R u ω * R v ω * G ω ∂p) hint_outer_G]
  simp_rw [hswap_inner, hinner_eq, MeasureTheory.integral_mul_const]
  rw [double_integral_gpPosteriorCov_eq_bqVarianceSq H hp x]

/-- **Exact conditional expectation of `gpIntegral` (Section 3.1, Eqs. 12–19)**:
convenient wrapper when `f (x i)` is measurable for each sample site `i`. -/
theorem condExp_gpIntegral_eq_bqEstimator_of_measurable_eval {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef)
    (hobs : ∀ i : ι, Measurable (f (x i))) :
    P[gpIntegral p f | MeasurableSpace.comap (fun ω (i : ι) ↦ f (x i) ω) inferInstance] =ᵐ[P]
      fun ω ↦ bqEstimator H p x (fun i ↦ f (x i) ω) :=
  condExp_gpIntegral_eq_bqEstimator (H := H) hf hf_meas hp hK (Measurable.of_eval hobs)

/-- **Constancy of GP posterior variance of `gpIntegral` (Section 3.2, Eqs. 21–22 & line 247)**:
conditioned on the observations `ω ↦ (fun i ↦ f (x i) ω)`, the conditional variance
`Var[gpIntegral p f; P | m_obs]` is almost surely constant and equal to `bqVarianceSq H p x`
(independent of the observed function values). -/
theorem condVar_gpIntegral_eq_bqVarianceSq {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef)
    (hobs : Measurable (fun ω (i : ι) ↦ f (x i) ω)) :
    Var[gpIntegral p f; P | MeasurableSpace.comap (fun ω (i : ι) ↦ f (x i) ω) inferInstance] =ᵐ[P]
      fun _ ↦ bqVarianceSq H p x := by
  let obs : Ω → ι → ℝ := fun ω i ↦ f (x i) ω
  have hm : MeasurableSpace.comap obs inferInstance ≤ ‹MeasurableSpace Ω› := hobs.comap_le
  have hce := condExp_gpIntegral_eq_bqEstimator (H := H) hf hf_meas hp hK hobs
  have hsq_ae :
      (gpIntegral p f - P[gpIntegral p f | MeasurableSpace.comap obs inferInstance]) ^ 2 =ᵐ[P]
        fun ω ↦ (gpIntegral p f ω - bqEstimator H p x (obs ω)) ^ 2 := by
    filter_upwards [hce] with ω hω
    dsimp only [Pi.sub_apply, Pi.pow_apply, obs] at hω ⊢
    rw [hω]
  have hmem_err : MemLp (fun ω ↦ gpIntegral p f ω - bqEstimator H p x (obs ω)) 2 P :=
    memLp_gpIntegral_sub_bqEstimator (H := H) hf hf_meas hp hK
  have hint_err_sq : Integrable (fun ω ↦ (gpIntegral p f ω - bqEstimator H p x (obs ω)) ^ 2) P :=
    hmem_err.integrable_sq
  have hconst_int : Integrable (fun _ : Ω ↦ bqVarianceSq H p x) P := integrable_const _
  have hconst_sm : StronglyMeasurable[MeasurableSpace.comap obs inferInstance]
      (fun _ : Ω ↦ bqVarianceSq H p x) :=
    stronglyMeasurable_const
  have hce_sq :
      P[fun ω ↦ (gpIntegral p f ω - bqEstimator H p x (obs ω)) ^ 2 |
          MeasurableSpace.comap obs inferInstance] =ᵐ[P]
        fun _ ↦ bqVarianceSq H p x := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm hint_err_sq
      (fun s _ _ ↦ hconst_int.integrableOn) (fun s hs _ ↦ ?_)
      hconst_sm.aestronglyMeasurable).symm
    obtain ⟨t, ht, rfl⟩ := hs
    have hmeas_ind : Measurable (t.indicator fun _ : ι → ℝ ↦ (1 : ℝ)) :=
      measurable_const.indicator ht
    have hbdd_ind : ∃ C, ∀ y : ι → ℝ, |(t.indicator fun _ : ι → ℝ ↦ (1 : ℝ)) y| ≤ C := by
      refine ⟨1, fun y ↦ ?_⟩
      by_cases hy : y ∈ t <;> simp [hy]
    have hmul := gp_integral_sub_bqEstimator_sq_mul_measurable (H := H) hf hf_meas hp hK
      hmeas_ind hbdd_ind
    have hs0 : MeasurableSet (obs ⁻¹' t) := ht.preimage hobs
    have hind_lhs :
        (fun ω ↦ (gpIntegral p f ω - bqEstimator H p x (obs ω)) ^ 2 *
          (t.indicator fun _ : ι → ℝ ↦ (1 : ℝ)) (obs ω)) =
          (obs ⁻¹' t).indicator
            fun ω ↦ (gpIntegral p f ω - bqEstimator H p x (obs ω)) ^ 2 := by
      ext ω
      by_cases hω : obs ω ∈ t <;> simp [hω]
    have hind_rhs :
        (fun ω ↦ (t.indicator fun _ : ι → ℝ ↦ (1 : ℝ)) (obs ω)) =
          (obs ⁻¹' t).indicator (fun _ : Ω ↦ (1 : ℝ)) := by
      ext ω
      by_cases hω : obs ω ∈ t <;> simp [hω]
    rw [hind_lhs, hind_rhs, integral_indicator hs0, integral_indicator hs0,
      setIntegral_const, smul_eq_mul, mul_one] at hmul
    rw [setIntegral_const, smul_eq_mul, mul_comm, hmul]
  rw [ProbabilityTheory.condVar_def (MeasurableSpace.comap obs inferInstance) (gpIntegral p f) P]
  exact (condExp_congr_ae hsq_ae).trans hce_sq

/-- **Proposition 1 in exact conditional-variance form (Section 4)**: conditioned on the
observations `ω ↦ (fun i ↦ f (x i) ω)`, the conditional variance of `gpIntegral p f` equals almost
surely the squared weighted MMD `weightedMMDSq H p (bqWeights H p x) x`. -/
theorem condVar_gpIntegral_eq_weightedMMDSq {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef)
    (hobs : Measurable (fun ω (i : ι) ↦ f (x i) ω)) :
    Var[gpIntegral p f; P | MeasurableSpace.comap (fun ω (i : ι) ↦ f (x i) ω) inferInstance] =ᵐ[P]
      fun _ ↦ weightedMMDSq H p (bqWeights H p x) x := by
  rw [← bqVarianceSq_eq_weightedMMDSq_bqWeights H hK.isUnit hp]
  exact condVar_gpIntegral_eq_bqVarianceSq (H := H) hf hf_meas hp hK hobs

/-- **Pythagorean Bayes risk decomposition (Section 4, line 279)**: for any Borel-measurable
estimator `zHat : (ι → ℝ) → ℝ` with `ω ↦ zHat (fun i ↦ f (x i) ω)` in `L^2(P)`, the GP prior
mean squared error decomposes orthogonally around the Bayesian quadrature posterior mean
`bqEstimator H p x`:
`𝔼[(Z - zHat(f(X)))²] = bqVarianceSq H p x + 𝔼[(bqEstimator(f(X)) - zHat(f(X)))²]`. -/
theorem gp_bayes_risk_decomp {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef)
    {zHat : (ι → ℝ) → ℝ} (hz_meas : Measurable zHat)
    (hz_mem : MemLp (fun ω ↦ zHat (fun i ↦ f (x i) ω)) 2 P) :
    ∫ ω, (gpIntegral p f ω - zHat (fun i ↦ f (x i) ω)) ^ 2 ∂P =
      bqVarianceSq H p x +
        ∫ ω, (bqEstimator H p x (fun i ↦ f (x i) ω) - zHat (fun i ↦ f (x i) ω)) ^ 2 ∂P := by
  let err : Ω → ℝ := fun ω ↦ gpIntegral p f ω - bqEstimator H p x (fun i ↦ f (x i) ω)
  let diff : Ω → ℝ := fun ω ↦ bqEstimator H p x (fun i ↦ f (x i) ω) - zHat (fun i ↦ f (x i) ω)
  have herr_mem : MemLp err 2 P := memLp_gpIntegral_sub_bqEstimator (H := H) hf hf_meas hp hK
  have hbq_mem : MemLp (fun ω ↦ bqEstimator H p x (fun i ↦ f (x i) ω)) 2 P :=
    memLp_bqEstimator (H := H) hf x
  have hdiff_mem : MemLp diff 2 P := hbq_mem.sub hz_mem
  have hfun : (fun ω ↦ (gpIntegral p f ω - zHat (fun i ↦ f (x i) ω)) ^ 2) =
      fun ω ↦ err ω ^ 2 + (2 * (err ω * diff ω) + diff ω ^ 2) := by
    ext ω
    dsimp [err, diff]
    ring
  have hcross_int : Integrable (fun ω ↦ 2 * (err ω * diff ω)) P :=
    (herr_mem.integrable_mul hdiff_mem).const_mul 2
  rw [hfun,
    integral_add (f := fun ω ↦ err ω ^ 2) (g := fun ω ↦ 2 * (err ω * diff ω) + diff ω ^ 2)
      herr_mem.integrable_sq (hcross_int.add hdiff_mem.integrable_sq),
    integral_add (f := fun ω ↦ 2 * (err ω * diff ω)) (g := fun ω ↦ diff ω ^ 2)
      hcross_int hdiff_mem.integrable_sq,
    integral_const_mul]
  have horth : (∫ ω, err ω * diff ω ∂P) = 0 := by
    have hg_meas : Measurable (fun y : ι → ℝ ↦ bqEstimator H p x y - zHat y) :=
      (measurable_bqEstimator (H := H) x).sub hz_meas
    exact gp_integral_sub_bqEstimator_orth_measurable (H := H) hf hf_meas hp hK hg_meas hdiff_mem
  rw [horth, mul_zero, zero_add,
    gp_integral_sub_bqEstimator_sq_expectation_eq_bqVarianceSq (H := H) hf hf_meas hp hK]

omit [DecidableEq ι] in
/-- **Proposition 1 directly on `f ∼ GP(0, k)` (Section 4)**: for any weight vector `w : ι → ℝ`,
the GP prior mean squared error of `weightedQuadrature w x` equals the squared weighted MMD:
`𝔼_{f ∼ GP(0, k)}[(Z_{f,p} - ∑ i, w_i f(x_i))²] = weightedMMDSq H p w x`. -/
theorem gp_integral_sub_weightedQuadrature_sq_expectation_eq_weightedMMDSq {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef) (w : ι → ℝ) :
    ∫ ω, (gpIntegral p f ω - weightedQuadrature w x (fun u ↦ f u ω)) ^ 2 ∂P =
      weightedMMDSq H p w x := by
  classical
  let zHat : (ι → ℝ) → ℝ := fun y ↦ ∑ i : ι, w i * y i
  have hz_meas : Measurable zHat := by
    dsimp [zHat]
    fun_prop
  have hz_mem : MemLp (fun ω ↦ zHat (fun i ↦ f (x i) ω)) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦
      (hf.isGaussianProcess.hasGaussianLaw_eval (x i)).memLp_two.const_mul (w i)
  have hquad_pt (ω : Ω) :
      weightedQuadrature w x (fun u ↦ f u ω) = zHat (fun i ↦ f (x i) ω) := by
    simp [weightedQuadrature_def, zHat]
  simp_rw [hquad_pt]
  rw [gp_bayes_risk_decomp (H := H) hf hf_meas hp hK hz_meas hz_mem,
    weightedMMDSq_eq_bqVarianceSq_add_gram_quad H hK.isUnit hp w]
  congr 1
  let d : ι → ℝ := w - bqWeights H p x
  have hdiff_sq :
      (fun ω ↦ (bqEstimator H p x (fun i ↦ f (x i) ω) - zHat (fun i ↦ f (x i) ω)) ^ 2) =
        fun ω ↦ ∑ i : ι, ∑ j : ι, d i * d j * (f (x i) ω * f (x j) ω) := by
    ext ω
    have hsub : bqEstimator H p x (fun i ↦ f (x i) ω) - zHat (fun i ↦ f (x i) ω) =
        -(∑ i : ι, d i * f (x i) ω) := by
      rw [bqEstimator_eq_dotProduct_bqWeights, dotProduct]
      dsimp [zHat, d]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hsub, neg_sq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff_sq]
  rw [integral_finsetSum Finset.univ (f := fun i ω ↦ ∑ j : ι, d i * d j * (f (x i) ω * f (x j) ω))
    fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((hf.isGaussianProcess.hasGaussianLaw_eval (x i)).memLp_two.integrable_mul
        (hf.isGaussianProcess.hasGaussianLaw_eval (x j)).memLp_two).const_mul (d i * d j)]
  simp_rw [integral_finsetSum Finset.univ
    (f := fun j ω ↦ d _ * d j * (f (x _) ω * f (x j) ω)) fun j _ ↦
    ((hf.isGaussianProcess.hasGaussianLaw_eval _).memLp_two.integrable_mul
      (hf.isGaussianProcess.hasGaussianLaw_eval (x j)).memLp_two).const_mul _,
    integral_const_mul, integral_gpEval_mul_gpEval (H := H) hf (x _) (x _)]
  simp only [dotProduct, mulVec, kernelGramMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Bayes optimality of `bqEstimator` over all measurable $L^2(P)$ estimators (Section 4,
line 279)**: `bqVarianceSq H p x ≤ 𝔼[(Z - zHat(f(X)))²]` for every Borel-measurable estimator
`zHat : (ι → ℝ) → ℝ` with `zHat(f(X)) ∈ L^2(P)`. -/
theorem bqVarianceSq_le_measurable_gp_mse {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef)
    {zHat : (ι → ℝ) → ℝ} (hz_meas : Measurable zHat)
    (hz_mem : MemLp (fun ω ↦ zHat (fun i ↦ f (x i) ω)) 2 P) :
    bqVarianceSq H p x ≤
      ∫ ω, (gpIntegral p f ω - zHat (fun i ↦ f (x i) ω)) ^ 2 ∂P := by
  rw [gp_bayes_risk_decomp (H := H) hf hf_meas hp hK hz_meas hz_mem]
  have hnn : 0 ≤
      ∫ ω, (bqEstimator H p x (fun i ↦ f (x i) ω) - zHat (fun i ↦ f (x i) ω)) ^ 2 ∂P :=
    integral_nonneg (μ := P) fun _ ↦ sq_nonneg _
  linarith

/-- **Almost-sure uniqueness of the Bayes-optimal estimator (Section 4, line 279)**: a
measurable estimator `zHat` achieves `bqVarianceSq H p x` if and only if
`zHat (fun i ↦ f (x i) ω) =ᵐ[P] bqEstimator H p x (fun i ↦ f (x i) ω)`. -/
theorem measurable_gp_mse_eq_bqVarianceSq_iff {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef)
    {zHat : (ι → ℝ) → ℝ} (hz_meas : Measurable zHat)
    (hz_mem : MemLp (fun ω ↦ zHat (fun i ↦ f (x i) ω)) 2 P) :
    (∫ ω, (gpIntegral p f ω - zHat (fun i ↦ f (x i) ω)) ^ 2 ∂P =
      bqVarianceSq H p x) ↔
      (fun ω ↦ zHat (fun i ↦ f (x i) ω)) =ᵐ[P]
        fun ω ↦ bqEstimator H p x (fun i ↦ f (x i) ω) := by
  have hbq_mem : MemLp (fun ω ↦ bqEstimator H p x (fun i ↦ f (x i) ω)) 2 P :=
    memLp_bqEstimator (H := H) hf x
  rw [gp_bayes_risk_decomp (H := H) hf hf_meas hp hK hz_meas hz_mem, add_eq_left,
    integral_eq_zero_iff_of_nonneg_ae
      (f := fun ω ↦ (bqEstimator H p x (fun i ↦ f (x i) ω) - zHat (fun i ↦ f (x i) ω)) ^ 2)
      (ae_of_all _ fun _ ↦ sq_nonneg _) (hbq_mem.sub hz_mem).integrable_sq]
  constructor
  · intro hae
    filter_upwards [hae] with ω hω
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hω)).symm
  · intro hae
    filter_upwards [hae] with ω hω
    simp [hω]

/-- **Minimum-MSE variational characterization of `bqVarianceSq H p x` (Section 4, line 279)**:
`bqVarianceSq H p x` equals the infimum of `𝔼[(Z_{f,p} - zHat(f(X)))²]` over all
Borel-measurable estimators `zHat : (ι → ℝ) → ℝ` with `zHat(f(X)) ∈ L^2(P)`. -/
theorem bqVarianceSq_eq_iInf_measurable_gp_mse {f : X → Ω → ℝ}
    (hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel H) P)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (p.prod P))
    (hp : Integrable (featureVec H) p)
    {x : ι → X} (hK : (kernelGramMatrix H x).PosDef) :
    bqVarianceSq H p x =
      ⨅ zHat : {zHat : (ι → ℝ) → ℝ //
        Measurable zHat ∧ MemLp (fun ω ↦ zHat (fun i ↦ f (x i) ω)) 2 P},
        ∫ ω, (gpIntegral p f ω - zHat.1 (fun i ↦ f (x i) ω)) ^ 2 ∂P := by
  have hbq_meas : Measurable (bqEstimator H p x) := measurable_bqEstimator (H := H) x
  have hbq_mem : MemLp (fun ω ↦ bqEstimator H p x (fun i ↦ f (x i) ω)) 2 P :=
    memLp_bqEstimator (H := H) hf x
  let Sub := {zHat : (ι → ℝ) → ℝ //
    Measurable zHat ∧ MemLp (fun ω ↦ zHat (fun i ↦ f (x i) ω)) 2 P}
  let obj : Sub → ℝ := fun zHat ↦
    ∫ ω, (gpIntegral p f ω - zHat.1 (fun i ↦ f (x i) ω)) ^ 2 ∂P
  let zBQ : Sub := ⟨bqEstimator H p x, hbq_meas, hbq_mem⟩
  have : Nonempty Sub := ⟨zBQ⟩
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun zHat ↦
      bqVarianceSq_le_measurable_gp_mse (H := H) hf hf_meas hp hK zHat.2.1 zHat.2.2
  · have hbdd : BddBelow (range obj) := by
      refine ⟨bqVarianceSq H p x, ?_⟩
      rintro _ ⟨zHat, rfl⟩
      exact bqVarianceSq_le_measurable_gp_mse (H := H) hf hf_meas hp hK zHat.2.1 zHat.2.2
    exact (ciInf_le hbdd zBQ).trans_eq
      (gp_integral_sub_bqEstimator_sq_expectation_eq_bqVarianceSq (H := H) hf hf_meas hp hK)

end GPVarianceAndOptimality

/-! ### 4. Joint non-vacuity witness via `ProbabilityTheory.gaussianProcessLaw` -/

section GPNonVacuityWitness

private lemma isCovarianceKernel_finTwoRKHS :
    ProbabilityTheory.IsCovarianceKernel (scalarKernel FinTwoRKHS) := by
  have heq : (fun s t : Fin 2 ↦
      ⟪featureVec FinTwoRKHS s, featureVec FinTwoRKHS t⟫_ℝ) = scalarKernel FinTwoRKHS :=
    funext fun s ↦ funext fun t ↦ inner_featureVec_featureVec FinTwoRKHS s t
  exact heq ▸ ProbabilityTheory.isCovarianceKernel_inner (featureVec FinTwoRKHS)

/-- **Joint non-vacuity witness**: on `FinTwoRKHS` with `counterexampleMeasure`, canonical path
measure `P = ProbabilityTheory.gaussianProcessLaw 0 (scalarKernel FinTwoRKHS) _`, coordinate
process `f t ω = ω t`, and sample `x = ![1] : Fin 1 → Fin 2`, all standing hypotheses of the GP
Bayesian quadrature and conditional expectation/variance theorems hold jointly with strictly
positive posterior variance `bqVarianceSq FinTwoRKHS counterexampleMeasure ![1] = 1 / 9 > 0`. -/
theorem gp_bq_nonvacuity_witness :
    ∃ (P : Measure (Fin 2 → ℝ)),
      IsProbabilityMeasure P ∧
      ProbabilityTheory.IsMeanCovGaussianProcess
        (fun (t : Fin 2) (ω : Fin 2 → ℝ) ↦ ω t) 0 (scalarKernel FinTwoRKHS) P ∧
      AEStronglyMeasurable
        (Function.uncurry fun (t : Fin 2) (ω : Fin 2 → ℝ) ↦ ω t)
        (counterexampleMeasure.prod P) ∧
      Integrable (featureVec FinTwoRKHS) counterexampleMeasure ∧
      (kernelGramMatrix FinTwoRKHS (![1] : Fin 1 → Fin 2)).PosDef ∧
      0 < bqVarianceSq FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2) ∧
      (∫ ω, (gpIntegral counterexampleMeasure (fun (t : Fin 2) (ω : Fin 2 → ℝ) ↦ ω t) ω -
        bqEstimator FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2)
          (fun i ↦ ω ((![1] : Fin 1 → Fin 2) i))) ^ 2 ∂P =
        bqVarianceSq FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2)) ∧
      Measurable (fun (ω : Fin 2 → ℝ) (i : Fin 1) ↦ ω ((![1] : Fin 1 → Fin 2) i)) ∧
      (P[gpIntegral counterexampleMeasure (fun (t : Fin 2) (ω : Fin 2 → ℝ) ↦ ω t) |
          MeasurableSpace.comap
            (fun (ω : Fin 2 → ℝ) (i : Fin 1) ↦ ω ((![1] : Fin 1 → Fin 2) i)) inferInstance]
        =ᵐ[P]
        fun ω ↦ bqEstimator FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2)
          (fun i ↦ ω ((![1] : Fin 1 → Fin 2) i))) ∧
      (Var[gpIntegral counterexampleMeasure (fun (t : Fin 2) (ω : Fin 2 → ℝ) ↦ ω t); P |
          MeasurableSpace.comap
            (fun (ω : Fin 2 → ℝ) (i : Fin 1) ↦ ω ((![1] : Fin 1 → Fin 2) i)) inferInstance]
        =ᵐ[P]
        fun _ ↦ bqVarianceSq FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2)) := by
  let P : Measure (Fin 2 → ℝ) :=
    ProbabilityTheory.gaussianProcessLaw 0 (scalarKernel FinTwoRKHS) isCovarianceKernel_finTwoRKHS
  let f : Fin 2 → (Fin 2 → ℝ) → ℝ := fun t ω ↦ ω t
  let x : Fin 1 → Fin 2 := ![1]
  have hf : ProbabilityTheory.IsMeanCovGaussianProcess f 0 (scalarKernel FinTwoRKHS) P :=
    ProbabilityTheory.isMeanCovGaussianProcess_gaussianProcessLaw 0 isCovarianceKernel_finTwoRKHS
  have hP : IsProbabilityMeasure P := hf.isGaussianProcess.isProbabilityMeasure
  have hf_meas : AEStronglyMeasurable (Function.uncurry f) (counterexampleMeasure.prod P) := by
    have hcont : Continuous (Function.uncurry f) := by
      rw [continuous_prod_of_discrete_left]
      intro t
      exact continuous_apply t
    exact hcont.aestronglyMeasurable
  have hp : Integrable (featureVec FinTwoRKHS) counterexampleMeasure :=
    integrable_featureVec_counterexampleMeasure
  have hK : (kernelGramMatrix FinTwoRKHS x).PosDef := by
    have hherm : (kernelGramMatrix FinTwoRKHS x).IsHermitian := by
      ext i j
      fin_cases i; fin_cases j
      simp
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv ↦ ?_
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
    simp only [dotProduct, mulVec, Fin.sum_univ_one, kernelGramMatrix_apply, x,
      Matrix.cons_val_zero, scalarKernel_finTwoRKHS_self, Pi.star_apply, star_trivial]
    rw [one_mul]
    exact mul_self_pos.mpr hv0
  have hvar_pos : 0 < bqVarianceSq FinTwoRKHS counterexampleMeasure x := by
    have hdouble :
        (∫ y, ∫ u, scalarKernel FinTwoRKHS u y ∂counterexampleMeasure ∂counterexampleMeasure) =
          (5 / 9 : ℝ) := by
      simp_rw [integral_scalarKernel_counterexampleMeasure]
      have hi0 : Integrable (fun y : Fin 2 ↦ if y = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ))
          (ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (0 : Fin 2)) :=
        (Integrable.of_finite (μ := Measure.dirac (0 : Fin 2))).smul_measure ENNReal.ofReal_ne_top
      have hi1 : Integrable (fun y : Fin 2 ↦ if y = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ))
          (ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac (1 : Fin 2)) :=
        (Integrable.of_finite (μ := Measure.dirac (1 : Fin 2))).smul_measure ENNReal.ofReal_ne_top
      rw [counterexampleMeasure_def, integral_add_measure hi0 hi1,
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
      norm_num
    have hK_eq_one : kernelGramMatrix FinTwoRKHS x = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [x, scalarKernel_finTwoRKHS_self]
    rw [bqVarianceSq_def, hdouble, hK_eq_one, inv_one]
    simp [dotProduct, mulVec, kernelExpectationVec_apply, x,
      integral_scalarKernel_counterexampleMeasure]
    norm_num
  have hmse :=
    gp_integral_sub_bqEstimator_sq_expectation_eq_bqVarianceSq
      (H := FinTwoRKHS) hf hf_meas hp hK
  have hobs : Measurable (fun (ω : Fin 2 → ℝ) (i : Fin 1) ↦ f (x i) ω) :=
    Measurable.of_eval fun i ↦ (continuous_apply (x i)).measurable
  have hce := condExp_gpIntegral_eq_bqEstimator (H := FinTwoRKHS) hf hf_meas hp hK hobs
  have hcv := condVar_gpIntegral_eq_bqVarianceSq (H := FinTwoRKHS) hf hf_meas hp hK hobs
  exact ⟨P, hP, hf, hf_meas, hp, hK, hvar_pos, hmse, hobs, hce, hcv⟩

end GPNonVacuityWitness

end Papers.arxiv_1204_1664

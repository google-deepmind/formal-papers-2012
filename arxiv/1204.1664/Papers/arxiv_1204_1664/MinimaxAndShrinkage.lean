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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1204_1664.BayesianQuadrature
public import Papers.arxiv_1204_1664.HerdingCounterexample

/-!
# Minimax Optimality, Herding Dominance, Empirical Bounds, and Bayesian Shrinkage

Section 4 minimax identities (Eqs. 30–32) and herding dominance (Eq. 33), Section 6.2 empirical
RKHS error bounds (Eqs. 38–39), Section 3.1.1 3-point negative-weight and Bayesian shrinkage
witness, and characteristic-kernel separation witness on `FinTwoRKHS` (Huszár and Duvenaud,
UAI 2012; `arXiv:1204.1664v3`, 2016; standard Lean axioms).
-/

public section

open MeasureTheory Set Function Matrix
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace Papers.arxiv_1204_1664

/-! ### 1. Minimax optimality over linear weights, continuous estimators, and all estimators -/

section MinimaxOptimality

variable (H : Type*) {X : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- **First minimax identity (unit ball)**: `bqVarianceSq H p x` equals the worst-case squared
integration error of the Bayesian quadrature estimator over `{f : H | ‖f‖ ≤ 1}`. -/
theorem bqVarianceSq_eq_sSup_unitBall_error_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) :
    bqVarianceSq H p x = sSup ((fun f : H ↦
      |targetIntegral f p - weightedQuadrature (bqWeights H p x) x f| ^ 2) '' {f : H | ‖f‖ ≤ 1}) :=
  by rw [bqVarianceSq_eq_weightedMMDSq_bqWeights H hK hp, weightedMMDSq_eq_sSup_unitBall H hp]

/-- **First minimax identity (unit sphere)**: when `H` is nontrivial, `bqVarianceSq H p x` equals
the worst-case squared integration error of the BQ estimator over `{f : H | ‖f‖ = 1}`. -/
theorem bqVarianceSq_eq_sSup_unitSphere_error_sq [Nontrivial H] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) :
    bqVarianceSq H p x = sSup ((fun f : H ↦
      |targetIntegral f p - weightedQuadrature (bqWeights H p x) x f| ^ 2) '' {f : H | ‖f‖ = 1}) :=
  by rw [bqVarianceSq_eq_weightedMMDSq_bqWeights H hK hp, weightedMMDSq_eq_sSup_unitSphere H hp]

/-- **Third minimax identity (infimum over linear weights on the unit ball)**. -/
theorem bqVarianceSq_eq_iInf_weights_sSup_unitBall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) :
    bqVarianceSq H p x = ⨅ w : ι → ℝ,
      sSup ((fun f : H ↦ |targetIntegral f p - weightedQuadrature w x f| ^ 2) '' {f : H | ‖f‖ ≤
        1}) := by
  simp_rw [← weightedMMDSq_eq_sSup_unitBall H hp]; symm; rw [iInf]
  refine IsLeast.csInf_eq ⟨⟨bqWeights H p x,
    (bqVarianceSq_eq_weightedMMDSq_bqWeights H hK hp).symm⟩, ?_⟩
  rintro _ ⟨w, rfl⟩; exact bqVarianceSq_le_weightedMMDSq H hK hp w

/-- **Third minimax identity (infimum over linear weights on the unit sphere)**. -/
theorem bqVarianceSq_eq_iInf_weights_sSup_unitSphere [Nontrivial H] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) :
    bqVarianceSq H p x = ⨅ w : ι → ℝ,
      sSup ((fun f : H ↦ |targetIntegral f p - weightedQuadrature w x f| ^ 2) '' {f : H | ‖f‖ =
        1}) := by
  simp_rw [← weightedMMDSq_eq_sSup_unitSphere H hp]; symm; rw [iInf]
  refine IsLeast.csInf_eq ⟨⟨bqWeights H p x,
    (bqVarianceSq_eq_weightedMMDSq_bqWeights H hK hp).symm⟩, ?_⟩
  rintro _ ⟨w, rfl⟩; exact bqVarianceSq_le_weightedMMDSq H hK hp w

private lemma exists_antipodal_witness {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) (zHat : (ι → ℝ) → ℝ) :
    ∃ f : H, (‖f‖ = 1 ∨ bqVarianceSq H p x = 0 ∧ f = 0) ∧ (∀ i : ι, f (x i) = 0) ∧
      bqVarianceSq H p x ≤ |targetIntegral f p - zHat (fun i ↦ f (x i))| ^ 2 := by
  let r : H := meanElement H p - bqMeanElement H p x
  have hr_norm_sq : ‖r‖ ^ 2 = bqVarianceSq H p x :=
    (bqVarianceSq_eq_norm_meanElement_sub_bqMeanElement_sq H hK hp).symm
  have hr_sample (i : ι) : r (x i) = 0 := by
    dsimp [r]; rw [bqMeanElement_eq_sampleProj_meanElement H hK hp, RKHS.coe_sub, Pi.sub_apply,
      RKHS.sampleProj_apply_sample, sub_self]
  have hr_int : targetIntegral r p = ‖r‖ ^ 2 := by
    rw [targetIntegral_eq_inner_meanElement H hp r, real_inner_comm]
    have horth := inner_meanElement_sub_bqMeanElement_eq_zero_of_mem H hK hp
      (bqMeanElement_mem_sampleSubspace H p x)
    rw [real_inner_comm] at horth
    conv_lhs => rw [show meanElement H p = r + bqMeanElement H p x by simp [r]]
    rw [inner_add_left, horth, add_zero, real_inner_self_eq_norm_sq]
  by_cases hr : ‖r‖ = 0
  · have hvar0 : bqVarianceSq H p x = 0 := by rw [← hr_norm_sq, hr, zero_pow two_ne_zero]
    exact ⟨0, Or.inr ⟨hvar0, rfl⟩, fun _ ↦ by simp, by rw [hvar0]; exact sq_nonneg _⟩
  · let s : ℝ := if zHat 0 ≤ 0 then 1 else -1
    have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    let f : H := (s * ‖r‖⁻¹) • r
    have hf_sample (i : ι) : f (x i) = 0 := by simp [f, hr_sample i]
    have hf_int : targetIntegral f p = s * ‖r‖ := by
      rw [targetIntegral_eq_inner_meanElement H hp f, real_inner_smul_left,
        ← targetIntegral_eq_inner_meanElement H hp r, hr_int, sq, mul_assoc,
          inv_mul_cancel_left₀ hr]
    refine ⟨f, Or.inl (by simp [f, norm_smul, hs_abs, inv_mul_cancel₀ hr]), hf_sample, ?_⟩
    rw [← hr_norm_sq, hf_int, show (fun i ↦ f (x i)) = 0 from funext hf_sample]
    have hle : ‖r‖ ≤ |s * ‖r‖ - zHat 0| := by
      dsimp [s]; split_ifs with hc
      · simpa using ((le_sub_self_iff ‖r‖).mpr hc).trans (le_abs_self _)
      · push Not at hc
        rw [show -1 * ‖r‖ - zHat 0 = -(‖r‖ + zHat 0) by ring, abs_neg]
        exact (le_add_of_nonneg_right hc.le).trans (le_abs_self _)
    exact pow_le_pow_left₀ (norm_nonneg r) hle 2

/-- **Universal antipodal lower bound on the unit ball for arbitrary estimators**. -/
theorem exists_unitBall_bqVarianceSq_le_error_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) (zHat : (ι → ℝ) → ℝ) :
    ∃ f : H, ‖f‖ ≤ 1 ∧ (∀ i : ι, f (x i) = 0) ∧
      bqVarianceSq H p x ≤ |targetIntegral f p - zHat (fun i ↦ f (x i))| ^ 2 := by
  obtain ⟨f, hnorm, hsample, herr⟩ := exists_antipodal_witness H hK hp zHat
  exact ⟨f, hnorm.elim le_of_eq (fun ⟨_, h⟩ ↦ by simp [h]), hsample, herr⟩

/-- **Universal antipodal lower bound on the unit sphere for arbitrary estimators**. -/
theorem exists_unitSphere_bqVarianceSq_le_error_sq [Nontrivial H] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) (zHat : (ι → ℝ) → ℝ) :
    ∃ f : H, ‖f‖ = 1 ∧
      bqVarianceSq H p x ≤ |targetIntegral f p - zHat (fun i ↦ f (x i))| ^ 2 := by
  obtain ⟨f, hnorm, _, herr⟩ := exists_antipodal_witness H hK hp zHat
  rcases hnorm with h1 | ⟨hvar0, _⟩
  · exact ⟨f, h1, herr⟩
  · obtain ⟨w, hw⟩ := exists_ne (0 : H)
    exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)],
      by rw [hvar0]; exact sq_nonneg _⟩

private lemma bqEstimator_error_sq_le_bqVarianceSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) {f : H} (hf : ‖f‖ ≤ 1) :
    |targetIntegral f p - bqEstimator H p x (fun i ↦ f (x i))| ^ 2 ≤ bqVarianceSq H p x := by
  rw [bqEstimator_eq_weightedQuadrature, targetIntegral_sub_weightedQuadrature_eq_inner H hp,
    ← bqMeanElement_def, bqVarianceSq_eq_norm_meanElement_sub_bqMeanElement_sq H hK hp]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_real_inner_le_norm f _).trans (mul_le_of_le_one_left (norm_nonneg _) hf)) 2

/-- **Unrestricted `ENNReal` minimax identity on the unit ball** over all arbitrary estimators
`zHat : (ι → ℝ) → ℝ` with zero continuity assumptions. -/
theorem bqVarianceSq_eq_iInf_estimator_sSup_unitBall_ennreal {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) :
    ENNReal.ofReal (bqVarianceSq H p x) =
      ⨅ (zHat : (ι → ℝ) → ℝ), ⨆ (f : H) (_ : ‖f‖ ≤ 1),
        ENNReal.ofReal (|targetIntegral f p - zHat (fun i ↦ f (x i))| ^ 2) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun zHat ↦ ?_
    obtain ⟨f, hf_norm, _, hf_err⟩ := exists_unitBall_bqVarianceSq_le_error_sq H hK hp zHat
    exact (ENNReal.ofReal_le_ofReal hf_err).trans (le_iSup_of_le f (le_iSup_of_le hf_norm le_rfl))
  · exact iInf_le_of_le (bqEstimator H p x) (iSup₂_le fun _ hf ↦
      ENNReal.ofReal_le_ofReal (bqEstimator_error_sq_le_bqVarianceSq H hK hp hf))

/-- **Unrestricted `ENNReal` minimax identity on the unit sphere** over all arbitrary estimators
`zHat : (ι → ℝ) → ℝ` with zero continuity assumptions. -/
theorem bqVarianceSq_eq_iInf_estimator_sSup_unitSphere_ennreal [Nontrivial H] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) :
    ENNReal.ofReal (bqVarianceSq H p x) =
      ⨅ (zHat : (ι → ℝ) → ℝ), ⨆ (f : H) (_ : ‖f‖ = 1),
        ENNReal.ofReal (|targetIntegral f p - zHat (fun i ↦ f (x i))| ^ 2) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun zHat ↦ ?_
    obtain ⟨f, hf_norm, hf_err⟩ := exists_unitSphere_bqVarianceSq_le_error_sq H hK hp zHat
    exact (ENNReal.ofReal_le_ofReal hf_err).trans (le_iSup_of_le f (le_iSup_of_le hf_norm le_rfl))
  · exact iInf_le_of_le (bqEstimator H p x) (iSup₂_le fun _ hf ↦
      ENNReal.ofReal_le_ofReal (bqEstimator_error_sq_le_bqVarianceSq H hK hp hf.le))

/-- When the squared error image over `{f : H | ‖f‖ ≤ 1}` is bounded above, its `ℝ`-valued
supremum is at least `bqVarianceSq H p x`. -/
theorem bqVarianceSq_le_sSup_unitBall_of_bddAbove {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) {zHat : (ι → ℝ) → ℝ}
    (hbdd : BddAbove ((fun f : H ↦ |targetIntegral f p - zHat (fun i ↦ f (x i))| ^ 2) ''
      {f : H | ‖f‖ ≤ 1})) :
    bqVarianceSq H p x ≤
      sSup ((fun f : H ↦ |targetIntegral f p - zHat (fun i ↦ f (x i))| ^ 2) ''
        {f : H | ‖f‖ ≤ 1}) := by
  obtain ⟨f, hf_norm, _, hf_err⟩ := exists_unitBall_bqVarianceSq_le_error_sq H hK hp zHat
  exact hf_err.trans (le_csSup hbdd ⟨f, hf_norm, rfl⟩)

/-- When `H` is nontrivial and the squared error image over `{f : H | ‖f‖ = 1}` is bounded above,
its `ℝ`-valued supremum is at least `bqVarianceSq H p x`. -/
theorem bqVarianceSq_le_sSup_unitSphere_of_bddAbove [Nontrivial H] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) {zHat : (ι → ℝ) → ℝ}
    (hbdd : BddAbove ((fun f : H ↦ |targetIntegral f p - zHat (fun i ↦ f (x i))| ^ 2) ''
      {f : H | ‖f‖ = 1})) :
    bqVarianceSq H p x ≤
      sSup ((fun f : H ↦ |targetIntegral f p - zHat (fun i ↦ f (x i))| ^ 2) ''
        {f : H | ‖f‖ = 1}) := by
  obtain ⟨f, hf_norm, hf_err⟩ := exists_unitSphere_bqVarianceSq_le_error_sq H hK hp zHat
  exact hf_err.trans (le_csSup hbdd ⟨f, hf_norm, rfl⟩)

/-- For any continuous estimator `zHat : C(ι → ℝ, ℝ)` on a finite index type `ι`, the squared
estimation errors over `{f : H | ‖f‖ ≤ 1}` are bounded above. -/
theorem bddAbove_error_sq_unitBall_of_continuous {ι : Type*} [Finite ι]
    {p : Measure X} (hp : Integrable (featureVec H) p) (x : ι → X) (zHat : C(ι → ℝ, ℝ)) :
    BddAbove ((fun f : H ↦ |targetIntegral f p - zHat (fun i ↦ f (x i))| ^ 2) ''
      {f : H | ‖f‖ ≤ 1}) := by
  cases nonempty_fintype ι
  let E : H →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun i : ι ↦ RKHS.eval H (x i)
  have hsub : ({f : H | ‖f‖ ≤ 1} : Set H) ⊆ Metric.closedBall (0 : H) 1 :=
    fun f hf ↦ by simpa [dist_zero_right] using hf
  have hcomp : IsCompact (closure (E '' {f : H | ‖f‖ ≤ 1})) :=
    (E.lipschitzWith.isBounded_image (Metric.isBounded_closedBall.subset hsub)).isCompact_closure
  obtain ⟨C, hC⟩ := (hcomp.image zHat.continuous).isBounded.exists_pos_norm_le
  refine ⟨(‖meanElement H p‖ + C) ^ 2, ?_⟩
  rintro _ ⟨f, hf : ‖f‖ ≤ 1, rfl⟩
  have h1 : |targetIntegral f p| ≤ ‖meanElement H p‖ := by
    rw [targetIntegral_eq_inner_meanElement H hp f]
    exact (abs_real_inner_le_norm f (meanElement H p)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hf)
  have hEf : E f = fun i ↦ f (x i) := by ext i; simp [E]
  have h2 : |zHat (fun i ↦ f (x i))| ≤ C := by
    rw [← hEf]; simpa [Real.norm_eq_abs] using hC.2 (zHat (E f)) ⟨E f, subset_closure ⟨f, hf, rfl⟩,
      rfl⟩
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add h1 h2)) 2

/-- For any continuous estimator `zHat : C(ι → ℝ, ℝ)` on a finite index type `ι`, the squared
estimation errors over `{f : H | ‖f‖ = 1}` are bounded above. -/
theorem bddAbove_error_sq_unitSphere_of_continuous {ι : Type*} [Finite ι]
    {p : Measure X} (hp : Integrable (featureVec H) p) (x : ι → X) (zHat : C(ι → ℝ, ℝ)) :
    BddAbove ((fun f : H ↦ |targetIntegral f p - zHat (fun i ↦ f (x i))| ^ 2) ''
      {f : H | ‖f‖ = 1}) :=
  (bddAbove_error_sq_unitBall_of_continuous H hp x zHat).mono (Set.image_mono fun _ hf ↦ hf.le)

/-- The Bayesian quadrature estimator `y ↦ bqEstimator H p x y` as `C(ι → ℝ, ℝ)`. -/
noncomputable def bqContinuousEstimator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Measure X) (x : ι → X) : C(ι → ℝ, ℝ) where
  toFun := bqEstimator H p x
  continuous_toFun := by
    have hfun : bqEstimator H p x = fun y : ι → ℝ ↦ ∑ i : ι, bqWeights H p x i * y i := by
      ext y; rw [bqEstimator_eq_dotProduct_bqWeights, dotProduct]
    rw [hfun]; fun_prop

/-- Unfolding equation for `bqContinuousEstimator`. -/
theorem bqContinuousEstimator_def {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Measure X)
    (x : ι → X) : (bqContinuousEstimator H p x : (ι → ℝ) → ℝ) = bqEstimator H p x := by rfl

/-- Pointwise evaluation of `bqContinuousEstimator`. -/
@[simp]
theorem bqContinuousEstimator_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Measure X) (x : ι → X) (y : ι → ℝ) :
    bqContinuousEstimator H p x y = bqEstimator H p x y := by rfl

/-- **Second minimax identity (infimum over continuous nonlinear estimators on the unit ball)**. -/
theorem bqVarianceSq_eq_iInf_continuousEstimator_sSup_unitBall {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) :
    bqVarianceSq H p x =
      ⨅ zHat : C(ι → ℝ, ℝ), sSup ((fun f : H ↦ |targetIntegral f p - zHat (fun i ↦ f (x i))| ^ 2) ''
        {f : H | ‖f‖ ≤ 1}) := by
  symm; rw [iInf]
  refine IsLeast.csInf_eq ⟨⟨bqContinuousEstimator H p x, ?_⟩, ?_⟩
  · simp_rw [bqContinuousEstimator_apply, bqEstimator_eq_weightedQuadrature]
    exact (bqVarianceSq_eq_sSup_unitBall_error_sq H hK hp).symm
  · rintro _ ⟨zHat, rfl⟩
    exact bqVarianceSq_le_sSup_unitBall_of_bddAbove H hK hp
      (bddAbove_error_sq_unitBall_of_continuous H hp x zHat)

/-- **Second minimax identity (infimum over continuous nonlinear estimators on the unit sphere)**.
-/
theorem bqVarianceSq_eq_iInf_continuousEstimator_sSup_unitSphere [Nontrivial H] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) :
    bqVarianceSq H p x =
      ⨅ zHat : C(ι → ℝ, ℝ), sSup ((fun f : H ↦ |targetIntegral f p - zHat (fun i ↦ f (x i))| ^ 2) ''
        {f : H | ‖f‖ = 1}) := by
  symm; rw [iInf]
  refine IsLeast.csInf_eq ⟨⟨bqContinuousEstimator H p x, ?_⟩, ?_⟩
  · simp_rw [bqContinuousEstimator_apply, bqEstimator_eq_weightedQuadrature]
    exact (bqVarianceSq_eq_sSup_unitSphere_error_sq H hK hp).symm
  · rintro _ ⟨zHat, rfl⟩
    exact bqVarianceSq_le_sSup_unitSphere_of_bddAbove H hK hp
      (bddAbove_error_sq_unitSphere_of_continuous H hp x zHat)

end MinimaxOptimality

/-! ### 2. Dominance over uniform kernel herding and Section 6.2 empirical error bounds -/

section HerdingDominanceAndEmpiricalBounds

variable (H : Type*) {X : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- **Dominance of Bayesian quadrature over uniform kernel herding (squared error, Eq. 33)**. -/
theorem bqVarianceSq_le_herdingErrorSq {N : ℕ} {p : Measure X} {x : Fin N → X}
    (hK : IsUnit (kernelGramMatrix H x)) (hp : Integrable (featureVec H) p) :
    bqVarianceSq H p x ≤ herdingErrorSq H p x := by
  rw [herdingErrorSq_eq_weightedMMDSq]; exact bqVarianceSq_le_weightedMMDSq H hK hp _

/-- **Dominance of Bayesian quadrature over uniform kernel herding (unsquared error)**. -/
theorem bqVariance_le_herdingError {N : ℕ} {p : Measure X} {x : Fin N → X}
    (hK : IsUnit (kernelGramMatrix H x)) (hp : Integrable (featureVec H) p) :
    bqVariance H p x ≤ herdingError H p x := by
  rw [bqVariance_def, herdingError_def,
    ← Real.sqrt_sq (norm_nonneg (meanElement H p - herdingMeanElement H x)), ← herdingErrorSq_def]
  exact Real.sqrt_le_sqrt (bqVarianceSq_le_herdingErrorSq H hK hp)

/-- Exact gap between uniform kernel herding squared error and BQ posterior variance. -/
theorem herdingErrorSq_sub_bqVarianceSq_eq {N : ℕ} {p : Measure X} {x : Fin N → X}
    (hK : IsUnit (kernelGramMatrix H x)) (hp : Integrable (featureVec H) p) :
    herdingErrorSq H p x - bqVarianceSq H p x =
      ‖bqMeanElement H p x - herdingMeanElement H x‖ ^ 2 := by
  rw [herdingErrorSq_eq_weightedMMDSq,
    weightedMMDSq_eq_bqVarianceSq_add_norm_sq H hK hp (fun _ : Fin N ↦ (N : ℝ)⁻¹),
    herdingMeanElement_def, add_sub_cancel_left]

/-- **Deterministic RKHS empirical error bound (Section 6.2)**:
`|targetIntegral f p - bqEstimator H p x (fun i ↦ f (x i))| ≤ ‖f‖ * bqVariance H p x`. -/
theorem abs_targetIntegral_sub_bqEstimator_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) (f : H) :
    |targetIntegral f p - bqEstimator H p x (fun i ↦ f (x i))| ≤ ‖f‖ * bqVariance H p x := by
  rw [targetIntegral_eq_inner_meanElement H hp f,
    bqEstimator_eval_eq_inner_bqMeanElement H p x f, ← inner_sub_right,
    bqVariance_eq_norm_meanElement_sub_bqMeanElement H hK hp]
  exact abs_real_inner_le_norm f (meanElement H p - bqMeanElement H p x)

/-- **Unit-ball empirical error bound (Section 6.2)**: for `‖f‖ ≤ 1`,
`|targetIntegral f p - bqEstimator H p x (fun i ↦ f (x i))| ≤ bqVariance H p x`. -/
theorem abs_targetIntegral_sub_bqEstimator_le_of_norm_le_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : Measure X} {x : ι → X} (hK : IsUnit (kernelGramMatrix H x))
    (hp : Integrable (featureVec H) p) {f : H} (hf : ‖f‖ ≤ 1) :
    |targetIntegral f p - bqEstimator H p x (fun i ↦ f (x i))| ≤ bqVariance H p x :=
  (abs_targetIntegral_sub_bqEstimator_le H hK hp f).trans
    (by rw [bqVariance_def]; exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hf)

omit [MeasurableSpace X] in
/-- Squared RKHS norm of a finite kernel expansion `∑ i, α i • featureVec H (c i)` (Eq. 39). -/
theorem norm_sum_smul_featureVec_sq {κ : Type*} [Fintype κ] (α : κ → ℝ) (c : κ → X) :
    ‖∑ i : κ, α i • featureVec H (c i)‖ ^ 2 =
      ∑ i : κ, ∑ j : κ, α i * α j * scalarKernel H (c i) (c j) := by
  simpa [weightedMeanElement_def] using norm_weightedMeanElement_sq H α c

omit [MeasurableSpace X] in
/-- Pointwise evaluation of a finite kernel expansion `∑ i, α i • featureVec H (c i)`. -/
theorem sum_smul_featureVec_apply {κ : Type*} [Fintype κ] (α : κ → ℝ) (c : κ → X) (u : X) :
    (∑ i : κ, α i • featureVec H (c i)) u = ∑ i : κ, α i * scalarKernel H u (c i) := by
  rw [← inner_featureVec_right H _ u, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_featureVec_featureVec, scalarKernel_comm]

/-- **Section 6.2 empirical integration error bound on finite RKHS expansions (Eqs. 38–39)**. -/
theorem abs_targetIntegral_sub_bqEstimator_sum_smul_featureVec_le {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] {p : Measure X} {x : ι → X}
    (hK : IsUnit (kernelGramMatrix H x)) (hp : Integrable (featureVec H) p)
    (α : κ → ℝ) (c : κ → X)
    (hnorm : (∑ i : κ, ∑ j : κ, α i * α j * scalarKernel H (c i) (c j)) ≤ 1) :
    let f : H := ∑ i : κ, α i • featureVec H (c i)
    |targetIntegral f p - bqEstimator H p x (fun j ↦ f (x j))| ≤ bqVariance H p x := by
  intro f
  have hsq : ‖f‖ ^ 2 ≤ 1 := by rw [norm_sum_smul_featureVec_sq]; exact hnorm
  exact abs_targetIntegral_sub_bqEstimator_le_of_norm_le_one H hK hp (by nlinarith [norm_nonneg f])

end HerdingDominanceAndEmpiricalBounds

/-! ### 3. Section 3.1.1 non-normalized & negative weights and Bayesian shrinkage -/

section ShrinkageExample

private theorem inner_single_fin3 (i j : Fin 3) :
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single i j

private noncomputable def shrinkageFeatureVec : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![EuclideanSpace.single 0 (1 : ℝ),
    (3 / 5 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) + (4 / 5 : ℝ) • EuclideanSpace.single 1 (1 : ℝ),
    (4 / 5 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) + (3 / 5 : ℝ) • EuclideanSpace.single 2 (1 : ℝ)]

/-- Positive-semidefinite Gram kernel on `Fin 3` generated by the three unit vectors
`e_0`, `(3/5)e_0 + (4/5)e_1`, and `(4/5)e_1 + (3/5)e_2`. -/
noncomputable def shrinkageKernel (u v : Fin 3) : ℝ := Matrix.gram ℝ shrinkageFeatureVec u v

private lemma shrinkageKernel_def (u v : Fin 3) :
    shrinkageKernel u v = Matrix.gram ℝ shrinkageFeatureVec u v := by rfl

/-- `shrinkageKernel` is positive semidefinite via `Matrix.posSemidef_gram`. -/
theorem posSemidef_shrinkageKernel : Matrix.PosSemidef shrinkageKernel := by
  change Matrix.PosSemidef (Matrix.gram ℝ shrinkageFeatureVec)
  exact Matrix.posSemidef_gram ℝ shrinkageFeatureVec

/-- Canonical Kolmogorov RKHS on `Fin 3` associated with `shrinkageKernel`. -/
noncomputable abbrev ShrinkageRKHS :=
  @Matrix.PosSemidef.KolmogorovSpace ℝ _ (Fin 3) shrinkageKernel posSemidef_shrinkageKernel

private lemma fact_posSemidef_shrinkageKernel :
    Fact (TauCeti.positiveDefiniteKernelOperator shrinkageKernel).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator posSemidef_shrinkageKernel⟩

private lemma scalarKernel_shrinkageRKHS_eq (u v : Fin 3) :
    scalarKernel ShrinkageRKHS u v = shrinkageKernel u v := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator shrinkageKernel).PosSemidef :=
    fact_posSemidef_shrinkageKernel
  rw [scalarKernel_def, RKHS.OfKernel.kernel_ofKernel]; simp

private lemma shrinkageKernel_eval (u v : Fin 3) :
    shrinkageKernel u v =
      ![![(1 : ℝ), 3 / 5, 0], ![3 / 5, 1, 16 / 25], ![0, 16 / 25, 1]] u v := by
  fin_cases u <;> fin_cases v <;>
    (rw [shrinkageKernel_def, Matrix.gram_apply]; simp only [shrinkageFeatureVec]; dsimp
     simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
       inner_single_fin3]
     norm_num)

/-- Scalar kernel of `ShrinkageRKHS` has constant unit diagonal `k(u, u) = 1`. -/
theorem scalarKernel_shrinkageRKHS_self (u : Fin 3) : scalarKernel ShrinkageRKHS u u = 1 := by
  rw [scalarKernel_shrinkageRKHS_eq, shrinkageKernel_eval]; fin_cases u <;> norm_num

/-- Every entry of `scalarKernel ShrinkageRKHS` is nonnegative. -/
theorem scalarKernel_shrinkageRKHS_nonneg (u v : Fin 3) : 0 ≤ scalarKernel ShrinkageRKHS u v := by
  rw [scalarKernel_shrinkageRKHS_eq, shrinkageKernel_eval]; fin_cases u <;> fin_cases v <;> norm_num

/-- Two-point sample design `x = ![0, 1] : Fin 2 → Fin 3` for the Bayesian shrinkage witness. -/
def shrinkageSamples : Fin 2 → Fin 3 := ![0, 1]

/-- Unfolding equation for `shrinkageSamples`. -/
theorem shrinkageSamples_def : shrinkageSamples = ![0, 1] := by rfl

/-- Target probability measure `p = Measure.dirac 2` on `Fin 3` for the shrinkage witness. -/
noncomputable def shrinkageMeasure : Measure (Fin 3) := Measure.dirac (2 : Fin 3)

/-- Unfolding equation for `shrinkageMeasure`. -/
theorem shrinkageMeasure_def : shrinkageMeasure = Measure.dirac (2 : Fin 3) := by rfl

/-- `shrinkageMeasure` is a probability measure on `Fin 3`. -/
instance instIsProbabilityMeasureShrinkageMeasure : IsProbabilityMeasure shrinkageMeasure :=
  Measure.dirac.isProbabilityMeasure

private lemma det_kernelGramMatrix_shrinkageSamples :
    (kernelGramMatrix ShrinkageRKHS shrinkageSamples).det = 16 / 25 := by
  rw [Matrix.det_fin_two]
  simp only [kernelGramMatrix_apply, shrinkageSamples, Matrix.cons_val_zero, Matrix.cons_val_one,
    scalarKernel_shrinkageRKHS_eq, shrinkageKernel_eval]
  norm_num

/-- Sample Gram matrix `kernelGramMatrix ShrinkageRKHS shrinkageSamples` is positive definite. -/
theorem posDef_kernelGramMatrix_shrinkageSamples :
    (kernelGramMatrix ShrinkageRKHS shrinkageSamples).PosDef := by
  refine (posSemidef_kernelGramMatrix ShrinkageRKHS shrinkageSamples).posDef_iff_det_ne_zero.mpr ?_
  rw [det_kernelGramMatrix_shrinkageSamples]; norm_num

/-- Bayesian quadrature weights on `shrinkageSamples` for `shrinkageMeasure` equal `![-3 / 5, 1]`.
-/
theorem bqWeights_shrinkageSamples :
    bqWeights ShrinkageRKHS shrinkageMeasure shrinkageSamples = ![-3 / 5, 1] := by
  let K := kernelGramMatrix ShrinkageRKHS shrinkageSamples
  have hdet : IsUnit K.det := by
    rw [isUnit_iff_ne_zero, det_kernelGramMatrix_shrinkageSamples]; norm_num
  have hKw : K *ᵥ (![-3 / 5, 1] : Fin 2 → ℝ) =
      kernelExpectationVec ShrinkageRKHS shrinkageMeasure shrinkageSamples := by
    ext i; fin_cases i <;>
      simp only [K, kernelGramMatrix_apply, kernelExpectationVec_apply, shrinkageMeasure,
        shrinkageSamples, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, scalarKernel_shrinkageRKHS_eq, shrinkageKernel_eval,
        integral_dirac] <;>
      norm_num
  rw [bqWeights_def, ← hKw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul K hdet, Matrix.one_mulVec]

private lemma bqVarianceSq_shrinkageSamples :
    bqVarianceSq ShrinkageRKHS shrinkageMeasure shrinkageSamples = 9 / 25 := by
  rw [bqVarianceSq_def, ← bqWeights_def, bqWeights_shrinkageSamples]
  simp only [shrinkageMeasure, kernelExpectationVec_apply, shrinkageSamples, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, scalarKernel_shrinkageRKHS_eq,
    shrinkageKernel_eval, integral_dirac]
  norm_num

/-- **Section 3.1.1 witness for negative weights, weight shrinkage, and positive posterior
variance**. -/
theorem shrinkage_negative_weight_and_sum_lt_one :
    (∀ u : Fin 3, scalarKernel ShrinkageRKHS u u = 1) ∧
      (∀ u v : Fin 3, 0 ≤ scalarKernel ShrinkageRKHS u v) ∧
      IsProbabilityMeasure shrinkageMeasure ∧
      (kernelGramMatrix ShrinkageRKHS shrinkageSamples).PosDef ∧
      bqWeights ShrinkageRKHS shrinkageMeasure shrinkageSamples 0 = -3 / 5 ∧
      bqWeights ShrinkageRKHS shrinkageMeasure shrinkageSamples 0 < 0 ∧
      bqWeights ShrinkageRKHS shrinkageMeasure shrinkageSamples 1 = 1 ∧
      (∑ i : Fin 2, bqWeights ShrinkageRKHS shrinkageMeasure shrinkageSamples i) = 2 / 5 ∧
      0 < (∑ i : Fin 2, bqWeights ShrinkageRKHS shrinkageMeasure shrinkageSamples i) ∧
      (∑ i : Fin 2, bqWeights ShrinkageRKHS shrinkageMeasure shrinkageSamples i) < 1 ∧
      0 < bqVarianceSq ShrinkageRKHS shrinkageMeasure shrinkageSamples := by
  refine ⟨scalarKernel_shrinkageRKHS_self, scalarKernel_shrinkageRKHS_nonneg, inferInstance,
    posDef_kernelGramMatrix_shrinkageSamples, ?_⟩
  simp only [bqWeights_shrinkageSamples, bqVarianceSq_shrinkageSamples, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end ShrinkageExample

/-! ### 4. Non-vacuity witness for characteristic kernel separation -/

section CharacteristicWitness

private lemma stronglyMeasurable_kerFun_finTwo :
    StronglyMeasurable fun x : Fin 2 ↦ RKHS.kerFun FinTwoRKHS x 1 := by
  rw [show (fun x : Fin 2 ↦ RKHS.kerFun FinTwoRKHS x 1) =
      Set.piecewise {0} (fun _ ↦ RKHS.kerFun FinTwoRKHS 0 1)
        (fun _ ↦ RKHS.kerFun FinTwoRKHS 1 1) from by ext x; fin_cases x <;> simp]
  exact stronglyMeasurable_const.piecewise (measurableSet_singleton 0) stronglyMeasurable_const

/-- The Kronecker-delta kernel `scalarKernel FinTwoRKHS` on `Fin 2` is characteristic. -/
theorem isCharacteristicKernel_finTwoRKHS :
    MeasureTheory.SignedMeasure.IsCharacteristicKernel (scalarKernel FinTwoRKHS) := by
  have hker : ∀ x y : Fin 2, RKHS.kernel FinTwoRKHS x y 1 = scalarKernel FinTwoRKHS x y :=
    fun x y ↦ (scalarKernel_def FinTwoRKHS x y).symm
  have hbdd : ∀ x y : Fin 2, |scalarKernel FinTwoRKHS x y| ≤ (1 : ℝ) := fun x y ↦ by
    rw [scalarKernel_finTwoRKHS]; split_ifs <;> norm_num
  rw [MeasureTheory.SignedMeasure.isCharacteristicKernel_def]
  intro s _ hne
  rw [MeasureTheory.SignedMeasure.kernelQuadForm_eq_norm_rkhsMeanEmbed_sq
    hker stronglyMeasurable_kerFun_finTwo hbdd s]
  refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun hs ↦ hne ?_)
  set j := s.toJordanDecomposition
  have hsingle (i : Fin 2) : j.posPart {i} = j.negPart {i} := by
    have hinner : ⟪RKHS.kerFun FinTwoRKHS i 1,
        MeasureTheory.SignedMeasure.rkhsMeanEmbed FinTwoRKHS s⟫_ℝ = 0 := by
          rw [hs, inner_zero_right]
    rw [MeasureTheory.SignedMeasure.rkhsMeanEmbed_def, inner_sub_right] at hinner
    have hμ (μ : Measure (Fin 2)) [IsFiniteMeasure μ] :
        ⟪RKHS.kerFun FinTwoRKHS i 1, ∫ x, RKHS.kerFun FinTwoRKHS x 1 ∂μ⟫_ℝ = (μ {i}).toReal := by
      rw [integral_fintype Integrable.of_finite, inner_sum]
      fin_cases i <;>
        simp [real_inner_smul_right, ← featureVec_def, featureVec_apply,
          scalarKernel_finTwoRKHS, Measure.real]
    rw [hμ j.posPart, hμ j.negPart, sub_eq_zero] at hinner
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hinner
  have hj_eq : j.posPart = j.negPart := Measure.ext_iff_singleton.mpr hsingle
  rw [← s.toSignedMeasure_toJordanDecomposition]
  change j.posPart.toSignedMeasure - j.negPart.toSignedMeasure = 0
  rw [sub_eq_zero]; ext A hA; simp [Measure.toSignedMeasure_apply_measurable hA, hj_eq]

/-- Non-vacuity witness for `mmd_eq_zero_iff_eq_of_isCharacteristicKernel` on `FinTwoRKHS`. -/
theorem mmd_finTwoRKHS_eq_zero_iff (P Q : ProbabilityMeasure (Fin 2)) :
    RKHS.mmd FinTwoRKHS (P : Measure (Fin 2)) (Q : Measure (Fin 2)) = 0 ↔ P = Q :=
  mmd_eq_zero_iff_eq_of_isCharacteristicKernel FinTwoRKHS isCharacteristicKernel_finTwoRKHS
    (measurable_of_finite _) stronglyMeasurable_kerFun_finTwo (C := 1)
    (fun x y ↦ by rw [scalarKernel_finTwoRKHS]; split_ifs <;> norm_num) P Q

/-- Strict positivity and strict separation between Bayesian quadrature posterior variance
(`1 / 9`) and uniform kernel herding squared error (`2 / 9`) on `FinTwoRKHS` under
`counterexampleMeasure` at `x = ![1]`. -/
theorem bqVarianceSq_lt_herdingErrorSq_finTwo :
    0 < bqVarianceSq FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2) ∧
      bqVarianceSq FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2) <
        herdingErrorSq FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2) := by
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
  have hK : kernelGramMatrix FinTwoRKHS (![1] : Fin 1 → Fin 2) = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [scalarKernel_finTwoRKHS]
  have hKinv : (kernelGramMatrix FinTwoRKHS (![1] : Fin 1 → Fin 2))⁻¹ = 1 := by
    rw [hK]
    exact Matrix.inv_eq_right_inv (mul_one 1)
  have hbq : bqVarianceSq FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2) = 1 / 9 := by
    rw [bqVarianceSq_def, hdouble, hKinv, Matrix.one_mulVec]
    simp only [dotProduct, Fin.sum_univ_one, kernelExpectationVec_apply, Matrix.cons_val_zero,
      integral_scalarKernel_counterexampleMeasure]
    norm_num
  have hherd : herdingErrorSq FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2) = 2 / 9 := by
    rw [herdingErrorSq_eq_kernel_expansion FinTwoRKHS integrable_featureVec_counterexampleMeasure,
      hdouble]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    rw [integral_scalarKernel_counterexampleMeasure, scalarKernel_finTwoRKHS]
    norm_num
  rw [hbq, hherd]
  norm_num

end CharacteristicWitness

end Papers.arxiv_1204_1664

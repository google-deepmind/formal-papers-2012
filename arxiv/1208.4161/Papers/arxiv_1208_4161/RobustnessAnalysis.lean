module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojing Shen, Pramod K. Varshney, Yunmin
   Zhu, "Robust Distributed Maximum Likelihood Estimation with Dependent Quantized Data",
   arXiv:1208.4161 (v1), https://arxiv.org/abs/1208.4161v1. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1208_4161.QuantizedModel
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky

/-!
# Robustness Analysis of Equal-Weight Multi-Quantizer Maximum Likelihood Estimation

This module formalizes Remark 1 of Shen, Varshney, and Zhu (`arXiv:1208.4161v1`),
analyzing the outlier resistance of the asymptotic covariance matrix
$\mathcal{I}^{-1}(\theta^*; I^{(1)}(y), \dots, I^{(J)}(y)) = \left(\sum_{j=1}^J \omega_j
\mathcal{I}(\theta^*; I^{(j)}(y))\right)^{-1}$ of the multi-quantizer maximum likelihood estimator.

## Main declarations

- `Papers.arxiv_1208_4161.equalWeight`, `Papers.arxiv_1208_4161.equalWeightFisher`,
  `Papers.arxiv_1208_4161.equalWeightFisherWithout`: uniform weight profile $\omega_j = 1/J$,
  the equal-weight average Fisher information matrix $\frac{1}{J}\sum_{j=1}^J \mathcal{I}_j$, and
  the leave-one-out average $\frac{1}{J-1}\sum_{j \neq j_0} \mathcal{I}_j$ excluding an outlier
  quantizer $j_0$.
- `Papers.arxiv_1208_4161.fisherInfo_le_of_inv_le`,
  `Papers.arxiv_1208_4161.equalWeightFisher_inv_le_single`,
  `Papers.arxiv_1208_4161.equalWeightFisher_inv_le_withoutOutlier`,
  `Papers.arxiv_1208_4161.equalWeightFisher_inv_le_of_outlier`,
  `Papers.arxiv_1208_4161.equalWeightFisher_inv_sandwich`: Loewner order monotonicity and
  outlier-resistance bounds showing that $(\frac{1}{J}\sum_{j=1}^J \mathcal{I}_j)^{-1} \preceq
  \frac{J}{J-1}(\frac{1}{J-1}\sum_{j \neq j_0} \mathcal{I}_j)^{-1}$ independently of how large
  the outlier asymptotic covariance $\mathcal{I}_{j_0}^{-1}$ becomes.
- `Papers.arxiv_1208_4161.tendsto_equalWeightFisher_inv_of_outlier_tendsto_zero`: topological
  convergence of the equal-weight asymptotic covariance matrix to
  $\frac{J}{J-1}(\frac{1}{J-1}\sum_{j \neq j_0} \mathcal{I}_j)^{-1}$ as $\mathcal{I}_{j_0} \to 0$.
- `Papers.arxiv_1208_4161.equalWeightFisher_inv_le_arithmeticMean`: harmonic-arithmetic Loewner
  comparison showing that the inverse-of-mean Fisher covariance is bounded above by the arithmetic
  mean $\frac{1}{J}\sum_{j=1}^J \mathcal{I}_j^{-1}$ of single-quantizer asymptotic covariances.
- `Papers.arxiv_1208_4161.threeQuantizerFisherMatrix`,
  `Papers.arxiv_1208_4161.threeQuantizer_robustVariance_eq`,
  `Papers.arxiv_1208_4161.threeQuantizer_withoutOutlierVariance_eq`: exact rational and numerical
  verification of the 3-quantizer outlier example in Remark 1 ($1000/2101 \approx 0.4760$ versus
  $20/63 \approx 0.3175$ and outlier variance $1000/3$).

## Source correspondence

- `Auto_single_MLE.tex` (`arXiv:1208.4161v1`):
  - `\label{rmk_02}` (lines 1199–1247): `equalWeight`, `equalWeightFisher`,
    `equalWeightFisherWithout`, `equalWeightFisher_posDef`, `equalWeightFisherWithout_posDef`,
    `fisherInfo_le_of_inv_le`, `weightedFisherMatrix_inv_le_of_le`,
    `weightedFisherMatrix_inv_le_single`, `equalWeightFisher_inv_le_single`,
    `equalWeightFisher_eq_outlier_add_without`, `equalWeightFisher_inv_le_withoutOutlier`,
    `equalWeightFisher_inv_le_of_outlier`, `equalWeightFisher_inv_sandwich`,
    `tendsto_equalWeightFisher_inv_of_outlier_tendsto_zero`,
    `equalWeightFisher_inv_le_arithmeticMean`, `arithmeticMeanVariance_ge_inv_smul_single`,
    `threeQuantizerSingleVar`, `threeQuantizerFisherScalar`, `threeQuantizerFisherMatrix`,
    `threeQuantizer_robustVariance_eq`, `threeQuantizer_withoutOutlierVariance_eq`,
    `threeQuantizer_numerical_bounds`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology
open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_1208_4161

/-! ### 1. Equal-Weight and Leave-One-Out Average Fisher Information Matrices -/

/-- Uniform weight profile $\omega_j = 1/J$ across $J$ quantizer groups. -/
noncomputable def equalWeight (J : ℕ) : Fin J → ℝ :=
  fun _ ↦ (J : ℝ)⁻¹

/-- Definitional unfolding of `equalWeight`. -/
theorem equalWeight_def (J : ℕ) :
    equalWeight J = fun _ ↦ (J : ℝ)⁻¹ := by
  unfold equalWeight; rfl

/-- Coordinate evaluation of `equalWeight`. -/
@[simp, grind =]
theorem equalWeight_apply (J : ℕ) (j : Fin J) :
    equalWeight J j = (J : ℝ)⁻¹ := by
  unfold equalWeight; rfl

/-- Equal-weight average Fisher information matrix
$\overline{\mathcal{I}} = \frac{1}{J} \sum_{j=1}^J \mathcal{I}_j$. -/
noncomputable def equalWeightFisher {d J : ℕ}
    (I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  weightedFisherMatrix (equalWeight J) I_mat

/-- Definitional unfolding of `equalWeightFisher`. -/
theorem equalWeightFisher_def {d J : ℕ}
    (I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ) :
    equalWeightFisher I_mat = weightedFisherMatrix (equalWeight J) I_mat := by
  unfold equalWeightFisher; rfl

/-- Entrywise evaluation of `equalWeightFisher`. -/
@[simp, grind =]
theorem equalWeightFisher_apply {d J : ℕ}
    (I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    equalWeightFisher I_mat a b = ∑ j : Fin J, (J : ℝ)⁻¹ * I_mat j a b := by
  simp [equalWeightFisher_def, weightedFisherMatrix_apply, equalWeight_apply]

/-- Scalar-multiple form $\frac{1}{J} \sum_{j=1}^J \mathcal{I}_j$ of `equalWeightFisher`. -/
theorem equalWeightFisher_eq_inv_smul_sum {d J : ℕ}
    (I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ) :
    equalWeightFisher I_mat = (J : ℝ)⁻¹ • ∑ j : Fin J, I_mat j := by
  rw [equalWeightFisher_def, weightedFisherMatrix_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [equalWeight_apply]

/-- Leave-one-out average Fisher information matrix
$\overline{\mathcal{I}}_{-j_0} = \frac{1}{J-1} \sum_{j \neq j_0} \mathcal{I}_j$ obtained by
omitting quantizer $j_0$. -/
noncomputable def equalWeightFisherWithout {d J : ℕ}
    (I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ) (j₀ : Fin J) : Matrix (Fin d) (Fin d) ℝ :=
  ((J : ℝ) - 1)⁻¹ • ∑ j ∈ Finset.univ.erase j₀, I_mat j

/-- Definitional unfolding of `equalWeightFisherWithout`. -/
theorem equalWeightFisherWithout_def {d J : ℕ}
    (I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ) (j₀ : Fin J) :
    equalWeightFisherWithout I_mat j₀ =
      ((J : ℝ) - 1)⁻¹ • ∑ j ∈ Finset.univ.erase j₀, I_mat j := by
  unfold equalWeightFisherWithout; rfl

/-- Entrywise evaluation of `equalWeightFisherWithout`. -/
@[simp, grind =]
theorem equalWeightFisherWithout_apply {d J : ℕ}
    (I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ) (j₀ : Fin J) (a b : Fin d) :
    equalWeightFisherWithout I_mat j₀ a b =
      ((J : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase j₀, I_mat j a b := by
  simp [equalWeightFisherWithout_def, Matrix.sum_apply]

/-- Positive definiteness of the equal-weight average Fisher information matrix when $J > 0$,
all matrices are positive semidefinite, and at least one is positive definite. -/
theorem equalWeightFisher_posDef {d J : ℕ} (hJ : 0 < J)
    {I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ}
    (hI_psd : ∀ j : Fin J, (I_mat j).PosSemidef)
    {j₀ : Fin J} (hI_pd : (I_mat j₀).PosDef) :
    (equalWeightFisher I_mat).PosDef := by
  rw [equalWeightFisher_def]
  refine weightedFisherMatrix_posDef (fun _ ↦ by rw [equalWeight_apply]; positivity) hI_psd
    ?_ hI_pd
  rw [equalWeight_apply]
  positivity

/-- Positive definiteness of the leave-one-out average Fisher information matrix when $J \ge 2$
and every non-omitted quantizer has positive definite Fisher information. -/
theorem equalWeightFisherWithout_posDef {d J : ℕ} (hJ : 2 ≤ J)
    {I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ} {j₀ : Fin J}
    (hI_pd : ∀ j : Fin J, j ≠ j₀ → (I_mat j).PosDef) :
    (equalWeightFisherWithout I_mat j₀).PosDef := by
  rw [equalWeightFisherWithout_def]
  have hne : (Finset.univ.erase j₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hsum : (∑ j ∈ Finset.univ.erase j₀, I_mat j).PosDef :=
    Matrix.PosDef.finset_sum hne fun j hj ↦ hI_pd j (Finset.ne_of_mem_erase hj)
  have hJ1 : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hJ
    linarith
  exact hsum.smul (inv_pos.mpr hJ1)

/-! ### 2. Loewner Order Monotonicity and Outlier Resistance Bounds -/

private lemma inv_real_smul_matrix {d : ℕ} (c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hc : c = 0
  · simp [hc]
  · let _ : Invertible c := invertibleOfNonzero hc
    by_cases hdet : IsUnit M.det
    · rw [Matrix.inv_smul M c hdet, invOf_eq_inv]
    · have hcdet : ¬ IsUnit (c • M).det := by
        rw [Matrix.det_smul, IsUnit.mul_iff]
        exact fun h ↦ hdet h.2
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hcdet, smul_zero]

/-- If positive definite Fisher matrices satisfy $\mathcal{I}_2^{-1} \preceq \mathcal{I}_1^{-1}$
(i.e., quantizer $1$ has larger asymptotic covariance than quantizer $2$), then
$\mathcal{I}_1 \preceq \mathcal{I}_2$. -/
theorem fisherInfo_le_of_inv_le {d : ℕ} {I₁ I₂ : Matrix (Fin d) (Fin d) ℝ}
    (hI₁ : I₁.PosDef) (hI₂ : I₂.PosDef) (hvar : I₂⁻¹ ≤ I₁⁻¹) :
    I₁ ≤ I₂ := by
  let _ : Invertible I₁ := hI₁.isUnit.invertible
  let _ : Invertible I₂ := hI₂.isUnit.invertible
  have hinv := hI₂.inv.inv_le_inv hvar
  rwa [Matrix.inv_inv_of_invertible, Matrix.inv_inv_of_invertible] at hinv

/-- Any positive definite Loewner lower bound $B \preceq \sum_{j=1}^J \omega_j \mathcal{I}_j$
yields the asymptotic covariance upper bound
$\left(\sum_{j=1}^J \omega_j \mathcal{I}_j\right)^{-1} \preceq B^{-1}$. -/
theorem weightedFisherMatrix_inv_le_of_le {d J : ℕ} {ω : Fin J → ℝ}
    {I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) (hB_le : B ≤ weightedFisherMatrix ω I_mat) :
    (weightedFisherMatrix ω I_mat)⁻¹ ≤ B⁻¹ :=
  hB.inv_le_inv hB_le

/-- Retaining a single non-outlier quantizer $j$ with positive weight $\omega_j > 0$ bounds the
combined asymptotic covariance by $\omega_j^{-1} \mathcal{I}_j^{-1}$ independently of all other
quantizers. -/
theorem weightedFisherMatrix_inv_le_single {d J : ℕ} {ω : Fin J → ℝ}
    {I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ}
    (hω_nonneg : ∀ j : Fin J, 0 ≤ ω j)
    (hI_psd : ∀ j : Fin J, (I_mat j).PosSemidef)
    {j : Fin J} (hω_pos : 0 < ω j) (hI_pd : (I_mat j).PosDef) :
    (weightedFisherMatrix ω I_mat)⁻¹ ≤ (ω j)⁻¹ • (I_mat j)⁻¹ := by
  have hrem_psd : (∑ k ∈ Finset.univ.erase j, ω k • I_mat k).PosSemidef := by
    refine Finset.sum_induction _ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.PosSemidef)
      (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun k _ ↦ ?_
    exact (hI_psd k).smul (hω_nonneg k)
  have hle : ω j • I_mat j ≤ weightedFisherMatrix ω I_mat := by
    rw [Matrix.le_iff, weightedFisherMatrix_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_left]
    exact hrem_psd
  have hinv := weightedFisherMatrix_inv_le_of_le (hI_pd.smul hω_pos) hle
  rwa [inv_real_smul_matrix] at hinv

/-- Under equal weights, the combined asymptotic covariance is bounded above by
$J \cdot \mathcal{I}_j^{-1}$ for every non-outlier quantizer $j$. -/
theorem equalWeightFisher_inv_le_single {d J : ℕ} (hJ : 0 < J)
    {I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ}
    (hI_psd : ∀ k : Fin J, (I_mat k).PosSemidef)
    {j : Fin J} (hI_pd : (I_mat j).PosDef) :
    (equalWeightFisher I_mat)⁻¹ ≤ (J : ℝ) • (I_mat j)⁻¹ := by
  rw [equalWeightFisher_def]
  have h := weightedFisherMatrix_inv_le_single (ω := equalWeight J)
    (fun _ ↦ by rw [equalWeight_apply]; positivity) hI_psd
    (j := j) (by rw [equalWeight_apply]; positivity) hI_pd
  rwa [equalWeight_apply, inv_inv] at h

/-- Convex decomposition of the equal-weight average Fisher information matrix into the outlier
term $\frac{1}{J}\mathcal{I}_{j_0}$ and the leave-one-out average
$\frac{J-1}{J}\overline{\mathcal{I}}_{-j_0}$. -/
theorem equalWeightFisher_eq_outlier_add_without {d J : ℕ} (hJ : 2 ≤ J)
    (I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ) (j₀ : Fin J) :
    equalWeightFisher I_mat =
      (J : ℝ)⁻¹ • I_mat j₀ + (((J : ℝ) - 1) / (J : ℝ)) • equalWeightFisherWithout I_mat j₀ := by
  have hJ1 : (J : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hJ
    linarith
  have hscalar : (((J : ℝ) - 1) / (J : ℝ)) * ((J : ℝ) - 1)⁻¹ = (J : ℝ)⁻¹ := by
    field_simp
  rw [equalWeightFisher_eq_inv_smul_sum, equalWeightFisherWithout_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), smul_add, smul_smul, hscalar]

/-- **Outlier resistance relative to leave-one-out mean**: for $J \ge 2$, even if quantizer $j_0$
is an arbitrarily bad outlier ($\mathcal{I}_{j_0} \succeq 0$ arbitrarily close to $0$), the
equal-weight asymptotic covariance satisfies
$\overline{\mathcal{I}}^{-1} \preceq \frac{J}{J-1} \overline{\mathcal{I}}_{-j_0}^{-1}$. -/
theorem equalWeightFisher_inv_le_withoutOutlier {d J : ℕ} (hJ : 2 ≤ J)
    {I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ} {j₀ : Fin J}
    (hI₀ : (I_mat j₀).PosSemidef)
    (hI_pd : ∀ j : Fin J, j ≠ j₀ → (I_mat j).PosDef) :
    (equalWeightFisher I_mat)⁻¹ ≤
      ((J : ℝ) / ((J : ℝ) - 1)) • (equalWeightFisherWithout I_mat j₀)⁻¹ := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hJ1_pos : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hJ
    linarith
  have hcoeff_pos : (0 : ℝ) < ((J : ℝ) - 1) / (J : ℝ) := div_pos hJ1_pos hJ_pos
  have hwithout_pd := equalWeightFisherWithout_posDef hJ hI_pd
  have hle : (((J : ℝ) - 1) / (J : ℝ)) • equalWeightFisherWithout I_mat j₀ ≤
      equalWeightFisher I_mat := by
    rw [Matrix.le_iff, equalWeightFisher_eq_outlier_add_without hJ I_mat j₀, add_sub_cancel_right]
    exact hI₀.smul (inv_nonneg.mpr hJ_pos.le)
  have hinv := (hwithout_pd.smul hcoeff_pos).inv_le_inv hle
  rwa [inv_real_smul_matrix, inv_div] at hinv

/-- **Uniform non-outlier lower-bound guarantee**: if every non-outlier quantizer $j \neq j_0$
satisfies $\mathcal{I}_{\min} \preceq \mathcal{I}_j$ with $\mathcal{I}_{\min} \succ 0$, then
$\overline{\mathcal{I}}^{-1} \preceq \frac{J}{J-1} \mathcal{I}_{\min}^{-1}$. -/
theorem equalWeightFisher_inv_le_of_outlier {d J : ℕ} (hJ : 2 ≤ J)
    {I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ} {j₀ : Fin J}
    {I_min : Matrix (Fin d) (Fin d) ℝ}
    (hI₀ : (I_mat j₀).PosSemidef)
    (hmin_pd : I_min.PosDef)
    (hmin_le : ∀ j : Fin J, j ≠ j₀ → I_min ≤ I_mat j) :
    (equalWeightFisher I_mat)⁻¹ ≤ ((J : ℝ) / ((J : ℝ) - 1)) • I_min⁻¹ := by
  have hJ1_pos : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hJ
    linarith
  have hJ1_ne : (J : ℝ) - 1 ≠ 0 := hJ1_pos.ne'
  have hwithout_ge : I_min ≤ equalWeightFisherWithout I_mat j₀ := by
    rw [equalWeightFisherWithout_def]
    have hcard : ((Finset.univ.erase j₀).card : ℝ) = (J : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    have hsum_ge : ((J : ℝ) - 1) • I_min ≤ ∑ j ∈ Finset.univ.erase j₀, I_mat j := by
      rw [← hcard, Nat.cast_smul_eq_nsmul, ← Finset.sum_const, Matrix.le_iff,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_induction _ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.PosSemidef)
        (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun j hj ↦ ?_
      exact Matrix.le_iff.mp (hmin_le j (Finset.ne_of_mem_erase hj))
    have hsmul := smul_le_smul_of_nonneg_left hsum_ge (inv_nonneg.mpr hJ1_pos.le)
    rwa [smul_smul, inv_mul_cancel₀ hJ1_ne, one_smul] at hsmul
  have hI_pd : ∀ j : Fin J, j ≠ j₀ → (I_mat j).PosDef := fun j hj ↦ by
    simpa only [add_sub_cancel] using hmin_pd.add_posSemidef (Matrix.le_iff.mp (hmin_le j hj))
  refine (equalWeightFisher_inv_le_withoutOutlier hJ hI₀ hI_pd).trans ?_
  exact smul_le_smul_of_nonneg_left (hmin_pd.inv_le_inv hwithout_ge) (by positivity)

/-- **Two-sided Loewner sandwich**: if the outlier Fisher information is small relative to the
non-outlier mean ($\mathcal{I}_{j_0} \preceq \varepsilon \overline{\mathcal{I}}_{-j_0}$ for
$\varepsilon \ge 0$), then $\overline{\mathcal{I}}^{-1}$ is tightly bracketed around
$\frac{J}{J-1} \overline{\mathcal{I}}_{-j_0}^{-1}$. -/
theorem equalWeightFisher_inv_sandwich {d J : ℕ} (hJ : 2 ≤ J)
    {I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ} {j₀ : Fin J}
    (hI₀ : (I_mat j₀).PosSemidef)
    (hI_pd : ∀ j : Fin J, j ≠ j₀ → (I_mat j).PosDef)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : I_mat j₀ ≤ ε • equalWeightFisherWithout I_mat j₀) :
    ((J : ℝ) / ((J : ℝ) - 1 + ε)) • (equalWeightFisherWithout I_mat j₀)⁻¹ ≤
      (equalWeightFisher I_mat)⁻¹ ∧
    (equalWeightFisher I_mat)⁻¹ ≤
      ((J : ℝ) / ((J : ℝ) - 1)) • (equalWeightFisherWithout I_mat j₀)⁻¹ := by
  refine ⟨?_, equalWeightFisher_inv_le_withoutOutlier hJ hI₀ hI_pd⟩
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hJ1_pos : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hJ
    linarith
  have hden_pos : (0 : ℝ) < (J : ℝ) - 1 + ε := by linarith
  have hsome : ∃ j : Fin J, (I_mat j).PosDef := by
    obtain ⟨j, hj⟩ : (Finset.univ.erase j₀).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_univ, Fintype.card_fin]
      omega
    exact ⟨j, hI_pd j (Finset.ne_of_mem_erase hj)⟩
  obtain ⟨j₁, hj₁⟩ := hsome
  have hfull_pd : (equalWeightFisher I_mat).PosDef := by
    refine equalWeightFisher_posDef (by omega) (fun j ↦ ?_) hj₁
    by_cases hj : j = j₀
    · exact hj ▸ hI₀
    · exact (hI_pd j hj).posSemidef
  have hub : equalWeightFisher I_mat ≤
      (((J : ℝ) - 1 + ε) / (J : ℝ)) • equalWeightFisherWithout I_mat j₀ := by
    rw [equalWeightFisher_eq_outlier_add_without hJ I_mat j₀]
    have h1 : (J : ℝ)⁻¹ • I_mat j₀ ≤ (J : ℝ)⁻¹ • (ε • equalWeightFisherWithout I_mat j₀) :=
      smul_le_smul_of_nonneg_left hsmall (inv_nonneg.mpr hJ_pos.le)
    have h2 : (J : ℝ)⁻¹ • (ε • equalWeightFisherWithout I_mat j₀) +
        (((J : ℝ) - 1) / (J : ℝ)) • equalWeightFisherWithout I_mat j₀ =
        (((J : ℝ) - 1 + ε) / (J : ℝ)) • equalWeightFisherWithout I_mat j₀ := by
      rw [smul_smul, ← add_smul]
      congr 1
      ring
    exact (add_le_add_left h1 _).trans_eq h2
  have hinv := hfull_pd.inv_le_inv hub
  rwa [inv_real_smul_matrix, inv_div] at hinv

/-- **Topological continuity as the outlier Fisher information vanishes**: holding the remaining
$J - 1$ positive definite Fisher matrices fixed while $\mathcal{I}_{j_0} \to 0$, the equal-weight
asymptotic covariance matrix converges to $\frac{J}{J-1} \overline{\mathcal{I}}_{-j_0}^{-1}$. -/
theorem tendsto_equalWeightFisher_inv_of_outlier_tendsto_zero {α : Type*} {l : Filter α}
    {d J : ℕ} (hJ : 2 ≤ J)
    (I_base : Fin J → Matrix (Fin d) (Fin d) ℝ) (j₀ : Fin J)
    (hI_pd : ∀ j : Fin J, j ≠ j₀ → (I_base j).PosDef)
    {I_out : α → Matrix (Fin d) (Fin d) ℝ}
    (hlim : Tendsto I_out l (𝓝 0)) :
    Tendsto (fun a ↦ (equalWeightFisher (Function.update I_base j₀ (I_out a)))⁻¹) l
      (𝓝 (((J : ℝ) / ((J : ℝ) - 1)) • (equalWeightFisherWithout I_base j₀)⁻¹)) := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hJ1_pos : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hJ
    linarith
  have hwithout_eq : ∀ a : α,
      equalWeightFisherWithout (Function.update I_base j₀ (I_out a)) j₀ =
        equalWeightFisherWithout I_base j₀ := by
    intro a
    rw [equalWeightFisherWithout_def, equalWeightFisherWithout_def]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hlim_fish :
      Tendsto (fun a ↦ equalWeightFisher (Function.update I_base j₀ (I_out a))) l
        (𝓝 ((((J : ℝ) - 1) / (J : ℝ)) • equalWeightFisherWithout I_base j₀)) := by
    have hfun : (fun a ↦ equalWeightFisher (Function.update I_base j₀ (I_out a))) =
        (fun a ↦ (J : ℝ)⁻¹ • I_out a +
          (((J : ℝ) - 1) / (J : ℝ)) • equalWeightFisherWithout I_base j₀) := by
      ext a
      rw [equalWeightFisher_eq_outlier_add_without hJ, Function.update_self, hwithout_eq]
    rw [hfun]
    simpa only [smul_zero, zero_add] using
      (hlim.const_smul (J : ℝ)⁻¹).add
        (tendsto_const_nhds (x := (((J : ℝ) - 1) / (J : ℝ)) • equalWeightFisherWithout I_base j₀))
  have hlim_pd : ((((J : ℝ) - 1) / (J : ℝ)) • equalWeightFisherWithout I_base j₀).PosDef :=
    (equalWeightFisherWithout_posDef hJ hI_pd).smul (div_pos hJ1_pos hJ_pos)
  have hinv_lim := hlim_pd.tendsto_inv hlim_fish
  rwa [inv_real_smul_matrix, inv_div] at hinv_lim

/-! ### 3. Contrast with Arithmetic Mean of Single-Quantizer Asymptotic Variances -/

/-- By Kiefer's matrix Cauchy–Schwarz subadditivity, the inverse of the equal-weight average
Fisher information matrix is bounded above in the Loewner order by the arithmetic mean
$\frac{1}{J}\sum_{j=1}^J \mathcal{I}_j^{-1}$ of the single-quantizer asymptotic covariances. -/
theorem equalWeightFisher_inv_le_arithmeticMean {d J : ℕ} (hJ : 0 < J)
    {I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ}
    (hI_pd : ∀ j : Fin J, (I_mat j).PosDef) :
    (equalWeightFisher I_mat)⁻¹ ≤ (J : ℝ)⁻¹ • ∑ j : Fin J, (I_mat j)⁻¹ := by
  have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hJ
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hJ_ne : (J : ℝ) ≠ 0 := hJ_pos.ne'
  have hk := Matrix.quadOverLin_univ_sum_le
    (fun _ : Fin J ↦ (J : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (Y := fun j : Fin J ↦ (J : ℝ)⁻¹ • I_mat j)
    (fun j ↦ (hI_pd j).smul (inv_pos.mpr hJ_pos))
  have hsumX : ∑ _ : Fin J, (J : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_inv_cancel₀ hJ_ne, one_smul]
  have hsumY : ∑ j : Fin J, (J : ℝ)⁻¹ • I_mat j = equalWeightFisher I_mat := by
    rw [equalWeightFisher_eq_inv_smul_sum, Finset.smul_sum]
  have hrhs :
      ∑ j : Fin J, Matrix.quadOverLin ((J : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
        ((J : ℝ)⁻¹ • I_mat j) =
      (J : ℝ)⁻¹ • ∑ j : Fin J, (I_mat j)⁻¹ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.quadOverLin_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial,
      inv_real_smul_matrix, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, smul_smul]
    congr 1
    field_simp
  rwa [hsumX, hsumY, Matrix.quadOverLin_one_left, hrhs] at hk

/-- In contrast to the inverse-of-mean Fisher covariance, the arithmetic mean
$\frac{1}{J}\sum_{j=1}^J \mathcal{I}_j^{-1}$ is bounded below by
$\frac{1}{J}\mathcal{I}_{j_0}^{-1}$, so a single outlier with huge covariance
$\mathcal{I}_{j_0}^{-1}$ inflates the arithmetic mean without bound. -/
theorem arithmeticMeanVariance_ge_inv_smul_single {d J : ℕ} (hJ : 0 < J)
    {I_mat : Fin J → Matrix (Fin d) (Fin d) ℝ}
    (hI_pd : ∀ j : Fin J, (I_mat j).PosDef) (j₀ : Fin J) :
    (J : ℝ)⁻¹ • (I_mat j₀)⁻¹ ≤ (J : ℝ)⁻¹ • ∑ j : Fin J, (I_mat j)⁻¹ := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hrem_psd : (∑ j ∈ Finset.univ.erase j₀, (I_mat j)⁻¹).PosSemidef :=
    Finset.sum_induction _ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.PosSemidef)
      (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun j _ ↦ (hI_pd j).inv.posSemidef
  have hsum_ge : (I_mat j₀)⁻¹ ≤ ∑ j : Fin J, (I_mat j)⁻¹ := by
    rw [Matrix.le_iff, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), add_sub_cancel_left]
    exact hrem_psd
  exact smul_le_smul_of_nonneg_left hsum_ge (inv_nonneg.mpr hJ_pos.le)

/-! ### 4. Concrete 3-Quantizer Numerical Example (Remark 1) -/

/-- Single-quantizer asymptotic variances $\frac{1}{3}\times 10^3$, $\frac{1}{3}$, and
$\frac{1}{3.3} = \frac{10}{33}$ in Remark 1. -/
noncomputable def threeQuantizerSingleVar : Fin 3 → ℝ :=
  ![1000 / 3, 1 / 3, 10 / 33]

/-- Definitional unfolding of `threeQuantizerSingleVar`. -/
theorem threeQuantizerSingleVar_def :
    threeQuantizerSingleVar = ![1000 / 3, 1 / 3, 10 / 33] := by
  unfold threeQuantizerSingleVar; rfl

/-- Single-quantizer Fisher informations $3 \times 10^{-3} = \frac{3}{1000}$, $3$, and
$3.3 = \frac{33}{10}$ corresponding to `threeQuantizerSingleVar`. -/
noncomputable def threeQuantizerFisherScalar : Fin 3 → ℝ :=
  ![3 / 1000, 3, 33 / 10]

/-- Definitional unfolding of `threeQuantizerFisherScalar`. -/
theorem threeQuantizerFisherScalar_def :
    threeQuantizerFisherScalar = ![3 / 1000, 3, 33 / 10] := by
  unfold threeQuantizerFisherScalar; rfl

/-- Each scalar Fisher information in the 3-quantizer example is the reciprocal of its
asymptotic variance. -/
theorem threeQuantizerFisherScalar_eq_inv (j : Fin 3) :
    threeQuantizerFisherScalar j = (threeQuantizerSingleVar j)⁻¹ := by
  fin_cases j <;> norm_num [threeQuantizerFisherScalar_def, threeQuantizerSingleVar_def]

/-- $1 \times 1$ Fisher information matrices for the 3-quantizer numerical example in Remark 1. -/
noncomputable def threeQuantizerFisherMatrix : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ :=
  fun j ↦ Matrix.of fun _ _ ↦ threeQuantizerFisherScalar j

/-- Definitional unfolding of `threeQuantizerFisherMatrix`. -/
theorem threeQuantizerFisherMatrix_def :
    threeQuantizerFisherMatrix = fun j ↦ Matrix.of fun _ _ ↦ threeQuantizerFisherScalar j := by
  unfold threeQuantizerFisherMatrix; rfl

/-- Entrywise evaluation of `threeQuantizerFisherMatrix`. -/
@[simp, grind =]
theorem threeQuantizerFisherMatrix_apply (j : Fin 3) (a b : Fin 1) :
    threeQuantizerFisherMatrix j a b = threeQuantizerFisherScalar j := by
  unfold threeQuantizerFisherMatrix; rfl

/-- Every $1 \times 1$ Fisher information matrix in the 3-quantizer example is positive definite. -/
theorem threeQuantizerFisherMatrix_posDef (j : Fin 3) :
    (threeQuantizerFisherMatrix j).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext a b; fin_cases a; fin_cases b; rfl
  · have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
    have hpos : 0 < threeQuantizerFisherScalar j := by
      fin_cases j <;> norm_num [threeQuantizerFisherScalar_def]
    simp only [star_trivial, dotProduct, Fin.sum_univ_one, Matrix.mulVec,
      threeQuantizerFisherMatrix_apply]
    have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
    nlinarith

private lemma inv_one_by_one_apply {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : M 0 0 ≠ 0) :
    M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  let N : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (M 0 0)⁻¹
  have hinv : M⁻¹ = N := by
    apply Matrix.inv_eq_right_inv
    ext a b
    fin_cases a; fin_cases b
    simp [N, Matrix.mul_apply, mul_inv_cancel₀ hM]
  rw [hinv]
  rfl

/-- Exact rational value $\left(\frac{1}{3}(3 \times 10^{-3} + 3 + 3.3)\right)^{-1} =
\frac{1000}{2101}$ for the equal-weight 3-quantizer asymptotic variance in Remark 1. -/
theorem threeQuantizer_robustVariance_eq :
    (((1 / 3 : ℝ) * (3 / 1000 + 3 + 33 / 10))⁻¹ = 1000 / 2101) ∧
    ((equalWeightFisher threeQuantizerFisherMatrix)⁻¹ 0 0 = 1000 / 2101) := by
  have hscalar : ((1 / 3 : ℝ) * (3 / 1000 + 3 + 33 / 10))⁻¹ = 1000 / 2101 := by norm_num
  have h00 : equalWeightFisher threeQuantizerFisherMatrix 0 0 = 2101 / 1000 := by
    simp [equalWeightFisher_apply, Fin.sum_univ_three, threeQuantizerFisherScalar_def]
    norm_num
  refine ⟨hscalar, ?_⟩
  rw [inv_one_by_one_apply (by rw [h00]; norm_num), h00]
  norm_num

/-- Exact rational value $\left(\frac{1}{2}(3 + 3.3)\right)^{-1} = \frac{20}{63}$ for the
2-quantizer asymptotic variance excluding the first outlier quantizer in Remark 1. -/
theorem threeQuantizer_withoutOutlierVariance_eq :
    (((1 / 2 : ℝ) * (3 + 33 / 10))⁻¹ = 20 / 63) ∧
    ((equalWeightFisherWithout threeQuantizerFisherMatrix 0)⁻¹ 0 0 = 20 / 63) := by
  have hscalar : ((1 / 2 : ℝ) * (3 + 33 / 10))⁻¹ = 20 / 63 := by norm_num
  have h00 : equalWeightFisherWithout threeQuantizerFisherMatrix 0 0 0 = 63 / 20 := by
    have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [equalWeightFisherWithout_apply, herase,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      threeQuantizerFisherMatrix_apply, threeQuantizerFisherMatrix_apply]
    simp only [threeQuantizerFisherScalar_def, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    norm_num
  refine ⟨hscalar, ?_⟩
  rw [inv_one_by_one_apply (by rw [h00]; norm_num), h00]
  norm_num

/-- Numerical approximations and magnitude comparisons from Remark 1:
- $|1000/2101 - 0.4760| < 10^{-4}$ and $|20/63 - 0.3175| < 10^{-4}$;
- $1000/2101 \le \frac{3}{2} \cdot (20/63)$ (instantiating the general outlier bound for $J = 3$);
- $1000/2101 < 1000/3$ (dramatically smaller than the outlier variance $\frac{1}{3}\times 10^3$),
  whereas the naive arithmetic mean of the three variances exceeds $111$. -/
theorem threeQuantizer_numerical_bounds :
    |(1000 / 2101 : ℝ) - 0.4760| < 1e-4 ∧
    |(20 / 63 : ℝ) - 0.3175| < 1e-4 ∧
    (1000 / 2101 : ℝ) ≤ (3 / 2 : ℝ) * (20 / 63) ∧
    (1000 / 2101 : ℝ) < 1000 / 3 ∧
    (1 / 3 : ℝ) ≤ (1000 / 2101 : ℝ) ∧
    (1000 / 2101 : ℝ) ≤ 2 * (10 / 33) ∧
    111 < (1 / 3 : ℝ) * ∑ j : Fin 3, threeQuantizerSingleVar j := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp [Fin.sum_univ_three, threeQuantizerSingleVar_def]
  norm_num

end Papers.arxiv_1208_4161

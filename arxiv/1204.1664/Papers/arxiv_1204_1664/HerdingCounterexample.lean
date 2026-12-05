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

public import Papers.arxiv_1204_1664.HerdingMMD

/-!
# Two-Point Counterexample to the Printed Greedy Herding Criterion

Constructs a dedicated two-point reproducing kernel Hilbert space `FinTwoRKHS` (isometric to
`EuclideanSpace ℝ (Fin 2)` with orthonormal Kronecker-delta kernel `k(i, j) = δ_{ij}`) and target
probability measure `(1 / 3) δ_0 + (2 / 3) δ_1` demonstrating that the printed greedy herding
criterion in Equation (8) of `arXiv:1204.1664v3` (which omits a factor of `2` on the penalty term)
selects the suboptimal point `xNew = 1`, whereas `herdingError` is strictly minimized at
`xNew = 0`.

## Main declarations

* `Papers.arxiv_1204_1664.FinTwoRKHS`: two-dimensional RKHS on `Fin 2` with kernel `δ_{ij}`
  (avoids orphan `RKHS` instances on `EuclideanSpace ℝ (Fin 2)`).
* `Papers.arxiv_1204_1664.counterexampleMeasure`: benchmark probability measure
  `(1 / 3) δ_0 + (2 / 3) δ_1` on `Fin 2`.
* `Papers.arxiv_1204_1664.herdingPaperCriterion_counterexample`: complete counterexample theorem
  for Equation (8).

## Source correspondence

* `herding-bmc.tex` (`arXiv:1204.1664v3`, Section 2.1, Eq. 8, lines 117–122):
  `herdingPaperCriterion_counterexample`.

## Formalization notes

* See `README.md` (`## Formalization Notes`, item 2).
-/

public section

open MeasureTheory Set Function
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_1204_1664

/-- Canonical Kolmogorov RKHS associated with the `2 × 2` identity kernel on `Fin 2`. -/
noncomputable abbrev FinTwoRKHS :=
  @Matrix.PosSemidef.KolmogorovSpace ℝ _ (Fin 2)
    (fun i j : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
    (by change Matrix.PosSemidef (1 : Matrix (Fin 2) (Fin 2) ℝ); exact Matrix.PosSemidef.one)

private lemma fact_posSemidef_finTwoId :
    Fact (TauCeti.positiveDefiniteKernelOperator
      (fun i j : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator
    (by change Matrix.PosSemidef (1 : Matrix (Fin 2) (Fin 2) ℝ); exact Matrix.PosSemidef.one)⟩

/-- Scalar kernel of `FinTwoRKHS` is the Kronecker delta `if i = j then 1 else 0`. -/
theorem scalarKernel_finTwoRKHS (i j : Fin 2) :
    scalarKernel FinTwoRKHS i j = if i = j then 1 else 0 := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator
      (fun i j : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).PosSemidef :=
    fact_posSemidef_finTwoId
  rw [scalarKernel_def, RKHS.OfKernel.kernel_ofKernel]
  simp [Matrix.one_apply]

/-- Scalar kernel of `FinTwoRKHS` has constant unit diagonal. -/
theorem scalarKernel_finTwoRKHS_self (u : Fin 2) :
    scalarKernel FinTwoRKHS u u = 1 := by
  simp [scalarKernel_finTwoRKHS]

/-- Benchmark target probability measure `(1 / 3) δ_0 + (2 / 3) δ_1` on `Fin 2`. -/
noncomputable def counterexampleMeasure : Measure (Fin 2) :=
  ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (0 : Fin 2) +
    ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac (1 : Fin 2)

/-- Unfolding equation for `counterexampleMeasure`. -/
theorem counterexampleMeasure_def :
    counterexampleMeasure =
      ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (0 : Fin 2) +
        ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac (1 : Fin 2) := by rfl

/-- `counterexampleMeasure` is a probability measure on `Fin 2`. -/
instance instIsProbabilityMeasureCounterexampleMeasure :
    IsProbabilityMeasure counterexampleMeasure where
  measure_univ := by
    simp only [counterexampleMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num

/-- `featureVec FinTwoRKHS` is integrable with respect to `counterexampleMeasure`. -/
theorem integrable_featureVec_counterexampleMeasure :
    Integrable (featureVec FinTwoRKHS) counterexampleMeasure :=
  Integrable.of_finite

/-- Closed-form kernel expectation on `Fin 2`: `1 / 3` at `0` and `2 / 3` at `1`. -/
theorem integral_scalarKernel_counterexampleMeasure (i : Fin 2) :
    (∫ u, scalarKernel FinTwoRKHS u i ∂counterexampleMeasure) =
      if i = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ) := by
  have hi0 : Integrable (fun u ↦ scalarKernel FinTwoRKHS u i)
      (ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (0 : Fin 2)) :=
    (Integrable.of_finite (μ := Measure.dirac (0 : Fin 2))).smul_measure ENNReal.ofReal_ne_top
  have hi1 : Integrable (fun u ↦ scalarKernel FinTwoRKHS u i)
      (ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac (1 : Fin 2)) :=
    (Integrable.of_finite (μ := Measure.dirac (1 : Fin 2))).smul_measure ENNReal.ofReal_ne_top
  rw [counterexampleMeasure, integral_add_measure hi0 hi1,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  fin_cases i <;> simp [scalarKernel_finTwoRKHS]

/-- Printed Equation (8) criterion favors `xNew = 1` (`5 / 6`) over `xNew = 0` (`2 / 3`). -/
theorem herdingPaperCriterion_counterexample_lt :
    herdingPaperCriterion FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2) 0 <
      herdingPaperCriterion FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2) 1 := by
  rw [herdingPaperCriterion_def, herdingPaperCriterion_def,
    integral_scalarKernel_counterexampleMeasure 0,
    integral_scalarKernel_counterexampleMeasure 1]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, scalarKernel_finTwoRKHS]
  norm_num

/-- Exact greedy step score favors `xNew = 0` (`2 / 3`) over `xNew = 1` (`1 / 3`). -/
theorem herdingStepScore_counterexample_gt :
    herdingStepScore FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2) 1 <
      herdingStepScore FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2) 0 := by
  rw [herdingStepScore_def, herdingStepScore_def,
    integral_scalarKernel_counterexampleMeasure 1,
    integral_scalarKernel_counterexampleMeasure 0]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, scalarKernel_finTwoRKHS]
  norm_num

/-- Appending `xNew = 0` yields strictly smaller squared herding error than `xNew = 1`. -/
theorem herdingErrorSq_counterexample_lt :
    herdingErrorSq FinTwoRKHS counterexampleMeasure (Fin.snoc (![1] : Fin 1 → Fin 2) 0) <
      herdingErrorSq FinTwoRKHS counterexampleMeasure (Fin.snoc (![1] : Fin 1 → Fin 2) 1) := by
  rw [herdingErrorSq_snoc_eq_sub_herdingStepScore FinTwoRKHS
      integrable_featureVec_counterexampleMeasure scalarKernel_finTwoRKHS_self,
    herdingErrorSq_snoc_eq_sub_herdingStepScore FinTwoRKHS
      integrable_featureVec_counterexampleMeasure scalarKernel_finTwoRKHS_self]
  linarith [herdingStepScore_counterexample_gt]

/-- Appending `xNew = 0` yields strictly smaller herding error than `xNew = 1`. -/
theorem herdingError_counterexample_lt :
    herdingError FinTwoRKHS counterexampleMeasure (Fin.snoc (![1] : Fin 1 → Fin 2) 0) <
      herdingError FinTwoRKHS counterexampleMeasure (Fin.snoc (![1] : Fin 1 → Fin 2) 1) := by
  have hsq := herdingErrorSq_counterexample_lt
  rw [← herdingError_sq, ← herdingError_sq, herdingError_def, herdingError_def] at hsq
  rw [herdingError_def, herdingError_def]
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Complete counterexample to Equation (8) on `FinTwoRKHS`
with unit kernel diagonal and probability measure `(1 / 3) δ_0 + (2 / 3) δ_1`: at `n = 1` with
`x = ![1]`, `xNew = 1` strictly maximizes `herdingPaperCriterion` whereas `xNew = 0` strictly
minimizes both `herdingErrorSq` and `herdingError`. -/
theorem herdingPaperCriterion_counterexample :
    (∀ u : Fin 2, scalarKernel FinTwoRKHS u u = 1) ∧
      IsProbabilityMeasure counterexampleMeasure ∧
      herdingPaperCriterion FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2) 0 <
        herdingPaperCriterion FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2) 1 ∧
      herdingErrorSq FinTwoRKHS counterexampleMeasure (Fin.snoc (![1] : Fin 1 → Fin 2) 0) <
        herdingErrorSq FinTwoRKHS counterexampleMeasure (Fin.snoc (![1] : Fin 1 → Fin 2) 1) ∧
      herdingError FinTwoRKHS counterexampleMeasure (Fin.snoc (![1] : Fin 1 → Fin 2) 0) <
        herdingError FinTwoRKHS counterexampleMeasure (Fin.snoc (![1] : Fin 1 → Fin 2) 1) :=
  ⟨scalarKernel_finTwoRKHS_self, inferInstance,
    herdingPaperCriterion_counterexample_lt,
    herdingErrorSq_counterexample_lt,
    herdingError_counterexample_lt⟩

/-- `0` is a global minimizer of `herdingError` on `Fin 2` in the two-point counterexample. -/
theorem isMinOn_herdingError_finTwo_zero :
    IsMinOn (fun z : Fin 2 ↦
      herdingError FinTwoRKHS counterexampleMeasure (Fin.snoc (![1] : Fin 1 → Fin 2) z))
      Set.univ 0 := by
  intro z _
  fin_cases z
  · exact le_rfl
  · exact herdingError_counterexample_lt.le

/-- `1` is a global maximizer of `herdingPaperCriterion` on `Fin 2` in the two-point
counterexample. -/
theorem isMaxOn_herdingPaperCriterion_finTwo_one :
    IsMaxOn (herdingPaperCriterion FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2))
      Set.univ 1 := by
  intro z _
  fin_cases z
  · exact herdingPaperCriterion_counterexample_lt.le
  · exact le_rfl

/-- `0` is not a global maximizer of `herdingPaperCriterion` on `Fin 2` in the two-point
counterexample. -/
theorem not_isMaxOn_herdingPaperCriterion_finTwo_zero :
    ¬ IsMaxOn (herdingPaperCriterion FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2))
      Set.univ 0 := fun hmax ↦
  not_lt_of_ge (hmax (Set.mem_univ (1 : Fin 2))) herdingPaperCriterion_counterexample_lt

/-- `1` is not a global minimizer of `herdingError` on `Fin 2` in the two-point counterexample. -/
theorem not_isMinOn_herdingError_finTwo_one :
    ¬ IsMinOn (fun z : Fin 2 ↦
      herdingError FinTwoRKHS counterexampleMeasure (Fin.snoc (![1] : Fin 1 → Fin 2) z))
      Set.univ 1 := fun hmin ↦
  not_lt_of_ge (hmin (Set.mem_univ (0 : Fin 2))) herdingError_counterexample_lt

/-- Minimizing `herdingError` over `Fin 2` is not equivalent to maximizing the literal printed
criterion `herdingPaperCriterion`. -/
theorem not_isMinOn_herdingError_iff_isMaxOn_herdingPaperCriterion :
    ¬ (IsMinOn (fun z : Fin 2 ↦
        herdingError FinTwoRKHS counterexampleMeasure (Fin.snoc (![1] : Fin 1 → Fin 2) z))
        Set.univ 0 ↔
      IsMaxOn (herdingPaperCriterion FinTwoRKHS counterexampleMeasure (![1] : Fin 1 → Fin 2))
        Set.univ 0) := fun hiff ↦
  not_isMaxOn_herdingPaperCriterion_finTwo_zero (hiff.mp isMinOn_herdingError_finTwo_zero)

end Papers.arxiv_1204_1664

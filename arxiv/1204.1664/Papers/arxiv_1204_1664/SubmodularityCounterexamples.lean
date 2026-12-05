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

public import Papers.arxiv_1204_1664.Submodularity
public import Papers.arxiv_1204_1664.HerdingCounterexample

/-!
# Submodularity Counterexamples for Bayesian Quadrature and Kernel Herding

Formalizes the counterexamples for Section 5 of Huszár and Duvenaud (UAI 2012;
`arXiv:1204.1664v3`, 2016), *Optimally-Weighted Herding is Bayesian Quadrature*:

* **Part A (Section 5, line 309 — non-submodularity of $\epsilon^2_{\mathrm{BQ}}$ and
  $\epsilon_{\mathrm{BQ}}$)**: 3-point unit-norm feature configuration (`nonSubmodFeature`,
  `nonSubmodTarget`) and its Kolmogorov RKHS realization (`BQNonSubmodRKHS`, `bqNonSubmodMeasure`)
  showing that neither squared nor unsquared BQ error reduction (nor $-\epsilon_{\mathrm{BQ}}$)
  is diminishing-returns submodular or lattice submodular (`TauCeti.IsSubmodular`).
* **Part B (Section 5, line 309 — non-submodularity of $\epsilon^2_{\mathrm{herding}}$ and
  $\epsilon_{\mathrm{herding}}$)**: 3-point strictly positive definite unit-diagonal RKHS
  (`HerdingNonSubmodRKHS`, `herdingNonSubmodMeasure`) showing that neither squared nor unsquared
  kernel herding error reduction (nor $-\epsilon^2_{\mathrm{herding}}$,
  $-\epsilon_{\mathrm{herding}}$) is diminishing-returns submodular or lattice submodular.
* **Part C (Section 5, Proposition 2)**: 52-point strictly
  positive definite unit-diagonal nonnegative-kernel RKHS (`Prop2RKHS`, `prop2Measure`) with
  rational coordinates and off-diagonal mutual coherence $r = 1/10$ whose marginal gain jump
  is $288/625 - 1/2500 = 1151/2500 > 2/5 = 4r$, refuting the unqualified $\epsilon < 4r$ claim
  across multi-element subsets $B$.
-/

public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_1204_1664

/-! ### Inner-product invariance and Kolmogorov RKHS transfer helpers -/

private theorem inner_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single i j

private theorem norm_sub_sum_sq_eq_of_inner_eq {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {φ₁ : X → H₁} {φ₂ : X → H₂} {μ₁ : H₁} {μ₂ : H₂}
    (hμ : ‖μ₁‖ = ‖μ₂‖) (hμφ : ∀ x, ⟪μ₁, φ₁ x⟫_ℝ = ⟪μ₂, φ₂ x⟫_ℝ)
    (hφ : ∀ x y, ⟪φ₁ x, φ₁ y⟫_ℝ = ⟪φ₂ x, φ₂ y⟫_ℝ) (A : Finset X) (w : X → ℝ) :
    ‖μ₁ - ∑ x ∈ A, w x • φ₁ x‖ ^ 2 = ‖μ₂ - ∑ x ∈ A, w x • φ₂ x‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, hμ]
  have h1 : ⟪μ₁, ∑ x ∈ A, w x • φ₁ x⟫_ℝ = ⟪μ₂, ∑ x ∈ A, w x • φ₂ x⟫_ℝ := by
    simp only [inner_sum, real_inner_smul_right, hμφ]
  have h2 : ‖∑ x ∈ A, w x • φ₁ x‖ ^ 2 = ‖∑ x ∈ A, w x • φ₂ x‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, hφ]
  rw [h1, h2]

private theorem not_isSubmodular_of_insert_lt {X : Type*} [DecidableEq X]
    {s : Finset X → ℝ} {A B : Finset X} (hAB : A ⊆ B) (x : X) (hxB : x ∉ B)
    (h_lt : s (insert x A) - s A < s (insert x B) - s B) :
    ¬ IsDiminishingReturnsSubmodular s ∧ ¬ TauCeti.IsSubmodular s := by
  refine ⟨fun hs ↦ ?_, fun hsub ↦ ?_⟩
  · rw [isDiminishingReturnsSubmodular_def] at hs; linarith [hs hAB x]
  · have h_sup : insert x A ⊔ B = insert x B := by
      rw [Finset.insert_union, Finset.union_eq_right.mpr hAB]
    have h_inf : insert x A ⊓ B = A := by
      rw [Finset.insert_inter_of_notMem hxB, Finset.inter_eq_left.mpr hAB]
    have h := hsub.apply (insert x A) B; rw [h_sup, h_inf] at h; linarith

private theorem scalarKernel_kolmogorovGram {α E : Type*} [Finite α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (φ : α → E) (u v : α) :
    scalarKernel (@Matrix.PosSemidef.KolmogorovSpace ℝ _ α (Matrix.gram ℝ φ)
      (Matrix.posSemidef_gram ℝ φ)) u v = ⟪φ u, φ v⟫_ℝ := by
  let K : α → α → ℝ := fun a b ↦ ⟪φ a, φ b⟫_ℝ
  have hK : Matrix.PosSemidef K := Matrix.posSemidef_gram ℝ φ
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK⟩
  change scalarKernel (@Matrix.PosSemidef.KolmogorovSpace ℝ _ α K hK) u v = K u v
  rw [scalarKernel_def, RKHS.OfKernel.kernel_ofKernel,
    TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

private theorem kolmogorovGram_dirac_transfer {α E : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : α → E) (u₀ : α) :
    bqVarianceReduction (featureVec (@Matrix.PosSemidef.KolmogorovSpace ℝ _ α (Matrix.gram ℝ φ)
        (Matrix.posSemidef_gram ℝ φ)))
      (meanElement (@Matrix.PosSemidef.KolmogorovSpace ℝ _ α (Matrix.gram ℝ φ)
        (Matrix.posSemidef_gram ℝ φ)) (Measure.dirac u₀)) = bqVarianceReduction φ (φ u₀) ∧
    bqErrorReduction (featureVec (@Matrix.PosSemidef.KolmogorovSpace ℝ _ α (Matrix.gram ℝ φ)
        (Matrix.posSemidef_gram ℝ φ)))
      (meanElement (@Matrix.PosSemidef.KolmogorovSpace ℝ _ α (Matrix.gram ℝ φ)
        (Matrix.posSemidef_gram ℝ φ)) (Measure.dirac u₀)) = bqErrorReduction φ (φ u₀) ∧
    herdingSetErrorSq (featureVec (@Matrix.PosSemidef.KolmogorovSpace ℝ _ α (Matrix.gram ℝ φ)
        (Matrix.posSemidef_gram ℝ φ)))
      (meanElement (@Matrix.PosSemidef.KolmogorovSpace ℝ _ α (Matrix.gram ℝ φ)
        (Matrix.posSemidef_gram ℝ φ)) (Measure.dirac u₀)) = herdingSetErrorSq φ (φ u₀) ∧
    herdingSetError (featureVec (@Matrix.PosSemidef.KolmogorovSpace ℝ _ α (Matrix.gram ℝ φ)
        (Matrix.posSemidef_gram ℝ φ)))
      (meanElement (@Matrix.PosSemidef.KolmogorovSpace ℝ _ α (Matrix.gram ℝ φ)
        (Matrix.posSemidef_gram ℝ φ)) (Measure.dirac u₀)) = herdingSetError φ (φ u₀) := by
  let H := @Matrix.PosSemidef.KolmogorovSpace ℝ _ α (Matrix.gram ℝ φ) (Matrix.posSemidef_gram ℝ φ)
  have hφ : ∀ u v, ⟪featureVec H u, featureVec H v⟫_ℝ = ⟪φ u, φ v⟫_ℝ := fun u v ↦ by
    rw [inner_featureVec_featureVec, scalarKernel_kolmogorovGram]
  have hp : Integrable (featureVec H) (Measure.dirac u₀) := Integrable.of_finite
  have hμ : ‖meanElement H (Measure.dirac u₀)‖ = ‖φ u₀‖ := by
    have hsq : ‖meanElement H (Measure.dirac u₀)‖ ^ 2 = ‖φ u₀‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_meanElement_meanElement H hp hp, integral_dirac,
        integral_dirac, scalarKernel_kolmogorovGram, real_inner_self_eq_norm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hμφ : ∀ v, ⟪meanElement H (Measure.dirac u₀), featureVec H v⟫_ℝ = ⟪φ u₀, φ v⟫_ℝ :=
    fun v ↦ by rw [inner_meanElement_featureVec H hp v, integral_dirac, scalarKernel_kolmogorovGram]
  have hbqErr : ∀ A, bqSetError (featureVec H) (meanElement H (Measure.dirac u₀)) A =
      bqSetError φ (φ u₀) A := fun A ↦ by
    rw [bqSetError_def, bqSetError_def, bqSetErrorSq_eq_iInf_norm_sub_sum_sq,
      bqSetErrorSq_eq_iInf_norm_sub_sum_sq,
      iInf_congr (norm_sub_sum_sq_eq_of_inner_eq hμ hμφ hφ A)]
  have hhErrSq : ∀ A, herdingSetErrorSq (featureVec H) (meanElement H (Measure.dirac u₀)) A =
      herdingSetErrorSq φ (φ u₀) A := fun A ↦ by
    rw [herdingSetErrorSq_def, herdingSetErrorSq_def, herdingSetMean_def, herdingSetMean_def,
      Finset.smul_sum, Finset.smul_sum]
    exact norm_sub_sum_sq_eq_of_inner_eq hμ hμφ hφ A _
  refine ⟨funext fun A ↦ ?_, funext fun A ↦ ?_, funext hhErrSq, funext fun A ↦ ?_⟩
  · rw [bqVarianceReduction_def, bqVarianceReduction_def, ← bqSetError_sq, ← bqSetError_sq,
      ← bqSetError_sq, ← bqSetError_sq, hbqErr ∅, hbqErr A]
  · rw [bqErrorReduction_def, bqErrorReduction_def, hbqErr ∅, hbqErr A]
  · rw [← Real.sqrt_sq (herdingSetError_nonneg _ _ A),
      ← Real.sqrt_sq (herdingSetError_nonneg φ (φ u₀) A),
      herdingSetError_sq, herdingSetError_sq, hhErrSq A]

private theorem posDef_kolmogorovGram_id {α E : Type*} [Finite α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ : α → E) (hlin : LinearIndependent ℝ φ) :
    (kernelGramMatrix (@Matrix.PosSemidef.KolmogorovSpace ℝ _ α (Matrix.gram ℝ φ)
      (Matrix.posSemidef_gram ℝ φ)) id).PosDef := by
  let H := @Matrix.PosSemidef.KolmogorovSpace ℝ _ α (Matrix.gram ℝ φ) (Matrix.posSemidef_gram ℝ φ)
  let _ := Fintype.ofFinite α
  rw [posDef_kernelGramMatrix_iff, Fintype.linearIndependent_iff]; intro c hc
  have hφ : ∀ u v, ⟪featureVec H u, featureVec H v⟫_ℝ = ⟪φ u, φ v⟫_ℝ := fun u v ↦ by
    rw [inner_featureVec_featureVec, scalarKernel_kolmogorovGram]
  have hnorm : ‖∑ u : α, c u • φ u‖ ^ 2 = 0 := by
    have h0 : ‖∑ u : α, c u • featureVec H u‖ ^ 2 = 0 := by
      rw [show (∑ u : α, c u • featureVec H u) = 0 from hc, norm_zero, sq, mul_zero]
    simpa only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, hφ] using h0
  rw [sq_eq_zero_iff, norm_eq_zero] at hnorm
  exact Fintype.linearIndependent_iff.mp hlin c hnorm

/-! ### Part A: Non-submodularity of squared and unsquared BQ error (Section 5, line 309) -/

/-- Three unit feature vectors in $\mathbb{R}^2$:
$\phi(0) = e_0$, $\phi(1) = \frac{3}{5} e_0 + \frac{4}{5} e_1$, $\phi(2) = e_1$. -/
noncomputable def nonSubmodFeature : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 (1 : ℝ)
  | 1 => (3 / 5 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
      (4 / 5 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
  | _ => EuclideanSpace.single 1 (1 : ℝ)

/-- Unit target mean element $\mu = \phi(2) = e_1 \in \mathbb{R}^2$. -/
noncomputable def nonSubmodTarget : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)

/-- Every feature vector in `nonSubmodFeature` has unit squared norm. -/
theorem nonSubmodFeature_inner_self (i : Fin 3) : ⟪nonSubmodFeature i, nonSubmodFeature i⟫_ℝ =
    1 := by
  fin_cases i <;>
    simp only [nonSubmodFeature, Fin.zero_eta, Fin.mk_one, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, inner_single_one] <;> norm_num

/-- Marginal variance reduction of inserting $1$ into $\emptyset$ is $16 / 25$. -/
theorem nonSubmod_gain_empty :
    bqVarianceReduction nonSubmodFeature nonSubmodTarget (insert 1 ∅) -
      bqVarianceReduction nonSubmodFeature nonSubmodTarget ∅ = 16 / 25 := by
  rw [bqVarianceReduction_insert_sub]
  simp only [featureSpan_empty, Submodule.starProjection_bot, zero_apply, sub_zero,
    ← real_inner_self_eq_norm_sq, nonSubmodTarget, nonSubmodFeature, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_single_one]; norm_num

/-- Marginal variance reduction of inserting $1$ into $\{0\}$ is $1 > 16 / 25$. -/
theorem nonSubmod_gain_singleton :
    bqVarianceReduction nonSubmodFeature nonSubmodTarget (insert 1 {0}) -
      bqVarianceReduction nonSubmodFeature nonSubmodTarget {0} = 1 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hφ0 : nonSubmodFeature 0 = e0 := rfl
  have h_sub : nonSubmodFeature 1 - (3 / 5 : ℝ) • e0 = (4 / 5 : ℝ) • e1 :=
    add_sub_cancel_left ((3 / 5 : ℝ) • e0) ((4 / 5 : ℝ) • e1)
  rw [bqVarianceReduction_insert_sub]
  have h_proj : (featureSpan nonSubmodFeature {0}).starProjection (nonSubmodFeature 1) =
      (3 / 5 : ℝ) • e0 := by
    refine (featureSpan nonSubmodFeature {0}).eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
    · rw [← hφ0]; exact Submodule.smul_mem _ _
        (mem_featureSpan_of_mem nonSubmodFeature (Finset.mem_singleton_self 0))
    · intro w hw; rw [h_sub]; rw [featureSpan_def] at hw
      induction hw using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨z, hz, rfl⟩
        rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hz) with rfl
        rw [hφ0, real_inner_smul_left, inner_single_one]; norm_num
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [inner_add_right, ih₁, ih₂, add_zero]
      | smul c y _ ih => rw [real_inner_smul_right, ih, mul_zero]
  rw [h_proj, h_sub, ← real_inner_self_eq_norm_sq]
  simp only [nonSubmodTarget, e1, real_inner_smul_left, real_inner_smul_right, inner_single_one]
  norm_num

private theorem nonSubmod_bqSetError_values :
    bqSetError nonSubmodFeature nonSubmodTarget ∅ = 1 ∧
      bqSetError nonSubmodFeature nonSubmodTarget (insert 1 ∅) = 3 / 5 ∧
      bqSetError nonSubmodFeature nonSubmodTarget {0} = 1 ∧
      bqSetError nonSubmodFeature nonSubmodTarget (insert 1 {0}) = 0 := by
  have hnorm : ‖nonSubmodTarget‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, nonSubmodTarget, inner_single_one]; norm_num
  have h_emp : bqSetError nonSubmodFeature nonSubmodTarget ∅ = 1 := by
    rw [bqSetError_empty, ← Real.sqrt_sq (norm_nonneg _), hnorm, Real.sqrt_one]
  have h_one : bqSetError nonSubmodFeature nonSubmodTarget (insert 1 ∅) = 3 / 5 := by
    have hv := nonSubmod_gain_empty
    rw [bqVarianceReduction_def, bqVarianceReduction_def, sub_self, sub_zero,
      bqSetErrorSq_empty] at hv
    rw [bqSetError_def, show bqSetErrorSq nonSubmodFeature nonSubmodTarget (insert 1 ∅) =
      (3 / 5 : ℝ) ^ 2 by linarith, Real.sqrt_sq (by norm_num)]
  have h_zero : bqSetError nonSubmodFeature nonSubmodTarget {0} = 1 := by
    have h_proj : (featureSpan nonSubmodFeature {0}).starProjection nonSubmodTarget = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff]; intro w hw; rw [featureSpan_def] at hw
      induction hw using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨z, hz, rfl⟩
        rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hz) with rfl
        simp [nonSubmodFeature, nonSubmodTarget, inner_single_one]
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
      | smul c y _ ih => rw [real_inner_smul_left, ih, mul_zero]
    rw [bqSetError_eq_norm, h_proj, sub_zero, ← Real.sqrt_sq (norm_nonneg _), hnorm, Real.sqrt_one]
  have h_pair : bqSetError nonSubmodFeature nonSubmodTarget (insert 1 {0}) = 0 := by
    have hv := nonSubmod_gain_singleton; rw [bqVarianceReduction_def, bqVarianceReduction_def] at hv
    have h0 : bqSetErrorSq nonSubmodFeature nonSubmodTarget {0} = 1 := by
      rw [← bqSetError_sq, h_zero]; norm_num
    rw [bqSetError_def, show bqSetErrorSq nonSubmodFeature nonSubmodTarget (insert 1 {0}) = 0 by
      linarith, Real.sqrt_zero]
  exact ⟨h_emp, h_one, h_zero, h_pair⟩

private theorem nonSubmod_bqErrRed_lt :
    bqErrorReduction nonSubmodFeature nonSubmodTarget (insert 1 ∅) -
      bqErrorReduction nonSubmodFeature nonSubmodTarget ∅ <
    bqErrorReduction nonSubmodFeature nonSubmodTarget (insert 1 {0}) -
      bqErrorReduction nonSubmodFeature nonSubmodTarget {0} := by
  rcases nonSubmod_bqSetError_values with ⟨h0, h1, h2, h3⟩
  rw [bqErrorReduction_def, bqErrorReduction_def, bqErrorReduction_def, bqErrorReduction_def,
    h0, h1, h2, h3]; norm_num

/-- Bayesian quadrature variance reduction is not diminishing-returns submodular in general. -/
theorem not_isDiminishingReturnsSubmodular_bqVarianceReduction :
    ¬ IsDiminishingReturnsSubmodular (bqVarianceReduction nonSubmodFeature nonSubmodTarget) :=
  (not_isSubmodular_of_insert_lt (Finset.empty_subset {0}) 1 (by decide)
    (by rw [nonSubmod_gain_empty, nonSubmod_gain_singleton]; norm_num)).1

/-- Bayesian quadrature variance reduction is not lattice submodular in general. -/
theorem not_isSubmodular_bqVarianceReduction :
    ¬ TauCeti.IsSubmodular (bqVarianceReduction nonSubmodFeature nonSubmodTarget) :=
  (not_isSubmodular_of_insert_lt (Finset.empty_subset {0}) 1 (by decide)
    (by rw [nonSubmod_gain_empty, nonSubmod_gain_singleton]; norm_num)).2

/-- Unsquared Bayesian quadrature error reduction is not diminishing-returns submodular. -/
theorem not_isDiminishingReturnsSubmodular_bqErrorReduction :
    ¬ IsDiminishingReturnsSubmodular (bqErrorReduction nonSubmodFeature nonSubmodTarget) :=
  (not_isSubmodular_of_insert_lt (Finset.empty_subset {0}) 1 (by decide) nonSubmod_bqErrRed_lt).1

/-- Unsquared Bayesian quadrature error reduction is not lattice submodular. -/
theorem not_isSubmodular_bqErrorReduction :
    ¬ TauCeti.IsSubmodular (bqErrorReduction nonSubmodFeature nonSubmodTarget) :=
  (not_isSubmodular_of_insert_lt (Finset.empty_subset {0}) 1 (by decide) nonSubmod_bqErrRed_lt).2

/-- Negated unsquared Bayesian quadrature set error `-bqSetError` is not lattice submodular. -/
theorem not_isSubmodular_neg_bqSetError :
    ¬ TauCeti.IsSubmodular (-bqSetError nonSubmodFeature nonSubmodTarget) :=
  (not_isSubmodular_of_insert_lt (Finset.empty_subset {0}) 1 (by decide) (by
    rcases nonSubmod_bqSetError_values with ⟨h0, h1, h2, h3⟩
    rw [Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, h0, h1, h2, h3]; norm_num)).2

/-- Canonical 3-point unit-diagonal Kolmogorov RKHS for Part A. -/
noncomputable abbrev BQNonSubmodRKHS :=
  @Matrix.PosSemidef.KolmogorovSpace ℝ _ (Fin 3)
    (Matrix.gram ℝ nonSubmodFeature) (Matrix.posSemidef_gram ℝ nonSubmodFeature)

/-- Dirac probability measure $\delta_2$ on $\mathrm{Fin}\,3$ for Part A. -/
noncomputable def bqNonSubmodMeasure : Measure (Fin 3) := Measure.dirac (2 : Fin 3)

/-- Unfolding characterization of `bqNonSubmodMeasure`. -/
theorem bqNonSubmodMeasure_def : bqNonSubmodMeasure = Measure.dirac (2 : Fin 3) := by rfl

/-- Probability measure instance for `bqNonSubmodMeasure` (`δ_2` on `Fin 3`). -/
instance instIsProbabilityMeasureBQNonSubmodMeasure :
    IsProbabilityMeasure bqNonSubmodMeasure where
  measure_univ := by
    rw [bqNonSubmodMeasure_def, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply]

/-- Unit diagonal property `scalarKernel BQNonSubmodRKHS u u = 1`. -/
theorem scalarKernel_bqNonSubmodRKHS_self (u : Fin 3) : scalarKernel BQNonSubmodRKHS u u = 1 := by
  rw [scalarKernel_kolmogorovGram, nonSubmodFeature_inner_self]

/-- Genuine RKHS non-submodularity (diminishing-returns) of squared BQ variance reduction. -/
theorem not_isDiminishingReturnsSubmodular_bqVarianceReduction_rkhs :
    ¬ IsDiminishingReturnsSubmodular (bqVarianceReduction (featureVec BQNonSubmodRKHS)
      (meanElement BQNonSubmodRKHS bqNonSubmodMeasure)) := by
  rw [bqNonSubmodMeasure_def, (kolmogorovGram_dirac_transfer nonSubmodFeature 2).1]
  exact not_isDiminishingReturnsSubmodular_bqVarianceReduction

/-- Genuine RKHS non-submodularity (lattice) of squared BQ variance reduction. -/
theorem not_isSubmodular_bqVarianceReduction_rkhs :
    ¬ TauCeti.IsSubmodular (bqVarianceReduction (featureVec BQNonSubmodRKHS)
      (meanElement BQNonSubmodRKHS bqNonSubmodMeasure)) := by
  rw [bqNonSubmodMeasure_def, (kolmogorovGram_dirac_transfer nonSubmodFeature 2).1]
  exact not_isSubmodular_bqVarianceReduction

/-- Genuine RKHS non-submodularity (diminishing-returns) of unsquared BQ error reduction. -/
theorem not_isDiminishingReturnsSubmodular_bqErrorReduction_rkhs :
    ¬ IsDiminishingReturnsSubmodular (bqErrorReduction (featureVec BQNonSubmodRKHS)
      (meanElement BQNonSubmodRKHS bqNonSubmodMeasure)) := by
  rw [bqNonSubmodMeasure_def, (kolmogorovGram_dirac_transfer nonSubmodFeature 2).2.1]
  exact not_isDiminishingReturnsSubmodular_bqErrorReduction

/-- Genuine RKHS non-submodularity (lattice) of unsquared BQ error reduction. -/
theorem not_isSubmodular_bqErrorReduction_rkhs :
    ¬ TauCeti.IsSubmodular (bqErrorReduction (featureVec BQNonSubmodRKHS)
      (meanElement BQNonSubmodRKHS bqNonSubmodMeasure)) := by
  rw [bqNonSubmodMeasure_def, (kolmogorovGram_dirac_transfer nonSubmodFeature 2).2.1]
  exact not_isSubmodular_bqErrorReduction

/-- Genuine RKHS non-submodularity (lattice) of negated unsquared BQ set error `-bqSetError`. -/
theorem not_isSubmodular_neg_bqSetError_rkhs :
    ¬ TauCeti.IsSubmodular (-bqSetError (featureVec BQNonSubmodRKHS)
      (meanElement BQNonSubmodRKHS bqNonSubmodMeasure)) := by
  have hp : Integrable (featureVec BQNonSubmodRKHS) bqNonSubmodMeasure := Integrable.of_finite
  have hμ : ‖meanElement BQNonSubmodRKHS bqNonSubmodMeasure‖ = ‖nonSubmodTarget‖ := by
    have hsq : ‖meanElement BQNonSubmodRKHS bqNonSubmodMeasure‖ ^ 2 = ‖nonSubmodTarget‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_meanElement_meanElement BQNonSubmodRKHS hp hp,
        bqNonSubmodMeasure_def, integral_dirac, integral_dirac, scalarKernel_kolmogorovGram,
        real_inner_self_eq_norm_sq]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have heq : bqSetError (featureVec BQNonSubmodRKHS)
      (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) =
      bqSetError nonSubmodFeature nonSubmodTarget := by
    ext A
    have hred := congrFun (kolmogorovGram_dirac_transfer nonSubmodFeature 2).2.1 A
    rw [← bqNonSubmodMeasure_def] at hred
    rw [bqErrorReduction_def, bqErrorReduction_def, bqSetError_empty, bqSetError_empty, hμ] at hred
    change ‖nonSubmodTarget‖ - bqSetError (featureVec BQNonSubmodRKHS)
        (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) A =
      ‖nonSubmodTarget‖ - bqSetError nonSubmodFeature nonSubmodTarget A at hred
    linarith
  rw [heq]
  exact not_isSubmodular_neg_bqSetError

/-! ### Part B: Non-submodularity of squared and unsquared kernel herding (Section 5, line 309) -/

/-- Three linearly independent unit feature vectors in $\mathbb{R}^3$:
$v_0 = e_0$, $v_1 = e_1$, $v_2 = \frac{4}{5} e_0 + \frac{3}{5} e_2$. -/
noncomputable def herdingNonSubmodFeature : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => EuclideanSpace.single 0 (1 : ℝ)
  | 1 => EuclideanSpace.single 1 (1 : ℝ)
  | _ => (4 / 5 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
      (3 / 5 : ℝ) • EuclideanSpace.single 2 (1 : ℝ)

private theorem herdingNonSubmodFeature_zero :
    herdingNonSubmodFeature 0 = EuclideanSpace.single 0 (1 : ℝ) := rfl
private theorem herdingNonSubmodFeature_one :
    herdingNonSubmodFeature 1 = EuclideanSpace.single 1 (1 : ℝ) := rfl
private theorem herdingNonSubmodFeature_two :
    herdingNonSubmodFeature 2 = (4 / 5 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
      (3 / 5 : ℝ) • EuclideanSpace.single 2 (1 : ℝ) := rfl

/-- Every vector in `herdingNonSubmodFeature` has unit squared norm. -/
theorem herdingNonSubmodFeature_inner_self (i : Fin 3) :
    ⟪herdingNonSubmodFeature i, herdingNonSubmodFeature i⟫_ℝ = 1 := by
  fin_cases i <;>
    simp only [herdingNonSubmodFeature, Fin.zero_eta, Fin.mk_one, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_single_one] <;> norm_num

/-- The three vectors `herdingNonSubmodFeature` are linearly independent in $\mathbb{R}^3$. -/
theorem linearIndependent_herdingNonSubmodFeature :
    LinearIndependent ℝ herdingNonSubmodFeature := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h_sum : c 0 • herdingNonSubmodFeature 0 + c 1 • herdingNonSubmodFeature 1 +
      c 2 • herdingNonSubmodFeature 2 = 0 := by
    simpa only [Fin.sum_univ_three, add_assoc] using hc
  have h_dot : ∀ k : Fin 3, ⟪c 0 • herdingNonSubmodFeature 0 + c 1 • herdingNonSubmodFeature 1 +
      c 2 • herdingNonSubmodFeature 2, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = 0 := fun k ↦ by
    rw [h_sum, inner_zero_left]
  have h0 := h_dot 0; have h1 := h_dot 1; have h2 := h_dot 2
  rw [herdingNonSubmodFeature_zero, herdingNonSubmodFeature_one, herdingNonSubmodFeature_two]
    at h0 h1 h2
  simp only [inner_add_left, real_inner_smul_left, inner_single_one] at h0 h1 h2
  norm_num at h0 h1 h2; intro i; fin_cases i <;> dsimp <;> linarith

/-- Strictly positive definite 3-point unit-diagonal Kolmogorov RKHS for kernel herding. -/
noncomputable abbrev HerdingNonSubmodRKHS :=
  @Matrix.PosSemidef.KolmogorovSpace ℝ _ (Fin 3)
    (Matrix.gram ℝ herdingNonSubmodFeature)
    (Matrix.posSemidef_gram ℝ herdingNonSubmodFeature)

/-- Target Dirac probability measure $\delta_0$ on $\mathrm{Fin}\,3$. -/
noncomputable def herdingNonSubmodMeasure : Measure (Fin 3) := Measure.dirac (0 : Fin 3)

/-- Unfolding characterization of `herdingNonSubmodMeasure`. -/
theorem herdingNonSubmodMeasure_def : herdingNonSubmodMeasure = Measure.dirac (0 : Fin 3) := by rfl

/-- Probability measure instance for `herdingNonSubmodMeasure` (`δ_0` on `Fin 3`). -/
instance instIsProbabilityMeasureHerdingNonSubmodMeasure :
    IsProbabilityMeasure herdingNonSubmodMeasure where
  measure_univ := by
    rw [herdingNonSubmodMeasure_def, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply]

/-- Full Gram matrix of `HerdingNonSubmodRKHS` is strictly positive definite. -/
theorem posDef_kernelGramMatrix_herdingNonSubmodRKHS_id :
    (kernelGramMatrix HerdingNonSubmodRKHS id).PosDef :=
  posDef_kolmogorovGram_id herdingNonSubmodFeature linearIndependent_herdingNonSubmodFeature

/-- Unit diagonal property `scalarKernel HerdingNonSubmodRKHS u u = 1`. -/
theorem scalarKernel_herdingNonSubmodRKHS_self (u : Fin 3) :
    scalarKernel HerdingNonSubmodRKHS u u = 1 := by
  rw [scalarKernel_kolmogorovGram, herdingNonSubmodFeature_inner_self]

private theorem herdingNonSubmod_errSq_values :
    herdingSetErrorSq herdingNonSubmodFeature (herdingNonSubmodFeature 0)
        ({0} : Finset (Fin 3)) = 0 ∧
      herdingSetErrorSq herdingNonSubmodFeature (herdingNonSubmodFeature 0)
        (insert 2 ({0} : Finset (Fin 3))) = 1 / 10 ∧
      herdingSetErrorSq herdingNonSubmodFeature (herdingNonSubmodFeature 0)
        ({0, 1} : Finset (Fin 3)) = 1 / 2 ∧
      herdingSetErrorSq herdingNonSubmodFeature (herdingNonSubmodFeature 0)
        (insert 2 ({0, 1} : Finset (Fin 3))) = 14 / 45 := by
  have hmem20 : (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
  have hmem01 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have hmem201 : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [herdingSetErrorSq_def, herdingSetMean_def, Finset.card_singleton, Finset.sum_singleton]
    simp
  · rw [herdingSetErrorSq_def, herdingSetMean_def, Finset.card_insert_of_notMem hmem20,
      Finset.card_singleton, Finset.sum_insert hmem20, Finset.sum_singleton,
      ← real_inner_self_eq_norm_sq, herdingNonSubmodFeature_zero, herdingNonSubmodFeature_two]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, inner_single_one]; norm_num
  · rw [herdingSetErrorSq_def, herdingSetMean_def, Finset.card_insert_of_notMem hmem01,
      Finset.card_singleton, Finset.sum_insert hmem01, Finset.sum_singleton,
      ← real_inner_self_eq_norm_sq, herdingNonSubmodFeature_zero, herdingNonSubmodFeature_one]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, inner_single_one]; norm_num
  · rw [herdingSetErrorSq_def, herdingSetMean_def, Finset.card_insert_of_notMem hmem201,
      Finset.card_insert_of_notMem hmem01, Finset.card_singleton, Finset.sum_insert hmem201,
      Finset.sum_insert hmem01, Finset.sum_singleton, ← real_inner_self_eq_norm_sq,
      herdingNonSubmodFeature_zero, herdingNonSubmodFeature_one, herdingNonSubmodFeature_two]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, inner_single_one]; norm_num

private theorem herdingNonSubmod_neg_errSq_lt :
    (-herdingSetErrorSq (featureVec HerdingNonSubmodRKHS)
        (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure)) (insert 2 {0}) -
      (-herdingSetErrorSq (featureVec HerdingNonSubmodRKHS)
        (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure)) {0} <
    (-herdingSetErrorSq (featureVec HerdingNonSubmodRKHS)
        (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure)) (insert 2 {0, 1}) -
      (-herdingSetErrorSq (featureVec HerdingNonSubmodRKHS)
        (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure)) {0, 1} := by
  rcases herdingNonSubmod_errSq_values with ⟨h0, h1, h2, h3⟩
  rw [herdingNonSubmodMeasure_def]
  simp only [Pi.neg_apply, (kolmogorovGram_dirac_transfer herdingNonSubmodFeature 0).2.2.1]
  rw [h0, h1, h2, h3]; norm_num

private theorem herdingNonSubmod_neg_err_lt :
    (-herdingSetError (featureVec HerdingNonSubmodRKHS)
        (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure)) (insert 2 {0}) -
      (-herdingSetError (featureVec HerdingNonSubmodRKHS)
        (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure)) {0} <
    (-herdingSetError (featureVec HerdingNonSubmodRKHS)
        (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure)) (insert 2 {0, 1}) -
      (-herdingSetError (featureVec HerdingNonSubmodRKHS)
        (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure)) {0, 1} := by
  rcases herdingNonSubmod_errSq_values with ⟨h0, h1, h2, h3⟩
  have h_eq : ∀ A, herdingSetError herdingNonSubmodFeature (herdingNonSubmodFeature 0) A =
      Real.sqrt (herdingSetErrorSq herdingNonSubmodFeature (herdingNonSubmodFeature 0) A) :=
    fun A ↦ by rw [← herdingSetError_sq, Real.sqrt_sq (herdingSetError_nonneg _ _ _)]
  rw [herdingNonSubmodMeasure_def]
  simp_rw [Pi.neg_apply, (kolmogorovGram_dirac_transfer herdingNonSubmodFeature 0).2.2.2, h_eq]
  rw [h0, h1, h2, h3, Real.sqrt_zero]
  have ha : (0 : ℝ) < Real.sqrt (1 / 10) := Real.sqrt_pos.mpr (by norm_num)
  have hb : Real.sqrt (14 / 45) < Real.sqrt (1 / 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private theorem herdingNonSubmod_redSq_lt :
    herdingSetErrorReductionSq (featureVec HerdingNonSubmodRKHS)
        (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure) (insert 2 {0}) -
      herdingSetErrorReductionSq (featureVec HerdingNonSubmodRKHS)
        (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure) {0} <
    herdingSetErrorReductionSq (featureVec HerdingNonSubmodRKHS)
        (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure) (insert 2 {0, 1}) -
      herdingSetErrorReductionSq (featureVec HerdingNonSubmodRKHS)
        (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure) {0, 1} := by
  have h := herdingNonSubmod_neg_errSq_lt
  simp only [herdingSetErrorReductionSq_def, Pi.neg_apply] at h ⊢; linarith

private theorem herdingNonSubmod_red_lt :
    herdingSetErrorReduction (featureVec HerdingNonSubmodRKHS)
        (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure) (insert 2 {0}) -
      herdingSetErrorReduction (featureVec HerdingNonSubmodRKHS)
        (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure) {0} <
    herdingSetErrorReduction (featureVec HerdingNonSubmodRKHS)
        (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure) (insert 2 {0, 1}) -
      herdingSetErrorReduction (featureVec HerdingNonSubmodRKHS)
        (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure) {0, 1} := by
  have h := herdingNonSubmod_neg_err_lt
  simp only [herdingSetErrorReduction_def, Pi.neg_apply] at h ⊢; linarith

/-- Squared kernel herding error reduction is not diminishing-returns submodular. -/
theorem not_isDiminishingReturnsSubmodular_herdingSetErrorReductionSq :
    ¬ IsDiminishingReturnsSubmodular (herdingSetErrorReductionSq (featureVec HerdingNonSubmodRKHS)
      (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure)) :=
  (not_isSubmodular_of_insert_lt (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 1}) 2 (by decide)
    herdingNonSubmod_redSq_lt).1

/-- Squared kernel herding error reduction is not lattice submodular. -/
theorem not_isSubmodular_herdingSetErrorReductionSq :
    ¬ TauCeti.IsSubmodular (herdingSetErrorReductionSq (featureVec HerdingNonSubmodRKHS)
      (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure)) :=
  (not_isSubmodular_of_insert_lt (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 1}) 2 (by decide)
    herdingNonSubmod_redSq_lt).2

/-- Negated squared kernel herding error `-herdingSetErrorSq` is not diminishing-returns
submodular. -/
theorem not_isDiminishingReturnsSubmodular_neg_herdingSetErrorSq :
    ¬ IsDiminishingReturnsSubmodular (-herdingSetErrorSq (featureVec HerdingNonSubmodRKHS)
      (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure)) :=
  (not_isSubmodular_of_insert_lt (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 1}) 2 (by decide)
    herdingNonSubmod_neg_errSq_lt).1

/-- Negated squared kernel herding error `-herdingSetErrorSq` is not lattice submodular. -/
theorem not_isSubmodular_neg_herdingSetErrorSq :
    ¬ TauCeti.IsSubmodular (-herdingSetErrorSq (featureVec HerdingNonSubmodRKHS)
      (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure)) :=
  (not_isSubmodular_of_insert_lt (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 1}) 2 (by decide)
    herdingNonSubmod_neg_errSq_lt).2

/-- Unsquared kernel herding error reduction is not diminishing-returns submodular. -/
theorem not_isDiminishingReturnsSubmodular_herdingSetErrorReduction :
    ¬ IsDiminishingReturnsSubmodular (herdingSetErrorReduction (featureVec HerdingNonSubmodRKHS)
      (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure)) :=
  (not_isSubmodular_of_insert_lt (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 1}) 2 (by decide)
    herdingNonSubmod_red_lt).1

/-- Unsquared kernel herding error reduction is not lattice submodular. -/
theorem not_isSubmodular_herdingSetErrorReduction :
    ¬ TauCeti.IsSubmodular (herdingSetErrorReduction (featureVec HerdingNonSubmodRKHS)
      (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure)) :=
  (not_isSubmodular_of_insert_lt (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 1}) 2 (by decide)
    herdingNonSubmod_red_lt).2

/-- Negated unsquared kernel herding error `-herdingSetError` is not diminishing-returns
submodular. -/
theorem not_isDiminishingReturnsSubmodular_neg_herdingSetError :
    ¬ IsDiminishingReturnsSubmodular (-herdingSetError (featureVec HerdingNonSubmodRKHS)
      (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure)) :=
  (not_isSubmodular_of_insert_lt (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 1}) 2 (by decide)
    herdingNonSubmod_neg_err_lt).1

/-- Negated unsquared kernel herding error `-herdingSetError` is not lattice submodular. -/
theorem not_isSubmodular_neg_herdingSetError :
    ¬ TauCeti.IsSubmodular (-herdingSetError (featureVec HerdingNonSubmodRKHS)
      (meanElement HerdingNonSubmodRKHS herdingNonSubmodMeasure)) :=
  (not_isSubmodular_of_insert_lt (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 1}) 2 (by decide)
    herdingNonSubmod_neg_err_lt).2

/-! ### Part C: Strictly positive definite 52-point genuine-RKHS counterexample to Prop. 2 -/

/-- Rational weighted sum $\sum_{i=0}^{49} \frac{1}{10} e_{\mathrm{inl}\,i}$ in
$\mathbb{R}^{50 + 2}$. -/
noncomputable def prop2SumInl : EuclideanSpace ℝ (Fin 50 ⊕ Bool) :=
  ∑ i : Fin 50, (1 / 10 : ℝ) • EuclideanSpace.single (Sum.inl i) (1 : ℝ)

/-- Strictly positive definite 52-point unit-diagonal feature map in $\mathbb{R}^{50 + 2}$ with
all-rational coordinates. -/
noncomputable def prop2Feature : Fin 50 ⊕ Bool → EuclideanSpace ℝ (Fin 50 ⊕ Bool)
  | Sum.inl i => EuclideanSpace.single (Sum.inl i) (1 : ℝ)
  | Sum.inr false => prop2SumInl +
      (7 / 10 : ℝ) • EuclideanSpace.single (Sum.inr false) (1 : ℝ) +
      (1 / 10 : ℝ) • EuclideanSpace.single (Sum.inr true) (1 : ℝ)
  | Sum.inr true => prop2SumInl -
      (7 / 10 : ℝ) • EuclideanSpace.single (Sum.inr false) (1 : ℝ) +
      (1 / 10 : ℝ) • EuclideanSpace.single (Sum.inr true) (1 : ℝ)

/-- Unit target mean element $\mu = \phi(\mathrm{inr}\,\mathrm{true})$. -/
noncomputable def prop2Target : EuclideanSpace ℝ (Fin 50 ⊕ Bool) := prop2Feature (Sum.inr true)

private theorem prop2Feature_inl (i : Fin 50) :
    prop2Feature (Sum.inl i) = EuclideanSpace.single (Sum.inl i) (1 : ℝ) := rfl
private theorem prop2Feature_inr_false :
    prop2Feature (Sum.inr false) = prop2SumInl +
      (7 / 10 : ℝ) • EuclideanSpace.single (Sum.inr false) (1 : ℝ) +
      (1 / 10 : ℝ) • EuclideanSpace.single (Sum.inr true) (1 : ℝ) := rfl
private theorem prop2Feature_inr_true :
    prop2Feature (Sum.inr true) = prop2SumInl -
      (7 / 10 : ℝ) • EuclideanSpace.single (Sum.inr false) (1 : ℝ) +
      (1 / 10 : ℝ) • EuclideanSpace.single (Sum.inr true) (1 : ℝ) := rfl

private theorem inner_eInl_sumInl (i : Fin 50) :
    ⟪EuclideanSpace.single (Sum.inl i) (1 : ℝ), prop2SumInl⟫_ℝ = 1 / 10 := by
  dsimp [prop2SumInl]; rw [inner_sum]; simp [real_inner_smul_right, inner_single_one]

private theorem inner_sumInl_eInr (b : Bool) :
    ⟪prop2SumInl, EuclideanSpace.single (Sum.inr b) (1 : ℝ)⟫_ℝ = 0 := by
  dsimp [prop2SumInl]; rw [sum_inner]; simp [real_inner_smul_left, inner_single_one]

private theorem inner_eInr_sumInl (b : Bool) :
    ⟪EuclideanSpace.single (Sum.inr b) (1 : ℝ), prop2SumInl⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_sumInl_eInr]

private theorem inner_sumInl_self : ⟪prop2SumInl, prop2SumInl⟫_ℝ = 1 / 2 := by
  have h_def : prop2SumInl =
      ∑ i : Fin 50, (1 / 10 : ℝ) • EuclideanSpace.single (Sum.inl i) (1 : ℝ) := rfl
  nth_rw 1 [h_def]; rw [sum_inner]
  simp only [real_inner_smul_left, inner_eInl_sumInl, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  norm_num

/-- Every point of `prop2Feature` has unit squared norm. -/
theorem prop2Feature_inner_self (u : Fin 50 ⊕ Bool) : ⟪prop2Feature u, prop2Feature u⟫_ℝ = 1 := by
  rcases u with i | (_ | _)
  · simp [prop2Feature_inl]
  · rw [prop2Feature_inr_false]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_sumInl_self, inner_sumInl_eInr, inner_eInr_sumInl, inner_single_one]
    norm_num
  · rw [prop2Feature_inr_true]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, inner_sumInl_self, inner_sumInl_eInr,
      inner_eInr_sumInl, inner_single_one]
    norm_num

private theorem prop2Feature_inner_false_true :
    ⟪prop2Feature (Sum.inr false), prop2Feature (Sum.inr true)⟫_ℝ = 1 / 50 := by
  rw [prop2Feature_inr_false, prop2Feature_inr_true]
  simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, inner_sumInl_self, inner_sumInl_eInr, inner_eInr_sumInl,
    inner_single_one]
  norm_num

/-- Every distinct pair in `prop2Feature` has inner product in $[0, 1/10]$. -/
theorem prop2Feature_offDiag_bounds {u v : Fin 50 ⊕ Bool} (huv : u ≠ v) :
    0 ≤ ⟪prop2Feature u, prop2Feature v⟫_ℝ ∧ ⟪prop2Feature u, prop2Feature v⟫_ℝ ≤ 1 / 10 := by
  rcases u with i | (_ | _) <;> rcases v with j | (_ | _)
  · have hij : i ≠ j := fun h ↦ huv (congrArg Sum.inl h)
    simp only [prop2Feature_inl, inner_single_one, Sum.inl.injEq, hij, ↓reduceIte]; norm_num
  · rw [prop2Feature_inl, prop2Feature_inr_false]
    simp only [inner_add_right, real_inner_smul_right, inner_eInl_sumInl,
      inner_single_one]; norm_num
  · rw [prop2Feature_inl, prop2Feature_inr_true]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, inner_eInl_sumInl,
      inner_single_one]; norm_num
  · rw [real_inner_comm, prop2Feature_inl, prop2Feature_inr_false]
    simp only [inner_add_right, real_inner_smul_right, inner_eInl_sumInl,
      inner_single_one]; norm_num
  · exact (huv rfl).elim
  · rw [prop2Feature_inner_false_true]; norm_num
  · rw [real_inner_comm, prop2Feature_inl, prop2Feature_inr_true]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, inner_eInl_sumInl,
      inner_single_one]; norm_num
  · rw [real_inner_comm, prop2Feature_inner_false_true]; norm_num
  · exact (huv rfl).elim

/-- The 52 feature vectors `prop2Feature` are linearly independent in $\mathbb{R}^{50 + 2}$. -/
theorem linearIndependent_prop2Feature : LinearIndependent ℝ prop2Feature := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h_inl : (∑ i : Fin 50, c (Sum.inl i) • prop2Feature (Sum.inl i)) =
      ∑ i : Fin 50, c (Sum.inl i) •
        EuclideanSpace.single (Sum.inl i : Fin 50 ⊕ Bool) (1 : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [prop2Feature_inl]
  have h_split :
      (∑ i : Fin 50, c (Sum.inl i) • EuclideanSpace.single (Sum.inl i : Fin 50 ⊕ Bool) (1 : ℝ)) +
        (c (Sum.inr true) • prop2Feature (Sum.inr true) +
          c (Sum.inr false) • prop2Feature (Sum.inr false)) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool, h_inl] at hc; exact hc
  have h_inr : ∀ b : Bool, ⟪(∑ i : Fin 50, c (Sum.inl i) •
        EuclideanSpace.single (Sum.inl i : Fin 50 ⊕ Bool) (1 : ℝ)) +
      (c (Sum.inr true) • prop2Feature (Sum.inr true) +
        c (Sum.inr false) • prop2Feature (Sum.inr false)),
      EuclideanSpace.single (Sum.inr b : Fin 50 ⊕ Bool) (1 : ℝ)⟫_ℝ = 0 := fun b ↦ by
    rw [h_split, inner_zero_left]
  have hf := h_inr false; have ht := h_inr true
  rw [inner_add_left, sum_inner, prop2Feature_inr_true, prop2Feature_inr_false] at hf ht
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
    inner_sumInl_eInr, inner_single_one] at hf ht
  norm_num at hf ht
  have hcf : c (Sum.inr false) = 0 := by linarith
  have hct : c (Sum.inr true) = 0 := by linarith
  rw [hcf, hct, zero_smul, zero_smul, add_zero, add_zero] at h_split
  intro u; rcases u with i | (_ | _)
  · have hi : ⟪∑ j : Fin 50, c (Sum.inl j) •
        EuclideanSpace.single (Sum.inl j : Fin 50 ⊕ Bool) (1 : ℝ),
        EuclideanSpace.single (Sum.inl i : Fin 50 ⊕ Bool) (1 : ℝ)⟫_ℝ = 0 := by
      rw [h_split, inner_zero_left]
    rw [sum_inner] at hi; simpa [real_inner_smul_left, inner_single_one] using hi
  · exact hcf
  · exact hct

/-- Strictly positive definite 52-point unit-diagonal Kolmogorov RKHS for Proposition 2. -/
noncomputable abbrev Prop2RKHS :=
  @Matrix.PosSemidef.KolmogorovSpace ℝ _ (Fin 50 ⊕ Bool)
    (Matrix.gram ℝ prop2Feature) (Matrix.posSemidef_gram ℝ prop2Feature)

/-- Target Dirac probability measure $\delta_{\mathrm{inr}\,\mathrm{true}}$ for Proposition 2. -/
noncomputable def prop2Measure : Measure (Fin 50 ⊕ Bool) := Measure.dirac (Sum.inr true)

/-- Unfolding characterization of `prop2Measure`. -/
theorem prop2Measure_def : prop2Measure = Measure.dirac (Sum.inr true) := by rfl

/-- Probability measure instance for `prop2Measure` (`δ_{inr true}` on `Fin 50 ⊕ Bool`). -/
instance instIsProbabilityMeasureProp2Measure : IsProbabilityMeasure prop2Measure where
  measure_univ := by
    rw [prop2Measure_def, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply]

/-- Full Gram matrix of `Prop2RKHS` is strictly positive definite. -/
theorem posDef_kernelGramMatrix_prop2RKHS_id : (kernelGramMatrix Prop2RKHS id).PosDef :=
  posDef_kolmogorovGram_id prop2Feature linearIndependent_prop2Feature

/-- Unit diagonal property `scalarKernel Prop2RKHS u u = 1`. -/
theorem scalarKernel_prop2RKHS_self (u : Fin 50 ⊕ Bool) : scalarKernel Prop2RKHS u u = 1 := by
  rw [scalarKernel_kolmogorovGram, prop2Feature_inner_self]

/-- Nonnegativity of `scalarKernel Prop2RKHS u v` for all $u, v$. -/
theorem scalarKernel_prop2RKHS_nonneg (u v : Fin 50 ⊕ Bool) : 0 ≤ scalarKernel Prop2RKHS u v := by
  rw [scalarKernel_kolmogorovGram]
  rcases eq_or_ne u v with rfl | huv
  · rw [prop2Feature_inner_self]; norm_num
  · exact (prop2Feature_offDiag_bounds huv).1

/-- Off-diagonal incoherency of `Prop2RKHS` over `Finset.univ` equals $r = 1 / 10$. -/
theorem prop2RKHS_offDiagIncoherency :
    offDiagIncoherency (scalarKernel Prop2RKHS) Finset.univ = 1 / 10 := by
  refine le_antisymm ?_ ?_
  · rw [offDiagIncoherency_le_iff _ _ (by norm_num)]
    intro u _ v _ huv
    rw [scalarKernel_prop2RKHS_self u, scalarKernel_prop2RKHS_self v,
      mul_one, Real.sqrt_one, div_one, scalarKernel_kolmogorovGram]
    have hb := prop2Feature_offDiag_bounds huv; rw [abs_of_nonneg hb.1]; exact hb.2
  · have h_le := le_offDiagIncoherency_of_mem (scalarKernel Prop2RKHS)
      (Finset.mem_univ (Sum.inl 0)) (Finset.mem_univ (Sum.inr false)) (by decide)
    rw [scalarKernel_prop2RKHS_self, scalarKernel_prop2RKHS_self,
      mul_one, Real.sqrt_one, div_one, scalarKernel_kolmogorovGram,
      prop2Feature_inl, prop2Feature_inr_false] at h_le
    simp only [inner_add_right, real_inner_smul_right, inner_eInl_sumInl, inner_single_one] at h_le
    norm_num at h_le; exact h_le

/-- The 50-element subset $B = \{\mathrm{inl}\,i : i \in \mathrm{Fin}\,50\}$. -/
def prop2CounterexampleInlSet : Finset (Fin 50 ⊕ Bool) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

private theorem prop2_gain_empty :
    bqVarianceReduction prop2Feature prop2Target (insert (Sum.inr false) ∅) -
      bqVarianceReduction prop2Feature prop2Target ∅ = 1 / 2500 := by
  rw [bqVarianceReduction_insert_sub]
  simp only [featureSpan_empty, Submodule.starProjection_bot, zero_apply, sub_zero,
    ← real_inner_self_eq_norm_sq, prop2Target, prop2Feature_inner_self, div_one]
  rw [real_inner_comm, prop2Feature_inner_false_true]; norm_num

private theorem prop2_gain_inlSet :
    bqVarianceReduction prop2Feature prop2Target
        (insert (Sum.inr false) prop2CounterexampleInlSet) -
      bqVarianceReduction prop2Feature prop2Target prop2CounterexampleInlSet = 288 / 625 := by
  let B := prop2CounterexampleInlSet
  let v : EuclideanSpace ℝ (Fin 50 ⊕ Bool) :=
    (7 / 10 : ℝ) • EuclideanSpace.single (Sum.inr false) (1 : ℝ) +
      (1 / 10 : ℝ) • EuclideanSpace.single (Sum.inr true) (1 : ℝ)
  have h_sub : prop2Feature (Sum.inr false) - prop2SumInl = v := by
    rw [prop2Feature_inr_false]; dsimp only [v]; abel
  rw [bqVarianceReduction_insert_sub]
  have h_proj : (featureSpan prop2Feature B).starProjection (prop2Feature (Sum.inr false)) =
      prop2SumInl := by
    refine (featureSpan prop2Feature B).eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
    · exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (mem_featureSpan_of_mem prop2Feature (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    · intro w hw; rw [h_sub]; rw [featureSpan_def] at hw
      induction hw using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨z, hz, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hz) with ⟨i, _, rfl⟩
        change ⟪v, prop2Feature (Sum.inl i)⟫_ℝ = 0; rw [prop2Feature_inl]
        simp only [v, inner_add_left, real_inner_smul_left, inner_single_one]; norm_num
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [inner_add_right, ih₁, ih₂, add_zero]
      | smul c y _ ih => rw [real_inner_smul_right, ih, mul_zero]
  rw [h_proj, h_sub, ← real_inner_self_eq_norm_sq, prop2Target, prop2Feature_inr_true]
  simp only [v, inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, inner_sumInl_eInr, inner_single_one]
  norm_num

/-- Counterexample to the unqualified $\epsilon < 4r$ claim for off-diagonal incoherency on
`prop2Feature` and `prop2Target`. -/
theorem not_isApproxSubmodular_four_mul_offDiagIncoherency :
    ¬ IsApproxSubmodular
      (4 * offDiagIncoherency (fun u v ↦ ⟪prop2Feature u, prop2Feature v⟫_ℝ) Finset.univ)
      (bqVarianceReduction prop2Feature prop2Target) := by
  intro hs; rw [isApproxSubmodular_def] at hs
  have h := hs (Finset.empty_subset prop2CounterexampleInlSet) (Sum.inr false)
  have hoff : offDiagIncoherency (fun u v ↦ ⟪prop2Feature u, prop2Feature v⟫_ℝ) Finset.univ =
      1 / 10 := by
    rw [← prop2RKHS_offDiagIncoherency]
    simp only [offDiagIncoherency_def, scalarKernel_kolmogorovGram]
  rw [hoff, prop2_gain_empty, prop2_gain_inlSet] at h; norm_num at h

/-- Complete strictly positive definite 52-point genuine-RKHS counterexample to Proposition 2:
`Prop2RKHS` has strictly positive definite Gram matrix,
unit diagonal $k(u, u) = 1$, nonnegative kernel entries $k(u, v) \ge 0$, probability target
`prop2Measure`, off-diagonal incoherency $r = 1/10$, and diminishing-returns violation
$288/625 - 1/2500 = 1151/2500 > 2/5 = 4r$. -/
theorem not_isApproxSubmodular_four_mul_offDiagIncoherency_rkhs :
    (kernelGramMatrix Prop2RKHS id).PosDef ∧
      (∀ u : Fin 50 ⊕ Bool, scalarKernel Prop2RKHS u u = 1) ∧
      (∀ u v : Fin 50 ⊕ Bool, 0 ≤ scalarKernel Prop2RKHS u v) ∧
      IsProbabilityMeasure prop2Measure ∧
      ¬ IsApproxSubmodular (4 * offDiagIncoherency (scalarKernel Prop2RKHS) Finset.univ)
        (bqVarianceReduction (featureVec Prop2RKHS) (meanElement Prop2RKHS prop2Measure)) := by
  refine ⟨posDef_kernelGramMatrix_prop2RKHS_id, scalarKernel_prop2RKHS_self,
    scalarKernel_prop2RKHS_nonneg, inferInstance, ?_⟩
  have _ : MeasurableSingletonClass (Fin 50 ⊕ Bool) := ⟨fun _ ↦ ⟨trivial, trivial⟩⟩
  have hoff : offDiagIncoherency (scalarKernel Prop2RKHS) Finset.univ =
      offDiagIncoherency (fun u v ↦ ⟪prop2Feature u, prop2Feature v⟫_ℝ) Finset.univ := by
    simp only [offDiagIncoherency_def, scalarKernel_kolmogorovGram]
  rw [prop2Measure_def, (kolmogorovGram_dirac_transfer prop2Feature (Sum.inr true)).1, hoff]
  exact not_isApproxSubmodular_four_mul_offDiagIncoherency

/-! ### Part D: Literal diagonal-inclusive Eq. (36) refutation and non-vacuity witnesses -/

/-- Three linearly independent feature vectors in $\mathbb{R}^3$ of squared norm $25$:
$\phi(0) = 5 e_0$, $\phi(1) = 3 e_0 + 4 e_1$, $\phi(2) = 4 e_1 + 3 e_2$. -/
noncomputable def prop2DiagFeature : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => (5 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  | 1 => (3 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
      (4 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
  | _ => (4 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) +
      (3 : ℝ) • EuclideanSpace.single 2 (1 : ℝ)

/-- Every feature vector in `prop2DiagFeature` has squared norm $25$. -/
theorem prop2DiagFeature_inner_self (i : Fin 3) :
    ⟪prop2DiagFeature i, prop2DiagFeature i⟫_ℝ = 25 := by
  fin_cases i <;>
    simp only [prop2DiagFeature, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_single_one] <;> norm_num

/-- The three feature vectors `prop2DiagFeature` are linearly independent in $\mathbb{R}^3$. -/
theorem linearIndependent_prop2DiagFeature : LinearIndependent ℝ prop2DiagFeature := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h_inner : ∀ k : Fin 3,
      ⟪∑ i : Fin 3, c i • prop2DiagFeature i, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = 0 :=
    fun k ↦ by rw [hc, inner_zero_left]
  have h0 := h_inner 0; have h1 := h_inner 1; have h2 := h_inner 2
  simp only [Fin.sum_univ_three, prop2DiagFeature, inner_add_left, real_inner_smul_left,
    inner_single_one] at h0 h1 h2
  norm_num at h0 h1 h2
  intro i
  fin_cases i
  · exact show c 0 = 0 by linarith
  · exact show c 1 = 0 by linarith
  · exact h2

/-- Strictly positive definite 3-point Kolmogorov RKHS with constant diagonal $25$. -/
noncomputable abbrev Prop2DiagRKHS :=
  @Matrix.PosSemidef.KolmogorovSpace ℝ _ (Fin 3)
    (Matrix.gram ℝ prop2DiagFeature) (Matrix.posSemidef_gram ℝ prop2DiagFeature)

/-- Target Dirac probability measure $\delta_2$ on $\mathrm{Fin}\,3$ for `Prop2DiagRKHS`. -/
noncomputable def prop2DiagMeasure : Measure (Fin 3) := Measure.dirac (2 : Fin 3)

/-- Unfolding characterization of `prop2DiagMeasure`. -/
theorem prop2DiagMeasure_def : prop2DiagMeasure = Measure.dirac (2 : Fin 3) := by rfl

/-- Probability measure instance for `prop2DiagMeasure` (`δ_2` on `Fin 3`). -/
instance instIsProbabilityMeasureProp2DiagMeasure :
    IsProbabilityMeasure prop2DiagMeasure where
  measure_univ := by
    rw [prop2DiagMeasure_def, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply]

/-- Full Gram matrix of `Prop2DiagRKHS` is strictly positive definite. -/
theorem posDef_kernelGramMatrix_prop2DiagRKHS_id : (kernelGramMatrix Prop2DiagRKHS id).PosDef :=
  posDef_kolmogorovGram_id prop2DiagFeature linearIndependent_prop2DiagFeature

/-- Constant diagonal property `scalarKernel Prop2DiagRKHS u u = 25`. -/
theorem scalarKernel_prop2DiagRKHS_self (u : Fin 3) :
    scalarKernel Prop2DiagRKHS u u = 25 := by
  rw [scalarKernel_kolmogorovGram, prop2DiagFeature_inner_self]

/-- Nonnegativity of `scalarKernel Prop2DiagRKHS u v` for all $u, v$. -/
theorem scalarKernel_prop2DiagRKHS_nonneg (u v : Fin 3) :
    0 ≤ scalarKernel Prop2DiagRKHS u v := by
  rw [scalarKernel_kolmogorovGram]
  fin_cases u <;> fin_cases v <;>
    simp only [prop2DiagFeature, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_single_one] <;> norm_num

/-- Diagonal-inclusive incoherency of `Prop2DiagRKHS` over `Finset.univ` equals $1$. -/
theorem prop2DiagRKHS_diagInclusiveIncoherency :
    diagInclusiveIncoherency (scalarKernel Prop2DiagRKHS) Finset.univ = 1 := by
  have heq : scalarKernel Prop2DiagRKHS =
      fun u v ↦ ⟪prop2DiagFeature u, prop2DiagFeature v⟫_ℝ :=
    funext fun u ↦ funext fun v ↦ scalarKernel_kolmogorovGram prop2DiagFeature u v
  rw [heq]
  refine diagInclusiveIncoherency_inner_eq_one prop2DiagFeature Finset.univ
    ⟨0, Finset.mem_univ 0, fun h0 ↦ ?_⟩
  have h := prop2DiagFeature_inner_self 0
  rw [h0, inner_zero_left] at h; norm_num at h

private theorem prop2Diag_gain_empty :
    bqVarianceReduction prop2DiagFeature (prop2DiagFeature 2) (insert 1 ∅) -
      bqVarianceReduction prop2DiagFeature (prop2DiagFeature 2) ∅ = 256 / 25 := by
  rw [bqVarianceReduction_insert_sub]
  simp only [featureSpan_empty, Submodule.starProjection_bot, zero_apply, sub_zero,
    ← real_inner_self_eq_norm_sq, prop2DiagFeature, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, inner_single_one]
  norm_num

private theorem prop2Diag_gain_singleton :
    bqVarianceReduction prop2DiagFeature (prop2DiagFeature 2) (insert 1 {0}) -
      bqVarianceReduction prop2DiagFeature (prop2DiagFeature 2) {0} = 16 := by
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 : ℝ)
  have hφ0 : prop2DiagFeature 0 = (5 : ℝ) • e0 := rfl
  have h_sub : prop2DiagFeature 1 - (3 : ℝ) • e0 = (4 : ℝ) • e1 :=
    add_sub_cancel_left ((3 : ℝ) • e0) ((4 : ℝ) • e1)
  rw [bqVarianceReduction_insert_sub]
  have h_proj : (featureSpan prop2DiagFeature {0}).starProjection (prop2DiagFeature 1) =
      (3 : ℝ) • e0 := by
    refine (featureSpan prop2DiagFeature {0}).eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
    · have hmem : (3 / 5 : ℝ) • prop2DiagFeature 0 ∈ featureSpan prop2DiagFeature {0} :=
        Submodule.smul_mem _ _
          (mem_featureSpan_of_mem prop2DiagFeature (Finset.mem_singleton_self 0))
      rwa [hφ0, smul_smul, show (3 / 5 : ℝ) * 5 = 3 by norm_num] at hmem
    · intro w hw; rw [h_sub]; rw [featureSpan_def] at hw
      induction hw using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨z, hz, rfl⟩
        rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hz) with rfl
        rw [hφ0, real_inner_smul_left, real_inner_smul_right, inner_single_one]; norm_num
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [inner_add_right, ih₁, ih₂, add_zero]
      | smul c y _ ih => rw [real_inner_smul_right, ih, mul_zero]
  rw [h_proj, h_sub, ← real_inner_self_eq_norm_sq]
  simp only [prop2DiagFeature, e1, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    inner_single_one]
  norm_num

/-- Strictly positive definite 3-point nonnegative-kernel RKHS counterexample to the literal
diagonal-inclusive incoherency approximate-submodularity bound: `Prop2DiagRKHS` has constant
diagonal $25$, diagonal-inclusive incoherency $1$, probability target `prop2DiagMeasure`, and
marginal gain jump $16 - 256/25 = 144/25 > 4 = 4 \cdot 1$. -/
theorem not_isApproxSubmodular_four_mul_diagInclusiveIncoherency_rkhs :
    (kernelGramMatrix Prop2DiagRKHS id).PosDef ∧
      (∀ u : Fin 3, scalarKernel Prop2DiagRKHS u u = 25) ∧
      (∀ u v : Fin 3, 0 ≤ scalarKernel Prop2DiagRKHS u v) ∧
      IsProbabilityMeasure prop2DiagMeasure ∧
      ¬ IsApproxSubmodular
        (4 * diagInclusiveIncoherency (scalarKernel Prop2DiagRKHS) Finset.univ)
        (bqVarianceReduction (featureVec Prop2DiagRKHS)
          (meanElement Prop2DiagRKHS prop2DiagMeasure)) := by
  refine ⟨posDef_kernelGramMatrix_prop2DiagRKHS_id, scalarKernel_prop2DiagRKHS_self,
    scalarKernel_prop2DiagRKHS_nonneg, inferInstance, ?_⟩
  rw [prop2DiagRKHS_diagInclusiveIncoherency, prop2DiagMeasure_def,
    (kolmogorovGram_dirac_transfer prop2DiagFeature 2).1]
  intro hs; rw [isApproxSubmodular_def] at hs
  have h := hs (Finset.empty_subset ({0} : Finset (Fin 3))) 1
  rw [prop2Diag_gain_empty, prop2Diag_gain_singleton] at h; norm_num at h

/-- Joint non-vacuity witness instantiating the orthogonal submodularity theorem on `FinTwoRKHS`,
the single-atom coherence bound on `BQNonSubmodRKHS`, and the greedy approximate-submodularity
bound on `BQNonSubmodRKHS` with non-degenerate positive targets. -/
theorem submodularity_bounds_nonvacuity_witness :
    ((∀ x y : Fin 2, x ≠ y →
        ⟪featureVec FinTwoRKHS x, featureVec FinTwoRKHS y⟫_ℝ = 0) ∧
      IsDiminishingReturnsSubmodular (bqVarianceReduction (featureVec FinTwoRKHS)
        (meanElement FinTwoRKHS counterexampleMeasure)) ∧
      0 < bqVarianceReduction (featureVec FinTwoRKHS)
        (meanElement FinTwoRKHS counterexampleMeasure) {0, 1}) ∧
    ((0 : ℝ) < 3 / 5 ∧
      ({0} : Finset (Fin 3)).card = 1 ∧
      (∅ : Finset (Fin 3)) ⊆ {0} ∧
      (∀ b ∈ ({0} : Finset (Fin 3)), b ≠ 1 →
        |⟪featureVec BQNonSubmodRKHS b, featureVec BQNonSubmodRKHS 1⟫_ℝ| ≤
          (3 / 5 : ℝ) * ‖featureVec BQNonSubmodRKHS b‖ * ‖featureVec BQNonSubmodRKHS 1‖) ∧
      (bqVarianceReduction (featureVec BQNonSubmodRKHS)
          (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) (insert 1 {0}) -
        bqVarianceReduction (featureVec BQNonSubmodRKHS)
          (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) {0}) -
        (bqVarianceReduction (featureVec BQNonSubmodRKHS)
            (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) (insert 1 ∅) -
          bqVarianceReduction (featureVec BQNonSubmodRKHS)
            (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) ∅) ≤
        (3 / 5 : ℝ) * ‖meanElement BQNonSubmodRKHS bqNonSubmodMeasure‖ ^ 2) ∧
    (∃ A : ℕ → Finset (Fin 3),
      A 0 = ∅ ∧ A 1 = {1} ∧ (∀ k : ℕ, A (k + 2) = {0, 1}) ∧
      ({0, 1} : Finset (Fin 3)).Nonempty ∧
      0 < bqVarianceReduction (featureVec BQNonSubmodRKHS)
        (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) {0, 1} ∧
      (0 : ℝ) ≤ 1 ∧
      bqVarianceReduction (featureVec BQNonSubmodRKHS)
        (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) ∅ = 0 ∧
      Monotone (bqVarianceReduction (featureVec BQNonSubmodRKHS)
        (meanElement BQNonSubmodRKHS bqNonSubmodMeasure)) ∧
      IsApproxSubmodular 1 (bqVarianceReduction (featureVec BQNonSubmodRKHS)
        (meanElement BQNonSubmodRKHS bqNonSubmodMeasure)) ∧
      ({0, 1} : Finset (Fin 3)).card ≤ 2 ∧
      (∀ i < 2, ∀ x ∈ ({0, 1} : Finset (Fin 3)),
        bqVarianceReduction (featureVec BQNonSubmodRKHS)
            (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) (insert x (A i)) -
          bqVarianceReduction (featureVec BQNonSubmodRKHS)
            (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) (A i) ≤
          bqVarianceReduction (featureVec BQNonSubmodRKHS)
            (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) (A (i + 1)) -
          bqVarianceReduction (featureVec BQNonSubmodRKHS)
            (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) (A i)) ∧
      (1 - (Real.exp 1)⁻¹) *
          bqVarianceReduction (featureVec BQNonSubmodRKHS)
            (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) {0, 1} - (2 : ℝ) * 1 ≤
        bqVarianceReduction (featureVec BQNonSubmodRKHS)
          (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) (A 2)) := by
  have h_orth : ∀ x y : Fin 2, x ≠ y →
      ⟪featureVec FinTwoRKHS x, featureVec FinTwoRKHS y⟫_ℝ = 0 := by
    intro x y hxy
    rw [inner_featureVec_featureVec, scalarKernel_finTwoRKHS]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hxy
  have h_submod : IsDiminishingReturnsSubmodular (bqVarianceReduction (featureVec FinTwoRKHS)
      (meanElement FinTwoRKHS counterexampleMeasure)) :=
    isDiminishingReturnsSubmodular_bqVarianceReduction_of_pairwise_inner_eq_zero _ _ h_orth
  have h_pos_two : 0 < bqVarianceReduction (featureVec FinTwoRKHS)
      (meanElement FinTwoRKHS counterexampleMeasure) {0, 1} := by
    have h0_eq : bqVarianceReduction (featureVec FinTwoRKHS)
        (meanElement FinTwoRKHS counterexampleMeasure) (insert 0 ∅) = 1 / 9 := by
      have hstep := bqVarianceReduction_insert_sub (featureVec FinTwoRKHS)
        (meanElement FinTwoRKHS counterexampleMeasure) ∅ 0
      simp only [bqVarianceReduction_empty, sub_zero, featureSpan_empty,
        Submodule.starProjection_bot, zero_apply, ← real_inner_self_eq_norm_sq,
        inner_featureVec_featureVec, scalarKernel_finTwoRKHS_self, div_one] at hstep
      rw [hstep, inner_meanElement_featureVec FinTwoRKHS
        integrable_featureVec_counterexampleMeasure 0,
        integral_scalarKernel_counterexampleMeasure 0]
      norm_num
    have hmono := bqVarianceReduction_mono (featureVec FinTwoRKHS)
      (meanElement FinTwoRKHS counterexampleMeasure)
      (by decide : (insert (0 : Fin 2) ∅ : Finset (Fin 2)) ⊆ {0, 1})
    linarith
  have h_norm_bq : ∀ u : Fin 3, ‖featureVec BQNonSubmodRKHS u‖ = 1 := fun u ↦ by
    have hsq : ‖featureVec BQNonSubmodRKHS u‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_featureVec_featureVec,
        scalarKernel_bqNonSubmodRKHS_self]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have h_coh : ∀ b ∈ ({0} : Finset (Fin 3)), b ≠ 1 →
      |⟪featureVec BQNonSubmodRKHS b, featureVec BQNonSubmodRKHS 1⟫_ℝ| ≤
        (3 / 5 : ℝ) * ‖featureVec BQNonSubmodRKHS b‖ * ‖featureVec BQNonSubmodRKHS 1‖ := by
    intro b hb _
    rcases Finset.mem_singleton.mp hb with rfl
    rw [h_norm_bq 0, h_norm_bq 1, inner_featureVec_featureVec, scalarKernel_kolmogorovGram]
    simp only [nonSubmodFeature, inner_add_right, real_inner_smul_right, inner_single_one]
    norm_num
  have h_single := bqVarianceReduction_single_atom_coherence_bound (featureVec BQNonSubmodRKHS)
    (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) (Finset.empty_subset {0}) le_rfl 1
    (by norm_num) h_coh
  have h_transfer : bqVarianceReduction (featureVec BQNonSubmodRKHS)
      (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) =
      bqVarianceReduction nonSubmodFeature nonSubmodTarget := by
    rw [bqNonSubmodMeasure_def, (kolmogorovGram_dirac_transfer nonSubmodFeature 2).1]; rfl
  have h_norm_mean : ‖meanElement BQNonSubmodRKHS bqNonSubmodMeasure‖ ^ 2 = 1 := by
    have hp : Integrable (featureVec BQNonSubmodRKHS) bqNonSubmodMeasure := Integrable.of_finite
    rw [← real_inner_self_eq_norm_sq, inner_meanElement_meanElement BQNonSubmodRKHS hp hp,
      bqNonSubmodMeasure_def, integral_dirac, integral_dirac, scalarKernel_bqNonSubmodRKHS_self]
  have h_approx : IsApproxSubmodular 1 (bqVarianceReduction (featureVec BQNonSubmodRKHS)
      (meanElement BQNonSubmodRKHS bqNonSubmodMeasure)) := by
    rw [← h_norm_mean]
    exact isApproxSubmodular_bqVarianceReduction_norm_sq _ _
  have h_val_zero : bqVarianceReduction nonSubmodFeature nonSubmodTarget {0} = 0 := by
    rcases nonSubmod_bqSetError_values with ⟨h_emp, _, h_z, _⟩
    rw [bqVarianceReduction_def, ← bqSetError_sq, ← bqSetError_sq, h_emp, h_z, sub_self]
  have h_val_one : bqVarianceReduction nonSubmodFeature nonSubmodTarget {1} = 16 / 25 := by
    have h := nonSubmod_gain_empty
    rw [bqVarianceReduction_empty, sub_zero] at h; exact h
  have h_val_pair : bqVarianceReduction nonSubmodFeature nonSubmodTarget {0, 1} = 1 := by
    have h := nonSubmod_gain_singleton
    have h10 : (insert (1 : Fin 3) {0} : Finset (Fin 3)) = {0, 1} := by decide
    rw [h10, h_val_zero, sub_zero] at h; exact h
  let A : ℕ → Finset (Fin 3)
    | 0 => ∅
    | 1 => {1}
    | _ => {0, 1}
  have h_greedy : ∀ i < 2, ∀ x ∈ ({0, 1} : Finset (Fin 3)),
      bqVarianceReduction (featureVec BQNonSubmodRKHS)
          (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) (insert x (A i)) -
        bqVarianceReduction (featureVec BQNonSubmodRKHS)
          (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) (A i) ≤
        bqVarianceReduction (featureVec BQNonSubmodRKHS)
          (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) (A (i + 1)) -
        bqVarianceReduction (featureVec BQNonSubmodRKHS)
          (meanElement BQNonSubmodRKHS bqNonSubmodMeasure) (A i) := by
    rw [h_transfer]
    intro i hi x hx
    have hi_cases : i = 0 ∨ i = 1 := by omega
    have hx_cases : x = 0 ∨ x = 1 := by simpa using hx
    rcases hi_cases with rfl | rfl <;> rcases hx_cases with rfl | rfl
    · change bqVarianceReduction nonSubmodFeature nonSubmodTarget {0} -
          bqVarianceReduction nonSubmodFeature nonSubmodTarget ∅ ≤
        bqVarianceReduction nonSubmodFeature nonSubmodTarget {1} -
          bqVarianceReduction nonSubmodFeature nonSubmodTarget ∅
      rw [h_val_zero, h_val_one, bqVarianceReduction_empty]; norm_num
    · exact le_rfl
    · have h01 : (insert (0 : Fin 3) {1} : Finset (Fin 3)) = {0, 1} := by decide
      change bqVarianceReduction nonSubmodFeature nonSubmodTarget (insert 0 {1}) -
          bqVarianceReduction nonSubmodFeature nonSubmodTarget {1} ≤
        bqVarianceReduction nonSubmodFeature nonSubmodTarget {0, 1} -
          bqVarianceReduction nonSubmodFeature nonSubmodTarget {1}
      rw [h01]
    · have h11 : (insert (1 : Fin 3) {1} : Finset (Fin 3)) = {1} := by decide
      change bqVarianceReduction nonSubmodFeature nonSubmodTarget (insert 1 {1}) -
          bqVarianceReduction nonSubmodFeature nonSubmodTarget {1} ≤
        bqVarianceReduction nonSubmodFeature nonSubmodTarget {0, 1} -
          bqVarianceReduction nonSubmodFeature nonSubmodTarget {1}
      rw [h11, h_val_one, h_val_pair]; norm_num
  have h_bound := greedy_approx_submodular_bound (by norm_num : (0 : ℝ) ≤ 1)
    (bqVarianceReduction_empty _ _) (bqVarianceReduction_mono _ _) h_approx A rfl
    ({0, 1} : Finset (Fin 3)) (by decide : ({0, 1} : Finset (Fin 3)).card ≤ 2) h_greedy
  refine ⟨⟨h_orth, h_submod, h_pos_two⟩,
    ⟨by norm_num, rfl, Finset.empty_subset _, h_coh, h_single⟩,
    ⟨A, rfl, rfl, fun _ ↦ rfl, ⟨0, by decide⟩, ?_, by norm_num, bqVarianceReduction_empty _ _,
      bqVarianceReduction_mono _ _, h_approx, by decide, h_greedy, h_bound⟩⟩
  rw [h_transfer, h_val_pair]; norm_num

end Papers.arxiv_1204_1664

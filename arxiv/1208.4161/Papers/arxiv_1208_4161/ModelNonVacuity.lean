module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojing Shen, Pramod K. Varshney, Yunmin
   Zhu, "Robust Distributed Maximum Likelihood Estimation with Dependent Quantized Data",
   arXiv:1208.4161 (v3), https://arxiv.org/abs/1208.4161v3. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1208_4161.NonVacuityModel
public import Papers.arxiv_1208_4161.QuantizedEfficiency

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Witnesses for Bounded and Unbounded Parameter Domains

This module instantiates the full regularity, Fisher non-degeneracy, Cramér–Rao, and asymptotic
normality theorems on:

1. the explicit `d = 2, L = 2, J = 2` dependent bivariate continuous-density quantized-sensor model
   defined in `NonVacuityModel.lean`, verifying joint satisfiability of every hypothesis in
   `CasellaBergerRegularity`, `MultiQuantizerRegularity`, `discreteCramerRao_single_le`,
   `discreteCramerRao_le`, `singleQuantizerMLE_quantized_asymptoticNormality`, and
   `robustMLE_quantized_asymptoticNormality`; and
2. an explicit `d = 1` binary logistic model on the unbounded parameter space
   $\Theta = \mathbb{R}^1 = \mathrm{Set.univ}$ (`¬ IsCompact Θ`), instantiating
   `exists_asymptoticallyNormal_singleQuantizerMLE` and `exists_asymptoticallyNormal_robustMLE`.

## Main declarations

- `Papers.arxiv_1208_4161.dep_casellaBergerRegularity`,
  `Papers.arxiv_1208_4161.dep_multiQuantizerRegularity`
- `Papers.arxiv_1208_4161.dep_fisherMatrix0_eq`,
  `Papers.arxiv_1208_4161.dep_fisherMatrix0_posDef`,
  `Papers.arxiv_1208_4161.dep_weightedFisher_posDef`
- `Papers.arxiv_1208_4161.dep_discreteCramerRao_single_witness`,
  `Papers.arxiv_1208_4161.dep_discreteCramerRao_witness`
- `Papers.arxiv_1208_4161.dep_singleQuantizerMLE_nonVacuity`,
  `Papers.arxiv_1208_4161.dep_robustMLE_nonVacuity`
- `Papers.arxiv_1208_4161.univ_unbounded_singleQuantizerMLE_nonVacuity`,
  `Papers.arxiv_1208_4161.univ_unbounded_robustMLE_nonVacuity`

## Source correspondence

- Supporting joint non-vacuity instantiation for Sections 2–3 of `Auto_single_MLE.tex`
  (`arXiv:1208.4161v3`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators Matrix

namespace Papers.arxiv_1208_4161

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-! ### 1. Regularity and Fisher Information Non-Degeneracy -/

section ModelRegularity

private lemma continuousAt_thirdPartialDeriv_log {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hcd4 : ContDiffAt ℝ 4 f θ) (hpos : 0 < f θ)
    (a b c : Fin d) :
    ContinuousAt (fun θ' ↦
      partialDeriv a (fun θ'' ↦ secondPartialDeriv b c (fun θ''' ↦ Real.log (f θ''')) θ'') θ')
      θ := by
  have hlog4 : ContDiffAt ℝ 4 (fun θ''' ↦ Real.log (f θ''')) θ := hcd4.log hpos.ne'
  have hpd_c : ContDiffAt ℝ 3 (fun θ'' ↦ partialDeriv c (fun θ''' ↦ Real.log (f θ''')) θ'') θ := by
    have hf : ContDiffAt ℝ 3 (fderiv ℝ (fun θ''' ↦ Real.log (f θ'''))) θ :=
      hlog4.fderiv_right (by decide)
    have hev : (fun θ'' ↦ partialDeriv c (fun θ''' ↦ Real.log (f θ''')) θ'') =
        fun θ'' ↦ fderiv ℝ (fun θ''' ↦ Real.log (f θ''')) θ'' (EuclideanSpace.single c 1) := by
      ext θ''; exact partialDeriv_def c _ θ''
    rw [hev]
    exact hf.clm_apply contDiffAt_const
  have hpd_bc : ContDiffAt ℝ 2
      (fun θ'' ↦ secondPartialDeriv b c (fun θ''' ↦ Real.log (f θ''')) θ'') θ := by
    have hf : ContDiffAt ℝ 2
        (fderiv ℝ (fun θ'' ↦ partialDeriv c (fun θ''' ↦ Real.log (f θ''')) θ'')) θ :=
      hpd_c.fderiv_right (by decide)
    have hev : (fun θ'' ↦ secondPartialDeriv b c (fun θ''' ↦ Real.log (f θ''')) θ'') =
        fun θ'' ↦ fderiv ℝ (fun θ'' ↦ partialDeriv c (fun θ''' ↦ Real.log (f θ''')) θ'') θ''
          (EuclideanSpace.single b 1) := by
      ext θ''; rw [secondPartialDeriv_def, partialDeriv_def]
    rw [hev]
    exact hf.clm_apply contDiffAt_const
  have hpd_abc : ContDiffAt ℝ 1
      (fun θ' ↦ partialDeriv a
        (fun θ'' ↦ secondPartialDeriv b c (fun θ''' ↦ Real.log (f θ''')) θ'') θ') θ := by
    have hf : ContDiffAt ℝ 1
        (fderiv ℝ (fun θ'' ↦ secondPartialDeriv b c (fun θ''' ↦ Real.log (f θ''')) θ'')) θ :=
      hpd_bc.fderiv_right (by decide)
    have hev : (fun θ' ↦ partialDeriv a
          (fun θ'' ↦ secondPartialDeriv b c (fun θ''' ↦ Real.log (f θ''')) θ'') θ') =
        fun θ' ↦ fderiv ℝ (fun θ'' ↦ secondPartialDeriv b c (fun θ''' ↦ Real.log (f θ''')) θ'')
          θ' (EuclideanSpace.single a 1) := by
      ext θ'; exact partialDeriv_def a _ θ'
    rw [hev]
    exact hf.clm_apply contDiffAt_const
  exact hpd_abc.continuousAt

private lemma dep_thirdDeriv_bound_exists :
    ∃ r > (0 : ℝ), ∃ M : Fin 2 → (Fin 2 → Fin 2) → ℝ, Metric.ball depTheta0 r ⊆ interior depDomain ∧
      ∀ θ ∈ Metric.ball depTheta0 r, ∀ j : Fin 2, ∀ u : Fin 2 → Fin 2, ∀ a b c : Fin 2,
        |partialDeriv a (fun θ' ↦
          secondPartialDeriv b c (fun θ'' ↦
            Real.log (quantizedPmf depJointDensity (depQuantizer j) θ'' u)) θ') θ| ≤ M j u := by
  have hcomp : IsCompact depDomain := by
    rw [depDomain_def]; exact isCompact_closedBall depTheta0 (1 / 4)
  have hne : depDomain.Nonempty := by
    rw [depDomain_def]; exact ⟨depTheta0, Metric.mem_closedBall_self (by norm_num)⟩
  have hball_sub : Metric.ball depTheta0 (1 / 4) ⊆ interior depDomain := by
    rw [depDomain_def]
    exact Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall
  have h_each : ∀ (j : Fin 2) (u : Fin 2 → Fin 2) (a b c : Fin 2), ∃ C : ℝ, ∀ θ ∈ depDomain,
      |partialDeriv a (fun θ' ↦
        secondPartialDeriv b c (fun θ'' ↦
          Real.log (quantizedPmf depJointDensity (depQuantizer j) θ'' u)) θ') θ| ≤ C := by
    intro j u a b c
    have hcont : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        |partialDeriv a (fun θ' ↦
          secondPartialDeriv b c (fun θ'' ↦
            Real.log (quantizedPmf depJointDensity (depQuantizer j) θ'' u)) θ') θ|)
        depDomain := fun θ hθ ↦
      ((continuousAt_thirdPartialDeriv_log ((depPmf_contDiff j u).contDiffAt)
        (depPmf_pos j hθ u) a b c).abs).continuousWithinAt
    obtain ⟨θ_max, _, hmax⟩ := hcomp.exists_isMaxOn hne hcont
    exact ⟨_, fun θ hθ ↦ isMaxOn_iff.mp hmax θ hθ⟩
  choose C hC using h_each
  let M : Fin 2 → (Fin 2 → Fin 2) → ℝ := fun j u ↦
    ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, max (C j u a b c) 0
  refine ⟨1 / 4, by norm_num, M, hball_sub, fun θ hθ j u a b c ↦ ?_⟩
  have hmem : θ ∈ depDomain := by
    rw [depDomain_def]; exact Metric.ball_subset_closedBall hθ
  calc |partialDeriv a (fun θ' ↦
          secondPartialDeriv b c (fun θ'' ↦
            Real.log (quantizedPmf depJointDensity (depQuantizer j) θ'' u)) θ') θ|
      ≤ max (C j u a b c) 0 := (hC j u a b c θ hmem).trans (le_max_left _ _)
    _ ≤ ∑ c' : Fin 2, max (C j u a b c') 0 :=
        Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ c)
    _ ≤ ∑ b' : Fin 2, ∑ c' : Fin 2, max (C j u a b' c') 0 :=
        Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
          (Finset.mem_univ b)
    _ ≤ M j u :=
        Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (Finset.mem_univ a)

/-- Instantiation of `CasellaBergerRegularity` on the dependent bivariate model with quantizer
`depQuantizer 0`. -/
theorem dep_casellaBergerRegularity :
    CasellaBergerRegularity depDomain
      (quantizedPmf depJointDensity (depQuantizer 0)) depTheta0 := by
  obtain ⟨r, hr, M, hsub, hbound⟩ := dep_thirdDeriv_bound_exists
  exact casellaBergerRegularity_quantizedPmf
    (by
      rw [depDomain_def]
      exact Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)))
    (depQuantizer_measurable 0)
    (fun θ hθ u ↦ depPmf_pos 0 hθ u)
    (fun θ _ ↦ depJointDensity_integrable θ)
    (fun θ _ ↦ depJointDensity_integral_eq_one θ)
    (fun _ _ _ _ hne ↦ depPmf0_identifiable hne)
    ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun u ↦ (depPmf_contDiff 0 u).contDiffOn.of_le
      (by decide)⟩
    ⟨r, hr, M 0, hsub, fun θ hθ u a b c ↦ hbound θ hθ 0 u a b c⟩

/-- Instantiation of `MultiQuantizerRegularity` on the dependent bivariate model across the
$J = 2$ quantizers `depQuantizer 0`, `depQuantizer 1` with weights `depWeights`. -/
theorem dep_multiQuantizerRegularity :
    MultiQuantizerRegularity depDomain
      (fun j ↦ quantizedPmf depJointDensity (depQuantizer j)) depWeights depTheta0 := by
  obtain ⟨r, hr, M, hsub, hbound⟩ := dep_thirdDeriv_bound_exists
  exact multiQuantizerRegularity_quantizedPmf
    (by
      rw [depDomain_def]
      exact Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)))
    (fun _ ↦ by rw [depWeights_def]; norm_num)
    (by simp [depWeights_def])
    depQuantizer_measurable
    (fun j θ hθ u ↦ depPmf_pos j hθ u)
    (fun θ _ ↦ depJointDensity_integrable θ)
    (fun θ _ ↦ depJointDensity_integral_eq_one θ)
    (fun _ _ _ _ hne ↦ ⟨0, by rw [depWeights_def]; norm_num, depPmf0_identifiable hne⟩)
    ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun j u ↦ (depPmf_contDiff j u).contDiffOn.of_le
      (by decide)⟩
    ⟨r, hr, M, hsub, hbound⟩

private lemma hasFDerivAt_affine_pmf (c₀ c₁ c₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ c₀ + θ' 0 * c₁ + θ' 1 * c₂)
      (c₁ • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) +
        c₂ • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1)) θ := by
  have h0 : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ θ' 0 * c₁)
      (c₁ • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0)) θ := by
    have hp := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := θ)
    simpa [mul_comm, smul_eq_mul] using hp.mul_const c₁
  have h1 : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ θ' 1 * c₂)
      (c₂ • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1)) θ := by
    have hp := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := θ)
    simpa [mul_comm, smul_eq_mul] using hp.mul_const c₂
  simpa only [zero_add, add_assoc] using ((hasFDerivAt_const c₀ θ).fun_add h0).fun_add h1

private lemma partialDeriv_affine_0 {c₀ c₁ c₂ : ℝ} (θ : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 0 (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ c₀ + θ' 0 * c₁ + θ' 1 * c₂) θ = c₁ := by
  rw [partialDeriv_def, (hasFDerivAt_affine_pmf c₀ c₁ c₂ θ).fderiv]
  simp [PiLp.proj_apply]

private lemma partialDeriv_affine_1 {c₀ c₁ c₂ : ℝ} (θ : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 1 (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ c₀ + θ' 0 * c₁ + θ' 1 * c₂) θ = c₂ := by
  rw [partialDeriv_def, (hasFDerivAt_affine_pmf c₀ c₁ c₂ θ).fderiv]
  simp [PiLp.proj_apply]

private lemma scoreVec_dep0 (u : Fin 2 → Fin 2) (a : Fin 2) :
    scoreVec (quantizedPmf depJointDensity (depQuantizer 0)) depTheta0 u a =
      (quantizedPmf depJointDensity (depQuantizer 0) depTheta0 u)⁻¹ *
        (match a with
         | 0 => (if u 0 = 0 then (-1 / 4 : ℝ) else 1 / 4) * (1 / 2)
         | 1 => (if u 0 = 0 then (-1 / 4 : ℝ) else 1 / 4) *
             (if u 1 = 0 then (-1 / 4 : ℝ) else 1 / 4)) := by
  have hpos : 0 < quantizedPmf depJointDensity (depQuantizer 0) depTheta0 u :=
    depPmf_pos 0 (by rw [depDomain_def]; exact Metric.mem_closedBall_self (by norm_num)) u
  have hdiff : DifferentiableAt ℝ
      (fun θ ↦ quantizedPmf depJointDensity (depQuantizer 0) θ u) depTheta0 :=
    (depPmf_contDiff 0 u).differentiable (by decide) depTheta0
  rw [scoreVec_apply, partialDeriv_def, (hdiff.hasFDerivAt.log hpos.ne').fderiv,
    smul_apply, smul_eq_mul, ← partialDeriv_def]
  congr 1
  simp_rw [quantizedPmf_depQuantizer_zero]
  rcases fin_two_cases a with rfl | rfl
  · exact partialDeriv_affine_0 depTheta0
  · exact partialDeriv_affine_1 depTheta0

/-- Exact diagonal Fisher information matrix $\mathrm{diag}(64/255, 16/255)$ of quantizer group `0`
at $\theta^* = (0, 1/4)$. -/
theorem dep_fisherMatrix0_eq :
    discreteFisherMatrix (quantizedPmf depJointDensity (depQuantizer 0)) depTheta0 =
      Matrix.diagonal ![64 / 255, 16 / 255] := by
  have hsum_u : ∀ g : (Fin 2 → Fin 2) → ℝ,
      (∑ u : Fin 2 → Fin 2, g u) = g ![0, 0] + g ![0, 1] + g ![1, 0] + g ![1, 1] := by
    intro g
    let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
      { toFun := fun p ↦ ![p.1, p.2]
        invFun := fun u ↦ (u 0, u 1)
        left_inv := fun ⟨a, b⟩ ↦ by simp
        right_inv := fun u ↦ by ext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv e (fun p ↦ g ![p.1, p.2]) g (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp [Fin.sum_univ_two]
    ring
  have hp00 : quantizedPmf depJointDensity (depQuantizer 0) depTheta0 ![0, 0] = 17 / 64 := by
    simp [quantizedPmf_depQuantizer_zero, depTheta0_def]; norm_num
  have hp01 : quantizedPmf depJointDensity (depQuantizer 0) depTheta0 ![0, 1] = 15 / 64 := by
    simp [quantizedPmf_depQuantizer_zero, depTheta0_def]; norm_num
  have hp10 : quantizedPmf depJointDensity (depQuantizer 0) depTheta0 ![1, 0] = 15 / 64 := by
    simp [quantizedPmf_depQuantizer_zero, depTheta0_def]; norm_num
  have hp11 : quantizedPmf depJointDensity (depQuantizer 0) depTheta0 ![1, 1] = 17 / 64 := by
    simp [quantizedPmf_depQuantizer_zero, depTheta0_def]; norm_num
  ext a b
  rw [discreteFisherMatrix_apply, hsum_u]
  simp only [scoreVec_dep0]
  rcases fin_two_cases a with rfl | rfl <;>
    rcases fin_two_cases b with rfl | rfl <;>
    simp only [hp00, hp01, hp10, hp11, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Matrix.diagonal_apply, one_ne_zero, ↓reduceIte] <;>
    norm_num

/-- Strict positive definiteness of the single-quantizer Fisher information matrix at $\theta^*$. -/
theorem dep_fisherMatrix0_posDef :
    (discreteFisherMatrix (quantizedPmf depJointDensity (depQuantizer 0)) depTheta0).PosDef := by
  rw [dep_fisherMatrix0_eq, Matrix.posDef_diagonal_iff]
  intro i
  rcases fin_two_cases i with rfl | rfl <;> norm_num

/-- Strict positive definiteness of the weighted $J = 2$ Fisher information matrix at
$\theta^*$. -/
theorem dep_weightedFisher_posDef :
    (weightedFisherMatrix depWeights
      (fun j ↦ discreteFisherMatrix (quantizedPmf depJointDensity (depQuantizer j))
        depTheta0)).PosDef :=
  weightedFisherMatrix_posDef
    (fun _ ↦ by rw [depWeights_def]; norm_num)
    (fun j ↦ discreteFisherMatrix_posSemidef (fun u ↦
      (depPmf_pos j (by rw [depDomain_def]; exact Metric.mem_closedBall_self (by norm_num)) u).le))
    (j₀ := 0)
    (by rw [depWeights_def]; norm_num)
    dep_fisherMatrix0_posDef

end ModelRegularity

/-! ### 2. Joint Non-Vacuity of Cramér–Rao and Asymptotic Normality Theorems -/

section NonVacuityWitnesses

private lemma depUnbiased_eq (θ : EuclideanSpace ℝ (Fin 2)) (a : Fin 2) :
    ∑ u : Fin 2 → Fin 2,
      quantizedPmf depJointDensity (depQuantizer 0) θ u * depUnbiasedEstimator u a = θ a := by
  let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun u ↦ (u 0, u 1)
      left_inv := fun ⟨x, y⟩ ↦ by simp
      right_inv := fun u ↦ by ext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun p ↦
    quantizedPmf depJointDensity (depQuantizer 0) θ ![p.1, p.2] *
      depUnbiasedEstimator ![p.1, p.2] a) _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  rcases fin_two_cases a with rfl | rfl <;>
    simp [Fin.sum_univ_two, quantizedPmf_depQuantizer_zero, depUnbiasedEstimator_def] <;>
    ring

/-- Joint non-vacuity witness for `discreteCramerRao_single_le` on `depJointDensity` and
`depQuantizer 0` with the exact finite-sample unbiased estimator `depUnbiasedEstimator`. -/
theorem dep_discreteCramerRao_single_witness (v : Fin 2 → ℝ) :
    let f0 := quantizedPmf depJointDensity (depQuantizer 0)
    let P : Measure (Fin 2 → Fin 2) :=
      ∑ u : Fin 2 → Fin 2, ENNReal.ofReal (f0 depTheta0 u) • Measure.dirac u
    IsProbabilityMeasure P ∧
      v ⬝ᵥ ((discreteFisherMatrix f0 depTheta0)⁻¹ *ᵥ v) ≤
        ∫ u, (v ⬝ᵥ fun a ↦ depUnbiasedEstimator u a - depTheta0 a) ^ 2 ∂P := by
  let f0 := quantizedPmf depJointDensity (depQuantizer 0)
  let P : Measure (Fin 2 → Fin 2) :=
    ∑ u : Fin 2 → Fin 2, ENNReal.ofReal (f0 depTheta0 u) • Measure.dirac u
  have hpos : ∀ u, 0 < f0 depTheta0 u := fun u ↦
    depPmf_pos 0 (by rw [depDomain_def]; exact Metric.mem_closedBall_self (by norm_num)) u
  have hsum : ∀ θ : EuclideanSpace ℝ (Fin 2), ∑ u : Fin 2 → Fin 2, f0 θ u = 1 := fun θ ↦
    sum_quantizedPmf_eq_one (depQuantizer_measurable 0) (depJointDensity_integrable θ)
      (depJointDensity_integral_eq_one θ)
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have hsum_apply : ∀ t : Finset (Fin 2 → Fin 2),
        (∑ u ∈ t, ENNReal.ofReal (f0 depTheta0 u) • Measure.dirac u) Set.univ =
          ∑ u ∈ t, (ENNReal.ofReal (f0 depTheta0 u) • Measure.dirac u) Set.univ := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
    dsimp [P]
    rw [hsum_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ (hpos u).le), hsum depTheta0, ENNReal.ofReal_one]
  have hP_law : ∀ u : Fin 2 → Fin 2, P {u} = ENNReal.ofReal (f0 depTheta0 u) := fun u ↦ by
    have hsum_apply : ∀ t : Finset (Fin 2 → Fin 2),
        (∑ v' ∈ t, ENNReal.ofReal (f0 depTheta0 v') • Measure.dirac v') {u} =
          ∑ v' ∈ t, (ENNReal.ofReal (f0 depTheta0 v') • Measure.dirac v') {u} := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
    dsimp [P]
    rw [hsum_apply, Finset.sum_eq_single u]
    · simp [Measure.dirac_apply' _ (measurableSet_singleton u)]
    · intro v' _ hvu
      simp [Measure.dirac_apply' _ (measurableSet_singleton u), hvu.symm]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  refine ⟨hP_prob, ?_⟩
  exact discreteCramerRao_single_le P hP_law hpos (Eventually.of_forall hsum)
    (fun u ↦ (depPmf_contDiff 0 u).differentiable (by decide) depTheta0)
    (Eventually.of_forall depUnbiased_eq) dep_fisherMatrix0_posDef v

/-- Joint non-vacuity witness for the multi-group `discreteCramerRao_le` bound with $J = 2$ groups
of size `N = ![1, 1]`. -/
theorem dep_discreteCramerRao_witness (v : Fin 2 → ℝ) :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → (Fin 2 → Fin 2) → ℝ :=
      fun j ↦ quantizedPmf depJointDensity (depQuantizer j)
    let N : Fin 2 → ℕ := fun _ ↦ 1
    let P := multiGroupMeasure f N depTheta0
    let T : ((j : Fin 2) → Fin (N j) → (Fin 2 → Fin 2)) → Fin 2 → ℝ :=
      fun ω ↦ depUnbiasedEstimator (ω 0 0)
    IsProbabilityMeasure P ∧
      v ⬝ᵥ ((∑ j : Fin 2, (N j : ℝ) • discreteFisherMatrix (f j) depTheta0)⁻¹ *ᵥ v) ≤
        ∫ ω, (v ⬝ᵥ fun a ↦ T ω a - depTheta0 a) ^ 2 ∂P := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → (Fin 2 → Fin 2) → ℝ :=
    fun j ↦ quantizedPmf depJointDensity (depQuantizer j)
  let N : Fin 2 → ℕ := fun _ ↦ 1
  let P := multiGroupMeasure f N depTheta0
  let T : ((j : Fin 2) → Fin (N j) → (Fin 2 → Fin 2)) → Fin 2 → ℝ :=
    fun ω ↦ depUnbiasedEstimator (ω 0 0)
  have hpos : ∀ j u, 0 < f j depTheta0 u := fun j u ↦
    depPmf_pos j (by rw [depDomain_def]; exact Metric.mem_closedBall_self (by norm_num)) u
  have hsum : ∀ j (θ : EuclideanSpace ℝ (Fin 2)), ∑ u : Fin 2 → Fin 2, f j θ u = 1 :=
    fun j θ ↦ sum_quantizedPmf_eq_one (depQuantizer_measurable j)
      (depJointDensity_integrable θ) (depJointDensity_integral_eq_one θ)
  have hP_prob : IsProbabilityMeasure P :=
    isProbabilityMeasure_multiGroupMeasure (fun j u ↦ (hpos j u).le) (fun j ↦ hsum j depTheta0)
  have hP_law : ∀ j n u, P {ω | ω j n = u} = ENNReal.ofReal (f j depTheta0 u) :=
    multiGroupMeasure_coord_eq (fun j u ↦ (hpos j u).le) (fun j ↦ hsum j depTheta0)
  have hP_indep : iIndepFun (fun (p : (j : Fin 2) × Fin (N j)) ω ↦ ω p.1 p.2) P :=
    iIndepFun_multiGroupMeasure (fun j u ↦ (hpos j u).le) (fun j ↦ hsum j depTheta0)
  have hT_unb : ∀ θ : EuclideanSpace ℝ (Fin 2), ∀ a : Fin 2,
      (∑ ω : (j : Fin 2) → Fin (N j) → (Fin 2 → Fin 2),
        (∏ j, ∏ n, f j θ (ω j n)) * T ω a) = θ a := by
    intro θ a
    let e : ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) ≃
        ((j : Fin 2) → Fin (N j) → (Fin 2 → Fin 2)) :=
      { toFun := fun p j _ ↦ if j = 0 then p.1 else p.2
        invFun := fun ω ↦ (ω 0 0, ω 1 0)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ω ↦ by ext j n; fin_cases j <;> simp [Fin.eq_zero n] }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hsplit : ∀ x y : Fin 2 → Fin 2,
        (∏ j : Fin 2, ∏ n : Fin (N j), f j θ (e (x, y) j n)) * T (e (x, y)) a =
          (f 0 θ x * depUnbiasedEstimator x a) * f 1 θ y := fun x y ↦ by
      dsimp [N, e, T]
      rw [Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
      simp only [↓reduceIte, one_ne_zero]
      ring
    simp_rw [hsplit, ← Finset.mul_sum, hsum 1 θ, mul_one]
    exact depUnbiased_eq θ a
  have hI_pd : (∑ j : Fin 2, (N j : ℝ) • discreteFisherMatrix (f j) depTheta0).PosDef := by
    have hpsd1 : (discreteFisherMatrix (f 1) depTheta0).PosSemidef :=
      discreteFisherMatrix_posSemidef fun u ↦ (hpos 1 u).le
    rw [Fin.sum_univ_two]
    simpa [N] using dep_fisherMatrix0_posDef.add_posSemidef hpsd1
  exact ⟨hP_prob, discreteCramerRao_le N P hP_law hP_indep hpos
    (fun j ↦ Eventually.of_forall (hsum j))
    (fun j u ↦ (depPmf_contDiff j u).differentiable (by decide) depTheta0)
    (Eventually.of_forall hT_unb) hI_pd v⟩

private noncomputable def argmaxOnCompact (L : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hcont : ContinuousOn L depDomain) : EuclideanSpace ℝ (Fin 2) :=
  Classical.choose (by
    have hcomp : IsCompact depDomain := by
      rw [depDomain_def]; exact isCompact_closedBall depTheta0 (1 / 4)
    have hne : depDomain.Nonempty := by
      rw [depDomain_def]; exact ⟨depTheta0, Metric.mem_closedBall_self (by norm_num)⟩
    exact hcomp.exists_isMaxOn hne hcont)

private lemma argmaxOnCompact_spec (L : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hcont : ContinuousOn L depDomain) :
    argmaxOnCompact L hcont ∈ depDomain ∧ IsMaxOn L depDomain (argmaxOnCompact L hcont) :=
  Classical.choose_spec (by
    have hcomp : IsCompact depDomain := by
      rw [depDomain_def]; exact isCompact_closedBall depTheta0 (1 / 4)
    have hne : depDomain.Nonempty := by
      rw [depDomain_def]; exact ⟨depTheta0, Metric.mem_closedBall_self (by norm_num)⟩
    exact hcomp.exists_isMaxOn hne hcont)

private lemma contDiff_avgLogLik (J : ℕ)
    (f : Fin J → EuclideanSpace ℝ (Fin 2) → (Fin 2 → Fin 2) → ℝ)
    (hf_pos : ∀ j, ∀ θ ∈ depDomain, ∀ u, 0 < f j θ u)
    (hf_cd : ∀ j u, ContDiff ℝ 4 (f j · u))
    (N : Fin J → ℕ) (u_all : ∀ j : Fin J, Fin (N j) → (Fin 2 → Fin 2)) :
    ContinuousOn (avgMultiLogLikelihood f N u_all) depDomain := by
  have hfun : avgMultiLogLikelihood f N u_all =
      fun θ' ↦ ((∑ j : Fin J, N j : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin J, ∑ n : Fin (N j), Real.log (f j θ' (u_all j n)) := by
    ext θ'; simp [avgMultiLogLikelihood_def, multiLogLikelihood_def, singleLogLikelihood_def]
  rw [hfun]
  refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ ↦
    continuousOn_finsetSum Finset.univ fun n _ ↦ ?_)
  exact (hf_cd j (u_all j n)).continuous.continuousOn.log fun θ' hθ' ↦ (hf_pos j θ' hθ' _).ne'

/-- **Joint non-vacuity witness for Lemma 1 (`singleQuantizerMLE_quantized_asymptoticNormality`)**:
constructs an explicit probability sequence `(Ω, P)`, sample projection `U`, measurable exact
global MLE `θ_hat`, and limiting Gaussian target `Y` jointly satisfying every hypothesis (and
conclusion) of `singleQuantizerMLE_quantized_asymptoticNormality` on `depJointDensity` and
`depQuantizer 0`. -/
theorem dep_singleQuantizerMLE_nonVacuity :
    let p := depJointDensity
    let I := depQuantizer 0
    let f := quantizedPmf p I
    let Ω := fun m : ℕ ↦ (j : Fin 1) → Fin (m + 1) → (Fin 2 → Fin 2)
    let P : (m : ℕ) → Measure (Ω m) := fun m ↦
      multiGroupMeasure (fun _ : Fin 1 ↦ f) (fun _ ↦ m + 1) depTheta0
    ∃ hP : (∀ m, IsProbabilityMeasure (P m)), let _ := hP
    ∃ θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin 2),
      (∀ m, AEMeasurable (θ_hat m) (P m)) ∧
      (∀ m ω, θ_hat m ω ∈ depDomain) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun m ↦ (P m).real {ω | ε ≤ dist (θ_hat m ω) depTheta0}) atTop (𝓝 0)) ∧
      TendstoInDistribution (fun m ω ↦ Real.sqrt ((m + 1 : ℕ) : ℝ) • (θ_hat m ω - depTheta0))
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) P
        (multivariateGaussian 0 (discreteFisherMatrix f depTheta0)⁻¹) := by
  let p := depJointDensity
  let I := depQuantizer 0
  let f := quantizedPmf p I
  let Ω := fun m : ℕ ↦ (j : Fin 1) → Fin (m + 1) → (Fin 2 → Fin 2)
  let P : (m : ℕ) → Measure (Ω m) := fun m ↦
    multiGroupMeasure (fun _ : Fin 1 ↦ f) (fun _ ↦ m + 1) depTheta0
  let U : ∀ m, Ω m → Fin (m + 1) → (Fin 2 → Fin 2) := fun _ ω n ↦ ω 0 n
  have hpos : ∀ θ ∈ depDomain, ∀ u, 0 < f θ u := fun θ hθ u ↦ depPmf_pos 0 hθ u
  have hsum : ∀ θ : EuclideanSpace ℝ (Fin 2), ∑ u : Fin 2 → Fin 2, f θ u = 1 := fun θ ↦
    sum_quantizedPmf_eq_one (depQuantizer_measurable 0) (depJointDensity_integrable θ)
      (depJointDensity_integral_eq_one θ)
  have hmem0 : depTheta0 ∈ depDomain := by
    rw [depDomain_def]; exact Metric.mem_closedBall_self (by norm_num)
  have hP_prob : ∀ m, IsProbabilityMeasure (P m) := fun m ↦
    isProbabilityMeasure_multiGroupMeasure
      (fun _ u ↦ (hpos depTheta0 hmem0 u).le)
      (fun _ ↦ hsum depTheta0)
  let _ := hP_prob
  have hcont : ∀ m (ω : Ω m),
      ContinuousOn (fun θ ↦ (((m + 1 : ℕ) : ℝ))⁻¹ * singleLogLikelihood f (U m ω) θ)
        depDomain := fun m ω ↦ by
    have havg_eq : (fun θ ↦ (((m + 1 : ℕ) : ℝ))⁻¹ * singleLogLikelihood f (U m ω) θ) =
        avgMultiLogLikelihood (fun _ : Fin 1 ↦ f) (fun _ ↦ m + 1) (fun _ ↦ U m ω) := by
      ext θ; simp [avgMultiLogLikelihood_def, multiLogLikelihood_def]
    rw [havg_eq]
    exact contDiff_avgLogLik 1 (fun _ ↦ f) (fun _ θ hθ u ↦ depPmf_pos 0 hθ u)
      (fun _ u ↦ depPmf_contDiff 0 u) (fun _ ↦ m + 1) (fun _ ↦ U m ω)
  let θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin 2) := fun m ω ↦
    argmaxOnCompact (fun θ ↦ (((m + 1 : ℕ) : ℝ))⁻¹ * singleLogLikelihood f (U m ω) θ)
      (hcont m ω)
  have hθ_mem : ∀ m ω, θ_hat m ω ∈ depDomain := fun m ω ↦
    (argmaxOnCompact_spec _ (hcont m ω)).1
  have hθ_isMax : ∀ m ω, IsMaxOn
      (fun θ ↦ (((m + 1 : ℕ) : ℝ))⁻¹ * singleLogLikelihood f (U m ω) θ)
      depDomain (θ_hat m ω) := fun m ω ↦
    (argmaxOnCompact_spec _ (hcont m ω)).2
  have hθ_meas : ∀ m, AEMeasurable (θ_hat m) (P m) := fun m ↦
    (measurable_of_finite (θ_hat m)).aemeasurable
  have hθ_max : IsApproxMaximizer atTop P
      (fun m ω (θ : depDomain) ↦ (((m + 1 : ℕ) : ℝ))⁻¹ * singleLogLikelihood f (U m ω) θ.1)
      ⟨depTheta0, interior_subset dep_casellaBergerRegularity.mem_interior⟩
      (fun m ω ↦ ⟨θ_hat m ω, hθ_mem m ω⟩) := by
    refine ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ _ ↦ le_rfl, fun c hc ↦ ?_,
      fun m ω ↦ ?_⟩
    · have hemp : ∀ m : ℕ, {ω : Ω m | c ≤ (0 : ℝ)} = ∅ := fun _ ↦
        Set.eq_empty_of_forall_notMem fun _ h ↦ not_lt_of_ge h hc
      simp [hemp]
    · simpa using (hθ_isMax m ω) (interior_subset dep_casellaBergerRegularity.mem_interior)
  have hθ_crit : ∀ m (ω : Ω m), θ_hat m ω ∈ interior depDomain → ∀ a : Fin 2,
      partialDeriv a (fun θ ↦ (((m + 1 : ℕ) : ℝ))⁻¹ * singleLogLikelihood f (U m ω) θ)
        (θ_hat m ω) = 0 := fun m ω hint a ↦ by
    have hloc : IsLocalMax (fun θ ↦ (((m + 1 : ℕ) : ℝ))⁻¹ * singleLogLikelihood f (U m ω) θ)
        (θ_hat m ω) :=
      (hθ_isMax m ω).isLocalMax (mem_interior_iff_mem_nhds.mp hint)
    rw [partialDeriv_def, hloc.fderiv_eq_zero, zero_apply]
  have hU_meas : ∀ m n u, MeasurableSet {ω : Ω m | U m ω n = u} := fun m n u ↦
    (measurableSet_singleton u).preimage ((measurable_pi_apply n).comp (measurable_pi_apply 0))
  have hU_law : ∀ m n u, (P m) {ω : Ω m | U m ω n = u} = ENNReal.ofReal (f depTheta0 u) :=
    fun m n u ↦ by
      dsimp only [P, U]
      exact multiGroupMeasure_coord_eq (f := fun _ : Fin 1 ↦ f) (N := fun _ : Fin 1 ↦ m + 1)
        (fun _ u' ↦ (hpos depTheta0 hmem0 u').le)
        (fun _ ↦ hsum depTheta0) 0 n u
  have hU_indep : ∀ m, iIndepFun (fun n (ω : Ω m) ↦ U m ω n) (P m) := fun m ↦
    (iIndepFun_multiGroupMeasure (f := fun _ : Fin 1 ↦ f) (N := fun _ : Fin 1 ↦ m + 1)
      (fun _ u' ↦ (hpos depTheta0 hmem0 u').le)
      (fun _ ↦ hsum depTheta0)).precomp
      (g := fun n : Fin (m + 1) ↦ (⟨0, n⟩ : (j : Fin 1) × Fin (m + 1)))
      (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have hN_atTop : Tendsto (fun m : ℕ ↦ m + 1) atTop atTop :=
    Filter.tendsto_add_atTop_nat 1
  have hres := singleQuantizerMLE_quantized_asymptoticNormality dep_casellaBergerRegularity
    dep_fisherMatrix0_posDef
    (by rw [depDomain_def]; exact isCompact_closedBall depTheta0 (1 / 4))
    Subset.rfl dep_casellaBergerRegularity.mem_interior
    hN_atTop U hU_meas hU_law hU_indep hθ_meas hθ_mem hθ_max hθ_crit
    (Y := id) (HasLaw.id (μ := multivariateGaussian 0 (discreteFisherMatrix f depTheta0)⁻¹))
  exact ⟨hP_prob, θ_hat, hθ_meas, hθ_mem, hres.1, hres.2⟩

/-- **Joint non-vacuity witness for Theorem 1 (`robustMLE_quantized_asymptoticNormality`)**:
constructs an explicit $J = 2$ multi-quantizer probability sequence `(Ω, P)`, sample projection
`U`, measurable exact global MLE `θ_hat`, and limiting Gaussian target `Y` jointly satisfying
every hypothesis (and conclusion) of `robustMLE_quantized_asymptoticNormality` on
`depJointDensity`, `depQuantizer`, and `depWeights`. -/
theorem dep_robustMLE_nonVacuity :
    let p := depJointDensity
    let I := depQuantizer
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → (Fin 2 → Fin 2) → ℝ :=
      fun j ↦ quantizedPmf p (I j)
    let N : ℕ → Fin 2 → ℕ := fun m _ ↦ m + 1
    let Ω := fun m : ℕ ↦ (j : Fin 2) → Fin (N m j) → (Fin 2 → Fin 2)
    let P : (m : ℕ) → Measure (Ω m) := fun m ↦ multiGroupMeasure f (N m) depTheta0
    ∃ hP : (∀ m, IsProbabilityMeasure (P m)), let _ := hP
    ∃ θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin 2),
      (∀ m, AEMeasurable (θ_hat m) (P m)) ∧
      (∀ m ω, θ_hat m ω ∈ depDomain) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun m ↦ (P m).real {ω | ε ≤ dist (θ_hat m ω) depTheta0}) atTop (𝓝 0)) ∧
      TendstoInDistribution
        (fun m ω ↦ Real.sqrt ((∑ j : Fin 2, N m j : ℕ) : ℝ) • (θ_hat m ω - depTheta0))
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) P
        (multivariateGaussian 0 (weightedFisherMatrix depWeights
          (fun j ↦ discreteFisherMatrix (f j) depTheta0))⁻¹) ∧
      Tendsto
        (fun m ↦ (((∑ j : Fin 2, N m j : ℕ) : ℝ)) •
          (∑ j : Fin 2, (N m j : ℝ) • discreteFisherMatrix (f j) depTheta0)⁻¹)
        atTop (𝓝 (weightedFisherMatrix depWeights
          (fun j ↦ discreteFisherMatrix (f j) depTheta0))⁻¹) := by
  let p := depJointDensity
  let I := depQuantizer
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → (Fin 2 → Fin 2) → ℝ :=
    fun j ↦ quantizedPmf p (I j)
  let N : ℕ → Fin 2 → ℕ := fun m _ ↦ m + 1
  let Ω := fun m : ℕ ↦ (j : Fin 2) → Fin (N m j) → (Fin 2 → Fin 2)
  let P : (m : ℕ) → Measure (Ω m) := fun m ↦ multiGroupMeasure f (N m) depTheta0
  let U : ∀ m (j : Fin 2), Ω m → Fin (N m j) → (Fin 2 → Fin 2) := fun _ j ω n ↦ ω j n
  have hpos : ∀ j, ∀ θ ∈ depDomain, ∀ u, 0 < f j θ u := fun j θ hθ u ↦ depPmf_pos j hθ u
  have hsum : ∀ j (θ : EuclideanSpace ℝ (Fin 2)), ∑ u : Fin 2 → Fin 2, f j θ u = 1 :=
    fun j θ ↦ sum_quantizedPmf_eq_one (depQuantizer_measurable j) (depJointDensity_integrable θ)
      (depJointDensity_integral_eq_one θ)
  have hmem0 : depTheta0 ∈ depDomain := by
    rw [depDomain_def]; exact Metric.mem_closedBall_self (by norm_num)
  have hP_prob : ∀ m, IsProbabilityMeasure (P m) := fun m ↦
    isProbabilityMeasure_multiGroupMeasure
      (fun j u ↦ (hpos j depTheta0 hmem0 u).le)
      (fun j ↦ hsum j depTheta0)
  let _ := hP_prob
  have hcont : ∀ m (ω : Ω m),
      ContinuousOn (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω)) depDomain := fun m ω ↦
    contDiff_avgLogLik 2 f (fun j θ hθ u ↦ depPmf_pos j hθ u)
      (fun j u ↦ depPmf_contDiff j u) (N m) (fun j ↦ U m j ω)
  let θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin 2) := fun m ω ↦
    argmaxOnCompact (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω)) (hcont m ω)
  have hθ_mem : ∀ m ω, θ_hat m ω ∈ depDomain := fun m ω ↦
    (argmaxOnCompact_spec _ (hcont m ω)).1
  have hθ_isMax : ∀ m ω, IsMaxOn (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω))
      depDomain (θ_hat m ω) := fun m ω ↦
    (argmaxOnCompact_spec _ (hcont m ω)).2
  have hθ_meas : ∀ m, AEMeasurable (θ_hat m) (P m) := fun m ↦
    (measurable_of_finite (θ_hat m)).aemeasurable
  have hθ_max : IsApproxMaximizer atTop P
      (fun m ω (θ : depDomain) ↦ avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω) θ.1)
      ⟨depTheta0, interior_subset dep_multiQuantizerRegularity.mem_interior⟩
      (fun m ω ↦ ⟨θ_hat m ω, hθ_mem m ω⟩) := by
    refine ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ _ ↦ le_rfl, fun c hc ↦ ?_,
      fun m ω ↦ ?_⟩
    · have hemp : ∀ m : ℕ, {ω : Ω m | c ≤ (0 : ℝ)} = ∅ := fun _ ↦
        Set.eq_empty_of_forall_notMem fun _ h ↦ not_lt_of_ge h hc
      simp [hemp]
    · simpa using (hθ_isMax m ω) (interior_subset dep_multiQuantizerRegularity.mem_interior)
  have hθ_crit : ∀ m (ω : Ω m), θ_hat m ω ∈ interior depDomain → ∀ a : Fin 2,
      partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω)) (θ_hat m ω) = 0 :=
    fun m ω hint a ↦ by
      have hloc : IsLocalMax (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω)) (θ_hat m ω) :=
        (hθ_isMax m ω).isLocalMax (mem_interior_iff_mem_nhds.mp hint)
      rw [partialDeriv_def, hloc.fderiv_eq_zero, zero_apply]
  have hN_atTop : ∀ j : Fin 2, Tendsto (fun m ↦ N m j) atTop atTop := fun _ ↦
    Filter.tendsto_add_atTop_nat 1
  have hN_tot_atTop : Tendsto (fun m ↦ ∑ j : Fin 2, N m j) atTop atTop := by
    have hfun : (fun m : ℕ ↦ ∑ j : Fin 2, N m j) = fun m ↦ 2 * (m + 1) := by
      ext m; simp [N]
    rw [hfun]
    exact Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have hN_prop : ∀ j : Fin 2,
      Tendsto (fun m ↦ (N m j : ℝ) / ((∑ j' : Fin 2, N m j' : ℕ) : ℝ)) atTop
        (𝓝 (depWeights j)) := fun j ↦ by
    have hconst : (fun m : ℕ ↦ (N m j : ℝ) / ((∑ j' : Fin 2, N m j' : ℕ) : ℝ)) =
        fun _ ↦ depWeights j := by
      ext m
      have hpos_m : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      simp [N, depWeights_def]
      field_simp [hpos_m.ne']
    rw [hconst]
    exact tendsto_const_nhds
  have hU_meas : ∀ m j n u, MeasurableSet {ω : Ω m | U m j ω n = u} := fun m j n u ↦
    (measurableSet_singleton u).preimage ((measurable_pi_apply n).comp (measurable_pi_apply j))
  have hU_law : ∀ m j n u, (P m) {ω : Ω m | U m j ω n = u} = ENNReal.ofReal (f j depTheta0 u) :=
    fun m j n u ↦ by
      dsimp only [P, U]
      exact multiGroupMeasure_coord_eq (f := f) (N := N m)
        (fun j' u' ↦ (hpos j' depTheta0 hmem0 u').le)
        (fun j' ↦ hsum j' depTheta0) j n u
  have hU_indep : ∀ m, iIndepFun (fun (q : Σ j : Fin 2, Fin (N m j)) (ω : Ω m) ↦
      U m q.1 ω q.2) (P m) := fun m ↦ by
    let e : (Σ j : Fin 2, Fin (N m j)) ≃ ((j : Fin 2) × Fin (N m j)) :=
      { toFun := fun q ↦ ⟨q.1, q.2⟩
        invFun := fun q ↦ ⟨q.1, q.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (iIndepFun_multiGroupMeasure (f := f) (N := N m)
      (fun j' u' ↦ (hpos j' depTheta0 hmem0 u').le)
      (fun j' ↦ hsum j' depTheta0)).precomp e.injective
  have hres := robustMLE_quantized_asymptoticNormality dep_multiQuantizerRegularity
    dep_weightedFisher_posDef
    (by rw [depDomain_def]; exact isCompact_closedBall depTheta0 (1 / 4))
    Subset.rfl dep_multiQuantizerRegularity.mem_interior
    hN_atTop hN_tot_atTop hN_prop U hU_meas hU_law hU_indep
    hθ_meas hθ_mem hθ_max hθ_crit (Y := id) (HasLaw.id (μ := multivariateGaussian 0
      (weightedFisherMatrix depWeights
        (fun j ↦ discreteFisherMatrix (f j) depTheta0))⁻¹))
  exact ⟨hP_prob, θ_hat, hθ_meas, hθ_mem, hres.1, hres.2.1, hres.2.2⟩

end NonVacuityWitnesses

/-! ### 3. Unbounded Parameter Domain (`Θ = Set.univ`) Non-Vacuity Witnesses -/

section UnboundedNonVacuity

private noncomputable def logisticPmf (θ : EuclideanSpace ℝ (Fin 1)) (u : Fin 2) : ℝ :=
  if u = 0 then (1 + Real.exp (-θ 0))⁻¹
  else Real.exp (-θ 0) * (1 + Real.exp (-θ 0))⁻¹

private lemma logisticPmf_pos (θ : EuclideanSpace ℝ (Fin 1)) (u : Fin 2) :
    0 < logisticPmf θ u := by
  unfold logisticPmf
  split_ifs <;> positivity

private lemma logisticPmf_sum (θ : EuclideanSpace ℝ (Fin 1)) :
    ∑ u : Fin 2, logisticPmf θ u = 1 := by
  rw [Fin.sum_univ_two]
  simp only [logisticPmf, Fin.isValue, ↓reduceIte, one_ne_zero]
  have hden : (0 : ℝ) < 1 + Real.exp (-θ 0) := by positivity
  field_simp [hden.ne']

private lemma logisticPmf_identifiable {θ θ' : EuclideanSpace ℝ (Fin 1)} (hne : θ ≠ θ') :
    ∃ u : Fin 2, logisticPmf θ u ≠ logisticPmf θ' u := by
  refine ⟨0, ?_⟩
  intro heq
  apply hne
  simp only [logisticPmf, Fin.isValue, ↓reduceIte] at heq
  have hexp : Real.exp (-θ 0) = Real.exp (-θ' 0) := by linarith [inv_inj.mp heq]
  have h0 : θ 0 = θ' 0 := neg_inj.mp (Real.exp_injective hexp)
  ext i
  fin_cases i
  exact h0

private lemma logisticPmf_contDiff (u : Fin 2) :
    ContDiff ℝ 4 (fun θ : EuclideanSpace ℝ (Fin 1) ↦ logisticPmf θ u) := by
  have hlin : ContDiff ℝ 4 (fun θ : EuclideanSpace ℝ (Fin 1) ↦ -θ 0) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff).neg
  have hexp : ContDiff ℝ 4 (fun θ : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-θ 0)) := hlin.exp
  have hden : ContDiff ℝ 4 (fun θ : EuclideanSpace ℝ (Fin 1) ↦ 1 + Real.exp (-θ 0)) :=
    contDiff_const.add hexp
  have hinv : ContDiff ℝ 4 (fun θ : EuclideanSpace ℝ (Fin 1) ↦ (1 + Real.exp (-θ 0))⁻¹) :=
    hden.inv fun θ ↦ (by positivity : (1 + Real.exp (-θ 0)) ≠ 0)
  fin_cases u
  · simpa [logisticPmf] using hinv
  · simpa [logisticPmf] using hexp.mul hinv

private lemma logisticPmf_thirdDeriv_bound :
    ∃ r > (0 : ℝ), ∃ M : Fin 2 → ℝ,
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r ⊆
        interior (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      ∀ θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r, ∀ u : Fin 2, ∀ a b c : Fin 1,
        |partialDeriv a (fun θ' ↦
          secondPartialDeriv b c (fun θ'' ↦ Real.log (logisticPmf θ'' u)) θ') θ| ≤ M u := by
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    isCompact_closedBall 0 1
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have h_each : ∀ (u : Fin 2) (a b c : Fin 1), ∃ C : ℝ,
      ∀ θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        |partialDeriv a (fun θ' ↦
          secondPartialDeriv b c (fun θ'' ↦ Real.log (logisticPmf θ'' u)) θ') θ| ≤ C := by
    intro u a b c
    have hcont : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 1) ↦
        |partialDeriv a (fun θ' ↦
          secondPartialDeriv b c (fun θ'' ↦ Real.log (logisticPmf θ'' u)) θ') θ|)
        (Metric.closedBall 0 1) := fun θ _ ↦
      ((continuousAt_thirdPartialDeriv_log ((logisticPmf_contDiff u).contDiffAt)
        (logisticPmf_pos θ u) a b c).abs).continuousWithinAt
    obtain ⟨_, _, hmax⟩ := hcomp.exists_isMaxOn hne hcont
    exact ⟨_, fun θ hθ ↦ isMaxOn_iff.mp hmax θ hθ⟩
  choose C hC using h_each
  let M : Fin 2 → ℝ := fun u ↦ ∑ a : Fin 1, ∑ b : Fin 1, ∑ c : Fin 1, max (C u a b c) 0
  refine ⟨1, one_pos, M, by simp, fun θ hθ u a b c ↦ ?_⟩
  have hmem : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    Metric.ball_subset_closedBall hθ
  calc |partialDeriv a (fun θ' ↦
          secondPartialDeriv b c (fun θ'' ↦ Real.log (logisticPmf θ'' u)) θ') θ|
      ≤ max (C u a b c) 0 := (hC u a b c θ hmem).trans (le_max_left _ _)
    _ ≤ ∑ c' : Fin 1, max (C u a b c') 0 :=
        Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ c)
    _ ≤ ∑ b' : Fin 1, ∑ c' : Fin 1, max (C u a b' c') 0 :=
        Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
          (Finset.mem_univ b)
    _ ≤ M u :=
        Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (Finset.mem_univ a)

private lemma logisticPmf_casellaBergerRegularity :
    CasellaBergerRegularity (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) logisticPmf 0 :=
  ⟨by simp, fun θ _ u ↦ logisticPmf_pos θ u, fun θ _ ↦ logisticPmf_sum θ,
    fun θ _ θ' _ hne ↦ logisticPmf_identifiable hne,
    ⟨Set.univ, isOpen_univ, Set.subset_univ _,
      fun u ↦ (logisticPmf_contDiff u).contDiffOn.of_le (by decide)⟩,
    logisticPmf_thirdDeriv_bound⟩

private lemma logisticPmf_fisher_posDef :
    (discreteFisherMatrix logisticPmf 0).PosDef := by
  have hL : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0) 0 :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have hexp0 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-θ 0))
      (-(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0)) 0 := by
    simpa using hL.neg.exp
  have hden0 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 1) ↦ 1 + Real.exp (-θ 0))
      (-(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0)) 0 := by
    simpa using (hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 1))).fun_add hexp0
  have hinv_d : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(1 / 4 : ℝ))
      (1 + Real.exp (-(0 : EuclideanSpace ℝ (Fin 1)) 0)) := by
    convert hasDerivAt_inv (by norm_num : (1 + Real.exp (-(0 : EuclideanSpace ℝ (Fin 1)) 0)) ≠ 0)
      using 1
    norm_num
  have hinv0 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 1) ↦ (1 + Real.exp (-θ 0))⁻¹)
      ((1 / 4 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0) 0 := by
    have hcomp : HasFDerivAt ((fun t : ℝ ↦ t⁻¹) ∘ fun θ ↦ 1 + Real.exp (-θ 0))
        ((-(1 / 4 : ℝ)) • -(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0)) 0 :=
      hinv_d.comp_hasFDerivAt 0 hden0
    rwa [neg_smul, smul_neg, neg_neg] at hcomp
  have hf0 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 1) ↦ logisticPmf θ 0)
      ((1 / 4 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0) 0 := by
    simpa only [logisticPmf, ↓reduceIte] using hinv0
  have hf1_eq : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ logisticPmf θ 1) =
      fun θ ↦ 1 - logisticPmf θ 0 := by
    ext θ
    simp only [logisticPmf, Fin.isValue, one_ne_zero, ↓reduceIte]
    have hden : (0 : ℝ) < 1 + Real.exp (-θ 0) := by positivity
    field_simp [hden.ne']
    ring
  have hf1 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 1) ↦ logisticPmf θ 1)
      (-(1 / 4 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0) 0 := by
    rw [hf1_eq]
    simpa using (hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 1))).fun_sub hf0
  have hval0 : logisticPmf 0 0 = 1 / 2 := by simp [logisticPmf]; norm_num
  have hval1 : logisticPmf 0 1 = 1 / 2 := by simp [logisticPmf]; norm_num
  have hs0 : partialDeriv 0 (fun θ ↦ Real.log (logisticPmf θ 0)) 0 = 1 / 2 := by
    rw [partialDeriv_def, (hf0.log (logisticPmf_pos 0 0).ne').fderiv]
    simp [hval0, PiLp.proj_apply]
    norm_num
  have hs1 : partialDeriv 0 (fun θ ↦ Real.log (logisticPmf θ 1)) 0 = -1 / 2 := by
    rw [partialDeriv_def, (hf1.log (logisticPmf_pos 0 1).ne').fderiv]
    simp [hval1, PiLp.proj_apply]
    norm_num
  have hI00 : discreteFisherMatrix logisticPmf 0 0 0 = 1 / 4 := by
    rw [discreteFisherMatrix_apply, Fin.sum_univ_two]
    simp only [scoreVec_apply, hs0, hs1, hval0, hval1]
    norm_num
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨discreteFisherMatrix_isSymm logisticPmf 0, fun v hv ↦ ?_⟩
  have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
  simp only [star_trivial, dotProduct, Fin.sum_univ_one, Matrix.mulVec, hI00]
  have hsq : 0 < v 0 ^ 2 := sq_pos_of_ne_zero hv0
  nlinarith

private lemma not_isCompact_univ_euclid1 :
    ¬ IsCompact (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) := by
  intro hc
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
  have hx := hR (Set.mem_univ (WithLp.toLp 2 ![R + 1]))
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hle : |R + 1| ≤ R := by
    simpa using (Real.norm_eq_abs _).symm.trans_le
      ((PiLp.norm_apply_le (WithLp.toLp 2 ![R + 1]) 0).trans hx)
  linarith [le_abs_self (R + 1)]

/-- **Unbounded-domain non-vacuity witness for Lemma 1
(`exists_asymptoticallyNormal_singleQuantizerMLE`)**:
exhibits a regular logistic PMF family on the non-compact unbounded parameter space
`Θ = Set.univ : Set (EuclideanSpace ℝ (Fin 1))` (`¬ IsCompact Θ`), satisfying
`CasellaBergerRegularity`, Fisher non-degeneracy, and the full existence conclusion of Lemma 1. -/
theorem univ_unbounded_singleQuantizerMLE_nonVacuity :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ),
      ¬ IsCompact (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      CasellaBergerRegularity Set.univ f 0 ∧
      (discreteFisherMatrix f 0).PosDef ∧
      let Ω := fun m : ℕ ↦ (j : Fin 1) → Fin (m + 1) → Fin 2
      let P : (m : ℕ) → Measure (Ω m) := fun m ↦
        multiGroupMeasure (fun _ : Fin 1 ↦ f) (fun _ ↦ m + 1) 0
      ∃ hP : (∀ m, IsProbabilityMeasure (P m)), let _ := hP
      ∃ θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin 1),
        (∀ m, Measurable (θ_hat m)) ∧
        (∀ m ω, θ_hat m ω ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) ∧
        (∀ ε : ℝ, 0 < ε →
          Tendsto (fun m ↦ (P m).real {ω | ε ≤ dist (θ_hat m ω) 0}) atTop (𝓝 0)) ∧
        Tendsto (fun m ↦ (P m).real {ω | ∃ a : Fin 1,
          partialDeriv a (fun θ ↦ (((m + 1 : ℕ) : ℝ))⁻¹ *
            singleLogLikelihood f (fun n ↦ ω 0 n) θ) (θ_hat m ω) ≠ 0}) atTop (𝓝 0) ∧
        TendstoInDistribution
          (fun m ω ↦ Real.sqrt ((m + 1 : ℕ) : ℝ) • (θ_hat m ω - 0))
          atTop (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) P
          (multivariateGaussian 0 (discreteFisherMatrix f 0)⁻¹) := by
  let Ω := fun m : ℕ ↦ (j : Fin 1) → Fin (m + 1) → Fin 2
  let P : (m : ℕ) → Measure (Ω m) := fun m ↦
    multiGroupMeasure (fun _ : Fin 1 ↦ logisticPmf) (fun _ ↦ m + 1) 0
  let U : ∀ m, Ω m → Fin (m + 1) → Fin 2 := fun _ ω n ↦ ω 0 n
  have hP_prob : ∀ m, IsProbabilityMeasure (P m) := fun m ↦
    isProbabilityMeasure_multiGroupMeasure
      (fun _ u ↦ (logisticPmf_pos 0 u).le) (fun _ ↦ logisticPmf_sum 0)
  let _ := hP_prob
  have hU_meas : ∀ m n u, MeasurableSet {ω : Ω m | U m ω n = u} := fun m n u ↦
    (measurableSet_singleton u).preimage ((measurable_pi_apply n).comp (measurable_pi_apply 0))
  have hU_law : ∀ m n u, (P m) {ω : Ω m | U m ω n = u} = ENNReal.ofReal (logisticPmf 0 u) :=
    fun m n u ↦
      multiGroupMeasure_coord_eq (f := fun _ : Fin 1 ↦ logisticPmf) (N := fun _ : Fin 1 ↦ m + 1)
        (fun _ u' ↦ (logisticPmf_pos 0 u').le) (fun _ ↦ logisticPmf_sum 0) 0 n u
  have hU_indep : ∀ m, iIndepFun (fun n (ω : Ω m) ↦ U m ω n) (P m) := fun m ↦
    (iIndepFun_multiGroupMeasure (f := fun _ : Fin 1 ↦ logisticPmf)
      (N := fun _ : Fin 1 ↦ m + 1)
      (fun _ u' ↦ (logisticPmf_pos 0 u').le) (fun _ ↦ logisticPmf_sum 0)).precomp
      (g := fun n : Fin (m + 1) ↦ (⟨0, n⟩ : (j : Fin 1) × Fin (m + 1)))
      (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  obtain ⟨θ_hat, hθ_meas, hθ_mem, hcons, hcrit, hdist⟩ :=
    exists_asymptoticallyNormal_singleQuantizerMLE logisticPmf_casellaBergerRegularity
      logisticPmf_fisher_posDef (Filter.tendsto_add_atTop_nat 1) U hU_meas hU_law hU_indep
      (Y := id) (HasLaw.id (μ := multivariateGaussian 0 (discreteFisherMatrix logisticPmf 0)⁻¹))
  exact ⟨logisticPmf, not_isCompact_univ_euclid1, logisticPmf_casellaBergerRegularity,
    logisticPmf_fisher_posDef, hP_prob, θ_hat, hθ_meas, hθ_mem, hcons, hcrit, hdist⟩

/-- **Unbounded-domain non-vacuity witness for Theorem 1
(`exists_asymptoticallyNormal_robustMLE`)**:
exhibits a regular family on the non-compact unbounded parameter space
`Θ = Set.univ : Set (EuclideanSpace ℝ (Fin 1))` (`¬ IsCompact Θ`), satisfying
`MultiQuantizerRegularity`, weighted Fisher non-degeneracy, and the full existence conclusion of
Theorem 1. -/
theorem univ_unbounded_robustMLE_nonVacuity :
    ∃ (f : Fin 1 → EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ) (ω : Fin 1 → ℝ),
      ¬ IsCompact (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      MultiQuantizerRegularity Set.univ f ω 0 ∧
      (weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) 0)).PosDef ∧
      let Ω := fun m : ℕ ↦ (j : Fin 1) → Fin (m + 1) → Fin 2
      let P : (m : ℕ) → Measure (Ω m) := fun m ↦ multiGroupMeasure f (fun _ ↦ m + 1) 0
      ∃ hP : (∀ m, IsProbabilityMeasure (P m)), let _ := hP
      ∃ θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin 1),
        (∀ m, Measurable (θ_hat m)) ∧
        (∀ m x, θ_hat m x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) ∧
        (∀ ε : ℝ, 0 < ε →
          Tendsto (fun m ↦ (P m).real {x | ε ≤ dist (θ_hat m x) 0}) atTop (𝓝 0)) ∧
        Tendsto (fun m ↦ (P m).real {x | ∃ a : Fin 1,
          partialDeriv a (avgMultiLogLikelihood f (fun _ ↦ m + 1) (fun j ↦ x j))
            (θ_hat m x) ≠ 0}) atTop (𝓝 0) ∧
        TendstoInDistribution
          (fun m x ↦ Real.sqrt ((∑ _ : Fin 1, m + 1 : ℕ) : ℝ) • (θ_hat m x - 0))
          atTop (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) P
          (multivariateGaussian 0 (weightedFisherMatrix ω
            (fun j ↦ discreteFisherMatrix (f j) 0))⁻¹) := by
  let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun _ ↦ logisticPmf
  let ω : Fin 1 → ℝ := fun _ ↦ 1
  have hreg : MultiQuantizerRegularity Set.univ f ω 0 :=
    logisticPmf_casellaBergerRegularity.toMultiQuantizerRegularity
  have hS_eq : weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) 0) =
      discreteFisherMatrix logisticPmf 0 := by
    rw [weightedFisherMatrix_def]; simp [f, ω]
  have hS_pos : (weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) 0)).PosDef :=
    hS_eq.symm ▸ logisticPmf_fisher_posDef
  let Ω := fun m : ℕ ↦ (j : Fin 1) → Fin (m + 1) → Fin 2
  let P : (m : ℕ) → Measure (Ω m) := fun m ↦ multiGroupMeasure f (fun _ ↦ m + 1) 0
  let U : ∀ m (j : Fin 1), Ω m → Fin (m + 1) → Fin 2 := fun _ j x n ↦ x j n
  have hP_prob : ∀ m, IsProbabilityMeasure (P m) := fun m ↦
    isProbabilityMeasure_multiGroupMeasure
      (fun _ u ↦ (logisticPmf_pos 0 u).le) (fun _ ↦ logisticPmf_sum 0)
  let _ := hP_prob
  have hU_meas : ∀ m j n u, MeasurableSet {x : Ω m | U m j x n = u} := fun m j n u ↦
    (measurableSet_singleton u).preimage ((measurable_pi_apply n).comp (measurable_pi_apply j))
  have hU_law : ∀ m j n u, (P m) {x : Ω m | U m j x n = u} = ENNReal.ofReal (f j 0 u) :=
    fun m j n u ↦
      multiGroupMeasure_coord_eq (f := f) (N := fun _ : Fin 1 ↦ m + 1)
        (fun _ u' ↦ (logisticPmf_pos 0 u').le) (fun _ ↦ logisticPmf_sum 0) j n u
  have hU_indep : ∀ m, iIndepFun (fun (p : Σ _ : Fin 1, Fin (m + 1)) (x : Ω m) ↦
      U m p.1 x p.2) (P m) := fun m ↦ by
    let e : (Σ _ : Fin 1, Fin (m + 1)) ≃ ((_ : Fin 1) × Fin (m + 1)) :=
      { toFun := fun q ↦ ⟨q.1, q.2⟩
        invFun := fun q ↦ ⟨q.1, q.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (iIndepFun_multiGroupMeasure (f := f) (N := fun _ : Fin 1 ↦ m + 1)
      (fun _ u' ↦ (logisticPmf_pos 0 u').le) (fun _ ↦ logisticPmf_sum 0)).precomp e.injective
  have hN_prop : ∀ j : Fin 1,
      Tendsto (fun m ↦ ((m + 1 : ℕ) : ℝ) / ((∑ _ : Fin 1, m + 1 : ℕ) : ℝ)) atTop (𝓝 (ω j)) :=
    fun j ↦ by
      have hconst : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((∑ _ : Fin 1, m + 1 : ℕ) : ℝ)) =
          fun _ ↦ ω j := by
        ext m
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul,
          Nat.cast_add, Nat.cast_one, ω]
        exact div_self (by positivity)
      rw [hconst]
      exact tendsto_const_nhds
  obtain ⟨θ_hat, hθ_meas, hθ_mem, hcons, hcrit, hdist⟩ :=
    exists_asymptoticallyNormal_robustMLE hreg hS_pos (fun _ ↦ Filter.tendsto_add_atTop_nat 1)
      (by simpa using Filter.tendsto_add_atTop_nat 1) hN_prop U hU_meas hU_law hU_indep
      (Y := id) (HasLaw.id (μ := multivariateGaussian 0
        (weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) 0))⁻¹))
  exact ⟨f, ω, not_isCompact_univ_euclid1, hreg, hS_pos, hP_prob, θ_hat, hθ_meas, hθ_mem,
    hcons, hcrit, hdist⟩

end UnboundedNonVacuity

end Papers.arxiv_1208_4161

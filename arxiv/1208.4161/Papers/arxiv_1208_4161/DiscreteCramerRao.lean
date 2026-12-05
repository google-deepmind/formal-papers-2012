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

public import Papers.arxiv_1208_4161.Regularity
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp

/-!
# Finite-Sample Multivariate Discrete Cramér–Rao Lower Bound

This module formalizes the sample-level multi-quantizer score vector `multiSampleScore`, the
product categorical observation measure `multiGroupMeasure` together with its marginal laws and
coordinate independence, and the finite-sample multivariate discrete Cramér–Rao lower bound for
unbiased estimators across both $J$-group multi-quantizer samples (`discreteCramerRao_le`) and
single-sample quantized observations (`discreteCramerRao_single_le`).

## Main declarations

- `Papers.arxiv_1208_4161.multiSampleScore`: sample-level score sum across $J$ groups.
- `Papers.arxiv_1208_4161.multiGroupMeasure`,
  `Papers.arxiv_1208_4161.isProbabilityMeasure_multiGroupMeasure`,
  `Papers.arxiv_1208_4161.multiGroupMeasure_coord_eq`,
  `Papers.arxiv_1208_4161.iIndepFun_multiGroupMeasure`: product categorical law API.
- `Papers.arxiv_1208_4161.discreteCramerRao_le`,
  `Papers.arxiv_1208_4161.discreteCramerRao_single_le`: finite-sample multivariate discrete
  Cramér–Rao lower bounds for unbiased estimators.

## Source correspondence

- `Auto_single_MLE.tex` (`arXiv:1208.4161v1`):
  - `\label{lem_2,Eq3_14}` (lines 562–607): `discreteCramerRao_single_le`.
  - `\label{thm_2,Eq3_42,Eq3_43}` (lines 983–1030): `multiSampleScore`, `multiGroupMeasure`,
    `multiGroupMeasure_coord_eq`, `iIndepFun_multiGroupMeasure`, `discreteCramerRao_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators Matrix

namespace Papers.arxiv_1208_4161

/-! ### 1. Sample-Level Multi-Quantizer Score and Product Categorical Measure -/

/-- Sample-level log-likelihood score vector
$\sum_{j=1}^J \sum_{n=1}^{N_j} s_{\theta, j}(U^{(j)}_n)$ across $J$ independent groups. -/
noncomputable def multiSampleScore {d J : ℕ} {𝒮 : Type*}
    (f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ) (N : Fin J → ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) (u : (j : Fin J) → Fin (N j) → 𝒮) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin J, ∑ n : Fin (N j), scoreVec (f j) θ (u j n)

/-- Unfolding lemma for `multiSampleScore`. -/
theorem multiSampleScore_def {d J : ℕ} {𝒮 : Type*}
    (f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ) (N : Fin J → ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) (u : (j : Fin J) → Fin (N j) → 𝒮) :
    multiSampleScore f N θ u = ∑ j : Fin J, ∑ n : Fin (N j), scoreVec (f j) θ (u j n) := by
  unfold multiSampleScore; rfl

/-- Coordinate evaluation of `multiSampleScore`. -/
@[simp, grind =]
theorem multiSampleScore_apply {d J : ℕ} {𝒮 : Type*}
    (f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ) (N : Fin J → ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) (u : (j : Fin J) → Fin (N j) → 𝒮) (a : Fin d) :
    multiSampleScore f N θ u a = ∑ j : Fin J, ∑ n : Fin (N j), scoreVec (f j) θ (u j n) a := by
  simp [multiSampleScore_def]

/-- Product categorical distribution over `J` quantizer groups with `N j` i.i.d. observations in
group `j`. -/
noncomputable def multiGroupMeasure {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮] [MeasurableSpace 𝒮]
    (f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ) (N : Fin J → ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Measure ((j : Fin J) → Fin (N j) → 𝒮) :=
  Measure.pi fun j ↦ Measure.pi fun _ ↦
    ∑ u : 𝒮, ENNReal.ofReal (f j θ u) • Measure.dirac u

private lemma factorMeasure_univ {𝒮 : Type*} [Fintype 𝒮] [MeasurableSpace 𝒮]
    (pmf : 𝒮 → ℝ) (hnn : ∀ u, 0 ≤ pmf u) (hsum : ∑ u : 𝒮, pmf u = 1) :
    (∑ v : 𝒮, ENNReal.ofReal (pmf v) • Measure.dirac v) Set.univ = 1 := by
  classical
  have hsum_apply : ∀ s : Finset 𝒮,
      (∑ v ∈ s, ENNReal.ofReal (pmf v) • Measure.dirac v) Set.univ =
        ∑ v ∈ s, (ENNReal.ofReal (pmf v) • Measure.dirac v) Set.univ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
  rw [hsum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ hnn u), hsum, ENNReal.ofReal_one]

/-- When each `f j θ` is a categorical PMF, the product `multiGroupMeasure f N θ` is a
probability measure. -/
theorem isProbabilityMeasure_multiGroupMeasure {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    [MeasurableSpace 𝒮] {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {N : Fin J → ℕ}
    {θ : EuclideanSpace ℝ (Fin d)}
    (hnn : ∀ j u, 0 ≤ f j θ u) (hsum : ∀ j, ∑ u : 𝒮, f j θ u = 1) :
    IsProbabilityMeasure (multiGroupMeasure f N θ) := by
  have h1 : ∀ j : Fin J, ∀ _ : Fin (N j),
      IsProbabilityMeasure (∑ u : 𝒮, ENNReal.ofReal (f j θ u) • Measure.dirac u) := fun j _ ↦
    ⟨factorMeasure_univ (f j θ) (hnn j) (hsum j)⟩
  have h2 : ∀ j : Fin J,
      IsProbabilityMeasure (Measure.pi fun _ : Fin (N j) ↦
        ∑ u : 𝒮, ENNReal.ofReal (f j θ u) • Measure.dirac u) := fun j ↦
    @Measure.pi.instIsProbabilityMeasure (Fin (N j)) (fun _ ↦ 𝒮) _ _ _ (h1 j)
  exact @Measure.pi.instIsProbabilityMeasure (Fin J) (fun j ↦ Fin (N j) → 𝒮) _ _ _ h2

private lemma differentiableAt_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (g : ι → E → ℝ) (x : E) (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, g i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using differentiableAt_const (1 : ℝ)
  | @insert a s ha ih =>
    have heq : (fun y ↦ ∏ i ∈ insert a s, g i y) = fun y ↦ g a y * ∏ i ∈ s, g i y := by
      ext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma singleCoord_expectation_eq {J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    (N : Fin J → ℕ) (p : Fin J → 𝒮 → ℝ) (hsum : ∀ j, ∑ u : 𝒮, p j u = 1)
    (j₀ : Fin J) (n₀ : Fin (N j₀)) (g : 𝒮 → ℝ) :
    (∑ ω : (j : Fin J) → Fin (N j) → 𝒮,
      (∏ j : Fin J, ∏ n : Fin (N j), p j (ω j n)) * g (ω j₀ n₀)) =
      ∑ u : 𝒮, p j₀ u * g u := by
  classical
  let f_pair : ((j : Fin J) × Fin (N j)) → 𝒮 → ℝ := fun a u ↦
    if a = ⟨j₀, n₀⟩ then p j₀ u * g u else p a.1 u
  have h_sum_prod : (∑ ω : ∀ _ : (j : Fin J) × Fin (N j), 𝒮, ∏ a, f_pair a (ω a)) =
      ∏ a : (j : Fin J) × Fin (N j), ∑ u : 𝒮, f_pair a u :=
    (Fintype.prod_sum f_pair).symm
  let e : ((j : Fin J) → Fin (N j) → 𝒮) ≃ (∀ _ : (j : Fin J) × Fin (N j), 𝒮) :=
    { toFun := fun ω a ↦ ω a.1 a.2
      invFun := fun φ j n ↦ φ ⟨j, n⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h_equiv : (∑ ω : (j : Fin J) → Fin (N j) → 𝒮,
      (∏ j : Fin J, ∏ n : Fin (N j), p j (ω j n)) * g (ω j₀ n₀)) =
      ∑ φ : ∀ _ : (j : Fin J) × Fin (N j), 𝒮, ∏ a, f_pair a (φ a) := by
    refine Fintype.sum_equiv e _ _ fun ω ↦ ?_
    rw [← Fintype.prod_sigma']
    rw [← Finset.mul_prod_erase Finset.univ
      (fun a : (j : Fin J) × Fin (N j) ↦ p a.1 (ω a.1 a.2))
      (Finset.mem_univ (⟨j₀, n₀⟩ : (j : Fin J) × Fin (N j)))]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun a : (j : Fin J) × Fin (N j) ↦ f_pair a (e ω a))
      (Finset.mem_univ (⟨j₀, n₀⟩ : (j : Fin J) × Fin (N j)))]
    have hhd : f_pair ⟨j₀, n₀⟩ (e ω ⟨j₀, n₀⟩) = p j₀ (ω j₀ n₀) * g (ω j₀ n₀) := by
      simp [f_pair, e]
    rw [hhd]
    have htail :
        ∏ x ∈ Finset.univ.erase (⟨j₀, n₀⟩ : (j : Fin J) × Fin (N j)), p x.1 (ω x.1 x.2) =
          ∏ x ∈ Finset.univ.erase (⟨j₀, n₀⟩ : (j : Fin J) × Fin (N j)), f_pair x (e ω x) := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hne : x ≠ ⟨j₀, n₀⟩ := (Finset.mem_erase.mp hx).1
      simp [f_pair, hne, e]
    rw [htail]; ring
  rw [h_equiv, h_sum_prod, ← Finset.mul_prod_erase Finset.univ
    (fun a : (j : Fin J) × Fin (N j) ↦ ∑ u : 𝒮, f_pair a u)
    (Finset.mem_univ (⟨j₀, n₀⟩ : (j : Fin J) × Fin (N j)))]
  have h1 : (∑ u : 𝒮, f_pair ⟨j₀, n₀⟩ u) = ∑ u : 𝒮, p j₀ u * g u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [f_pair]
  have h2 :
      ∏ x ∈ Finset.univ.erase (⟨j₀, n₀⟩ : (j : Fin J) × Fin (N j)), ∑ u : 𝒮, f_pair x u = 1 := by
    refine Finset.prod_eq_one fun x hx ↦ ?_
    have hne : x ≠ ⟨j₀, n₀⟩ := (Finset.mem_erase.mp hx).1
    simp [f_pair, hne, hsum x.1]
  rw [h1, h2, mul_one]

/-! ### 2. Multivariate and Single-Sample Discrete Cramér–Rao Lower Bounds -/

/-- **Finite-sample multivariate discrete Cramér–Rao lower bound** (referred to in Lemma 1 and
Theorem 1): for any unbiased estimator `T` of `θ` on $J$ independent quantized observation groups
of sizes `N j` under the joint distribution with marginals `f j θ₀`, if the total Fisher matrix
`I_tot = ∑ j, (N j : ℝ) • discreteFisherMatrix (f j) θ₀` is positive definite, then for every
direction `v : Fin d → ℝ`,
`v ⬝ᵥ I_tot⁻¹ *ᵥ v ≤ ∫ ω, (v ⬝ᵥ fun a ↦ T ω a - θ₀ a) ^ 2 ∂P`. -/
theorem discreteCramerRao_le {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮] [MeasurableSpace 𝒮]
    [MeasurableSingletonClass 𝒮]
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} (N : Fin J → ℕ)
    {θ₀ : EuclideanSpace ℝ (Fin d)}
    (P : Measure ((j : Fin J) → Fin (N j) → 𝒮)) [IsProbabilityMeasure P]
    (hP_law : ∀ (j : Fin J) (n : Fin (N j)) (u : 𝒮),
      P {ω | ω j n = u} = ENNReal.ofReal (f j θ₀ u))
    (hP_indep : iIndepFun (fun (p : (j : Fin J) × Fin (N j)) ω ↦ ω p.1 p.2) P)
    (hpos : ∀ j u, 0 < f j θ₀ u)
    (hsum : ∀ j, ∀ᶠ θ in 𝓝 θ₀, ∑ u : 𝒮, f j θ u = 1)
    (hdiff : ∀ j u, DifferentiableAt ℝ (fun θ ↦ f j θ u) θ₀)
    {T : ((j : Fin J) → Fin (N j) → 𝒮) → Fin d → ℝ}
    (hT_unbiased : ∀ᶠ θ in 𝓝 θ₀,
      ∀ a : Fin d, (∑ ω, (∏ j, ∏ n, f j θ (ω j n)) * T ω a) = θ a)
    (hI_pd : (∑ j : Fin J, (N j : ℝ) • discreteFisherMatrix (f j) θ₀).PosDef)
    (v : Fin d → ℝ) :
    v ⬝ᵥ ((∑ j : Fin J, (N j : ℝ) • discreteFisherMatrix (f j) θ₀)⁻¹ *ᵥ v) ≤
      ∫ ω, (v ⬝ᵥ fun a ↦ T ω a - θ₀ a) ^ 2 ∂P := by
  classical
  have hP_sing : ∀ ω : (j : Fin J) → Fin (N j) → 𝒮,
      P.real {ω} = ∏ j : Fin J, ∏ n : Fin (N j), f j θ₀ (ω j n) := by
    intro ω
    have hset : ({ω} : Set ((j : Fin J) → Fin (N j) → 𝒮)) =
        ⋂ p ∈ (Finset.univ : Finset ((j : Fin J) × Fin (N j))),
          {ω' | ω' p.1 p.2 = ω p.1 p.2} := by
      ext ω'
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_univ, Set.mem_ofPred_eq,
        forall_true_left]
      exact ⟨fun h p ↦ by rw [h], fun h ↦ funext fun j ↦ funext fun n ↦ h ⟨j, n⟩⟩
    have hpre : ∀ p : (j : Fin J) × Fin (N j),
        (fun ω' : (j : Fin J) → Fin (N j) → 𝒮 ↦ ω' p.1 p.2) ⁻¹' {ω p.1 p.2} =
          {ω' | ω' p.1 p.2 = ω p.1 p.2} := fun _ ↦ rfl
    have hind := hP_indep.measure_inter_preimage_eq_mul
      (Finset.univ : Finset ((j : Fin J) × Fin (N j)))
      (sets := fun p ↦ ({ω p.1 p.2} : Set 𝒮))
      (fun p _ ↦ measurableSet_singleton _)
    simp_rw [hpre] at hind
    rw [Measure.real, hset, hind]
    have hprod_enn : ∏ p : (j : Fin J) × Fin (N j), P {ω' | ω' p.1 p.2 = ω p.1 p.2} =
        ENNReal.ofReal (∏ j : Fin J, ∏ n : Fin (N j), f j θ₀ (ω j n)) := by
      simp_rw [hP_law]
      rw [← Fintype.prod_sigma', ENNReal.ofReal_prod_of_nonneg]
      intro p _; exact (hpos p.1 (ω p.1 p.2)).le
    rw [hprod_enn, ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦
      Finset.prod_nonneg fun n _ ↦ (hpos j _).le)]
  have hP_fintype_int : ∀ g : ((j : Fin J) → Fin (N j) → 𝒮) → ℝ,
      ∫ ω, g ω ∂P = ∑ ω, (∏ j, ∏ n, f j θ₀ (ω j n)) * g ω := by
    intro g
    rw [integral_fintype (Integrable.of_finite)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [smul_eq_mul, hP_sing ω]
  have hsum₀ : ∀ j, ∑ u : 𝒮, f j θ₀ u = 1 := fun j ↦ (hsum j).self_of_nhds
  have h_score_mean : ∀ a : Fin d, ∫ ω, multiSampleScore f N θ₀ ω a ∂P = 0 := by
    intro a
    rw [hP_fintype_int]
    simp_rw [multiSampleScore_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [singleCoord_expectation_eq N (fun j' u ↦ f j' θ₀ u) hsum₀ j n
      (fun u ↦ scoreVec (f j) θ₀ u a)]
    exact sum_mul_scoreVec_eq_zero (hsum j) (hpos j) (hdiff j) a
  have hprod_diff_all : ∀ ω : (j : Fin J) → Fin (N j) → 𝒮,
      DifferentiableAt ℝ (fun θ ↦ ∏ j : Fin J, ∏ n : Fin (N j), f j θ (ω j n)) θ₀ := by
    intro ω
    have hprod_eq : (fun θ ↦ ∏ j : Fin J, ∏ n : Fin (N j), f j θ (ω j n)) =
        fun θ ↦ ∏ p : (j : Fin J) × Fin (N j), f p.1 θ (ω p.1 p.2) := by
      ext θ; exact (Fintype.prod_sigma' _).symm
    rw [hprod_eq]
    exact differentiableAt_finset_prod Finset.univ _ θ₀ fun p _ ↦ hdiff p.1 (ω p.1 p.2)
  have h_log_fderiv_prod : ∀ ω : (j : Fin J) → Fin (N j) → 𝒮, ∀ a : Fin d,
      fderiv ℝ (fun θ ↦ ∏ j : Fin J, ∏ n : Fin (N j), f j θ (ω j n)) θ₀
          (EuclideanSpace.single a 1) =
        (∏ j : Fin J, ∏ n : Fin (N j), f j θ₀ (ω j n)) * multiSampleScore f N θ₀ ω a := by
    intro ω a
    have hpos_prod : ∏ j : Fin J, ∏ n : Fin (N j), f j θ₀ (ω j n) ≠ 0 :=
      (Finset.prod_pos fun j _ ↦ Finset.prod_pos fun n _ ↦ hpos j (ω j n)).ne'
    have hlog_eq : ∀ᶠ θ in 𝓝 θ₀,
        Real.log (∏ p : (j : Fin J) × Fin (N j), f p.1 θ (ω p.1 p.2)) =
          ∑ p : (j : Fin J) × Fin (N j), Real.log (f p.1 θ (ω p.1 p.2)) := by
      have hpos_ev : ∀ᶠ θ in 𝓝 θ₀, ∀ p : (j : Fin J) × Fin (N j), 0 < f p.1 θ (ω p.1 p.2) :=
        eventually_all.mpr fun p ↦
          (hdiff p.1 (ω p.1 p.2)).continuousAt.eventually_const_lt (hpos p.1 _)
      filter_upwards [hpos_ev] with θ hθ
      rw [Real.log_prod]
      intro p _; exact (hθ p).ne'
    have h_fderiv_log :
        fderiv ℝ (fun θ ↦ Real.log (∏ j : Fin J, ∏ n : Fin (N j), f j θ (ω j n))) θ₀ =
          ∑ p : (j : Fin J) × Fin (N j),
            fderiv ℝ (fun θ ↦ Real.log (f p.1 θ (ω p.1 p.2))) θ₀ := by
      have h1 : (fun θ ↦ Real.log (∏ j : Fin J, ∏ n : Fin (N j), f j θ (ω j n))) =
          fun θ ↦ Real.log (∏ p : (j : Fin J) × Fin (N j), f p.1 θ (ω p.1 p.2)) := by
        ext θ
        exact congr_arg Real.log (Fintype.prod_sigma' (f := fun j n ↦ f j θ (ω j n))).symm
      rw [h1, Filter.EventuallyEq.fderiv_eq hlog_eq, fderiv_fun_sum]
      intro p _
      exact (hdiff p.1 (ω p.1 p.2)).log (hpos p.1 _).ne'
    have hlog := ((hprod_diff_all ω).hasFDerivAt.log hpos_prod).fderiv
    have heval_log :
        fderiv ℝ (fun θ ↦ Real.log (∏ j : Fin J, ∏ n : Fin (N j), f j θ (ω j n))) θ₀
            (EuclideanSpace.single a 1) =
          multiSampleScore f N θ₀ ω a := by
      rw [h_fderiv_log]
      simp only [sum_apply]
      rw [Fintype.sum_sigma' (M := ℝ) (f := fun j n ↦
          (fderiv ℝ (fun θ ↦ Real.log (f j θ (ω j n))) θ₀) (EuclideanSpace.single a 1)),
        multiSampleScore_apply]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← partialDeriv_def, ← scoreVec_apply]
    have heval := congr_arg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single a 1)) hlog
    rw [smul_apply, smul_eq_mul, heval_log] at heval
    have hmul := congr_arg (fun x ↦ (∏ j : Fin J, ∏ n : Fin (N j), f j θ₀ (ω j n)) * x) heval
    simpa only [mul_inv_cancel_left₀ hpos_prod] using hmul.symm
  have h_cross : ∀ a b : Fin d,
      ∫ ω, (T ω b - θ₀ b) * multiSampleScore f N θ₀ ω a ∂P = if a = b then 1 else 0 := by
    intro a b
    have h_split : ∫ ω, (T ω b - θ₀ b) * multiSampleScore f N θ₀ ω a ∂P =
        ∫ ω, T ω b * multiSampleScore f N θ₀ ω a ∂P -
          θ₀ b * ∫ ω, multiSampleScore f N θ₀ ω a ∂P := by
      simp_rw [sub_mul, ← integral_const_mul]
      exact integral_sub (Integrable.of_finite) (Integrable.of_finite)
    rw [h_split, h_score_mean a, mul_zero, sub_zero, hP_fintype_int]
    have hev_unb : (fun θ : EuclideanSpace ℝ (Fin d) ↦
          ∑ ω, (∏ j, ∏ n, f j θ (ω j n)) * T ω b) =ᶠ[𝓝 θ₀]
        (fun θ : EuclideanSpace ℝ (Fin d) ↦ θ b) := by
      filter_upwards [hT_unbiased] with θ hθ
      exact hθ b
    have h_fderiv_sum :
        fderiv ℝ (fun θ : EuclideanSpace ℝ (Fin d) ↦ ∑ ω, (∏ j, ∏ n, f j θ (ω j n)) * T ω b) θ₀
            (EuclideanSpace.single a 1) =
          fderiv ℝ (fun θ : EuclideanSpace ℝ (Fin d) ↦ θ b) θ₀ (EuclideanSpace.single a 1) :=
      congr_arg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single a 1))
        (Filter.EventuallyEq.fderiv_eq hev_unb)
    have h_lhs :
        fderiv ℝ (fun θ : EuclideanSpace ℝ (Fin d) ↦ ∑ ω, (∏ j, ∏ n, f j θ (ω j n)) * T ω b) θ₀
            (EuclideanSpace.single a 1) =
          ∑ ω, (∏ j, ∏ n, f j θ₀ (ω j n)) * (T ω b * multiSampleScore f N θ₀ ω a) := by
      have hfun_eq : (fun θ : EuclideanSpace ℝ (Fin d) ↦
            ∑ ω, (∏ j, ∏ n, f j θ (ω j n)) * T ω b) =
          ∑ ω, fun θ : EuclideanSpace ℝ (Fin d) ↦ (∏ j, ∏ n, f j θ (ω j n)) * T ω b := by
        ext θ; simp
      rw [hfun_eq, fderiv_sum (u := Finset.univ)
        (A := fun ω (θ : EuclideanSpace ℝ (Fin d)) ↦ (∏ j, ∏ n, f j θ (ω j n)) * T ω b)
        (fun ω _ ↦ (hprod_diff_all ω).mul (differentiableAt_const (T ω b)))]
      simp only [sum_apply]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [fderiv_mul_const (hprod_diff_all ω), smul_apply, smul_eq_mul, h_log_fderiv_prod ω a]
      ring
    have h_rhs :
        fderiv ℝ (fun θ : EuclideanSpace ℝ (Fin d) ↦ θ b) θ₀ (EuclideanSpace.single a 1) =
          if a = b then 1 else 0 := by
      have hproj : (fun θ : EuclideanSpace ℝ (Fin d) ↦ θ b) =
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) b) := rfl
      rw [hproj, ContinuousLinearMap.fderiv]
      simp [PiLp.proj_apply, PiLp.single_apply, eq_comm]
    rw [← h_lhs, h_fderiv_sum, h_rhs]
  have h_two_coord : ∀ (j₁ j₂ : Fin J) (n₁ : Fin (N j₁)) (n₂ : Fin (N j₂))
      (hneq : (⟨j₁, n₁⟩ : (j : Fin J) × Fin (N j)) ≠ ⟨j₂, n₂⟩) (a b : Fin d),
      ∫ ω, scoreVec (f j₁) θ₀ (ω j₁ n₁) a * scoreVec (f j₂) θ₀ (ω j₂ n₂) b ∂P = 0 := by
    intro j₁ j₂ n₁ n₂ hneq a b
    have hind : IndepFun (fun ω ↦ ω j₁ n₁) (fun ω ↦ ω j₂ n₂) P :=
      hP_indep.indepFun hneq
    have hm1 : Measurable (fun u : 𝒮 ↦ scoreVec (f j₁) θ₀ u a) :=
      fun s _ ↦ (Set.toFinite _).measurableSet
    have hm2 : Measurable (fun u : 𝒮 ↦ scoreVec (f j₂) θ₀ u b) :=
      fun s _ ↦ (Set.toFinite _).measurableSet
    have hind_s : IndepFun (fun ω ↦ scoreVec (f j₁) θ₀ (ω j₁ n₁) a)
        (fun ω ↦ scoreVec (f j₂) θ₀ (ω j₂ n₂) b) P :=
      hind.comp hm1 hm2
    have hcoord_meas : ∀ (j : Fin J) (n : Fin (N j)) (c : Fin d),
        AEStronglyMeasurable (fun ω : (j : Fin J) → Fin (N j) → 𝒮 ↦
          scoreVec (f j) θ₀ (ω j n) c) P := fun j n c ↦
      Measurable.aestronglyMeasurable fun s _ ↦ (Set.toFinite _).measurableSet
    have hmul_int :
        ∫ ω, ((fun ω' : (j : Fin J) → Fin (N j) → 𝒮 ↦ scoreVec (f j₁) θ₀ (ω' j₁ n₁) a) *
          (fun ω' : (j : Fin J) → Fin (N j) → 𝒮 ↦ scoreVec (f j₂) θ₀ (ω' j₂ n₂) b)) ω ∂P =
        (∫ ω, scoreVec (f j₁) θ₀ (ω j₁ n₁) a ∂P) *
          (∫ ω, scoreVec (f j₂) θ₀ (ω j₂ n₂) b ∂P) :=
      hind_s.integral_mul_eq_mul_integral (hcoord_meas j₁ n₁ a) (hcoord_meas j₂ n₂ b)
    rw [show (∫ ω, scoreVec (f j₁) θ₀ (ω j₁ n₁) a * scoreVec (f j₂) θ₀ (ω j₂ n₂) b ∂P) =
        ∫ ω, ((fun ω' : (j : Fin J) → Fin (N j) → 𝒮 ↦ scoreVec (f j₁) θ₀ (ω' j₁ n₁) a) *
          (fun ω' : (j : Fin J) → Fin (N j) → 𝒮 ↦ scoreVec (f j₂) θ₀ (ω' j₂ n₂) b)) ω ∂P from
        rfl, hmul_int]
    have h1 : ∫ ω, scoreVec (f j₁) θ₀ (ω j₁ n₁) a ∂P = 0 := by
      rw [hP_fintype_int, singleCoord_expectation_eq N (fun j' u ↦ f j' θ₀ u) hsum₀ j₁ n₁
        (fun u ↦ scoreVec (f j₁) θ₀ u a)]
      exact sum_mul_scoreVec_eq_zero (hsum j₁) (hpos j₁) (hdiff j₁) a
    rw [h1, zero_mul]
  have h_score_cov : ∀ a b : Fin d,
      ∫ ω, multiSampleScore f N θ₀ ω a * multiSampleScore f N θ₀ ω b ∂P =
        (∑ j : Fin J, (N j : ℝ) • discreteFisherMatrix (f j) θ₀) a b := by
    intro a b
    simp_rw [multiSampleScore_apply]
    have h_sigma : ∀ ω : (j : Fin J) → Fin (N j) → 𝒮,
        (∑ j : Fin J, ∑ n : Fin (N j), scoreVec (f j) θ₀ (ω j n) a) *
          (∑ j : Fin J, ∑ n : Fin (N j), scoreVec (f j) θ₀ (ω j n) b) =
        ∑ p : (j : Fin J) × Fin (N j), ∑ q : (j : Fin J) × Fin (N j),
          scoreVec (f p.1) θ₀ (ω p.1 p.2) a * scoreVec (f q.1) θ₀ (ω q.1 q.2) b := by
      intro ω
      rw [← Fintype.sum_sigma' (f := fun j n ↦ scoreVec (f j) θ₀ (ω j n) a),
        ← Fintype.sum_sigma' (f := fun j n ↦ scoreVec (f j) θ₀ (ω j n) b),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _
    simp_rw [h_sigma]
    rw [integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
    have h_inner : ∀ p : (j : Fin J) × Fin (N j),
        (∫ ω, ∑ q : (j : Fin J) × Fin (N j),
          scoreVec (f p.1) θ₀ (ω p.1 p.2) a * scoreVec (f q.1) θ₀ (ω q.1 q.2) b ∂P) =
          discreteFisherMatrix (f p.1) θ₀ a b := by
      intro p
      rw [integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite), Finset.sum_eq_single p]
      · rw [hP_fintype_int, singleCoord_expectation_eq N (fun j' u ↦ f j' θ₀ u) hsum₀ p.1 p.2
          (fun u ↦ scoreVec (f p.1) θ₀ u a * scoreVec (f p.1) θ₀ u b),
          discreteFisherMatrix_apply]
      · intro q _ hqp
        exact h_two_coord p.1 q.1 p.2 q.2 hqp.symm a b
      · intro hp; exact absurd (Finset.mem_univ p) hp
    simp_rw [h_inner]
    rw [Fintype.sum_sigma' (f := fun j _ ↦ discreteFisherMatrix (f j) θ₀ a b)]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  let I_tot : Matrix (Fin d) (Fin d) ℝ :=
    ∑ j : Fin J, (N j : ℝ) • discreteFisherMatrix (f j) θ₀
  let w : Fin d → ℝ := I_tot⁻¹ *ᵥ v
  have hI_unit : IsUnit I_tot.det := (Matrix.isUnit_iff_isUnit_det I_tot).mp hI_pd.isUnit
  have hIw : I_tot *ᵥ w = v := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv I_tot hI_unit, Matrix.one_mulVec]
  let A_rv : ((j : Fin J) → Fin (N j) → 𝒮) → ℝ := fun ω ↦ v ⬝ᵥ fun a ↦ T ω a - θ₀ a
  let B_rv : ((j : Fin J) → Fin (N j) → 𝒮) → ℝ :=
    fun ω ↦ w ⬝ᵥ fun a ↦ multiSampleScore f N θ₀ ω a
  have hAB_int : ∫ ω, A_rv ω * B_rv ω ∂P = v ⬝ᵥ (I_tot⁻¹ *ᵥ v) := by
    have hpt : ∀ ω, A_rv ω * B_rv ω =
        ∑ a : Fin d, ∑ b : Fin d, v a * w b * ((T ω a - θ₀ a) * multiSampleScore f N θ₀ ω b) := by
      intro ω
      simp only [A_rv, B_rv, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      change v a * (T ω a - θ₀ a) * (w b * multiSampleScore f N θ₀ ω b) =
        v a * w b * ((T ω a - θ₀ a) * multiSampleScore f N θ₀ ω b)
      ring
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
    have hrow : ∀ a : Fin d,
        (∫ ω, ∑ b : Fin d, v a * w b * ((T ω a - θ₀ a) * multiSampleScore f N θ₀ ω b) ∂P) =
          v a * w a := by
      intro a
      rw [integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
      have hterm : ∀ b : Fin d,
          ∫ ω, v a * w b * ((T ω a - θ₀ a) * multiSampleScore f N θ₀ ω b) ∂P =
            v a * w b * (if b = a then 1 else 0) := by
        intro b; rw [integral_const_mul, h_cross b a]
      simp_rw [hterm]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hrow]
    rfl
  have hBB_int : ∫ ω, B_rv ω ^ 2 ∂P = v ⬝ᵥ (I_tot⁻¹ *ᵥ v) := by
    have hpt : ∀ ω, B_rv ω ^ 2 =
        ∑ a : Fin d, ∑ b : Fin d,
          w a * w b * (multiSampleScore f N θ₀ ω a * multiSampleScore f N θ₀ ω b) := by
      intro ω
      simp only [B_rv, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
    have hrow : ∀ a : Fin d,
        (∫ ω, ∑ b : Fin d,
          w a * w b * (multiSampleScore f N θ₀ ω a * multiSampleScore f N θ₀ ω b) ∂P) =
          w a * (∑ b : Fin d, I_tot a b * w b) := by
      intro a
      rw [integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_const_mul, h_score_cov a b]
      change w a * w b * I_tot a b = w a * (I_tot a b * w b)
      ring
    simp_rw [hrow]
    have hdot : (∑ a : Fin d, w a * ∑ b : Fin d, I_tot a b * w b) = w ⬝ᵥ (I_tot *ᵥ w) := rfl
    rw [hdot, hIw, dotProduct_comm]
  have hnonneg : 0 ≤ ∫ ω, (A_rv ω - B_rv ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ ω, (A_rv ω - B_rv ω) ^ 2 ∂P =
      ∫ ω, A_rv ω ^ 2 ∂P - 2 * ∫ ω, A_rv ω * B_rv ω ∂P + ∫ ω, B_rv ω ^ 2 ∂P := by
    have hsq : (fun ω ↦ (A_rv ω - B_rv ω) ^ 2) =
        fun ω ↦ A_rv ω ^ 2 - 2 * (A_rv ω * B_rv ω) + B_rv ω ^ 2 := by
      ext ω; ring
    rw [hsq, integral_add (Integrable.of_finite) (Integrable.of_finite),
      integral_sub (Integrable.of_finite) (Integrable.of_finite), integral_const_mul]
  rw [hexp, hAB_int, hBB_int] at hnonneg
  dsimp only [A_rv, I_tot] at hnonneg ⊢
  linarith

private lemma factorMeasure_apply {𝒮 : Type*} [Fintype 𝒮] [MeasurableSpace 𝒮]
    (pmf : 𝒮 → ℝ) (s : Set 𝒮) :
    (∑ v : 𝒮, ENNReal.ofReal (pmf v) • Measure.dirac v) s =
      ∑ v : 𝒮, ENNReal.ofReal (pmf v) * Measure.dirac v s := by
  classical
  have hsum_apply : ∀ t : Finset 𝒮,
      (∑ v ∈ t, ENNReal.ofReal (pmf v) • Measure.dirac v) s =
        ∑ v ∈ t, (ENNReal.ofReal (pmf v) • Measure.dirac v) s := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
  rw [hsum_apply]
  rfl

private lemma multiGroupMeasure_cylinder {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    [MeasurableSpace 𝒮] {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {N : Fin J → ℕ}
    {θ : EuclideanSpace ℝ (Fin d)}
    (hnn : ∀ j u, 0 ≤ f j θ u) (hsum : ∀ j, ∑ u : 𝒮, f j θ u = 1)
    (S : Finset ((j : Fin J) × Fin (N j)))
    (sets : ((j : Fin J) × Fin (N j)) → Set 𝒮) :
    multiGroupMeasure f N θ
      (⋂ p ∈ S, (fun ω : (j : Fin J) → Fin (N j) → 𝒮 ↦ ω p.1 p.2) ⁻¹' sets p) =
      ∏ p ∈ S, (∑ u : 𝒮, ENNReal.ofReal (f p.1 θ u) • Measure.dirac u) (sets p) := by
  classical
  let μ : Fin J → Measure 𝒮 := fun j ↦ ∑ u : 𝒮, ENNReal.ofReal (f j θ u) • Measure.dirac u
  have : ∀ j : Fin J, IsProbabilityMeasure (μ j) := fun j ↦
    ⟨factorMeasure_univ (f j θ) (hnn j) (hsum j)⟩
  let ν : (j : Fin J) → Measure (Fin (N j) → 𝒮) := fun j ↦ Measure.pi fun _ ↦ μ j
  have : ∀ j : Fin J, IsProbabilityMeasure (ν j) := fun j ↦
    @Measure.pi.instIsProbabilityMeasure (Fin (N j)) (fun _ ↦ 𝒮) _ _ _ (fun _ ↦ inferInstance)
  let B : ∀ j : Fin J, Fin (N j) → Set 𝒮 := fun j n ↦
    if (⟨j, n⟩ : (j' : Fin J) × Fin (N j')) ∈ S then sets ⟨j, n⟩ else Set.univ
  have hset_eq :
      (⋂ p ∈ S, (fun ω : (j : Fin J) → Fin (N j) → 𝒮 ↦ ω p.1 p.2) ⁻¹' sets p) =
        Set.univ.pi fun j ↦ Set.univ.pi fun n ↦ B j n := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, B]
    constructor
    · intro h j n
      split_ifs with hmem
      · exact h ⟨j, n⟩ hmem
      · trivial
    · intro h p hp
      have hjn := h p.1 p.2
      simpa [hp] using hjn
  rw [hset_eq]
  change (Measure.pi ν) (Set.univ.pi fun j ↦ Set.univ.pi fun n ↦ B j n) = ∏ p ∈ S, μ p.1 (sets p)
  rw [Measure.pi_pi]
  have hinner : ∀ j : Fin J, ν j (Set.univ.pi fun n ↦ B j n) = ∏ n : Fin (N j), μ j (B j n) :=
    fun j ↦ Measure.pi_pi _ _
  simp_rw [hinner, ← Fintype.prod_sigma']
  have hprod_eq : ∏ p : (j : Fin J) × Fin (N j), μ p.1 (B p.1 p.2) =
      ∏ p : (j : Fin J) × Fin (N j), if p ∈ S then μ p.1 (sets p) else 1 := by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    dsimp [B]
    split_ifs with hp
    · rfl
    · exact measure_univ
  rw [hprod_eq, Finset.prod_ite_mem, Finset.univ_inter]

/-- Coordinate marginal law of `multiGroupMeasure`: the `n`-th sample in group `j` has
categorical probability `f j θ u` at codeword `u`. -/
theorem multiGroupMeasure_coord_eq {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮] [MeasurableSpace 𝒮]
    [MeasurableSingletonClass 𝒮]
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {N : Fin J → ℕ}
    {θ : EuclideanSpace ℝ (Fin d)}
    (hnn : ∀ j u, 0 ≤ f j θ u) (hsum : ∀ j, ∑ u : 𝒮, f j θ u = 1)
    (j : Fin J) (n : Fin (N j)) (u : 𝒮) :
    multiGroupMeasure f N θ {ω | ω j n = u} = ENNReal.ofReal (f j θ u) := by
  classical
  have hset : ({ω : (j' : Fin J) → Fin (N j') → 𝒮 | ω j n = u}) =
      ⋂ p ∈ ({(⟨j, n⟩ : (j' : Fin J) × Fin (N j'))} : Finset _),
        (fun ω : (j' : Fin J) → Fin (N j') → 𝒮 ↦ ω p.1 p.2) ⁻¹' ({u} : Set 𝒮) := by
    ext ω; simp
  rw [hset, multiGroupMeasure_cylinder hnn hsum, Finset.prod_singleton, factorMeasure_apply]
  rw [Finset.sum_eq_single u]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton u)]
  · intro v _ hvu
    simp [Measure.dirac_apply' _ (measurableSet_singleton u), hvu.symm]
  · intro hu; exact absurd (Finset.mem_univ u) hu

/-- Joint mutual independence of all observations `(j, n)` across the `J` groups under the product
measure `multiGroupMeasure f N θ`. -/
theorem iIndepFun_multiGroupMeasure {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮] [MeasurableSpace 𝒮]
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {N : Fin J → ℕ}
    {θ : EuclideanSpace ℝ (Fin d)}
    (hnn : ∀ j u, 0 ≤ f j θ u) (hsum : ∀ j, ∑ u : 𝒮, f j θ u = 1) :
    iIndepFun (fun (p : (j : Fin J) × Fin (N j)) (ω : (j' : Fin J) → Fin (N j') → 𝒮) ↦
      ω p.1 p.2) (multiGroupMeasure f N θ) := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  rw [multiGroupMeasure_cylinder hnn hsum]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hsingle := multiGroupMeasure_cylinder hnn hsum {p} (fun _ ↦ sets p)
  simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton] at hsingle
  exact hsingle.symm

/-- **Single-sample multivariate discrete Cramér–Rao bound** (referred to in Lemma 1, lines
603–605): for any unbiased estimator `T : 𝒮 → Fin d → ℝ` based on
one quantized sample `U ~ f θ₀`, and every direction `v : Fin d → ℝ`,
`v ⬝ᵥ ((discreteFisherMatrix f θ₀)⁻¹ *ᵥ v) ≤ ∫ u, (v ⬝ᵥ fun a ↦ T u a - θ₀ a) ^ 2 ∂P`. -/
theorem discreteCramerRao_single_le {d : ℕ} {𝒮 : Type*} [Fintype 𝒮] [MeasurableSpace 𝒮]
    [MeasurableSingletonClass 𝒮]
    {f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {θ₀ : EuclideanSpace ℝ (Fin d)}
    (P : Measure 𝒮) [IsProbabilityMeasure P]
    (hP_law : ∀ u : 𝒮, P {u} = ENNReal.ofReal (f θ₀ u))
    (hpos : ∀ u, 0 < f θ₀ u)
    (hsum : ∀ᶠ θ in 𝓝 θ₀, ∑ u : 𝒮, f θ u = 1)
    (hdiff : ∀ u, DifferentiableAt ℝ (fun θ ↦ f θ u) θ₀)
    {T : 𝒮 → Fin d → ℝ}
    (hT_unbiased : ∀ᶠ θ in 𝓝 θ₀, ∀ a : Fin d, (∑ u : 𝒮, f θ u * T u a) = θ a)
    (hI_pd : (discreteFisherMatrix f θ₀).PosDef)
    (v : Fin d → ℝ) :
    v ⬝ᵥ ((discreteFisherMatrix f θ₀)⁻¹ *ᵥ v) ≤
      ∫ u, (v ⬝ᵥ fun a ↦ T u a - θ₀ a) ^ 2 ∂P := by
  classical
  let e : 𝒮 → ((j : Fin 1) → Fin 1 → 𝒮) := fun u _ _ ↦ u
  have he_meas : Measurable e := measurable_of_finite e
  let Q : Measure ((j : Fin 1) → Fin 1 → 𝒮) := P.map e
  have : IsProbabilityMeasure Q := ⟨by
    dsimp [Q]
    rw [Measure.map_apply he_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hQ_law : ∀ (j : Fin 1) (n : Fin 1) (u : 𝒮),
      Q {ω | ω j n = u} = ENNReal.ofReal (f θ₀ u) := fun j n u ↦ by
    have hpre : e ⁻¹' {ω : (j' : Fin 1) → Fin 1 → 𝒮 | ω j n = u} = {u} := by
      ext x; simp [e]
    have hmeas_set : MeasurableSet {ω : (j' : Fin 1) → Fin 1 → 𝒮 | ω j n = u} :=
      (measurableSet_singleton u).preimage ((measurable_pi_apply n).comp (measurable_pi_apply j))
    dsimp [Q]
    rw [Measure.map_apply he_meas hmeas_set, hpre, hP_law u]
  have hQ_indep :
      iIndepFun (fun (p : (j : Fin 1) × Fin 1) (ω : (j' : Fin 1) → Fin 1 → 𝒮) ↦ ω p.1 p.2) Q := by
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hS : S.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hS
      have hsub : Subsingleton ((j : Fin 1) × Fin 1) :=
        ⟨fun a b ↦ Sigma.ext (Subsingleton.elim _ _) (heq_of_eq (Subsingleton.elim _ _))⟩
      have hSeq : S = {p₀} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hp₀, fun q _ ↦ Subsingleton.elim q p₀⟩
      rw [hSeq]
      simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp [measure_univ]
  have hT'_unb : ∀ᶠ θ in 𝓝 θ₀,
      ∀ a : Fin d, (∑ ω : (j : Fin 1) → Fin 1 → 𝒮,
        (∏ _ : Fin 1, ∏ _ : Fin 1, f θ (ω 0 0)) * T (ω 0 0) a) = θ a := by
    filter_upwards [hT_unbiased] with θ hθ a
    let e0 : ((j : Fin 1) → Fin 1 → 𝒮) ≃ 𝒮 :=
      { toFun := fun ω ↦ ω 0 0
        invFun := e
        left_inv := fun ω ↦ by ext j n; simp [e, Fin.eq_zero j, Fin.eq_zero n]
        right_inv := fun _ ↦ rfl }
    have hsum_eq : (∑ ω : (j : Fin 1) → Fin 1 → 𝒮,
        (∏ _ : Fin 1, ∏ _ : Fin 1, f θ (ω 0 0)) * T (ω 0 0) a) =
        ∑ u : 𝒮, f θ u * T u a := by
      refine Fintype.sum_equiv e0 _ (fun u ↦ f θ u * T u a) fun ω ↦ ?_
      simp [e0]
    rw [hsum_eq, hθ a]
  have h_pd1 : (∑ _ : Fin 1, ((1 : ℕ) : ℝ) • discreteFisherMatrix f θ₀).PosDef := by
    simpa using hI_pd
  have hcr := discreteCramerRao_le (f := fun _ : Fin 1 ↦ f) (fun _ ↦ 1) Q
    (fun j n u ↦ by
      have hj : j = 0 := Fin.eq_zero j
      have hn : n = 0 := Fin.eq_zero n
      simpa [hj, hn] using hQ_law j n u)
    hQ_indep (fun _ ↦ hpos) (fun _ ↦ hsum) (fun _ ↦ hdiff)
    (T := fun ω ↦ T (ω 0 0)) (by
      filter_upwards [hT'_unb] with θ hθ a
      simpa [Fin.prod_univ_one] using hθ a)
    h_pd1 v
  have hint_eq : ∫ ω, (v ⬝ᵥ fun a ↦ T (ω 0 0) a - θ₀ a) ^ 2 ∂Q =
      ∫ u, (v ⬝ᵥ fun a ↦ T u a - θ₀ a) ^ 2 ∂P := by
    dsimp [Q]
    rw [integral_map he_meas.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  simpa only [Fin.sum_univ_one, Nat.cast_one, one_smul] using hcr.trans_eq hint_eq

end Papers.arxiv_1208_4161

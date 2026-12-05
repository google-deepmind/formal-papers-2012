module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mostafa Hassanlou, Hamid Vaezi, "Weighted composition operators on weak vector-valued weighted
Bergman spaces and Hardy spaces", arXiv:1211.6399 (v1, 2012-11-27),
https://arxiv.org/abs/1211.6399. Original paper copyright (c) 2012 Mostafa Hassanlou and
Hamid Vaezi, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.DiskCoefficient.BergmanMultiplier
public import Papers.arxiv_1211_6399.Dvoretzky
public import Papers.arxiv_1211_6399.WeightedComposition

/-!
# Bergman Weighted Composition Operator Norm Equivalence (Theorem 2.3, (2.4))

This module constructs the Bergman Dvoretzky polynomial test functions
`Papers.arxiv_1211_6399.WeakWeightedBergmanSpace.dvoretzkyTestPoly` ($2 \le p < \infty$) and
proves Theorem 2.3 ((2.4)): for any complex infinite-dimensional normed space `X`,
$2 \le p < \infty$, analytic weight $v = |\mu|$ with zero-free holomorphic $\mu$ on $\mathbb{D}$,
weight $v'$, analytic $u : \mathbb{D} \to \mathbb{C}$, and analytic self-map
$\varphi : \mathbb{D} \to \mathbb{D}$, any bounded weighted composition operator
$T : wA_v^p(X) \to A_{v'}^p(X)$ forces integrability of the Bergman kernel and satisfies the
two-sided norm comparability
$$c_p \left(\int_{\mathbb{D}} \frac{|u(z)|^p v'(z)}{(1 - |\varphi(z)|^2)^2 v(\varphi(z))}\,
  \mathrm{d}A(z)\right)^{1/p} \le \|T\| \le
  \left(\int_{\mathbb{D}} \frac{|u(z)|^p v'(z)}{(1 - |\varphi(z)|^2)^2 v(\varphi(z))}\,
  \mathrm{d}A(z)\right)^{1/p}$$
with a constant $c_p > 0$ depending only on $p$.

## Main declarations

* `Papers.arxiv_1211_6399.WeakWeightedBergmanSpace.dvoretzkyTestPoly`,
  `Papers.arxiv_1211_6399.WeakWeightedBergmanSpace.norm_dvoretzkyTestPoly_le`: Dvoretzky
  polynomial test functions in $wA_v^p(X)$ with uniform norm bound
  `DiskBergmanSpace.bergmanCoeffMultiplierConst p`.
* `Papers.arxiv_1211_6399.bergmanWeightedCompLowerConst`,
  `Papers.arxiv_1211_6399.bergmanWeightedCompLowerConst_pos`: explicit positive constant
  $c_p > 0$ depending only on $p \ge 2$.
* `Papers.arxiv_1211_6399.integrable_bergmanWeightedCompIntegrand_of_realizes`,
  `Papers.arxiv_1211_6399.lower_le_norm_weightedCompBergman_of_realizes`,
  `Papers.arxiv_1211_6399.weightedCompBergman_norm_equiv`,
  `Papers.arxiv_1211_6399.weightedCompBergman_bounded_iff`: Theorem 2.3 ((2.4))
  establishing automatic kernel integrability, two-sided operator-norm equivalence, and the
  boundedness characterization.

## Source correspondence

In `main.tex` (arXiv:1211.6399v1):
- Section 2 (Theorem 2.3, (2.4), lines 141-184):
  `Papers.arxiv_1211_6399.WeakWeightedBergmanSpace.dvoretzkyTestPoly`,
  `Papers.arxiv_1211_6399.lower_le_norm_weightedCompBergman_of_realizes`,
  `Papers.arxiv_1211_6399.weightedCompBergman_norm_equiv`,
  `Papers.arxiv_1211_6399.weightedCompBergman_bounded_iff`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1211_6399

open Complex

/-! ### Section 1: Dvoretzky Polynomial Test Functions in $wA_v^p(X)$ -/

namespace WeakWeightedBergmanSpace

private lemma dvoretzkyTestPoly_differentiableOn {v : DiskWeight} {μ : ℂ → ℂ}
    (hv : HasAnalyticModulus v μ) (p : ℝ) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (T : EuclideanSpace ℂ (Fin n) →L[ℂ] X)
    (e : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z •
        ∑ j : Fin n, (((((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) •
          T (e j)) (ball (0 : ℂ) 1) :=
  (differentiableOn_analyticPowerRoot hv.1 hv.2.1 _).smul <|
    DifferentiableOn.fun_sum fun j _ ↦
      ((differentiableOn_const _).mul (differentiableOn_pow (𝕜 := ℂ) (j.1 + 1))).smul_const
        (T (e j))

section DvoretzkyTest

variable {v : DiskWeight} {μ : ℂ → ℂ} (hv : HasAnalyticModulus v μ) {p : ℝ} (hp : 2 ≤ p)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {n : ℕ}
  (T : EuclideanSpace ℂ (Fin n) →L[ℂ] X)
  (e : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
  (hT : ∀ a : Fin n → ℂ, ‖∑ j : Fin n, a j • T (e j)‖ ≤ √(∑ j : Fin n, ‖a j‖ ^ 2))

private noncomputable def dvoretzkyScalarPoly (xstar : StrongDual ℂ X) : DiskBergmanSpace p :=
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  let c : Fin n → ℂ := fun j ↦ xstar (T (e j))
  ∑ j : Fin n, (c j * ((((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ)) •
    DiskBergmanSpace.monomial p (j.1 + 1)

private lemma dvoretzkyScalarPoly_apply_of_mem (xstar : StrongDual ℂ X) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    dvoretzkyScalarPoly (p := p) hp T e xstar z = xstar (∑ j : Fin n,
      (((((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) • T (e j)) := by
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  dsimp only [dvoretzkyScalarPoly]
  rw [← DiskBergmanSpace.evalCLM_apply z hz, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, DiskBergmanSpace.evalCLM_apply, DiskBergmanSpace.monomial_apply_of_mem _ _ hz,
    smul_eq_mul, map_smul, smul_eq_mul]
  ring

include hp hT in
private lemma norm_dvoretzkyScalarPoly_le {xstar : StrongDual ℂ X} (hxstar : ‖xstar‖ ≤ 1) :
    let _ : Fact (1 ≤ p) := ⟨by linarith⟩
    ‖dvoretzkyScalarPoly (p := p) hp T e xstar‖ ≤
      DiskBergmanSpace.bergmanCoeffMultiplierConst p := by
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  let c : Fin n → ℂ := fun j ↦ xstar (T (e j))
  have hsqrt : √(∑ j : Fin n, ‖c j‖ ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (sum_norm_dual_apply_sq_le_one hT hxstar)
  calc ‖dvoretzkyScalarPoly (p := p) hp T e xstar‖
      ≤ DiskBergmanSpace.bergmanCoeffMultiplierConst p * √(∑ j : Fin n, ‖c j‖ ^ 2) :=
        DiskBergmanSpace.norm_sum_rpow_mul_monomial_fin_le hp n c
    _ ≤ DiskBergmanSpace.bergmanCoeffMultiplierConst p * 1 :=
        mul_le_mul_of_nonneg_left hsqrt (DiskBergmanSpace.bergmanCoeffMultiplierConst_pos hp).le
    _ = DiskBergmanSpace.bergmanCoeffMultiplierConst p := mul_one _

include hp in
private lemma memLp_dvoretzkyTestPoly_dual (xstar : StrongDual ℂ X) :
    MemLp (fun z ↦ xstar (analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z •
      ∑ j : Fin n, (((((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) •
        T (e j))) (ENNReal.ofReal p) v.areaMeasure := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  have hcont : ContinuousOn (fun z ↦ xstar (analyticPowerRoot hv.1 hv.2.1
      ((-(1 / p) : ℝ) : ℂ) z • ∑ j : Fin n,
        (((((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) • T (e j)))
      (ball (0 : ℂ) 1) :=
    xstar.continuous.comp_continuousOn (dvoretzkyTestPoly_differentiableOn hv p T e).continuousOn
  have haesm : AEStronglyMeasurable (fun z ↦ xstar (analyticPowerRoot hv.1 hv.2.1
      ((-(1 / p) : ℝ) : ℂ) z • ∑ j : Fin n,
        (((((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) • T (e j)))
      v.areaMeasure := by
    rw [DiskWeight.areaMeasure_def]
    exact (aestronglyMeasurable_diskAreaMeasure_of_continuousOn hcont).mono_ac
      (withDensity_absolutelyContinuous _ _)
  refine (integrable_norm_rpow_iff haesm (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hp0.le]
  apply v.integrable_areaMeasure_real_iff.mpr
  refine (dvoretzkyScalarPoly (p := p) hp T e xstar).integrable_norm_rpow.congr
    (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  dsimp only
  rw [dvoretzkyScalarPoly_apply_of_mem hp T e xstar hz, xstar.map_smul, smul_eq_mul, norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    hv.norm_analyticPowerRoot_neg_one_div_rpow hp0 hz, mul_comm (v z)⁻¹, mul_assoc,
    inv_mul_cancel₀ (v.pos hz).ne', mul_one]

include hp in
private lemma eLpNorm_dvoretzkyTestPoly_dual (xstar : StrongDual ℂ X) :
    let _ : Fact (1 ≤ p) := ⟨by linarith⟩
    (eLpNorm (fun z ↦ xstar (analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z •
      ∑ j : Fin n, (((((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) •
        T (e j))) (ENNReal.ofReal p) v.areaMeasure).toReal =
      ‖dvoretzkyScalarPoly (p := p) hp T e xstar‖ := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  let P := dvoretzkyScalarPoly (p := p) hp T e xstar
  let sc : WeightedBergmanSpace v p ℂ := WeightedBergmanSpace.mkOfDifferentiableOn v p
    (fun z ↦ xstar (analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z • ∑ j : Fin n,
      (((((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) • T (e j)))
    (xstar.differentiable.comp_differentiableOn (dvoretzkyTestPoly_differentiableOn hv p T e))
    (memLp_dvoretzkyTestPoly_dual hv hp T e xstar)
  have hsc_eq : (eLpNorm (fun z ↦ xstar (analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z •
      ∑ j : Fin n, (((((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) •
        T (e j))) (ENNReal.ofReal p) v.areaMeasure).toReal = ‖sc‖ := by
    rw [WeightedBergmanSpace.norm_eq_eLpNorm]
    congr 1
    refine eLpNorm_congr_ae (v.ae_mem_ball_areaMeasure.mono fun z hz ↦ ?_)
    dsimp only [sc]
    rw [WeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz]
  rw [hsc_eq]
  refine Real.rpow_left_injOn hp0.ne' (norm_nonneg sc) (norm_nonneg P) ?_
  dsimp only
  rw [sc.norm_rpow_eq_integral_diskAreaMeasure, P.norm_rpow_eq_integral]
  refine integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  dsimp only [sc, P]
  rw [WeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz,
    dvoretzkyScalarPoly_apply_of_mem hp T e xstar hz, xstar.map_smul, smul_eq_mul, norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    hv.norm_analyticPowerRoot_neg_one_div_rpow hp0 hz, mul_comm (v z)⁻¹, mul_assoc,
    inv_mul_cancel₀ (v.pos hz).ne', mul_one]

/-- Dvoretzky polynomial test function
`z ↦ analyticPowerRoot hv.1 hv.2.1 (-(1 / p)) z •
  ∑ j : Fin n, (((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℂ) * z ^ (j.1 + 1) • T (e j)`
in `WeakWeightedBergmanSpace v p X` for `2 ≤ p`. -/
def dvoretzkyTestPoly : WeakWeightedBergmanSpace v p X :=
  mkOfDifferentiableOn v p
    (fun z : ℂ ↦ analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z •
      ∑ j : Fin n,
        (((((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) • T (e j))
    (by exact dvoretzkyTestPoly_differentiableOn hv p T e)
    (by exact memLp_dvoretzkyTestPoly_dual hv hp T e)
    (by
      refine ⟨DiskBergmanSpace.bergmanCoeffMultiplierConst p,
        (DiskBergmanSpace.bergmanCoeffMultiplierConst_pos hp).le,
        fun xstar hxstar ↦ ?_⟩
      rw [eLpNorm_dvoretzkyTestPoly_dual hv hp T e xstar]
      exact norm_dvoretzkyScalarPoly_le hp T e hT hxstar)

/-- Definitional expansion of `WeakWeightedBergmanSpace.dvoretzkyTestPoly`. -/
theorem dvoretzkyTestPoly_def (z : ℂ) :
    dvoretzkyTestPoly hv hp T e hT z = (ball (0 : ℂ) 1).indicator
      (fun w : ℂ ↦ analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) w •
        ∑ j : Fin n,
          (((((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * w ^ (j.1 + 1)) • T (e j)) z :=
  rfl

@[simp, grind =]
theorem dvoretzkyTestPoly_apply_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    dvoretzkyTestPoly hv hp T e hT z =
      analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z •
        ∑ j : Fin n,
          (((((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) • T (e j) :=
  mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `WeakWeightedBergmanSpace.dvoretzkyTestPoly` vanishes. -/
@[grind =]
theorem dvoretzkyTestPoly_apply_of_notMem {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    dvoretzkyTestPoly hv hp T e hT z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem _ _ _ _ _ _ hz

/-- Uniform $wA_v^p(X)$-norm bound on `dvoretzkyTestPoly` for `2 ≤ p`:
`‖dvoretzkyTestPoly hv hp T e hT‖ ≤ DiskBergmanSpace.bergmanCoeffMultiplierConst p`. -/
theorem norm_dvoretzkyTestPoly_le :
    let _ : Fact (1 ≤ p) := ⟨by linarith⟩
    ‖dvoretzkyTestPoly hv hp T e hT‖ ≤ DiskBergmanSpace.bergmanCoeffMultiplierConst p := by
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  refine norm_le_of_forall_scalarComp_le _ fun xstar hxstar ↦ ?_
  have heq : (dvoretzkyTestPoly hv hp T e hT).scalarComp xstar =
      WeightedBergmanSpace.mkOfDifferentiableOn v p
        (fun z ↦ xstar (analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z • ∑ j : Fin n,
          (((((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) • T (e j)))
        (xstar.differentiable.comp_differentiableOn (dvoretzkyTestPoly_differentiableOn hv p T e))
        (memLp_dvoretzkyTestPoly_dual hv hp T e xstar) := by
    ext z hz
    rw [scalarComp_apply, dvoretzkyTestPoly_apply_of_mem hv hp T e hT hz,
      WeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz]
  rw [heq, WeightedBergmanSpace.norm_eq_eLpNorm]
  have hcone : (eLpNorm ((WeightedBergmanSpace.mkOfDifferentiableOn v p
      (fun z ↦ xstar (analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z • ∑ j : Fin n,
        (((((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * z ^ (j.1 + 1)) • T (e j)))
      (xstar.differentiable.comp_differentiableOn (dvoretzkyTestPoly_differentiableOn hv p T e))
      (memLp_dvoretzkyTestPoly_dual hv hp T e xstar)) : ℂ → ℂ)
      (ENNReal.ofReal p) v.areaMeasure).toReal =
      ‖dvoretzkyScalarPoly (p := p) hp T e xstar‖ := by
    rw [← eLpNorm_dvoretzkyTestPoly_dual hv hp T e xstar]
    congr 1
    exact eLpNorm_congr_ae (v.ae_mem_ball_areaMeasure.mono fun z hz ↦ by
      dsimp only
      exact WeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem v p _ _ _ hz)
  rw [hcone]
  exact norm_dvoretzkyScalarPoly_le hp T e hT hxstar

end DvoretzkyTest

end WeakWeightedBergmanSpace

/-! ### Section 2: Lower Bound and Two-Sided Norm Equivalence (Theorem 2.3) -/

section BergmanNormEquivalence

private lemma measurable_of_continuousOn_ball_of_eq_zero' {g : ℂ → ℝ}
    (hg : ContinuousOn g (ball (0 : ℂ) 1)) (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → g z = 0) :
    Measurable g := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hopen : IsOpen (ball (0 : ℂ) 1 ∩ g ⁻¹' U) :=
    hg.isOpen_inter_preimage isOpen_ball hU
  by_cases h0U : (0 : ℝ) ∈ U
  · have hpre : g ⁻¹' U = (ball (0 : ℂ) 1 ∩ g ⁻¹' U) ∪ (ball (0 : ℂ) 1)ᶜ := by
      ext z
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp [hz]
      · simp [hz, h0 hz, h0U]
    rw [hpre]
    exact hopen.measurableSet.union isOpen_ball.measurableSet.compl
  · have hpre : g ⁻¹' U = ball (0 : ℂ) 1 ∩ g ⁻¹' U := by
      ext z
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp [hz]
      · simp [hz, h0 hz, h0U]
    rw [hpre]
    exact hopen.measurableSet

private lemma exists_unit_vector_of_not_finiteDimensional {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (hX : ¬ FiniteDimensional ℂ X) : ∃ x : X, ‖x‖ = 1 := by
  have hnt : Nontrivial X := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hX inferInstance
  obtain ⟨y, hy⟩ := exists_ne (0 : X)
  refine ⟨((‖y‖⁻¹ : ℝ) : ℂ) • y, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

/-- Series lower-bound constant for the Bergman exponent `4 / p` (`2 ≤ p`). -/
def bergmanSeriesLowerConst (p : ℝ) (hp : 2 ≤ p) : ℝ :=
  (Real.exists_pos_mul_rpow_le_tsum_rpow_mul_pow (β := 4 / p)
    (div_pos (by norm_num) (by linarith))).choose

private lemma bergmanSeriesLowerConst_pos {p : ℝ} (hp : 2 ≤ p) :
    0 < bergmanSeriesLowerConst p hp :=
  (Real.exists_pos_mul_rpow_le_tsum_rpow_mul_pow (β := 4 / p)
    (div_pos (by norm_num) (by linarith))).choose_spec.1

private lemma bergmanSeriesLowerConst_spec {p : ℝ} (hp : 2 ≤ p) {t : ℝ}
    (ht : t ∈ Set.Ico (1 / 2 : ℝ) 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (4 / p - 1)) * t ^ (k + 1)) ∧
      bergmanSeriesLowerConst p hp * (1 - t) ^ (-(4 / p)) ≤
        ∑' k : ℕ, ((k + 1 : ℝ) ^ (4 / p - 1)) * t ^ (k + 1) :=
  (Real.exists_pos_mul_rpow_le_tsum_rpow_mul_pow (β := 4 / p)
    (div_pos (by norm_num) (by linarith))).choose_spec.2 t ht

/-- Explicit positive lower-bound constant `c_p > 0` (depending only on `p`) in Theorem 2.3
((2.4)) for `2 ≤ p` (defaulting to `1` for `p < 2`). -/
def bergmanWeightedCompLowerConst (p : ℝ) : ℝ :=
  @dite ℝ (2 ≤ p) (Classical.propDecidable _)
    (fun hp ↦
      (4 + (2 : ℝ) ^ p * DiskBergmanSpace.bergmanCoeffMultiplierConst p ^ p *
        bergmanSeriesLowerConst p hp ^ (-(p / 2))) ^ (-(1 / p)))
    (fun _ ↦ 1)

/-- Positivity of `Papers.arxiv_1211_6399.bergmanWeightedCompLowerConst p` for `2 ≤ p`. -/
theorem bergmanWeightedCompLowerConst_pos {p : ℝ} (hp : 2 ≤ p) :
    0 < bergmanWeightedCompLowerConst p := by
  unfold bergmanWeightedCompLowerConst
  rw [dite_eq_left hp]
  have h1 : 0 < 4 + (2 : ℝ) ^ p * DiskBergmanSpace.bergmanCoeffMultiplierConst p ^ p *
      bergmanSeriesLowerConst p hp ^ (-(p / 2)) := by
    have hCp := (DiskBergmanSpace.bergmanCoeffMultiplierConst_pos hp).le
    have hcs := (bergmanSeriesLowerConst_pos hp).le
    positivity
  exact Real.rpow_pos_of_pos h1 _

private lemma lintegral_bergman_tail_bound {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ}
    [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : ¬ FiniteDimensional ℂ X) (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ}
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (T : WeakWeightedBergmanSpace v p X →L[ℂ] WeightedBergmanSpace v' p X)
    (hT : ∀ f : WeakWeightedBergmanSpace v p X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z)) :
    ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ p * v' z / v (φ z)) ∂diskAreaMeasure ≤
      ENNReal.ofReal (‖T‖ ^ p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  obtain ⟨x, hx⟩ := exists_unit_vector_of_not_finiteDimensional hX
  let g : WeakWeightedBergmanSpace v p X := WeakWeightedBergmanSpace.analyticRootSmul hv p x
  have hg_norm : ‖g‖ = 1 := by
    rw [WeakWeightedBergmanSpace.norm_analyticRootSmul, hx]
  have hTg_norm : ‖T g‖ ≤ ‖T‖ := by
    calc ‖T g‖ ≤ ‖T‖ * ‖g‖ := T.le_opNorm g
      _ = ‖T‖ := by rw [hg_norm, mul_one]
  have hTg_pow : ‖T g‖ ^ p ≤ ‖T‖ ^ p :=
    Real.rpow_le_rpow (norm_nonneg (T g)) hTg_norm hp0.le
  have hint_Tg : Integrable (fun z ↦ ‖(T g) z‖ ^ p * v' z) diskAreaMeasure :=
    v'.integrable_areaMeasure_real_iff.mp (T g).integrable_norm_rpow
  have heq_lint : ENNReal.ofReal (‖T g‖ ^ p) =
      ∫⁻ z, ENNReal.ofReal (‖(T g) z‖ ^ p * v' z) ∂diskAreaMeasure := by
    rw [(T g).norm_rpow_eq_integral_diskAreaMeasure]
    exact ofReal_integral_eq_lintegral_ofReal hint_Tg
      (Eventually.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (v'.nonneg _))
  refine le_trans ?_ (heq_lint.symm ▸ ENNReal.ofReal_le_ofReal hTg_pow)
  refine lintegral_mono_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  apply ENNReal.ofReal_le_ofReal
  rw [hT g z hz]
  dsimp only [g]
  rw [WeakWeightedBergmanSpace.analyticRootSmul_apply_of_mem hv p x (hφ_maps hz),
    smul_smul, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    hv.norm_analyticPowerRoot_neg_one_div_rpow hp0 (hφ_maps hz), hx,
    Real.one_rpow, mul_one, div_eq_mul_inv]
  ring_nf; rfl

private noncomputable def bergmanPartialKernel (u φ : ℂ → ℂ) (v v' : DiskWeight)
    (p : ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  (∑ k ∈ Finset.range n,
      ((k + 1 : ℕ) : ℝ) ^ (4 / p - 1) * (‖φ z‖ ^ 2) ^ (k + 1)) ^ (p / 2) *
    (‖u z‖ ^ p * v' z / v (φ z))

private lemma bergmanPartialKernel_nonneg (u φ : ℂ → ℂ) (v v' : DiskWeight) (p : ℝ) (n : ℕ)
    (z : ℂ) : 0 ≤ bergmanPartialKernel u φ v v' p n z :=
  mul_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (sq_nonneg _) _)) _)
    (div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (v'.nonneg z)) (v.nonneg _))

private lemma bergmanPartialKernel_mono {u φ : ℂ → ℂ} {v v' : DiskWeight} {p : ℝ} (hp : 2 ≤ p)
    (z : ℂ) : Monotone (fun n : ℕ ↦ bergmanPartialKernel u φ v v' p n z) := by
  intro m n hmn
  refine mul_le_mul_of_nonneg_right ?_
    (div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (v'.nonneg z)) (v.nonneg _))
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (sq_nonneg _) _))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (sq_nonneg _) _))
    (by linarith)

private lemma measurable_bergmanPartialKernel {u φ : ℂ → ℂ} {v v' : DiskWeight} {p : ℝ}
    (hp : 2 ≤ p) (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (n : ℕ) : Measurable (bergmanPartialKernel u φ v v' p n) := by
  refine measurable_of_continuousOn_ball_of_eq_zero' ?_ fun z hz ↦ ?_
  · refine (((continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul
        ((hφ.continuousOn.norm.pow 2).pow (k + 1))).rpow_const fun _ _ ↦
        Or.inr (by linarith)).mul ?_)
    refine ((hu.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
      v'.continuousOn).div (v.continuousOn.comp hφ.continuousOn hφ_maps)
      fun z hz ↦ (v.pos (hφ_maps hz)).ne'
  · simp [bergmanPartialKernel, v'.apply_of_notMem hz]

private lemma lintegral_bergmanPartialKernel_le {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ}
    (hp : 2 ≤ p) [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : ¬ FiniteDimensional ℂ X) (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ}
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (T : WeakWeightedBergmanSpace v p X →L[ℂ] WeightedBergmanSpace v' p X)
    (hT : ∀ f : WeakWeightedBergmanSpace v p X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z))
    (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (bergmanPartialKernel u φ v v' p n z) ∂diskAreaMeasure ≤
      ENNReal.ofReal ((2 : ℝ) ^ p *
        DiskBergmanSpace.bergmanCoeffMultiplierConst p ^ p * ‖T‖ ^ p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  obtain ⟨Sn, en, hSn⟩ :=
    exists_almost_euclidean_embedding_norm_le_one hX zero_lt_one n
  have hSn_ub : ∀ a : Fin n → ℂ, ‖∑ j : Fin n, a j • Sn (en j)‖ ≤ √(∑ j : Fin n, ‖a j‖ ^ 2) :=
    fun a ↦ (hSn a).2
  let fn : WeakWeightedBergmanSpace v p X :=
    WeakWeightedBergmanSpace.dvoretzkyTestPoly hv hp Sn en hSn_ub
  have hfn_norm : ‖fn‖ ≤ DiskBergmanSpace.bergmanCoeffMultiplierConst p :=
    WeakWeightedBergmanSpace.norm_dvoretzkyTestPoly_le hv hp Sn en hSn_ub
  have hTfn_pow : (2 : ℝ) ^ p * ‖T fn‖ ^ p ≤
      (2 : ℝ) ^ p * DiskBergmanSpace.bergmanCoeffMultiplierConst p ^ p * ‖T‖ ^ p := by
    have h1 : ‖T fn‖ ≤ ‖T‖ * DiskBergmanSpace.bergmanCoeffMultiplierConst p :=
      (T.le_opNorm fn).trans (mul_le_mul_of_nonneg_left hfn_norm (norm_nonneg T))
    calc (2 : ℝ) ^ p * ‖T fn‖ ^ p
        ≤ (2 : ℝ) ^ p * (‖T‖ * DiskBergmanSpace.bergmanCoeffMultiplierConst p) ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le)
            (Real.rpow_nonneg (by positivity) p)
      _ = (2 : ℝ) ^ p * DiskBergmanSpace.bergmanCoeffMultiplierConst p ^ p * ‖T‖ ^ p := by
          rw [Real.mul_rpow (norm_nonneg T)
            (DiskBergmanSpace.bergmanCoeffMultiplierConst_pos hp).le]
          ring
  have hint_Tfn : Integrable (fun z ↦ ‖(T fn) z‖ ^ p * v' z) diskAreaMeasure :=
    v'.integrable_areaMeasure_real_iff.mp (T fn).integrable_norm_rpow
  have hTfn_lint : ENNReal.ofReal ((2 : ℝ) ^ p * ‖T fn‖ ^ p) =
      ∫⁻ z, ENNReal.ofReal ((2 : ℝ) ^ p * (‖(T fn) z‖ ^ p * v' z)) ∂diskAreaMeasure := by
    rw [(T fn).norm_rpow_eq_integral_diskAreaMeasure, ← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hint_Tfn.const_mul _)
      (Eventually.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) p)
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (v'.nonneg _)))
  refine le_trans ?_ (hTfn_lint.symm ▸ ENNReal.ofReal_le_ofReal hTfn_pow)
  refine lintegral_mono_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  apply ENNReal.ofReal_le_ofReal
  let a : Fin n → ℂ := fun j ↦
    (((((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * φ z ^ (j.1 + 1))
  have ha_sq : ∑ j : Fin n, ‖a j‖ ^ 2 =
      ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (4 / p - 1) * (‖φ z‖ ^ 2) ^ (k + 1) := by
    symm
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      mul_pow, ← Real.rpow_natCast (_ ^ (2 / p - 1 / 2)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat,
      show (2 / p - 1 / 2) * 2 = 4 / p - 1 by ring, norm_pow, ← pow_mul, mul_comm 2 (j.1 + 1),
      pow_mul]
  have hdv := (hSn a).1
  have h2_eq : ((1 + (1 : ℝ))⁻¹) = (2 : ℝ)⁻¹ := by norm_num
  rw [h2_eq] at hdv
  have hrpow_dv : (2 : ℝ) ^ (-p) * (∑ j : Fin n, ‖a j‖ ^ 2) ^ (p / 2) ≤
      ‖∑ j : Fin n, a j • Sn (en j)‖ ^ p := by
    have hnn : 0 ≤ (2 : ℝ)⁻¹ * √(∑ j : Fin n, ‖a j‖ ^ 2) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hr := Real.rpow_le_rpow hnn hdv hp0.le
    rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      show (1 / 2 : ℝ) * p = p / 2 by ring,
      ← Real.rpow_neg_one 2, ← Real.rpow_mul (by positivity), neg_one_mul] at hr
    exact hr
  have hmul_dv : (∑ j : Fin n, ‖a j‖ ^ 2) ^ (p / 2) ≤
      (2 : ℝ) ^ p * ‖∑ j : Fin n, a j • Sn (en j)‖ ^ p := by
    have h1 := mul_le_mul_of_nonneg_left hrpow_dv (Real.rpow_nonneg zero_le_two p)
    rwa [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero,
      one_mul] at h1
  have hval_eq : ‖(T fn) z‖ ^ p * v' z =
      ‖∑ j : Fin n, a j • Sn (en j)‖ ^ p * (‖u z‖ ^ p * v' z / v (φ z)) := by
    rw [hT fn z hz]
    dsimp only [fn]
    rw [WeakWeightedBergmanSpace.dvoretzkyTestPoly_apply_of_mem hv hp Sn en hSn_ub
        (hφ_maps hz),
      smul_smul, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      hv.norm_analyticPowerRoot_neg_one_div_rpow hp0 (hφ_maps hz), div_eq_mul_inv]
    change ‖u z‖ ^ p * (v (φ z))⁻¹ *
        ‖∑ j : Fin n,
          (((((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * φ z ^ (j.1 + 1)) • Sn (en j)‖ ^
          p * v' z =
      ‖∑ j : Fin n, a j • Sn (en j)‖ ^ p * (‖u z‖ ^ p * v' z * (v (φ z))⁻¹)
    have hsum :
        (∑ j : Fin n,
          (((((j.1 + 1 : ℕ) : ℝ) ^ (2 / p - 1 / 2) : ℝ) : ℂ) * φ z ^ (j.1 + 1)) • Sn (en j)) =
          ∑ j : Fin n, a j • Sn (en j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [a]
    rw [hsum]
    set Ssum : ℝ := ‖∑ j : Fin n, a j • Sn (en j)‖ ^ p
    ring
  rw [bergmanPartialKernel, ← ha_sq, hval_eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hmul_dv
    (div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (v'.nonneg z)) (v.nonneg _))

private lemma lintegral_bergman_lower_bound {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ}
    (hp : 2 ≤ p) [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : ¬ FiniteDimensional ℂ X) (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1)) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (T : WeakWeightedBergmanSpace v p X →L[ℂ] WeightedBergmanSpace v' p X)
    (hT : ∀ f : WeakWeightedBergmanSpace v p X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z)) :
    bergmanWeightedCompKernelENNReal u φ v v' p ≤
      ENNReal.ofReal ((4 + (2 : ℝ) ^ p *
        DiskBergmanSpace.bergmanCoeffMultiplierConst p ^ p *
        bergmanSeriesLowerConst p hp ^ (-(p / 2))) * ‖T‖ ^ p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  let c0 : ℝ := bergmanSeriesLowerConst p hp
  have hc0_pos : 0 < c0 := bergmanSeriesLowerConst_pos hp
  let C : ℝ := DiskBergmanSpace.bergmanCoeffMultiplierConst p
  have hC_nn : 0 ≤ C := (DiskBergmanSpace.bergmanCoeffMultiplierConst_pos hp).le
  have hmeas_G : ∀ n : ℕ,
      Measurable (fun z ↦ ENNReal.ofReal (bergmanPartialKernel u φ v v' p n z)) :=
    fun n ↦ ENNReal.measurable_ofReal.comp (measurable_bergmanPartialKernel hp hu hφ hφ_maps n)
  have hmono_G : Monotone (fun n z ↦ ENNReal.ofReal (bergmanPartialKernel u φ v v' p n z)) :=
    fun _ _ hmn z ↦ ENNReal.ofReal_le_ofReal (bergmanPartialKernel_mono hp z hmn)
  have hsup_le : ∫⁻ z, ⨆ n : ℕ, ENNReal.ofReal (bergmanPartialKernel u φ v v' p n z)
      ∂diskAreaMeasure ≤ ENNReal.ofReal ((2 : ℝ) ^ p * C ^ p * ‖T‖ ^ p) := by
    rw [lintegral_iSup hmeas_G hmono_G]
    exact iSup_le fun n ↦ lintegral_bergmanPartialKernel_le hp hX hv hφ_maps T hT n
  have hlo := lintegral_bergman_tail_bound hX hv hφ_maps T hT
  have hpt : ∀ z ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal (bergmanWeightedCompIntegrand u φ v v' p z) ≤
        ENNReal.ofReal (4 : ℝ) * ENNReal.ofReal (‖u z‖ ^ p * v' z / v (φ z)) +
          ENNReal.ofReal (c0 ^ (-(p / 2))) *
            ⨆ n : ℕ, ENNReal.ofReal (bergmanPartialKernel u φ v v' p n z) := fun z hz ↦ by
    have hφ1 : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hφ_maps hz)
    have h1φ_pos : 0 < 1 - ‖φ z‖ ^ 2 := by nlinarith [norm_nonneg (φ z)]
    by_cases hhalf : ‖φ z‖ ^ 2 < 1 / 2
    · refine le_trans ?_ le_self_add
      rw [← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have h12 : (1 / 4 : ℝ) ≤ (1 - ‖φ z‖ ^ 2) ^ 2 := by nlinarith
      have hinv : ((1 - ‖φ z‖ ^ 2) ^ 2)⁻¹ ≤ 4 :=
        (inv_le_iff_one_le_mul₀ (sq_pos_of_pos h1φ_pos)).mpr (by linarith)
      rw [bergmanWeightedCompIntegrand_def, div_eq_mul_inv, mul_inv, ← mul_assoc,
        mul_comm _ ((1 - ‖φ z‖ ^ 2) ^ 2)⁻¹, mul_assoc]
      have hM_nn : 0 ≤ ‖u z‖ ^ p * v' z / v (φ z) :=
        div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg (u z)) p) (v'.nonneg z))
          (v.nonneg _)
      have hmul := mul_le_mul_of_nonneg_right hinv hM_nn
      linarith [show ‖u z‖ ^ p * v' z * ((1 - ‖φ z‖ ^ 2) ^ 2)⁻¹ * (v (φ z))⁻¹ =
        ((1 - ‖φ z‖ ^ 2) ^ 2)⁻¹ * (‖u z‖ ^ p * v' z / v (φ z)) by ring]
    · push Not at hhalf
      refine le_trans ?_ le_add_self
      have ht_mem : ‖φ z‖ ^ 2 ∈ Set.Ico (1 / 2 : ℝ) 1 :=
        ⟨hhalf, by nlinarith [norm_nonneg (φ z)]⟩
      obtain ⟨hsum, htsum⟩ := bergmanSeriesLowerConst_spec hp ht_mem
      have hterm_eq : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (4 / p - 1) * (‖φ z‖ ^ 2) ^ (k + 1) =
          ((k + 1 : ℝ) ^ (4 / p - 1)) * (‖φ z‖ ^ 2) ^ (k + 1) := fun k ↦ by
        norm_cast
      let Sinf : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ (4 / p - 1)) * (‖φ z‖ ^ 2) ^ (k + 1)
      let M : ℝ := ‖u z‖ ^ p * v' z / v (φ z)
      have hM_nn : 0 ≤ M := div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
        (v'.nonneg z)) (v.nonneg _)
      have htend : Tendsto (fun n : ℕ ↦
          ENNReal.ofReal (bergmanPartialKernel u φ v v' p n z)) atTop
          (𝓝 (ENNReal.ofReal (Sinf ^ (p / 2) * M))) := by
        have h1 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
            ((k + 1 : ℝ) ^ (4 / p - 1)) * (‖φ z‖ ^ 2) ^ (k + 1)) atTop (𝓝 Sinf) :=
          hsum.hasSum.tendsto_sum_nat
        have h2 : Tendsto (fun n : ℕ ↦
            (∑ k ∈ Finset.range n,
              ((k + 1 : ℝ) ^ (4 / p - 1)) * (‖φ z‖ ^ 2) ^ (k + 1)) ^ (p / 2) * M)
            atTop (𝓝 (Sinf ^ (p / 2) * M)) :=
          ((h1.rpow_const (Or.inr (by linarith))).mul_const M)
        refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2).congr fun n ↦ ?_
        dsimp only [bergmanPartialKernel, Function.comp_apply, M]
        simp_rw [hterm_eq]
      have hsup_ge : ENNReal.ofReal (Sinf ^ (p / 2) * M) ≤
          ⨆ n : ℕ, ENNReal.ofReal (bergmanPartialKernel u φ v v' p n z) :=
        le_of_tendsto htend (Eventually.of_forall fun n ↦ le_iSup
          (fun m ↦ ENNReal.ofReal (bergmanPartialKernel u φ v v' p m z)) n)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hsup_ge zero_le)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc0_pos.le _)]
      apply ENNReal.ofReal_le_ofReal
      have hrpow_lb : c0 ^ (p / 2) * ((1 - ‖φ z‖ ^ 2) ^ 2)⁻¹ ≤ Sinf ^ (p / 2) := by
        have h1 := Real.rpow_le_rpow (mul_nonneg hc0_pos.le (Real.rpow_nonneg h1φ_pos.le _))
          htsum (show (0 : ℝ) ≤ p / 2 by linarith)
        rw [Real.mul_rpow hc0_pos.le (Real.rpow_nonneg h1φ_pos.le _),
          ← Real.rpow_mul h1φ_pos.le,
          show -(4 / p) * (p / 2) = (-2 : ℝ) by field_simp [hp0.ne']; ring,
          Real.rpow_neg h1φ_pos.le,
          show (1 - ‖φ z‖ ^ 2) ^ (2 : ℝ) = (1 - ‖φ z‖ ^ 2) ^ (2 : ℕ) by norm_cast] at h1
        exact h1
      have hmul_lb : c0 ^ (-(p / 2)) * (c0 ^ (p / 2) * ((1 - ‖φ z‖ ^ 2) ^ 2)⁻¹ * M) ≤
          c0 ^ (-(p / 2)) * (Sinf ^ (p / 2) * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow_lb hM_nn)
          (Real.rpow_nonneg hc0_pos.le _)
      have hcancel : c0 ^ (-(p / 2)) * (c0 ^ (p / 2) * ((1 - ‖φ z‖ ^ 2) ^ 2)⁻¹ * M) =
          bergmanWeightedCompIntegrand u φ v v' p z := by
        rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hc0_pos, neg_add_cancel, Real.rpow_zero,
          one_mul, bergmanWeightedCompIntegrand_def, div_eq_mul_inv, mul_inv]
        dsimp only [M]; rw [div_eq_mul_inv]; ring
      exact hcancel ▸ hmul_lb
  have hm_tail : Measurable (fun z ↦ ENNReal.ofReal (‖u z‖ ^ p * v' z / v (φ z))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine measurable_of_continuousOn_ball_of_eq_zero' ?_ fun z hz ↦ ?_
    · exact ((hu.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp0.le).mul v'.continuousOn).div
        (v.continuousOn.comp hφ.continuousOn hφ_maps) fun z hz ↦ (v.pos (hφ_maps hz)).ne'
    · simp [v'.apply_of_notMem hz]
  have hm_A :
      Measurable (fun z ↦ ENNReal.ofReal (4 : ℝ) * ENNReal.ofReal (‖u z‖ ^ p * v' z / v (φ z))) :=
    measurable_const.mul hm_tail
  calc bergmanWeightedCompKernelENNReal u φ v v' p
      ≤ ∫⁻ z, (ENNReal.ofReal (4 : ℝ) * ENNReal.ofReal (‖u z‖ ^ p * v' z / v (φ z)) +
          ENNReal.ofReal (c0 ^ (-(p / 2))) *
            ⨆ n : ℕ, ENNReal.ofReal (bergmanPartialKernel u φ v v' p n z)) ∂diskAreaMeasure :=
        lintegral_mono_ae (ae_mem_ball_diskAreaMeasure.mono hpt)
    _ = ∫⁻ z, ENNReal.ofReal (4 : ℝ) *
            ENNReal.ofReal (‖u z‖ ^ p * v' z / v (φ z)) ∂diskAreaMeasure +
          ∫⁻ z, ENNReal.ofReal (c0 ^ (-(p / 2))) *
            ⨆ n : ℕ, ENNReal.ofReal (bergmanPartialKernel u φ v v' p n z) ∂diskAreaMeasure :=
        lintegral_add_left hm_A _
    _ = ENNReal.ofReal (4 : ℝ) *
            ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ p * v' z / v (φ z)) ∂diskAreaMeasure +
          ENNReal.ofReal (c0 ^ (-(p / 2))) *
            ∫⁻ z, ⨆ n : ℕ,
              ENNReal.ofReal (bergmanPartialKernel u φ v v' p n z) ∂diskAreaMeasure := by
        rw [lintegral_const_mul _ hm_tail, lintegral_const_mul _ (Measurable.iSup hmeas_G)]
    _ ≤ ENNReal.ofReal (4 : ℝ) * ENNReal.ofReal (‖T‖ ^ p) +
          ENNReal.ofReal (c0 ^ (-(p / 2))) * ENNReal.ofReal ((2 : ℝ) ^ p * C ^ p * ‖T‖ ^ p) :=
        add_le_add (mul_le_mul_of_nonneg_left hlo zero_le)
          (mul_le_mul_of_nonneg_left hsup_le zero_le)
    _ = ENNReal.ofReal ((4 + (2 : ℝ) ^ p * C ^ p * c0 ^ (-(p / 2))) * ‖T‖ ^ p) := by
        rw [← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hc0_pos.le _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Theorem 2.3 ((2.4)), automatic integrability:** if `X` is an
infinite-dimensional complex normed space, `2 ≤ p`, `v = |μ|` (`HasAnalyticModulus v μ`), and a
bounded linear operator `T : wA_v^p(X) →L[ℂ] A_{v'}^p(X)` realizes `uC_φ`, then
`bergmanWeightedCompIntegrand u φ v v' p` is integrable against `diskAreaMeasure`. -/
theorem integrable_bergmanWeightedCompIntegrand_of_realizes {v v' : DiskWeight} {μ : ℂ → ℂ}
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : ¬ FiniteDimensional ℂ X) (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1)) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (T : WeakWeightedBergmanSpace v p X →L[ℂ] WeightedBergmanSpace v' p X)
    (hT : ∀ f : WeakWeightedBergmanSpace v p X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z)) :
    Integrable (bergmanWeightedCompIntegrand u φ v v' p) diskAreaMeasure := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  refine (bergmanWeightedCompKernelENNReal_lt_top_iff_integrable hp0.le hu hφ hφ_maps).mp ?_
  exact lt_of_le_of_lt (lintegral_bergman_lower_bound hp hX hv hu hφ hφ_maps T hT)
    ENNReal.ofReal_lt_top

/-- **Theorem 2.3 ((2.4)), lower operator-norm bound:** for any infinite-dimensional
complex normed space `X`, `2 ≤ p`, and bounded `T : wA_v^p(X) →L[ℂ] A_{v'}^p(X)` realizing `uC_φ`,
`bergmanWeightedCompLowerConst p *
  (∫ z, bergmanWeightedCompIntegrand u φ v v' p z ∂diskAreaMeasure) ^ (1 / p) ≤ ‖T‖`. -/
theorem lower_le_norm_weightedCompBergman_of_realizes {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ}
    (hp : 2 ≤ p) [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : ¬ FiniteDimensional ℂ X) (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1)) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (T : WeakWeightedBergmanSpace v p X →L[ℂ] WeightedBergmanSpace v' p X)
    (hT : ∀ f : WeakWeightedBergmanSpace v p X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z)) :
    bergmanWeightedCompLowerConst p *
        (∫ z, bergmanWeightedCompIntegrand u φ v v' p z ∂diskAreaMeasure) ^ (1 / p) ≤ ‖T‖ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have hint := integrable_bergmanWeightedCompIntegrand_of_realizes hp hX hv hu hφ hφ_maps T hT
  have hlint := lintegral_bergman_lower_bound hp hX hv hu hφ hφ_maps T hT
  rw [bergmanWeightedCompKernelENNReal_eq_ofReal hint] at hlint
  set M : ℝ := 4 + (2 : ℝ) ^ p * DiskBergmanSpace.bergmanCoeffMultiplierConst p ^ p *
    bergmanSeriesLowerConst p hp ^ (-(p / 2))
  have hM_pos : 0 < M := by
    have hCp := (DiskBergmanSpace.bergmanCoeffMultiplierConst_pos hp).le
    have hcs := (bergmanSeriesLowerConst_pos hp).le
    dsimp only [M]; positivity
  have hint_le : ∫ z, bergmanWeightedCompIntegrand u φ v v' p z ∂diskAreaMeasure ≤ M * ‖T‖ ^ p :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM_pos.le (Real.rpow_nonneg (norm_nonneg T) p))).mp
      hlint
  have hI_nn : 0 ≤ ∫ z, bergmanWeightedCompIntegrand u φ v v' p z ∂diskAreaMeasure :=
    integral_nonneg (bergmanWeightedCompIntegrand_nonneg u φ v v' p)
  have hrpow := Real.rpow_le_rpow hI_nn hint_le (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow hM_pos.le (Real.rpow_nonneg (norm_nonneg T) p),
    ← Real.rpow_mul (norm_nonneg T), mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow
  have hconst_eq : bergmanWeightedCompLowerConst p = M ^ (-(1 / p)) := by
    unfold bergmanWeightedCompLowerConst; rw [dite_eq_left hp]
  have hmul := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hM_pos.le (-(1 / p)))
  rw [← mul_assoc, ← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero, one_mul,
    ← hconst_eq] at hmul
  exact hmul

/-- **Theorem 2.3 ((2.4)), two-sided norm equivalence:** for any
infinite-dimensional complex normed space `X`, `2 ≤ p`, `v = |μ|`, and bounded operator
`T : wA_v^p(X) →L[ℂ] A_{v'}^p(X)` realizing `uC_φ`, `‖T‖` is two-sided comparable to the Bergman
kernel integral `(∫ z, bergmanWeightedCompIntegrand u φ v v' p z ∂diskAreaMeasure) ^ (1 / p)`. -/
theorem weightedCompBergman_norm_equiv {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : ¬ FiniteDimensional ℂ X) (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1)) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (T : WeakWeightedBergmanSpace v p X →L[ℂ] WeightedBergmanSpace v' p X)
    (hT : ∀ f : WeakWeightedBergmanSpace v p X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z)) :
    ∃ c : ℝ, 0 < c ∧
      c * (∫ z, bergmanWeightedCompIntegrand u φ v v' p z ∂diskAreaMeasure) ^ (1 / p) ≤ ‖T‖ ∧
      ‖T‖ ≤ (∫ z, bergmanWeightedCompIntegrand u φ v v' p z ∂diskAreaMeasure) ^ (1 / p) :=
  ⟨bergmanWeightedCompLowerConst p, bergmanWeightedCompLowerConst_pos hp,
    lower_le_norm_weightedCompBergman_of_realizes hp hX hv hu hφ hφ_maps T hT,
    norm_weightedCompBergmanCLM_le_of_realizes hv hu hφ hφ_maps
      (integrable_bergmanWeightedCompIntegrand_of_realizes hp hX hv hu hφ hφ_maps T hT) T hT⟩

/-- **Theorem 2.3 ((2.4)), boundedness characterization:** `uC_φ` defines a bounded
linear operator `wA_v^p(X) →L[ℂ] A_{v'}^p(X)` if and only if
`bergmanWeightedCompIntegrand u φ v v' p` is integrable against `diskAreaMeasure`. -/
theorem weightedCompBergman_bounded_iff {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : ¬ FiniteDimensional ℂ X) (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1)) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1)) :
    (∃ T : WeakWeightedBergmanSpace v p X →L[ℂ] WeightedBergmanSpace v' p X,
        ∀ f : WeakWeightedBergmanSpace v p X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z)) ↔
      Integrable (bergmanWeightedCompIntegrand u φ v v' p) diskAreaMeasure :=
  ⟨fun ⟨T, hT⟩ ↦ integrable_bergmanWeightedCompIntegrand_of_realizes hp hX hv hu hφ hφ_maps T hT,
    fun hint ↦ ⟨weightedCompBergmanCLM hv hu hφ hφ_maps hint,
      fun f _ hz ↦ weightedCompBergmanCLM_apply_of_mem hv hu hφ hφ_maps hint f hz⟩⟩

end BergmanNormEquivalence

end Papers.arxiv_1211_6399

end

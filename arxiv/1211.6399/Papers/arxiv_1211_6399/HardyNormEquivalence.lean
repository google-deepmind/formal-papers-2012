module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mostafa Hassanlou, Hamid Vaezi, "Weighted composition operators on weak vector-valued weighted
Bergman spaces and Hardy spaces", arXiv:1211.6399 (v1, 2012-11-27),
https://arxiv.org/abs/1211.6399. Original paper copyright (c) 2012 Mostafa Hassanlou and
Hamid Vaezi, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.DiskCoefficient.HardyMultiplier
public import Papers.arxiv_1211_6399.Dvoretzky
public import Papers.arxiv_1211_6399.WeightedComposition

/-!
# Hardy Weighted Composition Operator Norm Equivalence (Repaired Theorem `\label{g5}`)

This module proves the repaired radial-supremum form of Theorem `\label{g5}` (cf. `\eqref{r5}`):
for any complex infinite-dimensional normed space `X`, $2 \le p < \infty$, analytic weight
$v = |\mu|$ with zero-free holomorphic $\mu$ on $\mathbb{D}$, weight $v'$, analytic
$u : \mathbb{D} \to \mathbb{C}$, and analytic self-map $\varphi : \mathbb{D} \to \mathbb{D}$,
any bounded weighted composition operator $T : wH_v^p(X) \to H_{v'}^p(X)$ forces uniform
boundedness of the radial means `Papers.arxiv_1211_6399.hardyWeightedCompMean u φ v v' p r`
on $r \in (0, 1)$ and satisfies the two-sided norm comparability
$$c_p \sup_{0 < r < 1} \left(\int_{\mathbb{T}}
  \frac{|u(r\zeta)|^p v'(r\zeta)}{(1 - |\varphi(r\zeta)|^2) v(\varphi(r\zeta))}\,
  \mathrm{d}m(\zeta)\right)^{1/p} \le \|T\| \le \sup_{0 < r < 1} \left(\int_{\mathbb{T}}
  \frac{|u(r\zeta)|^p v'(r\zeta)}{(1 - |\varphi(r\zeta)|^2) v(\varphi(r\zeta))}\,
  \mathrm{d}m(\zeta)\right)^{1/p}$$
with a constant $c_p > 0$ depending only on $p$.

## Main declarations

* `Papers.arxiv_1211_6399.hardyWeightedCompLowerConst`,
  `Papers.arxiv_1211_6399.hardyWeightedCompLowerConst_pos`: explicit positive constant $c_p > 0$
  depending only on $p \ge 2$.
* `Papers.arxiv_1211_6399.bddAbove_hardyWeightedCompMean_of_realizes`,
  `Papers.arxiv_1211_6399.lower_le_norm_weightedCompHardy_of_realizes`,
  `Papers.arxiv_1211_6399.weightedCompHardy_norm_equiv`,
  `Papers.arxiv_1211_6399.weightedCompHardy_norm_equiv_iSup_rpow`,
  `Papers.arxiv_1211_6399.weightedCompHardy_bounded_iff`: repaired Theorem `\label{g5}`
  (`\eqref{r5}`) establishing automatic uniform boundedness of the radial Hardy kernel means on
  $(0, 1)$, two-sided operator-norm equivalence, and the boundedness characterization.

## Source correspondence

In `main.tex` (arXiv:1211.6399v1):
- Section 2 (`\label{g5}`, `\eqref{r5}`, lines 186-228):
  `Papers.arxiv_1211_6399.lower_le_norm_weightedCompHardy_of_realizes`,
  `Papers.arxiv_1211_6399.weightedCompHardy_norm_equiv`,
  `Papers.arxiv_1211_6399.weightedCompHardy_bounded_iff` (using the radial supremum over
  $0 < r < 1$; see `Papers/arxiv_1211_6399/ErrataAndWitnesses.lean` and
  `README.md#formalization-notes` for counterexamples to the printed $\mathbb{T}$-boundary form
  `\eqref{r5}`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_1211_6399/ErrataAndWitnesses.lean`:
the printed $\mathbb{T}$-boundary integral form in `\eqref{r5}` (lines 186-192, 221-227) fails
both in its upper bound and in its lower bound (even for $v = v' = 1$); the sharp repaired
characterization replaces the boundary integral with the radial supremum over $r \in (0, 1)$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1211_6399

open Complex

section HardyNormEquivalence

private lemma radialPoint_mem_ball' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]
  exact hr1

private lemma exists_unit_vector_of_not_finiteDimensional' {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (hX : ¬ FiniteDimensional ℂ X) : ∃ x : X, ‖x‖ = 1 := by
  have hnt : Nontrivial X := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hX inferInstance
  obtain ⟨y, hy⟩ := exists_ne (0 : X)
  refine ⟨((‖y‖⁻¹ : ℝ) : ℂ) • y, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

/-- Series lower-bound constant for the Hardy exponent `2 / p` (`2 ≤ p`). -/
def hardySeriesLowerConst (p : ℝ) (hp : 2 ≤ p) : ℝ :=
  (Real.exists_pos_mul_rpow_le_tsum_rpow_mul_pow (β := 2 / p)
    (div_pos (by norm_num) (by linarith))).choose

private lemma hardySeriesLowerConst_pos {p : ℝ} (hp : 2 ≤ p) :
    0 < hardySeriesLowerConst p hp :=
  (Real.exists_pos_mul_rpow_le_tsum_rpow_mul_pow (β := 2 / p)
    (div_pos (by norm_num) (by linarith))).choose_spec.1

private lemma hardySeriesLowerConst_spec {p : ℝ} (hp : 2 ≤ p) {t : ℝ}
    (ht : t ∈ Set.Ico (1 / 2 : ℝ) 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (2 / p - 1)) * t ^ (k + 1)) ∧
      hardySeriesLowerConst p hp * (1 - t) ^ (-(2 / p)) ≤
        ∑' k : ℕ, ((k + 1 : ℝ) ^ (2 / p - 1)) * t ^ (k + 1) :=
  (Real.exists_pos_mul_rpow_le_tsum_rpow_mul_pow (β := 2 / p)
    (div_pos (by norm_num) (by linarith))).choose_spec.2 t ht

/-- Explicit positive lower-bound constant `c_p > 0` (depending only on `p`) in the repaired
Theorem `\label{g5}` for `2 ≤ p` (defaulting to `1` for `p < 2`). -/
def hardyWeightedCompLowerConst (p : ℝ) : ℝ :=
  @dite ℝ (2 ≤ p) (Classical.propDecidable _)
    (fun hp ↦
      (2 + (2 : ℝ) ^ p * DiskHardySpace.hardyCoeffMultiplierConst p ^ p *
        hardySeriesLowerConst p hp ^ (-(p / 2))) ^ (-(1 / p)))
    (fun _ ↦ 1)

/-- Positivity of `Papers.arxiv_1211_6399.hardyWeightedCompLowerConst p` for `2 ≤ p`. -/
theorem hardyWeightedCompLowerConst_pos {p : ℝ} (hp : 2 ≤ p) :
    0 < hardyWeightedCompLowerConst p := by
  unfold hardyWeightedCompLowerConst
  rw [dite_eq_left hp]
  have h1 : 0 < 2 + (2 : ℝ) ^ p * DiskHardySpace.hardyCoeffMultiplierConst p ^ p *
      hardySeriesLowerConst p hp ^ (-(p / 2)) := by
    have hCp := (DiskHardySpace.hardyCoeffMultiplierConst_pos hp).le
    have hcs := (hardySeriesLowerConst_pos hp).le
    positivity
  exact Real.rpow_pos_of_pos h1 _

private lemma hardy_tail_mean_le {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : ¬ FiniteDimensional ℂ X) (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ}
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (T : WeakWeightedHardySpace v p X →L[ℂ] WeightedHardySpace v' p X)
    (hT : ∀ f : WeakWeightedHardySpace v p X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z))
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ θ : AddCircle (1 : ℝ),
        ‖u ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p *
          v' ((r : ℂ) * PolydiscHardyCore.circleChar θ) /
            v (φ ((r : ℂ) * PolydiscHardyCore.circleChar θ))
        ∂PolydiscHardyCore.unitCircleMeasure ≤ ‖T‖ ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  obtain ⟨x, hx⟩ := exists_unit_vector_of_not_finiteDimensional' hX
  let g : WeakWeightedHardySpace v p X := WeakWeightedHardySpace.analyticRootSmul hv p x
  have hg_norm : ‖g‖ = 1 := by
    rw [WeakWeightedHardySpace.norm_analyticRootSmul, hx]
  have hTg_norm : ‖T g‖ ≤ ‖T‖ := by
    calc ‖T g‖ ≤ ‖T‖ * ‖g‖ := T.le_opNorm g
      _ = ‖T‖ := by rw [hg_norm, mul_one]
  have hTg_pow : weightedRadialMean v' p (T g) r ≤ ‖T‖ ^ p :=
    (WeightedHardySpace.weightedRadialMean_le_norm_rpow (T g) hr).trans
      (Real.rpow_le_rpow (norm_nonneg (T g)) hTg_norm hp0.le)
  refine le_trans ?_ hTg_pow
  rw [weightedRadialMean_def]
  refine le_of_eq (integral_congr_ae (Eventually.of_forall fun θ ↦ ?_))
  have hz : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 :=
    radialPoint_mem_ball' hr.1.le hr.2 θ
  dsimp only
  rw [hT g _ hz]
  dsimp only [g]
  rw [WeakWeightedHardySpace.analyticRootSmul_apply_of_mem hv p x (hφ_maps hz),
    smul_smul, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    hv.norm_analyticPowerRoot_neg_one_div_rpow hp0 (hφ_maps hz), hx,
    Real.one_rpow, mul_one, div_eq_mul_inv]
  ring

private noncomputable def hardyPartialKernel (u φ : ℂ → ℂ) (v v' : DiskWeight)
    (p : ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  (∑ k ∈ Finset.range n,
      ((k + 1 : ℕ) : ℝ) ^ (2 / p - 1) * (‖φ z‖ ^ 2) ^ (k + 1)) ^ (p / 2) *
    (‖u z‖ ^ p * v' z / v (φ z))

private lemma hardyPartialKernel_nonneg (u φ : ℂ → ℂ) (v v' : DiskWeight) (p : ℝ) (n : ℕ)
    (z : ℂ) : 0 ≤ hardyPartialKernel u φ v v' p n z :=
  mul_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (sq_nonneg _) _)) _)
    (div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (v'.nonneg z)) (v.nonneg _))

private lemma hardyPartialKernel_mono {u φ : ℂ → ℂ} {v v' : DiskWeight} {p : ℝ} (hp : 2 ≤ p)
    (z : ℂ) : Monotone (fun n : ℕ ↦ hardyPartialKernel u φ v v' p n z) := by
  intro m n hmn
  refine mul_le_mul_of_nonneg_right ?_
    (div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (v'.nonneg z)) (v.nonneg _))
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (sq_nonneg _) _))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (sq_nonneg _) _))
    (by linarith)

private lemma continuous_hardyPartialKernel_circle {u φ : ℂ → ℂ} {v v' : DiskWeight} {p : ℝ}
    (hp : 2 ≤ p) (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (n : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (fun θ : AddCircle (1 : ℝ) ↦
      hardyPartialKernel u φ v v' p n ((r : ℂ) * PolydiscHardyCore.circleChar θ)) := by
  have hcont_ball : ContinuousOn (hardyPartialKernel u φ v v' p n) (ball (0 : ℂ) 1) := by
    refine (((continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul
        ((hφ.continuousOn.norm.pow 2).pow (k + 1))).rpow_const fun _ _ ↦
        Or.inr (by linarith)).mul ?_)
    refine ((hu.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
      v'.continuousOn).div (v.continuousOn.comp hφ.continuousOn hφ_maps)
      fun z hz ↦ (v.pos (hφ_maps hz)).ne'
  exact hcont_ball.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
    (radialPoint_mem_ball' hr.1.le hr.2)

private lemma continuous_hardyTail_circle {u φ : ℂ → ℂ} {v v' : DiskWeight} {p : ℝ}
    (hp : 2 ≤ p) (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (fun θ : AddCircle (1 : ℝ) ↦
      ‖u ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p *
        v' ((r : ℂ) * PolydiscHardyCore.circleChar θ) /
          v (φ ((r : ℂ) * PolydiscHardyCore.circleChar θ))) := by
  have hcont_ball :
      ContinuousOn (fun z ↦ ‖u z‖ ^ p * v' z / v (φ z)) (ball (0 : ℂ) 1) :=
    ((hu.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul v'.continuousOn).div
      (v.continuousOn.comp hφ.continuousOn hφ_maps) fun z hz ↦ (v.pos (hφ_maps hz)).ne'
  exact hcont_ball.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
    (radialPoint_mem_ball' hr.1.le hr.2)

private lemma hardyPartialKernel_mean_le {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ}
    (hp : 2 ≤ p) [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : ¬ FiniteDimensional ℂ X) (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1)) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (T : WeakWeightedHardySpace v p X →L[ℂ] WeightedHardySpace v' p X)
    (hT : ∀ f : WeakWeightedHardySpace v p X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z))
    (n : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ θ : AddCircle (1 : ℝ),
        hardyPartialKernel u φ v v' p n ((r : ℂ) * PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure ≤
      (2 : ℝ) ^ p * DiskHardySpace.hardyCoeffMultiplierConst p ^ p * ‖T‖ ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  obtain ⟨Sn, en, hSn⟩ := exists_almost_euclidean_embedding_norm_le_one hX zero_lt_one n
  have hSn_ub : ∀ a : Fin n → ℂ, ‖∑ j : Fin n, a j • Sn (en j)‖ ≤ √(∑ j : Fin n, ‖a j‖ ^ 2) :=
    fun a ↦ (hSn a).2
  let fn : WeakWeightedHardySpace v p X :=
    WeakWeightedHardySpace.dvoretzkyTestPoly hv hp Sn en hSn_ub
  have hfn_norm : ‖fn‖ ≤ DiskHardySpace.hardyCoeffMultiplierConst p :=
    WeakWeightedHardySpace.norm_dvoretzkyTestPoly_le hv hp Sn en hSn_ub
  have hTfn_pow : (2 : ℝ) ^ p * ‖T fn‖ ^ p ≤
      (2 : ℝ) ^ p * DiskHardySpace.hardyCoeffMultiplierConst p ^ p * ‖T‖ ^ p := by
    have h1 : ‖T fn‖ ≤ ‖T‖ * DiskHardySpace.hardyCoeffMultiplierConst p :=
      (T.le_opNorm fn).trans (mul_le_mul_of_nonneg_left hfn_norm (norm_nonneg T))
    calc (2 : ℝ) ^ p * ‖T fn‖ ^ p
        ≤ (2 : ℝ) ^ p * (‖T‖ * DiskHardySpace.hardyCoeffMultiplierConst p) ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le)
            (Real.rpow_nonneg (by positivity) p)
      _ = (2 : ℝ) ^ p * DiskHardySpace.hardyCoeffMultiplierConst p ^ p * ‖T‖ ^ p := by
          rw [Real.mul_rpow (norm_nonneg T) (DiskHardySpace.hardyCoeffMultiplierConst_pos hp).le]
          ring
  have hTfn_mean : weightedRadialMean v' p (T fn) r ≤ ‖T fn‖ ^ p :=
    WeightedHardySpace.weightedRadialMean_le_norm_rpow (T fn) hr
  have hint_lhs : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      hardyPartialKernel u φ v v' p n ((r : ℂ) * PolydiscHardyCore.circleChar θ))
      PolydiscHardyCore.unitCircleMeasure :=
    (continuous_hardyPartialKernel_circle hp hu hφ hφ_maps n hr).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcont_Tfn : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      (2 : ℝ) ^ p * (‖(T fn) ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p *
        v' ((r : ℂ) * PolydiscHardyCore.circleChar θ))) := by
    refine continuous_const.mul ?_
    exact (((((T fn).continuousOn.comp_continuous
      (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
      (radialPoint_mem_ball' hr.1.le hr.2)).norm).rpow_const fun _ ↦ Or.inr hp0.le).mul
      (v'.continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
        (radialPoint_mem_ball' hr.1.le hr.2)))
  have hint_rhs : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      (2 : ℝ) ^ p * (‖(T fn) ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p *
        v' ((r : ℂ) * PolydiscHardyCore.circleChar θ))) PolydiscHardyCore.unitCircleMeasure :=
    hcont_Tfn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono :
      ∫ θ : AddCircle (1 : ℝ),
          hardyPartialKernel u φ v v' p n ((r : ℂ) * PolydiscHardyCore.circleChar θ)
          ∂PolydiscHardyCore.unitCircleMeasure ≤
        (2 : ℝ) ^ p * weightedRadialMean v' p (T fn) r := by
    rw [weightedRadialMean_def, ← integral_const_mul]
    refine integral_mono hint_lhs hint_rhs fun θ ↦ ?_
    have hz : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 :=
      radialPoint_mem_ball' hr.1.le hr.2 θ
    let z : ℂ := (r : ℂ) * PolydiscHardyCore.circleChar θ
    let a : Fin n → ℂ := fun j ↦
      (((((j.1 + 1 : ℕ) : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ) * φ z ^ (j.1 + 1))
    have ha_sq : ∑ j : Fin n, ‖a j‖ ^ 2 =
        ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (2 / p - 1) * (‖φ z‖ ^ 2) ^ (k + 1) := by
      symm
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [a]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), mul_pow,
        ← Real.rpow_natCast (_ ^ (1 / p - 1 / 2)) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
        Nat.cast_ofNat, show (1 / p - 1 / 2) * 2 = 2 / p - 1 by ring, norm_pow, ← pow_mul,
        mul_comm 2 (j.1 + 1), pow_mul]
    have hdv := (hSn a).1
    have h2_eq : ((1 + (1 : ℝ))⁻¹) = (2 : ℝ)⁻¹ := by norm_num
    rw [h2_eq] at hdv
    have hrpow_dv : (2 : ℝ) ^ (-p) * (∑ j : Fin n, ‖a j‖ ^ 2) ^ (p / 2) ≤
        ‖∑ j : Fin n, a j • Sn (en j)‖ ^ p := by
      have hnn : 0 ≤ (2 : ℝ)⁻¹ * √(∑ j : Fin n, ‖a j‖ ^ 2) :=
        mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      have hrp := Real.rpow_le_rpow hnn hdv hp0.le
      rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        show (1 / 2 : ℝ) * p = p / 2 by ring,
        ← Real.rpow_neg_one 2, ← Real.rpow_mul (by positivity), neg_one_mul] at hrp
      exact hrp
    have hmul_dv : (∑ j : Fin n, ‖a j‖ ^ 2) ^ (p / 2) ≤
        (2 : ℝ) ^ p * ‖∑ j : Fin n, a j • Sn (en j)‖ ^ p := by
      have h1 := mul_le_mul_of_nonneg_left hrpow_dv (Real.rpow_nonneg zero_le_two p)
      rwa [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero,
        one_mul] at h1
    have hval_eq : ‖(T fn) z‖ ^ p * v' z =
        ‖∑ j : Fin n, a j • Sn (en j)‖ ^ p * (‖u z‖ ^ p * v' z / v (φ z)) := by
      rw [hT fn z hz]
      dsimp only [fn]
      rw [WeakWeightedHardySpace.dvoretzkyTestPoly_apply_of_mem hv hp Sn en hSn_ub
          (hφ_maps hz),
        smul_smul, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_mul,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
        hv.norm_analyticPowerRoot_neg_one_div_rpow hp0 (hφ_maps hz), div_eq_mul_inv]
      change ‖u z‖ ^ p * (v (φ z))⁻¹ *
          ‖∑ j : Fin n,
            (((((j.1 + 1 : ℕ) : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ) * φ z ^ (j.1 + 1)) • Sn (en j)‖ ^
            p * v' z =
        ‖∑ j : Fin n, a j • Sn (en j)‖ ^ p * (‖u z‖ ^ p * v' z * (v (φ z))⁻¹)
      have hsum :
          (∑ j : Fin n,
            (((((j.1 + 1 : ℕ) : ℝ) ^ (1 / p - 1 / 2) : ℝ) : ℂ) * φ z ^ (j.1 + 1)) • Sn (en j)) =
            ∑ j : Fin n, a j • Sn (en j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [a]
      rw [hsum]
      set Ssum : ℝ := ‖∑ j : Fin n, a j • Sn (en j)‖ ^ p
      ring
    change hardyPartialKernel u φ v v' p n z ≤ (2 : ℝ) ^ p * (‖(T fn) z‖ ^ p * v' z)
    rw [hardyPartialKernel, ← ha_sq, hval_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hmul_dv
      (div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (v'.nonneg z)) (v.nonneg _))
  calc ∫ θ : AddCircle (1 : ℝ),
          hardyPartialKernel u φ v v' p n ((r : ℂ) * PolydiscHardyCore.circleChar θ)
          ∂PolydiscHardyCore.unitCircleMeasure
      ≤ (2 : ℝ) ^ p * weightedRadialMean v' p (T fn) r := hmono
    _ ≤ (2 : ℝ) ^ p * ‖T fn‖ ^ p :=
        mul_le_mul_of_nonneg_left hTfn_mean (Real.rpow_nonneg (by positivity) p)
    _ ≤ (2 : ℝ) ^ p * DiskHardySpace.hardyCoeffMultiplierConst p ^ p * ‖T‖ ^ p := hTfn_pow

private lemma hardyWeightedCompMean_le_of_realizes {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ}
    (hp : 2 ≤ p) [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : ¬ FiniteDimensional ℂ X) (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1)) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (T : WeakWeightedHardySpace v p X →L[ℂ] WeightedHardySpace v' p X)
    (hT : ∀ f : WeakWeightedHardySpace v p X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z))
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    hardyWeightedCompMean u φ v v' p r ≤
      (2 + (2 : ℝ) ^ p * DiskHardySpace.hardyCoeffMultiplierConst p ^ p *
        hardySeriesLowerConst p hp ^ (-(p / 2))) * ‖T‖ ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  let c0 : ℝ := hardySeriesLowerConst p hp
  have hc0_pos : 0 < c0 := hardySeriesLowerConst_pos hp
  let C : ℝ := DiskHardySpace.hardyCoeffMultiplierConst p
  have hC_nn : 0 ≤ C := (DiskHardySpace.hardyCoeffMultiplierConst_pos hp).le
  have hm_G : ∀ n : ℕ, Measurable (fun θ : AddCircle (1 : ℝ) ↦
      ENNReal.ofReal (hardyPartialKernel u φ v v' p n
        ((r : ℂ) * PolydiscHardyCore.circleChar θ))) := fun n ↦
    ENNReal.measurable_ofReal.comp
      (continuous_hardyPartialKernel_circle hp hu hφ hφ_maps n hr).measurable
  have hmono_G : Monotone (fun (n : ℕ) (θ : AddCircle (1 : ℝ)) ↦
      ENNReal.ofReal (hardyPartialKernel u φ v v' p n
        ((r : ℂ) * PolydiscHardyCore.circleChar θ))) :=
    fun _ _ hmn θ ↦ ENNReal.ofReal_le_ofReal (hardyPartialKernel_mono hp _ hmn)
  have hsup_le : ∫⁻ θ : AddCircle (1 : ℝ), ⨆ n : ℕ, ENNReal.ofReal (hardyPartialKernel u φ v v' p n
      ((r : ℂ) * PolydiscHardyCore.circleChar θ)) ∂PolydiscHardyCore.unitCircleMeasure ≤
      ENNReal.ofReal ((2 : ℝ) ^ p * C ^ p * ‖T‖ ^ p) := by
    rw [lintegral_iSup hm_G hmono_G]
    refine iSup_le fun n ↦ ?_
    have hint_n : Integrable (fun θ : AddCircle (1 : ℝ) ↦
        hardyPartialKernel u φ v v' p n ((r : ℂ) * PolydiscHardyCore.circleChar θ))
        PolydiscHardyCore.unitCircleMeasure :=
      (continuous_hardyPartialKernel_circle hp hu hφ hφ_maps n hr).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n
      (Eventually.of_forall fun _ ↦ hardyPartialKernel_nonneg u φ v v' p n _)]
    exact ENNReal.ofReal_le_ofReal (hardyPartialKernel_mean_le hp hX hv hu hφ hφ_maps T hT n hr)
  have hlo : ∫⁻ θ : AddCircle (1 : ℝ), ENNReal.ofReal
      (‖u ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p *
        v' ((r : ℂ) * PolydiscHardyCore.circleChar θ) /
          v (φ ((r : ℂ) * PolydiscHardyCore.circleChar θ)))
      ∂PolydiscHardyCore.unitCircleMeasure ≤ ENNReal.ofReal (‖T‖ ^ p) := by
    have hint_lo : Integrable (fun θ : AddCircle (1 : ℝ) ↦
        ‖u ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p *
          v' ((r : ℂ) * PolydiscHardyCore.circleChar θ) /
            v (φ ((r : ℂ) * PolydiscHardyCore.circleChar θ)))
        PolydiscHardyCore.unitCircleMeasure :=
      (continuous_hardyTail_circle hp hu hφ hφ_maps hr).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lo (Eventually.of_forall fun _ ↦
      div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (v'.nonneg _)) (v.nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hardy_tail_mean_le hX hv hφ_maps T hT hr)
  have hpt : ∀ θ : AddCircle (1 : ℝ),
      ENNReal.ofReal (hardyWeightedCompIntegrand u φ v v' p
        ((r : ℂ) * PolydiscHardyCore.circleChar θ)) ≤
        ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal
          (‖u ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p *
            v' ((r : ℂ) * PolydiscHardyCore.circleChar θ) /
              v (φ ((r : ℂ) * PolydiscHardyCore.circleChar θ))) +
          ENNReal.ofReal (c0 ^ (-(p / 2))) *
            ⨆ n : ℕ, ENNReal.ofReal (hardyPartialKernel u φ v v' p n
              ((r : ℂ) * PolydiscHardyCore.circleChar θ)) := fun θ ↦ by
    let z : ℂ := (r : ℂ) * PolydiscHardyCore.circleChar θ
    have hz : z ∈ ball (0 : ℂ) 1 := radialPoint_mem_ball' hr.1.le hr.2 θ
    have hφ1 : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hφ_maps hz)
    have h1φ_pos : 0 < 1 - ‖φ z‖ ^ 2 := by nlinarith [norm_nonneg (φ z)]
    by_cases hhalf : ‖φ z‖ ^ 2 < 1 / 2
    · refine le_trans ?_ le_self_add
      rw [← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hinv : (1 - ‖φ z‖ ^ 2)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ h1φ_pos).mpr (by linarith)
      rw [hardyWeightedCompIntegrand_def, div_eq_mul_inv, mul_inv, ← mul_assoc,
        mul_comm _ (1 - ‖φ z‖ ^ 2)⁻¹, mul_assoc]
      have hM_nn : 0 ≤ ‖u z‖ ^ p * v' z / v (φ z) :=
        div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg (u z)) p) (v'.nonneg z))
          (v.nonneg _)
      have := mul_le_mul_of_nonneg_right hinv hM_nn
      dsimp only [z]
      linarith [show ‖u z‖ ^ p * v' z * (1 - ‖φ z‖ ^ 2)⁻¹ * (v (φ z))⁻¹ =
        (1 - ‖φ z‖ ^ 2)⁻¹ * (‖u z‖ ^ p * v' z / v (φ z)) by ring]
    · push Not at hhalf
      refine le_trans ?_ le_add_self
      have ht_mem : ‖φ z‖ ^ 2 ∈ Set.Ico (1 / 2 : ℝ) 1 :=
        ⟨hhalf, by nlinarith [norm_nonneg (φ z)]⟩
      obtain ⟨hsum, htsum⟩ := hardySeriesLowerConst_spec hp ht_mem
      have hterm_eq : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (2 / p - 1) * (‖φ z‖ ^ 2) ^ (k + 1) =
          ((k + 1 : ℝ) ^ (2 / p - 1)) * (‖φ z‖ ^ 2) ^ (k + 1) := fun k ↦ by
        norm_cast
      let Sinf : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ (2 / p - 1)) * (‖φ z‖ ^ 2) ^ (k + 1)
      let M : ℝ := ‖u z‖ ^ p * v' z / v (φ z)
      have hM_nn : 0 ≤ M := div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
        (v'.nonneg z)) (v.nonneg _)
      have htend : Tendsto (fun n : ℕ ↦
          ENNReal.ofReal (hardyPartialKernel u φ v v' p n z)) atTop
          (𝓝 (ENNReal.ofReal (Sinf ^ (p / 2) * M))) := by
        have h1 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
            ((k + 1 : ℝ) ^ (2 / p - 1)) * (‖φ z‖ ^ 2) ^ (k + 1)) atTop (𝓝 Sinf) :=
          hsum.hasSum.tendsto_sum_nat
        have h2 : Tendsto (fun n : ℕ ↦
            (∑ k ∈ Finset.range n,
              ((k + 1 : ℝ) ^ (2 / p - 1)) * (‖φ z‖ ^ 2) ^ (k + 1)) ^ (p / 2) * M)
            atTop (𝓝 (Sinf ^ (p / 2) * M)) :=
          ((h1.rpow_const (Or.inr (by linarith))).mul_const M)
        refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2).congr fun n ↦ ?_
        dsimp only [hardyPartialKernel, Function.comp_apply, M]
        simp_rw [hterm_eq]
      have hsup_ge : ENNReal.ofReal (Sinf ^ (p / 2) * M) ≤
          ⨆ n : ℕ, ENNReal.ofReal (hardyPartialKernel u φ v v' p n z) :=
        le_of_tendsto htend (Eventually.of_forall fun n ↦ le_iSup
          (fun m ↦ ENNReal.ofReal (hardyPartialKernel u φ v v' p m z)) n)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hsup_ge zero_le)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc0_pos.le _)]
      apply ENNReal.ofReal_le_ofReal
      have hrpow_lb : c0 ^ (p / 2) * (1 - ‖φ z‖ ^ 2)⁻¹ ≤ Sinf ^ (p / 2) := by
        have h1 := Real.rpow_le_rpow (mul_nonneg hc0_pos.le (Real.rpow_nonneg h1φ_pos.le _))
          htsum (show (0 : ℝ) ≤ p / 2 by linarith)
        rw [Real.mul_rpow hc0_pos.le (Real.rpow_nonneg h1φ_pos.le _),
          ← Real.rpow_mul h1φ_pos.le,
          show -(2 / p) * (p / 2) = (-1 : ℝ) by field_simp [hp0.ne'],
          Real.rpow_neg_one] at h1
        exact h1
      have hmul_lb : c0 ^ (-(p / 2)) * (c0 ^ (p / 2) * (1 - ‖φ z‖ ^ 2)⁻¹ * M) ≤
          c0 ^ (-(p / 2)) * (Sinf ^ (p / 2) * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow_lb hM_nn)
          (Real.rpow_nonneg hc0_pos.le _)
      have hcancel : c0 ^ (-(p / 2)) * (c0 ^ (p / 2) * (1 - ‖φ z‖ ^ 2)⁻¹ * M) =
          hardyWeightedCompIntegrand u φ v v' p z := by
        rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hc0_pos, neg_add_cancel, Real.rpow_zero,
          one_mul, hardyWeightedCompIntegrand_def, div_eq_mul_inv, mul_inv]
        dsimp only [M]; rw [div_eq_mul_inv]; ring
      exact hcancel ▸ hmul_lb
  have hm_tail : Measurable (fun θ : AddCircle (1 : ℝ) ↦ ENNReal.ofReal
      (‖u ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p *
        v' ((r : ℂ) * PolydiscHardyCore.circleChar θ) /
          v (φ ((r : ℂ) * PolydiscHardyCore.circleChar θ)))) :=
    ENNReal.measurable_ofReal.comp (continuous_hardyTail_circle hp hu hφ hφ_maps hr).measurable
  have hm_A : Measurable (fun θ : AddCircle (1 : ℝ) ↦ ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal
      (‖u ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p *
        v' ((r : ℂ) * PolydiscHardyCore.circleChar θ) /
          v (φ ((r : ℂ) * PolydiscHardyCore.circleChar θ)))) :=
    measurable_const.mul hm_tail
  have hint_mean := integrable_hardyWeightedCompIntegrand_circle (v := v) (v' := v')
    hp0.le hu hφ hφ_maps ⟨hr.1.le, hr.2⟩
  have heq_mean : ENNReal.ofReal (hardyWeightedCompMean u φ v v' p r) =
      ∫⁻ θ : AddCircle (1 : ℝ), ENNReal.ofReal (hardyWeightedCompIntegrand u φ v v' p
        ((r : ℂ) * PolydiscHardyCore.circleChar θ)) ∂PolydiscHardyCore.unitCircleMeasure := by
    rw [hardyWeightedCompMean_def]
    exact ofReal_integral_eq_lintegral_ofReal hint_mean (Eventually.of_forall fun θ ↦
      hardyWeightedCompIntegrand_nonneg
        (mem_ball_zero_iff.mp (hφ_maps (radialPoint_mem_ball' hr.1.le hr.2 θ))).le)
  have hlint_le : ENNReal.ofReal (hardyWeightedCompMean u φ v v' p r) ≤
      ENNReal.ofReal ((2 + (2 : ℝ) ^ p * C ^ p * c0 ^ (-(p / 2))) * ‖T‖ ^ p) := by
    rw [heq_mean]
    calc ∫⁻ θ : AddCircle (1 : ℝ), ENNReal.ofReal (hardyWeightedCompIntegrand u φ v v' p
            ((r : ℂ) * PolydiscHardyCore.circleChar θ)) ∂PolydiscHardyCore.unitCircleMeasure
        ≤ ∫⁻ θ : AddCircle (1 : ℝ),
            (ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal
              (‖u ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p *
                v' ((r : ℂ) * PolydiscHardyCore.circleChar θ) /
                  v (φ ((r : ℂ) * PolydiscHardyCore.circleChar θ))) +
              ENNReal.ofReal (c0 ^ (-(p / 2))) *
                ⨆ n : ℕ, ENNReal.ofReal (hardyPartialKernel u φ v v' p n
                  ((r : ℂ) * PolydiscHardyCore.circleChar θ)))
            ∂PolydiscHardyCore.unitCircleMeasure :=
          lintegral_mono hpt
      _ = ∫⁻ θ : AddCircle (1 : ℝ), ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal
            (‖u ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p *
              v' ((r : ℂ) * PolydiscHardyCore.circleChar θ) /
                v (φ ((r : ℂ) * PolydiscHardyCore.circleChar θ)))
            ∂PolydiscHardyCore.unitCircleMeasure +
          ∫⁻ θ : AddCircle (1 : ℝ), ENNReal.ofReal (c0 ^ (-(p / 2))) *
            ⨆ n : ℕ, ENNReal.ofReal (hardyPartialKernel u φ v v' p n
              ((r : ℂ) * PolydiscHardyCore.circleChar θ))
            ∂PolydiscHardyCore.unitCircleMeasure :=
          lintegral_add_left hm_A _
      _ = ENNReal.ofReal (2 : ℝ) * ∫⁻ θ : AddCircle (1 : ℝ), ENNReal.ofReal
            (‖u ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p *
              v' ((r : ℂ) * PolydiscHardyCore.circleChar θ) /
                v (φ ((r : ℂ) * PolydiscHardyCore.circleChar θ)))
            ∂PolydiscHardyCore.unitCircleMeasure +
          ENNReal.ofReal (c0 ^ (-(p / 2))) * ∫⁻ θ : AddCircle (1 : ℝ),
            ⨆ n : ℕ, ENNReal.ofReal (hardyPartialKernel u φ v v' p n
              ((r : ℂ) * PolydiscHardyCore.circleChar θ))
            ∂PolydiscHardyCore.unitCircleMeasure := by
          rw [lintegral_const_mul _ hm_tail, lintegral_const_mul _ (Measurable.iSup hm_G)]
      _ ≤ ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal (‖T‖ ^ p) +
            ENNReal.ofReal (c0 ^ (-(p / 2))) * ENNReal.ofReal ((2 : ℝ) ^ p * C ^ p * ‖T‖ ^ p) :=
          add_le_add (mul_le_mul_of_nonneg_left hlo zero_le)
            (mul_le_mul_of_nonneg_left hsup_le zero_le)
      _ = ENNReal.ofReal ((2 + (2 : ℝ) ^ p * C ^ p * c0 ^ (-(p / 2))) * ‖T‖ ^ p) := by
          rw [← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hc0_pos.le _),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le

/-- **Repaired Theorem `\label{g5}` (cf. `\eqref{r5}`), automatic uniform boundedness:** if `X`
is an infinite-dimensional complex normed space, `2 ≤ p`, `v = |μ|` (`HasAnalyticModulus v μ`),
and a bounded linear operator `T : wH_v^p(X) →L[ℂ] H_{v'}^p(X)` realizes `uC_φ`, then
`r ↦ hardyWeightedCompMean u φ v v' p r` is uniformly bounded above on `Set.Ioo (0 : ℝ) 1`. -/
theorem bddAbove_hardyWeightedCompMean_of_realizes {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ}
    (hp : 2 ≤ p) [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : ¬ FiniteDimensional ℂ X) (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1)) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (T : WeakWeightedHardySpace v p X →L[ℂ] WeightedHardySpace v' p X)
    (hT : ∀ f : WeakWeightedHardySpace v p X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z)) :
    BddAbove (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦ hardyWeightedCompMean u φ v v' p r.1) := by
  refine ⟨(2 + (2 : ℝ) ^ p * DiskHardySpace.hardyCoeffMultiplierConst p ^ p *
    hardySeriesLowerConst p hp ^ (-(p / 2))) * ‖T‖ ^ p, ?_⟩
  rintro _ ⟨r, rfl⟩
  exact hardyWeightedCompMean_le_of_realizes hp hX hv hu hφ hφ_maps T hT r.2

/-- **Repaired Theorem `\label{g5}` (cf. `\eqref{r5}`), lower operator-norm bound:** for any
infinite-dimensional complex normed space `X`, `2 ≤ p`, and bounded
`T : wH_v^p(X) →L[ℂ] H_{v'}^p(X)` realizing `uC_φ`, `hardyWeightedCompLowerConst p *
  (⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1) ^ (1 / p) ≤ ‖T‖`. -/
theorem lower_le_norm_weightedCompHardy_of_realizes {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ}
    (hp : 2 ≤ p) [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : ¬ FiniteDimensional ℂ X) (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1)) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (T : WeakWeightedHardySpace v p X →L[ℂ] WeightedHardySpace v' p X)
    (hT : ∀ f : WeakWeightedHardySpace v p X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z)) :
    hardyWeightedCompLowerConst p *
        (⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1) ^ (1 / p) ≤ ‖T‖ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  set M : ℝ := 2 + (2 : ℝ) ^ p * DiskHardySpace.hardyCoeffMultiplierConst p ^ p *
    hardySeriesLowerConst p hp ^ (-(p / 2))
  have hM_pos : 0 < M := by
    have hCp := (DiskHardySpace.hardyCoeffMultiplierConst_pos hp).le
    have hcs := (hardySeriesLowerConst_pos hp).le
    dsimp only [M]; positivity
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have hsup_le :
      (⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1) ≤ M * ‖T‖ ^ p :=
    ciSup_le fun r ↦ hardyWeightedCompMean_le_of_realizes hp hX hv hu hφ hφ_maps T hT r.2
  have hsup_nn : 0 ≤ ⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1 :=
    (hardyWeightedCompMean_nonneg hφ_maps ⟨by norm_num, by norm_num⟩).trans
      (le_ciSup (bddAbove_hardyWeightedCompMean_of_realizes hp hX hv hu hφ hφ_maps T hT)
        ⟨1 / 2, by norm_num, by norm_num⟩)
  have hrpow := Real.rpow_le_rpow hsup_nn hsup_le (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow hM_pos.le (Real.rpow_nonneg (norm_nonneg T) p),
    ← Real.rpow_mul (norm_nonneg T), mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow
  have hconst_eq : hardyWeightedCompLowerConst p = M ^ (-(1 / p)) := by
    unfold hardyWeightedCompLowerConst; rw [dite_eq_left hp]
  have hmul := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hM_pos.le (-(1 / p)))
  rw [← mul_assoc, ← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero, one_mul,
    ← hconst_eq] at hmul
  exact hmul

/-- **Repaired Theorem `\label{g5}` (cf. `\eqref{r5}`), two-sided norm equivalence:** for any
infinite-dimensional complex normed space `X`, `2 ≤ p`, `v = |μ|`, and bounded operator
`T : wH_v^p(X) →L[ℂ] H_{v'}^p(X)` realizing `uC_φ`, `‖T‖` is two-sided comparable to the radial
supremum `(⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1) ^ (1 / p)`. -/
theorem weightedCompHardy_norm_equiv {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : ¬ FiniteDimensional ℂ X) (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1)) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (T : WeakWeightedHardySpace v p X →L[ℂ] WeightedHardySpace v' p X)
    (hT : ∀ f : WeakWeightedHardySpace v p X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z)) :
    ∃ c : ℝ, 0 < c ∧
      c * (⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1) ^ (1 / p) ≤ ‖T‖ ∧
      ‖T‖ ≤ (⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1) ^ (1 / p) :=
  ⟨hardyWeightedCompLowerConst p, hardyWeightedCompLowerConst_pos hp,
    lower_le_norm_weightedCompHardy_of_realizes hp hX hv hu hφ hφ_maps T hT,
    norm_weightedCompHardyCLM_le_of_realizes hv hu hφ hφ_maps
      (bddAbove_hardyWeightedCompMean_of_realizes hp hX hv hu hφ hφ_maps T hT) T hT⟩

/-- **Repaired Theorem `\label{g5}` (cf. `\eqref{r5}`), boundedness characterization:** `uC_φ`
defines a bounded linear operator `wH_v^p(X) →L[ℂ] H_{v'}^p(X)` if and only if the radial Hardy
kernel means `r ↦ hardyWeightedCompMean u φ v v' p r` are uniformly bounded on `Set.Ioo 0 1`. -/
theorem weightedCompHardy_bounded_iff {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : ¬ FiniteDimensional ℂ X) (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1)) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1)) :
    (∃ T : WeakWeightedHardySpace v p X →L[ℂ] WeightedHardySpace v' p X,
        ∀ f : WeakWeightedHardySpace v p X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z)) ↔
      BddAbove (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦ hardyWeightedCompMean u φ v v' p r.1) :=
  ⟨fun ⟨T, hT⟩ ↦ bddAbove_hardyWeightedCompMean_of_realizes hp hX hv hu hφ hφ_maps T hT,
    fun hbdd ↦ ⟨weightedCompHardyCLM hv hu hφ hφ_maps hbdd,
      fun f _ hz ↦ weightedCompHardyCLM_apply_of_mem hv hu hφ hφ_maps hbdd f hz⟩⟩

/-- **Repaired Theorem `\label{g5}` (cf. `\eqref{r5}`), supremum-of-roots norm equivalence:**
two-sided norm comparability with the `(1 / p)` power inside the supremum over `r ∈ (0, 1)`. -/
theorem weightedCompHardy_norm_equiv_iSup_rpow {v v' : DiskWeight} {μ : ℂ → ℂ} {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : ¬ FiniteDimensional ℂ X) (hv : HasAnalyticModulus v μ) {u φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1)) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball 0 1))
    (T : WeakWeightedHardySpace v p X →L[ℂ] WeightedHardySpace v' p X)
    (hT : ∀ f : WeakWeightedHardySpace v p X, ∀ z ∈ ball (0 : ℂ) 1, T f z = u z • f (φ z)) :
    ∃ c : ℝ, 0 < c ∧
      c * (⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1 ^ (1 / p)) ≤ ‖T‖ ∧
      ‖T‖ ≤ ⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1 ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have h1p : 0 < 1 / p := div_pos zero_lt_one hp0
  have hbdd := bddAbove_hardyWeightedCompMean_of_realizes hp hX hv hu hφ hφ_maps T hT
  have hnonempty : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have hbdd_rpow : BddAbove (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦
      hardyWeightedCompMean u φ v v' p r.1 ^ (1 / p)) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨max M 0 ^ (1 / p), ?_⟩
    rintro _ ⟨r, rfl⟩
    exact Real.rpow_le_rpow (hardyWeightedCompMean_nonneg hφ_maps ⟨r.2.1.le, r.2.2⟩)
      ((hM ⟨r, rfl⟩).trans (le_max_left M 0)) h1p.le
  have hsup_eq : (⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1) ^ (1 / p) =
      ⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1 ^ (1 / p) := by
    have hS_nn : 0 ≤ ⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1 :=
      (hardyWeightedCompMean_nonneg hφ_maps ⟨by norm_num, by norm_num⟩).trans
        (le_ciSup hbdd ⟨1 / 2, by norm_num, by norm_num⟩)
    have hRHS_nn : 0 ≤ ⨆ r : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p r.1 ^ (1 / p) :=
      (Real.rpow_nonneg (hardyWeightedCompMean_nonneg hφ_maps ⟨by norm_num, by norm_num⟩) _).trans
        (le_ciSup hbdd_rpow ⟨1 / 2, by norm_num, by norm_num⟩)
    apply le_antisymm
    · refine (Real.rpow_le_rpow_iff (Real.rpow_nonneg hS_nn _) hRHS_nn hp0).mp ?_
      rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
      refine ciSup_le fun r ↦ ?_
      calc hardyWeightedCompMean u φ v v' p r.1
          = (hardyWeightedCompMean u φ v v' p r.1 ^ (1 / p)) ^ p := by
              rw [← Real.rpow_mul (hardyWeightedCompMean_nonneg hφ_maps ⟨r.2.1.le, r.2.2⟩),
                one_div_mul_cancel hp0.ne', Real.rpow_one]
        _ ≤ (⨆ s : Set.Ioo (0 : ℝ) 1, hardyWeightedCompMean u φ v v' p s.1 ^ (1 / p)) ^ p :=
              Real.rpow_le_rpow (Real.rpow_nonneg
                (hardyWeightedCompMean_nonneg hφ_maps ⟨r.2.1.le, r.2.2⟩) _)
                (le_ciSup hbdd_rpow r) hp0.le
    · refine ciSup_le fun r ↦ ?_
      exact Real.rpow_le_rpow (hardyWeightedCompMean_nonneg hφ_maps ⟨r.2.1.le, r.2.2⟩)
        (le_ciSup hbdd r) h1p.le
  obtain ⟨c, hc_pos, hlo, hhi⟩ :=
    weightedCompHardy_norm_equiv hp hX hv hu hφ hφ_maps T hT
  exact ⟨c, hc_pos, hsup_eq ▸ hlo, hsup_eq ▸ hhi⟩

end HardyNormEquivalence

end Papers.arxiv_1211_6399

end

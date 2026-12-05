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

public import Papers.arxiv_1208_4161.DiscreteCramerRao
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta

import Mathlib.Tactic.FieldSimp

/-!
# Lyapunov Third-Moment Bound and Multivariate Score Central Limit Theorem

This module formalizes the score central limit theorem ingredients in the proof of Theorem 1
(`\label{thm_2,Eq3_42,Eq3_43}`, Eqs. 3.49–3.50) of Shen, Varshney, and Zhu (`arXiv:1208.4161v1`):

1. **Lyapunov third-moment bound (Eq. 3.49)**: `lyapunovRatio_le_inv_sqrt`, showing that the
   standardized third-moment sum is $O(N^{-1/2})$.
2. **Multivariate score CLT via Cramér–Wold / Lindeberg–Feller (Eq. 3.50)**:
   `normalizedMultiScore_tendstoInDistribution`, proving
   $N_m^{-1/2} \nabla_\theta l(\theta^*) \xrightarrow{d} \mathcal{N}(0, S_\omega^2)$ where
   $S_\omega^2 = \sum_{j=1}^J \omega_j \mathcal{I}(\theta^*; I^{(j)})$.

## Main declarations

- `Papers.arxiv_1208_4161.lyapunovRatio_le_inv_sqrt`
- `Papers.arxiv_1208_4161.normalizedMultiScore_tendstoInDistribution`

## Source correspondence

- `Auto_single_MLE.tex` (`arXiv:1208.4161v1`):
  - `\label{thm_2,Eq3_42,Eq3_43}` (lines 1088–1143): Eqs. 3.49–3.50.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_1208_4161

/-! ### 1. Categorical Expectations and Second-Moment Helpers -/

section CategoricalExpectations

private lemma comp_categorical_eq_sum_indicator {Ω 𝒮 E : Type*} [Fintype 𝒮] [AddCommMonoid E]
    (U_rv : Ω → 𝒮) (g : 𝒮 → E) (ω : Ω) :
    g (U_rv ω) = ∑ u : 𝒮, {ω' : Ω | U_rv ω' = u}.indicator (fun _ ↦ g u) ω := by
  classical
  rw [Finset.sum_eq_single (U_rv ω)]
  · simp
  · intro u _ hu
    simp [Set.indicator_of_notMem, Ne.symm hu]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma integrable_comp_categorical {Ω 𝒮 E : Type*} [Finite 𝒮]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E]
    {U_rv : Ω → 𝒮} (hU_meas : ∀ u : 𝒮, MeasurableSet {ω | U_rv ω = u}) (g : 𝒮 → E) :
    Integrable (fun ω ↦ g (U_rv ω)) P := by
  have := Fintype.ofFinite 𝒮
  have heq : (fun ω ↦ g (U_rv ω)) =
      fun ω ↦ ∑ u : 𝒮, {ω' : Ω | U_rv ω' = u}.indicator (fun _ ↦ g u) ω :=
    funext fun ω ↦ comp_categorical_eq_sum_indicator U_rv g ω
  rw [heq]
  exact integrable_finsetSum Finset.univ fun u _ ↦
    (integrableOn_const (hs := measure_ne_top P _)).integrable_indicator (hU_meas u)

private lemma integral_comp_categorical {Ω 𝒮 E : Type*} [Fintype 𝒮]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U_rv : Ω → 𝒮} (hU_meas : ∀ u : 𝒮, MeasurableSet {ω | U_rv ω = u})
    {p : 𝒮 → ℝ} (hp_nonneg : ∀ u : 𝒮, 0 ≤ p u)
    (hU_law : ∀ u : 𝒮, P {ω | U_rv ω = u} = ENNReal.ofReal (p u)) (g : 𝒮 → E) :
    ∫ ω, g (U_rv ω) ∂P = ∑ u : 𝒮, p u • g u := by
  have heq : (fun ω ↦ g (U_rv ω)) =
      fun ω ↦ ∑ u : 𝒮, {ω' : Ω | U_rv ω' = u}.indicator (fun _ ↦ g u) ω :=
    funext fun ω ↦ comp_categorical_eq_sum_indicator U_rv g ω
  rw [heq, integral_finsetSum Finset.univ fun u _ ↦
    (integrableOn_const (hs := measure_ne_top P _)).integrable_indicator (hU_meas u)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_indicator_const (g u) (hU_meas u)]
  simp only [Measure.real, hU_law u, ENNReal.toReal_ofReal (hp_nonneg u)]

private lemma memLp_two_comp_categorical {Ω 𝒮 E : Type*} [Finite 𝒮]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    {U_rv : Ω → 𝒮} (hU_meas : ∀ u : 𝒮, MeasurableSet {ω | U_rv ω = u}) (g : 𝒮 → E) :
    MemLp (fun ω ↦ g (U_rv ω)) 2 P := by
  have := Fintype.ofFinite 𝒮
  let B : ℝ := ∑ u : 𝒮, ‖g u‖ + 1
  have hB : ∀ ω, ‖g (U_rv ω)‖ ≤ B := fun ω ↦ by
    calc ‖g (U_rv ω)‖ ≤ ∑ u : 𝒮, ‖g u‖ :=
          Finset.single_le_sum (fun u _ ↦ norm_nonneg _) (Finset.mem_univ (U_rv ω))
      _ ≤ B := le_add_of_nonneg_right zero_le_one
  exact MemLp.of_bound (integrable_comp_categorical hU_meas g).aestronglyMeasurable B
    (Eventually.of_forall hB)

end CategoricalExpectations

/-! ### 2. Lyapunov Condition and Multivariate Score CLT (Eqs. 3.49–3.50) -/

section ScoreCLT

/-- **Lyapunov third-moment bound (Eq. 3.49)**: if each quantized score vector satisfies
$\|s_{\theta^*, j}(u)\| \le B$ (`0 ≤ B`), then the sum of third absolute moments of the
$N^{-1/2}$-standardized triangular array is bounded above by $B^3 / \sqrt{N}$. -/
theorem lyapunovRatio_le_inv_sqrt {d J : ℕ} {𝒮 : Type*}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {θ₀ : EuclideanSpace ℝ (Fin d)}
    {N : Fin J → ℕ} (U : ∀ j : Fin J, Ω → Fin (N j) → 𝒮)
    {B : ℝ} (hB_nonneg : 0 ≤ B)
    (hB : ∀ j : Fin J, ∀ u : 𝒮, ‖scoreVec (f j) θ₀ u‖ ≤ B) :
    ∑ j : Fin J, ∑ n : Fin (N j),
      ∫ ω, ‖(Real.sqrt ((∑ j', N j' : ℕ) : ℝ))⁻¹ •
        scoreVec (f j) θ₀ (U j ω n)‖ ^ 3 ∂P ≤
      B ^ 3 / Real.sqrt ((∑ j', N j' : ℕ) : ℝ) := by
  let N_tot : ℕ := ∑ j', N j'
  by_cases hN0 : N_tot = 0
  · have hNj0 : ∀ j : Fin J, N j = 0 := fun j ↦
      Nat.eq_zero_of_le_zero (hN0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j))
    have hlhs : ∑ j : Fin J, ∑ n : Fin (N j),
        ∫ ω, ‖(Real.sqrt (N_tot : ℝ))⁻¹ • scoreVec (f j) θ₀ (U j ω n)‖ ^ 3 ∂P = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hemp : (Finset.univ : Finset (Fin (N j))) = ∅ := by
        rw [Finset.univ_eq_empty_iff]; exact Fin.isEmpty_iff.mpr (hNj0 j)
      simp [hemp]
    rw [hlhs]
    exact div_nonneg (pow_nonneg hB_nonneg 3) (Real.sqrt_nonneg _)
  · have hN_pos : (0 : ℝ) < (N_tot : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have hsqrt_pos : 0 < Real.sqrt (N_tot : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hterm : ∀ j : Fin J, ∀ n : Fin (N j),
        ∫ ω, ‖(Real.sqrt (N_tot : ℝ))⁻¹ • scoreVec (f j) θ₀ (U j ω n)‖ ^ 3 ∂P ≤
          (B / Real.sqrt (N_tot : ℝ)) ^ 3 := fun j n ↦ by
      have hpt : ∀ ω : Ω,
          ‖(Real.sqrt (N_tot : ℝ))⁻¹ • scoreVec (f j) θ₀ (U j ω n)‖ ^ 3 ≤
            (B / Real.sqrt (N_tot : ℝ)) ^ 3 := fun ω ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
          inv_mul_eq_div]
        exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hsqrt_pos.le)
          (div_le_div_of_nonneg_right (hB j (U j ω n)) hsqrt_pos.le) 3
      calc ∫ ω, ‖(Real.sqrt (N_tot : ℝ))⁻¹ • scoreVec (f j) θ₀ (U j ω n)‖ ^ 3 ∂P
          ≤ ∫ _ : Ω, (B / Real.sqrt (N_tot : ℝ)) ^ 3 ∂P :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 3)
              (integrable_const _) (Eventually.of_forall hpt)
        _ = (B / Real.sqrt (N_tot : ℝ)) ^ 3 := by simp
    have hsum : ∑ j : Fin J, ∑ n : Fin (N j),
        ∫ ω, ‖(Real.sqrt (N_tot : ℝ))⁻¹ • scoreVec (f j) θ₀ (U j ω n)‖ ^ 3 ∂P ≤
        (N_tot : ℝ) * (B / Real.sqrt (N_tot : ℝ)) ^ 3 := by
      calc ∑ j : Fin J, ∑ n : Fin (N j),
            ∫ ω, ‖(Real.sqrt (N_tot : ℝ))⁻¹ • scoreVec (f j) θ₀ (U j ω n)‖ ^ 3 ∂P
          ≤ ∑ j : Fin J, ∑ _n : Fin (N j), (B / Real.sqrt (N_tot : ℝ)) ^ 3 :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun n _ ↦ hterm j n
        _ = (N_tot : ℝ) * (B / Real.sqrt (N_tot : ℝ)) ^ 3 := by
            simp [N_tot, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
    refine hsum.trans_eq ?_
    have hsq : Real.sqrt (N_tot : ℝ) ^ 2 = (N_tot : ℝ) := Real.sq_sqrt hN_pos.le
    calc (N_tot : ℝ) * (B / Real.sqrt (N_tot : ℝ)) ^ 3
        = (Real.sqrt (N_tot : ℝ) ^ 2) * (B / Real.sqrt (N_tot : ℝ)) ^ 3 := by
          congr 1; exact hsq.symm
      _ = (Real.sqrt (N_tot : ℝ) ^ 2) * (B ^ 3 / (Real.sqrt (N_tot : ℝ) ^ 2 *
            Real.sqrt (N_tot : ℝ))) := by
          rw [div_pow, show Real.sqrt (N_tot : ℝ) ^ 3 =
            Real.sqrt (N_tot : ℝ) ^ 2 * Real.sqrt (N_tot : ℝ) by ring]
      _ = B ^ 3 / Real.sqrt (N_tot : ℝ) := by
          rw [hsq]; field_simp [hsqrt_pos.ne']

/-- **Multivariate score central limit theorem (Eq. 3.50)**: under `MultiQuantizerRegularity`,
when total sample size $N_m = \sum_{j=1}^J N_{m,j} \to \infty$ and $N_{m,j} / N_m \to \omega_j$,
the standardized multi-quantizer score vector $N_m^{-1/2} \nabla_\theta l(\theta^*)$ converges in
distribution to $\mathcal{N}(0, S_\omega^2)$ where $S_\omega^2 = \sum_{j=1}^J \omega_j
\mathcal{I}(\theta^*; I^{(j)})$. -/
theorem normalizedMultiScore_tendstoInDistribution {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : MultiQuantizerRegularity Θ f ω θ₀)
    {N : ℕ → Fin J → ℕ}
    (hN_tot_atTop : Tendsto (fun m ↦ ∑ j : Fin J, N m j) atTop atTop)
    (hN_prop : ∀ j, Tendsto (fun m ↦ (N m j : ℝ) / ((∑ j', N m j' : ℕ) : ℝ)) atTop (𝓝 (ω j)))
    (U : ∀ m (j : Fin J), Ω m → Fin (N m j) → 𝒮)
    (hU_meas : ∀ m j n u, MeasurableSet {ω' : Ω m | U m j ω' n = u})
    (hU_law : ∀ m j n u, (P m) {ω' : Ω m | U m j ω' n = u} = ENNReal.ofReal (f j θ₀ u))
    (hU_indep : ∀ m, iIndepFun (fun (p : Σ j : Fin J, Fin (N m j)) (ω' : Ω m) ↦
      U m p.1 ω' p.2) (P m))
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (multivariateGaussian 0
      (weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) θ₀))) P') :
    TendstoInDistribution
      (fun m (ω' : Ω m) ↦ (Real.sqrt ((∑ j, N m j : ℕ) : ℝ))⁻¹ •
        multiSampleScore f (N m) θ₀ (fun j ↦ U m j ω'))
      atTop Z P P' := by
  classical
  let N_tot : ℕ → ℕ := fun m ↦ ∑ j : Fin J, N m j
  let S_ω : Matrix (Fin d) (Fin d) ℝ :=
    weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) θ₀)
  have hcard : ∀ m, Fintype.card (Σ j : Fin J, Fin (N m j)) = N_tot m := fun m ↦ by
    simp [N_tot]
  let e : ∀ m, Fin (N_tot m) ≃ Σ j : Fin J, Fin (N m j) := fun m ↦
    (Fintype.equivFinOfCardEq (hcard m)).symm
  let X : (m : ℕ) → ℕ → Ω m → EuclideanSpace ℝ (Fin d) := fun m idx ω' ↦
    if h : idx < N_tot m then
      let p := e m ⟨idx, h⟩
      (Real.sqrt (N_tot m : ℝ))⁻¹ • scoreVec (f p.1) θ₀ (U m p.1 ω' p.2)
    else 0
  have hrow_eq : ∀ m (ω' : Ω m),
      ∑ idx ∈ Finset.range (N_tot m), X m idx ω' =
        (Real.sqrt (N_tot m : ℝ))⁻¹ • multiSampleScore f (N m) θ₀ (fun j ↦ U m j ω') := by
    intro m ω'
    have hfin : ∑ idx ∈ Finset.range (N_tot m), X m idx ω' =
        ∑ idx : Fin (N_tot m),
          (Real.sqrt (N_tot m : ℝ))⁻¹ •
            scoreVec (f (e m idx).1) θ₀ (U m (e m idx).1 ω' (e m idx).2) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      dsimp [X]
      rw [ite_eq_left idx.2]
    rw [hfin, Equiv.sum_comp (e m) (fun p : Σ j : Fin J, Fin (N m j) ↦
      (Real.sqrt (N_tot m : ℝ))⁻¹ • scoreVec (f p.1) θ₀ (U m p.1 ω' p.2)),
      Fintype.sum_sigma, multiSampleScore_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum]
  have hS_psd : S_ω.PosSemidef := by
    dsimp [S_ω]
    rw [weightedFisherMatrix_def]
    refine Finset.sum_induction _ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.PosSemidef)
      (fun _ _ h1 h2 ↦ h1.add h2) Matrix.PosSemidef.zero fun j _ ↦ ?_
    exact (discreteFisherMatrix_posSemidef (fun u ↦
      (hreg.pos j θ₀ (interior_subset hreg.mem_interior) u).le)).smul (hreg.ω_nonneg j)
  have hLp : ∀ m, ∀ idx < N_tot m, MemLp (X m idx) 2 (P m) := fun m idx hidx ↦ by
    have hX_eq : X m idx = fun ω' ↦
        (Real.sqrt (N_tot m : ℝ))⁻¹ •
          scoreVec (f (e m ⟨idx, hidx⟩).1) θ₀ (U m (e m ⟨idx, hidx⟩).1 ω' (e m ⟨idx, hidx⟩).2) := by
      ext ω'; dsimp [X]; rw [dite_eq_left hidx]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [hX_eq]
    exact memLp_two_comp_categorical (hU_meas m (e m ⟨idx, hidx⟩).1 (e m ⟨idx, hidx⟩).2)
      (fun u ↦ (Real.sqrt (N_tot m : ℝ))⁻¹ • scoreVec (f (e m ⟨idx, hidx⟩).1) θ₀ u)
  have hindep : ∀ m, iIndepFun ((Finset.range (N_tot m)).restrict (X m)) (P m) := fun m ↦ by
    let idxMap : ↥(Finset.range (N_tot m)) → Σ j : Fin J, Fin (N m j) := fun k ↦
      e m ⟨k.1, Finset.mem_range.mp k.2⟩
    have hinj : Function.Injective idxMap := fun k₁ k₂ h ↦ by
      have hfin := (e m).injective h
      exact Subtype.ext (Fin.mk.inj hfin)
    have hpre : iIndepFun (fun k (ω' : Ω m) ↦ U m (idxMap k).1 ω' (idxMap k).2) (P m) :=
      (hU_indep m).precomp hinj
    let gMap : ∀ k : ↥(Finset.range (N_tot m)), 𝒮 → EuclideanSpace ℝ (Fin d) := fun k u ↦
      (Real.sqrt (N_tot m : ℝ))⁻¹ • scoreVec (f (idxMap k).1) θ₀ u
    have hg_meas : ∀ k, Measurable (gMap k) := fun _ ↦ measurable_of_finite _
    have hcomp := hpre.comp gMap hg_meas
    refine hcomp.congr fun k ↦ Filter.EventuallyEq.of_eq ?_
    ext ω'
    dsimp [Finset.restrict, X, gMap, idxMap]
    rw [dite_eq_left (Finset.mem_range.mp k.2)]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hmean : ∀ m, ∀ idx < N_tot m, ∫ ω', X m idx ω' ∂P m = 0 := fun m idx hidx ↦ by
    let p := e m ⟨idx, hidx⟩
    have hX_eq : X m idx = fun ω' ↦
        (Real.sqrt (N_tot m : ℝ))⁻¹ • scoreVec (f p.1) θ₀ (U m p.1 ω' p.2) := by
      ext ω'; dsimp [X]; rw [dite_eq_left hidx]
      simp only [p, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [hX_eq, integral_comp_categorical (hU_meas m p.1 p.2)
      (fun u ↦ (hreg.pos p.1 θ₀ (interior_subset hreg.mem_interior) u).le)
      (hU_law m p.1 p.2)
      (fun u ↦ (Real.sqrt (N_tot m : ℝ))⁻¹ • scoreVec (f p.1) θ₀ u)]
    ext a
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply]
    have hbart := hreg.sum_mul_scoreVec_eq_zero p.1 a
    calc ∑ u : 𝒮, f p.1 θ₀ u * ((Real.sqrt (N_tot m : ℝ))⁻¹ * scoreVec (f p.1) θ₀ u a)
        = (Real.sqrt (N_tot m : ℝ))⁻¹ * ∑ u : 𝒮, f p.1 θ₀ u * scoreVec (f p.1) θ₀ u a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hbart, mul_zero]
  let B : ℝ := ∑ j : Fin J, ∑ u : 𝒮, ‖scoreVec (f j) θ₀ u‖ + 1
  have hB_bound : ∀ j : Fin J, ∀ u : 𝒮, ‖scoreVec (f j) θ₀ u‖ ≤ B := fun j u ↦ by
    calc ‖scoreVec (f j) θ₀ u‖
        ≤ ∑ u' : 𝒮, ‖scoreVec (f j) θ₀ u'‖ :=
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ u)
      _ ≤ ∑ j' : Fin J, ∑ u' : 𝒮, ‖scoreVec (f j') θ₀ u'‖ :=
          Finset.single_le_sum (f := fun j' : Fin J ↦ ∑ u' : 𝒮, ‖scoreVec (f j') θ₀ u'‖)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      _ ≤ B := le_add_of_nonneg_right zero_le_one
  have hlind : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ ∑ idx ∈ Finset.range (N_tot m),
        ∫ ω' in {ω' | ε < ‖X m idx ω'‖}, ‖X m idx ω'‖ ^ 2 ∂P m) atTop (𝓝 0) := by
    intro ε hε
    have hsqrt_atTop : Tendsto (fun m ↦ Real.sqrt (N_tot m : ℝ)) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨M, hM⟩ := exists_nat_gt (max b 0 ^ 2)
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hN_tot_atTop.eventually_ge_atTop M)
        refine ⟨K, fun m hm ↦ ?_⟩
        have hM_le : (M : ℝ) ≤ (N_tot m : ℝ) := Nat.cast_le.mpr (hK m hm)
        calc b ≤ max b 0 := le_max_left b 0
          _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
          _ ≤ Real.sqrt (N_tot m : ℝ) := Real.sqrt_le_sqrt (hM.le.trans hM_le)
    have hdiv_tend : Tendsto (fun m ↦ B / Real.sqrt (N_tot m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_atTop
    have hev : ∀ᶠ m in atTop, B / Real.sqrt (N_tot m : ℝ) < ε :=
      hdiv_tend.eventually (gt_mem_nhds hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _) ?_
    filter_upwards [hev] with m hm
    have hemp_sum : ∑ idx ∈ Finset.range (N_tot m),
        ∫ ω' in {ω' | ε < ‖X m idx ω'‖}, ‖X m idx ω'‖ ^ 2 ∂P m = 0 := by
      refine Finset.sum_eq_zero fun idx hidx ↦ ?_
      have hidx' : idx < N_tot m := Finset.mem_range.mp hidx
      have hemp : {ω' : Ω m | ε < ‖X m idx ω'‖} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω' hω' ↦ by
          have hX_val : X m idx ω' = (Real.sqrt (N_tot m : ℝ))⁻¹ •
              scoreVec (f (e m ⟨idx, hidx'⟩).1) θ₀
                (U m (e m ⟨idx, hidx'⟩).1 ω' (e m ⟨idx, hidx'⟩).2) := by
            dsimp [X]; rw [dite_eq_left hidx']
          rw [Set.mem_ofPred_eq, hX_val, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_mul_eq_div] at hω'
          have hle := div_le_div_of_nonneg_right (hB_bound (e m ⟨idx, hidx'⟩).1
            (U m (e m ⟨idx, hidx'⟩).1 ω' (e m ⟨idx, hidx'⟩).2)) (Real.sqrt_nonneg (N_tot m : ℝ))
          exact not_lt_of_ge (hle.trans hm.le) hω'
      simp [hemp]
    rw [hemp_sum]
  have hcov : ∀ a b : Fin d, Tendsto (fun m ↦ ∑ idx ∈ Finset.range (N_tot m),
      ∫ ω', X m idx ω' a * X m idx ω' b ∂P m) atTop (𝓝 (S_ω a b)) := by
    intro a b
    have hlim_sum : Tendsto (fun m ↦ ∑ j : Fin J,
        ((N m j : ℝ) / (N_tot m : ℝ)) * discreteFisherMatrix (f j) θ₀ a b) atTop
        (𝓝 (S_ω a b)) := by
      dsimp [S_ω]
      rw [weightedFisherMatrix_def]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact tendsto_finsetSum Finset.univ fun j _ ↦
        (hN_prop j).mul_const (discreteFisherMatrix (f j) θ₀ a b)
    refine hlim_sum.congr' ?_
    filter_upwards [hN_tot_atTop.eventually_ge_atTop 1] with m hm
    have hN_pos : (0 : ℝ) < (N_tot m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
    have hsq : Real.sqrt (N_tot m : ℝ) ^ 2 = (N_tot m : ℝ) := Real.sq_sqrt hN_pos.le
    have hreidx : ∑ idx ∈ Finset.range (N_tot m), ∫ ω', X m idx ω' a * X m idx ω' b ∂P m =
        ∑ j : Fin J, ∑ n : Fin (N m j),
          ∫ ω', ((Real.sqrt (N_tot m : ℝ))⁻¹ * scoreVec (f j) θ₀ (U m j ω' n) a) *
            ((Real.sqrt (N_tot m : ℝ))⁻¹ * scoreVec (f j) θ₀ (U m j ω' n) b) ∂P m := by
      rw [← Fin.sum_univ_eq_sum_range]
      have hcongr : ∑ idx : Fin (N_tot m), ∫ ω', X m idx ω' a * X m idx ω' b ∂P m =
          ∑ idx : Fin (N_tot m),
            ∫ ω', ((Real.sqrt (N_tot m : ℝ))⁻¹ *
              scoreVec (f (e m idx).1) θ₀ (U m (e m idx).1 ω' (e m idx).2) a) *
              ((Real.sqrt (N_tot m : ℝ))⁻¹ *
              scoreVec (f (e m idx).1) θ₀ (U m (e m idx).1 ω' (e m idx).2) b) ∂P m := by
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        congr 1; ext ω'
        dsimp [X]; rw [ite_eq_left idx.2]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [hcongr, Equiv.sum_comp (e m) (fun p : Σ j : Fin J, Fin (N m j) ↦
        ∫ ω', ((Real.sqrt (N_tot m : ℝ))⁻¹ * scoreVec (f p.1) θ₀ (U m p.1 ω' p.2) a) *
          ((Real.sqrt (N_tot m : ℝ))⁻¹ * scoreVec (f p.1) θ₀ (U m p.1 ω' p.2) b) ∂P m),
        Fintype.sum_sigma]
    rw [hreidx]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner : ∀ n : Fin (N m j),
        ∫ ω', ((Real.sqrt (N_tot m : ℝ))⁻¹ * scoreVec (f j) θ₀ (U m j ω' n) a) *
          ((Real.sqrt (N_tot m : ℝ))⁻¹ * scoreVec (f j) θ₀ (U m j ω' n) b) ∂P m =
          (N_tot m : ℝ)⁻¹ * discreteFisherMatrix (f j) θ₀ a b := fun n ↦ by
      rw [integral_comp_categorical (hU_meas m j n)
        (fun u ↦ (hreg.pos j θ₀ (interior_subset hreg.mem_interior) u).le)
        (hU_law m j n)
        (fun u ↦ ((Real.sqrt (N_tot m : ℝ))⁻¹ * scoreVec (f j) θ₀ u a) *
          ((Real.sqrt (N_tot m : ℝ))⁻¹ * scoreVec (f j) θ₀ u b)),
        discreteFisherMatrix_apply]
      simp only [smul_eq_mul]
      calc ∑ u : 𝒮, f j θ₀ u * (((Real.sqrt (N_tot m : ℝ))⁻¹ * scoreVec (f j) θ₀ u a) *
              ((Real.sqrt (N_tot m : ℝ))⁻¹ * scoreVec (f j) θ₀ u b))
          = ((Real.sqrt (N_tot m : ℝ)) ^ 2)⁻¹ *
              ∑ u : 𝒮, f j θ₀ u * (scoreVec (f j) θ₀ u a * scoreVec (f j) θ₀ u b) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            ring
        _ = (N_tot m : ℝ)⁻¹ *
              ∑ u : 𝒮, f j θ₀ u * (scoreVec (f j) θ₀ u a * scoreVec (f j) θ₀ u b) := by
            rw [hsq]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      div_eq_mul_inv]
    ring
  have hclt := ProbabilityTheory.tendstoInDistribution_sum_multivariateGaussian_of_lindeberg
    hS_psd hLp hindep hmean hlind hcov hZ
  have hfun_eq : (fun m (ω' : Ω m) ↦ ∑ idx ∈ Finset.range (N_tot m), X m idx ω') =
      fun m (ω' : Ω m) ↦ (Real.sqrt (N_tot m : ℝ))⁻¹ •
        multiSampleScore f (N m) θ₀ (fun j ↦ U m j ω') := by
    funext m ω'; exact hrow_eq m ω'
  rwa [hfun_eq] at hclt

end ScoreCLT

end Papers.arxiv_1208_4161

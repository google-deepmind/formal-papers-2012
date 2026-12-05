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

public import Papers.arxiv_1208_4161.Consistency

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp

/-!
# Hessian Weak Law of Large Numbers and Second-Order Score Taylor Remainder

This module formalizes the remaining two asymptotic ingredients in the proof of Theorem 1 of
Shen, Varshney, and Zhu (`arXiv:1208.4161v1`):

1. **Hessian weak law of large numbers (Eqs. 3.51–3.52)**:
   `avgMultiHessian_tendstoInProbability`, proving $\frac{1}{N_m} \nabla^2_\theta l(\theta^*) \to_p
   -S_\omega^2$.
2. **Second-order score Taylor expansion under `(A6)` (Eqs. 3.47–3.48, Eq. 3.052)**:
   `score_secondOrder_taylor_remainder_bound`, bounding the quadratic score Taylor remainder by
   $C \|\theta - \theta^*\|^2$ uniformly in sample size and observations.

## Main declarations

- `Papers.arxiv_1208_4161.avgMultiHessian_tendstoInProbability`
- `Papers.arxiv_1208_4161.score_secondOrder_taylor_remainder_bound`

## Source correspondence

- `Auto_single_MLE.tex` (`arXiv:1208.4161v1`):
  - `\label{thm_2,Eq3_42,Eq3_43}` (lines 1038–1077, 1144–1173): Eqs. 3.47–3.48, 3.51–3.52,
    and Eq. 3.052.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators Matrix

namespace Papers.arxiv_1208_4161

/-! ### 1. Hessian Weak Law of Large Numbers (Eqs. 3.51–3.52) -/

section HessianWLLN

private lemma partialDeriv_sum_mul {d : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d) → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) θ) (a : Fin d) :
    partialDeriv a (fun θ' ↦ ∑ i ∈ s, c i * g i θ') θ =
      ∑ i ∈ s, c i * partialDeriv a (g i) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [partialDeriv_def]
  | @insert i s hi ih =>
    have h1 : DifferentiableAt ℝ (fun θ' ↦ c i * g i θ') θ :=
      (hg i (Finset.mem_insert_self i s)).const_mul (c i)
    have h2 : DifferentiableAt ℝ (fun θ' ↦ ∑ k ∈ s, c k * g k θ') θ :=
      DifferentiableAt.fun_sum fun k hk ↦
        (hg k (Finset.mem_insert_of_mem hk)).const_mul (c k)
    have hfun : (fun θ' ↦ ∑ k ∈ insert i s, c k * g k θ') =
        fun θ' ↦ c i * g i θ' + ∑ k ∈ s, c k * g k θ' := by
      ext θ'; exact Finset.sum_insert hi
    rw [hfun, partialDeriv_def, fderiv_fun_add h1 h2, add_apply,
      fderiv_const_mul (hg i (Finset.mem_insert_self i s)), smul_apply,
      smul_eq_mul, ← partialDeriv_def, ← partialDeriv_def, Finset.sum_insert hi,
      ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)]

private lemma differentiableAt_partialDeriv {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ 2 g θ) (b : Fin d) :
    DifferentiableAt ℝ (fun θ' ↦ partialDeriv b g θ') θ := by
  have hf : ContDiffAt ℝ 1 (fderiv ℝ g) θ := hg.fderiv_right (by decide)
  have hev : (fun θ' ↦ partialDeriv b g θ') =
      fun θ' ↦ fderiv ℝ g θ' (EuclideanSpace.single b 1) := by
    ext θ'; exact partialDeriv_def b g θ'
  rw [hev]
  exact (hf.differentiableAt (by decide)).clm_apply (differentiableAt_const _)

private lemma secondPartialDeriv_sum_mul {d : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d) → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hg : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) θ) (a b : Fin d) :
    secondPartialDeriv a b (fun θ' ↦ ∑ i ∈ s, c i * g i θ') θ =
      ∑ i ∈ s, c i * secondPartialDeriv a b (g i) θ := by
  rw [secondPartialDeriv_def]
  have hcongr : (fun θ' ↦ partialDeriv b (fun θ'' ↦ ∑ i ∈ s, c i * g i θ'') θ') =ᶠ[𝓝 θ]
      fun θ' ↦ ∑ i ∈ s, c i * partialDeriv b (g i) θ' := by
    have hall : ∀ᶠ θ' in 𝓝 θ, ∀ i ∈ s, DifferentiableAt ℝ (g i) θ' :=
      eventually_all_finset s |>.mpr fun i hi ↦
        ((hg i hi).eventually (by decide)).mono fun _ h ↦ h.differentiableAt (by decide)
    filter_upwards [hall] with θ' hθ'
    exact partialDeriv_sum_mul s c g θ' hθ' b
  rw [partialDeriv_def, hcongr.fderiv_eq, ← partialDeriv_def,
    partialDeriv_sum_mul s c (fun i θ' ↦ partialDeriv b (g i) θ') θ
      (fun i hi ↦ differentiableAt_partialDeriv (hg i hi) b) a]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [secondPartialDeriv_def]

/-- **Hessian weak law of large numbers (Eqs. 3.51–3.52)**: under `MultiQuantizerRegularity`, as
$N_{m,j} \to \infty$ and $N_{m,j} / N_m \to \omega_j$, each entry $(a, b)$ of the normalized
multi-quantizer log-likelihood Hessian $\frac{1}{N_m} \frac{\partial^2 l(\theta^*)}{\partial
\theta_a \partial \theta_b}$ converges in probability to $-(S_\omega^2)_{a,b}$. -/
theorem avgMultiHessian_tendstoInProbability {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : MultiQuantizerRegularity Θ f ω θ₀)
    {N : ℕ → Fin J → ℕ} (hN_atTop : ∀ j, Tendsto (fun m ↦ N m j) atTop atTop)
    (hN_prop : ∀ j, Tendsto (fun m ↦ (N m j : ℝ) / ((∑ j', N m j' : ℕ) : ℝ)) atTop (𝓝 (ω j)))
    (U : ∀ m (j : Fin J), Ω m → Fin (N m j) → 𝒮)
    (hU_meas : ∀ m j n u, MeasurableSet {ω' : Ω m | U m j ω' n = u})
    (hU_law : ∀ m j n u, (P m) {ω' : Ω m | U m j ω' n = u} = ENNReal.ofReal (f j θ₀ u))
    (hU_indep : ∀ m (j : Fin J), iIndepFun (fun n (ω' : Ω m) ↦ U m j ω' n) (P m))
    (a b : Fin d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real {ω' : Ω m |
      ε ≤ |secondPartialDeriv a b (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ -
        (-weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) θ₀) a b)|})
      atTop (𝓝 0) := by
  classical
  let N_tot : ℕ → ℕ := fun m ↦ ∑ j : Fin J, N m j
  let S_ω : Matrix (Fin d) (Fin d) ℝ :=
    weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) θ₀)
  let H_det : Fin J → 𝒮 → ℝ := fun j u ↦
    secondPartialDeriv a b (fun θ ↦ Real.log (f j θ u)) θ₀
  have htarget : -S_ω a b =
      ∑ j : Fin J, ω j * ∑ u : 𝒮, f j θ₀ u * H_det j u := by
    dsimp [S_ω]
    rw [weightedFisherMatrix_def, Matrix.sum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, ← mul_neg,
      ← hreg.sum_mul_secondPartialDeriv_log_eq_neg j a b]
  have hhess_eq : ∀ m (ω' : Ω m),
      secondPartialDeriv a b (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ =
        ∑ j : Fin J, ((N m j : ℝ) / (N_tot m : ℝ)) *
          ∑ u : 𝒮, ((cellCount (U m j ω') u : ℝ) / (N m j : ℝ)) * H_det j u := by
    intro m ω'
    have hfun : avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω') =
        fun θ ↦ ∑ p : Fin J × 𝒮,
          (((N_tot m : ℝ))⁻¹ * (cellCount (U m p.1 ω') p.2 : ℝ)) * Real.log (f p.1 θ p.2) := by
      ext θ
      rw [avgMultiLogLikelihood_eq_sum_cellCount, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [N_tot]; ring
    rw [hfun, secondPartialDeriv_sum_mul Finset.univ _ _ θ₀ (fun p _ ↦
      (hreg.contDiffAt_log (interior_subset hreg.mem_interior) p.1 p.2).of_le (by decide)) a b,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hNj0 : N m j = 0
    · have hcc0 : ∀ u : 𝒮, cellCount (U m j ω') u = 0 := fun u ↦ by
        have hle := Finset.single_le_sum (f := fun u' ↦ cellCount (U m j ω') u')
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
        have hNj_m : N m j = 0 := hNj0
        rw [sum_cellCount_eq] at hle
        exact Nat.eq_zero_of_le_zero (hNj_m ▸ hle)
      simp [hNj0, hcc0]
    · have hNj_pos : (0 : ℝ) < (N m j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNj0)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [H_det]
      field_simp [hNj_pos.ne']
  by_cases hJ : J = 0
  · have hemp : ∀ m, {ω' : Ω m |
        ε ≤ |secondPartialDeriv a b (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ -
          (-S_ω a b)|} = ∅ := fun m ↦
      Set.eq_empty_of_forall_notMem fun ω' hω' ↦ by
        rw [Set.mem_ofPred_eq, hhess_eq, htarget] at hω'
        have hlhs0 : ∑ j : Fin J, ((N m j : ℝ) / (N_tot m : ℝ)) *
            ∑ u : 𝒮, ((cellCount (U m j ω') u : ℝ) / (N m j : ℝ)) * H_det j u = 0 :=
          Finset.sum_eq_zero fun j _ ↦ absurd j.2 (by omega)
        have hrhs0 : ∑ j : Fin J, ω j * ∑ u : 𝒮, f j θ₀ u * H_det j u = 0 :=
          Finset.sum_eq_zero fun j _ ↦ absurd j.2 (by omega)
        rw [hlhs0, hrhs0, sub_self, abs_zero] at hω'
        linarith
    rw [show (fun m ↦ (P m).real {ω' : Ω m |
        ε ≤ |secondPartialDeriv a b (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ -
          (-S_ω a b)|}) = fun _ ↦ 0 from funext fun m ↦ by rw [hemp m, measureReal_empty]]
    exact tendsto_const_nhds
  · by_cases hS : IsEmpty 𝒮
    · have hemp : ∀ m, {ω' : Ω m |
          ε ≤ |secondPartialDeriv a b (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ -
            (-S_ω a b)|} = ∅ := fun m ↦
        Set.eq_empty_of_forall_notMem fun ω' hω' ↦ by
          rw [Set.mem_ofPred_eq, hhess_eq, htarget] at hω'
          refine not_le_of_gt hε (hω'.trans_eq ?_)
          rw [abs_eq_zero, sub_eq_zero]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_zero fun u _ ↦ hS.elim u, Finset.sum_eq_zero fun u _ ↦ hS.elim u,
            mul_zero, mul_zero]
      rw [show (fun m ↦ (P m).real {ω' : Ω m |
          ε ≤ |secondPartialDeriv a b (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ -
            (-S_ω a b)|}) = fun _ ↦ 0 from funext fun m ↦ by rw [hemp m, measureReal_empty]]
      exact tendsto_const_nhds
    · have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hJ)
      have : Nonempty 𝒮 := not_isEmpty_iff.mp hS
      let C : ℝ := ∑ j : Fin J, ∑ u : 𝒮, |H_det j u| + 1
      have hC_pos : 0 < C := by
        have hnn : 0 ≤ ∑ j : Fin J, ∑ u : 𝒮, |H_det j u| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      have hC_bdd : ∀ j : Fin J, ∀ u : 𝒮, |H_det j u| ≤ C := fun j u ↦ by
        calc |H_det j u| ≤ ∑ u' : 𝒮, |H_det j u'| :=
              Finset.single_le_sum (f := fun u' : 𝒮 ↦ |H_det j u'|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u)
          _ ≤ ∑ j' : Fin J, ∑ u' : 𝒮, |H_det j' u'| :=
              Finset.single_le_sum (f := fun j' : Fin J ↦ ∑ u' : 𝒮, |H_det j' u'|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
          _ ≤ C := le_add_of_nonneg_right zero_le_one
      let M_terms : ℕ := J * (Fintype.card 𝒮 + 1)
      have hM_pos : (0 : ℝ) < M_terms := by
        dsimp [M_terms]
        exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hJ) (Nat.succ_pos _))
      let δ : ℝ := ε / (2 * C * M_terms)
      have hδ_pos : 0 < δ := by positivity
      have h_w_ev : ∀ j : Fin J, ∀ᶠ m in atTop,
          |(N m j : ℝ) / (N_tot m : ℝ) - ω j| < δ := fun j ↦
        ((hN_prop j).sub_const (ω j)).abs.eventually (by
          rw [sub_self, abs_zero]; exact gt_mem_nhds hδ_pos)
      have h_all_w : ∀ᶠ m in atTop, ∀ j : Fin J,
          |(N m j : ℝ) / (N_tot m : ℝ) - ω j| < δ := eventually_all.mpr h_w_ev
      have h_p_tend : ∀ p : Fin J × 𝒮, Tendsto (fun m ↦ (P m).real {ω' : Ω m |
          δ ≤ |(cellCount (U m p.1 ω') p.2 : ℝ) / (N m p.1 : ℝ) - f p.1 θ₀ p.2|})
          atTop (𝓝 0) := fun p ↦
        tendsto_cellFreq_sub_pmf U hU_meas hU_law hU_indep
          (fun j u ↦ hreg.pos j θ₀ (interior_subset hreg.mem_interior) u)
          (hN_atTop p.1) p.2 hδ_pos
      have h_sum_p_tend : Tendsto (fun m ↦ ∑ p : Fin J × 𝒮, (P m).real {ω' : Ω m |
          δ ≤ |(cellCount (U m p.1 ω') p.2 : ℝ) / (N m p.1 : ℝ) - f p.1 θ₀ p.2|})
          atTop (𝓝 0) := by
        simpa only [Finset.sum_const, nsmul_zero] using
          tendsto_finsetSum Finset.univ fun p _ ↦ h_p_tend p
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_sum_p_tend
      filter_upwards [h_all_w] with m hm_w
      have hsub : {ω' : Ω m |
          ε ≤ |secondPartialDeriv a b (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ -
            (-S_ω a b)|} ⊆
          ⋃ p : Fin J × 𝒮, {ω' : Ω m |
            δ ≤ |(cellCount (U m p.1 ω') p.2 : ℝ) / (N m p.1 : ℝ) - f p.1 θ₀ p.2|} := by
        intro ω' hω'
        rw [Set.mem_iUnion]
        by_contra! hlt
        rw [Set.mem_ofPred_eq, hhess_eq, htarget] at hω'
        have hdiff : |∑ j : Fin J, ((N m j : ℝ) / (N_tot m : ℝ)) *
              ∑ u : 𝒮, ((cellCount (U m j ω') u : ℝ) / (N m j : ℝ)) * H_det j u -
            ∑ j : Fin J, ω j * ∑ u : 𝒮, f j θ₀ u * H_det j u| ≤
            C * ∑ j : Fin J, (|(N m j : ℝ) / (N_tot m : ℝ) - ω j| +
              ∑ u : 𝒮, |(cellCount (U m j ω') u : ℝ) / (N m j : ℝ) - f j θ₀ u|) := by
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hsplit : ((N m j : ℝ) / (N_tot m : ℝ)) *
                ∑ u : 𝒮, ((cellCount (U m j ω') u : ℝ) / (N m j : ℝ)) * H_det j u -
              ω j * ∑ u : 𝒮, f j θ₀ u * H_det j u =
              ((N m j : ℝ) / (N_tot m : ℝ) - ω j) *
                ∑ u : 𝒮, ((cellCount (U m j ω') u : ℝ) / (N m j : ℝ)) * H_det j u +
              ω j * ∑ u : 𝒮, ((cellCount (U m j ω') u : ℝ) / (N m j : ℝ) - f j θ₀ u) *
                H_det j u := by
            set A := ∑ u : 𝒮, ((cellCount (U m j ω') u : ℝ) / (N m j : ℝ)) * H_det j u
            set B := ∑ u : 𝒮, f j θ₀ u * H_det j u
            have hAB : A - B =
                ∑ u : 𝒮, ((cellCount (U m j ω') u : ℝ) / (N m j : ℝ) - f j θ₀ u) * H_det j u := by
              dsimp [A, B]
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [← hAB]
            ring
          have hsum_p_le1 : ∑ u : 𝒮, |(cellCount (U m j ω') u : ℝ) / (N m j : ℝ)| ≤ 1 := by
            by_cases hNj0 : N m j = 0
            · simp [hNj0]
            · have hNj_pos : (0 : ℝ) < (N m j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNj0)
              have hnn : ∀ u, 0 ≤ (cellCount (U m j ω') u : ℝ) / (N m j : ℝ) := fun u ↦
                div_nonneg (Nat.cast_nonneg _) hNj_pos.le
              simp_rw [abs_of_nonneg (hnn _), ← Finset.sum_div]
              have hcard_cc : (∑ u : 𝒮, (cellCount (U m j ω') u : ℝ)) = (N m j : ℝ) := by
                exact_mod_cast sum_cellCount_eq (U m j ω')
              rw [hcard_cc, div_self hNj_pos.ne']
          have h1 : |((N m j : ℝ) / (N_tot m : ℝ) - ω j) *
              ∑ u : 𝒮, ((cellCount (U m j ω') u : ℝ) / (N m j : ℝ)) * H_det j u| ≤
              C * |(N m j : ℝ) / (N_tot m : ℝ) - ω j| := by
            rw [abs_mul, mul_comm C]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |∑ u : 𝒮, ((cellCount (U m j ω') u : ℝ) / (N m j : ℝ)) * H_det j u|
                ≤ ∑ u : 𝒮, |((cellCount (U m j ω') u : ℝ) / (N m j : ℝ)) * H_det j u| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ u : 𝒮, |(cellCount (U m j ω') u : ℝ) / (N m j : ℝ)| * C :=
                  Finset.sum_le_sum fun u _ ↦ by
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left (hC_bdd j u) (abs_nonneg _)
              _ = C * ∑ u : 𝒮, |(cellCount (U m j ω') u : ℝ) / (N m j : ℝ)| := by
                  rw [← Finset.sum_mul, mul_comm]
              _ ≤ C * 1 := mul_le_mul_of_nonneg_left hsum_p_le1 hC_pos.le
              _ = C := mul_one C
          have hω_le1 : |ω j| ≤ 1 := by
            rw [abs_of_nonneg (hreg.ω_nonneg j)]
            exact (Finset.single_le_sum (fun j' _ ↦ hreg.ω_nonneg j')
              (Finset.mem_univ j)).trans_eq hreg.ω_sum
          have h2 : |ω j * ∑ u : 𝒮, ((cellCount (U m j ω') u : ℝ) / (N m j : ℝ) - f j θ₀ u) *
              H_det j u| ≤
              C * ∑ u : 𝒮, |(cellCount (U m j ω') u : ℝ) / (N m j : ℝ) - f j θ₀ u| := by
            rw [abs_mul]
            calc |ω j| * |∑ u : 𝒮, ((cellCount (U m j ω') u : ℝ) / (N m j : ℝ) - f j θ₀ u) *
                    H_det j u|
                ≤ 1 * |∑ u : 𝒮, ((cellCount (U m j ω') u : ℝ) / (N m j : ℝ) - f j θ₀ u) *
                    H_det j u| := mul_le_mul_of_nonneg_right hω_le1 (abs_nonneg _)
              _ = |∑ u : 𝒮, ((cellCount (U m j ω') u : ℝ) / (N m j : ℝ) - f j θ₀ u) *
                    H_det j u| := one_mul _
              _ ≤ ∑ u : 𝒮, |((cellCount (U m j ω') u : ℝ) / (N m j : ℝ) - f j θ₀ u) *
                    H_det j u| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ u : 𝒮, |(cellCount (U m j ω') u : ℝ) / (N m j : ℝ) - f j θ₀ u| * C :=
                  Finset.sum_le_sum fun u _ ↦ by
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left (hC_bdd j u) (abs_nonneg _)
              _ = C * ∑ u : 𝒮, |(cellCount (U m j ω') u : ℝ) / (N m j : ℝ) - f j θ₀ u| := by
                  rw [← Finset.sum_mul, mul_comm]
          rw [hsplit, mul_add]
          exact (abs_add_le _ _).trans (add_le_add h1 h2)
        have hsum_lt : ∑ j : Fin J, (|(N m j : ℝ) / (N_tot m : ℝ) - ω j| +
            ∑ u : 𝒮, |(cellCount (U m j ω') u : ℝ) / (N m j : ℝ) - f j θ₀ u|) ≤
            (M_terms : ℝ) * δ := by
          calc ∑ j : Fin J, (|(N m j : ℝ) / (N_tot m : ℝ) - ω j| +
                ∑ u : 𝒮, |(cellCount (U m j ω') u : ℝ) / (N m j : ℝ) - f j θ₀ u|)
              ≤ ∑ _ : Fin J, (δ + ∑ _ : 𝒮, δ) :=
                Finset.sum_le_sum fun j _ ↦ add_le_add (hm_w j).le
                  (Finset.sum_le_sum fun u _ ↦ (not_le.mp (hlt (j, u))).le)
            _ = (M_terms : ℝ) * δ := by
                dsimp [M_terms]; simp [Finset.sum_const, nsmul_eq_mul]; ring
        have hlt_ε : C * ∑ j : Fin J, (|(N m j : ℝ) / (N_tot m : ℝ) - ω j| +
            ∑ u : 𝒮, |(cellCount (U m j ω') u : ℝ) / (N m j : ℝ) - f j θ₀ u|) < ε := by
          calc C * ∑ j : Fin J, (|(N m j : ℝ) / (N_tot m : ℝ) - ω j| +
                ∑ u : 𝒮, |(cellCount (U m j ω') u : ℝ) / (N m j : ℝ) - f j θ₀ u|)
              ≤ C * ((M_terms : ℝ) * δ) := mul_le_mul_of_nonneg_left hsum_lt hC_pos.le
            _ = ε / 2 := by dsimp [δ]; field_simp [hC_pos.ne', hM_pos.ne']
            _ < ε := half_lt_self hε
        linarith
      exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

end HessianWLLN

/-! ### 2. Second-Order Score Taylor Remainder Bound under `(A6)` (Eqs. 3.47–3.48, 3.052) -/

section TaylorRemainder

private lemma hasDerivAt_comp_line {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ₀ h : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hg : DifferentiableAt ℝ g (θ₀ + t • h)) :
    HasDerivAt (fun s : ℝ ↦ g (θ₀ + s • h))
      (∑ b : Fin d, partialDeriv b g (θ₀ + t • h) * h.ofLp b) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ θ₀ + s • h) ((1 : ℝ) • h) t :=
    ((hasDerivAt_id t).smul_const h).const_add θ₀
  rw [one_smul] at hline
  have hcomp : HasDerivAt (fun s : ℝ ↦ g (θ₀ + s • h)) ((fderiv ℝ g (θ₀ + t • h)) h) t :=
    hg.hasFDerivAt.comp_hasDerivAt t hline
  have hh_decomp : h = ∑ b : Fin d, h.ofLp b • EuclideanSpace.single b 1 := by
    ext i
    simp [Pi.single_apply]
  have hfval : (fderiv ℝ g (θ₀ + t • h)) h =
      ∑ b : Fin d, partialDeriv b g (θ₀ + t • h) * h.ofLp b := by
    conv_lhs => arg 2; rw [hh_decomp]
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [map_smul, smul_eq_mul, partialDeriv_def, mul_comm]
  rwa [hfval] at hcomp

private lemma scalar_taylor_second_remainder {φ φ' φ'' : ℝ → ℝ} {K : ℝ}
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ'' t| ≤ K) :
    |φ 1 - φ 0 - φ' 0| ≤ K / 2 := by
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖φ' t - φ' 0‖ ≤ K * t := by
    intro t ht
    have hseg : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖φ'' s‖ ≤ K := fun s hs ↦
      (Real.norm_eq_abs _).trans_le (hbound s ⟨hs.1, hs.2.trans ht.2⟩)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t) ↦
        (hφ' s ⟨hs.1, hs.2.trans ht.2⟩).hasDerivWithinAt) hseg
      (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1)
    simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] using hmvt
  let ψ : ℝ → ℝ := fun s ↦ φ s - φ 0 - s * φ' 0
  let ψ' : ℝ → ℝ := fun s ↦ φ' s - φ' 0
  have hψ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s := fun s hs ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ φ 0 + x * φ' 0) (0 + 1 * φ' 0) s :=
      (hasDerivAt_const s (φ 0)).add ((hasDerivAt_id s).mul_const (φ' 0))
    have hsub := (hφ s hs).sub hlin
    convert hsub using 1
    · ext x; dsimp [ψ]; ring
    · dsimp [ψ']; ring
  have hB : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ K * x ^ 2 / 2) (K * s) s := fun s ↦ by
    have hd := ((hasDerivAt_pow 2 s).const_mul K).div_const 2
    convert hd using 1
    ring
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) ↦ (hψ s hs).continuousAt.continuousWithinAt)
    (fun (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) ↦
      (hψ s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [ψ]) hB
    (fun (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) ↦ h1 s (Set.Ico_subset_Icc_self hs))
    (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [ψ, one_mul, one_pow, mul_one, Real.norm_eq_abs] using hres

/-- **Second-order score Taylor remainder bound under `(A6)` (Eqs. 3.47–3.48, Eq. 3.052)**:
for any `θ ∈ Metric.ball θ₀ r` (`Metric.ball θ₀ r ⊆ interior Θ`), the quadratic Taylor remainder
$R_a(\theta) = \frac{\partial \bar{l}}{\partial \theta_a}(\theta) -
\frac{\partial \bar{l}}{\partial \theta_a}(\theta^*) -
\sum_{b=1}^d \frac{\partial^2 \bar{l}}{\partial \theta_a \partial \theta_b}(\theta^*)
(\theta_b - \theta^*_b)$ satisfies $|R_a(\theta)| \le C \|\theta - \theta^*\|^2$ with a uniform
constant $C$ independent of sample sizes $N_j$ and observations $U$. -/
theorem score_secondOrder_taylor_remainder_bound {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : MultiQuantizerRegularity Θ f ω θ₀)
    {r : ℝ} {M : Fin J → 𝒮 → ℝ} (hball_sub : Metric.ball θ₀ r ⊆ interior Θ)
    (hM : ∀ θ ∈ Metric.ball θ₀ r, ∀ j : Fin J, ∀ u : 𝒮, ∀ a b c : Fin d,
      |partialDeriv a (fun θ' ↦ secondPartialDeriv b c (fun θ'' ↦ Real.log (f j θ'' u)) θ') θ| ≤
        M j u) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : Fin J → ℕ) (U : ∀ j : Fin J, Fin (N j) → 𝒮)
      (θ : EuclideanSpace ℝ (Fin d)), θ ∈ Metric.ball θ₀ r → ∀ a : Fin d,
        |partialDeriv a (avgMultiLogLikelihood f N U) θ -
          partialDeriv a (avgMultiLogLikelihood f N U) θ₀ -
          ∑ b : Fin d, secondPartialDeriv a b (avgMultiLogLikelihood f N U) θ₀ *
            (θ - θ₀).ofLp b| ≤ C * ‖θ - θ₀‖ ^ 2 := by
  classical
  let M_max : ℝ := ∑ j : Fin J, ∑ u : 𝒮, |M j u| + 1
  have hM_max_pos : 0 < M_max := by
    have hnn : 0 ≤ ∑ j : Fin J, ∑ u : 𝒮, |M j u| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hM_bound : ∀ j : Fin J, ∀ u : 𝒮, |M j u| ≤ M_max := fun j u ↦ by
    calc |M j u| ≤ ∑ u' : 𝒮, |M j u'| :=
          Finset.single_le_sum (f := fun u' : 𝒮 ↦ |M j u'|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u)
      _ ≤ ∑ j' : Fin J, ∑ u' : 𝒮, |M j' u'| :=
          Finset.single_le_sum (f := fun j' : Fin J ↦ ∑ u' : 𝒮, |M j' u'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      _ ≤ M_max := le_add_of_nonneg_right zero_le_one
  refine ⟨(d : ℝ) ^ 2 * M_max / 2 + 1, by positivity, fun N U θ hθ a ↦ ?_⟩
  let h : EuclideanSpace ℝ (Fin d) := θ - θ₀
  let N_tot : ℕ := ∑ j : Fin J, N j
  have hr_pos : 0 < r := Metric.pos_of_mem_ball hθ
  have hline_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ₀ + t • h ∈ Metric.ball θ₀ r := by
    intro t ht
    have h0 : θ₀ ∈ Metric.ball θ₀ r := Metric.mem_ball_self hr_pos
    have hcomb : (1 - t) • θ₀ + t • θ = θ₀ + t • h := by
      dsimp [h]; module
    rw [← hcomb]
    exact (convex_ball θ₀ r) h0 hθ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have havg_cd : ∀ θ' ∈ Metric.ball θ₀ r,
      ContDiffAt ℝ 3 (avgMultiLogLikelihood f N U) θ' := by
    intro θ' hθ'
    have hfun : avgMultiLogLikelihood f N U =
        fun θ'' ↦ ∑ p : Fin J × 𝒮,
          (((N_tot : ℝ))⁻¹ * (cellCount (U p.1) p.2 : ℝ)) * Real.log (f p.1 θ'' p.2) := by
      ext θ''
      rw [avgMultiLogLikelihood_eq_sum_cellCount, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [N_tot]; ring
    rw [hfun]
    exact ContDiffAt.sum fun p _ ↦
      contDiffAt_const.mul (hreg.contDiffAt_log (interior_subset (hball_sub hθ')) p.1 p.2)
  let φ : ℝ → ℝ := fun t ↦ partialDeriv a (avgMultiLogLikelihood f N U) (θ₀ + t • h)
  let φ' : ℝ → ℝ := fun t ↦
    ∑ b : Fin d, secondPartialDeriv b a (avgMultiLogLikelihood f N U) (θ₀ + t • h) * h.ofLp b
  let φ'' : ℝ → ℝ := fun t ↦
    ∑ b : Fin d, ∑ c : Fin d,
      partialDeriv c (fun θ'' ↦ secondPartialDeriv b a (avgMultiLogLikelihood f N U) θ'')
        (θ₀ + t • h) * h.ofLp c * h.ofLp b
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hd := differentiableAt_partialDeriv
      ((havg_cd (θ₀ + t • h) (hline_mem t ht)).of_le (by decide)) a
    convert hasDerivAt_comp_line hd using 2
    simp [secondPartialDeriv_def]
  have hφ'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht ↦ by
    have hcd3 := havg_cd (θ₀ + t • h) (hline_mem t ht)
    have hterm : ∀ b : Fin d, HasDerivAt
        (fun s : ℝ ↦ secondPartialDeriv b a (avgMultiLogLikelihood f N U) (θ₀ + s • h) * h.ofLp b)
        ((∑ c : Fin d, partialDeriv c (fun θ'' ↦
          secondPartialDeriv b a (avgMultiLogLikelihood f N U) θ'') (θ₀ + t • h) * h.ofLp c) *
          h.ofLp b) t := fun b ↦ by
      have h2cd : ContDiffAt ℝ 2 (fun θ'' ↦ partialDeriv a (avgMultiLogLikelihood f N U) θ'')
          (θ₀ + t • h) := by
        have hf : ContDiffAt ℝ 2 (fderiv ℝ (avgMultiLogLikelihood f N U)) (θ₀ + t • h) :=
          hcd3.fderiv_right (by decide)
        have hev : (fun θ'' ↦ partialDeriv a (avgMultiLogLikelihood f N U) θ'') =
            fun θ'' ↦ fderiv ℝ (avgMultiLogLikelihood f N U) θ'' (EuclideanSpace.single a 1) := by
          ext θ''; exact partialDeriv_def a _ θ''
        rw [hev]
        exact hf.clm_apply contDiffAt_const
      have hd2 : DifferentiableAt ℝ
          (fun θ'' ↦ secondPartialDeriv b a (avgMultiLogLikelihood f N U) θ'') (θ₀ + t • h) := by
        rw [show (fun θ'' ↦ secondPartialDeriv b a (avgMultiLogLikelihood f N U) θ'') =
            fun θ'' ↦ partialDeriv b (fun θ''' ↦ partialDeriv a (avgMultiLogLikelihood f N U) θ''')
              θ'' from by ext θ''; exact secondPartialDeriv_def b a _ θ'']
        exact differentiableAt_partialDeriv h2cd b
      exact (hasDerivAt_comp_line hd2).mul_const (h.ofLp b)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun b (_ : b ∈ Finset.univ) ↦ hterm b
    convert hsum using 1
    dsimp [φ'']
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul]
  have h3_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ b c : Fin d,
      |partialDeriv c (fun θ'' ↦ secondPartialDeriv b a (avgMultiLogLikelihood f N U) θ'')
        (θ₀ + t • h)| ≤ M_max := by
    intro t ht b c
    let θ' := θ₀ + t • h
    have hθ' : θ' ∈ Metric.ball θ₀ r := hline_mem t ht
    have hfun : avgMultiLogLikelihood f N U =
        fun θ'' ↦ ∑ p : Fin J × 𝒮,
          (((N_tot : ℝ))⁻¹ * (cellCount (U p.1) p.2 : ℝ)) * Real.log (f p.1 θ'' p.2) := by
      ext θ''
      rw [avgMultiLogLikelihood_eq_sum_cellCount, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [N_tot]; ring
    have hcongr2 : (fun θ'' ↦ secondPartialDeriv b a (avgMultiLogLikelihood f N U) θ'') =ᶠ[𝓝 θ']
        fun θ'' ↦ ∑ p : Fin J × 𝒮, (((N_tot : ℝ))⁻¹ * (cellCount (U p.1) p.2 : ℝ)) *
          secondPartialDeriv b a (fun θ''' ↦ Real.log (f p.1 θ''' p.2)) θ'' := by
      have hall : ∀ᶠ θ'' in 𝓝 θ', ∀ p ∈ (Finset.univ : Finset (Fin J × 𝒮)),
          ContDiffAt ℝ 2 (fun θ''' ↦ Real.log (f p.1 θ''' p.2)) θ'' :=
        (eventually_all_finset (Finset.univ : Finset (Fin J × 𝒮))).mpr fun p _ ↦
          (((hreg.contDiffAt_log (interior_subset (hball_sub hθ')) p.1 p.2).of_le
            (by decide)).eventually (by decide))
      filter_upwards [hall] with θ'' hθ''
      rw [hfun]
      exact secondPartialDeriv_sum_mul Finset.univ _ _ θ'' hθ'' b a
    have hd_each : ∀ p : Fin J × 𝒮, DifferentiableAt ℝ
        (fun θ'' ↦ secondPartialDeriv b a (fun θ''' ↦ Real.log (f p.1 θ''' p.2)) θ'') θ' := by
      intro p
      have hcd3 : ContDiffAt ℝ 3 (fun θ''' ↦ Real.log (f p.1 θ''' p.2)) θ' :=
        hreg.contDiffAt_log (interior_subset (hball_sub hθ')) p.1 p.2
      have hcd2 : ContDiffAt ℝ 2
          (fun θ'' ↦ partialDeriv a (fun θ''' ↦ Real.log (f p.1 θ''' p.2)) θ'') θ' := by
        have hf : ContDiffAt ℝ 2 (fderiv ℝ (fun θ''' ↦ Real.log (f p.1 θ''' p.2))) θ' :=
          hcd3.fderiv_right (by decide)
        have hev : (fun θ'' ↦ partialDeriv a (fun θ''' ↦ Real.log (f p.1 θ''' p.2)) θ'') =
            fun θ'' ↦ fderiv ℝ (fun θ''' ↦ Real.log (f p.1 θ''' p.2)) θ''
              (EuclideanSpace.single a 1) := by
          ext θ''; exact partialDeriv_def a _ θ''
        rw [hev]
        exact hf.clm_apply contDiffAt_const
      rw [show (fun θ'' ↦ secondPartialDeriv b a (fun θ''' ↦ Real.log (f p.1 θ''' p.2)) θ'') =
          fun θ'' ↦ partialDeriv b
            (fun θ''' ↦ partialDeriv a (fun θ'''' ↦ Real.log (f p.1 θ'''' p.2)) θ''') θ'' from by
        ext θ''; exact secondPartialDeriv_def b a _ θ'']
      exact differentiableAt_partialDeriv hcd2 b
    rw [partialDeriv_def, hcongr2.fderiv_eq, ← partialDeriv_def,
      partialDeriv_sum_mul Finset.univ _ _ θ' (fun p _ ↦ hd_each p) c]
    by_cases hN0 : N_tot = 0
    · have hNj0 : ∀ j : Fin J, N j = 0 := fun j ↦
        Nat.eq_zero_of_le_zero (hN0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j))
      have hcc0 : ∀ p : Fin J × 𝒮, cellCount (U p.1) p.2 = 0 := fun p ↦ by
        have hle := Finset.single_le_sum (f := fun u' ↦ cellCount (U p.1) u')
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.2)
        have hNj_p : N p.1 = 0 := hNj0 p.1
        rw [sum_cellCount_eq] at hle
        exact Nat.eq_zero_of_le_zero (hNj_p ▸ hle)
      simp [hcc0, hM_max_pos.le]
    · have hN_pos : (0 : ℝ) < (N_tot : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hsum_w : ∑ p : Fin J × 𝒮, |((N_tot : ℝ))⁻¹ * (cellCount (U p.1) p.2 : ℝ)| = 1 := by
        have hnn : ∀ p : Fin J × 𝒮, 0 ≤ ((N_tot : ℝ))⁻¹ * (cellCount (U p.1) p.2 : ℝ) := fun p ↦
          mul_nonneg (inv_nonneg.mpr hN_pos.le) (Nat.cast_nonneg _)
        have habs : ∀ p : Fin J × 𝒮, |((N_tot : ℝ))⁻¹ * (cellCount (U p.1) p.2 : ℝ)| =
            ((N_tot : ℝ))⁻¹ * (cellCount (U p.1) p.2 : ℝ) := fun p ↦ abs_of_nonneg (hnn p)
        simp_rw [habs]
        rw [Fintype.sum_prod_type]
        dsimp only
        simp_rw [← Finset.mul_sum]
        have hcc_sum : (∑ j : Fin J, ∑ u : 𝒮, (cellCount (U j) u : ℝ)) = (N_tot : ℝ) := by
          have h1 : ∀ j : Fin J, (∑ u : 𝒮, (cellCount (U j) u : ℝ)) = (N j : ℝ) := fun j ↦ by
            exact_mod_cast sum_cellCount_eq (U j)
          calc (∑ j : Fin J, ∑ u : 𝒮, (cellCount (U j) u : ℝ))
              = ∑ j : Fin J, (N j : ℝ) := Finset.sum_congr rfl fun j _ ↦ h1 j
            _ = (N_tot : ℝ) := by dsimp [N_tot]; rw [Nat.cast_sum]
        rw [hcc_sum, inv_mul_cancel₀ hN_pos.ne']
      calc |∑ p : Fin J × 𝒮, (((N_tot : ℝ))⁻¹ * (cellCount (U p.1) p.2 : ℝ)) *
              partialDeriv c (fun θ'' ↦ secondPartialDeriv b a
                (fun θ''' ↦ Real.log (f p.1 θ''' p.2)) θ'') θ'|
          ≤ ∑ p : Fin J × 𝒮, |(((N_tot : ℝ))⁻¹ * (cellCount (U p.1) p.2 : ℝ)) *
              partialDeriv c (fun θ'' ↦ secondPartialDeriv b a
                (fun θ''' ↦ Real.log (f p.1 θ''' p.2)) θ'') θ'| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p : Fin J × 𝒮, |((N_tot : ℝ))⁻¹ * (cellCount (U p.1) p.2 : ℝ)| * M_max :=
            Finset.sum_le_sum fun p _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                ((hM θ' hθ' p.1 p.2 c b a).trans
                  ((le_abs_self (M p.1 p.2)).trans (hM_bound p.1 p.2))) (abs_nonneg _)
        _ = M_max * ∑ p : Fin J × 𝒮, |((N_tot : ℝ))⁻¹ * (cellCount (U p.1) p.2 : ℝ)| := by
            rw [← Finset.sum_mul, mul_comm]
        _ = M_max := by rw [hsum_w, mul_one]
  have hφ''_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ'' t| ≤ (d : ℝ) ^ 2 * M_max * ‖h‖ ^ 2 := by
    intro t ht
    have hcoord : ∀ b : Fin d, |h.ofLp b| ≤ ‖h‖ := fun b ↦
      (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le h b)
    calc |φ'' t|
        ≤ ∑ b : Fin d, ∑ c : Fin d,
            |partialDeriv c (fun θ'' ↦ secondPartialDeriv b a (avgMultiLogLikelihood f N U) θ'')
              (θ₀ + t • h) * h.ofLp c * h.ofLp b| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _b : Fin d, ∑ _c : Fin d, (M_max * ‖h‖ * ‖h‖) := by
          refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
          rw [abs_mul, abs_mul]
          refine mul_le_mul (mul_le_mul (h3_bound t ht b c) (hcoord c) (abs_nonneg _)
            hM_max_pos.le) (hcoord b) (abs_nonneg _) (by positivity)
      _ = (d : ℝ) ^ 2 * M_max * ‖h‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have htay := scalar_taylor_second_remainder hφ_deriv hφ'_deriv hφ''_bound
  have hφ1 : φ 1 = partialDeriv a (avgMultiLogLikelihood f N U) θ := by
    dsimp [φ, h]; rw [one_smul, add_sub_cancel]
  have hφ0 : φ 0 = partialDeriv a (avgMultiLogLikelihood f N U) θ₀ := by
    dsimp [φ]; rw [zero_smul, add_zero]
  have hφ'0 : φ' 0 =
      ∑ b : Fin d, secondPartialDeriv a b (avgMultiLogLikelihood f N U) θ₀ * h.ofLp b := by
    dsimp [φ']; rw [zero_smul, add_zero]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    have hcd2 : ContDiffAt ℝ 2 (avgMultiLogLikelihood f N U) θ₀ :=
      (havg_cd θ₀ (Metric.mem_ball_self hr_pos)).of_le (by decide)
    rw [secondPartialDeriv_def, secondPartialDeriv_def, partialDeriv_def, partialDeriv_def]
    have hsym := ContDiffAt.isSymmSndFDerivAt hcd2 (by simp)
    have hf_diff : DifferentiableAt ℝ (fderiv ℝ (avgMultiLogLikelihood f N U)) θ₀ :=
      (hcd2.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
    have hev_b : (fun θ' ↦ partialDeriv b (avgMultiLogLikelihood f N U) θ') =
        fun θ' ↦ fderiv ℝ (avgMultiLogLikelihood f N U) θ' (EuclideanSpace.single b 1) := by
      ext θ'; exact partialDeriv_def b _ θ'
    have hev_a : (fun θ' ↦ partialDeriv a (avgMultiLogLikelihood f N U) θ') =
        fun θ' ↦ fderiv ℝ (avgMultiLogLikelihood f N U) θ' (EuclideanSpace.single a 1) := by
      ext θ'; exact partialDeriv_def a _ θ'
    rw [hev_b, hev_a, fderiv_clm_apply hf_diff (differentiableAt_const _),
      fderiv_clm_apply hf_diff (differentiableAt_const _)]
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
    exact hsym.eq (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)
  rw [hφ1, hφ0, hφ'0] at htay
  refine htay.trans ?_
  have hnn_sq : 0 ≤ ‖h‖ ^ 2 := sq_nonneg _
  nlinarith

end TaylorRemainder

end Papers.arxiv_1208_4161

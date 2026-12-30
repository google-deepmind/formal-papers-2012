/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ConcreteMajorArcs
public import Papers.arxiv_1205_4416.DirichletFareyCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Three-Regime Minor-Arc $L^2$ Decomposition for `bilinearExpSumMain`

Bridges `DirichletFareyCover.intervalIntegral_le_three_regime_farey_sum` and the Section 7–9
minor-arc dispersion bounds to `BilinearCircleMethodMain.mainTheorem_of_bilinear_scaling`:
- `bilinearExpSumMain_minorArc_L2_le_three_regime`: splits
  $\int_0^1 \|(1 - \mathcal{T}_{Q_0, N, K_0}(\theta))
    \widehat{R}_{\mathrm{main}}(\theta)\|^2 d\theta$
  into the exact three Dirichlet–Farey regimes (`1 ≤ q < Q₀`, `Q₀ ≤ q < X`, and `X ≤ q ≤ M`),
  eliminating `‖1 - fareySpike‖ ≤ 1` on the medium and high regimes,
- `bilinearExpSumMain_norm_sq_le_cauchy`: Cauchy–Schwarz reduction from `bilinearExpSumMain` to
  the individual Möbius slices `bilinearExpSumSlice v₀ Ω X d`,
- `bilinearExpSumMain_regime_integral_le_slices`: lifts the Cauchy–Schwarz reduction to any
  Dirichlet–Farey denominator regime `Q : Finset ℕ`, and
- `bilinearExpSumMain_minorArc_L2_of_three_regimes`: combines power-saving bounds on the three
  regimes into the exact `hminor_l2` bound required by `mainTheorem_of_bilinear_scaling`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory ArithmeticFunction

/-! ### 1. Exact Three-Regime Dirichlet–Farey Minor-Arc $L^2$ Bound for `bilinearExpSumMain` -/

/-- **Concrete Three-Regime Minor-Arc $L^2$ Bound for `bilinearExpSumMain`**:
for `2 ≤ Q₀ ≤ X ≤ M`, `0 < N`, `0 < K₀`, `2 * K₀ * Q₀ ^ 2 ≤ N`, and `1 / M + K₀ / N ≤ 1 / Q₀`,
bounds `∫_0^1 ‖(1 - fareySpike Q₀ N K₀ θ) * bilinearExpSumMain v₀ Ω X U θ‖^2 dθ` by the sum of
the three Dirichlet–Farey minor-arc regimes (`1 ≤ q < Q₀`, `Q₀ ≤ q < X`, and `X ≤ q ≤ M`), with
`‖1 - fareySpike‖ ≤ 1` eliminated on the medium and high regimes `q ≥ Q₀`. -/
theorem bilinearExpSumMain_minorArc_L2_le_three_regime
    (v₀ : Fin 4 → ℤ) (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (U : ℕ)
    {Q₀ X M : ℕ} {N K₀ : ℝ}
    (hQ₀ : 2 ≤ Q₀) (hQ₀X : Q₀ ≤ X) (hXM : X ≤ M)
    (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N)
    (hsep : 1 / (M : ℝ) + K₀ / N ≤ 1 / (Q₀ : ℝ)) :
    let T := fareySpike Q₀ N K₀
    let Rhat := bilinearExpSumMain v₀ Ω X U
    ∫ θ in (0 : ℝ)..1, ‖(1 - T θ) * Rhat θ‖ ^ 2 ≤
      (∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            ‖1 - T ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 * ‖Rhat ((r : ℝ) / (q : ℝ) + β)‖ ^ 2) +
      (∑ q ∈ Finset.Ico Q₀ X,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            ‖Rhat ((r : ℝ) / (q : ℝ) + β)‖ ^ 2) +
      (∑ q ∈ Finset.Icc X M,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            ‖Rhat ((r : ℝ) / (q : ℝ) + β)‖ ^ 2) := by
  intro T Rhat
  have hM2 : 2 ≤ M := hQ₀.trans (hQ₀X.trans hXM)
  have hT_cont : Continuous T := fareySpike_continuous Q₀ N K₀
  have hR_cont : Continuous Rhat := continuous_bilinearExpSumMain v₀ Ω X U
  have hF_eq : (fun θ : ℝ ↦ ‖(1 - T θ) * Rhat θ‖ ^ 2) =
      fun θ : ℝ ↦ ‖1 - T θ‖ ^ 2 * ‖Rhat θ‖ ^ 2 := by
    ext θ; rw [norm_mul, mul_pow]
  rw [hF_eq]
  set F : ℝ → ℝ := fun θ ↦ ‖1 - T θ‖ ^ 2 * ‖Rhat θ‖ ^ 2
  have hF_cont : Continuous F :=
    (((continuous_const.sub hT_cont).norm).pow 2).mul ((hR_cont.norm).pow 2)
  have hF_nn : ∀ x, 0 ≤ F x := fun x ↦ by positivity
  have hwrap : ∀ β ∈ Set.Icc (-(1 / (M : ℝ))) 0, F (β + 1) = F β := by
    intro β hβ
    dsimp only [F, T, Rhat]
    rw [fareySpike_wrap_eq hQ₀ hN hK₀ hM2 hsep hβ, bilinearExpSumMain_periodic]
  have hsplit := intervalIntegral_le_three_regime_farey_sum (by omega : 1 ≤ Q₀) hQ₀X hXM hM2
    F hF_cont hF_nn hwrap
  have hdrop : ∀ q : ℕ, 1 ≤ q → ∀ r : ℕ,
      ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
        F ((r : ℝ) / (q : ℝ) + β) ≤
      ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
        ‖Rhat ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 := by
    intro q hq r
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlo_le_hi : -(1 / ((q : ℝ) * (M : ℝ))) ≤ 1 / ((q : ℝ) * (M : ℝ)) := by
      have : (0 : ℝ) < 1 / ((q : ℝ) * (M : ℝ)) := by positivity
      linarith
    refine intervalIntegral.integral_mono_on hlo_le_hi ?_ ?_ ?_
    · exact (hF_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    · exact (((hR_cont.norm).pow 2).comp
        (continuous_const.add continuous_id)).intervalIntegrable _ _
    · intro β _
      have h1 : ‖1 - T ((r : ℝ) / (q : ℝ) + β)‖ ≤ 1 :=
        one_sub_fareySpike_norm_le_one hQ₀ hN hK₀ hdisj
      have hsq : ‖1 - T ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤ 1 := by
        have hnn : 0 ≤ ‖1 - T ((r : ℝ) / (q : ℝ) + β)‖ := norm_nonneg _
        nlinarith
      calc ‖1 - T ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 * ‖Rhat ((r : ℝ) / (q : ℝ) + β)‖ ^ 2
          ≤ 1 * ‖Rhat ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = ‖Rhat ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 := one_mul _
  refine hsplit.trans ?_
  have hmid :
      (∑ q ∈ Finset.Ico Q₀ X,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            F ((r : ℝ) / (q : ℝ) + β)) ≤
      ∑ q ∈ Finset.Ico Q₀ X,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            ‖Rhat ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 :=
    Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun r _ ↦
      hdrop q (by have := (Finset.mem_Ico.mp hq).1; omega) r
  have hhi :
      (∑ q ∈ Finset.Icc X M,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            F ((r : ℝ) / (q : ℝ) + β)) ≤
      ∑ q ∈ Finset.Icc X M,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            ‖Rhat ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 :=
    Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun r _ ↦
      hdrop q (by have := (Finset.mem_Icc.mp hq).1; omega) r
  linarith

/-! ### 2. Cauchy–Schwarz Reduction from `bilinearExpSumMain` to Individual Möbius Slices -/

/-- Pointwise Cauchy–Schwarz bound reducing `‖bilinearExpSumMain v₀ Ω X U θ‖^2` to the sum of
squares of the individual Möbius slices `bilinearExpSumSlice v₀ Ω X d θ`:
$$\bigl\|\widehat{R}_{\mathrm{main}}(\theta)\bigr\|^2
  \le U \sum_{d = 1}^{U} \bigl\|\widehat{R}_{\mathrm{slice}, d}(\theta)\bigr\|^2.$$ -/
theorem bilinearExpSumMain_norm_sq_le_cauchy (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X U : ℕ) (θ : ℝ) :
    ‖bilinearExpSumMain v₀ Ω X U θ‖ ^ 2 ≤
      (U : ℝ) * ∑ d ∈ Finset.Icc 1 U, ‖bilinearExpSumSlice v₀ Ω X d θ‖ ^ 2 := by
  unfold bilinearExpSumMain
  have htri : ‖∑ d ∈ Finset.Icc 1 U, ((moebius d : ℤ) : ℂ) * bilinearExpSumSlice v₀ Ω X d θ‖ ≤
      ∑ d ∈ Finset.Icc 1 U, ‖bilinearExpSumSlice v₀ Ω X d θ‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
    rw [norm_mul]
    have hmu : ‖((moebius d : ℤ) : ℂ)‖ ≤ 1 := by
      by_cases hsq : Squarefree d
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
        simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp
    calc ‖((moebius d : ℤ) : ℂ)‖ * ‖bilinearExpSumSlice v₀ Ω X d θ‖
        ≤ 1 * ‖bilinearExpSumSlice v₀ Ω X d θ‖ :=
          mul_le_mul_of_nonneg_right hmu (norm_nonneg _)
      _ = ‖bilinearExpSumSlice v₀ Ω X d θ‖ := one_mul _
  have hsq_le :
      ‖∑ d ∈ Finset.Icc 1 U, ((moebius d : ℤ) : ℂ) * bilinearExpSumSlice v₀ Ω X d θ‖ ^ 2 ≤
      (∑ d ∈ Finset.Icc 1 U, ‖bilinearExpSumSlice v₀ Ω X d θ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 U)
    (fun _ ↦ (1 : ℝ)) (fun d ↦ ‖bilinearExpSumSlice v₀ Ω X d θ‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc] at hcs
  have hcard : (((U + 1 - 1 : ℕ) : ℝ)) = (U : ℝ) := by simp
  rw [hcard] at hcs
  exact hsq_le.trans hcs

private lemma continuous_finset_sum_r {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_r {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hk ih =>
    have heq : (fun x ↦ ∑ i ∈ insert k s, f i x) = fun x ↦ f k x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hk
    rw [heq, intervalIntegral.integral_add
      ((hf k (Finset.mem_insert_self k s)).intervalIntegrable a b)
      ((continuous_finset_sum_r s f fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi)).intervalIntegrable a b),
      Finset.sum_insert hk, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Lifts `bilinearExpSumMain_norm_sq_le_cauchy` to any Dirichlet–Farey denominator regime
`Q : Finset ℕ` (`∀ q ∈ Q, 1 ≤ q`, `1 ≤ M`):
$$\sum_{q \in Q} \sum_{(r, q) = 1} \int_{-1/(q M)}^{1/(q M)}
    \bigl\|\widehat{R}_{\mathrm{main}}\!\left(\tfrac{r}{q} + \beta\right)\bigr\|^2 d\beta
  \le U \sum_{d = 1}^{U} \sum_{q \in Q} \sum_{(r, q) = 1} \int_{-1/(q M)}^{1/(q M)}
    \bigl\|\widehat{R}_{\mathrm{slice}, d}\!\left(\tfrac{r}{q} + \beta\right)\bigr\|^2 d\beta.$$ -/
theorem bilinearExpSumMain_regime_integral_le_slices (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X U M : ℕ) (hM : 1 ≤ M)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 ≤ q) :
    ∑ q ∈ Q,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
          ‖bilinearExpSumMain v₀ Ω X U ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
    (U : ℝ) * ∑ d ∈ Finset.Icc 1 U,
      ∑ q ∈ Q,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            ‖bilinearExpSumSlice v₀ Ω X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 := by
  have hR_cont := continuous_bilinearExpSumMain v₀ Ω X U
  have hS_cont : ∀ d : ℕ, Continuous (bilinearExpSumSlice v₀ Ω X d) :=
    fun d ↦ continuous_bilinearExpSumSlice v₀ Ω X d
  -- Pointwise integral comparison for each (q, r)
  have hpt : ∀ q ∈ Q, ∀ r : ℕ,
      ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
        ‖bilinearExpSumMain v₀ Ω X U ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
      (U : ℝ) * ∑ d ∈ Finset.Icc 1 U,
        ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
          ‖bilinearExpSumSlice v₀ Ω X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 := by
    intro q hq r
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (hQ q hq)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hlo_le_hi : -(1 / ((q : ℝ) * (M : ℝ))) ≤ 1 / ((q : ℝ) * (M : ℝ)) := by
      have : (0 : ℝ) < 1 / ((q : ℝ) * (M : ℝ)) := by positivity
      linarith
    have hint_lhs : IntervalIntegrable
        (fun β : ℝ ↦ ‖bilinearExpSumMain v₀ Ω X U ((r : ℝ) / (q : ℝ) + β)‖ ^ 2)
        volume (-(1 / ((q : ℝ) * (M : ℝ)))) (1 / ((q : ℝ) * (M : ℝ))) :=
      (((hR_cont.norm).pow 2).comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    have hcont_slice : ∀ d ∈ Finset.Icc 1 U, Continuous
        (fun β : ℝ ↦ ‖bilinearExpSumSlice v₀ Ω X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2) := fun d _ ↦
      (((hS_cont d).norm).pow 2).comp (continuous_const.add continuous_id)
    have hint_rhs : IntervalIntegrable
        (fun β : ℝ ↦ (U : ℝ) * ∑ d ∈ Finset.Icc 1 U,
          ‖bilinearExpSumSlice v₀ Ω X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2)
        volume (-(1 / ((q : ℝ) * (M : ℝ)))) (1 / ((q : ℝ) * (M : ℝ))) :=
      (continuous_const.mul (continuous_finset_sum_r _ _ hcont_slice)).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on hlo_le_hi hint_lhs hint_rhs
      (fun β _ ↦ bilinearExpSumMain_norm_sq_le_cauchy v₀ Ω X U ((r : ℝ) / (q : ℝ) + β))
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact integral_finset_sum_r _ _ _ _ hcont_slice
  calc ∑ q ∈ Q,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            ‖bilinearExpSumMain v₀ Ω X U ((r : ℝ) / (q : ℝ) + β)‖ ^ 2
      ≤ ∑ q ∈ Q,
          ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            (U : ℝ) * ∑ d ∈ Finset.Icc 1 U,
              ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
                ‖bilinearExpSumSlice v₀ Ω X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 :=
        Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun r _ ↦ hpt q hq r
    _ = (U : ℝ) * ∑ d ∈ Finset.Icc 1 U,
          ∑ q ∈ Q,
            ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
              ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
                ‖bilinearExpSumSlice v₀ Ω X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 := by
        simp_rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_comm]

/-! ### 3. Three-Regime Minor-Arc $L^2$ Power-Saving Assembly -/

/-- **Three-Regime Minor-Arc $L^2$ Power-Saving Assembly**:
combines power-saving bounds on the low (`1 ≤ q < Q₀`), medium (`Q₀ ≤ q < X`), and high
(`X ≤ q ≤ M`) Dirichlet–Farey minor-arc regimes into the single `hminor_l2` bound required by
`BilinearCircleMethodMain.mainTheorem_of_bilinear_scaling`. -/
theorem bilinearExpSumMain_minorArc_L2_of_three_regimes
    (v₀ : Fin 4 → ℤ) (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (U : ℕ)
    {Q₀ X M : ℕ} {N K₀ T δ C_lo C_mid C_hi η_lo η_mid η_hi : ℝ}
    (hQ₀ : 2 ≤ Q₀) (hQ₀X : Q₀ ≤ X) (hXM : X ≤ M)
    (hN1 : 1 ≤ N) (hK₀ : 0 < K₀) (hT : 0 < T)
    (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N)
    (hsep : 1 / (M : ℝ) + K₀ / N ≤ 1 / (Q₀ : ℝ))
    (hC_lo : 0 ≤ C_lo) (hC_mid : 0 ≤ C_mid) (hC_hi : 0 ≤ C_hi)
    (hlo :
      ∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            ‖1 - fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 *
              ‖bilinearExpSumMain v₀ Ω X U ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
        C_lo * N * T ^ (2 * δ - 2) * N ^ (-η_lo))
    (hmid :
      ∑ q ∈ Finset.Ico Q₀ X,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            ‖bilinearExpSumMain v₀ Ω X U ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
        C_mid * N * T ^ (2 * δ - 2) * N ^ (-η_mid))
    (hhi :
      ∑ q ∈ Finset.Icc X M,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            ‖bilinearExpSumMain v₀ Ω X U ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
        C_hi * N * T ^ (2 * δ - 2) * N ^ (-η_hi)) :
    let η_min : ℝ := min η_lo (min η_mid η_hi)
    ∫ θ in (0 : ℝ)..1,
        ‖(1 - fareySpike Q₀ N K₀ θ) * bilinearExpSumMain v₀ Ω X U θ‖ ^ 2 ≤
      (C_lo + C_mid + C_hi) * N * T ^ (2 * δ - 2) * N ^ (-η_min) := by
  intro η_min
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hbase := bilinearExpSumMain_minorArc_L2_le_three_regime v₀ Ω U hQ₀ hQ₀X hXM hN hK₀
    hdisj hsep
  have hpow_lo : N ^ (-η_lo) ≤ N ^ (-η_min) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg (min_le_left _ _))
  have hpow_mid : N ^ (-η_mid) ≤ N ^ (-η_min) :=
    Real.rpow_le_rpow_of_exponent_le hN1
      (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _)))
  have hpow_hi : N ^ (-η_hi) ≤ N ^ (-η_min) :=
    Real.rpow_le_rpow_of_exponent_le hN1
      (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _)))
  have hT_nn : 0 ≤ T ^ (2 * δ - 2) := (Real.rpow_pos_of_pos hT _).le
  have h1 : C_lo * N * T ^ (2 * δ - 2) * N ^ (-η_lo) ≤
      C_lo * N * T ^ (2 * δ - 2) * N ^ (-η_min) :=
    mul_le_mul_of_nonneg_left hpow_lo (by positivity)
  have h2 : C_mid * N * T ^ (2 * δ - 2) * N ^ (-η_mid) ≤
      C_mid * N * T ^ (2 * δ - 2) * N ^ (-η_min) :=
    mul_le_mul_of_nonneg_left hpow_mid (by positivity)
  have h3 : C_hi * N * T ^ (2 * δ - 2) * N ^ (-η_hi) ≤
      C_hi * N * T ^ (2 * δ - 2) * N ^ (-η_min) :=
    mul_le_mul_of_nonneg_left hpow_hi (by positivity)
  linarith

end Papers.arxiv_1205_4416

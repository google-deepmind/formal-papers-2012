module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, Artur Sahakian, "On the
   convergence of multiple Fourier series of functions of bounded partial generalized
   variation", arXiv:1210.4440v1, https://arxiv.org/abs/1210.4440v1. Original paper copyright (c)
   2012 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MultipleFourier.LambdaConvergence
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_1210_4440.CounterexampleConvergence
public import Papers.arxiv_1210_4440.CounterexampleSequence
public import Papers.arxiv_1210_4440.CounterexampleSubset
public import Papers.arxiv_1210_4440.Defs
public import Papers.arxiv_1210_4440.FourierDivergence
public import Papers.arxiv_1210_4440.MuVariationBridge

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counterexample Disproofs of the Unmonotone Multidimensional Divergence Claims

This module proves, strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), that the literal multidimensional divergence theorem and its harmonic-variation
non-inclusion corollary in U. Goginava and A. Sahakian, *"On the convergence of multiple Fourier
series of functions of bounded partial generalized variation"* (`arXiv:1210.4440v1`), fail in
dimension $d = 2$ without an additional monotonicity hypothesis on $\lambda_n / n$:

* `nonvacuity_theorem_3_b_literal`: the hypotheses are jointly satisfied at $d = 2$,
  $\Lambda = \text{counterexampleLambda}$, $\delta = 2$.
* `not_theorem_3_b_literal`: disproof of the literal Pringsheim divergence conclusion at $0$.
* `not_theorem_3_b_literal_unbounded`: disproof of the literal unbounded cubic partial sum
  conclusion at $0$.
* `not_corollary_3_literal`: disproof of the literal non-inclusion $PBV_\Lambda \not\subseteq CV_H$
  (Corollary 3, `main.tex`, lines 690–694).
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

open Set Filter Topology Asymptotics

/-- Non-vacuity witness showing that the standing dimension, proper-sequence, ratio-growth, and
series-divergence hypotheses of **Theorem 3(b)** (`main.tex:541-552`) are
jointly satisfiable at `d = 2`, `Λ = counterexampleLambda`, and `δ = 2`. -/
theorem nonvacuity_theorem_3_b_literal :
    ∃ (d : ℕ) (Λ : ℕ → ℝ) (δ : ℝ),
      2 ≤ d ∧
      IsProperLambdaSeq Λ ∧
      1 < δ ∧
      ((fun n : ℕ ↦ Λ n / (n : ℝ)) =O[atTop]
        (fun n : ℕ ↦
          Λ (Nat.floor ((n : ℝ) ^ δ)) / ((Nat.floor ((n : ℝ) ^ δ) : ℕ) : ℝ))) ∧
      ¬ Summable (fun n : ℕ ↦
        Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
  ⟨2, counterexampleLambda, 2, le_rfl, isProperLambdaSeq_counterexampleLambda, one_lt_two,
    counterexampleLambda_bigO_sq, not_summable_counterexampleLambda_div_sq⟩

/-- Disproof of the literal **Theorem 3(b)** (`main.tex:541-552`) Pringsheim
divergence claim: without an additional monotonicity hypothesis on `λ_n / n`,
`counterexampleLambda` satisfies all stated hypotheses at `d = 2` and `δ = 2`, yet every
`f ∈ C(T^2) ∩ PBV_Λ` belongs to `BV_Γ` for `γ_n = n / log^2(n + 20)` and has rectangular Fourier
partial sums converging to `f 0` at `0`. -/
theorem not_theorem_3_b_literal :
    ¬ ∀ (d : ℕ) (Λ : ℕ → ℝ) (δ : ℝ),
      2 ≤ d →
      IsProperLambdaSeq Λ →
      1 < δ →
      ((fun n : ℕ ↦ Λ n / (n : ℝ)) =O[atTop]
        (fun n : ℕ ↦
          Λ (Nat.floor ((n : ℝ) ^ δ)) / ((Nat.floor ((n : ℝ) ^ δ) : ℕ) : ℝ))) →
      (¬ Summable (fun n : ℕ ↦
        Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2)) →
      ∃ f : (Fin d → ℝ) → ℝ,
        IsContinuousPeriodic f ∧
        f ∈ PBVLambda d Λ ∧
        ¬ Tendsto (fun N : Fin d → ℕ ↦ rectFourierPartialSum N f 0)
          (Filter.pi fun _ ↦ atTop) (𝓝 (f 0)) := by
  intro h
  rcases h 2 counterexampleLambda 2 le_rfl isProperLambdaSeq_counterexampleLambda one_lt_two
    counterexampleLambda_bigO_sq not_summable_counterexampleLambda_div_sq with
    ⟨f, hf_cp, hf_pbv, hf_div⟩
  have hf_bv : f ∈ BVLambda 2 gammaLog20 :=
    pbvLambda_counterexampleLambda_subset_bvLambda_gammaLog20 hf_pbv
  exact hf_div (tendsto_rectFourierPartialSum_zero_of_mem_bvGamma_two hf_cp hf_bv)

/-- Disproof of the literal **Theorem 3(b)** (`main.tex:541-552`) unbounded
cubic partial sum divergence claim: at `d = 2`, `Λ = counterexampleLambda`, and `δ = 2`, every
`f ∈ C(T^2) ∩ PBV_Λ` has Pringsheim-convergent rectangular partial sums at `0`, so the diagonal
sequence `N ↦ |S_{N,N}(f; 0)|` converges and is bounded above. -/
theorem not_theorem_3_b_literal_unbounded :
    ¬ ∀ (d : ℕ) (Λ : ℕ → ℝ) (δ : ℝ),
      2 ≤ d →
      IsProperLambdaSeq Λ →
      1 < δ →
      ((fun n : ℕ ↦ Λ n / (n : ℝ)) =O[atTop]
        (fun n : ℕ ↦
          Λ (Nat.floor ((n : ℝ) ^ δ)) / ((Nat.floor ((n : ℝ) ^ δ) : ℕ) : ℝ))) →
      (¬ Summable (fun n : ℕ ↦
        Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2)) →
      ∃ f : (Fin d → ℝ) → ℝ,
        IsContinuousPeriodic f ∧
        f ∈ PBVLambda d Λ ∧
        ¬ BddAbove (Set.range fun N : ℕ ↦ |rectFourierPartialSum (fun _ ↦ N) f 0|) := by
  intro h
  rcases h 2 counterexampleLambda 2 le_rfl isProperLambdaSeq_counterexampleLambda one_lt_two
    counterexampleLambda_bigO_sq not_summable_counterexampleLambda_div_sq with
    ⟨f, hf_cp, hf_pbv, hf_unb⟩
  have hf_bv : f ∈ BVLambda 2 gammaLog20 :=
    pbvLambda_counterexampleLambda_subset_bvLambda_gammaLog20 hf_pbv
  have hconv : Tendsto (fun N : Fin 2 → ℕ ↦ rectFourierPartialSum N f 0)
      (Filter.pi fun _ ↦ atTop) (𝓝 (f 0)) :=
    tendsto_rectFourierPartialSum_zero_of_mem_bvGamma_two hf_cp hf_bv
  have hdiag : Tendsto (fun N : ℕ ↦ (fun _ : Fin 2 ↦ N)) atTop (Filter.pi fun _ ↦ atTop) :=
    Filter.tendsto_pi.mpr fun _ ↦ tendsto_id
  have h_abs : Tendsto (fun N : ℕ ↦ |rectFourierPartialSum (fun _ ↦ N) f 0|)
      atTop (𝓝 |f 0|) :=
    (continuous_abs.tendsto (f 0)).comp (hconv.comp hdiag)
  rcases Filter.eventually_atTop.mp
      (h_abs.eventually (gt_mem_nhds (show |f 0| < |f 0| + 1 by linarith))) with ⟨N₀, hN₀⟩
  refine hf_unb ⟨(|f 0| + 1) +
      ∑ n ∈ Finset.range N₀, |rectFourierPartialSum (fun _ ↦ n) f 0|, ?_⟩
  rintro _ ⟨N, rfl⟩
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.range N₀, |rectFourierPartialSum (fun _ ↦ n) f 0| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hlt : N < N₀
  · have hle := Finset.single_le_sum
      (f := fun n ↦ |rectFourierPartialSum (fun _ ↦ n) f 0|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hlt)
    linarith [abs_nonneg (f 0)]
  · have hge : N₀ ≤ N := Nat.le_of_not_lt hlt
    linarith [hN₀ N hge]

/-- Disproof of the literal harmonic-variation non-inclusion claim (**Corollary 3**,
`main.tex:690-694`): at `d = 2`, `Λ = counterexampleLambda`, and `δ = 2`, the mean harmonic weight
majorant series `∑ μ_m log(m + 1) / (m + 1)^2` converges, hence `PBV_Λ ⊆ CV_H` in dimension `2`. -/
theorem not_corollary_3_literal :
    ¬ ∀ (d : ℕ) (Λ : ℕ → ℝ) (δ : ℝ),
      2 ≤ d →
      IsProperLambdaSeq Λ →
      1 < δ →
      ((fun n : ℕ ↦ Λ n / (n : ℝ)) =O[atTop]
        (fun n : ℕ ↦
          Λ (Nat.floor ((n : ℝ) ^ δ)) / ((Nat.floor ((n : ℝ) ^ δ) : ℕ) : ℝ))) →
      (¬ Summable (fun n : ℕ ↦
        Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2)) →
      ¬ (PBVLambda d Λ ⊆ CVH d) := by
  intro h
  have hnot : ¬ (PBVLambda 2 counterexampleLambda ⊆ CVH 2) :=
    h 2 counterexampleLambda 2 le_rfl isProperLambdaSeq_counterexampleLambda one_lt_two
      counterexampleLambda_bigO_sq not_summable_counterexampleLambda_div_sq
  have hmu :
      Summable (fun m : ℕ ↦
        meanHarmonicWeight counterexampleLambda (m + 1) *
          Real.log ((m + 1 : ℕ) : ℝ) ^ (2 - 1) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
      summable_meanHarmonicWeight_counterexampleLambda_log5
    · have hμ := (meanHarmonicWeight_pos isProperLambdaSeq_counterexampleLambda (Nat.succ_pos m)).le
      have hlog := Real.log_natCast_nonneg (m + 1)
      positivity
    · have hμ := (meanHarmonicWeight_pos isProperLambdaSeq_counterexampleLambda (Nat.succ_pos m)).le
      have hlog := Real.log_natCast_nonneg (m + 1)
      have h1 : (1 : ℝ) ≤ 1 + Real.log ((m + 1 : ℕ) : ℝ) := by linarith
      have hpow : Real.log ((m + 1 : ℕ) : ℝ) ^ (2 - 1) ≤
          (1 + Real.log ((m + 1 : ℕ) : ℝ)) ^ 5 := by
        rw [show (2 - 1 : ℕ) = 1 by decide, pow_one]
        exact (by linarith : Real.log ((m + 1 : ℕ) : ℝ) ≤ 1 + Real.log ((m + 1 : ℕ) : ℝ)).trans
          (le_self_pow₀ h1 (by decide : 5 ≠ 0))
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hμ) (by positivity)
  exact hnot (pbvLambda_subset_cvH_of_mu_summable (d := 2) le_rfl
    isProperLambdaSeq_counterexampleLambda hmu)

end Papers.arxiv_1210_4440

end
end

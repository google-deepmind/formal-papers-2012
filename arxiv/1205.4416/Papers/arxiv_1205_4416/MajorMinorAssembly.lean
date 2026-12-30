/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.MainTheoremPipeline
public import Papers.arxiv_1205_4416.OscillatoryIntegrals
public import Papers.arxiv_1205_4416.ExponentialSumsSection5
public import Papers.arxiv_1205_4416.PattersonSullivan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Major/Minor-Arc Assembly with the Explicit Farey Spike

Connects the explicit periodic Farey major-arc spike `fareySpike Q₀ N K₀` to:
- pointwise `[0, 1]` bounds (`fareySpike_re_nonneg`, `fareySpike_re_le_one`,
  `fareySpike_norm_le_one`, and the complementary `one_sub_fareySpike_*` bounds for minor arcs),
- continuity and exact circle-method decomposition (`circleMethod_fareySpike_decomp`),
- minor-arc $L^2$ Bessel upper bound (`minorArc_fareySpike_L2_le`), and
- the Section 4 + Archimedean major-arc lower bound (`majorArc_lower_with_fareySpike`).
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset

private lemma hatFunc_continuous : Continuous hatFunc := by
  unfold hatFunc
  fun_prop

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; rw [Finset.sum_insert hi]
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem fareySpike_continuous (Q₀ : ℕ) (N K₀ : ℝ) : Continuous (fareySpike Q₀ N K₀) := by
  unfold fareySpike
  refine Complex.continuous_ofReal.comp ?_
  refine continuous_finset_sum_real _ _ fun q _ ↦ ?_
  refine continuous_finset_sum_real _ _ fun r _ ↦ ?_
  split_ifs
  · exact (hatFunc_continuous.comp (continuous_const.mul continuous_id)).add
      (hatFunc_continuous.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  · exact hatFunc_continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))

theorem fareySpike_re_nonneg (Q₀ : ℕ) (N K₀ θ : ℝ) :
    0 ≤ (fareySpike Q₀ N K₀ θ).re := by
  unfold fareySpike
  rw [Complex.ofReal_re]
  refine Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun r _ ↦ ?_
  split_ifs
  · exact add_nonneg (hatFunc_nonneg _) (hatFunc_nonneg _)
  · exact hatFunc_nonneg _

private lemma fareySpike_re_eq_sum_add {Q₀ : ℕ} (hQ₀ : 2 ≤ Q₀) (N K₀ θ : ℝ) :
    (fareySpike Q₀ N K₀ θ).re =
      (∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ)))) +
      hatFunc (N / K₀ * (θ - 1)) := by
  unfold fareySpike
  rw [Complex.ofReal_re]
  have h1_mem : (1 : ℕ) ∈ Finset.Ico 1 Q₀ := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have h0_mem : (0 : ℕ) ∈ (Finset.range 1).filter (fun r ↦ Nat.Coprime r 1) := by simp
  have hterm : ∀ q ∈ Finset.Ico 1 Q₀,
      (∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        if q = 1 ∧ r = 0 then hatFunc (N / K₀ * θ) + hatFunc (N / K₀ * (θ - 1))
        else hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ)))) =
      (∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ)))) +
      (if q = 1 then hatFunc (N / K₀ * (θ - 1)) else 0) := by
    intro q _
    by_cases hq1 : q = 1
    · subst hq1
      simp only [↓reduceIte, true_and]
      have hfilt : (Finset.range 1).filter (fun r ↦ Nat.Coprime r 1) = {0} := by
        ext r; simp
      rw [hfilt, Finset.sum_singleton]
      simp
    · simp only [hq1, false_and, ↓reduceIte, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.add_sum_erase _ _ h1_mem]
  have hrest : ∑ q ∈ (Finset.Ico 1 Q₀).erase 1,
      (if q = 1 then hatFunc (N / K₀ * (θ - 1)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hq_ne : q ≠ 1 := (Finset.mem_erase.mp hq).1
    simp [hq_ne]
  rw [hrest, add_zero]
  simp

theorem fareySpike_re_le_one {Q₀ : ℕ} {N K₀ θ : ℝ}
    (hQ₀ : 2 ≤ Q₀) (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N) :
    (fareySpike Q₀ N K₀ θ).re ≤ 1 := by
  rw [fareySpike_re_eq_sum_add hQ₀]
  by_cases hwrap : hatFunc (N / K₀ * (θ - 1)) = 0
  · rw [hwrap, add_zero]
    exact farey_majorArc_sum_le_one hN hK₀ hdisj
  · have hlt_one : |N / K₀ * (θ - 1)| < 1 := by
      by_contra hge
      push Not at hge
      exact hwrap (hatFunc_eq_zero_of_one_le hge)
    have hNK_pos : 0 < N / K₀ := div_pos hN hK₀
    have habs_sub : |θ - 1| < K₀ / N := by
      rw [abs_mul, abs_of_pos hNK_pos] at hlt_one
      have h1 : |θ - 1| < 1 / (N / K₀) := (lt_div_iff₀' hNK_pos).mpr hlt_one
      simpa [one_div_div] using h1
    have hθ_gt : 1 - K₀ / N < θ := by
      have h := (abs_lt.mp habs_sub).1
      linarith
    have hQ_pos : (0 : ℝ) < (Q₀ : ℝ) := by positivity
    have hQ_ge2 : (2 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ₀
    have hKN_Q : 2 * (K₀ / N) ≤ 1 / (Q₀ : ℝ) := by
      have hQ2_pos : (0 : ℝ) < (Q₀ : ℝ) ^ 2 := by positivity
      have h1 : K₀ / N ≤ 1 / (2 * (Q₀ : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ hN (by positivity)]
        linarith
      have h2 : 2 / (2 * (Q₀ : ℝ) ^ 2) ≤ 1 / (Q₀ : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hQ_pos]
        nlinarith
      calc 2 * (K₀ / N) ≤ 2 * (1 / (2 * (Q₀ : ℝ) ^ 2)) := by linarith
        _ = 2 / (2 * (Q₀ : ℝ) ^ 2) := by ring
        _ ≤ 1 / (Q₀ : ℝ) := h2
    have hsum0 :
        ∑ q ∈ Finset.Ico 1 Q₀,
          ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ Finset.sum_eq_zero fun r hr ↦ ?_
      have hq_mem := Finset.mem_Ico.mp hq
      have hr_mem := Finset.mem_filter.mp hr
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_mem.1
      have hq_le : (q : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hq_mem.2.le
      have hr_lt : (r : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Finset.mem_range.mp hr_mem.1
      have hrq_le : (r : ℝ) / (q : ℝ) ≤ 1 - 1 / (Q₀ : ℝ) := by
        have h1 : (r : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
          rw [le_sub_iff_add_le, ← add_div, div_le_one hq_pos]
          exact hr_lt
        have h2 : 1 / (Q₀ : ℝ) ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hq_pos hq_le
        linarith
      have hdiff_ge : K₀ / N ≤ θ - (r : ℝ) / (q : ℝ) := by linarith
      refine hatFunc_eq_zero_of_one_le ?_
      have hge1 : 1 ≤ N / K₀ * (θ - (r : ℝ) / (q : ℝ)) := by
        calc (1 : ℝ) = N / K₀ * (K₀ / N) := by field_simp [hN.ne', hK₀.ne']
          _ ≤ N / K₀ * (θ - (r : ℝ) / (q : ℝ)) := mul_le_mul_of_nonneg_left hdiff_ge hNK_pos.le
      exact hge1.trans (le_abs_self _)
    rw [hsum0, zero_add]
    exact hatFunc_le_one _

theorem fareySpike_norm_le_one {Q₀ : ℕ} {N K₀ θ : ℝ}
    (hQ₀ : 2 ≤ Q₀) (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N) :
    ‖fareySpike Q₀ N K₀ θ‖ ≤ 1 := by
  have h_eq : fareySpike Q₀ N K₀ θ = ((fareySpike Q₀ N K₀ θ).re : ℂ) := by
    unfold fareySpike
    simp
  rw [h_eq, Complex.norm_real, Real.norm_of_nonneg (by
    have h := fareySpike_re_nonneg Q₀ N K₀ θ
    simpa [fareySpike] using h)]
  exact fareySpike_re_le_one hQ₀ hN hK₀ hdisj

theorem one_sub_fareySpike_re_nonneg {Q₀ : ℕ} {N K₀ θ : ℝ}
    (hQ₀ : 2 ≤ Q₀) (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N) :
    0 ≤ (1 - fareySpike Q₀ N K₀ θ).re := by
  rw [Complex.sub_re, Complex.one_re]
  linarith [fareySpike_re_le_one hQ₀ hN hK₀ hdisj (θ := θ)]

theorem one_sub_fareySpike_norm_le_one {Q₀ : ℕ} {N K₀ θ : ℝ}
    (hQ₀ : 2 ≤ Q₀) (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N) :
    ‖1 - fareySpike Q₀ N K₀ θ‖ ≤ 1 := by
  have h_eq : 1 - fareySpike Q₀ N K₀ θ = (((1 - fareySpike Q₀ N K₀ θ).re : ℝ) : ℂ) := by
    unfold fareySpike
    simp [Complex.ofReal_sub]
  rw [h_eq, Complex.norm_real, Real.norm_of_nonneg (by
    have h := one_sub_fareySpike_re_nonneg hQ₀ hN hK₀ hdisj (θ := θ)
    simpa [fareySpike] using h)]
  rw [Complex.sub_re, Complex.one_re]
  linarith [fareySpike_re_nonneg Q₀ N K₀ θ]

/-- Circle-method decomposition of the exponential sum $\widehat{\mathcal{R}_N}$ against the
explicit Farey major-arc spike `fareySpike Q₀ N K₀`. -/
theorem circleMethod_fareySpike_decomp (Q₀ : ℕ) (N K₀ : ℝ)
    (Rhat : ℝ → ℂ) (hRhat : Continuous Rhat) (n : ℤ) :
    fourierCoeffUnit Rhat n =
      majorArcTerm (fareySpike Q₀ N K₀) Rhat n +
      minorArcTerm (fareySpike Q₀ N K₀) Rhat n := by
  have hexp : Continuous (fun θ : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * n * θ)) := by
    fun_prop
  have hM : IntervalIntegrable (fun θ ↦ fareySpike Q₀ N K₀ θ * Rhat θ *
      Complex.exp (-2 * Real.pi * Complex.I * n * θ)) MeasureTheory.volume 0 1 :=
    (((fareySpike_continuous Q₀ N K₀).mul hRhat).mul hexp).intervalIntegrable 0 1
  have hE : IntervalIntegrable (fun θ ↦ (1 - fareySpike Q₀ N K₀ θ) * Rhat θ *
      Complex.exp (-2 * Real.pi * Complex.I * n * θ)) MeasureTheory.volume 0 1 :=
    (((continuous_const.sub (fareySpike_continuous Q₀ N K₀)).mul hRhat).mul
      hexp).intervalIntegrable 0 1
  exact circleMethod_decomp (fareySpike Q₀ N K₀) Rhat n hM hE

/-- Minor-arc $L^2$ Bessel upper bound for `fareySpike Q₀ N K₀`, plus the global
$[0, 1]$ $L^2$ bound `∫ θ in 0..1, ‖Rhat θ‖ ^ 2`. -/
theorem minorArc_fareySpike_L2_le (Q₀ : ℕ) (N K₀ : ℝ)
    (Rhat : ℝ → ℂ) (hRhat : Continuous Rhat) (S : Finset ℤ) :
    ∑ n ∈ S, ‖minorArcTerm (fareySpike Q₀ N K₀) Rhat n‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..1, ‖1 - fareySpike Q₀ N K₀ θ‖ ^ 2 * ‖Rhat θ‖ ^ 2 := by
  have h1 : Continuous (fun θ : ℝ ↦ (1 - fareySpike Q₀ N K₀ θ) * Rhat θ) :=
    (continuous_const.sub (fareySpike_continuous Q₀ N K₀)).mul hRhat
  have hE_sq : IntervalIntegrable
      (fun θ ↦ ‖(1 - fareySpike Q₀ N K₀ θ) * Rhat θ‖ ^ 2) MeasureTheory.volume 0 1 :=
    (h1.norm.pow 2).intervalIntegrable 0 1
  have hE_coeff : ∀ n ∈ S, IntervalIntegrable
      (fun θ ↦ (1 - fareySpike Q₀ N K₀ θ) * Rhat θ *
        Complex.exp (-2 * Real.pi * Complex.I * n * θ)) MeasureTheory.volume 0 1 := by
    intro n _
    have hexp : Continuous (fun θ : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * n * θ)) := by
      fun_prop
    exact (h1.mul hexp).intervalIntegrable 0 1
  exact minorArc_L2_le (fareySpike Q₀ N K₀) Rhat S hE_sq hE_coeff

/-- Global $[0, 1]$ $L^2$ upper bound for the minor-arc coefficients of `fareySpike Q₀ N K₀`
when $2 \le Q_0$ and $2 K_0 Q_0^2 \le N$. -/
theorem minorArc_fareySpike_L2_le_unit {Q₀ : ℕ} {N K₀ : ℝ}
    (hQ₀ : 2 ≤ Q₀) (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N)
    (Rhat : ℝ → ℂ) (hRhat : Continuous Rhat) (S : Finset ℤ) :
    ∑ n ∈ S, ‖minorArcTerm (fareySpike Q₀ N K₀) Rhat n‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..1, ‖Rhat θ‖ ^ 2 := by
  refine (minorArc_fareySpike_L2_le Q₀ N K₀ Rhat hRhat S).trans ?_
  refine intervalIntegral.integral_mono_on (by norm_num) ?_
    ((hRhat.norm.pow 2).intervalIntegrable 0 1) fun θ _ ↦ ?_
  · have h1 : Continuous (fun θ : ℝ ↦ ‖1 - fareySpike Q₀ N K₀ θ‖ ^ 2 * ‖Rhat θ‖ ^ 2) :=
      (((continuous_const.sub (fareySpike_continuous Q₀ N K₀)).norm.pow 2).mul
        (hRhat.norm.pow 2))
    exact h1.intervalIntegrable 0 1
  · have hnorm : ‖1 - fareySpike Q₀ N K₀ θ‖ ≤ 1 :=
      one_sub_fareySpike_norm_le_one hQ₀ hN hK₀ hdisj
    have hsq : ‖1 - fareySpike Q₀ N K₀ θ‖ ^ 2 ≤ 1 := by
      have hnn : 0 ≤ ‖1 - fareySpike Q₀ N K₀ θ‖ := norm_nonneg _
      nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hsq

private lemma cexp_modEq {q : ℕ} (hq : 1 ≤ q) {a b : ℤ} (hab : a ≡ b [ZMOD q]) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℝ) / (q : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℝ) / (q : ℝ)) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.cast_pos.mpr hq).ne'
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hab
  have ha : (a : ℂ) = (b : ℂ) + (-k : ℤ) * (q : ℂ) := by
    exact_mod_cast (by linarith : a = b + (-k) * (q : ℤ))
  have harg : 2 * Real.pi * Complex.I * (a : ℝ) / (q : ℝ) =
      2 * Real.pi * Complex.I * (b : ℝ) / (q : ℝ) +
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    calc 2 * Real.pi * Complex.I * (a : ℝ) / (q : ℝ)
        = 2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ) := by norm_cast
      _ = 2 * Real.pi * Complex.I * ((b : ℂ) + (-k : ℤ) * (q : ℂ)) / (q : ℂ) := by rw [ha]
      _ = 2 * Real.pi * Complex.I * (b : ℂ) / (q : ℂ) +
            ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hq0]
      _ = 2 * Real.pi * Complex.I * (b : ℝ) / (q : ℝ) +
            ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by norm_cast
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Connects the explicit `fareySpike` major-arc integral `majorArcTerm (fareySpike Q₀ N K₀) Rhat n`
to the Section 4 $\mathbb{H}^3$-ball + Archimedean major-arc lower bound
`majorArc_lower_from_h3Ball_and_arch`. -/
theorem majorArc_lower_with_fareySpike
    (F : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (n_γ : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℤ) (n : ℤ)
    (Q₀ : ℕ) (hQ₀ : 2 ≤ Q₀)
    (G₀ : ℕ → Type*) [∀ q, Fintype (G₀ q)] [∀ q, DecidableEq (G₀ q)]
    (coset : ∀ q, Matrix.SpecialLinearGroup (Fin 2) ℂ → G₀ q)
    (phase : ∀ q, G₀ q → ℤ) (idx : ℕ → ℕ)
    (hphase_mod : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ ∈ F,
      n_γ γ - n ≡ phase q (coset q γ) [ZMOD q])
    (hG₀_card : ∀ q, 1 ≤ q → q < Q₀ → Fintype.card (G₀ q) ≤ q ^ 2)
    (N K₀ R δ Θ₀ C_main C_err C_mix c_S c_arch : ℝ)
    (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N) (hR : 1 ≤ R)
    (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hΘ0 : 0 ≤ Θ₀) (hΘδ : Θ₀ < δ)
    (hC_main : 0 ≤ C_main) (hC_err : 0 ≤ C_err) (hC_mix : 0 ≤ C_mix)
    (hc_S : 0 ≤ c_S)
    (hidx : ∀ q, 1 ≤ q → q < Q₀ → 1 ≤ (idx q : ℝ))
    (g_q g_1 : ∀ q, G₀ q → ℝ → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (H_q H_1 : ∀ q, G₀ q → ℂ)
    (hg_q : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ η : ℝ, 0 < η → η ≤ 1 →
      h3Dist (h3Act (g_q q γ₀ η) h3Basepoint) h3Basepoint ≤ η)
    (hg_1 : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ η : ℝ, 0 < η → η ≤ 1 →
      h3Dist (h3Act (g_1 q γ₀ η) h3Basepoint) h3Basepoint ≤ η)
    (hcount_q : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ r : ℝ, 0 ≤ r →
      |(((F.filter (fun γ ↦ coset q γ = γ₀)).filter
          (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (hcount_1 : ∀ q, 1 ≤ q → q < Q₀ → ∀ _γ₀ : G₀ q, ∀ r : ℝ, 0 ≤ r →
      |((F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (hH_q : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q,
      H_q q γ₀ = ∑ g ∈ F.filter (fun γ ↦ coset q γ = γ₀),
        if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R
        then ((hatFuncFT (K₀ / N * ((n_γ g - n : ℤ) : ℝ)) : ℝ) : ℂ) else 0)
    (hH_1 : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q,
      H_1 q γ₀ = ∑ g ∈ F,
        if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R
        then ((hatFuncFT (K₀ / N * ((n_γ g - n : ℤ) : ℝ)) : ℝ) : ℂ) else 0)
    (hN_q : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ η : ℝ, 0 < η → η ≤ 1 →
      (∑ g ∈ F.filter (fun γ ↦ coset q γ = γ₀),
          ((hatFuncFT (K₀ / N * ((n_γ g - n : ℤ) : ℝ)) : ℝ) : ℂ)) =
        ∑ g ∈ F.filter (fun γ ↦ coset q γ = γ₀),
          if h3Dist (h3Act (g_q q γ₀ η * g) h3Basepoint) h3Basepoint ≤ R
          then ((hatFuncFT (K₀ / N * ((n_γ g - n : ℤ) : ℝ)) : ℝ) : ℂ) else 0)
    (hN_1 : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ η : ℝ, 0 < η → η ≤ 1 →
      (∑ g ∈ F, ((hatFuncFT (K₀ / N * ((n_γ g - n : ℤ) : ℝ)) : ℝ) : ℂ)) =
        ∑ g ∈ F,
          if h3Dist (h3Act (g_1 q γ₀ η * g) h3Basepoint) h3Basepoint ≤ R
          then ((hatFuncFT (K₀ / N * ((n_γ g - n : ℤ) : ℝ)) : ℝ) : ℂ) else 0)
    (hmix : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ η : ℝ, 0 < η → η ≤ 1 →
      ‖H_q q γ₀ - (1 / (idx q : ℂ)) * H_1 q γ₀‖ ≤
        C_mix * (Real.exp R) ^ (δ - (δ - Θ₀)) * η ^ (-(10 : ℝ)))
    (hS_re : c_S ≤ (singularSeriesTrunc Q₀ G₀ phase idx).re)
    (harch_card : c_arch * (N / K₀) * N ^ (δ - 1) ≤
      ((F.filter (fun γ ↦ |((n_γ γ - n : ℤ) : ℝ)| < N / (2 * K₀))).card : ℝ))
    (herr : let C_bdry : ℝ := C_main * (Real.exp 2 + 1) * δ + 2 * C_err * Real.exp 2
      let E_coset : ℝ := (4 * C_bdry + C_mix) * (Real.exp R) ^ (δ - (δ - Θ₀) / 11)
      (Q₀ : ℝ) ^ 4 * (K₀ / N * E_coset) ≤
        (1 / 2 : ℝ) * c_S * archimedeanWeight F (fun γ ↦ ((n_γ γ - n : ℤ) : ℝ)) N K₀) :
    let Rhat : ℝ → ℂ := fun θ ↦
      ∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * θ * (n_γ γ : ℝ))
    (1 / 5 : ℝ) * c_S * c_arch * N ^ (δ - 1) ≤
      (majorArcTerm (fareySpike Q₀ N K₀) Rhat n).re := by
  intro Rhat
  have hlow := majorArc_lower_from_h3Ball_and_arch F Q₀ (by omega) G₀ coset phase idx hG₀_card
    (fun γ ↦ ((n_γ γ - n : ℤ) : ℝ)) N K₀ R δ Θ₀ C_main C_err C_mix c_S c_arch
    hN hK₀ hR hδ0 hδ2 hΘ0 hΘδ hC_main hC_err hC_mix hc_S hidx g_q g_1 H_q H_1
    hg_q hg_1 hcount_q hcount_1 hH_q hH_1 hN_q hN_1 hmix hS_re harch_card herr
  have heq : majorArcTerm (fareySpike Q₀ N K₀) Rhat n =
      ∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∑ γ ∈ F,
            Complex.exp (2 * Real.pi * Complex.I *
              (((r : ℤ) * phase q (coset q γ) : ℤ) : ℝ) / (q : ℝ)) *
            ∫ β in (-K₀ / N)..(K₀ / N), (hatFunc (N / K₀ * β) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * β * ((n_γ γ - n : ℤ) : ℝ)) := by
    rw [majorArcTerm_eq_local_sum F n_γ n Q₀ N K₀ hQ₀ hN hK₀ hdisj]
    refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hq_mem := Finset.mem_Ico.mp hq
    have hmod := (hphase_mod q hq_mem.1 hq_mem.2 γ hγ).mul_left (r : ℤ)
    rw [cexp_modEq hq_mem.1 hmod]
  rw [heq]
  exact hlow

/-- **Proposition 7.2 specialization** combining `lemma_5_7_squarefree` (`pairExpSum`)
and `cJ_quadratic_prop_7_2_bound` (Archimedean quadratic oscillatory integral) into the exact
hypothesis of `prop_7_2_hatRfu_bound` / `thm_7_1_IQ0_from_prop_7_2`. -/
theorem prop_7_2_quadratic_oscillatory_squarefree
    {q q₀ u u₀ : ℕ} (hq : 1 ≤ q) (hu : 1 ≤ u) (hq₀ : 1 ≤ q₀) (hu₀ : 1 ≤ u₀)
    (hrel : u ^ 2 * q₀ = u₀ * q)
    (hq₀_odd : Odd q₀) (hq₀_sf : Squarefree q₀)
    (A B C a A' B' C' a' u_mod : ℤ)
    (hu_cop : Nat.Coprime u_mod.natAbs q₀)
    (hC_cop : Nat.Coprime C.natAbs q₀) (hC'_cop : Nat.Coprime C'.natAbs q₀)
    (ha_diff : Nat.Coprime (a' - a).natAbs q₀)
    (hdet : ∀ p : ℕ, p.Prime → p ∣ q₀ →
      (((a : ZMod p) = 0) ↔ (((A * C - B ^ 2 : ℤ) : ZMod p) = 0)))
    (hdet' : ∀ p : ℕ, p.Prime → p ∣ q₀ →
      (((a' : ZMod p) = 0) ↔ (((A' * C' - B' ^ 2 : ℤ) : ZMod p) = 0)))
    {lo hi A_int B_int C_int M M' lam N K₀ T : ℝ}
    (hlo_hi : lo ≤ hi) (hM : 0 ≤ M) (hM' : 0 ≤ M') (hlam : 0 < lam)
    (hN : 0 < N) (hK₀ : 0 < K₀) (hT : 0 < T)
    {g g' : ℝ → ℂ}
    (hg_deriv : ∀ y ∈ Set.Icc lo hi, HasDerivAt g (g' y) y)
    (hg'_cont : ContinuousOn g' (Set.Icc lo hi))
    (hg_bd : ∀ y ∈ Set.Icc lo hi, ‖g y‖ ≤ M)
    (hg'_bd : ∀ y ∈ Set.Icc lo hi, ‖g' y‖ ≤ M')
    (hψ'_lb : ∀ y ∈ Set.Icc lo hi, lam ≤ |2 * A_int * y + B_int|)
    (nm_box : Finset (ℤ × ℤ)) (hC_box : (nm_box.card : ℝ) ≤ 1 * (u : ℝ) ^ 2)
    (Rhat_fu : ℝ → ℂ) (β : ℝ)
    (hrepr : ‖Rhat_fu β‖ ≤
      (1 / (u : ℝ) ^ 2) * ∑ nm ∈ nm_box,
        ‖(1 / (T : ℂ)) * ∫ y in lo..hi, g y * Complex.exp (2 * Real.pi * Complex.I *
          (β : ℂ) * ((A_int * y ^ 2 + B_int * y + C_int : ℝ) : ℂ))‖ *
        ‖pairExpSum q₀ q₀ A B C a A' B' C' a' nm.1 nm.2 nm.1 nm.2 u_mod‖) :
    let K_int := (2 * M / lam + (hi - lo) *
      (M' / lam + M * (2 * |A_int|) / lam ^ 2)) / (2 * Real.pi)
    let C_J := max ((hi - lo) * M * (K₀ / N)) K_int
    let C_S := (2 : ℝ) ^ q₀.primeFactors.card *
      ((Nat.gcd (a ^ 2).natAbs q₀ * Nat.gcd (a' ^ 2).natAbs q₀ : ℝ) ^ (1 / 2 : ℝ))
    β ≠ 0 →
    ‖Rhat_fu β‖ ≤ C_J * C_S * (u : ℝ) / (Real.sqrt (q : ℝ) * |β| * T) := by
  intro K_int C_J C_S hβ
  have hcJ := cJ_quadratic_prop_7_2_bound (a := lo) (b := hi) (A := A_int) (B := B_int)
    (C := C_int) hlo_hi hM hM' hlam hN hK₀ hT hg_deriv hg'_cont hg_bd hg'_bd hψ'_lb
  let cJ_val : ℂ := (1 / (T : ℂ)) * ∫ y in lo..hi, g y * Complex.exp
    (2 * Real.pi * Complex.I * (β : ℂ) * ((A_int * y ^ 2 + B_int * y + C_int : ℝ) : ℂ))
  have hcJ_bd : ‖cJ_val‖ ≤ C_J / (|β| * T) := hcJ.2 β hβ
  have hcS_bd : ∀ nm ∈ nm_box,
      ‖pairExpSum q₀ q₀ A B C a A' B' C' a' nm.1 nm.2 nm.1 nm.2 u_mod‖ ≤
        C_S / Real.sqrt (q₀ : ℝ) := by
    intro nm _
    have h57 := lemma_5_7_squarefree hq₀ hq₀_odd hq₀_sf A B C a A' B' C' a'
      nm.1 nm.2 nm.1 nm.2 u_mod hu_cop hC_cop hC'_cop ha_diff hdet hdet'
    have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
    have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
    have hpow_le : (q₀ : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 1 / Real.sqrt (q₀ : ℝ) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hq₀_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hq₀_ge1 (by norm_num)
    have hC_S_nn : 0 ≤ C_S := by
      dsimp only [C_S]
      positivity
    calc ‖pairExpSum q₀ q₀ A B C a A' B' C' a' nm.1 nm.2 nm.1 nm.2 u_mod‖
        ≤ C_S * (q₀ : ℝ) ^ (-(5 / 4 : ℝ)) := h57
      _ ≤ C_S * (1 / Real.sqrt (q₀ : ℝ)) := mul_le_mul_of_nonneg_left hpow_le hC_S_nn
      _ = C_S / Real.sqrt (q₀ : ℝ) := by ring
  have hC_J_nn : 0 ≤ C_J := by
    dsimp only [C_J, K_int]
    exact le_trans (by positivity) (le_max_left _ _)
  have hC_S_nn : 0 ≤ C_S := by dsimp only [C_S]; positivity
  have h72 := prop_7_2_hatRfu_bound hq hu hq₀ hu₀ hrel nm_box
    (fun _ ↦ cJ_val)
    (fun nm ↦ pairExpSum q₀ q₀ A B C a A' B' C' a' nm.1 nm.2 nm.1 nm.2 u_mod)
    (Rhat_fu β) 1 C_J C_S β T
    zero_le_one hC_J_nn hC_S_nn hβ hT
    hrepr hC_box (fun _ _ ↦ hcJ_bd) hcS_bd
  simpa using h72

/-- **Section 9 Integrated Dyadic Incomplete-Sum Dispersion Bound on Boxes**:
Specializes `thm_9_1_incomplete_dyadic_integral_bound` to rectangular boxes
$S(q_0, u_0, f, u) = [a_1, b_1) \times [a_2, b_2)$, discharging `hΛ` via
`addCharMod_box_incomplete_bound` from the $L^\infty$ bound on $w_f$ and the
2D total variation bound `TV` of $W$. -/
theorem thm_9_1_incomplete_dyadic_box_integral_bound {ι ν : Type*}
    (Q_pairs : Finset (ℕ × ℕ)) (U_set : ℕ → ℕ → Finset ν) (F : Finset ι)
    (A B_f C_f a : ι → ℤ)
    (a₁ b₁ a₂ b₂ : ℕ → ℕ → ι → ν → ℤ)
    (W : ℕ → ℕ → ι → ν → ℝ → ℤ × ℤ → ℂ)
    (w_f : ℕ → ℕ → ι → ν → ℝ → ℂ)
    (B W_max TV_max L₁_max L₂_max : ℕ → ℕ → ℝ) (L M_a : ℕ)
    (hQ : ∀ p ∈ Q_pairs, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2)
    (hB : ∀ p ∈ Q_pairs, 0 ≤ B p.1 p.2)
    (hW_max : ∀ p ∈ Q_pairs, 0 ≤ W_max p.1 p.2)
    (hTV_nn : ∀ p ∈ Q_pairs, 0 ≤ TV_max p.1 p.2)
    (hL₁_nn : ∀ p ∈ Q_pairs, 0 ≤ L₁_max p.1 p.2)
    (hL₂_nn : ∀ p ∈ Q_pairs, 0 ≤ L₂_max p.1 p.2)
    (hbox : ∀ p ∈ Q_pairs, ∀ u ∈ U_set p.1 p.2, ∀ f ∈ F,
      a₁ p.1 p.2 f u < b₁ p.1 p.2 f u ∧ a₂ p.1 p.2 f u < b₂ p.1 p.2 f u ∧
      (((b₁ p.1 p.2 f u - a₁ p.1 p.2 f u).toNat : ℕ) : ℝ) ≤ L₁_max p.1 p.2 ∧
      (((b₂ p.1 p.2 f u - a₂ p.1 p.2 f u).toNat : ℕ) : ℝ) ≤ L₂_max p.1 p.2)
    (hw_bd : ∀ p ∈ Q_pairs, ∀ β ∈ Set.Icc (-B p.1 p.2) (B p.1 p.2),
      ∀ u ∈ U_set p.1 p.2, ∀ f ∈ F, ‖w_f p.1 p.2 f u β‖ ≤ W_max p.1 p.2)
    (hTV_bd : ∀ p ∈ Q_pairs, ∀ β ∈ Set.Icc (-B p.1 p.2) (B p.1 p.2),
      ∀ u ∈ U_set p.1 p.2, ∀ f ∈ F,
      let lo₁ := a₁ p.1 p.2 f u
      let hi₁ := b₁ p.1 p.2 f u
      let lo₂ := a₂ p.1 p.2 f u
      let hi₂ := b₂ p.1 p.2 f u
      (‖W p.1 p.2 f u β (hi₁ - 1, hi₂ - 1)‖ +
          ∑ k₁ ∈ Finset.Ico lo₁ (hi₁ - 1),
            ‖W p.1 p.2 f u β (k₁ + 1, hi₂ - 1) - W p.1 p.2 f u β (k₁, hi₂ - 1)‖) +
        ∑ k₂ ∈ Finset.Ico lo₂ (hi₂ - 1),
          (‖W p.1 p.2 f u β (hi₁ - 1, k₂ + 1) - W p.1 p.2 f u β (hi₁ - 1, k₂)‖ +
            ∑ k₁ ∈ Finset.Ico lo₁ (hi₁ - 1),
              ‖(W p.1 p.2 f u β (k₁ + 1, k₂ + 1) - W p.1 p.2 f u β (k₁ + 1, k₂)) -
                (W p.1 p.2 f u β (k₁, k₂ + 1) - W p.1 p.2 f u β (k₁, k₂))‖) ≤
        TV_max p.1 p.2)
    (hdiff : ∀ f ∈ F, ∀ f' ∈ F, (a f' - a f).natAbs ≤ L)
    (hmult : ∀ a₀ : ℤ, (F.filter (fun f ↦ a f = a₀)).card ≤ M_a)
    (hint : ∀ p ∈ Q_pairs,
      IntervalIntegrable
        (fun β ↦ ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
          ‖∑ u ∈ U_set p.1 p.2, ∑ f ∈ F,
            w_f p.1 p.2 f u β * addCharMod (p.1 * p.2) (-(r : ℤ) * a f) *
              ∑ xy ∈ Finset.Ico (a₁ p.1 p.2 f u) (b₁ p.1 p.2 f u) ×ˢ
                  Finset.Ico (a₂ p.1 p.2 f u) (b₂ p.1 p.2 f u),
                W p.1 p.2 f u β xy *
                  addCharMod p.1 ((r : ℤ) * (p.2 : ℤ) *
                    (A f * xy.1 ^ 2 + 2 * B_f f * xy.1 * xy.2 + C_f f * xy.2 ^ 2))‖ ^ 2)
        MeasureTheory.volume (-B p.1 p.2) (B p.1 p.2)) :
    let S := fun q₀ u₀ f u ↦
      Finset.Ico (a₁ q₀ u₀ f u) (b₁ q₀ u₀ f u) ×ˢ Finset.Ico (a₂ q₀ u₀ f u) (b₂ q₀ u₀ f u)
    let Λ_max := fun q₀ u₀ ↦ W_max q₀ u₀ * TV_max q₀ u₀ * (L₁_max q₀ u₀ * L₂_max q₀ u₀)
    ∑ p ∈ Q_pairs,
      ∫ β in (-B p.1 p.2)..(B p.1 p.2),
        ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
          ‖∑ u ∈ U_set p.1 p.2, ∑ f ∈ F,
            w_f p.1 p.2 f u β * addCharMod (p.1 * p.2) (-(r : ℤ) * a f) *
              ∑ xy ∈ S p.1 p.2 f u, W p.1 p.2 f u β xy *
                addCharMod p.1 ((r : ℤ) * (p.2 : ℤ) *
                  (A f * xy.1 ^ 2 + 2 * B_f f * xy.1 * xy.2 + C_f f * xy.2 ^ 2))‖ ^ 2 ≤
      ∑ p ∈ Q_pairs,
        2 * B p.1 p.2 * ((U_set p.1 p.2).card : ℝ) ^ 2 * Λ_max p.1 p.2 ^ 2 *
          (F.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) ^ 5 *
          ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ)) := by
  intro S Λ_max
  refine thm_9_1_incomplete_dyadic_integral_bound Q_pairs U_set F A B_f C_f a S W w_f B Λ_max
    L M_a hQ hB ?_ ?_ hdiff hmult hint
  · intro p hp
    dsimp only [Λ_max]
    have := hW_max p hp
    have := hTV_nn p hp
    have := hL₁_nn p hp
    have := hL₂_nn p hp
    positivity
  · intro p hp β hβ u hu f hf n m hn hm
    rcases hQ p hp with ⟨hq₀, _, _⟩
    rcases hbox p hp u hu f hf with ⟨ha₁, ha₂, hL₁, hL₂⟩
    have hbox_bd := addCharMod_box_incomplete_bound hq₀ ha₁ ha₂ (W p.1 p.2 f u β) n m hn hm
    have hB₁_le : (if n = 0 then (((b₁ p.1 p.2 f u - a₁ p.1 p.2 f u).toNat : ℕ) : ℝ)
        else min (((b₁ p.1 p.2 f u - a₁ p.1 p.2 f u).toNat : ℕ) : ℝ) ((p.1 : ℝ) / 2)) ≤
        L₁_max p.1 p.2 := by
      split_ifs
      · exact hL₁
      · exact (min_le_left _ _).trans hL₁
    have hB₂_le : (if m = 0 then (((b₂ p.1 p.2 f u - a₂ p.1 p.2 f u).toNat : ℕ) : ℝ)
        else min (((b₂ p.1 p.2 f u - a₂ p.1 p.2 f u).toNat : ℕ) : ℝ) ((p.1 : ℝ) / 2)) ≤
        L₂_max p.1 p.2 := by
      split_ifs
      · exact hL₂
      · exact (min_le_left _ _).trans hL₂
    have hB₁_nn : 0 ≤ (if n = 0 then (((b₁ p.1 p.2 f u - a₁ p.1 p.2 f u).toNat : ℕ) : ℝ)
        else min (((b₁ p.1 p.2 f u - a₁ p.1 p.2 f u).toNat : ℕ) : ℝ) ((p.1 : ℝ) / 2)) := by
      split_ifs <;> positivity
    have hTV_le := hTV_bd p hp β hβ u hu f hf
    have hsum_le : ‖∑ xy ∈ S p.1 p.2 f u, W p.1 p.2 f u β xy *
          addCharMod p.1 (-((n : ℤ) * xy.1) - (m : ℤ) * xy.2)‖ ≤
        TV_max p.1 p.2 * (L₁_max p.1 p.2 * L₂_max p.1 p.2) := by
      refine hbox_bd.trans ?_
      exact mul_le_mul hTV_le (mul_le_mul hB₁_le hB₂_le (by split_ifs <;> positivity)
        (hL₁_nn p hp)) (by positivity) (hTV_nn p hp)
    rw [norm_mul]
    calc ‖w_f p.1 p.2 f u β‖ * ‖∑ xy ∈ S p.1 p.2 f u, W p.1 p.2 f u β xy *
            addCharMod p.1 (-((n : ℤ) * xy.1) - (m : ℤ) * xy.2)‖
        ≤ W_max p.1 p.2 * (TV_max p.1 p.2 * (L₁_max p.1 p.2 * L₂_max p.1 p.2)) :=
          mul_le_mul (hw_bd p hp β hβ u hu f hf) hsum_le (norm_nonneg _) (hW_max p hp)
      _ = Λ_max p.1 p.2 := by dsimp only [Λ_max]; ring

/-- **Section 8 Integrated Dyadic Dispersion Bound with Oscillatory Integral Weights**:
specializes `dispersion_dyadic_integral_bound` to weights given by Archimedean oscillatory
integrals `w(q₀, u₀, f, β) = ∫ y in lo..hi, g y * e(β ψ(y))`, discharging `hW` via
`oscillatoryIntegral_trivial_bound` from the interval length bound `L_int` and amplitude
bound `M_g`. -/
theorem dispersion_dyadic_oscillatory_integral_bound {ι : Type*}
    (Q_pairs : Finset (ℕ × ℕ)) (F : Finset ι)
    (A B_f C_f a n m : ι → ℤ)
    (lo hi : ℕ → ℕ → ι → ℝ)
    (g : ℕ → ℕ → ι → ℝ → ℝ → ℂ)
    (ψ : ℕ → ℕ → ι → ℝ → ℝ)
    (B L_int M_g : ℕ → ℕ → ℝ) (L M_a : ℕ)
    (hQ : ∀ p ∈ Q_pairs, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2)
    (hB : ∀ p ∈ Q_pairs, 0 ≤ B p.1 p.2)
    (hL_nn : ∀ p ∈ Q_pairs, 0 ≤ L_int p.1 p.2)
    (hM_nn : ∀ p ∈ Q_pairs, 0 ≤ M_g p.1 p.2)
    (hdom : ∀ p ∈ Q_pairs, ∀ f ∈ F,
      lo p.1 p.2 f ≤ hi p.1 p.2 f ∧ hi p.1 p.2 f - lo p.1 p.2 f ≤ L_int p.1 p.2)
    (hg_cont : ∀ p ∈ Q_pairs, ∀ β ∈ Set.Icc (-B p.1 p.2) (B p.1 p.2), ∀ f ∈ F,
      ContinuousOn (g p.1 p.2 f β) (Set.Icc (lo p.1 p.2 f) (hi p.1 p.2 f)))
    (hψ_cont : ∀ p ∈ Q_pairs, ∀ f ∈ F,
      ContinuousOn (ψ p.1 p.2 f) (Set.Icc (lo p.1 p.2 f) (hi p.1 p.2 f)))
    (hg_bd : ∀ p ∈ Q_pairs, ∀ β ∈ Set.Icc (-B p.1 p.2) (B p.1 p.2), ∀ f ∈ F,
      ∀ y ∈ Set.Icc (lo p.1 p.2 f) (hi p.1 p.2 f), ‖g p.1 p.2 f β y‖ ≤ M_g p.1 p.2)
    (hdiff : ∀ f ∈ F, ∀ f' ∈ F, (a f' - a f).natAbs ≤ L)
    (hmult : ∀ a₀ : ℤ, (F.filter (fun f ↦ a f = a₀)).card ≤ M_a)
    (hint : ∀ p ∈ Q_pairs,
      IntervalIntegrable
        (fun β ↦ ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
          ‖∑ f ∈ F,
            (∫ y in (lo p.1 p.2 f)..(hi p.1 p.2 f),
              g p.1 p.2 f β y *
                Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ψ p.1 p.2 f y : ℂ))) *
              expSumQuad (A f) (B_f f) (C_f f) p.1 ((r : ℤ) * (p.2 : ℤ)) (n f) (m f) *
              addCharMod (p.1 * p.2) (-(r : ℤ) * a f)‖ ^ 2)
        MeasureTheory.volume (-B p.1 p.2) (B p.1 p.2)) :
    let w := fun q₀ u₀ f β ↦
      ∫ y in (lo q₀ u₀ f)..(hi q₀ u₀ f),
        g q₀ u₀ f β y *
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ψ q₀ u₀ f y : ℂ))
    let W_max := fun q₀ u₀ ↦ L_int q₀ u₀ * M_g q₀ u₀
    ∑ p ∈ Q_pairs,
      ∫ β in (-B p.1 p.2)..(B p.1 p.2),
        ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
          ‖∑ f ∈ F, w p.1 p.2 f β *
            expSumQuad (A f) (B_f f) (C_f f) p.1 ((r : ℤ) * (p.2 : ℤ)) (n f) (m f) *
            addCharMod (p.1 * p.2) (-(r : ℤ) * a f)‖ ^ 2 ≤
      ∑ p ∈ Q_pairs,
        2 * B p.1 p.2 * W_max p.1 p.2 ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) *
          ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ)) := by
  intro w W_max
  refine dispersion_dyadic_integral_bound Q_pairs F A B_f C_f a n m w B W_max L M_a
    hQ hB ?_ ?_ hdiff hmult hint
  · intro p hp
    dsimp only [W_max]
    exact mul_nonneg (hL_nn p hp) (hM_nn p hp)
  · intro p hp β hβ f hf
    rcases hdom p hp f hf with ⟨hlo_hi, hlen⟩
    have htriv := oscillatoryIntegral_trivial_bound (β := β) hlo_hi (hM_nn p hp)
      (hg_cont p hp β hβ f hf) (hψ_cont p hp f hf) (hg_bd p hp β hβ f hf)
    calc ‖w p.1 p.2 f β‖
        ≤ (hi p.1 p.2 f - lo p.1 p.2 f) * M_g p.1 p.2 := htriv
      _ ≤ L_int p.1 p.2 * M_g p.1 p.2 := mul_le_mul_of_nonneg_right hlen (hM_nn p hp)

/-- **Section 7.1 `I_{Q_0}` Dispersion Bound from Quadratic Oscillatory Integrals & Squarefree
Local Exponential Sums**: specializes `thm_7_1_IQ0_from_prop_7_2` by discharging `hfu`
via `cJ_quadratic_prop_7_2_bound` and `lemma_5_7_squarefree` (`pairExpSum`). -/
theorem thm_7_1_IQ0_from_quadratic_squarefree {ι : Type*}
    (Q₀ U_nat : ℕ) (R : ℕ → ℕ → ℝ → ℂ) (B : ℕ → ℝ)
    (U_set : ℕ → Finset ℕ) (F_set : Finset ι)
    (Rhat_fu : ℕ → ℕ → ℕ → ι → ℝ → ℂ)
    (C_box C_J C_S C_F N K₀ T Tdelta1 : ℝ)
    (hC_box : 0 ≤ C_box) (hC_J : 0 ≤ C_J) (hC_S : 0 ≤ C_S) (hC_F : 0 ≤ C_F)
    (hT : 0 < T) (hTdelta : 0 ≤ Tdelta1) (hN : 0 < N) (hK₀ : 0 < K₀)
    (hB : ∀ q ∈ Finset.Ico 1 Q₀, K₀ / N ≤ B q)
    (hU_sub : ∀ q ∈ Finset.Ico 1 Q₀, U_set q ⊆ Finset.Ico 1 (U_nat + 1))
    (hF_card : (F_set.card : ℝ) ≤ C_F * T * Tdelta1)
    (hR_eq : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ β ∈ Set.Icc (-B q) (B q),
      R q r β = ∑ u ∈ U_set q, ∑ f ∈ F_set, Rhat_fu q r u f β)
    (hR_int_in : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) MeasureTheory.volume (-K₀ / N) (K₀ / N))
    (hR_int_pos : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) MeasureTheory.volume (K₀ / N) (B q))
    (hR_int_neg : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) MeasureTheory.volume (-B q) (-K₀ / N))
    (hquad : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ u ∈ U_set q, ∃ q₀ u₀ : ℕ, 1 ≤ q₀ ∧ 1 ≤ u₀ ∧ u ^ 2 * q₀ = u₀ * q ∧
        Odd q₀ ∧ Squarefree q₀ ∧
        ∀ f ∈ F_set, ∀ β ∈ Set.Icc (-B q) (B q),
          ∃ (A B_c C a A' B' C' a' u_mod : ℤ) (nm_box : Finset (ℤ × ℤ))
            (lo hi A_int B_int C_int M M' lam : ℝ) (g g' : ℝ → ℂ),
            Nat.Coprime u_mod.natAbs q₀ ∧ Nat.Coprime C.natAbs q₀ ∧
            Nat.Coprime C'.natAbs q₀ ∧ Nat.Coprime (a' - a).natAbs q₀ ∧
            (∀ p : ℕ, p.Prime → p ∣ q₀ →
              (((a : ZMod p) = 0) ↔ (((A * C - B_c ^ 2 : ℤ) : ZMod p) = 0))) ∧
            (∀ p : ℕ, p.Prime → p ∣ q₀ →
              (((a' : ZMod p) = 0) ↔ (((A' * C' - B' ^ 2 : ℤ) : ZMod p) = 0))) ∧
            lo ≤ hi ∧ 0 ≤ M ∧ 0 ≤ M' ∧ 0 < lam ∧
            (∀ y ∈ Set.Icc lo hi, HasDerivAt g (g' y) y) ∧
            ContinuousOn g' (Set.Icc lo hi) ∧
            (∀ y ∈ Set.Icc lo hi, ‖g y‖ ≤ M) ∧
            (∀ y ∈ Set.Icc lo hi, ‖g' y‖ ≤ M') ∧
            (∀ y ∈ Set.Icc lo hi, lam ≤ |2 * A_int * y + B_int|) ∧
            (nm_box.card : ℝ) ≤ C_box * (u : ℝ) ^ 2 ∧
            (2 : ℝ) ^ q₀.primeFactors.card *
              ((Nat.gcd (a ^ 2).natAbs q₀ * Nat.gcd (a' ^ 2).natAbs q₀ : ℝ) ^ (1 / 2 : ℝ)) ≤
              C_S ∧
            max ((hi - lo) * M * (K₀ / N))
              ((2 * M / lam + (hi - lo) *
                (M' / lam + M * (2 * |A_int|) / lam ^ 2)) / (2 * Real.pi)) ≤ C_J ∧
            ‖Rhat_fu q r u f β‖ ≤
              (1 / (u : ℝ) ^ 2) * ∑ nm ∈ nm_box,
                ‖(1 / (T : ℂ)) * ∫ y in lo..hi, g y * Complex.exp (2 * Real.pi * Complex.I *
                  (β : ℂ) * ((A_int * y ^ 2 + B_int * y + C_int : ℝ) : ℂ))‖ *
                ‖pairExpSum q₀ q₀ A B_c C a A' B' C' a' nm.1 nm.2 nm.1 nm.2 u_mod‖) :
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-K₀ / N)..(K₀ / N), ‖R q r β‖ ^ 2) +
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (K₀ / N)..(B q), ‖R q r β‖ ^ 2) +
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-B q)..(-K₀ / N), ‖R q r β‖ ^ 2) ≤
      4 * (C_box * C_J * C_S * C_F) ^ 2 * (Q₀ : ℝ) * (U_nat : ℝ) ^ 4 *
        (N / K₀) * Tdelta1 ^ 2 := by
  refine thm_7_1_IQ0_from_prop_7_2 Q₀ U_nat R B U_set F_set Rhat_fu
    C_box C_J C_S C_F N K₀ T Tdelta1 hC_box hC_J hC_S hC_F hN hK₀ hT hTdelta
    hB hU_sub hF_card hR_eq hR_int_in hR_int_pos hR_int_neg ?_
  intro q hq r hr u hu
  rcases hquad q hq r hr u hu with
    ⟨q₀, u₀, hq₀, hu₀, hrel, hq₀_odd, hq₀_sf, hrest⟩
  refine ⟨q₀, u₀, hq₀, hu₀, hrel, fun f hf β hβ ↦ ?_⟩
  rcases hrest f hf β hβ with
    ⟨A, B_c, C, a, A', B', C', a', u_mod, nm_box, lo, hi, A_int, B_int, C_int, M, M', lam,
      g, g', hu_cop, hC_cop, hC'_cop, ha_diff, hdet, hdet', hlo_hi, hM, hM', hlam,
      hg_deriv, hg'_cont, hg_bd, hg'_bd, hψ'_lb, hbox_le, hCS_le, hCJ_le, hrepr⟩
  let cJ_val : ℂ := (1 / (T : ℂ)) * ∫ y in lo..hi, g y * Complex.exp
    (2 * Real.pi * Complex.I * (β : ℂ) * ((A_int * y ^ 2 + B_int * y + C_int : ℝ) : ℂ))
  refine ⟨nm_box, fun _ ↦ cJ_val,
    fun nm ↦ pairExpSum q₀ q₀ A B_c C a A' B' C' a' nm.1 nm.2 nm.1 nm.2 u_mod,
    hrepr, hbox_le, ?_, ?_, ?_⟩
  · intro nm _
    have h57 := lemma_5_7_squarefree hq₀ hq₀_odd hq₀_sf A B_c C a A' B' C' a'
      nm.1 nm.2 nm.1 nm.2 u_mod hu_cop hC_cop hC'_cop ha_diff hdet hdet'
    have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
    have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
    have hpow_le : (q₀ : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 1 / Real.sqrt (q₀ : ℝ) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hq₀_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hq₀_ge1 (by norm_num)
    have h57_sqrt := h57.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    calc ‖pairExpSum q₀ q₀ A B_c C a A' B' C' a' nm.1 nm.2 nm.1 nm.2 u_mod‖
        ≤ ((2 : ℝ) ^ q₀.primeFactors.card *
            ((Nat.gcd (a ^ 2).natAbs q₀ *
              Nat.gcd (a' ^ 2).natAbs q₀ : ℝ) ^ (1 / 2 : ℝ))) *
            (1 / Real.sqrt (q₀ : ℝ)) := h57_sqrt
      _ ≤ C_S * (1 / Real.sqrt (q₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hCS_le (by positivity)
      _ = C_S / Real.sqrt (q₀ : ℝ) := by ring
  · intro nm _
    have hcJ := cJ_quadratic_prop_7_2_bound (a := lo) (b := hi) (A := A_int) (B := B_int)
      (C := C_int) hlo_hi hM hM' hlam hN hK₀ hT hg_deriv hg'_cont hg_bd hg'_bd hψ'_lb
    calc ‖cJ_val‖
        ≤ max ((hi - lo) * M * (K₀ / N))
            ((2 * M / lam + (hi - lo) *
              (M' / lam + M * (2 * |A_int|) / lam ^ 2)) / (2 * Real.pi)) * (N / K₀) / T := hcJ.1 β
      _ ≤ C_J * (N / K₀) / T := by gcongr
  · intro hβ0 nm _
    have hcJ := cJ_quadratic_prop_7_2_bound (a := lo) (b := hi) (A := A_int) (B := B_int)
      (C := C_int) hlo_hi hM hM' hlam hN hK₀ hT hg_deriv hg'_cont hg_bd hg'_bd hψ'_lb
    calc ‖cJ_val‖
        ≤ max ((hi - lo) * M * (K₀ / N))
            ((2 * M / lam + (hi - lo) *
              (M' / lam + M * (2 * |A_int|) / lam ^ 2)) / (2 * Real.pi)) / (|β| * T) :=
          hcJ.2 β hβ0
      _ ≤ C_J / (|β| * T) := by gcongr

/-- **Three-Regime Farey-Spike Minor-Arc $L^2$ Bound**:
combines `minorArc_fareySpike_L2_le` with a three-regime pointwise domination
$\|(1 - \mathcal{M}(\theta)) \widehat{\mathcal{R}_N}(\theta)\| \le
  \|E_{\mathrm{lo}}(\theta)\| + \|E_{\mathrm{mid}}(\theta)\| + \|E_{\mathrm{hi}}(\theta)\|$
on $[0, 1]$ to bound the minor-arc $L^2$ energy by
$$3 \left(\int_0^1 \|E_{\mathrm{lo}}\|^2 + \int_0^1 \|E_{\mathrm{mid}}\|^2 +
  \int_0^1 \|E_{\mathrm{hi}}\|^2\right).$$ -/
theorem minorArc_fareySpike_three_regime_L2_le (Q₀ : ℕ) (N K₀ : ℝ)
    (Rhat E_lo E_mid E_hi : ℝ → ℂ) (hRhat : Continuous Rhat) (S : Finset ℤ)
    (hInt_lo : IntervalIntegrable (fun θ ↦ ‖E_lo θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_mid : IntervalIntegrable (fun θ ↦ ‖E_mid θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_hi : IntervalIntegrable (fun θ ↦ ‖E_hi θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hdom : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 - fareySpike Q₀ N K₀ θ) * Rhat θ‖ ≤ ‖E_lo θ‖ + ‖E_mid θ‖ + ‖E_hi θ‖) :
    ∑ n ∈ S, ‖minorArcTerm (fareySpike Q₀ N K₀) Rhat n‖ ^ 2 ≤
      3 * ((∫ θ in (0 : ℝ)..1, ‖E_lo θ‖ ^ 2) +
           (∫ θ in (0 : ℝ)..1, ‖E_mid θ‖ ^ 2) +
           (∫ θ in (0 : ℝ)..1, ‖E_hi θ‖ ^ 2)) := by
  have h1 : Continuous (fun θ : ℝ ↦ (1 - fareySpike Q₀ N K₀ θ) * Rhat θ) :=
    (continuous_const.sub (fareySpike_continuous Q₀ N K₀)).mul hRhat
  have hE_sq : IntervalIntegrable
      (fun θ ↦ ‖(1 - fareySpike Q₀ N K₀ θ) * Rhat θ‖ ^ 2) MeasureTheory.volume 0 1 :=
    (h1.norm.pow 2).intervalIntegrable 0 1
  have hR_int : IntervalIntegrable
      (fun θ ↦ 3 * (‖E_lo θ‖ ^ 2 + ‖E_mid θ‖ ^ 2 + ‖E_hi θ‖ ^ 2)) MeasureTheory.volume 0 1 :=
    ((hInt_lo.add hInt_mid).add hInt_hi).const_mul 3
  have hmono :
      ∫ θ in (0 : ℝ)..1, ‖1 - fareySpike Q₀ N K₀ θ‖ ^ 2 * ‖Rhat θ‖ ^ 2 ≤
        ∫ θ in (0 : ℝ)..1, 3 * (‖E_lo θ‖ ^ 2 + ‖E_mid θ‖ ^ 2 + ‖E_hi θ‖ ^ 2) := by
    have heq : (fun θ : ℝ ↦ ‖1 - fareySpike Q₀ N K₀ θ‖ ^ 2 * ‖Rhat θ‖ ^ 2) =
        (fun θ : ℝ ↦ ‖(1 - fareySpike Q₀ N K₀ θ) * Rhat θ‖ ^ 2) := by
      ext θ
      rw [norm_mul, mul_pow]
    rw [heq]
    refine intervalIntegral.integral_mono_on (by norm_num) hE_sq hR_int ?_
    intro θ hθ
    have hd := hdom θ hθ
    have ha : 0 ≤ ‖E_lo θ‖ := norm_nonneg _
    have hb : 0 ≤ ‖E_mid θ‖ := norm_nonneg _
    have hc : 0 ≤ ‖E_hi θ‖ := norm_nonneg _
    have hsq1 : ‖(1 - fareySpike Q₀ N K₀ θ) * Rhat θ‖ ^ 2 ≤
        (‖E_lo θ‖ + ‖E_mid θ‖ + ‖E_hi θ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd 2
    have hsq2 : (‖E_lo θ‖ + ‖E_mid θ‖ + ‖E_hi θ‖) ^ 2 ≤
        3 * (‖E_lo θ‖ ^ 2 + ‖E_mid θ‖ ^ 2 + ‖E_hi θ‖ ^ 2) := by
      nlinarith [sq_nonneg (‖E_lo θ‖ - ‖E_mid θ‖), sq_nonneg (‖E_mid θ‖ - ‖E_hi θ‖),
        sq_nonneg (‖E_hi θ‖ - ‖E_lo θ‖)]
    exact hsq1.trans hsq2
  have hlin :
      ∫ θ in (0 : ℝ)..1, 3 * (‖E_lo θ‖ ^ 2 + ‖E_mid θ‖ ^ 2 + ‖E_hi θ‖ ^ 2) =
        3 * ((∫ θ in (0 : ℝ)..1, ‖E_lo θ‖ ^ 2) +
             (∫ θ in (0 : ℝ)..1, ‖E_mid θ‖ ^ 2) +
             (∫ θ in (0 : ℝ)..1, ‖E_hi θ‖ ^ 2)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hInt_lo.add hInt_mid) hInt_hi,
      intervalIntegral.integral_add hInt_lo hInt_mid]
  exact (minorArc_fareySpike_L2_le Q₀ N K₀ Rhat hRhat S).trans (hmono.trans_eq hlin)

/-- **Exceptional-Set Bound for the Explicit Farey-Spike Circle Method**:
for an admissible set `adm : Finset ℕ` on which the major-arc term satisfies
`L_min ≤ (majorArcTerm (fareySpike Q₀ N K₀) Rhat n).re` (`0 < L_min`) and the three-regime
minor-arc energy satisfies `3 * (I_lo + I_mid + I_hi) ≤ B_E`, the exceptional subset
`Z = {n ∈ adm | (fourierCoeffUnit Rhat n).re ≤ 0}` satisfies
$$|Z| \le \frac{B_E}{L_{\min}^2}.$$ -/
theorem fareySpike_exceptional_set_bound (Q₀ : ℕ) (N K₀ L_min B_E : ℝ)
    (hL_min : 0 < L_min)
    (Rhat E_lo E_mid E_hi : ℝ → ℂ) (hRhat : Continuous Rhat) (adm : Finset ℕ)
    (hInt_lo : IntervalIntegrable (fun θ ↦ ‖E_lo θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_mid : IntervalIntegrable (fun θ ↦ ‖E_mid θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_hi : IntervalIntegrable (fun θ ↦ ‖E_hi θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hdom : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 - fareySpike Q₀ N K₀ θ) * Rhat θ‖ ≤ ‖E_lo θ‖ + ‖E_mid θ‖ + ‖E_hi θ‖)
    (hM_lb : ∀ n ∈ adm, L_min ≤ (majorArcTerm (fareySpike Q₀ N K₀) Rhat (n : ℤ)).re)
    (hE_ub : 3 * ((∫ θ in (0 : ℝ)..1, ‖E_lo θ‖ ^ 2) +
        (∫ θ in (0 : ℝ)..1, ‖E_mid θ‖ ^ 2) +
        (∫ θ in (0 : ℝ)..1, ‖E_hi θ‖ ^ 2)) ≤ B_E) :
    ((adm.filter (fun n : ℕ ↦ (fourierCoeffUnit Rhat (n : ℤ)).re ≤ 0)).card : ℝ) ≤
      B_E / L_min ^ 2 := by
  let Z := adm.filter (fun n : ℕ ↦ (fourierCoeffUnit Rhat (n : ℤ)).re ≤ 0)
  let SZ : Finset ℤ := Z.image (fun n : ℕ ↦ (n : ℤ))
  have hcard_eq : SZ.card = Z.card :=
    Finset.card_image_of_injective Z Nat.cast_injective
  have hL2 := (minorArc_fareySpike_three_regime_L2_le Q₀ N K₀ Rhat E_lo E_mid E_hi
    hRhat SZ hInt_lo hInt_mid hInt_hi hdom).trans hE_ub
  have hpt_lb : ∀ k ∈ SZ, L_min ^ 2 ≤ ‖minorArcTerm (fareySpike Q₀ N K₀) Rhat k‖ ^ 2 := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨n, hn, rfl⟩
    have hn_mem := Finset.mem_filter.mp hn
    have hdecomp := congrArg Complex.re
      (circleMethod_fareySpike_decomp Q₀ N K₀ Rhat hRhat (n : ℤ))
    rw [Complex.add_re] at hdecomp
    have hM := hM_lb n hn_mem.1
    have hR0 : (fourierCoeffUnit Rhat (n : ℤ)).re ≤ 0 := hn_mem.2
    have hE_neg : (minorArcTerm (fareySpike Q₀ N K₀) Rhat (n : ℤ)).re ≤ -L_min := by linarith
    have hL_le_abs : L_min ≤ |(minorArcTerm (fareySpike Q₀ N K₀) Rhat (n : ℤ)).re| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hL_le_norm : L_min ≤ ‖minorArcTerm (fareySpike Q₀ N K₀) Rhat (n : ℤ)‖ :=
      hL_le_abs.trans (Complex.abs_re_le_norm _)
    exact pow_le_pow_left₀ hL_min.le hL_le_norm 2
  have hsum_lb : (Z.card : ℝ) * L_min ^ 2 ≤
      ∑ k ∈ SZ, ‖minorArcTerm (fareySpike Q₀ N K₀) Rhat k‖ ^ 2 := by
    calc (Z.card : ℝ) * L_min ^ 2
        = (SZ.card : ℝ) * L_min ^ 2 := by rw [hcard_eq]
      _ = ∑ _k ∈ SZ, L_min ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ SZ, ‖minorArcTerm (fareySpike Q₀ N K₀) Rhat k‖ ^ 2 :=
          Finset.sum_le_sum hpt_lb
  have hL2_pos : 0 < L_min ^ 2 := sq_pos_of_pos hL_min
  exact (le_div_iff₀ hL2_pos).mpr (hsum_lb.trans hL2)

/-- If the minor-arc energy bound `B_E < L_min ^ 2`, then every `n ∈ adm` has
`0 < (fourierCoeffUnit Rhat (n : ℤ)).re` (no exceptional integers in `adm`). -/
theorem fareySpike_all_represented_of_energy_lt (Q₀ : ℕ) (N K₀ L_min B_E : ℝ)
    (hL_min : 0 < L_min) (hBE_lt : B_E < L_min ^ 2)
    (Rhat E_lo E_mid E_hi : ℝ → ℂ) (hRhat : Continuous Rhat) (adm : Finset ℕ)
    (hInt_lo : IntervalIntegrable (fun θ ↦ ‖E_lo θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_mid : IntervalIntegrable (fun θ ↦ ‖E_mid θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_hi : IntervalIntegrable (fun θ ↦ ‖E_hi θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hdom : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 - fareySpike Q₀ N K₀ θ) * Rhat θ‖ ≤ ‖E_lo θ‖ + ‖E_mid θ‖ + ‖E_hi θ‖)
    (hM_lb : ∀ n ∈ adm, L_min ≤ (majorArcTerm (fareySpike Q₀ N K₀) Rhat (n : ℤ)).re)
    (hE_ub : 3 * ((∫ θ in (0 : ℝ)..1, ‖E_lo θ‖ ^ 2) +
        (∫ θ in (0 : ℝ)..1, ‖E_mid θ‖ ^ 2) +
        (∫ θ in (0 : ℝ)..1, ‖E_hi θ‖ ^ 2)) ≤ B_E) :
    ∀ n ∈ adm, 0 < (fourierCoeffUnit Rhat (n : ℤ)).re := by
  have hexc := fareySpike_exceptional_set_bound Q₀ N K₀ L_min B_E hL_min
    Rhat E_lo E_mid E_hi hRhat adm hInt_lo hInt_mid hInt_hi hdom hM_lb hE_ub
  have hlt1 :
      ((adm.filter (fun n : ℕ ↦ (fourierCoeffUnit Rhat (n : ℤ)).re ≤ 0)).card : ℝ) < 1 := by
    have hdiv_lt : B_E / L_min ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hL_min)).mpr hBE_lt
    linarith
  have hcard0 : (adm.filter (fun n : ℕ ↦ (fourierCoeffUnit Rhat (n : ℤ)).re ≤ 0)).card = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤
        ((adm.filter (fun n : ℕ ↦ (fourierCoeffUnit Rhat (n : ℤ)).re ≤ 0)).card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hne
    linarith
  intro n hn
  by_contra hle
  push Not at hle
  have hmem : n ∈ adm.filter (fun n : ℕ ↦ (fourierCoeffUnit Rhat (n : ℤ)).re ≤ 0) :=
    Finset.mem_filter.mpr ⟨hn, hle⟩
  rw [Finset.card_eq_zero] at hcard0
  rw [hcard0] at hmem
  exact Finset.notMem_empty n hmem

/-- Orthogonality of characters on $[0, 1]$: for $k \in \mathbb{Z}$,
$\int_0^1 \exp(2\pi i k \theta)\,d\theta = [k = 0]$. -/
private lemma integral_exp_two_pi_I_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hc : 2 * Real.pi * Complex.I * (k : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hk
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) /
            (2 * Real.pi * Complex.I * (k : ℂ)))
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))
          (2 * Real.pi * Complex.I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt).const_mul (2 * Real.pi * Complex.I * (k : ℂ))
      have h2 := (Complex.hasDerivAt_exp _).comp θ h1
      exact (h2.div_const (2 * Real.pi * Complex.I * (k : ℂ))).congr_deriv (by field_simp [hc])
    have hcont : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)))
        MeasureTheory.volume 0 1 := by
      exact (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (1 : ℂ)) = 1 := by
      rw [mul_one, mul_comm (2 * Real.pi * Complex.I) (k : ℂ)]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [Complex.ofReal_one, Complex.ofReal_zero, h1]
    simp

/-- Exact representation count: the $n$-th Fourier coefficient of
$\widehat{R}(\theta) = \sum_{\gamma \in F} e(\theta \cdot n_\gamma(\gamma))$ equals
$\#\{\gamma \in F : n_\gamma(\gamma) = n\}$. -/
theorem fourierCoeffUnit_expSum_eq_card {α : Type*} (F : Finset α)
    (n_γ : α → ℤ) (n : ℤ) :
    fourierCoeffUnit
        (fun θ ↦ ∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n_γ γ : ℂ))) n =
      ((F.filter (fun γ ↦ n_γ γ = n)).card : ℂ) := by
  dsimp only [fourierCoeffUnit]
  classical
  have hrew :
      (fun θ : ℝ ↦
          (∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n_γ γ : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))) =
        (fun θ : ℝ ↦ ∑ γ ∈ F,
          Complex.exp (2 * Real.pi * Complex.I * ((n_γ γ - n : ℤ) : ℂ) * (θ : ℂ))) := by
    ext θ
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hrew]
  have hint_sum : ∀ S : Finset α,
      ∫ θ in (0 : ℝ)..1, ∑ γ ∈ S,
          Complex.exp (2 * Real.pi * Complex.I * ((n_γ γ - n : ℤ) : ℂ) * (θ : ℂ)) =
        ∑ γ ∈ S, ∫ θ in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * ((n_γ γ - n : ℤ) : ℂ) * (θ : ℂ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert γ S hγ ih =>
      simp_rw [Finset.sum_insert hγ]
      have h1 : IntervalIntegrable
          (fun θ : ℝ ↦ Complex.exp
            (2 * Real.pi * Complex.I * ((n_γ γ - n : ℤ) : ℂ) * (θ : ℂ)))
          MeasureTheory.volume 0 1 :=
        (by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp
          (2 * Real.pi * Complex.I * ((n_γ γ - n : ℤ) : ℂ) * (θ : ℂ))).intervalIntegrable
          0 1
      have h2 : IntervalIntegrable
          (fun θ : ℝ ↦ ∑ γ' ∈ S,
            Complex.exp (2 * Real.pi * Complex.I * ((n_γ γ' - n : ℤ) : ℂ) * (θ : ℂ)))
          MeasureTheory.volume 0 1 :=
        (by fun_prop : Continuous fun θ : ℝ ↦ ∑ γ' ∈ S, Complex.exp
          (2 * Real.pi * Complex.I * ((n_γ γ' - n : ℤ) : ℂ) * (θ : ℂ))).intervalIntegrable
          0 1
      rw [intervalIntegral.integral_add h1 h2, ih]
  rw [hint_sum]
  simp_rw [integral_exp_two_pi_I_int, sub_eq_zero, Finset.sum_boole]

/-- **Orbit Representation from Farey-Spike Minor-Arc Energy Bound**:
for $\widehat{R}(\theta) = \sum_{\gamma \in F} e(\theta \cdot n_\gamma(\gamma))$, if the
major-arc lower bound $L_{\min} \le (\mathcal{M}_n)^+$ holds on `adm` and the three-regime
minor-arc $L^2$ energy satisfies $B_E < L_{\min}^2$, then every $n \in \mathrm{adm}$ is
represented by some $\gamma \in F$ ($n_\gamma(\gamma) = n$). -/
theorem fareySpike_exists_orbit_rep_of_energy_lt {α : Type*} (F : Finset α)
    (n_γ : α → ℤ) (Q₀ : ℕ) (N K₀ L_min B_E : ℝ)
    (hL_min : 0 < L_min) (hBE_lt : B_E < L_min ^ 2)
    (E_lo E_mid E_hi : ℝ → ℂ) (adm : Finset ℕ)
    (hInt_lo : IntervalIntegrable (fun θ ↦ ‖E_lo θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_mid : IntervalIntegrable (fun θ ↦ ‖E_mid θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_hi : IntervalIntegrable (fun θ ↦ ‖E_hi θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hdom : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 - fareySpike Q₀ N K₀ θ) *
        (∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n_γ γ : ℂ)))‖ ≤
        ‖E_lo θ‖ + ‖E_mid θ‖ + ‖E_hi θ‖)
    (hM_lb : ∀ n ∈ adm,
      L_min ≤ (majorArcTerm (fareySpike Q₀ N K₀)
        (fun θ ↦ ∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n_γ γ : ℂ)))
        (n : ℤ)).re)
    (hE_ub : 3 * ((∫ θ in (0 : ℝ)..1, ‖E_lo θ‖ ^ 2) +
        (∫ θ in (0 : ℝ)..1, ‖E_mid θ‖ ^ 2) +
        (∫ θ in (0 : ℝ)..1, ‖E_hi θ‖ ^ 2)) ≤ B_E) :
    ∀ n ∈ adm, ∃ γ ∈ F, n_γ γ = (n : ℤ) := by
  let Rhat : ℝ → ℂ := fun θ ↦
    ∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n_γ γ : ℂ))
  have hRhat : Continuous Rhat := by
    dsimp only [Rhat]
    fun_prop
  have hpos := fareySpike_all_represented_of_energy_lt Q₀ N K₀ L_min B_E hL_min hBE_lt
    Rhat E_lo E_mid E_hi hRhat adm hInt_lo hInt_mid hInt_hi hdom hM_lb hE_ub
  intro n hn
  have hre_pos := hpos n hn
  have hcoeff := fourierCoeffUnit_expSum_eq_card F n_γ (n : ℤ)
  change (fourierCoeffUnit Rhat (n : ℤ)).re > 0 at hre_pos
  rw [hcoeff, Complex.natCast_re] at hre_pos
  have hcard_pos : 0 < (F.filter (fun γ ↦ n_γ γ = (n : ℤ))).card := by
    exact_mod_cast hre_pos
  rcases Finset.card_pos.mp hcard_pos with ⟨γ, hγ⟩
  exact ⟨γ, (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩

/-- **End-to-End Orbit Representation from $\mathbb{H}^3$ Ball Counting, Singular-Series Lower
Bound, and Farey-Spike Minor-Arc $L^2$ Energy**:
combines `majorArc_lower_with_fareySpike`, `h3Diag`, `archimedean_card_lower_of_h3BallCount`,
and `fareySpike_exists_orbit_rep_of_energy_lt` to conclude that every $n \in \mathrm{adm}$ is
represented as $n_\gamma(\gamma) = n$ for some $\gamma \in F$. -/
theorem fareySpike_exists_orbit_rep_from_h3Ball
    (F : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (n_γ : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℤ) (adm : Finset ℕ)
    (Q₀ : ℕ) (hQ₀ : 2 ≤ Q₀)
    (G₀ : ℕ → Type*) [∀ q, Fintype (G₀ q)] [∀ q, DecidableEq (G₀ q)]
    (coset : ∀ q, Matrix.SpecialLinearGroup (Fin 2) ℂ → G₀ q)
    (phase : ∀ q, G₀ q → ℤ) (idx : ℕ → ℕ)
    (hphase_mod : ∀ n ∈ adm, ∀ q, 1 ≤ q → q < Q₀ → ∀ γ ∈ F,
      n_γ γ - (n : ℤ) ≡ phase q (coset q γ) [ZMOD q])
    (hG₀_card : ∀ q, 1 ≤ q → q < Q₀ → Fintype.card (G₀ q) ≤ q ^ 2)
    (N K₀ R δ Θ₀ C_main C_err C_mix c_S C_val B_E : ℝ)
    (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N) (hR : 1 ≤ R)
    (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hΘ0 : 0 ≤ Θ₀) (hΘδ : Θ₀ < δ)
    (hC_main : 0 < C_main) (hC_err : 0 ≤ C_err) (hC_mix : 0 ≤ C_mix)
    (hc_S : 0 < c_S) (hC_val : 0 < C_val)
    (hidx : ∀ q, 1 ≤ q → q < Q₀ → 1 ≤ (idx q : ℝ))
    (hval_le : ∀ n ∈ adm, ∀ γ ∈ F, |((n_γ γ - (n : ℤ) : ℤ) : ℝ)| ≤ C_val * sl2NormSq γ)
    (hN_large : 5 * K₀ * C_val ≤ N)
    (herr_dom : let R_arch := Real.log (N / (5 * K₀ * C_val))
      2 * C_err * Real.exp (Θ₀ * R_arch) ≤ C_main * Real.exp (δ * R_arch))
    (H_q H_1 : ℕ → ∀ q, G₀ q → ℂ)
    (hcount_q : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ r : ℝ, 0 ≤ r →
      |(((F.filter (fun γ ↦ coset q γ = γ₀)).filter
          (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (hcount_1 : ∀ r : ℝ, 0 ≤ r →
      |((F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (hH_q : ∀ n ∈ adm, ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q,
      H_q n q γ₀ = ∑ g ∈ F.filter (fun γ ↦ coset q γ = γ₀),
        if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R
        then ((hatFuncFT (K₀ / N * ((n_γ g - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ) else 0)
    (hH_1 : ∀ n ∈ adm, ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q,
      H_1 n q γ₀ = ∑ g ∈ F,
        if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R
        then ((hatFuncFT (K₀ / N * ((n_γ g - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ) else 0)
    (hN_q : ∀ n ∈ adm, ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ η : ℝ, 0 < η → η ≤ 1 →
      (∑ g ∈ F.filter (fun γ ↦ coset q γ = γ₀),
          ((hatFuncFT (K₀ / N * ((n_γ g - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ)) =
        ∑ g ∈ F.filter (fun γ ↦ coset q γ = γ₀),
          if h3Dist (h3Act (h3Diag η * g) h3Basepoint) h3Basepoint ≤ R
          then ((hatFuncFT (K₀ / N * ((n_γ g - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ) else 0)
    (hN_1 : ∀ n ∈ adm, ∀ q, 1 ≤ q → q < Q₀ → ∀ _γ₀ : G₀ q, ∀ η : ℝ, 0 < η → η ≤ 1 →
      (∑ g ∈ F, ((hatFuncFT (K₀ / N * ((n_γ g - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ)) =
        ∑ g ∈ F,
          if h3Dist (h3Act (h3Diag η * g) h3Basepoint) h3Basepoint ≤ R
          then ((hatFuncFT (K₀ / N * ((n_γ g - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ) else 0)
    (hmix : ∀ n ∈ adm, ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ η : ℝ, 0 < η → η ≤ 1 →
      ‖H_q n q γ₀ - (1 / (idx q : ℂ)) * H_1 n q γ₀‖ ≤
        C_mix * (Real.exp R) ^ (δ - (δ - Θ₀)) * η ^ (-(10 : ℝ)))
    (hS_re : c_S ≤ (singularSeriesTrunc Q₀ G₀ phase idx).re)
    (herr : ∀ n ∈ adm,
      let C_bdry : ℝ := C_main * (Real.exp 2 + 1) * δ + 2 * C_err * Real.exp 2
      let E_coset : ℝ := (4 * C_bdry + C_mix) * (Real.exp R) ^ (δ - (δ - Θ₀) / 11)
      (Q₀ : ℝ) ^ 4 * (K₀ / N * E_coset) ≤
        (1 / 2 : ℝ) * c_S * archimedeanWeight F (fun γ ↦ ((n_γ γ - (n : ℤ) : ℤ) : ℝ)) N K₀)
    (E_lo E_mid E_hi : ℝ → ℂ)
    (hInt_lo : IntervalIntegrable (fun θ ↦ ‖E_lo θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_mid : IntervalIntegrable (fun θ ↦ ‖E_mid θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_hi : IntervalIntegrable (fun θ ↦ ‖E_hi θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hdom : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 - fareySpike Q₀ N K₀ θ) *
        (∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n_γ γ : ℂ)))‖ ≤
        ‖E_lo θ‖ + ‖E_mid θ‖ + ‖E_hi θ‖)
    (hE_ub : 3 * ((∫ θ in (0 : ℝ)..1, ‖E_lo θ‖ ^ 2) +
        (∫ θ in (0 : ℝ)..1, ‖E_mid θ‖ ^ 2) +
        (∫ θ in (0 : ℝ)..1, ‖E_hi θ‖ ^ 2)) ≤ B_E)
    (hBE_lt :
      let c_arch : ℝ := (1 / 2) * C_main * (5 * C_val) ^ (-δ) * K₀ ^ (1 - δ)
      let L_min : ℝ := (1 / 5 : ℝ) * c_S * c_arch * N ^ (δ - 1)
      B_E < L_min ^ 2) :
    ∀ n ∈ adm, ∃ γ ∈ F, n_γ γ = (n : ℤ) := by
  let c_arch : ℝ := (1 / 2) * C_main * (5 * C_val) ^ (-δ) * K₀ ^ (1 - δ)
  let L_min : ℝ := (1 / 5 : ℝ) * c_S * c_arch * N ^ (δ - 1)
  have hc_arch_pos : 0 < c_arch := by
    dsimp only [c_arch]
    have h1 : 0 < (5 * C_val) ^ (-δ) := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < K₀ ^ (1 - δ) := Real.rpow_pos_of_pos hK₀ _
    positivity
  have hL_min_pos : 0 < L_min := by
    dsimp only [L_min]
    have h1 : 0 < N ^ (δ - 1) := Real.rpow_pos_of_pos hN _
    positivity
  have hM_lb : ∀ n ∈ adm,
      L_min ≤ (majorArcTerm (fareySpike Q₀ N K₀)
        (fun θ ↦ ∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n_γ γ : ℂ)))
        (n : ℤ)).re := by
    intro n hn
    have harch : c_arch * (N / K₀) * N ^ (δ - 1) ≤
        ((F.filter (fun γ ↦ |((n_γ γ - (n : ℤ) : ℤ) : ℝ)| < N / (2 * K₀))).card : ℝ) :=
      archimedean_card_lower_of_h3BallCount F (fun γ ↦ ((n_γ γ - (n : ℤ) : ℤ) : ℝ))
        N K₀ C_val δ Θ₀ C_main C_err hN hK₀ hC_val (hval_le n hn) hN_large hcount_1 herr_dom
    have hg : ∀ (q : ℕ), 1 ≤ q → q < Q₀ → ∀ (_γ₀ : G₀ q), ∀ η : ℝ, 0 < η → η ≤ 1 →
        h3Dist (h3Act (h3Diag η) h3Basepoint) h3Basepoint ≤ η := by
      intro _ _ _ _ η hη0 _
      rw [h3Dist_h3Act_h3Diag, abs_of_pos hη0]
    have hlow := majorArc_lower_with_fareySpike F n_γ (n : ℤ) Q₀ hQ₀ G₀ coset phase idx
      (hphase_mod n hn) hG₀_card N K₀ R δ Θ₀ C_main C_err C_mix c_S c_arch
      hN hK₀ hdisj hR hδ0 hδ2 hΘ0 hΘδ hC_main.le hC_err hC_mix hc_S.le hidx
      (fun _ _ η ↦ h3Diag η) (fun _ _ η ↦ h3Diag η) (H_q n) (H_1 n)
      hg hg hcount_q (fun _ _ _ _ r hr ↦ hcount_1 r hr)
      (hH_q n hn) (hH_1 n hn) (hN_q n hn) (hN_1 n hn) (hmix n hn) hS_re harch (herr n hn)
    simpa [L_min] using hlow
  exact fareySpike_exists_orbit_rep_of_energy_lt F n_γ Q₀ N K₀ L_min B_E hL_min_pos hBE_lt
    E_lo E_mid E_hi adm hInt_lo hInt_mid hInt_hi hdom hM_lb hE_ub

/-- Global Lipschitz bound for `hatFuncFT`:
$|\hat{\mathfrak{t}}(y_1) - \hat{\mathfrak{t}}(y_2)| \le 2 \pi |y_1 - y_2|$. -/
theorem hatFuncFT_lipschitz (y₁ y₂ : ℝ) :
    |hatFuncFT y₁ - hatFuncFT y₂| ≤ 2 * Real.pi * |y₁ - y₂| := by
  have hexp_diff : ∀ a b : ℝ,
      ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
    intro a b
    have hderiv : ∀ t ∈ Set.uIcc b a,
        HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt).const_mul Complex.I
      have h2 := (Complex.hasDerivAt_exp _).comp t h1
      exact h2.congr_deriv (by ring)
    have hcont : IntervalIntegrable
        (fun u : ℝ ↦ Complex.I * Complex.exp (Complex.I * (u : ℂ))) MeasureTheory.volume b a :=
      (by fun_prop : Continuous fun u : ℝ ↦
        Complex.I * Complex.exp (Complex.I * (u : ℂ))).intervalIntegrable b a
    have heq : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
        ∫ u in b..a, Complex.I * Complex.exp (Complex.I * (u : ℂ)) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont).symm
    rw [heq]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq ?_
    · intro u _
      have hre : (Complex.I * (u : ℂ)).re = 0 := by simp
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp, hre, Real.exp_zero]
    · rw [one_mul]
  have hhat_cont : Continuous hatFunc := by
    rw [show hatFunc = fun x ↦ max 0 (min (1 + x) (1 - x)) from rfl]
    fun_prop
  have hhat_nn : ∀ x : ℝ, 0 ≤ hatFunc x := fun x ↦ by
    dsimp only [hatFunc]; exact le_max_left _ _
  have hhat_int1 : ∫ x in (-1 : ℝ)..1, hatFunc x = 1 := by
    have h0 := hatFunc_fourierTransform_pos_all 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hatFuncFT, ↓reduceIte,
      Complex.ofReal_one] at h0
    have hc := intervalIntegral.integral_ofReal
      (a := (-1 : ℝ)) (b := 1) (μ := MeasureTheory.volume) (f := hatFunc)
    rw [hc] at h0
    exact_mod_cast congrArg Complex.re h0
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ (hatFunc x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x * y₁))
      MeasureTheory.volume (-1) 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦
      (hatFunc x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x * y₁)).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ (hatFunc x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x * y₂))
      MeasureTheory.volume (-1) 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦
      (hatFunc x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x * y₂)).intervalIntegrable (-1) 1
  have hsub_eq : ((hatFuncFT y₁ - hatFuncFT y₂ : ℝ) : ℂ) =
      ∫ x in (-1 : ℝ)..1, (hatFunc x : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * x * y₁) -
          Complex.exp (2 * Real.pi * Complex.I * x * y₂)) := by
    rw [Complex.ofReal_sub, ← hatFunc_fourierTransform_pos_all y₁,
      ← hatFunc_fourierTransform_pos_all y₂, ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  have hnorm_eq : |hatFuncFT y₁ - hatFuncFT y₂| =
      ‖((hatFuncFT y₁ - hatFuncFT y₂ : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hsub_eq]
  have hint_norm : IntervalIntegrable
      (fun x : ℝ ↦ hatFunc x * (2 * Real.pi * |y₁ - y₂|)) MeasureTheory.volume (-1) 1 :=
    (hhat_cont.mul continuous_const).intervalIntegrable (-1) 1
  have hle_int :
      ‖∫ x in (-1 : ℝ)..1, (hatFunc x : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * x * y₁) -
            Complex.exp (2 * Real.pi * Complex.I * x * y₂))‖ ≤
        ∫ x in (-1 : ℝ)..1, hatFunc x * (2 * Real.pi * |y₁ - y₂|) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ hint_norm
    filter_upwards with x hx
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2⟩
    have h1 : ‖(hatFunc x : ℂ)‖ = hatFunc x := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hhat_nn x)]
    have h2 :
        ‖Complex.exp (2 * Real.pi * Complex.I * x * y₁) -
            Complex.exp (2 * Real.pi * Complex.I * x * y₂)‖ ≤
          2 * Real.pi * |y₁ - y₂| := by
      have ha : (2 * Real.pi * Complex.I * x * y₁ : ℂ) =
          Complex.I * ((2 * Real.pi * x * y₁ : ℝ) : ℂ) := by push_cast; ring
      have hb : (2 * Real.pi * Complex.I * x * y₂ : ℂ) =
          Complex.I * ((2 * Real.pi * x * y₂ : ℝ) : ℂ) := by push_cast; ring
      rw [ha, hb]
      refine (hexp_diff _ _).trans ?_
      have hfac : 2 * Real.pi * x * y₁ - 2 * Real.pi * x * y₂ =
          (2 * Real.pi) * x * (y₁ - y₂) := by ring
      rw [hfac, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      calc 2 * Real.pi * |x| * |y₁ - y₂|
          ≤ 2 * Real.pi * 1 * |y₁ - y₂| := by gcongr
        _ = 2 * Real.pi * |y₁ - y₂| := by ring
    rw [norm_mul, h1]
    exact mul_le_mul_of_nonneg_left h2 (hhat_nn x)
  calc ‖∫ x in (-1 : ℝ)..1, (hatFunc x : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * x * y₁) -
            Complex.exp (2 * Real.pi * Complex.I * x * y₂))‖
      ≤ ∫ x in (-1 : ℝ)..1, hatFunc x * (2 * Real.pi * |y₁ - y₂|) := hle_int
    _ = (∫ x in (-1 : ℝ)..1, hatFunc x) * (2 * Real.pi * |y₁ - y₂|) := by
        rw [intervalIntegral.integral_mul_const]
    _ = 2 * Real.pi * |y₁ - y₂| := by rw [hhat_int1, one_mul]

/-- **Section 4 `H_q` / `H_1` Coset Mixing for `hatFuncFT` from Ball-Level Equidistribution**:
specializes `coset_weighted_sum_mix_of_shell_equidist` to the Archimedean weight
$w(g) = \hat{\mathfrak{t}}((K_0 / N) \, {\rm val}(g))$ using `hatFuncFT_lipschitz` and
`hatFuncFT_le_one`. -/
theorem hatFuncFT_shell_mix_of_ball_equidist
    (Γ_q Γ_1 : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hsub : Γ_q ⊆ Γ_1)
    (val : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℝ)
    (N K₀ I_q R Θ₁ C_mix Δ_val : ℝ) (M : ℕ) (r : ℕ → ℝ) (val_shell : ℕ → ℝ)
    (hN : 0 < N) (hK₀ : 0 < K₀)
    (hIq : 1 ≤ I_q) (hC_mix : 0 ≤ C_mix) (hΔ : 0 ≤ Δ_val) (hM : 1 ≤ M)
    (hr0 : r 0 = 0) (hrM : r M = R) (hrmono : ∀ k < M, r k ≤ r (k + 1))
    (hval_shell : ∀ k < M, ∀ g ∈ Γ_1,
      r k ≤ h3Dist (h3Act g h3Basepoint) h3Basepoint →
      h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r (k + 1) →
      |val g - val_shell k| ≤ Δ_val)
    (hequidist : ∀ t : ℝ, 0 ≤ t → t ≤ R →
      |((Γ_q.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)).card : ℝ) -
        (1 / I_q) * ((Γ_1.filter (fun g ↦
          h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)).card : ℝ)| ≤
        C_mix * (Real.exp R) ^ Θ₁) :
    let H_q : ℂ := ∑ g ∈ Γ_q,
      if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R
      then ((hatFuncFT (K₀ / N * val g) : ℝ) : ℂ) else 0
    let H_1 : ℂ := ∑ g ∈ Γ_1,
      if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R
      then ((hatFuncFT (K₀ / N * val g) : ℝ) : ℂ) else 0
    ‖H_q - (1 / (I_q : ℂ)) * H_1‖ ≤
      2 * (2 * Real.pi * (K₀ / N) * Δ_val) * ((Γ_1.filter (fun g ↦
        h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R)).card : ℝ) +
      2 * (M : ℝ) * C_mix * (Real.exp R) ^ Θ₁ := by
  refine coset_weighted_sum_mix_of_shell_equidist Γ_q Γ_1 hsub
    (fun g ↦ ((hatFuncFT (K₀ / N * val g) : ℝ) : ℂ))
    I_q R Θ₁ C_mix (2 * Real.pi * (K₀ / N) * Δ_val) M r
    (fun k ↦ ((hatFuncFT (K₀ / N * val_shell k) : ℝ) : ℂ))
    hIq hC_mix (by positivity) hM hr0 hrM hrmono ?_ ?_ hequidist
  · intro k hk g hg hlo hhi
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hlip := hatFuncFT_lipschitz (K₀ / N * val g) (K₀ / N * val_shell k)
    have hdiff : |K₀ / N * val g - K₀ / N * val_shell k| =
        (K₀ / N) * |val g - val_shell k| := by
      rw [← mul_sub, abs_mul, abs_of_pos (div_pos hK₀ hN)]
    have hvs := hval_shell k hk g hg hlo hhi
    calc |hatFuncFT (K₀ / N * val g) - hatFuncFT (K₀ / N * val_shell k)|
        ≤ 2 * Real.pi * |K₀ / N * val g - K₀ / N * val_shell k| := hlip
      _ = 2 * Real.pi * ((K₀ / N) * |val g - val_shell k|) := by rw [hdiff]
      _ ≤ 2 * Real.pi * ((K₀ / N) * Δ_val) := by gcongr
      _ = 2 * Real.pi * (K₀ / N) * Δ_val := by ring
  · intro k _
    rw [Complex.norm_real, Real.norm_of_nonneg (hatFuncFT_nonneg _)]
    exact hatFuncFT_le_one _

/-- **Major-Arc Lower Bound from Ball-Level Coset Equidistribution & Shell Approximation**:
connects `majorArcTerm (fareySpike Q₀ N K₀) Rhat n` directly to `thm_6_1_major_arc_lower` via
`hatFuncFT_shell_mix_of_ball_equidist`, eliminating the auxiliary `g_q`/`g_1`/`η` smoothing
parameters whenever `F` lies inside the hyperbolic ball of radius `R`. -/
theorem majorArc_lower_with_fareySpike_of_equidist
    (F : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (n_γ : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℤ) (n : ℤ)
    (Q₀ : ℕ) (hQ₀ : 2 ≤ Q₀)
    (G₀ : ℕ → Type*) [∀ q, Fintype (G₀ q)] [∀ q, DecidableEq (G₀ q)]
    (coset : ∀ q, Matrix.SpecialLinearGroup (Fin 2) ℂ → G₀ q)
    (phase : ∀ q, G₀ q → ℤ) (idx : ℕ → ℕ)
    (hphase_mod : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ ∈ F,
      n_γ γ - n ≡ phase q (coset q γ) [ZMOD q])
    (hG₀_card : ∀ q, 1 ≤ q → q < Q₀ → Fintype.card (G₀ q) ≤ q ^ 2)
    (N K₀ R δ Θ₁ C_mix Δ_val c_S c_arch : ℝ)
    (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N)
    (hC_mix : 0 ≤ C_mix) (hΔ : 0 ≤ Δ_val) (hc_S : 0 ≤ c_S)
    (hidx : ∀ q, 1 ≤ q → q < Q₀ → 1 ≤ (idx q : ℝ))
    (hF_ball : ∀ γ ∈ F, h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R)
    (M : ℕ) (hM : 1 ≤ M) (r : ℕ → ℝ) (val_shell : ℕ → ℝ)
    (hr0 : r 0 = 0) (hrM : r M = R) (hrmono : ∀ k < M, r k ≤ r (k + 1))
    (hval_shell : ∀ k < M, ∀ g ∈ F,
      r k ≤ h3Dist (h3Act g h3Basepoint) h3Basepoint →
      h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r (k + 1) →
      |((n_γ g - n : ℤ) : ℝ) - val_shell k| ≤ Δ_val)
    (hequidist : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ t : ℝ, 0 ≤ t → t ≤ R →
      |(((F.filter (fun γ ↦ coset q γ = γ₀)).filter
          (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)).card : ℝ) -
        (1 / (idx q : ℝ)) * ((F.filter
          (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)).card : ℝ)| ≤
        C_mix * (Real.exp R) ^ Θ₁)
    (hS_re : c_S ≤ (singularSeriesTrunc Q₀ G₀ phase idx).re)
    (harch_card : c_arch * (N / K₀) * N ^ (δ - 1) ≤
      ((F.filter (fun γ ↦ |((n_γ γ - n : ℤ) : ℝ)| < N / (2 * K₀))).card : ℝ))
    (herr :
      let E_coset : ℝ :=
        2 * (2 * Real.pi * (K₀ / N) * Δ_val) * (F.card : ℝ) +
          2 * (M : ℝ) * C_mix * (Real.exp R) ^ Θ₁
      (Q₀ : ℝ) ^ 4 * (K₀ / N * E_coset) ≤
        (1 / 2 : ℝ) * c_S * archimedeanWeight F (fun γ ↦ ((n_γ γ - n : ℤ) : ℝ)) N K₀) :
    let Rhat : ℝ → ℂ := fun θ ↦
      ∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * θ * (n_γ γ : ℝ))
    (1 / 5 : ℝ) * c_S * c_arch * N ^ (δ - 1) ≤
      (majorArcTerm (fareySpike Q₀ N K₀) Rhat n).re := by
  intro Rhat
  let E_coset : ℝ :=
    2 * (2 * Real.pi * (K₀ / N) * Δ_val) * (F.card : ℝ) +
      2 * (M : ℝ) * C_mix * (Real.exp R) ^ Θ₁
  have hE_nn : 0 ≤ E_coset := by positivity
  have hcoset : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q,
      ‖∑ γ ∈ F.filter (fun γ ↦ coset q γ = γ₀),
          ((hatFuncFT (K₀ / N * ((n_γ γ - n : ℤ) : ℝ)) : ℝ) : ℂ) -
        (1 / (idx q : ℂ)) * ∑ γ ∈ F,
          ((hatFuncFT (K₀ / N * ((n_γ γ - n : ℤ) : ℝ)) : ℝ) : ℂ)‖ ≤ E_coset := by
    intro q hq1 hqQ γ₀
    have hsm := hatFuncFT_shell_mix_of_ball_equidist
      (F.filter (fun γ ↦ coset q γ = γ₀)) F (Finset.filter_subset _ F)
      (fun γ ↦ ((n_γ γ - n : ℤ) : ℝ)) N K₀ (idx q : ℝ) R Θ₁ C_mix Δ_val
      M r val_shell hN hK₀ (hidx q hq1 hqQ) hC_mix hΔ hM hr0 hrM hrmono
      hval_shell (hequidist q hq1 hqQ γ₀)
    have hHq :
        (∑ g ∈ F.filter (fun γ ↦ coset q γ = γ₀),
          if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R
          then ((hatFuncFT (K₀ / N * ((n_γ g - n : ℤ) : ℝ)) : ℝ) : ℂ) else 0) =
        ∑ γ ∈ F.filter (fun γ ↦ coset q γ = γ₀),
          ((hatFuncFT (K₀ / N * ((n_γ γ - n : ℤ) : ℝ)) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      simp [hF_ball g (Finset.filter_subset _ F hg)]
    have hH1 :
        (∑ g ∈ F,
          if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R
          then ((hatFuncFT (K₀ / N * ((n_γ g - n : ℤ) : ℝ)) : ℝ) : ℂ) else 0) =
        ∑ γ ∈ F, ((hatFuncFT (K₀ / N * ((n_γ γ - n : ℤ) : ℝ)) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      simp [hF_ball g hg]
    have hF_filt : F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R) = F :=
      Finset.filter_eq_self.mpr hF_ball
    simpa only [hHq, hH1, hF_filt, Complex.ofReal_natCast] using hsm
  have hlow := thm_6_1_major_arc_lower F Q₀ (by omega) G₀ coset phase idx hG₀_card
    (fun γ ↦ ((n_γ γ - n : ℤ) : ℝ)) N K₀ E_coset c_S hN hK₀ hE_nn hc_S
    hcoset hS_re herr
  have heq : majorArcTerm (fareySpike Q₀ N K₀) Rhat n =
      ∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∑ γ ∈ F,
            Complex.exp (2 * Real.pi * Complex.I *
              (((r : ℤ) * phase q (coset q γ) : ℤ) : ℝ) / (q : ℝ)) *
            ∫ β in (-K₀ / N)..(K₀ / N), (hatFunc (N / K₀ * β) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * β * ((n_γ γ - n : ℤ) : ℝ)) := by
    rw [majorArcTerm_eq_local_sum F n_γ n Q₀ N K₀ hQ₀ hN hK₀ hdisj]
    refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hq_mem := Finset.mem_Ico.mp hq
    have hmod := (hphase_mod q hq_mem.1 hq_mem.2 γ hγ).mul_left (r : ℤ)
    rw [cexp_modEq hq_mem.1 hmod]
  rw [heq]
  have harch_mul : (1 / 5 : ℝ) * c_S * c_arch * N ^ (δ - 1) ≤
      (1 / 5 : ℝ) * c_S * (K₀ / N) *
        ((F.filter (fun γ ↦ |((n_γ γ - n : ℤ) : ℝ)| < N / (2 * K₀))).card : ℝ) := by
    have h1 : (1 / 5 : ℝ) * c_S * c_arch * N ^ (δ - 1) =
        (1 / 5 : ℝ) * c_S * (K₀ / N) * (c_arch * (N / K₀) * N ^ (δ - 1)) := by
      field_simp
    rw [h1]
    have hpos : 0 ≤ (1 / 5 : ℝ) * c_S * (K₀ / N) := by positivity
    exact mul_le_mul_of_nonneg_left harch_card hpos
  exact harch_mul.trans hlow

end Papers.arxiv_1205_4416

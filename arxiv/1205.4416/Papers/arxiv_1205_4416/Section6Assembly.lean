/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.Section6MobiusDiff
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 Assembly: Negative-Tail `ℓ¹` Bound and `thm:cMNtoMNU`

Completes the Section 6 major-arc analysis for the Gaussian-windowed two-scale product ensemble:
- `section6_majorArc_cop_neg_L1_le`: `K₀`-independent `ℓ¹` bound on the negative-tail part of
  the three parity-class truncated singular series weighted by `gaussProdArchWeight`,
- `majorArcTerm_fareySpike_main_sub_cop_eq`: exact Farey-spike expansion of
  `M_N^U(n) - M_N^{cop}(n)` in terms of `mobiusTailCoeff U`, and
- `section6_majorArc_main_sub_cop_L1_le` (Theorem `thm:cMNtoMNU`): `ℓ¹` bound on
  `∑ n ∈ S, ‖M_N^U(n) - M_N^{cop}(n)‖` with a `K₀`-independent main term `≪ N^ε (X² / U + U)`
  and an exponentially decaying equidistribution error term.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory Real ArithmeticFunction

/-! ### 1. `K₀`-Independent `ℓ¹` Bound on the Negative Tail of the 3-Parity Singular Series -/

/-- **`K₀`-Independent Negative-Tail `ℓ¹` Bound**:
for every `ε > 0`, there exist `C_neg, C_Q > 0` such that whenever `2^13 ≤ Q₀`,
`C_Q * N^(4 * ε) ≤ Q₀`, `1 ≤ X`, `0 < K₀ ≤ N`, `v₀` is a primitive Descartes quadruple at all
primes `< Q₀`, and `S : Finset ℕ` consists of integers `1 ≤ n ≤ N`,
$$\sum_{n \in S} \sum_{i \in \{1, 2, 3\}}
    \max\!\Bigl(0, -\operatorname{Re}\sum_{q < Q_0} \sigma_i(n, q)\Bigr) W_i(n)
  \le 480 \cdot C_{\mathrm{neg}} \cdot \frac{N^\varepsilon}{\sqrt{Q_0}}
    \cdot X^2 \cdot |B(R_1)| \cdot |B(R_2)|.$$ -/
theorem section6_majorArc_cop_neg_L1_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C_neg C_Q : ℝ, 0 < C_neg ∧ 0 < C_Q ∧
      ∀ {v₀ : Fin 4 → ℤ} (_hdesc : descartesForm v₀ = 0)
        {cCurv R₁ R₂ X N K₀ : ℝ}
        (_hX : 1 ≤ X) (_hN : 0 < N) (_hK₀ : 0 < K₀) (_hK₀_le : K₀ ≤ N)
        {Q₀ : ℕ} (_hQ₀ : 2 ^ 13 ≤ Q₀)
        (_hQ₀_lb : C_Q * N ^ (4 * ε) ≤ (Q₀ : ℝ))
        (_hprim : ∀ p, Nat.Prime p → p < Q₀ → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j)
        (S : Finset ℕ) (_hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ N),
        ∑ n ∈ S, ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
            max 0 (-(∑ q ∈ Finset.Ico 1 Q₀,
              apollonianLocalDensityFull0 v₀ i (n : ℤ) q).re) *
              gaussProdArchWeight v₀ cCurv R₁ R₂ X N K₀ i (n : ℤ) ≤
          480 * C_neg * (N ^ ε / Real.sqrt (Q₀ : ℝ)) *
            X ^ 2 * ((apollonianSpinBall R₁).card : ℝ) *
              ((apollonianSpinBall R₂).card : ℝ) := by
  obtain ⟨C_neg, C_Q, hCneg_pos, hCQ_pos, htail⟩ :=
    apollonian_singularSeries_full_nonneg_tail ε hε
  refine ⟨C_neg, C_Q, hCneg_pos, hCQ_pos, ?_⟩
  intro v₀ hdesc cCurv R₁ R₂ X N K₀ hX hN hK₀ hK₀_le Q₀ hQ₀ hQ₀_lb hprim S hS
  have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (show 0 < Q₀ by omega)
  have hpt : ∀ n ∈ S, ∀ i ∈ ({1, 2, 3} : Finset (Fin 4)),
      max 0 (-(∑ q ∈ Finset.Ico 1 Q₀,
        apollonianLocalDensityFull0 v₀ i (n : ℤ) q).re) ≤
        C_neg * (N ^ ε / Real.sqrt (Q₀ : ℝ)) := by
    intro n hn i _
    obtain ⟨hn1, hnN⟩ := hS n hn
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpow4 : (n : ℝ) ^ (4 * ε) ≤ N ^ (4 * ε) :=
      Real.rpow_le_rpow hn_nn hnN (by linarith)
    have hpow1 : (n : ℝ) ^ ε ≤ N ^ ε :=
      Real.rpow_le_rpow hn_nn hnN hε.le
    have hQ_n : C_Q * (n : ℝ) ^ (4 * ε) ≤ (Q₀ : ℝ) :=
      (mul_le_mul_of_nonneg_left hpow4 hCQ_pos.le).trans hQ₀_lb
    have hneg := htail n Q₀ v₀ i hn1 hQ₀ hQ_n hdesc hprim
    have hle1 : -(∑ q ∈ Finset.Ico 1 Q₀,
        apollonianLocalDensityFull0 v₀ i (n : ℤ) q).re ≤
        C_neg * (n : ℝ) ^ ε / Real.sqrt (Q₀ : ℝ) := by linarith
    have hle2 : C_neg * (n : ℝ) ^ ε / Real.sqrt (Q₀ : ℝ) ≤
        C_neg * (N ^ ε / Real.sqrt (Q₀ : ℝ)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hpow1 (Real.sqrt_nonneg _)) hCneg_pos.le
    exact max_le (by positivity) (hle1.trans hle2)
  have hW_nn : ∀ n i, 0 ≤ gaussProdArchWeight v₀ cCurv R₁ R₂ X N K₀ i (n : ℤ) := by
    intro n i
    unfold gaussProdArchWeight
    refine Finset.sum_nonneg fun p _ ↦
      mul_nonneg (sectorRamp_nonneg _ _ _) (tsum_nonneg fun xy ↦ ?_)
    split_ifs
    · exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (div_nonneg hK₀.le hN.le))
        (hatFuncFT_nonneg _)
    · exact le_rfl
  calc ∑ n ∈ S, ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
          max 0 (-(∑ q ∈ Finset.Ico 1 Q₀,
            apollonianLocalDensityFull0 v₀ i (n : ℤ) q).re) *
            gaussProdArchWeight v₀ cCurv R₁ R₂ X N K₀ i (n : ℤ)
      ≤ ∑ n ∈ S, ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
          (C_neg * (N ^ ε / Real.sqrt (Q₀ : ℝ))) *
            gaussProdArchWeight v₀ cCurv R₁ R₂ X N K₀ i (n : ℤ) :=
        Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_right (hpt n hn i hi) (hW_nn n i)
    _ = (C_neg * (N ^ ε / Real.sqrt (Q₀ : ℝ))) *
          ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
            ∑ n ∈ S, gaussProdArchWeight v₀ cCurv R₁ R₂ X N K₀ i (n : ℤ) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
    _ ≤ (C_neg * (N ^ ε / Real.sqrt (Q₀ : ℝ))) *
          ∑ _i ∈ ({1, 2, 3} : Finset (Fin 4)),
            (160 * X ^ 2 * ((apollonianSpinBall R₁).card : ℝ) *
              ((apollonianSpinBall R₂).card : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ gaussProdArchWeight_L1_le v₀ hX hN hK₀ hK₀_le i S)
          (by positivity)
    _ = 480 * C_neg * (N ^ ε / Real.sqrt (Q₀ : ℝ)) *
          X ^ 2 * ((apollonianSpinBall R₁).card : ℝ) *
            ((apollonianSpinBall R₂).card : ℝ) := by
        rw [Finset.sum_const, show ({1, 2, 3} : Finset (Fin 4)).card = 3 by decide, nsmul_eq_mul]
        push_cast; ring

/-! ### 2. Exact Farey-Spike Expansion of `M_N^U(n) - M_N^{cop}(n)` -/

private lemma summable_gauss2D_real_local {c : ℝ} (hc : 0 < c) :
    Summable (fun xy : ℤ × ℤ ↦ Real.exp (-c * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) := by
  have h1 : Summable (fun m : ℤ ↦ Real.exp (-c * (m : ℝ) ^ 2)) := summable_exp_neg_sq hc
  have hmul : (fun xy : ℤ × ℤ ↦ Real.exp (-c * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) =
      fun xy ↦ Real.exp (-c * (xy.1 : ℝ) ^ 2) * Real.exp (-c * (xy.2 : ℝ) ^ 2) := by
    ext xy; rw [← Real.exp_add]; congr 1; ring
  rw [hmul]
  exact h1.mul_of_nonneg h1 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)

private lemma mobiusTailCoeff_abs_le (U : ℕ) (xy : ℤ × ℤ) :
    |(mobiusTailCoeff U xy : ℝ)| ≤ (U : ℝ) + 1 := by
  unfold mobiusTailCoeff
  have h1 : |∑ d ∈ (Finset.Icc (1 : ℕ) U).filter (fun d : ℕ ↦ (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2),
      (ArithmeticFunction.moebius d : ℝ)| ≤ (U : ℝ) := by
    calc |∑ d ∈ (Finset.Icc (1 : ℕ) U).filter (fun d : ℕ ↦ (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2),
            (ArithmeticFunction.moebius d : ℝ)|
        ≤ ∑ d ∈ (Finset.Icc (1 : ℕ) U).filter (fun d : ℕ ↦ (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2),
            |(ArithmeticFunction.moebius d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ (Finset.Icc (1 : ℕ) U).filter (fun d : ℕ ↦ (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2),
            (1 : ℝ) := Finset.sum_le_sum fun d _ ↦ by
          have hm' : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 := by
            by_cases hs : Squarefree d
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
          exact_mod_cast hm'
      _ ≤ ∑ _d ∈ Finset.Icc (1 : ℕ) U, (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ by positivity)
      _ = (U : ℝ) := by rw [Finset.sum_const, Nat.card_Icc]; push_cast; ring
  have h2 : |(if Int.gcd xy.1 xy.2 = 1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  push_cast
  have htri := abs_sub
    (∑ d ∈ (Finset.Icc (1 : ℕ) U).filter (fun d : ℕ ↦ (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2),
      (ArithmeticFunction.moebius d : ℝ))
    (if Int.gcd xy.1 xy.2 = 1 then (1 : ℝ) else 0)
  linarith

/-- Rewrites a single Möbius slice `gaussQuadSum` as a 2D `tsum` over `(x, y) ∈ ℤ²` restricted to
`d ∣ x ∧ d ∣ y`. -/
private lemma gaussQuadSum_eq_tsum_dvd (v : Fin 4 → ℤ) {X : ℝ} (hX : 0 < X)
    {d : ℕ} (hd : 1 ≤ d) (θ : ℝ) :
    Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) * ((v 0 : ℤ) : ℂ)) *
      gaussQuadSum (parabolicA v) (parabolicB v) (parabolicC v) X d θ =
      ∑' xy : ℤ × ℤ,
        if (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2 then
          ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
              ((parabolicQuad v xy.1 xy.2 - v 0 : ℤ) : ℝ))
        else 0 := by
  have hd_pos : 0 < d := by omega
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hc0 : 0 < Real.pi / X ^ 2 := by positivity
  have hcd : 0 < Real.pi * (d : ℝ) ^ 2 / X ^ 2 := by positivity
  let term : ℤ × ℤ → ℂ := fun xy ↦
    ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
        ((parabolicQuad v xy.1 xy.2 - v 0 : ℤ) : ℝ))
  have hterm_norm : ∀ xy : ℤ × ℤ,
      ‖term xy‖ = Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by
    intro xy
    dsimp only [term]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
        ((parabolicQuad v xy.1 xy.2 - v 0 : ℤ) : ℝ))‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((parabolicQuad v xy.1 xy.2 - v 0 : ℤ) : ℝ) : ℂ) =
          (((2 * Real.pi * θ * ((parabolicQuad v xy.1 xy.2 - v 0 : ℤ) : ℝ)) : ℝ) : ℂ) *
            Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, mul_one]
  have hterm_sum : Summable term :=
    Summable.of_norm (by simpa [hterm_norm] using summable_gauss2D_real_local hc0)
  have hsum_dvd :
      Summable (fun xy : ℤ × ℤ ↦ if (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2 then term xy else 0) :=
    Summable.of_norm_bounded (summable_gauss2D_real_local hc0) fun xy ↦ by
      split_ifs
      · rw [hterm_norm]
      · simp [Real.exp_nonneg]
  -- Define injection ι : ℤ × ℤ → ℤ × ℤ by (w, u) ↦ (d * u, d * w) to match gaussQuadSum's order
  let ι : ℤ × ℤ → ℤ × ℤ := fun wu ↦ ((d : ℤ) * wu.2, (d : ℤ) * wu.1)
  have hι_inj : Function.Injective ι := by
    intro a b hab
    have h1 : (d : ℤ) * a.2 = (d : ℤ) * b.2 := congrArg Prod.fst hab
    have h2 : (d : ℤ) * a.1 = (d : ℤ) * b.1 := congrArg Prod.snd hab
    exact Prod.ext (mul_left_cancel₀ hdZ h2) (mul_left_cancel₀ hdZ h1)
  have hsupp : Function.support (fun xy : ℤ × ℤ ↦
      if (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2 then term xy else 0) ⊆ Set.range ι := by
    intro xy hxy
    simp only [Function.mem_support, ne_eq] at hxy
    have hdvd : (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2 := by
      by_contra h; exact hxy (by simp [h])
    obtain ⟨u, hu⟩ := hdvd.1
    obtain ⟨w, hw⟩ := hdvd.2
    exact ⟨(w, u), Prod.ext hu.symm hw.symm⟩
  have htsum_eq : (∑' xy : ℤ × ℤ, if (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2 then term xy else 0) =
      ∑' wu : ℤ × ℤ, term (ι wu) := by
    rw [← Function.Injective.tsum_eq hι_inj hsupp]
    refine tsum_congr fun wu ↦ ?_
    simp [ι, dvd_mul_right]
  rw [htsum_eq]
  -- Rewrite term (ι wu) as the integrand of gaussQuadSum
  have hterm_ι : ∀ wu : ℤ × ℤ,
      term (ι wu) =
        Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) * ((v 0 : ℤ) : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 * ((wu.2 : ℂ) ^ 2 + (wu.1 : ℂ) ^ 2)) /
              (X : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((d : ℤ) ^ 2 * (parabolicA v * wu.2 ^ 2 + 2 * parabolicB v * wu.2 * wu.1 +
                parabolicC v * wu.1 ^ 2) : ℤ) : ℂ)) := by
    intro wu
    dsimp only [term, ι]
    have hq : parabolicQuad v ((d : ℤ) * wu.2) ((d : ℤ) * wu.1) =
        (d : ℤ) ^ 2 * (parabolicA v * wu.2 ^ 2 + 2 * parabolicB v * wu.2 * wu.1 +
          parabolicC v * wu.1 ^ 2) := by
      unfold parabolicQuad; ring
    rw [hq, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum_ι : Summable (fun wu : ℤ × ℤ ↦ term (ι wu)) := hterm_sum.comp_injective hι_inj
  have hgauss_eq :
      Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) * ((v 0 : ℤ) : ℂ)) *
        gaussQuadSum (parabolicA v) (parabolicB v) (parabolicC v) X d θ =
      ∑' wu : ℤ × ℤ, term (ι wu) := by
    unfold gaussQuadSum
    rw [← tsum_mul_left]
    have hprod_sum : Summable (fun wu : ℤ × ℤ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) * ((v 0 : ℤ) : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 * ((wu.2 : ℂ) ^ 2 + (wu.1 : ℂ) ^ 2)) /
              (X : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((d : ℤ) ^ 2 * (parabolicA v * wu.2 ^ 2 + 2 * parabolicB v * wu.2 * wu.1 +
                parabolicC v * wu.1 ^ 2) : ℤ) : ℂ))) := by
      simpa only [← hterm_ι] using hsum_ι
    have htsum_p := hprod_sum.tsum_prod' (fun w ↦
      hprod_sum.comp_injective
        (fun u₁ u₂ h ↦ congrArg Prod.snd h : Function.Injective (fun u ↦ (w, u))))
    rw [← tsum_congr hterm_ι] at htsum_p
    rw [htsum_p]
    refine tsum_congr fun w ↦ ?_
    rw [← tsum_mul_left]
  exact hgauss_eq

/-- Exact pointwise formula for `gaussProdExpSumMain - gaussProdExpSumCop` in terms of
`mobiusTailCoeff U`. -/
theorem gaussProdExpSumMain_sub_cop_eq (v₀ : Fin 4 → ℤ) (cCurv R₁ R₂ : ℝ)
    {X : ℝ} (hX : 0 < X) (U : ℕ) (θ : ℝ) :
    gaussProdExpSumMain v₀ cCurv R₁ R₂ X U θ - gaussProdExpSumCop v₀ cCurv R₁ R₂ X θ =
      ∑ p ∈ spinProdEnsemble R₁ R₂,
        ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
          ∑' xy : ℤ × ℤ,
            ((mobiusTailCoeff U xy : ℤ) : ℂ) *
              ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                  ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ)) := by
  have hc0 : 0 < Real.pi / X ^ 2 := by positivity
  unfold gaussProdExpSumMain gaussProdExpSumSlice gaussProdExpSumCop
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  set v := spinProdMat R₁ R₂ p *ᵥ v₀
  have h1 : (∑ d ∈ Finset.Icc (1 : ℕ) U,
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) * ((v 0 : ℤ) : ℂ)) *
          gaussQuadSum (parabolicA v) (parabolicB v) (parabolicC v) X d θ)) =
      ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
        ∑ d ∈ Finset.Icc (1 : ℕ) U,
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            ∑' xy : ℤ × ℤ,
              if (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2 then
                ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                    ((parabolicQuad v xy.1 xy.2 - v 0 : ℤ) : ℝ))
              else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [← gaussQuadSum_eq_tsum_dvd v hX hd1 θ]
    ring
  rw [h1, ← mul_sub]
  congr 1
  set e_xy : ℤ × ℤ → ℂ := fun xy ↦
    ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
        ((parabolicQuad v xy.1 xy.2 - v 0 : ℤ) : ℝ)) with he_xy_def
  have he_norm : ∀ xy : ℤ × ℤ,
      ‖e_xy xy‖ = Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by
    intro xy
    rw [he_xy_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
        ((parabolicQuad v xy.1 xy.2 - v 0 : ℤ) : ℝ))‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((parabolicQuad v xy.1 xy.2 - v 0 : ℤ) : ℝ) : ℂ) =
          (((2 * Real.pi * θ * ((parabolicQuad v xy.1 xy.2 - v 0 : ℤ) : ℝ)) : ℝ) : ℂ) *
            Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, mul_one]
  have hsum_d : ∀ d ∈ Finset.Icc (1 : ℕ) U,
      Summable (fun xy : ℤ × ℤ ↦
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          if (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2 then e_xy xy else 0) := by
    intro d _
    have h1 : Summable (fun xy : ℤ × ℤ ↦
        if (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2 then e_xy xy else 0) :=
      Summable.of_norm_bounded (summable_gauss2D_real_local hc0) fun xy ↦ by
        split_ifs
        · rw [he_norm]
        · simp [Real.exp_nonneg]
    exact h1.mul_left _
  have hsum_cop : Summable (fun xy : ℤ × ℤ ↦ if Int.gcd xy.1 xy.2 = 1 then e_xy xy else 0) :=
    Summable.of_norm_bounded (summable_gauss2D_real_local hc0) fun xy ↦ by
      split_ifs
      · rw [he_norm]
      · simp [Real.exp_nonneg]
  have hsum_fin : (∑ d ∈ Finset.Icc (1 : ℕ) U,
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑' xy : ℤ × ℤ, if (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2 then e_xy xy else 0) =
      ∑' xy : ℤ × ℤ, ∑ d ∈ Finset.Icc (1 : ℕ) U,
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          if (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2 then e_xy xy else 0 := by
    simp_rw [← tsum_mul_left]
    exact (Summable.tsum_finsetSum hsum_d).symm
  have hsum_fin_s : Summable (fun xy : ℤ × ℤ ↦ ∑ d ∈ Finset.Icc (1 : ℕ) U,
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        if (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2 then e_xy xy else 0) :=
    summable_sum hsum_d
  have hmain_sub : (∑ d ∈ Finset.Icc (1 : ℕ) U,
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑' xy : ℤ × ℤ, if (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2 then e_xy xy else 0) -
      (∑' xy : ℤ × ℤ, if Int.gcd xy.1 xy.2 = 1 then e_xy xy else 0) =
    ∑' xy : ℤ × ℤ, ((mobiusTailCoeff U xy : ℤ) : ℂ) * e_xy xy := by
    rw [hsum_fin, ← hsum_fin_s.tsum_sub hsum_cop]
    refine tsum_congr fun xy ↦ ?_
    unfold mobiusTailCoeff
    rw [Int.cast_sub, sub_mul, Finset.sum_filter]
    congr 1
    · push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> ring
    · split_ifs <;> simp
  simpa only [he_xy_def, mul_assoc] using hmain_sub

private lemma continuous_finset_sum_r_local {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun θ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun θ ↦ ∑ i ∈ insert a s, f i θ) = fun θ ↦ f a θ + ∑ i ∈ s, f i θ := by
      ext θ; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_c_local {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun θ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun θ ↦ ∑ i ∈ insert a s, f i θ) = fun θ ↦ f a θ + ∑ i ∈ s, f i θ := by
      ext θ; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_c_local {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (a b : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfun : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hfun, intervalIntegral.integral_add
      ((hf i (Finset.mem_insert_self i s)).intervalIntegrable a b)
      ((continuous_finset_sum_c_local s f fun j hj ↦
        hf j (Finset.mem_insert_of_mem hj)).intervalIntegrable a b),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

/-- Exact Farey-spike major-arc expansion of `M_N^U(n) - M_N^{cop}(n)`. -/
theorem majorArcTerm_fareySpike_main_sub_cop_eq
    (v₀ : Fin 4 → ℤ) (cCurv R₁ R₂ X : ℝ) (hX : 0 < X) (U : ℕ) (n : ℤ)
    (Q₀ : ℕ) (N K₀ : ℝ)
    (hQ₀ : 2 ≤ Q₀) (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N) :
    majorArcTerm (fareySpike Q₀ N K₀) (gaussProdExpSumMain v₀ cCurv R₁ R₂ X U) n -
        majorArcTerm (fareySpike Q₀ N K₀) (gaussProdExpSumCop v₀ cCurv R₁ R₂ X) n =
      ∑' xy : ℤ × ℤ,
        ((mobiusTailCoeff U xy : ℤ) : ℂ) *
          ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) : ℝ) : ℂ) *
            ∑ q ∈ Finset.Ico 1 Q₀, ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
              ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
                ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n) *
                ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                  hatFuncFT (K₀ / N *
                    ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                      (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ) := by
  have hc0 : 0 < Real.pi / X ^ 2 := by positivity
  -- Continuous & bounded fareySpike
  have hhat_cont : Continuous hatFunc := by unfold hatFunc; fun_prop
  have hfarey_cont : Continuous (fareySpike Q₀ N K₀) := by
    unfold fareySpike
    refine Complex.continuous_ofReal.comp
      (continuous_finset_sum_r_local _ _ fun q _ ↦ continuous_finset_sum_r_local _ _ fun r _ ↦ ?_)
    split_ifs
    · exact (hhat_cont.comp (by fun_prop)).add (hhat_cont.comp (by fun_prop))
    · exact hhat_cont.comp (by fun_prop)
  have hfarey_bnd : ∀ θ : ℝ, ‖fareySpike Q₀ N K₀ θ‖ ≤ 2 * (Q₀ : ℝ) ^ 2 := by
    intro θ
    unfold fareySpike
    rw [Complex.norm_real]
    have hhat_le' : ∀ t : ℝ, hatFunc t ≤ 1 := fun t ↦ by
      unfold hatFunc
      refine max_le (by norm_num) ?_
      by_cases ht : t ≤ 0
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
    have hnn : 0 ≤ ∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          if q = 1 ∧ r = 0 then hatFunc (N / K₀ * θ) + hatFunc (N / K₀ * (θ - 1))
          else hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ))) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs
        · exact add_nonneg (hatFunc_nonneg _) (hatFunc_nonneg _)
        · exact hatFunc_nonneg _
    rw [Real.norm_of_nonneg hnn]
    calc ∑ q ∈ Finset.Ico 1 Q₀, ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            (if q = 1 ∧ r = 0 then hatFunc (N / K₀ * θ) + hatFunc (N / K₀ * (θ - 1))
            else hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ))))
        ≤ ∑ q ∈ Finset.Ico 1 Q₀, ∑ _r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            (2 : ℝ) := by
          refine Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
          split_ifs
          · linarith [hhat_le' (N / K₀ * θ), hhat_le' (N / K₀ * (θ - 1))]
          · linarith [hhat_le' (N / K₀ * (θ - (r : ℝ) / (q : ℝ)))]
      _ ≤ ∑ _q ∈ Finset.Ico 1 Q₀, 2 * (Q₀ : ℝ) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card ≤ Q₀ := by
            have h1 := Finset.card_filter_le (Finset.range q) (fun r ↦ Nat.Coprime r q)
            rw [Finset.card_range] at h1
            have h2 := (Finset.mem_Ico.mp hq).2
            omega
          have hcardR : (((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card : ℝ) ≤
              (Q₀ : ℝ) := by exact_mod_cast hcard
          nlinarith
      _ ≤ 2 * (Q₀ : ℝ) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have hsub : ((Q₀ - 1 : ℕ) : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast Nat.sub_le Q₀ 1
          nlinarith
  -- Step 1: Write LHS as majorArcTerm of (gaussProdExpSumMain - gaussProdExpSumCop)
  have hM_sub : majorArcTerm (fareySpike Q₀ N K₀) (gaussProdExpSumMain v₀ cCurv R₁ R₂ X U) n -
        majorArcTerm (fareySpike Q₀ N K₀) (gaussProdExpSumCop v₀ cCurv R₁ R₂ X) n =
      majorArcTerm (fareySpike Q₀ N K₀)
        (fun θ ↦ gaussProdExpSumMain v₀ cCurv R₁ R₂ X U θ -
          gaussProdExpSumCop v₀ cCurv R₁ R₂ X θ) n := by
    unfold majorArcTerm fourierCoeffUnit
    have hcont_main : Continuous (gaussProdExpSumMain v₀ cCurv R₁ R₂ X U) :=
      gaussProdExpSumMain_continuous v₀ cCurv R₁ R₂ hX U
    have hcont_cop : Continuous (gaussProdExpSumCop v₀ cCurv R₁ R₂ X) := by
      unfold gaussProdExpSumCop
      refine continuous_finset_sum_c_local _ _ fun p _ ↦ continuous_const.mul ?_
      refine continuous_tsum (fun xy ↦ ?_) (summable_gauss2D_real_local hc0) (fun xy θ ↦ ?_)
      · split_ifs
        · fun_prop
        · exact continuous_const
      · split_ifs
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
          have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ) : ℂ) =
              (((2 * Real.pi * θ * ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
        · simp [Real.exp_nonneg]
    have hi1 : IntervalIntegrable (fun θ ↦ fareySpike Q₀ N K₀ θ *
        gaussProdExpSumMain v₀ cCurv R₁ R₂ X U θ *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))) volume 0 1 :=
      ((hfarey_cont.mul hcont_main).mul (by fun_prop)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun θ ↦ fareySpike Q₀ N K₀ θ *
        gaussProdExpSumCop v₀ cCurv R₁ R₂ X θ *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))) volume 0 1 :=
      ((hfarey_cont.mul hcont_cop).mul (by fun_prop)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [hM_sub]
  -- Step 2: Interchange integral with ∑ p and ∑' xy using Fubini / Tannery (tsum_integral)
  let g_term : ℤ × ℤ → ℝ → ℂ := fun xy θ ↦
    ((mobiusTailCoeff U xy : ℤ) : ℂ) *
      ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
        ∑ p ∈ spinProdEnsemble R₁ R₂,
          ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
              ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ))
  have hdiff_swap : ∀ θ : ℝ,
      gaussProdExpSumMain v₀ cCurv R₁ R₂ X U θ - gaussProdExpSumCop v₀ cCurv R₁ R₂ X θ =
        ∑' xy : ℤ × ℤ, g_term xy θ := by
    intro θ
    rw [gaussProdExpSumMain_sub_cop_eq v₀ cCurv R₁ R₂ hX U θ]
    have hsum_p : ∀ p ∈ spinProdEnsemble R₁ R₂,
        Summable (fun xy : ℤ × ℤ ↦
          ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
            (((mobiusTailCoeff U xy : ℤ) : ℂ) *
              ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                  ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ)))) := by
      intro p _
      have h1 : Summable (fun xy : ℤ × ℤ ↦
          ((mobiusTailCoeff U xy : ℤ) : ℂ) *
            ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ))) :=
        Summable.of_norm_bounded
          ((summable_gauss2D_real_local hc0).mul_left ((U : ℝ) + 1)) fun xy ↦ by
            rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real,
              Real.norm_of_nonneg (Real.exp_nonneg _)]
            have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                (((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ) : ℂ) =
                (((2 * Real.pi * θ * ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact mul_le_mul_of_nonneg_right (mobiusTailCoeff_abs_le U xy) (Real.exp_nonneg _)
      exact h1.mul_left _
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum hsum_p]
    refine tsum_congr fun xy ↦ ?_
    dsimp only [g_term]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  -- Now integrate termwise over [0, 1] via integral_tsum on Set.Ioc 0 1
  unfold majorArcTerm fourierCoeffUnit
  simp_rw [hdiff_swap, ← tsum_mul_left, ← tsum_mul_right]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let F_xy : ℤ × ℤ → ℝ → ℂ := fun xy θ ↦
    fareySpike Q₀ N K₀ θ * g_term xy θ *
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))
  have hF_meas : ∀ xy : ℤ × ℤ, AEStronglyMeasurable (F_xy xy) (volume.restrict (Set.Ioc 0 1)) := by
    intro xy
    have hcont : Continuous (F_xy xy) := by
      dsimp only [F_xy, g_term]
      refine (hfarey_cont.mul
        (continuous_const.mul (continuous_finset_sum_c_local _ _ fun p _ ↦ by fun_prop))).mul
          (by fun_prop)
    exact hcont.aestronglyMeasurable
  let C_dom : ℝ := 2 * (Q₀ : ℝ) ^ 2 * ((U : ℝ) + 1) * ((spinProdEnsemble R₁ R₂).card : ℝ)
  have hF_norm : ∀ xy : ℤ × ℤ, ∀ θ : ℝ,
      ‖F_xy xy θ‖ ≤ C_dom * Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by
    intro xy θ
    dsimp only [F_xy, g_term, C_dom]
    rw [norm_mul, norm_mul]
    have hexp_n : ‖Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
      have harg : -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (θ : ℂ) =
          (((-2 * Real.pi * (n : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_n, mul_one, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hsum_le : ‖∑ p ∈ spinProdEnsemble R₁ R₂,
        ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
              (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ))‖ ≤
        ((spinProdEnsemble R₁ R₂).card : ℝ) := by
      calc ‖∑ p ∈ spinProdEnsemble R₁ R₂, _‖
          ≤ ∑ p ∈ spinProdEnsemble R₁ R₂,
              ‖((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                  ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ spinProdEnsemble R₁ R₂, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦ by
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (show 0 ≤ gaussProdWeight v₀ cCurv R₁ R₂ p from
                sectorRamp_nonneg _ _ _)]
            have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                (((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ) : ℂ) =
                (((2 * Real.pi * θ * ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact sectorRamp_le_one _ _ _
        _ = ((spinProdEnsemble R₁ R₂).card : ℝ) := by simp
    have hf1 := hfarey_bnd θ
    have hm1 := mobiusTailCoeff_abs_le U xy
    have hnn2 : 0 ≤ Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) :=
      Real.exp_nonneg _
    have hinner : |(mobiusTailCoeff U xy : ℝ)| *
        Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
          ‖∑ p ∈ spinProdEnsemble R₁ R₂,
            ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ))‖ ≤
        ((U : ℝ) + 1) * Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
          ((spinProdEnsemble R₁ R₂).card : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hm1 hnn2) hsum_le (norm_nonneg _) (by positivity)
    have hstep1 := mul_le_mul hf1 hinner (by positivity) (by positivity)
    linarith
  have htsum_lint : ∑' xy : ℤ × ℤ, ∫⁻ θ in Set.Ioc (0 : ℝ) 1, ‖F_xy xy θ‖ₑ ≠ ⊤ := by
    have hle : ∀ xy : ℤ × ℤ, ∫⁻ θ in Set.Ioc (0 : ℝ) 1, ‖F_xy xy θ‖ₑ ≤
        ENNReal.ofReal (C_dom *
          Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) := by
      intro xy
      calc ∫⁻ θ in Set.Ioc (0 : ℝ) 1, ‖F_xy xy θ‖ₑ
          ≤ ∫⁻ _θ in Set.Ioc (0 : ℝ) 1,
              ENNReal.ofReal (C_dom * Real.exp (-(Real.pi / X ^ 2) *
                ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) :=
            lintegral_mono fun θ ↦ by
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hF_norm xy θ)
        _ = ENNReal.ofReal (C_dom * Real.exp (-(Real.pi / X ^ 2) *
              ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) * volume (Set.Ioc (0 : ℝ) 1) :=
            setLIntegral_const _ _
        _ = ENNReal.ofReal (C_dom * Real.exp (-(Real.pi / X ^ 2) *
              ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) := by
            rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    have hsum_dom : Summable (fun xy : ℤ × ℤ ↦
        C_dom * Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) :=
      (summable_gauss2D_real_local hc0).mul_left C_dom
    exact ne_top_of_le_ne_top
      (by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_dom]
        exact ENNReal.ofReal_ne_top)
      (tsum_le_tsum hle)
  have hswap_int : (∫ θ in Set.Ioc (0 : ℝ) 1, ∑' xy : ℤ × ℤ, F_xy xy θ) =
      ∑' xy : ℤ × ℤ, ∫ θ in Set.Ioc (0 : ℝ) 1, F_xy xy θ :=
    integral_tsum hF_meas htsum_lint
  have hgoal_eq : (∫ θ in Set.Ioc (0 : ℝ) 1, ∑' xy : ℤ × ℤ, F_xy xy θ) =
      ∑' xy : ℤ × ℤ,
        ((mobiusTailCoeff U xy : ℤ) : ℂ) *
          ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) : ℝ) : ℂ) *
            ∑ q ∈ Finset.Ico 1 Q₀, ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
              ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
                ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n) *
                ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                  hatFuncFT (K₀ / N *
                    ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                      (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ) := by
    rw [hswap_int]
    refine tsum_congr fun xy ↦ ?_
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    dsimp only [F_xy, g_term]
    have hpull : (∫ θ in (0 : ℝ)..1,
        fareySpike Q₀ N K₀ θ *
          (((mobiusTailCoeff U xy : ℤ) : ℂ) *
            ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
              ∑ p ∈ spinProdEnsemble R₁ R₂,
                ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                    ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                      (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))) =
        ((mobiusTailCoeff U xy : ℤ) : ℂ) *
          ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
            ∑ p ∈ spinProdEnsemble R₁ R₂,
              ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
                majorArcTerm (fareySpike Q₀ N K₀)
                  (fun θ ↦ Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                    ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                      (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ))) n := by
      have heq_fn : (fun θ : ℝ ↦
          fareySpike Q₀ N K₀ θ *
            (((mobiusTailCoeff U xy : ℤ) : ℂ) *
              ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
                ∑ p ∈ spinProdEnsemble R₁ R₂,
                  ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
                    Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                      ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                        (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ))) *
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))) =
          fun θ : ℝ ↦ ((mobiusTailCoeff U xy : ℤ) : ℂ) *
            ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) : ℝ) : ℂ) *
              ∑ p ∈ spinProdEnsemble R₁ R₂,
                ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
                  (fareySpike Q₀ N K₀ θ *
                    Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                      ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                        (spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℝ)) *
                    Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))) := by
        ext θ; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [heq_fn, intervalIntegral.integral_const_mul, intervalIntegral_finset_sum_c_local]
      · congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
        rfl
      · intro p _
        exact continuous_const.mul ((hfarey_cont.mul (by fun_prop)).mul (by fun_prop))
    rw [hpull]
    simp_rw [majorArcTerm_fareySpike_single_exp _ n Q₀ N K₀ hQ₀ hN hK₀ hdisj]
    unfold spinProdEnsemble
    rw [Finset.sum_product]
    have hrearr : (∑ γ₁ ∈ (apollonianSpinBall R₁).attach, ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
        ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) : ℝ) : ℂ) *
          ∑ q ∈ Finset.Ico 1 Q₀,
            ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
              (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n) *
            ((K₀ / N * hatFuncFT (K₀ / N *
              ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)) =
        ((K₀ / N : ℝ) : ℂ) *
          ∑ q ∈ Finset.Ico 1 Q₀, ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
            ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
              ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n) *
              ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                hatFuncFT (K₀ / N *
                  ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ) := by
      simp_rw [Finset.mul_sum]
      calc (∑ γ₁ ∈ (apollonianSpinBall R₁).attach, ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
              ∑ q ∈ Finset.Ico 1 Q₀, _)
          = ∑ γ₁ ∈ (apollonianSpinBall R₁).attach, ∑ q ∈ Finset.Ico 1 Q₀,
              ∑ γ₂ ∈ (apollonianSpinBall R₂).attach, _ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ q ∈ Finset.Ico 1 Q₀, ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
              ∑ γ₂ ∈ (apollonianSpinBall R₂).attach, _ := Finset.sum_comm
        _ = ∑ q ∈ Finset.Ico 1 Q₀, ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
              ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
                ((K₀ / N : ℝ) : ℂ) *
                  (ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n) *
                  ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                    hatFuncFT (K₀ / N *
                      ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                        (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - n : ℤ) : ℝ)) : ℝ) : ℂ)) :=
            Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun γ₁ _ ↦
              Finset.sum_congr rfl fun γ₂ _ ↦ by
                rw [Complex.ofReal_mul, Complex.ofReal_mul]; ring
    rw [hrearr, Complex.ofReal_mul]
    ring
  exact hgoal_eq

/-! ### 3. Section 6 Möbius Difference `ℓ¹` Bound (`thm:cMNtoMNU`) -/

private lemma section6_mobius_diff_xy_bound (hKO : KontorovichOhBisectorCounting)
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    {cCurv R₁ R₂ X N K₀ : ℝ}
    (hcCurv : 0 < cCurv) (hR₂ : 0 ≤ R₂) (hX : 1 ≤ X) (hN : 0 < N) (hK₀ : 1 ≤ K₀)
    (hTX : Real.exp (R₁ + R₂) * X ^ 2 = N)
    {Q₀ U : ℕ} (n : ℕ) (xy : ℤ × ℤ)
    {B_dens : ℝ} (hB_dens : ‖∑ q ∈ Finset.Ico 1 Q₀,
      apollonianNoncopLocalDensity0 v₀ xy.1 xy.2 (n : ℤ) q‖ ≤ B_dens) :
    let C_v : ℝ := 12582912 * ∑ j : Fin 4, |(v₀ j : ℝ)|
    let archXY_val : ℝ := ∑ p ∈ spinProdEnsemble R₁ R₂,
      gaussProdWeight v₀ cCurv R₁ R₂ p *
        ((K₀ / N) * hatFuncFT (K₀ / N *
          ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
            (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ)))
    let errConst : ℝ :=
      (4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix * (Q₀ : ℝ) ^ 10 * K₀ ^ 2 *
        ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂) / N
    let errW_val : ℝ :=
      |(mobiusTailCoeff U xy : ℝ)| *
        Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
          (1 + 1 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2)
    ‖((mobiusTailCoeff U xy : ℤ) : ℂ) *
      ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) : ℝ) : ℂ) *
        ∑ q ∈ Finset.Ico 1 Q₀, ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
          ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
            ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
              (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - (n : ℤ)) *
            ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
              hatFuncFT (K₀ / N *
                ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ)‖ ≤
      B_dens * (|(mobiusTailCoeff U xy : ℝ)| *
        Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * archXY_val) +
      errConst * errW_val := by
  intro C_v archXY_val errConst errW_val
  have hX_pos : 0 < X := by linarith
  have hK₀_pos : 0 < K₀ := by linarith
  have hh_pos : 0 < K₀ / N := div_pos hK₀_pos hN
  have harch_nn : 0 ≤ archXY_val :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (sectorRamp_nonneg _ _ _)
      (mul_nonneg hh_pos.le (hatFuncFT_nonneg _))
  rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hh_pos.le)]
  let main_xy : ℂ :=
    (∑ q ∈ Finset.Ico 1 Q₀, apollonianNoncopLocalDensity0 v₀ xy.1 xy.2 (n : ℤ) q) *
      ∑ γ₁ ∈ (apollonianSpinBall R₁).attach, ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
        ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
          hatFuncFT (K₀ / N *
            ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
              (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ)
  let inner_xy : ℂ :=
    ∑ q ∈ Finset.Ico 1 Q₀, ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
      ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
        ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
          (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - (n : ℤ)) *
        ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
          hatFuncFT (K₀ / N *
            ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
              (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ)
  have htri_in : ‖inner_xy‖ ≤ ‖main_xy‖ + ‖inner_xy - main_xy‖ := by
    linarith [norm_le_norm_sub_add inner_xy main_xy]
  have hmain_le : (K₀ / N) * ‖main_xy‖ ≤ B_dens * archXY_val := by
    dsimp only [main_xy]
    rw [norm_mul]
    have harch_eq : (K₀ / N) * ‖∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
        ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
          ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
            hatFuncFT (K₀ / N *
              ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ)‖ =
        archXY_val := by
      have hcast : (∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
          ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
            ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
              hatFuncFT (K₀ / N *
                ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ)) =
          ((∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
            ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
              gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                hatFuncFT (K₀ / N *
                  ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ) := by
        push_cast; rfl
      have hsum_nn : 0 ≤ ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
          ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
            gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
              hatFuncFT (K₀ / N *
                ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ)) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (sectorRamp_nonneg _ _ _) (hatFuncFT_nonneg _)
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg hsum_nn]
      dsimp only [archXY_val]
      unfold spinProdEnsemble
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ₂ _ ↦ by ring
    calc (K₀ / N) * (‖∑ q ∈ Finset.Ico 1 Q₀,
          apollonianNoncopLocalDensity0 v₀ xy.1 xy.2 (n : ℤ) q‖ *
          ‖∑ γ₁ ∈ (apollonianSpinBall R₁).attach, ∑ γ₂ ∈ (apollonianSpinBall R₂).attach, _‖)
        = ‖∑ q ∈ Finset.Ico 1 Q₀,
            apollonianNoncopLocalDensity0 v₀ xy.1 xy.2 (n : ℤ) q‖ *
          ((K₀ / N) * ‖∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
            ∑ γ₂ ∈ (apollonianSpinBall R₂).attach, _‖) := by ring
      _ = ‖∑ q ∈ Finset.Ico 1 Q₀,
            apollonianNoncopLocalDensity0 v₀ xy.1 xy.2 (n : ℤ) q‖ * archXY_val := by
          rw [harch_eq]
      _ ≤ B_dens * archXY_val := mul_le_mul_of_nonneg_right hB_dens harch_nn
  let L_xy : ℝ := C_v * (2 / cCurv + 2 * Real.pi * K₀ *
    (4 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) + 1) / X ^ 2)
  have herr_in : ‖inner_xy - main_xy‖ ≤
      (4 ^ 8 : ℝ) * (Q₀ : ℝ) ^ 10 * hKO.cMix * (1 + L_xy) *
        ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂) := by
    have hdiff_eq : inner_xy - main_xy =
        ∑ q ∈ Finset.Ico 1 Q₀, ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
          ((∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
              ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - (n : ℤ)) *
              ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                hatFuncFT (K₀ / N *
                  ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ)) -
            apollonianNoncopLocalDensity0 v₀ xy.1 xy.2 (n : ℤ) q *
              ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
                ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                  hatFuncFT (K₀ / N *
                    ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                      (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ)) := by
      dsimp only [inner_xy, main_xy]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hdiff_eq]
    calc ‖∑ q ∈ Finset.Ico 1 Q₀, ∑ γ₁ ∈ (apollonianSpinBall R₁).attach, _‖
        ≤ ∑ q ∈ Finset.Ico 1 Q₀, ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
            ‖(∑ γ₂ ∈ (apollonianSpinBall R₂).attach, _) - _‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ q ∈ Finset.Ico 1 Q₀, ∑ _γ₁ ∈ (apollonianSpinBall R₁).attach,
            (((4 * q : ℝ) ^ 8) * (q : ℝ) * hKO.cMix * (1 + L_xy) *
              Real.exp (hKO.Θ₀ * R₂)) := by
          refine Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun γ₁ _ ↦ ?_
          have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
          have : NeZero (4 * q) := ⟨by omega⟩
          have : Finite (varjuGammaBar (4 * q)) :=
            Finite.of_injective
              (fun g : varjuGammaBar (4 * q) ↦
                fun i : Fin 2 ↦ fun j : Fin 2 ↦ ((g.val.val i j).re, (g.val.val i j).im))
              (fun g₁ g₂ h ↦ by
                apply Subtype.ext; apply Subtype.ext; apply Matrix.ext; intro i j
                have hij := congr_fun (congr_fun h i) j
                simp only [Prod.mk.injEq] at hij
                exact ZiMod.ext hij.1 hij.2)
          let : Fintype (varjuGammaBar (4 * q)) := Fintype.ofFinite _
          let rep : varjuGammaBar (4 * q) → apollonianSpinGroup := fun γ ↦
            (apollonianSpinMod_surjective (4 * q) γ).choose
          have hrep : ∀ γ : varjuGammaBar (4 * q), apollonianSpinMod (4 * q) (rep γ) = γ :=
            fun γ ↦ (apollonianSpinMod_surjective (4 * q) γ).choose_spec
          have hloc := apollonianNoncopLocalDensity0_eq_rep hdesc hq1 xy.1 xy.2 (n : ℤ) rep hrep
          rw [← hloc]
          exact section6_per_xy_equidist hKO hdesc hcCurv hR₂ hX_pos hN hK₀_pos hTX hq1
            rep hrep γ₁ xy.1 xy.2 (n : ℤ)
      _ ≤ ∑ _q ∈ Finset.Ico 1 Q₀, ∑ _γ₁ ∈ (apollonianSpinBall R₁).attach,
            ((4 ^ 8 : ℝ) * (Q₀ : ℝ) ^ 9 * hKO.cMix * (1 + L_xy) *
              Real.exp (hKO.Θ₀ * R₂)) := by
          refine Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun _ _ ↦ ?_
          have hq_le : (q : ℝ) ≤ (Q₀ : ℝ) := by
            exact_mod_cast (Finset.mem_Ico.mp hq).2.le
          have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
          have h1L : 0 ≤ 1 + L_xy := by
            dsimp only [L_xy, C_v]
            have hcv : 0 ≤ 12582912 * ∑ j : Fin 4, |(v₀ j : ℝ)| :=
              mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            positivity
          have hpow9 : ((4 * (q : ℝ)) ^ 8) * (q : ℝ) ≤ (4 ^ 8 : ℝ) * (Q₀ : ℝ) ^ 9 := by
            have h1 : (q : ℝ) ^ 9 ≤ (Q₀ : ℝ) ^ 9 := pow_le_pow_left₀ hq_nn hq_le 9
            have h2 : (4 * (q : ℝ)) ^ 8 * (q : ℝ) = (4 ^ 8 : ℝ) * (q : ℝ) ^ 9 := by ring
            rw [h2]; nlinarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow9 hKO.hcMix) h1L) (Real.exp_nonneg _)
      _ ≤ (4 ^ 8 : ℝ) * (Q₀ : ℝ) ^ 10 * hKO.cMix * (1 + L_xy) *
            ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_attach, Nat.card_Ico,
            nsmul_eq_mul, nsmul_eq_mul]
          have hQsub : ((Q₀ - 1 : ℕ) : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast Nat.sub_le Q₀ 1
          have h1L : 0 ≤ 1 + L_xy := by
            dsimp only [L_xy, C_v]
            have hcv : 0 ≤ 12582912 * ∑ j : Fin 4, |(v₀ j : ℝ)| :=
              mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            positivity
          have hrest_nn : 0 ≤ (4 ^ 8 : ℝ) * (Q₀ : ℝ) ^ 9 * hKO.cMix * (1 + L_xy) *
              ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂) := by
            have hcMix_nn : 0 ≤ hKO.cMix := hKO.hcMix
            positivity
          calc ((Q₀ - 1 : ℕ) : ℝ) * (((apollonianSpinBall R₁).card : ℝ) *
                ((4 ^ 8 : ℝ) * (Q₀ : ℝ) ^ 9 * hKO.cMix * (1 + L_xy) *
                  Real.exp (hKO.Θ₀ * R₂)))
              = ((Q₀ - 1 : ℕ) : ℝ) * ((4 ^ 8 : ℝ) * (Q₀ : ℝ) ^ 9 * hKO.cMix * (1 + L_xy) *
                  ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂)) := by ring
            _ ≤ (Q₀ : ℝ) * ((4 ^ 8 : ℝ) * (Q₀ : ℝ) ^ 9 * hKO.cMix * (1 + L_xy) *
                  ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂)) :=
                mul_le_mul_of_nonneg_right hQsub hrest_nn
            _ = (4 ^ 8 : ℝ) * (Q₀ : ℝ) ^ 10 * hKO.cMix * (1 + L_xy) *
                  ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂) := by ring
  have h1L_le : 1 + L_xy ≤
      (1 + C_v * (2 / cCurv + 30)) * K₀ *
        (1 + 1 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2) := by
    dsimp only [L_xy]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hX2 : (1 : ℝ) ≤ X ^ 2 := by nlinarith
    have hcv_nn : 0 ≤ C_v :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    set r : ℝ := ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2
    have hr_nn : 0 ≤ r := by positivity
    have hinvX2 : 1 / X ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hX2
    have h2pi : 2 * Real.pi * K₀ * (4 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) + 1) / X ^ 2 ≤
        30 * K₀ * (1 + r) := by
      have hlhs : 2 * Real.pi * K₀ * (4 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) + 1) / X ^ 2 =
          8 * Real.pi * K₀ * r + 2 * Real.pi * K₀ * (1 / X ^ 2) := by
        dsimp only [r]; ring
      rw [hlhs]
      have h1 : 8 * Real.pi * K₀ * r ≤ 30 * K₀ * r := by
        have hpi32 : 8 * Real.pi ≤ 30 := by linarith [Real.pi_lt_d2]
        have hKr : 0 ≤ K₀ * r := by positivity
        nlinarith
      have h2 : 2 * Real.pi * K₀ * (1 / X ^ 2) ≤ 30 * K₀ := by
        have h2a : 2 * Real.pi * K₀ * (1 / X ^ 2) ≤ 2 * Real.pi * K₀ * 1 :=
          mul_le_mul_of_nonneg_left hinvX2 (by positivity)
        nlinarith
      linarith
    have h3 : 1 + C_v * (2 / cCurv) ≤ (1 + C_v * (2 / cCurv)) * K₀ * (1 + r) := by
      have hnn : 0 ≤ 1 + C_v * (2 / cCurv) := by positivity
      have hk1r : 1 ≤ K₀ * (1 + r) := by nlinarith
      nlinarith
    have h4 : C_v * (2 * Real.pi * K₀ * (4 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) + 1) / X ^ 2) ≤
        C_v * (30 * K₀ * (1 + r)) := mul_le_mul_of_nonneg_left h2pi hcv_nn
    have hgoal : (1 + C_v * (2 / cCurv)) * K₀ * (1 + r) + C_v * (30 * K₀ * (1 + r)) =
        (1 + C_v * (2 / cCurv + 30)) * K₀ *
          (1 + 1 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2) := by
      dsimp only [r]; ring
    linarith
  have herr_term : |(mobiusTailCoeff U xy : ℝ)| *
      (Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N)) *
        ‖inner_xy - main_xy‖ ≤ errConst * errW_val := by
    dsimp only [errConst, errW_val]
    have hnn_a : 0 ≤ |(mobiusTailCoeff U xy : ℝ)| *
        Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by positivity
    have h1 : (K₀ / N) * ‖inner_xy - main_xy‖ ≤
        ((4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix * (Q₀ : ℝ) ^ 10 * K₀ ^ 2 *
          ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂) / N) *
            (1 + 1 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2) := by
      have hcMix_nn : 0 ≤ hKO.cMix := hKO.hcMix
      have hstep1 := mul_le_mul_of_nonneg_left herr_in hh_pos.le
      have hstep2 : (K₀ / N) * ((4 ^ 8 : ℝ) * (Q₀ : ℝ) ^ 10 * hKO.cMix * (1 + L_xy) *
          ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂)) ≤
        (K₀ / N) * ((4 ^ 8 : ℝ) * (Q₀ : ℝ) ^ 10 * hKO.cMix *
          ((1 + C_v * (2 / cCurv + 30)) * K₀ *
            (1 + 1 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2)) *
          ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂)) := by
        refine mul_le_mul_of_nonneg_left ?_ hh_pos.le
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1L_le (by positivity))
            (Nat.cast_nonneg _))
          (Real.exp_nonneg _)
      calc (K₀ / N) * ‖inner_xy - main_xy‖
          ≤ (K₀ / N) * ((4 ^ 8 : ℝ) * (Q₀ : ℝ) ^ 10 * hKO.cMix *
              ((1 + C_v * (2 / cCurv + 30)) * K₀ *
                (1 + 1 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2)) *
              ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂)) :=
            hstep1.trans hstep2
        _ = ((4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix * (Q₀ : ℝ) ^ 10 * K₀ ^ 2 *
              ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂) / N) *
                (1 + 1 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2) := by ring
    calc |(mobiusTailCoeff U xy : ℝ)| *
          (Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N)) *
            ‖inner_xy - main_xy‖
        = (|(mobiusTailCoeff U xy : ℝ)| *
            Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) *
              ((K₀ / N) * ‖inner_xy - main_xy‖) := by ring
      _ ≤ (|(mobiusTailCoeff U xy : ℝ)| *
            Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) *
              (((4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix * (Q₀ : ℝ) ^ 10 * K₀ ^ 2 *
                ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂) / N) *
                  (1 + 1 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 hnn_a
      _ = ((4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix * (Q₀ : ℝ) ^ 10 * K₀ ^ 2 *
            ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂) / N) *
            (|(mobiusTailCoeff U xy : ℝ)| *
              Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
                (1 + 1 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2)) := by ring
  have hmain_term : |(mobiusTailCoeff U xy : ℝ)| *
      (Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N)) *
        ‖main_xy‖ ≤
      B_dens * (|(mobiusTailCoeff U xy : ℝ)| *
        Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * archXY_val) := by
    have hnn_a : 0 ≤ |(mobiusTailCoeff U xy : ℝ)| *
        Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by positivity
    calc |(mobiusTailCoeff U xy : ℝ)| *
          (Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N)) *
            ‖main_xy‖
        = (|(mobiusTailCoeff U xy : ℝ)| *
            Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) *
              ((K₀ / N) * ‖main_xy‖) := by ring
      _ ≤ (|(mobiusTailCoeff U xy : ℝ)| *
            Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) *
              (B_dens * archXY_val) :=
          mul_le_mul_of_nonneg_left hmain_le hnn_a
      _ = B_dens * (|(mobiusTailCoeff U xy : ℝ)| *
            Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
              archXY_val) := by ring
  set pref : ℝ := |(mobiusTailCoeff U xy : ℝ)| *
      (Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N))
  have hnn_pref : 0 ≤ pref := by dsimp only [pref]; positivity
  calc pref * ‖inner_xy‖
      ≤ pref * (‖main_xy‖ + ‖inner_xy - main_xy‖) := mul_le_mul_of_nonneg_left htri_in hnn_pref
    _ = pref * ‖main_xy‖ + pref * ‖inner_xy - main_xy‖ := mul_add _ _ _
    _ ≤ B_dens * (|(mobiusTailCoeff U xy : ℝ)| *
          Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * archXY_val) +
        errConst * errW_val := add_le_add hmain_term herr_term

/-- **Theorem `thm:cMNtoMNU` (Section 6 Möbius-Truncation Major-Arc Difference Bound)**:
for every `ε > 0`, there exists `C_σ > 0` such that for any primitive Descartes quadruple `v₀`,
any `cCurv > 0`, `R₂ ≥ 0`, `1 ≤ X`, `0 < N`, `1 ≤ K₀ ≤ N`, `exp(R₁ + R₂) * X² = N`, `2 ≤ Q₀`,
`2 * K₀ * Q₀² ≤ N`, `1 ≤ U`, and any finite set `S : Finset ℕ` of integers `1 ≤ n ≤ N`:
$$\sum_{n \in S} \bigl\|M_N^U(n) - M_N^{\mathrm{cop}}(n)\bigr\|
  \le 10\, C_\sigma\, N^\varepsilon \Bigl(512 \frac{X^2}{U} + U\Bigr) |B(R_1)| |B(R_2)|
    + \frac{|S|}{N} \cdot 3 \cdot 4^8 (1 + C_v (2 / c_{\mathrm{curv}} + 30)) \cdot c_{\mathrm{mix}}
      \cdot Q_0^{10} K_0^2 \Bigl(512 \frac{X^2}{U} + U\Bigr) |B(R_1)| e^{\Theta_0 R_2}.$$ -/
theorem section6_majorArc_main_sub_cop_L1_le (hKO : KontorovichOhBisectorCounting)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      ∀ {v₀ : Fin 4 → ℤ} (_hdesc : descartesForm v₀ = 0)
        (_hprim : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j)
        {cCurv R₁ R₂ X N K₀ : ℝ}
        (_hcCurv : 0 < cCurv) (_hR₂ : 0 ≤ R₂) (_hX : 1 ≤ X) (_hN : 0 < N)
        (_hK₀ : 1 ≤ K₀) (_hK₀_le : K₀ ≤ N)
        (_hTX : Real.exp (R₁ + R₂) * X ^ 2 = N)
        {Q₀ U : ℕ} (_hQ₀ : 2 ≤ Q₀) (_hU : 1 ≤ U) (_hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N)
        (S : Finset ℕ) (_hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ N),
        let C_v : ℝ := 12582912 * ∑ j : Fin 4, |(v₀ j : ℝ)|
        ∑ n ∈ S,
            ‖majorArcTerm (fareySpike Q₀ N K₀) (gaussProdExpSumMain v₀ cCurv R₁ R₂ X U) (n : ℤ) -
              majorArcTerm (fareySpike Q₀ N K₀) (gaussProdExpSumCop v₀ cCurv R₁ R₂ X) (n : ℤ)‖ ≤
          10 * C_σ * N ^ ε * (512 * (X ^ 2 / (U : ℝ)) + (U : ℝ)) *
            ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) +
          ((S.card : ℝ) / N) * (3 * 4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix *
            (Q₀ : ℝ) ^ 10 * K₀ ^ 2 * (512 * (X ^ 2 / (U : ℝ)) + (U : ℝ)) *
            ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂) := by
  obtain ⟨C_σ, hCσ_pos, hnoncop⟩ := noncoprime_localDensity_sum_norm_le ε hε
  refine ⟨C_σ, hCσ_pos, ?_⟩
  intro v₀ hdesc hprim cCurv R₁ R₂ X N K₀ hcCurv hR₂ hX hN hK₀ hK₀_le hTX Q₀ U hQ₀ hU hdisj
    S hS C_v
  have hX_pos : 0 < X := by linarith
  have hK₀_pos : 0 < K₀ := by linarith
  have hc0_pos : 0 < Real.pi / X ^ 2 := by positivity
  have hh_pos : 0 < K₀ / N := div_pos hK₀_pos hN
  have hh_le : K₀ / N ≤ 1 := (div_le_one hN).mpr hK₀_le
  let archXY : ℤ × ℤ → ℕ → ℝ := fun xy n ↦
    ∑ p ∈ spinProdEnsemble R₁ R₂,
      gaussProdWeight v₀ cCurv R₁ R₂ p *
        ((K₀ / N) * hatFuncFT (K₀ / N *
          ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
            (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ)))
  have harchXY_nn : ∀ xy n, 0 ≤ archXY xy n := fun xy n ↦
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (sectorRamp_nonneg _ _ _)
      (mul_nonneg hh_pos.le (hatFuncFT_nonneg _))
  have harchXY_le : ∀ xy n,
      archXY xy n ≤ (K₀ / N) * ((spinProdEnsemble R₁ R₂).card : ℝ) := by
    intro xy n
    calc archXY xy n
        ≤ ∑ _p ∈ spinProdEnsemble R₁ R₂, (K₀ / N) := Finset.sum_le_sum fun p _ ↦ by
          have h1 : gaussProdWeight v₀ cCurv R₁ R₂ p ≤ 1 := sectorRamp_le_one _ _ _
          have h2 := hatFuncFT_le_one (K₀ / N *
            ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
              (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ))
          have h3 := hatFuncFT_nonneg (K₀ / N *
            ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
              (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ))
          have h23 : (K₀ / N) * hatFuncFT (K₀ / N *
            ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
              (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ)) ≤ K₀ / N := by nlinarith
          exact (mul_le_mul h1 h23 (mul_nonneg hh_pos.le h3) zero_le_one).trans (by simp)
      _ = (K₀ / N) * ((spinProdEnsemble R₁ R₂).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  let errConst : ℝ :=
    (4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix * (Q₀ : ℝ) ^ 10 * K₀ ^ 2 *
      ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂) / N
  let errW : ℤ × ℤ → ℝ := fun xy ↦
    |(mobiusTailCoeff U xy : ℝ)| *
      Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
        (1 + 1 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2)
  have herrW_sum := gauss2D_mobius_tail_weighted_tsum_le hX hU (by norm_num : (0 : ℝ) ≤ 1)
  have hpt_n : ∀ n ∈ S,
      ‖majorArcTerm (fareySpike Q₀ N K₀) (gaussProdExpSumMain v₀ cCurv R₁ R₂ X U) (n : ℤ) -
          majorArcTerm (fareySpike Q₀ N K₀) (gaussProdExpSumCop v₀ cCurv R₁ R₂ X) (n : ℤ)‖ ≤
        (C_σ * N ^ ε) *
          (∑' xy : ℤ × ℤ, |(mobiusTailCoeff U xy : ℝ)| *
            Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * archXY xy n) +
        errConst * ∑' xy : ℤ × ℤ, errW xy := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := hS n hn
    rw [majorArcTerm_fareySpike_main_sub_cop_eq v₀ cCurv R₁ R₂ X hX_pos U (n : ℤ)
      Q₀ N K₀ hQ₀ hN hK₀_pos hdisj]
    have hxy_bnd : ∀ xy : ℤ × ℤ,
        ‖((mobiusTailCoeff U xy : ℤ) : ℂ) *
          ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) : ℝ) : ℂ) *
            ∑ q ∈ Finset.Ico 1 Q₀, ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
              ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
                ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - (n : ℤ)) *
                ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                  hatFuncFT (K₀ / N *
                    ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                      (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ)‖ ≤
        (C_σ * N ^ ε) * (|(mobiusTailCoeff U xy : ℝ)| *
          Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * archXY xy n) +
        errConst * errW xy := fun xy ↦ by
      have hdens : ‖∑ q ∈ Finset.Ico 1 Q₀,
          apollonianNoncopLocalDensity0 v₀ xy.1 xy.2 (n : ℤ) q‖ ≤ C_σ * N ^ ε := by
        have h1 := hnoncop n Q₀ v₀ xy.1 xy.2 hn1 (by omega) hdesc (fun p hp _ ↦ hprim p hp)
        have hpow : (n : ℝ) ^ ε ≤ N ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg n) hnN hε.le
        exact h1.trans (mul_le_mul_of_nonneg_left hpow hCσ_pos.le)
      exact section6_mobius_diff_xy_bound hKO hdesc hcCurv hR₂ hX hN hK₀ hTX n xy hdens
    -- Sum hxy_bnd over xy : ℤ × ℤ
    have hsum_arch : Summable (fun xy : ℤ × ℤ ↦
        |(mobiusTailCoeff U xy : ℝ)| *
          Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * archXY xy n) := by
      refine Summable.of_nonneg_of_le
        (fun xy ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) (harchXY_nn xy n))
        (fun xy ↦ ?_)
        ((summable_gauss2D_real_local hc0_pos).mul_left
          (((U : ℝ) + 1) * ((K₀ / N) * ((spinProdEnsemble R₁ R₂).card : ℝ))))
      have h1 := mobiusTailCoeff_abs_le U xy
      have h2 := harchXY_le xy n
      have hnn1 : 0 ≤ |(mobiusTailCoeff U xy : ℝ)| *
          Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by positivity
      calc |(mobiusTailCoeff U xy : ℝ)| *
            Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * archXY xy n
          ≤ ((U : ℝ) + 1) * Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
              ((K₀ / N) * ((spinProdEnsemble R₁ R₂).card : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)) h2
              (harchXY_nn xy n) (by positivity)
        _ = ((U : ℝ) + 1) * ((K₀ / N) * ((spinProdEnsemble R₁ R₂).card : ℝ)) *
              Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by ring
    have hsum_rhs : Summable (fun xy : ℤ × ℤ ↦
        (C_σ * N ^ ε) * (|(mobiusTailCoeff U xy : ℝ)| *
          Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * archXY xy n) +
        errConst * errW xy) :=
      (hsum_arch.mul_left _).add (herrW_sum.1.mul_left _)
    have hnorm_sum : Summable (fun xy : ℤ × ℤ ↦
        ‖((mobiusTailCoeff U xy : ℤ) : ℂ) *
          ((Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * (K₀ / N) : ℝ) : ℂ) *
            ∑ q ∈ Finset.Ico 1 Q₀, ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
              ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
                ramanujanSum q (parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - (n : ℤ)) *
                ((gaussProdWeight v₀ cCurv R₁ R₂ (γ₁, γ₂) *
                  hatFuncFT (K₀ / N *
                    ((parabolicQuad (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) xy.1 xy.2 -
                      (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hxy_bnd hsum_rhs
    calc ‖∑' xy : ℤ × ℤ, _‖
        ≤ ∑' xy : ℤ × ℤ, ‖_‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' xy : ℤ × ℤ,
            ((C_σ * N ^ ε) * (|(mobiusTailCoeff U xy : ℝ)| *
              Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * archXY xy n) +
            errConst * errW xy) :=
          Summable.tsum_le_tsum hxy_bnd hnorm_sum hsum_rhs
      _ = (C_σ * N ^ ε) *
            (∑' xy : ℤ × ℤ, |(mobiusTailCoeff U xy : ℝ)| *
              Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * archXY xy n) +
          errConst * ∑' xy : ℤ × ℤ, errW xy := by
          rw [Summable.tsum_add (hsum_arch.mul_left _) (herrW_sum.1.mul_left _),
            tsum_mul_left, tsum_mul_left]
  -- Now sum hpt_n over n ∈ S!
  have hmain_L1 : ∑ n ∈ S,
      ∑' xy : ℤ × ℤ, |(mobiusTailCoeff U xy : ℝ)| *
        Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * archXY xy n ≤
      10 * (512 * (X ^ 2 / (U : ℝ)) + (U : ℝ)) *
        ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) := by
    have hsum_each : ∀ n ∈ S, Summable (fun xy : ℤ × ℤ ↦
        |(mobiusTailCoeff U xy : ℝ)| *
          Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * archXY xy n) := by
      intro n _
      refine Summable.of_nonneg_of_le
        (fun xy ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) (harchXY_nn xy n))
        (fun xy ↦ ?_)
        ((summable_gauss2D_real_local hc0_pos).mul_left
          (((U : ℝ) + 1) * ((K₀ / N) * ((spinProdEnsemble R₁ R₂).card : ℝ))))
      have h1 := mobiusTailCoeff_abs_le U xy
      have h2 := harchXY_le xy n
      calc |(mobiusTailCoeff U xy : ℝ)| *
            Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * archXY xy n
          ≤ ((U : ℝ) + 1) * Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
              ((K₀ / N) * ((spinProdEnsemble R₁ R₂).card : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)) h2
              (harchXY_nn xy n) (by positivity)
        _ = ((U : ℝ) + 1) * ((K₀ / N) * ((spinProdEnsemble R₁ R₂).card : ℝ)) *
              Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by ring
    rw [← Summable.tsum_finsetSum hsum_each]
    have hinner_n : ∀ xy : ℤ × ℤ,
        (∑ n ∈ S, |(mobiusTailCoeff U xy : ℝ)| *
          Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * archXY xy n) ≤
        10 * ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) *
          (|(mobiusTailCoeff U xy : ℝ)| *
            Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) := by
      intro xy
      rw [← Finset.mul_sum]
      have harch_sum : ∑ n ∈ S, archXY xy n ≤
          10 * ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) := by
        dsimp only [archXY]
        rw [Finset.sum_comm]
        calc ∑ p ∈ spinProdEnsemble R₁ R₂, ∑ n ∈ S,
                gaussProdWeight v₀ cCurv R₁ R₂ p *
                  ((K₀ / N) * hatFuncFT (K₀ / N *
                    ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                      (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ)))
            ≤ ∑ _p ∈ spinProdEnsemble R₁ R₂, (10 : ℝ) := Finset.sum_le_sum fun p _ ↦ by
              rw [← Finset.mul_sum]
              have h1 : gaussProdWeight v₀ cCurv R₁ R₂ p ≤ 1 := sectorRamp_le_one _ _ _
              have h2 := hatFuncFT_int_sum_le hh_pos hh_le
                (parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                  (spinProdMat R₁ R₂ p *ᵥ v₀) 0) S
              have h3 : 0 ≤ ∑ n ∈ S, (K₀ / N) * hatFuncFT (K₀ / N *
                  ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ)) :=
                Finset.sum_nonneg fun _ _ ↦ mul_nonneg hh_pos.le (hatFuncFT_nonneg _)
              exact (mul_le_mul h1 h2 h3 zero_le_one).trans (by norm_num)
          _ = 10 * ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              unfold spinProdEnsemble
              rw [Finset.card_product, Finset.card_attach, Finset.card_attach]
              push_cast; ring
      have hnn : 0 ≤ |(mobiusTailCoeff U xy : ℝ)| *
          Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by positivity
      calc |(mobiusTailCoeff U xy : ℝ)| *
            Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
              ∑ n ∈ S, archXY xy n
          ≤ |(mobiusTailCoeff U xy : ℝ)| *
              Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
                (10 * ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ)) :=
            mul_le_mul_of_nonneg_left harch_sum hnn
        _ = 10 * ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) *
              (|(mobiusTailCoeff U xy : ℝ)| *
                Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) := by ring
    have hmob0 := gauss2D_mobius_tail_weighted_tsum_le hX hU (le_refl (0 : ℝ))
    simp only [zero_mul, mul_zero, zero_div, add_zero, mul_one] at hmob0
    calc ∑' xy : ℤ × ℤ, ∑ n ∈ S, |(mobiusTailCoeff U xy : ℝ)| *
            Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * archXY xy n
        ≤ ∑' xy : ℤ × ℤ,
            10 * ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) *
              (|(mobiusTailCoeff U xy : ℝ)| *
                Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) :=
          Summable.tsum_le_tsum hinner_n (summable_sum hsum_each) (hmob0.1.mul_left _)
      _ = 10 * ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) *
            ∑' xy : ℤ × ℤ, |(mobiusTailCoeff U xy : ℝ)| *
              Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := tsum_mul_left
      _ ≤ 10 * ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) *
            (512 * (X ^ 2 / (U : ℝ)) + (U : ℝ)) :=
          mul_le_mul_of_nonneg_left hmob0.2 (by positivity)
      _ = 10 * (512 * (X ^ 2 / (U : ℝ)) + (U : ℝ)) *
            ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) := by ring
  have herr_L1 : (S.card : ℝ) * (errConst * ∑' xy : ℤ × ℤ, errW xy) ≤
      ((S.card : ℝ) / N) * (3 * 4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix *
        (Q₀ : ℝ) ^ 10 * K₀ ^ 2 * (512 * (X ^ 2 / (U : ℝ)) + (U : ℝ)) *
        ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂) := by
    have herr_nn : 0 ≤ errConst := by
      dsimp only [errConst, C_v]
      have hcv : 0 ≤ 12582912 * ∑ j : Fin 4, |(v₀ j : ℝ)| :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have hcMix_nn : 0 ≤ hKO.cMix := hKO.hcMix
      positivity
    have h1 := mul_le_mul_of_nonneg_left herrW_sum.2 herr_nn
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg S.card)
    calc (S.card : ℝ) * (errConst * ∑' xy : ℤ × ℤ, errW xy)
        ≤ (S.card : ℝ) * (errConst * ((512 * (X ^ 2 / (U : ℝ)) + (U : ℝ)) * (1 + 2 * 1))) := h2
      _ = ((S.card : ℝ) / N) * (3 * 4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix *
            (Q₀ : ℝ) ^ 10 * K₀ ^ 2 * (512 * (X ^ 2 / (U : ℝ)) + (U : ℝ)) *
            ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂) := by
          dsimp only [errConst]; ring
  calc ∑ n ∈ S,
          ‖majorArcTerm (fareySpike Q₀ N K₀) (gaussProdExpSumMain v₀ cCurv R₁ R₂ X U) (n : ℤ) -
            majorArcTerm (fareySpike Q₀ N K₀) (gaussProdExpSumCop v₀ cCurv R₁ R₂ X) (n : ℤ)‖
      ≤ ∑ n ∈ S,
          ((C_σ * N ^ ε) *
            (∑' xy : ℤ × ℤ, |(mobiusTailCoeff U xy : ℝ)| *
              Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * archXY xy n) +
          errConst * ∑' xy : ℤ × ℤ, errW xy) := Finset.sum_le_sum hpt_n
    _ = (C_σ * N ^ ε) * (∑ n ∈ S, ∑' xy : ℤ × ℤ, |(mobiusTailCoeff U xy : ℝ)| *
            Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * archXY xy n) +
        (S.card : ℝ) * (errConst * ∑' xy : ℤ × ℤ, errW xy) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_σ * N ^ ε) * (10 * (512 * (X ^ 2 / (U : ℝ)) + (U : ℝ)) *
          ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ)) +
        ((S.card : ℝ) / N) * (3 * 4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix *
          (Q₀ : ℝ) ^ 10 * K₀ ^ 2 * (512 * (X ^ 2 / (U : ℝ)) + (U : ℝ)) *
          ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂) :=
        add_le_add (mul_le_mul_of_nonneg_left hmain_L1 (by positivity)) herr_L1
    _ = 10 * C_σ * N ^ ε * (512 * (X ^ 2 / (U : ℝ)) + (U : ℝ)) *
          ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) +
        ((S.card : ℝ) / N) * (3 * 4 ^ 8 * (1 + C_v * (2 / cCurv + 30))) * hKO.cMix *
          (Q₀ : ℝ) ^ 10 * K₀ ^ 2 * (512 * (X ^ 2 / (U : ℝ)) + (U : ℝ)) *
          ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂) := by ring

end Papers.arxiv_1205_4416

/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.BilinearCircleMethodMain
public import Papers.arxiv_1205_4416.ExternalSpectralInputs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Section 6 Major-Arc Decomposition, Archimedean Weight, and Lower Bound

Connects `fareySpike Q₀ N K₀`, `bilinearExpSumMain v₀ Ω X U`, and the unconditional full-modulus
singular-series lower bound (`apollonian_singularSeries_lower_of_admissible`) into the concrete
Section 6 major-arc analysis:
- `bilinearExpSumMain_periodic`: `1`-periodicity of `bilinearExpSumMain v₀ Ω X U`,
- `majorArcTerm_fareySpike_bilinearExpSumSlice_eq` and
  `majorArcTerm_fareySpike_bilinearExpSumMain_eq`: exact local Farey-sum Fourier expansion of
  `majorArcTerm (fareySpike Q₀ N K₀) (bilinearExpSumMain v₀ Ω X U) n`,
- `bilinearCoprimeArchWeight` & `bilinearArchWeight`: the concrete Section 6 Archimedean weights
  on `Ω ×ˢ coprimeBox X` and its Möbius truncation at `U`, with `bilinearCoprimeArchWeight_nonneg`,
  `bilinearCoprimeArchWeight_ge_of_window_card`, and `bilinearCoprimeArchWeight_sub_trunc_le`,
- `bilinearMajorMain` & `bilinearMajorMain_lower_of_admissible`: combines the unconditional
  singular-series lower bound with an Archimedean lower bound to produce the exact `hM_lower`
  lower bound `c_maj * N^(-ε) * T^(δ - 1) ≤ bilinearMajorMain ... n` on admissible curvatures.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory ArithmeticFunction

/-! ### 1. Periodicity and Exact Farey-Spike Major-Arc Expansion -/

/-- `bilinearExpSumSlice v₀ Ω X d` is `1`-periodic on `ℝ`. -/
theorem bilinearExpSumSlice_periodic (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X d : ℕ) (θ : ℝ) :
    bilinearExpSumSlice v₀ Ω X d (θ + 1) = bilinearExpSumSlice v₀ Ω X d θ := by
  unfold bilinearExpSumSlice
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun uv _ ↦ ?_
  set m : ℤ := (d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0
  have h1 : 2 * ↑Real.pi * Complex.I * ((θ + 1 : ℝ) : ℂ) * (m : ℂ) =
      2 * ↑Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) +
        (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `bilinearExpSumMain v₀ Ω X U` is `1`-periodic on `ℝ`. -/
theorem bilinearExpSumMain_periodic (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X U : ℕ) (θ : ℝ) :
    bilinearExpSumMain v₀ Ω X U (θ + 1) = bilinearExpSumMain v₀ Ω X U θ := by
  unfold bilinearExpSumMain
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [bilinearExpSumSlice_periodic]

private lemma continuous_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun θ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun θ ↦ ∑ i ∈ insert a s, f i θ) = fun θ ↦ f a θ + ∑ i ∈ s, f i θ := by
      ext θ; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `bilinearExpSumSlice v₀ Ω X d` is continuous on `ℝ`. -/
theorem continuous_bilinearExpSumSlice (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X d : ℕ) :
    Continuous (bilinearExpSumSlice v₀ Ω X d) := by
  unfold bilinearExpSumSlice
  refine continuous_finset_sum_c Ω _ fun g _ ↦
    continuous_finset_sum_c (nonzeroBox (X / d)) _ fun uv _ ↦ ?_
  exact Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
    continuous_const)

/-- **Exact Farey-Spike Major-Arc Expansion for a Single Möbius Slice**:
applies `majorArcTerm_eq_local_sum` to `bilinearExpSumSlice v₀ Ω X d`. -/
theorem majorArcTerm_fareySpike_bilinearExpSumSlice_eq
    (v₀ : Fin 4 → ℤ) (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X d : ℕ) (n : ℤ)
    (Q₀ : ℕ) (N K₀ : ℝ)
    (hQ₀ : 2 ≤ Q₀) (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N) :
    majorArcTerm (fareySpike Q₀ N K₀) (bilinearExpSumSlice v₀ Ω X d) n =
      ∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∑ p ∈ Ω ×ˢ nonzeroBox (X / d),
            let k : ℤ := (d : ℤ) ^ 2 * parabolicQuad (p.1 *ᵥ v₀) p.2.1 p.2.2 - (p.1 *ᵥ v₀) 0
            Complex.exp (2 * Real.pi * Complex.I *
              (((r : ℤ) * (k - n) : ℤ) : ℝ) / (q : ℝ)) *
            ∫ β in (-K₀ / N)..(K₀ / N),
              (hatFunc (N / K₀ * β) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * β * ((k - n : ℤ) : ℝ)) := by
  have hfun : bilinearExpSumSlice v₀ Ω X d = fun θ : ℝ ↦
      ∑ p ∈ Ω ×ˢ nonzeroBox (X / d),
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
          ((((d : ℤ) ^ 2 * parabolicQuad (p.1 *ᵥ v₀) p.2.1 p.2.2 -
            (p.1 *ᵥ v₀) 0 : ℤ) : ℝ) : ℂ)) := by
    ext θ
    unfold bilinearExpSumSlice
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun uv _ ↦ ?_
    simp
  rw [hfun]
  exact majorArcTerm_eq_local_sum (Ω ×ˢ nonzeroBox (X / d))
    (fun p ↦ (d : ℤ) ^ 2 * parabolicQuad (p.1 *ᵥ v₀) p.2.1 p.2.2 - (p.1 *ᵥ v₀) 0)
    n Q₀ N K₀ hQ₀ hN hK₀ hdisj

private lemma integral_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ θ in (0 : ℝ)..1, ∑ i ∈ s, f i θ = ∑ i ∈ s, ∫ θ in (0 : ℝ)..1, f i θ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun θ ↦ ∑ i ∈ insert a s, f i θ) = fun θ ↦ f a θ + ∑ i ∈ s, f i θ := by
      ext θ; exact Finset.sum_insert ha
    rw [heq, intervalIntegral.integral_add
      ((hf a (Finset.mem_insert_self a s)).intervalIntegrable 0 1)
      ((continuous_finset_sum_c s f fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi)).intervalIntegrable 0 1),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Exact Farey-Spike Major-Arc Expansion for `bilinearExpSumMain`**:
expresses `majorArcTerm (fareySpike Q₀ N K₀) (bilinearExpSumMain v₀ Ω X U) n` as the exact
Möbius-weighted sum over `1 ≤ d ≤ U` of the local Farey $\beta$-integrals. -/
theorem majorArcTerm_fareySpike_bilinearExpSumMain_eq
    (v₀ : Fin 4 → ℤ) (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X U : ℕ) (n : ℤ)
    (Q₀ : ℕ) (N K₀ : ℝ)
    (hQ₀ : 2 ≤ Q₀) (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N) :
    majorArcTerm (fareySpike Q₀ N K₀) (bilinearExpSumMain v₀ Ω X U) n =
      ∑ d ∈ Finset.Icc 1 U, ((moebius d : ℤ) : ℂ) *
        ∑ q ∈ Finset.Ico 1 Q₀,
          ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            ∑ p ∈ Ω ×ˢ nonzeroBox (X / d),
              let k : ℤ := (d : ℤ) ^ 2 * parabolicQuad (p.1 *ᵥ v₀) p.2.1 p.2.2 - (p.1 *ᵥ v₀) 0
              Complex.exp (2 * Real.pi * Complex.I *
                (((r : ℤ) * (k - n) : ℤ) : ℝ) / (q : ℝ)) *
              ∫ β in (-K₀ / N)..(K₀ / N),
                (hatFunc (N / K₀ * β) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * β * ((k - n : ℤ) : ℝ)) := by
  unfold majorArcTerm fourierCoeffUnit bilinearExpSumMain
  dsimp only
  have hrew : (fun θ : ℝ ↦ fareySpike Q₀ N K₀ θ *
      (∑ d ∈ Finset.Icc 1 U, ((moebius d : ℤ) : ℂ) * bilinearExpSumSlice v₀ Ω X d θ) *
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))) =
      fun θ : ℝ ↦ ∑ d ∈ Finset.Icc 1 U, ((moebius d : ℤ) : ℂ) *
        (fareySpike Q₀ N K₀ θ * bilinearExpSumSlice v₀ Ω X d θ *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))) := by
    ext θ
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [hrew, integral_finset_sum_c]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact majorArcTerm_fareySpike_bilinearExpSumSlice_eq v₀ Ω X d n Q₀ N K₀ hQ₀ hN hK₀ hdisj
  · intro d _
    refine continuous_const.mul
      (((fareySpike_continuous Q₀ N K₀).mul (continuous_bilinearExpSumSlice v₀ Ω X d)).mul ?_)
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-! ### 2. Concrete Section 6 Bilinear Archimedean Weight & Möbius Truncation -/

/-- Un-truncated coprime Section 6 Archimedean weight on `Ω ×ˢ coprimeBox X`:
$$\mathcal{A}^{\mathrm{cop}}_{v_0, \Omega, X, N, K_0}(n) = \frac{K_0}{N}
  \sum_{g \in \Omega} \sum_{(x, y) \in \mathrm{coprimeBox}(X)}
  \hat{\mathfrak{t}}\!\left(\frac{K_0}{N}(f_{g v_0}(x, y) - (g v_0)_0 - n)\right).$$ -/
@[expose] noncomputable def bilinearCoprimeArchWeight (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X : ℕ) (N K₀ : ℝ) (n : ℤ) : ℝ :=
  (K₀ / N) * ∑ g ∈ Ω, ∑ xy ∈ coprimeBox X,
    hatFuncFT (K₀ / N * (((parabolicQuad (g *ᵥ v₀) xy.1 xy.2 - (g *ᵥ v₀) 0 - n : ℤ) : ℝ)))

/-- Möbius-truncated Section 6 Archimedean weight at cutoff `U`:
$$\mathcal{A}_{v_0, \Omega, X, U, N, K_0}(n) = \frac{K_0}{N} \sum_{d = 1}^{U} \mu(d)
  \sum_{g \in \Omega} \sum_{(u, v) \in \mathrm{nonzeroBox}(X/d)}
  \hat{\mathfrak{t}}\!\left(\frac{K_0}{N}(d^2 f_{g v_0}(u, v) - (g v_0)_0 - n)\right).$$ -/
@[expose] noncomputable def bilinearArchWeight (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X U : ℕ) (N K₀ : ℝ) (n : ℤ) : ℝ :=
  (K₀ / N) * ∑ d ∈ Finset.Icc 1 U, ((moebius d : ℤ) : ℝ) *
    ∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
      hatFuncFT (K₀ / N *
        ((((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 - n : ℤ) : ℝ)))

/-- `bilinearCoprimeArchWeight` is nonnegative whenever `0 < N` and `0 < K₀`. -/
theorem bilinearCoprimeArchWeight_nonneg (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X : ℕ) {N K₀ : ℝ}
    (hN : 0 < N) (hK₀ : 0 < K₀) (n : ℤ) :
    0 ≤ bilinearCoprimeArchWeight v₀ Ω X N K₀ n := by
  unfold bilinearCoprimeArchWeight
  refine mul_nonneg (div_nonneg hK₀.le hN.le) ?_
  exact Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun xy _ ↦ hatFuncFT_nonneg _

/-- Lower bound for `bilinearCoprimeArchWeight` from the cardinality of bilinear pairs
landing in the Archimedean window `|f_{g v₀}(x, y) - (g v₀)_0 - n| < N / (2 * K₀)`. -/
theorem bilinearCoprimeArchWeight_ge_of_window_card (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X : ℕ) {N K₀ : ℝ}
    (hN : 0 < N) (hK₀ : 0 < K₀) (n : ℤ) :
    (2 / 5 : ℝ) * (K₀ / N) *
        (((Ω ×ˢ coprimeBox X).filter (fun p ↦
          |((parabolicQuad (p.1 *ᵥ v₀) p.2.1 p.2.2 - (p.1 *ᵥ v₀) 0 - n : ℤ) : ℝ)| <
            N / (2 * K₀))).card : ℝ) ≤
      bilinearCoprimeArchWeight v₀ Ω X N K₀ n := by
  unfold bilinearCoprimeArchWeight
  set W := (Ω ×ˢ coprimeBox X).filter (fun p ↦
    |((parabolicQuad (p.1 *ᵥ v₀) p.2.1 p.2.2 - (p.1 *ᵥ v₀) 0 - n : ℤ) : ℝ)| < N / (2 * K₀))
  have hsum_ge : (2 / 5 : ℝ) * (W.card : ℝ) ≤
      ∑ g ∈ Ω, ∑ xy ∈ coprimeBox X,
        hatFuncFT (K₀ / N *
          (((parabolicQuad (g *ᵥ v₀) xy.1 xy.2 - (g *ᵥ v₀) 0 - n : ℤ) : ℝ))) := by
    rw [← Finset.sum_product']
    calc (2 / 5 : ℝ) * (W.card : ℝ)
        = ∑ _p ∈ W, (2 / 5 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ p ∈ W, hatFuncFT (K₀ / N *
            (((parabolicQuad (p.1 *ᵥ v₀) p.2.1 p.2.2 - (p.1 *ᵥ v₀) 0 - n : ℤ) : ℝ))) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hlt : |((parabolicQuad (p.1 *ᵥ v₀) p.2.1 p.2.2 - (p.1 *ᵥ v₀) 0 - n : ℤ) : ℝ)| <
              N / (2 * K₀) := (Finset.mem_filter.mp hp).2
          have harg : |K₀ / N *
              (((parabolicQuad (p.1 *ᵥ v₀) p.2.1 p.2.2 - (p.1 *ᵥ v₀) 0 - n : ℤ) : ℝ))| <
              1 / 2 := by
            rw [abs_mul, abs_of_pos (div_pos hK₀ hN)]
            have h1 := mul_lt_mul_of_pos_left hlt (div_pos hK₀ hN)
            refine h1.trans_eq ?_
            field_simp [hN.ne', hK₀.ne']
          exact (hatFuncFT_gt_two_fifths harg).le
      _ ≤ ∑ p ∈ Ω ×ˢ coprimeBox X, hatFuncFT (K₀ / N *
            (((parabolicQuad (p.1 *ᵥ v₀) p.2.1 p.2.2 - (p.1 *ᵥ v₀) 0 - n : ℤ) : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ hatFuncFT_nonneg _)
  have hKN_nn : 0 ≤ K₀ / N := div_nonneg hK₀.le hN.le
  calc (2 / 5 : ℝ) * (K₀ / N) * (W.card : ℝ)
      = (K₀ / N) * ((2 / 5 : ℝ) * (W.card : ℝ)) := by ring
    _ ≤ (K₀ / N) * _ := mul_le_mul_of_nonneg_left hsum_ge hKN_nn

/-- Pointwise Möbius-truncation error between `bilinearCoprimeArchWeight` and
`bilinearArchWeight` at cutoff `1 ≤ U ≤ X`:
$$\bigl|\mathcal{A}^{\mathrm{cop}}(n) - \mathcal{A}_{U}(n)\bigr|
  \le \frac{K_0}{N} \cdot \frac{9 \, |\Omega| \, X^2}{U}.$$ -/
theorem bilinearCoprimeArchWeight_sub_trunc_le (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) {X U : ℕ} (hU : 1 ≤ U) (hUX : U ≤ X)
    {N K₀ : ℝ} (hN : 0 < N) (hK₀ : 0 < K₀) (n : ℤ) :
    |bilinearCoprimeArchWeight v₀ Ω X N K₀ n - bilinearArchWeight v₀ Ω X U N K₀ n| ≤
      (K₀ / N) * (9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 / (U : ℝ)) := by
  -- Express coprimeBox sum via coprimeBox_sum_eq_moebius (taking real parts)
  have hcop_eq : ∀ g ∈ Ω,
      ∑ xy ∈ coprimeBox X,
        hatFuncFT (K₀ / N *
          (((parabolicQuad (g *ᵥ v₀) xy.1 xy.2 - (g *ᵥ v₀) 0 - n : ℤ) : ℝ))) =
      ∑ d ∈ Finset.Icc 1 X, ((moebius d : ℤ) : ℝ) *
        ∑ uv ∈ nonzeroBox (X / d),
          hatFuncFT (K₀ / N *
            ((((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 - n : ℤ) : ℝ))) := by
    intro g _
    have hC := coprimeBox_sum_eq_moebius X (fun xy : ℤ × ℤ ↦
      ((hatFuncFT (K₀ / N *
        (((parabolicQuad (g *ᵥ v₀) xy.1 xy.2 - (g *ᵥ v₀) 0 - n : ℤ) : ℝ))) : ℝ) : ℂ))
    have hRe := congrArg Complex.re hC
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, sub_zero] at hRe
    refine hRe.trans (Finset.sum_congr rfl fun d _ ↦ ?_)
    congr 1
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    have hhom : parabolicQuad (g *ᵥ v₀) ((d : ℤ) * uv.1) ((d : ℤ) * uv.2) =
        (d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 := by
      unfold parabolicQuad; ring
    rw [hhom]
  have hdiff_eq : bilinearCoprimeArchWeight v₀ Ω X N K₀ n - bilinearArchWeight v₀ Ω X U N K₀ n =
      (K₀ / N) * ∑ d ∈ Finset.Ioc U X, ((moebius d : ℤ) : ℝ) *
        ∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
          hatFuncFT (K₀ / N *
            ((((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 - n : ℤ) : ℝ))) := by
    unfold bilinearCoprimeArchWeight bilinearArchWeight
    rw [← mul_sub]
    congr 1
    have h1 : ∑ g ∈ Ω, ∑ xy ∈ coprimeBox X,
          hatFuncFT (K₀ / N *
            (((parabolicQuad (g *ᵥ v₀) xy.1 xy.2 - (g *ᵥ v₀) 0 - n : ℤ) : ℝ))) =
        ∑ d ∈ Finset.Icc 1 X, ((moebius d : ℤ) : ℝ) *
          ∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
            hatFuncFT (K₀ / N *
              ((((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 -
                (g *ᵥ v₀) 0 - n : ℤ) : ℝ))) := by
      rw [Finset.sum_congr rfl hcop_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.mul_sum]
    rw [h1]
    have hsplit : Finset.Icc 1 X = Finset.Icc 1 U ∪ Finset.Ioc U X := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 U) (Finset.Ioc U X) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hd1 hd2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hdiff_eq, abs_mul, abs_of_pos (div_pos hK₀ hN)]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hK₀.le hN.le)
  -- Bound the tail sum over d ∈ Ioc U X
  have htail_abs :
      |∑ d ∈ Finset.Ioc U X, ((moebius d : ℤ) : ℝ) *
        ∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
          hatFuncFT (K₀ / N *
            ((((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 - n : ℤ) : ℝ)))| ≤
      ∑ d ∈ Finset.Ioc U X, (Ω.card : ℝ) * ((nonzeroBox (X / d)).card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
    rw [abs_mul]
    have hmu : |((moebius d : ℤ) : ℝ)| ≤ 1 := by
      by_cases hsq : Squarefree d
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
        simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp
    have hinner_nn : 0 ≤ ∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
        hatFuncFT (K₀ / N *
          ((((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 - n : ℤ) : ℝ))) :=
      Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun uv _ ↦ hatFuncFT_nonneg _
    rw [abs_of_nonneg hinner_nn]
    have hinner_le : ∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
          hatFuncFT (K₀ / N *
            ((((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 - n : ℤ) : ℝ))) ≤
        (Ω.card : ℝ) * ((nonzeroBox (X / d)).card : ℝ) := by
      calc _ ≤ ∑ _g ∈ Ω, ∑ _uv ∈ nonzeroBox (X / d), (1 : ℝ) :=
            Finset.sum_le_sum fun g _ ↦ Finset.sum_le_sum fun uv _ ↦ hatFuncFT_le_one _
        _ = (Ω.card : ℝ) * ((nonzeroBox (X / d)).card : ℝ) := by simp
    calc |((moebius d : ℤ) : ℝ)| * _ ≤ 1 * ((Ω.card : ℝ) * ((nonzeroBox (X / d)).card : ℝ)) :=
          mul_le_mul hmu hinner_le hinner_nn zero_le_one
      _ = (Ω.card : ℝ) * ((nonzeroBox (X / d)).card : ℝ) := one_mul _
  refine htail_abs.trans ?_
  rw [← Finset.mul_sum]
  -- Bound ∑ d ∈ Ioc U X, #(nonzeroBox (X / d)) ≤ 9 * X^2 / U
  have hbox_sum : ∑ d ∈ Finset.Ioc U X, ((nonzeroBox (X / d)).card : ℝ) ≤
      9 * (X : ℝ) ^ 2 / (U : ℝ) := by
    have hcard_box : ∀ m : ℕ, ((nonzeroBox m).card : ℝ) ≤ 9 * (m : ℝ) ^ 2 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [nonzeroBox]
      · have hsub : nonzeroBox m ⊆
            Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ) :=
          Finset.erase_subset _ _
        have h1 : (nonzeroBox m).card ≤ (2 * m + 1) ^ 2 := by
          have h2 := Finset.card_le_card hsub
          rw [Finset.card_product] at h2
          have hIcc : (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 := by
            rw [Int.card_Icc]; omega
          rw [hIcc, ← sq] at h2
          exact h2
        have h1R : ((nonzeroBox m).card : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 2 := by exact_mod_cast h1
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
    have hstep1 : ∑ d ∈ Finset.Ioc U X, ((nonzeroBox (X / d)).card : ℝ) ≤
        9 * (X : ℝ) ^ 2 * ∑ d ∈ Finset.Ioc U X, (1 / ((d : ℝ) ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        have := (Finset.mem_Ioc.mp hd).1; exact_mod_cast lt_of_lt_of_le (by omega) this
      have hdiv : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := Nat.cast_div_le
      calc ((nonzeroBox (X / d)).card : ℝ)
          ≤ 9 * ((X / d : ℕ) : ℝ) ^ 2 := hcard_box (X / d)
        _ ≤ 9 * ((X : ℝ) / (d : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv 2) (by norm_num)
        _ = 9 * (X : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by ring
    have htelesc : ∑ d ∈ Finset.Ioc U X, (1 / ((d : ℝ) ^ 2)) ≤ 1 / (U : ℝ) := by
      have hterm : ∀ d ∈ Finset.Ioc U X,
          (1 / ((d : ℝ) ^ 2)) ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
        intro d hd
        have hd_gt : U < d := (Finset.mem_Ioc.mp hd).1
        have hd2 : 2 ≤ d := by omega
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hdm1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
        have hdm1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        rw [hdm1_eq] at hdm1_pos ⊢
        rw [div_sub_div _ _ hdm1_pos.ne' hd_pos.ne', one_mul, mul_one]
        have hsub1 : (d : ℝ) - ((d : ℝ) - 1) = 1 := by ring
        rw [hsub1]
        -- Goal: 1 / d^2 ≤ 1 / ((d - 1) * d)
        exact one_div_le_one_div_of_le (mul_pos hdm1_pos hd_pos) (by nlinarith)
      refine (Finset.sum_le_sum hterm).trans ?_
      -- Telescoping sum over Ioc U X
      have htel : ∀ k : ℕ, ∑ d ∈ Finset.Ioc U (U + k),
          (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) = 1 / (U : ℝ) - 1 / ((U + k : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hIoc : Finset.Ioc U (U + (k + 1)) =
              insert (U + k + 1) (Finset.Ioc U (U + k)) := by
            ext d; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnot : U + k + 1 ∉ Finset.Ioc U (U + k) := by simp
          rw [hIoc, Finset.sum_insert hnot, ih]
          have hsub : U + k + 1 - 1 = U + k := by omega
          rw [hsub]; push_cast; ring
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hUX
      rw [htel k]
      have hpos : (0 : ℝ) ≤ 1 / ((U + k : ℕ) : ℝ) := by positivity
      linarith
    calc ∑ d ∈ Finset.Ioc U X, ((nonzeroBox (X / d)).card : ℝ)
        ≤ 9 * (X : ℝ) ^ 2 * ∑ d ∈ Finset.Ioc U X, (1 / ((d : ℝ) ^ 2)) := hstep1
      _ ≤ 9 * (X : ℝ) ^ 2 * (1 / (U : ℝ)) :=
          mul_le_mul_of_nonneg_left htelesc (by positivity)
      _ = 9 * (X : ℝ) ^ 2 / (U : ℝ) := by ring
  calc (Ω.card : ℝ) * ∑ d ∈ Finset.Ioc U X, ((nonzeroBox (X / d)).card : ℝ)
      ≤ (Ω.card : ℝ) * (9 * (X : ℝ) ^ 2 / (U : ℝ)) :=
        mul_le_mul_of_nonneg_left hbox_sum (Nat.cast_nonneg _)
    _ = 9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 / (U : ℝ) := by ring

/-! ### 3. Concrete Section 6 Major-Arc Main Term & Lower Bound on Admissible Curvatures -/

/-- The concrete Section 6 major-arc main term at coordinate `i : Fin 4`:
$$\mathcal{M}^{\mathrm{main}}_{v_0, i}(n) =
  \operatorname{Re}\!\left(\sum_{1 \le q < Q_0} \sigma^{\mathrm{full}}_q(v_0, i, n)\right)
  \cdot \mathcal{A}_{v_0, \Omega, X, U, N, K_0}(n).$$ -/
@[expose] noncomputable def bilinearMajorMain (v₀ : Fin 4 → ℤ) (i : Fin 4)
    (Q₀ : ℕ) (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X U : ℕ) (N K₀ : ℝ) (n : ℕ) : ℝ :=
  (∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 v₀ i (n : ℤ) q).re *
    bilinearArchWeight v₀ Ω X U N K₀ (n : ℤ)

/-- **Unconditional Section 6 Major-Arc Main-Term Lower Bound on Admissible Curvatures**:
combines `apollonian_singularSeries_lower_of_admissible` with an Archimedean lower bound
`c_arch * T ^ (δ - 1) ≤ bilinearArchWeight v₀ Ω X U N K₀ n` to yield the exact `hM_lower`
bound `c_S * c_arch * N ^ (-ε) * T ^ (δ - 1) ≤ bilinearMajorMain ... n` for every admissible
curvature `n ∈ (N/2, N]` of a primitive Descartes quadruple `v₀`. -/
theorem bilinearMajorMain_lower_of_admissible (ε : ℝ) (hε : 0 < ε) :
    ∃ c_S C_Q : ℝ, 0 < c_S ∧ 0 < C_Q ∧
      ∀ (N n Q₀ : ℕ) (v₀ : Fin 4 → ℤ)
        (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X U : ℕ) (K₀ T δ c_arch : ℝ),
        1 ≤ n → n ≤ N → 2 ^ 13 ≤ Q₀ → C_Q * (N : ℝ) ^ (4 * ε) ≤ (Q₀ : ℝ) →
        0 < T → 0 ≤ c_arch →
        descartesForm v₀ = 0 →
        Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1 →
        (n : ℤ) ∈ admissibleCurvatures v₀ →
        c_arch * T ^ (δ - 1) ≤ bilinearArchWeight v₀ Ω X U (N : ℝ) K₀ (n : ℤ) →
        ∃ i : Fin 4,
          (c_S * c_arch) * (N : ℝ) ^ (-ε) * T ^ (δ - 1) ≤
            bilinearMajorMain v₀ i Q₀ Ω X U (N : ℝ) K₀ n := by
  obtain ⟨c_S, C_Q, hc_S, hC_Q, hsing⟩ := apollonian_singularSeries_lower_of_admissible ε hε
  refine ⟨c_S, C_Q, hc_S, hC_Q, ?_⟩
  intro N n Q₀ v₀ Ω X U K₀ T δ c_arch hn1 hnN hQ₀ hQ₀_lb hT hc_arch hdesc hprim hadm harch
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le hn1 hnN)
  have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
  have hQ₀_n : C_Q * (n : ℝ) ^ (4 * ε) ≤ (Q₀ : ℝ) := by
    have hpow : (n : ℝ) ^ (4 * ε) ≤ (N : ℝ) ^ (4 * ε) :=
      Real.rpow_le_rpow hn_pos.le hn_le_N (by positivity)
    exact (mul_le_mul_of_nonneg_left hpow hC_Q.le).trans hQ₀_lb
  obtain ⟨i, hi⟩ := hsing n Q₀ v₀ hn1 hQ₀ hQ₀_n hdesc hprim hadm
  refine ⟨i, ?_⟩
  unfold bilinearMajorMain
  have hN_neg_le : (N : ℝ) ^ (-ε) ≤ (n : ℝ) ^ (-ε) := by
    rw [Real.rpow_neg hN_pos.le, Real.rpow_neg hn_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
      (Real.rpow_le_rpow hn_pos.le hn_le_N hε.le)
  have hS_lb : c_S * (N : ℝ) ^ (-ε) ≤
      (∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 v₀ i (n : ℤ) q).re :=
    (mul_le_mul_of_nonneg_left hN_neg_le hc_S.le).trans hi
  have harch_nn : 0 ≤ c_arch * T ^ (δ - 1) := mul_nonneg hc_arch (Real.rpow_pos_of_pos hT _).le
  have hS_nn : 0 ≤ c_S * (N : ℝ) ^ (-ε) := mul_nonneg hc_S.le (Real.rpow_pos_of_pos hN_pos _).le
  calc (c_S * c_arch) * (N : ℝ) ^ (-ε) * T ^ (δ - 1)
      = (c_S * (N : ℝ) ^ (-ε)) * (c_arch * T ^ (δ - 1)) := by ring
    _ ≤ (∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 v₀ i (n : ℤ) q).re *
          bilinearArchWeight v₀ Ω X U (N : ℝ) K₀ (n : ℤ) :=
        mul_le_mul hS_lb harch harch_nn (hS_nn.trans hS_lb)

end Papers.arxiv_1205_4416

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, "A note on
   the values of the weighted q-Bernstein polynomials and modified q-Genocchi numbers with
   weight alpha and beta via the p-adic q-integral on Zp", arXiv:1201.3669v2,
   https://arxiv.org/abs/1201.3669, DOI: https://doi.org/10.1186/s13662-015-0369-y. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1201_3669.BernsteinIntegrals
public import Mathlib.NumberTheory.Padics.Complex

/-!
# Intended-Domain Non-Vacuity and Discrepancy Counterexamples

This module provides:
1. **Joint intended-domain non-vacuity and nonvanishing witnesses** in $\mathbb{Q}_3$ and
   $\mathbb{C}_3$ ($p = 3$, $q = 4 \in 1 + 3\mathbb{Z}_3$, distinct weights $\alpha \ne \beta$),
   computing explicit non-zero values of $g_{n,q}^{(\alpha,\beta)}$,
   $g_{n,q^{-1}}^{(\alpha,\beta)}$, and the fermionic $p$-adic $q$-integrals of weighted
   $q$-Bernstein polynomials.
2. **Compiling counterexamples** in $\mathbb{Q}_3$ (satisfying every standing assumption of
   `arXiv:1201.3669v2`: odd prime $p = 3$, $\lVert q - 1 \rVert_3 = 1/3 < 1$, positive integer
   weights $\alpha, \beta \ge 1$; equation numbers follow the compiled
   `\numberwithin{equation}{section}` numbering) for each of the six discrepancies documented in
   `README.md` (`## Formalization Notes`):
   * **Note 1 (eq. (1.3), third line)**: $p$-adic divergence of
     $[2]_{q^\beta} \sum_{m=0}^\infty (-1)^m [m+x]_{q^\alpha}^n$ at $n = 0$ and $n = 1$;
   * **Note 2 (Theorem 4)**: failure of $g_{n,q}^{(\alpha,\beta)}(2) = n[2]_{q^\beta} +
     g_{n,q}^{(\alpha,\beta)} / q^\alpha$ at $n = 1$ and $n = 2$;
   * **Note 3 (eq. (2.5) and Corollary 1)**: failure at $n = 0$ and $n = 1$ due to the missing
     $n = 0$ boundary case and the factor $q^{\alpha-\beta}$ in place of $q^\beta$;
   * **Note 4 (eq. (3.3) and Theorem 6)**: inherited $q^{\alpha-\beta}$ factor in place of
     $q^\beta$;
   * **Note 5 (Theorem 7 and Corollary 2)**: inherited $q^{\alpha-\beta}$ factor in place of
     $q^\beta$;
   * **Note 6 (Theorem 8 and Corollary 3)**: measure mismatch $\mathrm{d}\mu_{-q}$ in place of
     $\mathrm{d}\mu_{-q^\beta}$ in Theorem 8 ($\beta = 2$), together with the inherited
     $q^{\alpha-\beta}$ factor in place of $q^\beta$.

## Main declarations

* `Papers.arxiv_1201_3669.nonvacuity_joint_intended_domain_padic_three`,
  `Papers.arxiv_1201_3669.nonvacuity_joint_intended_domain_complex_padic_three`: joint
  non-vacuity and nonvanishing witnesses on $\mathbb{Q}_3$ and $\mathbb{C}_3$.
* `Papers.arxiv_1201_3669.not_summable_eq_three_series_zero`,
  `Papers.arxiv_1201_3669.not_summable_eq_three_series_one`: Note 1 counterexamples.
* `Papers.arxiv_1201_3669.erratum_thm4_counterexample_one`,
  `Papers.arxiv_1201_3669.erratum_thm4_counterexample_two`: Note 2 counterexamples.
* `Papers.arxiv_1201_3669.erratum_cor1_counterexample_zero`,
  `Papers.arxiv_1201_3669.erratum_cor1_counterexample_one`: Note 3 counterexamples.
* `Papers.arxiv_1201_3669.erratum_eq11_counterexample`,
  `Papers.arxiv_1201_3669.erratum_thm6_counterexample`: Note 4 counterexamples.
* `Papers.arxiv_1201_3669.erratum_thm7_counterexample`,
  `Papers.arxiv_1201_3669.erratum_cor2_counterexample`: Note 5 counterexamples.
* `Papers.arxiv_1201_3669.erratum_thm8_measure_mismatch`,
  `Papers.arxiv_1201_3669.erratum_thm8_weight_counterexample`,
  `Papers.arxiv_1201_3669.erratum_cor3_counterexample`: Note 6 counterexamples.

## Source correspondence

- `main.tex` (`arXiv:1201.3669v2`, Jan 20, 2012):
  - Eq. (1.3) line 3 (lines 272–273): `not_summable_eq_three_series_zero`,
    `not_summable_eq_three_series_one`.
  - Theorem 4 (lines 433–444): `erratum_thm4_counterexample_one`,
    `erratum_thm4_counterexample_two`.
  - Eq. (2.5) & Corollary 1 (lines 490–521): `erratum_cor1_counterexample_zero`,
    `erratum_cor1_counterexample_one`.
  - Eq. (3.3) & Theorem 6 (lines 594–652): `erratum_eq11_counterexample`,
    `erratum_thm6_counterexample`.
  - Theorem 7 & Corollary 2 (lines 698–777): `erratum_thm7_counterexample`,
    `erratum_cor2_counterexample`.
  - Theorem 8 & Corollary 3 (lines 844–937): `erratum_thm8_measure_mismatch`,
    `erratum_thm8_weight_counterexample`, `erratum_cor3_counterexample`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for detailed mathematical explanations and repaired
statements.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_1201_3669

section NonVacuity

private instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- In `ℚ_[3]`, `q = 4` satisfies `‖4 - 1‖ = 1 / 3 < 1`. -/
theorem norm_four_sub_one_padic_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]
  norm_num

/-- In `ℂ_[3]`, `q = algebraMap ℚ_[3] ℂ_[3] 4` satisfies `‖q - 1‖ < 1`. -/
theorem norm_four_sub_one_padic_three_complex :
    ‖algebraMap ℚ_[3] ℂ_[3] 4 - 1‖ < 1 := by
  simp only [← map_one (algebraMap ℚ_[3] ℂ_[3]), ← map_sub, norm_algebraMap']
  exact norm_four_sub_one_padic_three

/-- Explicit evaluation in `ℚ_[3]`: `g_{1, 4}^{(1, 1)} = 5 / 2`. -/
theorem modifiedQGenocchi_three_four_one_val :
    modifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 1 1 = 5 / 2 := by
  rw [modifiedQGenocchi_one]
  norm_num

/-- Explicit evaluation in `ℚ_[3]`: `g_{1, 4}^{(1, 1)}(2) = 5 / 2`. -/
theorem modifiedQGenocchiPoly_three_four_one_two_val :
    modifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 1 1 2 =
      5 / 2 := by
  rw [modifiedQGenocchiPoly_one_two (p := 3) (by decide) norm_four_sub_one_padic_three 1 1,
    qBracket_two]
  norm_num

/-- Explicit evaluation in `ℚ_[3]`: `g_{2, 4}^{(1, 1)} = -1`. -/
theorem modifiedQGenocchi_three_four_two_val :
    modifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 1 2 = -1 := by
  have hq41 : ((4 : ℚ_[3]) ^ (1 : ℤ)) ≠ 1 := by norm_num
  have hsum := modifiedQGenocchiPoly_succ_eq_sum (p := 3) (by decide)
    norm_four_sub_one_padic_three 1 1 hq41 1 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one, mul_one,
    PadicInt.padicQPow_zero, one_pow, zpow_one, qBracket_two, qBracket_one] at hsum
  norm_num at hsum
  rw [← modifiedQGenocchi_def] at hsum
  linear_combination 2 * hsum

/-- Explicit evaluation in `ℚ_[3]`: `g_{2, 4}^{(1, 1)}(2) = 9`. -/
theorem modifiedQGenocchiPoly_three_four_two_two_val :
    modifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 1 2 2 = 9 := by
  rw [modifiedQGenocchiPoly_two_of_one_lt (p := 3) (by decide)
    norm_four_sub_one_padic_three 1 1 (n := 2) (by omega),
    modifiedQGenocchi_three_four_two_val, qBracket_two]
  norm_num

/-- Explicit evaluation in `ℚ_[3]` at inverted parameter: `g_{2, 4⁻¹}^{(1, 1)} = -1`. -/
theorem modifiedQGenocchi_three_four_inv_two_val :
    modifiedQGenocchi 3 (by decide) (4 : ℚ_[3])⁻¹
        (PadicInt.norm_inv_sub_one_lt_one norm_four_sub_one_padic_three) 1 1 2 = -1 := by
  have h10 := modifiedQGenocchiPoly_one_add_zero (p := 3) (by decide)
    norm_four_sub_one_padic_three 1 1 2
  simp only [OfNat.ofNat_ne_one, ↓reduceIte] at h10
  have hg0 : modifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 1 2 =
      -1 := modifiedQGenocchi_three_four_two_val
  have hg1 : modifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 1 2 1 =
      1 := by
    linear_combination h10 - hg0
  have href := modifiedQGenocchiPoly_inv_one_sub (p := 3) (by decide)
    norm_four_sub_one_padic_three 1 1 1 1
  simp only [sub_self, pow_one, one_mul, hg1] at href
  rw [← modifiedQGenocchi_def] at href
  have hneg : (-1 : ℚ_[3]) * (4 : ℚ_[3]) ^ (1 * (1 : ℤ) - 1) * 1 = -1 := by norm_num
  exact href.trans hneg

/-- Explicit evaluation in `ℚ_[3]` at inverted parameter: `g_{3, 4⁻¹}^{(1, 1)} = -18 / 17`. -/
theorem modifiedQGenocchi_three_four_inv_three_val :
    modifiedQGenocchi 3 (by decide) (4 : ℚ_[3])⁻¹
        (PadicInt.norm_inv_sub_one_lt_one norm_four_sub_one_padic_three) 1 1 3 = -18 / 17 := by
  have hqi : ‖(4 : ℚ_[3])⁻¹ - 1‖ < 1 :=
    PadicInt.norm_inv_sub_one_lt_one norm_four_sub_one_padic_three
  have hqia1 : (((4 : ℚ_[3])⁻¹) ^ (1 : ℤ)) ≠ 1 := by norm_num
  have hsum := modifiedQGenocchiPoly_succ_eq_sum (p := 3) (by decide) hqi 1 1 hqia1 2 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
    mul_one, PadicInt.padicQPow_zero, one_pow, zpow_one, qBracket_two, qBracket_one] at hsum
  have hrat :
      ((1 + (4 : ℚ)⁻¹) / (1 * (1 - (4 : ℚ)⁻¹) ^ 2)) *
          (0 + 1 / (1 + 1) + 2 * -1 / (1 + (4 : ℚ)⁻¹) + 1 * (-1) ^ 2 / (1 + ((4 : ℚ)⁻¹) ^ 2)) =
        -6 / 17 := by
    norm_num
  have hpad := congrArg (algebraMap ℚ ℚ_[3]) hrat
  simp only [map_mul, map_div₀, map_add, map_sub, map_pow, map_inv₀, map_one, map_zero, map_neg,
    map_ofNat] at hpad
  rw [hpad, ← modifiedQGenocchi_def] at hsum
  linear_combination 3 * hsum

/-- Joint intended-domain non-vacuity and nonvanishing witness on `ℚ_[3]` with `p = 3`,
`q = 4`, distinct positive weights `α = 1 ≠ 2 = β`, and `s = 2` Bernstein degrees `![2, 3]`. -/
theorem nonvacuity_joint_intended_domain_padic_three :
    ∃ (q : ℚ_[3]) (hq : ‖q - 1‖ < 1) (α β : ℤ),
      0 < α ∧ 0 < β ∧ α ≠ β ∧
      modifiedQGenocchi 3 (by decide) q hq α β 1 = 17 / 2 ∧
      modifiedQGenocchi 3 (by decide) q hq α β 1 ≠ 0 ∧
      PadicInt.fermionicQIntegral 3 (by decide) (q ^ β)
          (PadicInt.norm_zpow_sub_one_lt_one hq β)
          ⟨fun ξ ↦ PadicInt.padicQPow 3 (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
              ∏ i : Fin 2, padicWeightedQBernstein 3 q hq α 1 (![2, 3] i) ξ,
            by fun_prop⟩ =
        (∏ i : Fin 2, ((![2, 3] i).choose 1 : ℚ_[3])) *
          ∑ l ∈ Finset.range (2 + 1), ((2 : ℕ).choose l : ℚ_[3]) * (-1 : ℚ_[3]) ^ (2 + l) *
            (qBracket (q ^ β) 2 +
              q ^ β * modifiedQGenocchi 3 (by decide) q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
                α β (5 - l + 1) / ((5 - l + 1 : ℕ) : ℚ_[3])) := by
  refine ⟨4, norm_four_sub_one_padic_three, 1, 2, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · rw [modifiedQGenocchi_one]
    norm_num
  · rw [modifiedQGenocchi_one]
    norm_num
  · have h8 := fermionicQIntegral_prod_padicWeightedQBernstein_repaired (p := 3) (by decide)
      norm_four_sub_one_padic_three (1 : ℤ) (2 : ℤ) (s := 2) (n := ![2, 3]) (k := 1)
      (by intro i; fin_cases i <;> decide) (by decide)
    simpa [Fin.sum_univ_two] using h8

/-- Joint intended-domain non-vacuity and nonvanishing witness on `ℂ_[3]`. -/
theorem nonvacuity_joint_intended_domain_complex_padic_three :
    ∃ (q : ℂ_[3]) (hq : ‖q - 1‖ < 1) (α β : ℤ),
      0 < α ∧ 0 < β ∧ α ≠ β ∧
      modifiedQGenocchi 3 (by decide) q hq α β 1 = 17 / 2 ∧
      modifiedQGenocchi 3 (by decide) q hq α β 1 ≠ 0 := by
  refine ⟨algebraMap ℚ_[3] ℂ_[3] 4, norm_four_sub_one_padic_three_complex,
    1, 2, by omega, by omega, by omega, ?_, ?_⟩
  · rw [modifiedQGenocchi_one]
    simp only [map_ofNat]
    norm_num
  · rw [modifiedQGenocchi_one]
    simp only [map_ofNat]
    norm_num

end NonVacuity

section ErrataCounterexamples

private lemma norm_five_padic_three : ‖(5 : ℚ_[3])‖ = 1 := by
  have h3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
    rw [show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]
    norm_num
  have h2 : ‖(2 : ℚ_[3])‖ = 1 :=
    PadicInt.norm_two_eq_one_of_ne_two (p := 3) (by decide)
  have hne : ‖(3 : ℚ_[3])‖ ≠ ‖(2 : ℚ_[3])‖ := by rw [h3, h2]; norm_num
  rw [show (5 : ℚ_[3]) = (3 : ℚ_[3]) + (2 : ℚ_[3]) by norm_num,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, h3, h2]
  norm_num

/-- **Erratum 1 counterexample (`n = 0`)**: in `ℚ_[3]` with `q = 4`, `α = 1`, `β = 1`, `x = 0`,
the series `[2]_{q^β} ∑_{m=0}^∞ (-1)^m [m + x]_{q^α}^0` has general term `5 * (-1)^m` of
constant `3`-adic norm `1`, so it does not converge in `ℚ_[3]`. -/
theorem not_summable_eq_three_series_zero :
    ¬ Summable (fun m : ℕ ↦
      qBracket ((4 : ℚ_[3]) ^ (1 : ℤ)) 2 * (-1 : ℚ_[3]) ^ m *
        (PadicInt.padicQBracket 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
          (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1)
          (m : ℤ_[3])) ^ 0) := by
  intro hs
  have hlim : Tendsto (fun m : ℕ ↦
      ‖qBracket ((4 : ℚ_[3]) ^ (1 : ℤ)) 2 * (-1 : ℚ_[3]) ^ m *
        (PadicInt.padicQBracket 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
          (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1)
          (m : ℤ_[3])) ^ 0‖) atTop (nhds 0) := by
    simpa only [norm_zero] using hs.tendsto_atTop_zero.norm
  have hconst : ∀ m : ℕ,
      ‖qBracket ((4 : ℚ_[3]) ^ (1 : ℤ)) 2 * (-1 : ℚ_[3]) ^ m *
        (PadicInt.padicQBracket 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
          (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1)
          (m : ℤ_[3])) ^ 0‖ = 1 := by
    intro m
    simp only [pow_zero, mul_one, zpow_one, qBracket_two, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow]
    rw [show (1 : ℚ_[3]) + 4 = 5 by norm_num, norm_five_padic_three]
  simp only [hconst] at hlim
  exact one_ne_zero (tendsto_const_nhds_iff.mp hlim)

/-- **Note 1 counterexample (`n = 1`)**: along `m_k = 3^k + 1`, the general term
`[2]_4 * (-1)^m * [m]_4` has `3`-adic norm `1` for all sufficiently large `k`, so the series on
the third line of eq. (1.3) also diverges for `n = 1`. -/
theorem not_summable_eq_three_series_one :
    ¬ Summable (fun m : ℕ ↦
      qBracket ((4 : ℚ_[3]) ^ (1 : ℤ)) 2 * (-1 : ℚ_[3]) ^ m *
        (PadicInt.padicQBracket 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
          (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1)
          (m : ℤ_[3])) ^ 1) := by
  intro hs
  have hsubseq : Tendsto (fun k : ℕ ↦ 3 ^ k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun k hk ↦ by have : k < 3 ^ k := Nat.lt_pow_self (by decide : 1 < 3); omega⟩
  have hlim : Tendsto (fun k : ℕ ↦
      ‖qBracket ((4 : ℚ_[3]) ^ (1 : ℤ)) 2 * (-1 : ℚ_[3]) ^ (3 ^ k + 1) *
        (PadicInt.padicQBracket 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
          (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1)
          ((3 ^ k + 1 : ℕ) : ℤ_[3])) ^ 1‖) atTop (nhds 0) := by
    simpa only [norm_zero, Function.comp_def] using (hs.tendsto_atTop_zero.comp hsubseq).norm
  have h3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
    rw [show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]
    norm_num
  have hpow_lim : Tendsto (fun k : ℕ ↦ (4 : ℚ_[3]) ^ (3 ^ k)) atTop (nhds 1) :=
    PadicInt.tendsto_pow_pow_prime (p := 3) norm_four_sub_one_padic_three
  have hev_small : ∀ᶠ k : ℕ in atTop, ‖(4 : ℚ_[3]) ^ (3 ^ k) - 1‖ < (3 : ℝ)⁻¹ := by
    have hdist : Tendsto (fun k : ℕ ↦ ‖(4 : ℚ_[3]) ^ (3 ^ k) - 1‖) atTop (nhds 0) := by
      simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hpow_lim
    exact hdist.eventually (gt_mem_nhds (by positivity))
  have hev_one : ∀ᶠ k : ℕ in atTop,
      ‖qBracket ((4 : ℚ_[3]) ^ (1 : ℤ)) 2 * (-1 : ℚ_[3]) ^ (3 ^ k + 1) *
        (PadicInt.padicQBracket 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
          (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1)
          ((3 ^ k + 1 : ℕ) : ℤ_[3])) ^ 1‖ = 1 := by
    filter_upwards [hev_small] with k hk
    simp only [pow_one, zpow_one, qBracket_two, PadicInt.padicQBracket_natCast, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, mul_one]
    rw [show (1 : ℚ_[3]) + 4 = 5 by norm_num, norm_five_padic_three, one_mul]
    have hqint : (1 - (4 : ℚ_[3])) * QAnalogue.qInt (4 : ℚ_[3]) (3 ^ k + 1) =
        1 - (4 : ℚ_[3]) ^ (3 ^ k + 1) :=
      QAnalogue.one_sub_mul_qInt (4 : ℚ_[3]) (3 ^ k + 1)
    have h14 : ‖(1 : ℚ_[3]) - 4‖ = (3 : ℝ)⁻¹ := by
      rw [show (1 : ℚ_[3]) - 4 = -(3 : ℚ_[3]) by norm_num, norm_neg, h3]
    have h4 : ‖(4 : ℚ_[3])‖ = 1 :=
      PadicInt.norm_eq_one_of_norm_sub_one_lt_one norm_four_sub_one_padic_three
    have hsplit : (1 : ℚ_[3]) - (4 : ℚ_[3]) ^ (3 ^ k + 1) =
        (-4 * ((4 : ℚ_[3]) ^ (3 ^ k) - 1)) + (-(3 : ℚ_[3])) := by
      rw [pow_succ]
      ring
    have hne : ‖-4 * ((4 : ℚ_[3]) ^ (3 ^ k) - 1)‖ ≠ ‖-(3 : ℚ_[3])‖ := by
      rw [norm_mul, norm_neg, h4, one_mul, norm_neg, h3]
      exact hk.ne
    have hnum_norm : ‖(1 : ℚ_[3]) - (4 : ℚ_[3]) ^ (3 ^ k + 1)‖ = (3 : ℝ)⁻¹ := by
      rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_mul, norm_neg, h4,
        one_mul, norm_neg, h3]
      exact max_eq_right hk.le
    have hprod := congrArg norm hqint
    rw [norm_mul, h14, hnum_norm] at hprod
    exact mul_left_cancel₀ (by norm_num : (3 : ℝ)⁻¹ ≠ 0) (hprod.trans (mul_one _).symm)
  have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 0) := by
    refine hlim.congr' ?_
    filter_upwards [hev_one] with k hk
    exact hk
  exact one_ne_zero (tendsto_const_nhds_iff.mp hconst)

/-- **Erratum 2 counterexample (`n = 1`)**: Theorem 4 in `main.tex`
claims `g_{n,q}^{(α,β)}(2) = n [2]_{q^β} + g_{n,q}^{(α,β)} / q^α` for all `n ∈ ℕ`. At `p = 3`,
`q = 4`, `α = 1`, `β = 1`, `n = 1`, the LHS is `5 / 2` while the claimed RHS is `45 / 8`. -/
theorem erratum_thm4_counterexample_one :
    modifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 1 1 2 ≠
      (1 : ℚ_[3]) * qBracket ((4 : ℚ_[3]) ^ (1 : ℤ)) 2 +
        modifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 1 1 /
          (4 : ℚ_[3]) ^ (1 : ℤ) := by
  rw [modifiedQGenocchiPoly_three_four_one_two_val, modifiedQGenocchi_three_four_one_val,
    qBracket_two]
  norm_num

/-- **Erratum 2 counterexample (`n = 2`)**: even for `n > 1`, Theorem 4 fails because of the
extraneous `q^{-α}` denominator. At `p = 3`, `q = 4`, `α = 1`, `β = 1`, `n = 2`, the LHS is `9`
while the claimed RHS is `39 / 4`. -/
theorem erratum_thm4_counterexample_two :
    modifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 1 2 2 ≠
      (2 : ℚ_[3]) * qBracket ((4 : ℚ_[3]) ^ (1 : ℤ)) 2 +
        modifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 1 2 /
          (4 : ℚ_[3]) ^ (1 : ℤ) := by
  rw [modifiedQGenocchiPoly_three_four_two_two_val, modifiedQGenocchi_three_four_two_val,
    qBracket_two]
  norm_num

/-- **Note 3 counterexample (`n = 0`)**: Corollary 1 in `main.tex`
states for `n, α ∈ ℕ*` that `I_{-q^β}(q^{-βξ}[1-ξ]_{q^{-α}}^n) = [2]_{q^β} + q^{α-β}
g_{n+1,q^{-1}}^{(α,β)} / (n + 1)`. At `p = 3`, `q = 4`, `α = 1`, `β = 1`, `n = 0`, the LHS is
`5 / 2` while the claimed RHS is `45 / 8`. -/
theorem erratum_cor1_counterexample_zero :
    PadicInt.fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ (1 : ℤ))
        (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1)
        ⟨fun ξ ↦ PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
            (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) (-ξ) *
            (PadicInt.padicQBracket 3 (((4 : ℚ_[3])⁻¹) ^ (1 : ℤ))
              (PadicInt.norm_zpow_sub_one_lt_one
                (PadicInt.norm_inv_sub_one_lt_one norm_four_sub_one_padic_three) 1)
              (1 - ξ)) ^ 0,
          by fun_prop⟩ ≠
      qBracket ((4 : ℚ_[3]) ^ (1 : ℤ)) 2 +
        (4 : ℚ_[3]) ^ ((1 : ℤ) - 1) *
          modifiedQGenocchi 3 (by decide) (4 : ℚ_[3])⁻¹
            (PadicInt.norm_inv_sub_one_lt_one norm_four_sub_one_padic_three) 1 1 1 / 1 := by
  rw [fermionicQIntegral_padicQBracket_inv_one_sub_zero (p := 3) (by decide)
    norm_four_sub_one_padic_three 1 1, modifiedQGenocchi_one, qBracket_two]
  norm_num

/-- **Note 3 counterexample (`n = 1`)**: at `p = 3`, `q = 4`, `α = 1`, `β = 1`, `n = 1`, the
LHS of eq. (2.5) / Corollary 1 is `3` while the claimed RHS (with `q^{α-β} = 1` instead of
`q^β = 4`) is `9 / 2`. -/
theorem erratum_cor1_counterexample_one :
    PadicInt.fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ (1 : ℤ))
        (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1)
        ⟨fun ξ ↦ PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
            (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) (-ξ) *
            (PadicInt.padicQBracket 3 (((4 : ℚ_[3])⁻¹) ^ (1 : ℤ))
              (PadicInt.norm_zpow_sub_one_lt_one
                (PadicInt.norm_inv_sub_one_lt_one norm_four_sub_one_padic_three) 1)
              (1 - ξ)) ^ 1,
          by fun_prop⟩ ≠
      qBracket ((4 : ℚ_[3]) ^ (1 : ℤ)) 2 +
        (4 : ℚ_[3]) ^ ((1 : ℤ) - 1) *
          modifiedQGenocchi 3 (by decide) (4 : ℚ_[3])⁻¹
            (PadicInt.norm_inv_sub_one_lt_one norm_four_sub_one_padic_three) 1 1 2 / 2 := by
  rw [fermionicQIntegral_padicQBracket_inv_one_sub_of_pos (p := 3) (by decide)
    norm_four_sub_one_padic_three 1 1 (n := 1) (by omega),
    modifiedQGenocchi_three_four_inv_two_val, qBracket_two]
  norm_num

/-- **Note 4 counterexample (eq. (3.3))**: at `p = 3`, `q = 4`, `α = 1`, `β = 1`, `n = 1`,
`k = 0`, the integral on the LHS of eq. (3.3) equals `3`, while the paper's `k = 0` branch
`[2]_{q^β} + q^{α-β} g_{n+1,q^{-1}}^{(α,β)} / (n + 1)` equals `9 / 2`. -/
theorem erratum_eq11_counterexample :
    PadicInt.fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ (1 : ℤ))
        (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1)
        ⟨fun ξ ↦ PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
            (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) (-ξ) *
            padicWeightedQBernstein 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 0 1 ξ,
          by fun_prop⟩ ≠
      qBracket ((4 : ℚ_[3]) ^ (1 : ℤ)) 2 +
        (4 : ℚ_[3]) ^ ((1 : ℤ) - 1) *
          modifiedQGenocchi 3 (by decide) (4 : ℚ_[3])⁻¹
            (PadicInt.norm_inv_sub_one_lt_one norm_four_sub_one_padic_three) 1 1 2 / 2 := by
  rw [fermionicQIntegral_padicWeightedQBernstein_repaired (p := 3) (by decide)
    norm_four_sub_one_padic_three 1 1 (k := 0) (n := 1) (by omega)]
  simp only [↓reduceIte, qBracket_two, Nat.reduceAdd, modifiedQGenocchi_three_four_inv_two_val]
  norm_num

/-- **Erratum 4 counterexample (Theorem 6)**: at `p = 3`, `q = 4`, `α = 1`, `β = 1`, `n = 1`,
`k = 0`, the LHS alternating sum of Theorem 6 equals `3`, while the paper's `k = 0` branch
equals `9 / 2`. -/
theorem erratum_thm6_counterexample :
    (∑ l ∈ Finset.range (1 - 0 + 1), ((1 - 0).choose l : ℚ_[3]) * (-1 : ℚ_[3]) ^ l *
        (modifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 1
          (l + 0 + 1) / ((l + 0 + 1 : ℕ) : ℚ_[3]))) ≠
      qBracket ((4 : ℚ_[3]) ^ (1 : ℤ)) 2 +
        (4 : ℚ_[3]) ^ ((1 : ℤ) - 1) *
          modifiedQGenocchi 3 (by decide) (4 : ℚ_[3])⁻¹
            (PadicInt.norm_inv_sub_one_lt_one norm_four_sub_one_padic_three) 1 1 2 / 2 := by
  rw [sum_choose_modifiedQGenocchi_repaired (p := 3) (by decide)
    norm_four_sub_one_padic_three 1 1 (k := 0) (n := 1) (by omega)]
  simp only [↓reduceIte, qBracket_two, Nat.reduceAdd, modifiedQGenocchi_three_four_inv_two_val]
  norm_num

/-- **Erratum 5 counterexample (Theorem 7)**: at `p = 3`, `q = 4`, `α = 1`, `β = 1`, `n₁ = 1`,
`n₂ = 1`, `k = 0`, the paper's `k = 0` RHS uses `q^{α-β} = 1` instead of `q^β = 4` while
`g_{3, 4⁻¹}^{(1,1)} = -18 / 17 ≠ 0`. -/
theorem erratum_thm7_counterexample :
    PadicInt.fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ (1 : ℤ))
        (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1)
        ⟨fun ξ ↦ PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
            (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) (-ξ) *
            (padicWeightedQBernstein 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 0 1 ξ *
              padicWeightedQBernstein 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 0 1 ξ),
          by fun_prop⟩ ≠
      qBracket ((4 : ℚ_[3]) ^ (1 : ℤ)) 2 +
        (4 : ℚ_[3]) ^ ((1 : ℤ) - 1) *
          modifiedQGenocchi 3 (by decide) (4 : ℚ_[3])⁻¹
            (PadicInt.norm_inv_sub_one_lt_one norm_four_sub_one_padic_three) 1 1 3 / 3 := by
  rw [fermionicQIntegral_padicWeightedQBernstein_mul_repaired (p := 3) (by decide)
    norm_four_sub_one_padic_three 1 1 (k := 0) (n₁ := 1) (n₂ := 1)
    (by omega) (by omega) (by omega)]
  simp only [↓reduceIte, qBracket_two, Nat.reduceAdd, modifiedQGenocchi_three_four_inv_three_val]
  norm_num

/-- **Erratum 5 counterexample (Corollary 2)**: at `p = 3`, `q = 4`, `α = 1`, `β = 1`, `n₁ = 1`,
`n₂ = 1`, `k = 0`, the LHS alternating sum of Corollary 2 differs from the paper's `k = 0`
RHS. -/
theorem erratum_cor2_counterexample :
    (∑ l ∈ Finset.range (1 + 1 - 2 * 0 + 1),
        ((1 + 1 - 2 * 0).choose l : ℚ_[3]) * (-1 : ℚ_[3]) ^ l *
          (modifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 1
            (l + 2 * 0 + 1) / ((l + 2 * 0 + 1 : ℕ) : ℚ_[3]))) ≠
      qBracket ((4 : ℚ_[3]) ^ (1 : ℤ)) 2 +
        (4 : ℚ_[3]) ^ ((1 : ℤ) - 1) *
          modifiedQGenocchi 3 (by decide) (4 : ℚ_[3])⁻¹
            (PadicInt.norm_inv_sub_one_lt_one norm_four_sub_one_padic_three) 1 1 3 / 3 := by
  rw [sum_choose_modifiedQGenocchi_mul_repaired (p := 3) (by decide)
    norm_four_sub_one_padic_three 1 1 (k := 0) (n₁ := 1) (n₂ := 1) (by omega)]
  simp only [↓reduceIte, qBracket_two, Nat.reduceAdd, modifiedQGenocchi_three_four_inv_three_val]
  norm_num

/-- **Erratum 6 counterexample (Theorem 8 measure mismatch)**: Theorem 8 in
`main.tex` prints the measure `dμ_{-q}(ξ)` instead of `dμ_{-q^β}(ξ)`.
At `p = 3`, `q = 4`, `α = 1`, `β = 2`, `s = 2`, `n = ![1, 1]`, `k = 0`, the integral with
`dμ_{-q}` equals `5`, whereas the integral with `dμ_{-q^β}` equals `61 / 5`. -/
theorem erratum_thm8_measure_mismatch :
    PadicInt.fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three
        ⟨fun ξ ↦ PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (2 : ℤ))
            (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 2) (-ξ) *
            ∏ i : Fin 2, padicWeightedQBernstein 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three
              1 0 (![1, 1] i) ξ,
          by fun_prop⟩ ≠
      PadicInt.fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ (2 : ℤ))
        (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 2)
        ⟨fun ξ ↦ PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (2 : ℤ))
            (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 2) (-ξ) *
            ∏ i : Fin 2, padicWeightedQBernstein 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three
              1 0 (![1, 1] i) ξ,
          by fun_prop⟩ := by
  have hrhs :
      PadicInt.fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ (2 : ℤ))
          (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 2)
          ⟨fun ξ ↦ PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (2 : ℤ))
              (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 2) (-ξ) *
              ∏ i : Fin 2, padicWeightedQBernstein 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three
                1 0 (![1, 1] i) ξ,
            by fun_prop⟩ =
        61 / 5 := by
    have h17 := fermionicQIntegral_prod_padicWeightedQBernstein_eq_sum (p := 3) (by decide)
      norm_four_sub_one_padic_three (1 : ℤ) (2 : ℤ) (s := 2) (n := ![1, 1]) (k := 0)
      (by intro i; fin_cases i <;> decide)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, Finset.prod_const_one, one_mul, mul_zero,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_one_right, Nat.choose_self,
      pow_zero, pow_one, zero_add, Nat.reduceAdd] at h17
    have hq41 : ((4 : ℚ_[3]) ^ (1 : ℤ)) ≠ 1 := by norm_num
    have hg2 : modifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 2 2 =
        -17 / 5 := by
      have hs2 := modifiedQGenocchiPoly_succ_eq_sum (p := 3) (by decide)
        norm_four_sub_one_padic_three 1 2 hq41 1 0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one, mul_one,
        PadicInt.padicQPow_zero, one_pow, zpow_one, qBracket_two, qBracket_one] at hs2
      norm_num at hs2
      rw [← modifiedQGenocchi_def] at hs2
      linear_combination 2 * hs2
    have hg3 : modifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 2 3 =
        9 / 10 := by
      have hs3 := modifiedQGenocchiPoly_succ_eq_sum (p := 3) (by decide)
        norm_four_sub_one_padic_three 1 2 hq41 2 0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
        mul_one, PadicInt.padicQPow_zero, one_pow, zpow_ofNat, qBracket_two, qBracket_one] at hs3
      have hrat :
          ((1 + (4 : ℚ) ^ 2) / (1 * (1 - 4) ^ 2)) *
              (0 + 1 / (1 + 1) + 2 * -1 / (1 + 4) + 1 * (-1) ^ 2 / (1 + 4 ^ 2)) =
            3 / 10 := by
        norm_num
      have hpad := congrArg (algebraMap ℚ ℚ_[3]) hrat
      simp only [map_mul, map_div₀, map_add, map_sub, map_pow, map_one, map_zero, map_neg,
        map_ofNat] at hpad
      rw [hpad, ← modifiedQGenocchi_def] at hs3
      linear_combination 3 * hs3
    rw [h17, modifiedQGenocchi_one, hg2, hg3]
    norm_num
  have hlhs :
      PadicInt.fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three
          ⟨fun ξ ↦ PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (2 : ℤ))
              (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 2) (-ξ) *
              ∏ i : Fin 2, padicWeightedQBernstein 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three
                1 0 (![1, 1] i) ξ,
            by fun_prop⟩ =
        5 := by
    have hqinv : ‖(4 : ℚ_[3])⁻¹ - 1‖ < 1 :=
      PadicInt.norm_inv_sub_one_lt_one norm_four_sub_one_padic_three
    have hqinv2 : ‖((4 : ℚ_[3])⁻¹) ^ (2 : ℤ) - 1‖ < 1 :=
      PadicInt.norm_zpow_sub_one_lt_one hqinv 2
    have heq :
        (⟨fun ξ : ℤ_[3] ↦ PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (2 : ℤ))
            (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 2) (-ξ) *
            ∏ i : Fin 2, padicWeightedQBernstein 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three
              1 0 (![1, 1] i) ξ,
          by fun_prop⟩ : C(ℤ_[3], ℚ_[3])) =
          ((16 : ℚ_[3]) / 9) • PadicInt.padicQPow 3 (((4 : ℚ_[3])⁻¹) ^ (2 : ℤ)) hqinv2 -
            ((8 : ℚ_[3]) / 9) • PadicInt.padicQPow 3 ((4 : ℚ_[3])⁻¹) hqinv +
            ((1 : ℚ_[3]) / 9) • ContinuousMap.const ℤ_[3] (1 : ℚ_[3]) := by
      ext ξ
      simp only [ContinuousMap.coe_mk, ContinuousMap.sub_apply, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, ContinuousMap.const_apply, smul_eq_mul, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, padicWeightedQBernstein_def,
        Nat.choose_zero_right, Nat.cast_one, pow_zero, pow_one, mul_one, one_mul, zpow_ofNat]
      have hbr1 :
          PadicInt.padicQBracket 3 ((4 : ℚ_[3]) ^ (-1 : ℤ))
              (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three (-1)) (1 - ξ) =
            1 - PadicInt.padicQBracket 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
              (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) ξ := by
        have h1 := PadicInt.padicQBracket_one_sub_inv (p := 3)
          (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1)
          (hu' := PadicInt.norm_inv_sub_one_lt_one
            (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1)) ξ
        convert h1 using 2
        norm_num
      rw [hbr1]
      have hbr2 :
          1 - PadicInt.padicQBracket 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
              (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) ξ =
            (4 - PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
              (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) ξ) / 3 := by
        have hmul := PadicInt.one_sub_mul_padicQBracket
          ((4 : ℚ_[3]) ^ (1 : ℤ))
          (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) ξ
        have hne : (1 : ℚ_[3]) - (4 : ℚ_[3]) ^ (1 : ℤ) ≠ 0 := by norm_num
        refine mul_left_cancel₀ hne ?_
        rw [mul_sub, mul_one, hmul]
        ring
      rw [hbr2, ← sq]
      have hp1 :
          PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (2 : ℕ))
              (by simpa only [zpow_ofNat] using
                PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 2) (-ξ) =
            (PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
              (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) ξ)⁻¹ ^ 2 := by
        have hneg := PadicInt.padicQPow_neg (p := 3)
          (u := (4 : ℚ_[3]) ^ (2 : ℤ))
          (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 2) ξ
        have hz := PadicInt.padicQPow_zpow_left (p := 3)
          (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) 2
          (hm := PadicInt.norm_zpow_sub_one_lt_one
            (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) 2) ξ
        have hz2 :
            (PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
              (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1))
              ((2 : ℤ) * ξ) =
            (PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
              (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) ξ) ^ 2 := by
          have hadd : ((2 : ℤ) : ℤ_[3]) * ξ = ξ + ξ := by push_cast; ring
          rw [hadd, PadicInt.padicQPow_add, ← sq]
        have hz' :
            PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (2 : ℤ))
                (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 2) ξ =
              PadicInt.padicQPow 3 (((4 : ℚ_[3]) ^ (1 : ℤ)) ^ (2 : ℤ))
                (PadicInt.norm_zpow_sub_one_lt_one
                  (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) 2) ξ := by
          congr 1
          norm_num
        have hres :
            PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (2 : ℤ))
                (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 2) (-ξ) =
              (PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
                (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) ξ)⁻¹ ^ 2 := by
          rw [hneg, hz', hz, hz2, inv_pow]
        convert hres using 2
        norm_num
      have hp2 :
          PadicInt.padicQPow 3 ((4 : ℚ_[3])⁻¹) hqinv ξ =
            (PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
              (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) ξ)⁻¹ := by
        have hinv := PadicInt.padicQPow_inv (p := 3)
          (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1)
          (hu' := PadicInt.norm_inv_sub_one_lt_one
            (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1)) ξ
        convert hinv using 2
        norm_num
      have hp3 :
          PadicInt.padicQPow 3 (((4 : ℚ_[3])⁻¹) ^ (2 : ℕ))
              (by simpa only [zpow_ofNat] using hqinv2) ξ =
            (PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
              (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) ξ)⁻¹ ^ 2 := by
        have hz := PadicInt.padicQPow_zpow_left (p := 3) hqinv 2 (hm := hqinv2) ξ
        have hz2 :
            (PadicInt.padicQPow 3 ((4 : ℚ_[3])⁻¹) hqinv) ((2 : ℤ) * ξ) =
              (PadicInt.padicQPow 3 ((4 : ℚ_[3])⁻¹) hqinv ξ) ^ 2 := by
          have hadd : ((2 : ℤ) : ℤ_[3]) * ξ = ξ + ξ := by push_cast; ring
          rw [hadd, PadicInt.padicQPow_add, ← sq]
        have hres :
            PadicInt.padicQPow 3 (((4 : ℚ_[3])⁻¹) ^ (2 : ℤ)) hqinv2 ξ =
              (PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
                (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) ξ)⁻¹ ^ 2 := by
          rw [hz, hz2, hp2]
        convert hres using 2
        norm_num
      rw [hp1, hp2, hp3]
      have hnz :
          PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
              (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) ξ ≠ 0 :=
        PadicInt.padicQPow_ne_zero ((4 : ℚ_[3]) ^ (1 : ℤ))
          (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) ξ
      simp only [Nat.sub_zero, pow_one, zpow_one] at hnz ⊢
      field_simp [hnz]
      ring
    rw [heq, map_add, map_sub, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, PadicInt.fermionicQIntegral_padicQPow (p := 3) (by decide)
        norm_four_sub_one_padic_three hqinv2,
      PadicInt.fermionicQIntegral_padicQPow (p := 3) (by decide)
        norm_four_sub_one_padic_three hqinv,
      PadicInt.fermionicQIntegral_const]
    norm_num
  rw [hlhs, hrhs]
  norm_num

/-- **Erratum 6 counterexample (Theorem 8 weight factor)**: even after replacing `dμ_{-q}` by
`dμ_{-q^β}`, Theorem 8 fails at `p = 3`, `q = 4`, `α = 1`, `β = 1`, `s = 2`, `n = ![1, 1]`,
`k = 0` because of `q^{α-β}` in place of `q^β`. -/
theorem erratum_thm8_weight_counterexample :
    PadicInt.fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ (1 : ℤ))
        (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1)
        ⟨fun ξ ↦ PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ (1 : ℤ))
            (PadicInt.norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 1) (-ξ) *
            ∏ i : Fin 2, padicWeightedQBernstein 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three
              1 0 (![1, 1] i) ξ,
          by fun_prop⟩ ≠
      qBracket ((4 : ℚ_[3]) ^ (1 : ℤ)) 2 +
        (4 : ℚ_[3]) ^ ((1 : ℤ) - 1) *
          modifiedQGenocchi 3 (by decide) (4 : ℚ_[3])⁻¹
            (PadicInt.norm_inv_sub_one_lt_one norm_four_sub_one_padic_three) 1 1 3 / 3 := by
  rw [fermionicQIntegral_prod_padicWeightedQBernstein_repaired (p := 3) (by decide)
    norm_four_sub_one_padic_three 1 1 (s := 2) (n := ![1, 1]) (k := 0)
    (by intro i; fin_cases i <;> decide) (by decide)]
  simp only [↓reduceIte, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    qBracket_two, Nat.reduceAdd, modifiedQGenocchi_three_four_inv_three_val]
  norm_num

/-- **Erratum 6 counterexample (Corollary 3)**: at `p = 3`, `q = 4`, `α = 1`, `β = 1`, `s = 2`,
`n = ![1, 1]`, `k = 0`, the LHS alternating sum of Corollary 3 differs from the paper's `k = 0`
RHS. -/
theorem erratum_cor3_counterexample :
    (∑ l ∈ Finset.range ((∑ i : Fin 2, ![1, 1] i) - 2 * 0 + 1),
        ((∑ i : Fin 2, (![1, 1] i - 0)).choose l : ℚ_[3]) * (-1 : ℚ_[3]) ^ l *
          (modifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 1
            (l + 2 * 0 + 1) / ((l + 2 * 0 + 1 : ℕ) : ℚ_[3]))) ≠
      qBracket ((4 : ℚ_[3]) ^ (1 : ℤ)) 2 +
        (4 : ℚ_[3]) ^ ((1 : ℤ) - 1) *
          modifiedQGenocchi 3 (by decide) (4 : ℚ_[3])⁻¹
            (PadicInt.norm_inv_sub_one_lt_one norm_four_sub_one_padic_three) 1 1 3 / 3 := by
  rw [sum_choose_modifiedQGenocchi_prod_repaired (p := 3) (by decide)
    norm_four_sub_one_padic_three 1 1 (s := 2) (n := ![1, 1]) (k := 0)
    (by intro i; fin_cases i <;> decide) (by decide)]
  simp only [↓reduceIte, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    qBracket_two, Nat.reduceAdd, modifiedQGenocchi_three_four_inv_three_val]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_1201_3669

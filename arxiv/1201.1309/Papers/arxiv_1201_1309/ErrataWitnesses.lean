module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Serkan Aracı and Mehmet Acikgoz, "q-Analogue of p-Adic log Γ type functions associated with
Modified q-extension of Genocchi numbers with weight α and β", arXiv:1201.1309v2 (Jan. 20, 2012),
https://arxiv.org/abs/1201.1309v2. Original paper copyright (c) 2012 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1201_1309.LogGamma

import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Intended-Domain Non-Vacuity Examples and Compiling Discrepancy Counterexamples

This module provides:

1. **Joint intended-domain non-vacuity examples** on $\mathbb{C}_5$:
   - Unnamed `example` at $q = 26 \ne 1$, $\alpha = 1$, $\beta = 1$,
     $x = 5^{-1} \in \mathbb{C}_5 \setminus \mathbb{Z}_5$, satisfying all standing hypotheses of
     Proposition 1 (Eq. (1.7)), Theorem 1, Eq. (1.17), Theorem 2 (Eq. (1.18)), Corollary 1,
     Theorem 3 (Eq. (1.19)), and Corollary 2 simultaneously, together with nonvanishing
     `modQLogGamma hp5 26 1 1 (5 : ℂ_[5])⁻¹ ≠ 0` (exact norm `5`).
   - Unnamed `example` at $q = 26 \ne 1$, distinct non-unit weights $\alpha = 2 \ne 1$ and
     $\beta = 3 \ne 1$ ($\alpha \ne \beta$), and
     $x = 5^{-1} \in \mathbb{C}_5 \setminus \mathbb{Z}_5$, with nonvanishing
     `modQLogGamma hp5 26 2 3 (5 : ℂ_[5])⁻¹ ≠ 0` (exact norm `5`).
2. **Compiling counterexamples on genuine $\mathbb{C}_3$ and $\mathbb{C}_5$ carriers** for all six
   statement discrepancies documented in `README.md` (`## Formalization Notes`):
   - Note 1 (Eq. (1.10), line 415): extra denominator factor $(n + 1)$ in the series for
     $1 + \log(1 + x)$, disproved on $\mathbb{C}_5$ at $x = 5$.
   - Note 2 (Eq. (1.6), line 353): omitted exponent $n$ on $[t]_{q^\alpha}$ in
     $\widetilde{\xi}_{n,q}^{(\alpha)}$, disproved against Proposition 1 (Eq. (1.7)) on
     $\mathbb{C}_3$ at $q = 1, \alpha = 1, n = 0$.
   - Note 3 (Theorem 2 / Eq. (1.18), line 571): shifted numerator index
     $g_{n+1,q}^{(\alpha,\beta)}$ vs. $g_{n+2,q}^{(\alpha,\beta)}$, disproved on $\mathbb{C}_5$
     at $q = 26 \ne 1$, $\alpha = 1$, $\beta = 1$, $x = 5^{-1}$.
   - Note 4 (domain $x \in \mathbb{C}_p \setminus \mathbb{Z}_p$ with $\lVert x \rVert \le 1$,
     and $q$-power convergence disc $\lVert x \rVert \lVert \alpha \rVert \lVert q - 1 \rVert <
     r_p$): explicit construction of $x \in \mathbb{C}_3 \setminus \mathbb{Z}_3$ with $x^2 = 2$
     and $\lVert x \rVert = 1$, proof that $\lVert E_{2m+1}(0) \rVert_3 = 1$ for every $m \in
     \mathbb{N}$, non-summability (`¬ Summable`) of the series in Eq. (1.17), Theorem 2
     (Eq. (1.18)), Corollary 1, Theorem 3 (Eq. (1.19)), and Corollary 2 at $x$, and
     non-summability of the exponential series for $q^{\alpha x} = \exp(\alpha x \log q)$ in
     $\mathbb{C}_3$ at $q = 4$ ($\lVert q - 1 \rVert_3 = 1/3 < r_3$), $\alpha = 1$, $x = 3^{-1}$
     ($\lVert x \rVert_3 \lVert q - 1 \rVert_3 = 1 \not< r_3$).
   - Note 5 (Corollary 1, line 583): printed $G_{n+1} / x$ is non-summable on $\mathbb{C}_3$
     for every $x \ne 0$ (even for $1 < \lVert x \rVert$), and even with $x^n$ restored the shifted
     index $G_{n+1}$ disagrees with $G_{p,1}(x)$ on $\mathbb{C}_5$ at $x = 5^{-1}$.
   - Note 6 (Theorem 3 / Eq. (1.19), line 595, and Corollary 2, line 608): shifted indices
     $\widetilde{\xi}_{n,q}^{(\alpha)}$ vs. $\widetilde{\xi}_{n+1,q}^{(\alpha)}$ and $E_n(0)$ vs.
     $E_{n+1}(0)$, disproved on $\mathbb{C}_5$ at $q = 26, x = 5^{-1}$ and $q = 1, x = 5^{-1}$.

## Main declarations

All declarations reside in `namespace Papers.arxiv_1201_1309`.

* `eq1_10_counterexample`: Note 1 counterexample on $\mathbb{C}_5$.
* `eq1_6_counterexample`: Note 2 counterexample on $\mathbb{C}_3$.
* `thm2_counterexample`: Note 3 counterexample on $\mathbb{C}_5$.
* `exists_sqrt_two_padicComplex_three_not_mem_padicInt`,
  `norm_eulerZero_odd_padicComplex_three`,
  `domain_not_summable_eq1_17`,
  `domain_not_summable_cor1`,
  `domain_not_summable_cor2`,
  `domain_not_summable_qPow_exp`: Note 4 divergence counterexamples on $\mathbb{C}_3$.
* `cor1_printed_not_summable`, `cor1_index_counterexample`: Note 5 counterexamples on
  $\mathbb{C}_3$ and $\mathbb{C}_5$.
* `thm3_counterexample`, `cor2_counterexample`: Note 6 counterexamples on $\mathbb{C}_5$.

## Source correspondence

- `arXiv:1201.1309v2` (`main.tex`): counterexamples to printed Eq. (1.10) (line 415), Eq. (1.6)
  (line 353), Theorem 2 / Eq. (1.18) (lines 554–576), Corollary 1 (lines 578–586), Theorem 3 /
  Eq. (1.19) (lines 588–600), and Corollary 2 (lines 602–611), plus $q$-power convergence-disc
  sharpness (lines 163–165, 318–338, 500–600).
-/

public section

open Filter Topology PadicComplex
open scoped Nat

namespace Papers.arxiv_1201_1309

/-! ### 1. Arithmetic, norm, and series-discrepancy helpers on `ℂ_[3]` and `ℂ_[5]` -/

section Helpers

local instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma norm_inv_natCast_succ_le {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    ‖(((k + 1 : ℕ) : ℂ_[p])⁻¹)‖ ≤ ((k + 1 : ℕ) : ℝ) := by
  have hk0 : ((k + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [norm_inv, TauCeti.norm_natCast_eq_norm_padic (p := p),
    Padic.norm_eq_zpow_neg_valuation hk0, Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.succ_pos k) (pow_multiplicity_dvd p (k + 1))

private lemma norm_natCast_eq_one_of_not_dvd {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    (hndvd : ¬ p ∣ m) : ‖(m : ℂ_[p])‖ = 1 := by
  have hm0 : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (fun h ↦ hndvd (h ▸ dvd_zero p))
  rw [TauCeti.norm_natCast_eq_norm_padic (p := p), Padic.norm_eq_zpow_neg_valuation hm0,
    Padic.valuation_natCast, multiplicity_eq_zero_of_not_dvd hndvd]
  simp

private lemma norm_five_eq : ‖(5 : ℂ_[5])‖ = (5 : ℝ)⁻¹ := by
  simpa only [Nat.cast_ofNat] using PadicComplex.norm_p 5

private lemma norm_26_sub_one_five : ‖(26 : ℂ_[5]) - 1‖ = (25 : ℝ)⁻¹ := by
  rw [show (26 : ℂ_[5]) - 1 = (5 : ℂ_[5]) ^ 2 by norm_num, norm_pow, norm_five_eq]
  norm_num

private lemma norm_26_sub_one_lt_expRadius_five : ‖(26 : ℂ_[5]) - 1‖ < Padic.expRadius 5 := by
  rw [norm_26_sub_one_five]
  refine (show (25 : ℝ)⁻¹ < ((5 : ℕ) : ℝ)⁻¹ by norm_num).trans ?_
  exact Padic.inv_lt_expRadius (p := 5) (by decide)

private lemma norm_inv_five : ‖((5 : ℂ_[5])⁻¹)‖ = 5 := by
  rw [norm_inv, norm_five_eq, inv_inv]

private lemma norm_one_mul_26_sub_one_lt :
    ‖(1 : ℂ_[5])‖ * ‖(26 : ℂ_[5]) - 1‖ < Padic.expRadius 5 := by
  simpa only [norm_one, one_mul] using norm_26_sub_one_lt_expRadius_five

private lemma norm_inv_five_mul_26_sub_one_lt :
    ‖((5 : ℂ_[5])⁻¹)‖ * (‖(1 : ℂ_[5])‖ * ‖(26 : ℂ_[5]) - 1‖) < Padic.expRadius 5 := by
  rw [norm_inv_five, norm_one, one_mul, norm_26_sub_one_five]
  have h5 : (5 : ℝ) * (25 : ℝ)⁻¹ = ((5 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [h5]
  exact Padic.inv_lt_expRadius (p := 5) (by decide)

private lemma one_lt_norm_inv_five : 1 < ‖((5 : ℂ_[5])⁻¹)‖ := by
  rw [norm_inv_five]; norm_num

private lemma nat_25_mul_cube_le (k : ℕ) (hk : 3 ≤ k) :
    25 * ((k + 1) * (k + 2) * (k + 3)) ≤ 24 * 5 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : (m + 2) * (m + 3) * (m + 4) ≤ 2 * ((m + 1) * (m + 2) * (m + 3)) := by
      have hlin : m + 4 ≤ 2 * (m + 1) := by omega
      calc (m + 2) * (m + 3) * (m + 4)
        _ ≤ (m + 2) * (m + 3) * (2 * (m + 1)) := Nat.mul_le_mul_left _ hlin
        _ = 2 * ((m + 1) * (m + 2) * (m + 3)) := by ring
    calc 25 * ((m + 1 + 1) * (m + 1 + 2) * (m + 1 + 3))
      _ = 25 * ((m + 2) * (m + 3) * (m + 4)) := by ring
      _ ≤ 25 * (2 * ((m + 1) * (m + 2) * (m + 3))) := Nat.mul_le_mul_left 25 hstep
      _ = 2 * (25 * ((m + 1) * (m + 2) * (m + 3))) := by ring
      _ ≤ 2 * (24 * 5 ^ m) := Nat.mul_le_mul_left 2 ih
      _ ≤ 5 * (24 * 5 ^ m) := Nat.mul_le_mul_right _ (by decide)
      _ = 24 * 5 ^ (m + 1) := by rw [pow_succ]; ring

private lemma tail_bound_five (k : ℕ) (hk : 1 ≤ k) :
    ‖(((k + 1) * (k + 2) * (k + 3) : ℕ) : ℂ_[5])⁻¹‖ * ((5 : ℝ)⁻¹) ^ (k + 1) ≤ 24 / 125 := by
  rcases eq_or_ne k 1 with rfl | hk1
  · have hndvd : ¬ 5 ∣ ((1 + 1) * (1 + 2) * (1 + 3)) := by decide
    rw [norm_inv, norm_natCast_eq_one_of_not_dvd hndvd, inv_one, one_mul]
    norm_num
  · rcases eq_or_ne k 2 with rfl | hk2
    · have h24 : ¬ 5 ∣ (3 * 4) := by decide
      rw [show (((2 + 1) * (2 + 2) * (2 + 3) : ℕ) : ℂ_[5]) = ((3 * 4 : ℕ) : ℂ_[5]) * (5 : ℂ_[5])
          by norm_num, norm_inv, norm_mul, norm_natCast_eq_one_of_not_dvd h24, norm_five_eq,
        one_mul, inv_inv]
      norm_num
    · have hk3 : 3 ≤ k := by omega
      have hsub : (k + 1) * (k + 2) * (k + 3) - 1 + 1 = (k + 1) * (k + 2) * (k + 3) := by
        have : 1 ≤ (k + 1) * (k + 2) * (k + 3) := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _)
          (Nat.succ_pos _)) (Nat.succ_pos _)
        omega
      have hinv : ‖(((k + 1) * (k + 2) * (k + 3) : ℕ) : ℂ_[5])⁻¹‖ ≤
          (((k + 1) * (k + 2) * (k + 3) : ℕ) : ℝ) := by
        simpa only [hsub] using
          norm_inv_natCast_succ_le (p := 5) ((k + 1) * (k + 2) * (k + 3) - 1)
      have hnat : (25 : ℝ) * (((k + 1) * (k + 2) * (k + 3) : ℕ) : ℝ) ≤ 24 * (5 : ℝ) ^ k := by
        exact_mod_cast nat_25_mul_cube_le k hk3
      calc ‖(((k + 1) * (k + 2) * (k + 3) : ℕ) : ℂ_[5])⁻¹‖ * ((5 : ℝ)⁻¹) ^ (k + 1)
        _ ≤ (((k + 1) * (k + 2) * (k + 3) : ℕ) : ℝ) * ((5 : ℝ)⁻¹) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = (25 * (((k + 1) * (k + 2) * (k + 3) : ℕ) : ℝ)) / (125 * (5 : ℝ) ^ k) := by
            rw [inv_pow, pow_succ]; field_simp; ring
        _ ≤ (24 * (5 : ℝ) ^ k) / (125 * (5 : ℝ) ^ k) :=
            div_le_div_of_nonneg_right hnat (by positivity)
        _ = 24 / 125 := by field_simp

private lemma norm_inv_quad_le_inv_cube (n : ℕ) :
    ‖(((n + 1) * (n + 2) : ℕ) : ℂ_[5])⁻¹‖ ≤
      ‖(((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[5])⁻¹‖ := by
  rw [Nat.cast_mul ((n + 1) * (n + 2)) (n + 3), mul_inv, norm_mul]
  have hge : (1 : ℝ) ≤ ‖((n + 3 : ℕ) : ℂ_[5])⁻¹‖ := by
    rw [norm_inv, one_le_inv₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))]
    exact IsUltrametricDist.norm_natCast_le_one ℂ_[5] (n + 3)
  exact le_mul_of_one_le_right (norm_nonneg _) hge

private lemma tendsto_cube_mul_inv_five_pow_zero :
    Tendsto (fun n : ℕ ↦ (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℝ) * ((5 : ℝ)⁻¹) ^ (n + 1))
      atTop (𝓝 0) := by
  have h3 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 3 * ((5 : ℝ)⁻¹) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 3 (by norm_num)
  have h2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * ((5 : ℝ)⁻¹) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num)
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * ((5 : ℝ)⁻¹) ^ n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(5 : ℝ)⁻¹‖ < 1)
  have h0 : Summable (fun n : ℕ ↦ ((5 : ℝ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hcomb := (((h3.add (h2.mul_left 6)).add (h1.mul_left 11)).add
    (h0.mul_left 6)).mul_right ((5 : ℝ)⁻¹)
  exact (hcomb.congr fun n ↦ by push_cast; rw [pow_succ]; ring).tendsto_atTop_zero

private lemma summable_five_cube_series {c A : ℂ_[5]} (hc : ‖c‖ = 1) (hA : ‖A‖ = 5)
    {a : ℕ → ℂ_[5]} (ha : ∀ n, ‖a n‖ ≤ 1) :
    Summable (fun n : ℕ ↦ c ^ (n + 2) / (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[5]) *
      (a n / A ^ (n + 1))) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_cube_mul_inv_five_pow_zero
  rw [norm_mul, norm_div, norm_div, norm_pow, hc, one_pow, norm_pow, hA, one_div, ← norm_inv,
    div_eq_mul_inv, ← inv_pow, mul_comm (‖a n‖)]
  have hsub : (n + 1) * (n + 2) * (n + 3) - 1 + 1 = (n + 1) * (n + 2) * (n + 3) := by
    have : 1 ≤ (n + 1) * (n + 2) * (n + 3) := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _)
      (Nat.succ_pos _)) (Nat.succ_pos _)
    omega
  have hinv : ‖(((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[5])⁻¹‖ ≤
      (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℝ) := by
    simpa only [hsub] using norm_inv_natCast_succ_le (p := 5) ((n + 1) * (n + 2) * (n + 3) - 1)
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (ha n))
    (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right hinv (by positivity))

private lemma tsum_five_cube_ne_of_zero_norm {c A : ℂ_[5]} (hc : ‖c‖ = 1) (hA : ‖A‖ = 5)
    {a b : ℕ → ℂ_[5]} (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (h0 : ‖a 0 - b 0‖ = 1) :
    (∑' n : ℕ, c ^ (n + 2) / (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[5]) * (a n / A ^ (n + 1))) ≠
      ∑' n : ℕ, c ^ (n + 2) / (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[5]) *
        (b n / A ^ (n + 1)) := by
  have hsa := summable_five_cube_series hc hA ha
  have hsb := summable_five_cube_series hc hA hb
  intro heq
  have hsub0 : (∑' n : ℕ, c ^ (n + 2) / (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[5]) *
        (a n / A ^ (n + 1))) -
      (∑' n : ℕ, c ^ (n + 2) / (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[5]) *
        (b n / A ^ (n + 1))) = 0 := sub_eq_zero.mpr heq
  rw [← hsa.tsum_sub hsb, (hsa.sub hsb).tsum_eq_zero_add] at hsub0
  have h0_norm : ‖c ^ (0 + 2) / (((0 + 1) * (0 + 2) * (0 + 3) : ℕ) : ℂ_[5]) *
        (a 0 / A ^ (0 + 1)) -
      c ^ (0 + 2) / (((0 + 1) * (0 + 2) * (0 + 3) : ℕ) : ℂ_[5]) * (b 0 / A ^ (0 + 1))‖ =
      (5 : ℝ)⁻¹ := by
    have halg : c ^ (0 + 2) / (((0 + 1) * (0 + 2) * (0 + 3) : ℕ) : ℂ_[5]) * (a 0 / A ^ (0 + 1)) -
        c ^ (0 + 2) / (((0 + 1) * (0 + 2) * (0 + 3) : ℕ) : ℂ_[5]) * (b 0 / A ^ (0 + 1)) =
        c ^ 2 / ((6 : ℕ) : ℂ_[5]) * ((a 0 - b 0) / A) := by
      simp only [zero_add, pow_one]; push_cast; ring
    rw [halg, norm_mul, norm_div, norm_pow, hc, one_pow,
      norm_natCast_eq_one_of_not_dvd (p := 5) (by decide), div_one, one_mul, norm_div, h0, hA,
      one_div]
  have htail_le : ‖∑' m : ℕ, (c ^ (m + 1 + 2) /
        (((m + 1 + 1) * (m + 1 + 2) * (m + 1 + 3) : ℕ) : ℂ_[5]) * (a (m + 1) / A ^ (m + 1 + 1)) -
      c ^ (m + 1 + 2) /
        (((m + 1 + 1) * (m + 1 + 2) * (m + 1 + 3) : ℕ) : ℂ_[5]) * (b (m + 1) / A ^ (m + 1 + 1)))‖ ≤
      24 / 125 := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by norm_num) fun m ↦ ?_
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_div, norm_div, norm_pow, hc, one_pow, norm_pow, hA, one_div, ← norm_inv,
        div_eq_mul_inv, ← inv_pow, mul_comm (‖a (m + 1)‖)]
      exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (ha (m + 1)))
        (norm_nonneg _)).trans (tail_bound_five (m + 1) (Nat.succ_pos m))
    · rw [norm_neg, norm_mul, norm_div, norm_div, norm_pow, hc, one_pow, norm_pow, hA, one_div,
        ← norm_inv, div_eq_mul_inv, ← inv_pow, mul_comm (‖b (m + 1)‖)]
      exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (hb (m + 1)))
        (norm_nonneg _)).trans (tail_bound_five (m + 1) (Nat.succ_pos m))
  have hlt : ‖∑' m : ℕ, (c ^ (m + 1 + 2) /
        (((m + 1 + 1) * (m + 1 + 2) * (m + 1 + 3) : ℕ) : ℂ_[5]) * (a (m + 1) / A ^ (m + 1 + 1)) -
      c ^ (m + 1 + 2) /
        (((m + 1 + 1) * (m + 1 + 2) * (m + 1 + 3) : ℕ) : ℂ_[5]) * (b (m + 1) / A ^ (m + 1 + 1)))‖ <
      ‖c ^ (0 + 2) / (((0 + 1) * (0 + 2) * (0 + 3) : ℕ) : ℂ_[5]) * (a 0 / A ^ (0 + 1)) -
        c ^ (0 + 2) / (((0 + 1) * (0 + 2) * (0 + 3) : ℕ) : ℂ_[5]) * (b 0 / A ^ (0 + 1))‖ := by
    rw [h0_norm]; exact htail_le.trans_lt (by norm_num)
  have hne := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
  rw [hsub0, norm_zero, max_eq_left hlt.le, h0_norm] at hne
  norm_num at hne

private lemma summable_five_quad_series {c A : ℂ_[5]} (hc : ‖c‖ = 1) (hA : ‖A‖ = 5)
    {a : ℕ → ℂ_[5]} (ha : ∀ n, ‖a n‖ ≤ 1) :
    Summable (fun n : ℕ ↦ c ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[5]) *
      (a n / A ^ (n + 1))) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_cube_mul_inv_five_pow_zero
  rw [norm_mul, norm_div, norm_div, norm_pow, hc, one_pow, norm_pow, hA, one_div, ← norm_inv,
    div_eq_mul_inv, ← inv_pow, mul_comm (‖a n‖)]
  have hsub : (n + 1) * (n + 2) * (n + 3) - 1 + 1 = (n + 1) * (n + 2) * (n + 3) := by
    have : 1 ≤ (n + 1) * (n + 2) * (n + 3) := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _)
      (Nat.succ_pos _)) (Nat.succ_pos _)
    omega
  have hinv : ‖(((n + 1) * (n + 2) : ℕ) : ℂ_[5])⁻¹‖ ≤
      (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℝ) :=
    (norm_inv_quad_le_inv_cube n).trans <| by
      simpa only [hsub] using norm_inv_natCast_succ_le (p := 5) ((n + 1) * (n + 2) * (n + 3) - 1)
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (ha n))
    (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right hinv (by positivity))

private lemma tsum_five_quad_ne_of_zero_norm {c A : ℂ_[5]} (hc : ‖c‖ = 1) (hA : ‖A‖ = 5)
    {a b : ℕ → ℂ_[5]} (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (h0 : ‖a 0 - b 0‖ = 1) :
    (∑' n : ℕ, c ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[5]) * (a n / A ^ (n + 1))) ≠
      ∑' n : ℕ, c ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[5]) * (b n / A ^ (n + 1)) := by
  have hsa := summable_five_quad_series hc hA ha
  have hsb := summable_five_quad_series hc hA hb
  intro heq
  have hsub0 : (∑' n : ℕ, c ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[5]) * (a n / A ^ (n + 1))) -
      (∑' n : ℕ, c ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[5]) * (b n / A ^ (n + 1))) = 0 :=
    sub_eq_zero.mpr heq
  rw [← hsa.tsum_sub hsb, (hsa.sub hsb).tsum_eq_zero_add] at hsub0
  have h0_norm : ‖c ^ (0 + 2) / (((0 + 1) * (0 + 2) : ℕ) : ℂ_[5]) * (a 0 / A ^ (0 + 1)) -
      c ^ (0 + 2) / (((0 + 1) * (0 + 2) : ℕ) : ℂ_[5]) * (b 0 / A ^ (0 + 1))‖ = (5 : ℝ)⁻¹ := by
    have halg : c ^ (0 + 2) / (((0 + 1) * (0 + 2) : ℕ) : ℂ_[5]) * (a 0 / A ^ (0 + 1)) -
        c ^ (0 + 2) / (((0 + 1) * (0 + 2) : ℕ) : ℂ_[5]) * (b 0 / A ^ (0 + 1)) =
        c ^ 2 / (2 : ℂ_[5]) * ((a 0 - b 0) / A) := by
      simp only [zero_add, pow_one]; push_cast; ring
    rw [halg, norm_mul, norm_div, norm_pow, hc, one_pow,
      PadicInt.norm_two_eq_one_of_ne_two (p := 5) (by decide), div_one, one_mul, norm_div, h0, hA,
      one_div]
  have htail_le : ‖∑' m : ℕ, (c ^ (m + 1 + 2) /
        (((m + 1 + 1) * (m + 1 + 2) : ℕ) : ℂ_[5]) * (a (m + 1) / A ^ (m + 1 + 1)) -
      c ^ (m + 1 + 2) /
        (((m + 1 + 1) * (m + 1 + 2) : ℕ) : ℂ_[5]) * (b (m + 1) / A ^ (m + 1 + 1)))‖ ≤
      24 / 125 := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by norm_num) fun m ↦ ?_
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_div, norm_div, norm_pow, hc, one_pow, norm_pow, hA, one_div, ← norm_inv,
        div_eq_mul_inv, ← inv_pow, mul_comm (‖a (m + 1)‖)]
      exact ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (ha (m + 1)))
        (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right (norm_inv_quad_le_inv_cube (m + 1))
        (by positivity))).trans (tail_bound_five (m + 1) (Nat.succ_pos m))
    · rw [norm_neg, norm_mul, norm_div, norm_div, norm_pow, hc, one_pow, norm_pow, hA, one_div,
        ← norm_inv, div_eq_mul_inv, ← inv_pow, mul_comm (‖b (m + 1)‖)]
      exact ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (hb (m + 1)))
        (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right (norm_inv_quad_le_inv_cube (m + 1))
        (by positivity))).trans (tail_bound_five (m + 1) (Nat.succ_pos m))
  have hlt : ‖∑' m : ℕ, (c ^ (m + 1 + 2) /
        (((m + 1 + 1) * (m + 1 + 2) : ℕ) : ℂ_[5]) * (a (m + 1) / A ^ (m + 1 + 1)) -
      c ^ (m + 1 + 2) /
        (((m + 1 + 1) * (m + 1 + 2) : ℕ) : ℂ_[5]) * (b (m + 1) / A ^ (m + 1 + 1)))‖ <
      ‖c ^ (0 + 2) / (((0 + 1) * (0 + 2) : ℕ) : ℂ_[5]) * (a 0 / A ^ (0 + 1)) -
        c ^ (0 + 2) / (((0 + 1) * (0 + 2) : ℕ) : ℂ_[5]) * (b 0 / A ^ (0 + 1))‖ := by
    rw [h0_norm]; exact htail_le.trans_lt (by norm_num)
  have hne := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
  rw [hsub0, norm_zero, max_eq_left hlt.le, h0_norm] at hne
  norm_num at hne

private lemma norm_modQGenocchi_26_sub_one_lt (n : ℕ) :
    ‖modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) 1 1 (n + 1) -
        algebraMap ℚ ℂ_[5] (genocchiNumber (n + 1))‖ < (5 : ℝ)⁻¹ := by
  have hq := norm_26_sub_one_lt_expRadius_five
  have h1 := norm_one_mul_26_sub_one_lt
  have h5_lt : (5 : ℝ)⁻¹ < Padic.expRadius 5 := by
    simpa only [Nat.cast_ofNat] using Padic.inv_lt_expRadius (p := 5) (by decide)
  have hdiv_lt : ‖(26 : ℂ_[5]) - 1‖ / Padic.expRadius 5 < (5 : ℝ)⁻¹ := by
    rw [norm_26_sub_one_five, div_lt_iff₀ Padic.expRadius_pos]
    calc (25 : ℝ)⁻¹ = (5 : ℝ)⁻¹ * (5 : ℝ)⁻¹ := by norm_num
      _ < (5 : ℝ)⁻¹ * Padic.expRadius 5 := mul_lt_mul_of_pos_left h5_lt (by norm_num)
  have hw := modQGenocchi_witt (p := 5) (by decide) hq h1 h1 n
  have hn1 : ((n + 1 : ℕ) : ℂ_[5]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [div_eq_iff hn1] at hw
  have hcl : algebraMap ℚ ℂ_[5] (genocchiNumber (n + 1)) =
      PadicInt.fermionicIntegral 5 (by decide) (K := ℂ_[5])
        ⟨fun ξ : ℤ_[5] ↦ (algebraMap ℚ_[5] ℂ_[5] (ξ : ℚ_[5])) ^ n,
          ((continuous_algebraMap ℚ_[5] ℂ_[5]).comp
            PadicInt.isEmbedding_coe_ringHom.continuous).pow n⟩ * ((n + 1 : ℕ) : ℂ_[5]) := by
    rw [PadicInt.fermionicIntegral_pow (p := 5) (by decide) (K := ℂ_[5]) n,
      eulerZero_eq_genocchiNumber_div n, map_div₀, map_natCast, div_mul_cancel₀ _ hn1]
  rw [hw, hcl, ← sub_mul, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one ℂ_[5] (n + 1))).trans_lt ?_
  set f1 : C(ℤ_[5], ℂ_[5]) :=
    ⟨fun ξ : ℤ_[5] ↦ qBracket (26 : ℂ_[5]) (algebraMap ℚ_[5] ℂ_[5] (ξ : ℚ_[5])) ^ n,
      (continuous_qBracket_padicInt hq).pow n⟩
  set f0 : C(ℤ_[5], ℂ_[5]) :=
    ⟨fun ξ : ℤ_[5] ↦ (algebraMap ℚ_[5] ℂ_[5] (ξ : ℚ_[5])) ^ n,
      ((continuous_algebraMap ℚ_[5] ℂ_[5]).comp
        PadicInt.isEmbedding_coe_ringHom.continuous).pow n⟩
  have heq_w : weightedFermionicQIntegral (p := 5) (by decide) (qPow (26 : ℂ_[5]) 1)
      ((norm_qPow_sub_one_eq hq h1).trans_lt (h1.trans Padic.expRadius_lt_one))
      ⟨fun ξ : ℤ_[5] ↦ qBracket (qPow (26 : ℂ_[5]) 1) (algebraMap ℚ_[5] ℂ_[5] (ξ : ℚ_[5])) ^ n,
        (continuous_qBracket_padicInt ((norm_qPow_sub_one_eq hq h1).trans_lt h1)).pow n⟩ =
      ((1 + (26 : ℂ_[5])) / 2) *
        PadicInt.fermionicIntegral 5 (by decide) (K := ℂ_[5]) f1 := by
    rw [weightedFermionicQIntegral_eq_half_mul_fermionicIntegral]
    simp_rw [qPow_one_right hq]
    rfl
  rw [heq_w]
  have hdecomp : ((1 + (26 : ℂ_[5])) / 2) *
        PadicInt.fermionicIntegral 5 (by decide) (K := ℂ_[5]) f1 -
      PadicInt.fermionicIntegral 5 (by decide) (K := ℂ_[5]) f0 =
      (((1 + (26 : ℂ_[5])) / 2 - 1) * PadicInt.fermionicIntegral 5 (by decide) (K := ℂ_[5]) f1) +
        PadicInt.fermionicIntegral 5 (by decide) (K := ℂ_[5]) (f1 - f0) := by
    rw [map_sub]; ring
  rw [hdecomp]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · have hhalf : ‖(1 + (26 : ℂ_[5])) / 2 - 1‖ = (25 : ℝ)⁻¹ := by
      have h2 : (2 : ℂ_[5]) ≠ 0 := norm_ne_zero_iff.mp
        (by rw [PadicInt.norm_two_eq_one_of_ne_two (p := 5) (by decide)]; exact one_ne_zero)
      rw [show (1 + (26 : ℂ_[5])) / 2 - 1 = ((26 : ℂ_[5]) - 1) / 2 by field_simp [h2]; ring,
        norm_div, norm_26_sub_one_five, PadicInt.norm_two_eq_one_of_ne_two (p := 5) (by decide),
        div_one]
    have hf1_le : ‖f1‖ ≤ 1 := by
      rw [ContinuousMap.norm_le _ zero_le_one]
      intro ξ
      have hξ_le : ‖algebraMap ℚ_[5] ℂ_[5] (ξ : ℚ_[5])‖ ≤ 1 := by
        rw [norm_algebraMap']; exact ξ.norm_le_one
      have hξ_lt : ‖algebraMap ℚ_[5] ℂ_[5] (ξ : ℚ_[5])‖ * ‖(26 : ℂ_[5]) - 1‖ < Padic.expRadius 5 :=
        (mul_le_of_le_one_left (norm_nonneg _) hξ_le).trans_lt hq
      change ‖qBracket (26 : ℂ_[5]) (algebraMap ℚ_[5] ℂ_[5] (ξ : ℚ_[5])) ^ n‖ ≤ 1
      rw [norm_pow, norm_qBracket_eq hq hξ_lt]
      exact pow_le_one₀ (norm_nonneg _) hξ_le
    rw [norm_mul, hhalf]
    exact (mul_le_of_le_one_right (by norm_num)
      ((PadicInt.norm_fermionicIntegral_le (p := 5) (by decide) (K := ℂ_[5]) f1).trans
        hf1_le)).trans_lt (by norm_num)
  · refine (PadicInt.norm_fermionicIntegral_le (p := 5) (by decide)
        (K := ℂ_[5]) (f1 - f0)).trans_lt ?_
    have hle : ‖f1 - f0‖ ≤ ‖(26 : ℂ_[5]) - 1‖ / Padic.expRadius 5 := by
      rw [ContinuousMap.norm_le _ (div_nonneg (norm_nonneg _) Padic.expRadius_pos.le)]
      intro ξ
      set z : ℂ_[5] := algebraMap ℚ_[5] ℂ_[5] (ξ : ℚ_[5])
      have hz_le : ‖z‖ ≤ 1 := by rw [norm_algebraMap']; exact ξ.norm_le_one
      have hz_lt : ‖z‖ * ‖(26 : ℂ_[5]) - 1‖ < Padic.expRadius 5 :=
        (mul_le_of_le_one_left (norm_nonneg _) hz_le).trans_lt hq
      change ‖qBracket (26 : ℂ_[5]) z ^ n - z ^ n‖ ≤ ‖(26 : ℂ_[5]) - 1‖ / Padic.expRadius 5
      cases n with
      | zero => simp only [pow_zero, sub_self, norm_zero]
                exact div_nonneg (norm_nonneg _) Padic.expRadius_pos.le
      | succ m =>
        have htele : qBracket (26 : ℂ_[5]) z ^ (m + 1) - z ^ (m + 1) =
            (qBracket (26 : ℂ_[5]) z - z) *
              ∑ k ∈ Finset.range (m + 1), qBracket (26 : ℂ_[5]) z ^ k * z ^ (m - k) := by
          simpa only [mul_comm, Nat.add_sub_cancel] using
            (geom_sum₂_mul (qBracket (26 : ℂ_[5]) z) z (m + 1)).symm
        rw [htele, norm_mul]
        have hsum_le :
            ‖∑ k ∈ Finset.range (m + 1), qBracket (26 : ℂ_[5]) z ^ k * z ^ (m - k)‖ ≤ 1 :=
          IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k hk ↦ by
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [norm_mul, norm_pow, norm_pow, norm_qBracket_eq hq hz_lt, ← pow_add,
              Nat.add_sub_cancel' hkm]
            exact pow_le_one₀ (norm_nonneg z) hz_le
        have hdiff_le : ‖qBracket (26 : ℂ_[5]) z - z‖ ≤ ‖(26 : ℂ_[5]) - 1‖ / Padic.expRadius 5 :=
          (norm_qBracket_sub_le hq hz_lt).trans <|
            mul_le_of_le_one_left (div_nonneg (norm_nonneg _) Padic.expRadius_pos.le)
              (max_le hz_le (pow_le_one₀ (norm_nonneg z) hz_le))
        exact (mul_le_of_le_one_right (norm_nonneg _) hsum_le).trans hdiff_le
    exact hle.trans_lt hdiv_lt

end Helpers

/-! ### 2. Joint intended-domain non-vacuity and nonvanishing witness on `ℂ_[5]` -/

section JointWitness

local instance instFactPrime5_jw : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma norm_modQLogGamma_26_inv_five_eq {α β : ℂ_[5]} (hα1 : ‖α‖ = 1) (hβ1 : ‖β‖ = 1) :
    ‖modQLogGamma (p := 5) (by decide) (26 : ℂ_[5]) α β ((5 : ℂ_[5])⁻¹)‖ = 5 := by
  have hq := norm_26_sub_one_lt_expRadius_five
  have hα : ‖α‖ * ‖(26 : ℂ_[5]) - 1‖ < Padic.expRadius 5 := by rw [hα1, one_mul]; exact hq
  have hβ : ‖β‖ * ‖(26 : ℂ_[5]) - 1‖ < Padic.expRadius 5 := by rw [hβ1, one_mul]; exact hq
  have hx : ‖((5 : ℂ_[5])⁻¹)‖ * (‖α‖ * ‖(26 : ℂ_[5]) - 1‖) < Padic.expRadius 5 := by
    rw [hα1, ← norm_one (α := ℂ_[5])]; exact norm_inv_five_mul_26_sub_one_lt
  have hthm2 := modQLogGamma_eq_tsum_modQGenocchi (p := 5) (by decide) hq hα hβ hx
    one_lt_norm_inv_five
  set uα : ℂ_[5] := qPow (26 : ℂ_[5]) α
  set uβ : ℂ_[5] := qPow (26 : ℂ_[5]) β
  have huα_norm : ‖uα - 1‖ = (25 : ℝ)⁻¹ := by
    rw [norm_qPow_sub_one_eq hq hα, hα1, one_mul, norm_26_sub_one_five]
  have huα_r : ‖uα - 1‖ < Padic.expRadius 5 := (norm_qPow_sub_one_eq hq hα).trans_lt hα
  have huβ_r : ‖uβ - 1‖ < Padic.expRadius 5 := (norm_qPow_sub_one_eq hq hβ).trans_lt hβ
  have hxuα : ‖((5 : ℂ_[5])⁻¹)‖ * ‖uα - 1‖ < Padic.expRadius 5 := by
    rw [norm_qPow_sub_one_eq hq hα]; exact hx
  set A : ℂ_[5] := qBracket uα ((5 : ℂ_[5])⁻¹)
  have hA_norm : ‖A‖ = 5 := by rw [norm_qBracket_eq huα_r hxuα, norm_inv_five]
  have h5A_r : ‖(5 : ℂ_[5]) * A - 1‖ < Padic.expRadius 5 := by
    have hsub := norm_qBracket_sub_le huα_r hxuα
    rw [norm_inv_five, huα_norm, show max (5 : ℝ) (5 ^ 2) = 25 by norm_num] at hsub
    have h5ne : (5 : ℂ_[5]) ≠ 0 := by norm_num
    rw [show (5 : ℂ_[5]) * A - 1 = (5 : ℂ_[5]) * (A - (5 : ℂ_[5])⁻¹) by field_simp [h5ne],
      norm_mul, norm_five_eq]
    have h25 : (5 : ℝ)⁻¹ < Padic.expRadius 5 ^ 2 := by
      rw [Padic.expRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_neg_one (5 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    calc (5 : ℝ)⁻¹ * ‖A - (5 : ℂ_[5])⁻¹‖
      _ ≤ (5 : ℝ)⁻¹ * (25 * ((25 : ℝ)⁻¹ / Padic.expRadius 5)) :=
          mul_le_mul_of_nonneg_left hsub (by norm_num)
      _ = (5 : ℝ)⁻¹ / Padic.expRadius 5 := by
          have hrp : Padic.expRadius 5 ≠ 0 := Padic.expRadius_pos.ne'
          field_simp [hrp]
      _ < Padic.expRadius 5 := (div_lt_iff₀ Padic.expRadius_pos).mpr (by rw [sq] at h25; exact h25)
  have hlogA_lt : ‖iwasawaLog A‖ < 1 := by
    have h5ne : (5 : ℂ_[5]) ≠ 0 := by norm_num
    have hAne : A ≠ 0 := norm_ne_zero_iff.mp (by rw [hA_norm]; norm_num)
    have hlog_eq : iwasawaLog A = logOneAdd ((5 : ℂ_[5]) * A - 1) := by
      have h := iwasawaLog_mul h5ne hAne
      rw [show iwasawaLog (5 : ℂ_[5]) = 0 by
          simpa only [Nat.cast_ofNat] using iwasawaLog_p (p := 5), zero_add] at h
      rw [← h, ← iwasawaLog_one_add (h5A_r.trans Padic.expRadius_lt_one), add_sub_cancel]
    rw [hlog_eq, norm_logOneAdd_eq h5A_r]
    exact h5A_r.trans Padic.expRadius_lt_one
  have h2_norm : ‖qBracket uβ (2 : ℂ_[5]) / 2‖ = 1 := by
    rw [qBracket_two huβ_r, norm_div,
      show ‖1 + uβ‖ = 1 by
        simpa only [zpow_one] using PadicInt.norm_one_add_zpow_eq_one (p := 5) (by decide)
          (huβ_r.trans Padic.expRadius_lt_one) 1,
      PadicInt.norm_two_eq_one_of_ne_two (p := 5) (by decide), div_one]
  have hmain_norm : ‖-(A * (qBracket uβ (2 : ℂ_[5]) / 2))‖ = 5 := by
    rw [norm_neg, norm_mul, hA_norm, h2_norm, mul_one]
  have hqpow_norm : ‖qPow (26 : ℂ_[5]) (α * (5 : ℂ_[5])⁻¹)‖ = 1 :=
    norm_qPow_eq_one hq (by rw [norm_mul, mul_comm ‖α‖, mul_assoc]; exact hx)
  have hg2_le : ‖modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) α β 2 / 2‖ ≤ 1 := by
    simpa only [Nat.reduceAdd, Nat.cast_ofNat] using
      norm_modQGenocchi_div_le_one (p := 5) (by decide) hq hα hβ 1
  have hterm1_lt : ‖(qBracket uβ (2 : ℂ_[5]) / 2 * A +
      qPow (26 : ℂ_[5]) (α * (5 : ℂ_[5])⁻¹) *
        (modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) α β 2 / 2)) * iwasawaLog A‖ < 5 := by
    rw [norm_mul]
    have hcoeff_le : ‖qBracket uβ (2 : ℂ_[5]) / 2 * A +
        qPow (26 : ℂ_[5]) (α * (5 : ℂ_[5])⁻¹) *
          (modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) α β 2 / 2)‖ ≤ 5 := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, h2_norm, hA_norm, one_mul]
      · rw [norm_mul, hqpow_norm, one_mul]; exact hg2_le.trans (by norm_num)
    exact (mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)).trans_lt
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left hlogA_lt (by norm_num : (0 : ℝ) < 5))
  have hsum_le : ‖∑' n : ℕ, (-qPow (26 : ℂ_[5]) (α * (5 : ℂ_[5])⁻¹)) ^ (n + 2) /
      (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[5]) *
      (modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) α β (n + 3) / A ^ (n + 1))‖ ≤ 1 := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun n ↦ ?_
    have hgn : ‖modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) α β (n + 3) /
        ((n + 3 : ℕ) : ℂ_[5])‖ ≤ 1 :=
      norm_modQGenocchi_div_le_one (p := 5) (by decide) hq hα hβ (n + 2)
    have hrew : (-qPow (26 : ℂ_[5]) (α * (5 : ℂ_[5])⁻¹)) ^ (n + 2) /
          (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[5]) *
          (modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) α β (n + 3) / A ^ (n + 1)) =
        (-qPow (26 : ℂ_[5]) (α * (5 : ℂ_[5])⁻¹)) ^ (n + 2) *
          (modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) α β (n + 3) / ((n + 3 : ℕ) : ℂ_[5])) *
          (((n + 1) * (n + 2) : ℕ) : ℂ_[5])⁻¹ * (A ^ (n + 1))⁻¹ := by
      rw [Nat.cast_mul]; ring
    rw [hrew, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, hqpow_norm, one_pow, one_mul,
      norm_inv, norm_inv, norm_pow, hA_norm, ← inv_pow, mul_assoc]
    refine (mul_le_of_le_one_left (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (pow_nonneg (by norm_num) _)) hgn).trans ?_
    rw [← norm_inv]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h2 : ¬ 5 ∣ ((0 + 1) * (0 + 2)) := by decide
      rw [norm_inv, norm_natCast_eq_one_of_not_dvd h2]; norm_num
    · exact ((mul_le_mul_of_nonneg_right (norm_inv_quad_le_inv_cube n)
        (pow_nonneg (by norm_num) _)).trans (tail_bound_five n hn)).trans (by norm_num)
  have hrest_lt : ‖(qBracket uβ (2 : ℂ_[5]) / 2 * A +
        qPow (26 : ℂ_[5]) (α * (5 : ℂ_[5])⁻¹) *
          (modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) α β 2 / 2)) * iwasawaLog A +
      ∑' n : ℕ, (-qPow (26 : ℂ_[5]) (α * (5 : ℂ_[5])⁻¹)) ^ (n + 2) /
        (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[5]) *
        (modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) α β (n + 3) / A ^ (n + 1))‖ < 5 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt hterm1_lt (hsum_le.trans_lt (by norm_num)))
  rw [hthm2, sub_eq_add_neg, add_comm,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hmain_norm]; exact hrest_lt.ne'),
    hmain_norm, max_eq_left hrest_lt.le]

/-- Joint intended-domain non-vacuity example at `(q = 26 ≠ 1, α = 1, β = 1, x = 5⁻¹)` in
`ℂ_[5]`: all convergence-disc and exterior-domain hypotheses hold simultaneously, and
`G_{5,26}^{(1,1)}(5⁻¹) ≠ 0` (with exact norm `5`). -/
example :
    (26 : ℂ_[5]) ≠ 1 ∧
      ‖(26 : ℂ_[5]) - 1‖ < Padic.expRadius 5 ∧
      ‖(1 : ℂ_[5])‖ * ‖(26 : ℂ_[5]) - 1‖ < Padic.expRadius 5 ∧
      ‖((5 : ℂ_[5])⁻¹)‖ * (‖(1 : ℂ_[5])‖ * ‖(26 : ℂ_[5]) - 1‖) < Padic.expRadius 5 ∧
      1 < ‖((5 : ℂ_[5])⁻¹)‖ ∧
      ((5 : ℂ_[5])⁻¹) ∉ Set.range (fun ξ : ℤ_[5] ↦ algebraMap ℚ_[5] ℂ_[5] (ξ : ℚ_[5])) ∧
      modQLogGamma (p := 5) (by decide) (26 : ℂ_[5]) 1 1 ((5 : ℂ_[5])⁻¹) ≠ 0 := by
  refine ⟨by norm_num, norm_26_sub_one_lt_expRadius_five, norm_one_mul_26_sub_one_lt,
    norm_inv_five_mul_26_sub_one_lt, one_lt_norm_inv_five,
    not_mem_range_padicInt_of_one_lt_norm one_lt_norm_inv_five, ?_⟩
  exact norm_ne_zero_iff.mp
    (by rw [norm_modQLogGamma_26_inv_five_eq norm_one norm_one]; norm_num)

/-- Joint intended-domain non-vacuity example with distinct non-unit weights
`(q = 26 ≠ 1, α = 2 ≠ 1, β = 3 ≠ 1, α ≠ β, x = 5⁻¹)` in `ℂ_[5]`, with nonvanishing
`G_{5,26}^{(2,3)}(5⁻¹) ≠ 0` (exact norm `5`). -/
example :
    (26 : ℂ_[5]) ≠ 1 ∧ (2 : ℂ_[5]) ≠ 1 ∧ (3 : ℂ_[5]) ≠ 1 ∧ (2 : ℂ_[5]) ≠ 3 ∧
      ‖(26 : ℂ_[5]) - 1‖ < Padic.expRadius 5 ∧
      ‖(2 : ℂ_[5])‖ * ‖(26 : ℂ_[5]) - 1‖ < Padic.expRadius 5 ∧
      ‖(3 : ℂ_[5])‖ * ‖(26 : ℂ_[5]) - 1‖ < Padic.expRadius 5 ∧
      ‖((5 : ℂ_[5])⁻¹)‖ * (‖(2 : ℂ_[5])‖ * ‖(26 : ℂ_[5]) - 1‖) < Padic.expRadius 5 ∧
      1 < ‖((5 : ℂ_[5])⁻¹)‖ ∧
      ((5 : ℂ_[5])⁻¹) ∉ Set.range (fun ξ : ℤ_[5] ↦ algebraMap ℚ_[5] ℂ_[5] (ξ : ℚ_[5])) ∧
      modQLogGamma (p := 5) (by decide) (26 : ℂ_[5]) 2 3 ((5 : ℂ_[5])⁻¹) ≠ 0 := by
  have h2_norm : ‖(2 : ℂ_[5])‖ = 1 :=
    PadicInt.norm_two_eq_one_of_ne_two (p := 5) (by decide)
  have h3_norm : ‖(3 : ℂ_[5])‖ = 1 :=
    norm_natCast_eq_one_of_not_dvd (p := 5) (m := 3) (by decide)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, norm_26_sub_one_lt_expRadius_five,
    by rw [h2_norm, one_mul]; exact norm_26_sub_one_lt_expRadius_five,
    by rw [h3_norm, one_mul]; exact norm_26_sub_one_lt_expRadius_five,
    by rw [h2_norm, ← norm_one (α := ℂ_[5])]; exact norm_inv_five_mul_26_sub_one_lt,
    one_lt_norm_inv_five, not_mem_range_padicInt_of_one_lt_norm one_lt_norm_inv_five, ?_⟩
  exact norm_ne_zero_iff.mp
    (by rw [norm_modQLogGamma_26_inv_five_eq h2_norm h3_norm]; norm_num)

end JointWitness

/-! ### 3. Compiling counterexamples to all six compiled-source discrepancies -/

section DiscrepancyCounterexamples

local instance instFactPrime3_ec : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance instFactPrime5_ec : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- At `x = 5 ∈ ℂ_[5]` (`‖5‖ = 1/5 < 1`), the series
`1 + ∑_{n=1}^∞ (-1)^{n+1} / (n (n + 1)) * x^n` differs from `1 + log(1 + x)` by an element of
5-adic norm `1 / 5`. -/
theorem eq1_10_counterexample :
    1 + logOneAdd (5 : ℂ_[5]) ≠
      1 + ∑' k : ℕ, (-1 : ℂ_[5]) ^ k / (((k + 1) * (k + 2) : ℕ) : ℂ_[5]) *
        (5 : ℂ_[5]) ^ (k + 1) := by
  have h5_lt : ‖(5 : ℂ_[5])‖ < 1 := by rw [norm_five_eq]; norm_num
  have hs1 : Summable (fun k : ℕ ↦ (-1 : ℂ_[5]) ^ k * (5 : ℂ_[5]) ^ (k + 1) /
      ((k + 1 : ℕ) : ℂ_[5])) := summable_logOneAdd_term h5_lt
  have hs2 : Summable (fun k : ℕ ↦ (-1 : ℂ_[5]) ^ k / (((k + 1) * (k + 2) : ℕ) : ℂ_[5]) *
      (5 : ℂ_[5]) ^ (k + 1)) := by
    have h := (summable_one_add_mul_logOneAdd_term h5_lt).mul_right ((5 : ℂ_[5])⁻¹)
    refine h.congr fun k ↦ ?_
    have h5ne : (5 : ℂ_[5]) ≠ 0 := by norm_num
    rw [pow_succ (5 : ℂ_[5]) (k + 1)]; field_simp [h5ne]
  have hdiff : (1 + logOneAdd (5 : ℂ_[5])) -
      (1 + ∑' k : ℕ, (-1 : ℂ_[5]) ^ k / (((k + 1) * (k + 2) : ℕ) : ℂ_[5]) *
        (5 : ℂ_[5]) ^ (k + 1)) =
      ∑' k : ℕ, (-1 : ℂ_[5]) ^ k * (5 : ℂ_[5]) ^ (k + 1) / ((k + 2 : ℕ) : ℂ_[5]) := by
    rw [add_sub_add_left_eq_sub, logOneAdd_def, ← hs1.tsum_sub hs2]
    refine tsum_congr fun k ↦ ?_
    have hk1 : ((k + 1 : ℕ) : ℂ_[5]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hk2 : ((k + 2 : ℕ) : ℂ_[5]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [Nat.cast_mul]; field_simp [hk1, hk2]; push_cast; ring
  have hs_diff : Summable (fun k : ℕ ↦
      (-1 : ℂ_[5]) ^ k * (5 : ℂ_[5]) ^ (k + 1) / ((k + 2 : ℕ) : ℂ_[5])) := by
    refine (hs1.sub hs2).congr fun k ↦ ?_
    have hk1 : ((k + 1 : ℕ) : ℂ_[5]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hk2 : ((k + 2 : ℕ) : ℂ_[5]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [Nat.cast_mul]; field_simp [hk1, hk2]; push_cast; ring
  rw [hs_diff.tsum_eq_zero_add] at hdiff
  have h0_norm : ‖(-1 : ℂ_[5]) ^ 0 * (5 : ℂ_[5]) ^ (0 + 1) / ((0 + 2 : ℕ) : ℂ_[5])‖ =
      (5 : ℝ)⁻¹ := by
    simp only [pow_zero, one_mul, zero_add, pow_one, Nat.cast_ofNat, norm_div, norm_five_eq,
      PadicInt.norm_two_eq_one_of_ne_two (p := 5) (by decide), div_one]
  have hnat_bd : ∀ m : ℕ, 25 * (m + 3) ≤ 3 * 5 ^ (m + 2) := fun m ↦ by
    induction m with
    | zero => decide
    | succ m ih =>
      calc 25 * (m + 1 + 3) = 25 * (m + 3) + 25 := by ring
        _ ≤ 3 * 5 ^ (m + 2) + 3 * 5 ^ (m + 2) := by
            have h5 : 5 ^ 2 ≤ 5 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
        _ ≤ 5 * (3 * 5 ^ (m + 2)) := by omega
        _ = 3 * 5 ^ (m + 1 + 2) := by rw [pow_succ]; ring
  have htail_le : ‖∑' m : ℕ, (-1 : ℂ_[5]) ^ (m + 1) * (5 : ℂ_[5]) ^ (m + 1 + 1) /
      ((m + 1 + 2 : ℕ) : ℂ_[5])‖ ≤ 3 / 25 := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by norm_num) fun m ↦ ?_
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, norm_five_eq]
    have hinv := norm_inv_natCast_succ_le (p := 5) (m + 2)
    have hnat : (25 : ℝ) * ((m + 3 : ℕ) : ℝ) ≤ 3 * (5 : ℝ) ^ (m + 2) := by
      exact_mod_cast hnat_bd m
    calc ((5 : ℝ)⁻¹) ^ (m + 2) * ‖(((m + 3 : ℕ) : ℂ_[5])⁻¹)‖
      _ ≤ ((5 : ℝ)⁻¹) ^ (m + 2) * ((m + 3 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (25 * ((m + 3 : ℕ) : ℝ)) / (25 * (5 : ℝ) ^ (m + 2)) := by
          rw [inv_pow]; field_simp
      _ ≤ (3 * (5 : ℝ) ^ (m + 2)) / (25 * (5 : ℝ) ^ (m + 2)) :=
          div_le_div_of_nonneg_right hnat (by positivity)
      _ = 3 / 25 := by field_simp
  have hnorm_pos : ‖(1 + logOneAdd (5 : ℂ_[5])) -
      (1 + ∑' k : ℕ, (-1 : ℂ_[5]) ^ k / (((k + 1) * (k + 2) : ℕ) : ℂ_[5]) *
        (5 : ℂ_[5]) ^ (k + 1))‖ = (5 : ℝ)⁻¹ := by
    rw [hdiff, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [h0_norm]; exact (htail_le.trans_lt (by norm_num)).ne'),
      h0_norm, max_eq_left (htail_le.trans (by norm_num))]
  intro heq
  rw [heq, sub_self, norm_zero] at hnorm_pos
  norm_num at hnorm_pos

/-- In `ℂ_[3]` at `q = 1, α = 1`, the unweighted first-moment integral
`∫_{ℤ_3} 1^{-ξ} [ξ]_1 dμ_{-1}(ξ)` equals `-1 / 2`, whereas `g_{1,1}^{(1,1)} / 1 = 1`. -/
theorem eq1_6_counterexample :
    weightedFermionicQIntegral (p := 3) (by decide) (1 : ℂ_[3]) (by simp)
        ⟨fun ξ : ℤ_[3] ↦ qBracket (qPow (1 : ℂ_[3]) 1) (algebraMap ℚ_[3] ℂ_[3] (ξ : ℚ_[3])),
          continuous_qBracket_padicInt (by simp [Padic.expRadius_pos])⟩ ≠
      modQGenocchi (p := 3) (by decide) (1 : ℂ_[3]) 1 1 (0 + 1) / ((0 + 1 : ℕ) : ℂ_[3]) := by
  have hlhs : weightedFermionicQIntegral (p := 3) (by decide) (1 : ℂ_[3]) (by simp)
      ⟨fun ξ : ℤ_[3] ↦ qBracket (qPow (1 : ℂ_[3]) 1) (algebraMap ℚ_[3] ℂ_[3] (ξ : ℚ_[3])),
        continuous_qBracket_padicInt (by simp [Padic.expRadius_pos])⟩ =
      algebraMap ℚ ℂ_[3] (-1 / 2 : ℚ) := by
    rw [weightedFermionicQIntegral_one]
    have hpow := PadicInt.fermionicIntegral_pow (p := 3) (by decide) (K := ℂ_[3]) 1
    have heq : (⟨fun ξ : ℤ_[3] ↦ qBracket (qPow (1 : ℂ_[3]) 1)
          (algebraMap ℚ_[3] ℂ_[3] (ξ : ℚ_[3])),
        continuous_qBracket_padicInt (by simp [Padic.expRadius_pos])⟩ : C(ℤ_[3], ℂ_[3])) =
        ⟨fun ξ : ℤ_[3] ↦ (algebraMap ℚ_[3] ℂ_[3] (ξ : ℚ_[3])) ^ 1,
          ((continuous_algebraMap ℚ_[3] ℂ_[3]).comp
            PadicInt.isEmbedding_coe_ringHom.continuous).pow 1⟩ := by
      ext ξ; simp only [ContinuousMap.coe_mk, qPow_one_left, qBracket_one_left, pow_one]
    rw [heq, hpow, Polynomial.euler_one]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; norm_num
  have hrhs : modQGenocchi (p := 3) (by decide) (1 : ℂ_[3]) 1 1 (0 + 1) / ((0 + 1 : ℕ) : ℂ_[3]) =
      algebraMap ℚ ℂ_[3] 1 := by
    simp only [zero_add, Nat.cast_one, div_one, modQGenocchi_one_eq_genocchiNumber,
      genocchiNumber_one]
  rw [hlhs, hrhs]
  intro h
  have hinj := (algebraMap ℚ ℂ_[3]).injective h
  norm_num at hinj

/-- At `q = 26 ≠ 1`, `α = 1`, `β = 1`, `x = 5⁻¹` in `ℂ_[5]`, replacing `g_{n+2,q}^{(α,β)}` by
`g_{n+1,q}^{(α,β)}` in the Stirling-type series for `G_{5,26}^{(1,1)}(5⁻¹)` produces an error of
5-adic norm `1 / 5`. -/
theorem thm2_counterexample :
    modQLogGamma (p := 5) (by decide) (26 : ℂ_[5]) 1 1 ((5 : ℂ_[5])⁻¹) ≠
      (qBracket (qPow (26 : ℂ_[5]) 1) (2 : ℂ_[5]) / 2 *
          qBracket (qPow (26 : ℂ_[5]) 1) ((5 : ℂ_[5])⁻¹) +
          qPow (26 : ℂ_[5]) (1 * (5 : ℂ_[5])⁻¹) *
            (modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) 1 1 2 / 2)) *
          iwasawaLog (qBracket (qPow (26 : ℂ_[5]) 1) ((5 : ℂ_[5])⁻¹)) +
        (∑' n : ℕ, (-qPow (26 : ℂ_[5]) (1 * (5 : ℂ_[5])⁻¹)) ^ (n + 2) /
          (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[5]) *
          (modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) 1 1 (n + 2) /
            qBracket (qPow (26 : ℂ_[5]) 1) ((5 : ℂ_[5])⁻¹) ^ (n + 1))) -
        qBracket (qPow (26 : ℂ_[5]) 1) ((5 : ℂ_[5])⁻¹) *
          (qBracket (qPow (26 : ℂ_[5]) 1) (2 : ℂ_[5]) / 2) := by
  have hq := norm_26_sub_one_lt_expRadius_five
  have h1 := norm_one_mul_26_sub_one_lt
  have hx := norm_inv_five_mul_26_sub_one_lt
  rw [modQLogGamma_eq_tsum_modQGenocchi (p := 5) (by decide) hq h1 h1 hx one_lt_norm_inv_five]
  have hA_norm : ‖qBracket (qPow (26 : ℂ_[5]) 1) ((5 : ℂ_[5])⁻¹)‖ = 5 := by
    rw [qPow_one_right hq, norm_qBracket_eq hq (by simpa only [norm_one, one_mul] using hx),
      norm_inv_five]
  have hc_norm : ‖-qPow (26 : ℂ_[5]) (1 * (5 : ℂ_[5])⁻¹)‖ = 1 := by
    rw [norm_neg]; exact norm_qPow_eq_one hq (by simpa only [one_mul, norm_one, one_mul] using hx)
  have hg_le : ∀ m : ℕ, ‖modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) 1 1 (m + 1)‖ ≤ 1 :=
    fun m ↦ by
      have hdiv := norm_modQGenocchi_div_le_one (p := 5) (by decide) hq h1 h1 m
      have hm : ((m + 1 : ℕ) : ℂ_[5]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hrew := (div_mul_cancel₀
        (modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) 1 1 (m + 1)) hm).symm
      rw [hrew, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one ℂ_[5] (m + 1))).trans hdiv
  have h3_lt := norm_modQGenocchi_26_sub_one_lt 2
  have h2_lt := norm_modQGenocchi_26_sub_one_lt 1
  simp only [Nat.reduceAdd, genocchiNumber_three, map_zero, sub_zero, genocchiNumber_two, map_neg,
    map_one] at h3_lt h2_lt
  have hdiff_norm : ‖modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) 1 1 3 -
      modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) 1 1 2‖ = 1 := by
    have hsub1 : ‖(modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) 1 1 3 -
        modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) 1 1 2) - 1‖ < 1 := by
      rw [show modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) 1 1 3 -
          modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) 1 1 2 - 1 =
          modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) 1 1 3 +
            (-(modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) 1 1 2 - (-1))) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · exact h3_lt.trans (by norm_num)
      · rw [norm_neg]; exact h2_lt.trans (by norm_num)
    exact PadicInt.norm_eq_one_of_norm_sub_one_lt_one hsub1
  intro heq
  exact tsum_five_cube_ne_of_zero_norm hc_norm hA_norm
    (fun n ↦ hg_le (n + 2)) (fun n ↦ hg_le (n + 1)) hdiff_norm (by linear_combination heq)

/-- Existence of an element `x ∈ ℂ_[3] \ ℤ_[3]` satisfying `x ^ 2 = 2` and `‖x‖ = 1`. -/
theorem exists_sqrt_two_padicComplex_three_not_mem_padicInt :
    ∃ x : ℂ_[3], x ^ 2 = 2 ∧ ‖x‖ = 1 ∧
      x ∉ Set.range (fun ξ : ℤ_[3] ↦ algebraMap ℚ_[3] ℂ_[3] (ξ : ℚ_[3])) := by
  let P : Polynomial (PadicAlgCl 3) := Polynomial.X ^ 2 - Polynomial.C (2 : PadicAlgCl 3)
  have hdeg : P.degree ≠ 0 := by
    have hnd : P.natDegree = 2 := by
      simp only [P]
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hnd; simp at hnd), hnd]
    decide
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root P hdeg
  have hy2 : y ^ 2 = 2 := by
    simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hy
    exact sub_eq_zero.mp hy
  refine ⟨(y : ℂ_[3]), ?_, ?_, ?_⟩
  · have hcoe : ((y : ℂ_[3]) ^ 2) = ((y ^ 2 : PadicAlgCl 3) : ℂ_[3]) := by
      simp only [PadicComplex.coe_eq, map_pow]
    rw [hcoe, hy2]
    simp only [PadicComplex.coe_eq, map_ofNat]
  · have hsq : ‖(y : ℂ_[3])‖ ^ 2 = 1 := by
      rw [← norm_pow]
      have hcoe : ((y : ℂ_[3]) ^ 2) = (2 : ℂ_[3]) := by
        have : ((y : ℂ_[3]) ^ 2) = ((y ^ 2 : PadicAlgCl 3) : ℂ_[3]) := by
          simp only [PadicComplex.coe_eq, map_pow]
        rw [this, hy2]; simp only [PadicComplex.coe_eq, map_ofNat]
      rw [hcoe, PadicInt.norm_two_eq_one_of_ne_two (p := 3) (by decide)]
    have hnn : 0 ≤ ‖(y : ℂ_[3])‖ := norm_nonneg _
    nlinarith
  · rintro ⟨ξ, hξ⟩
    dsimp only at hξ
    have hsq : algebraMap ℚ_[3] ℂ_[3] ((ξ ^ 2 : ℤ_[3]) : ℚ_[3]) =
        algebraMap ℚ_[3] ℂ_[3] ((2 : ℤ_[3]) : ℚ_[3]) := by
      rw [PadicInt.coe_pow, map_pow, hξ]
      have : ((y : ℂ_[3]) ^ 2) = ((y ^ 2 : PadicAlgCl 3) : ℂ_[3]) := by
        simp only [PadicComplex.coe_eq, map_pow]
      rw [this, hy2]
      simp only [PadicComplex.coe_eq, map_ofNat]
      have h2 : (((2 : ℤ_[3]) : ℚ_[3])) = (2 : ℚ_[3]) := by
        rw [← one_add_one_eq_two, PadicInt.coe_add, PadicInt.coe_one, one_add_one_eq_two]
      rw [h2, map_ofNat]
    have hξ2 : ξ ^ 2 = (2 : ℤ_[3]) :=
      PadicInt.coe_inj.mp ((algebraMap ℚ_[3] ℂ_[3]).injective hsq)
    have hmod := congrArg PadicInt.toZMod hξ2
    rw [map_pow, map_ofNat] at hmod
    revert hmod
    generalize PadicInt.toZMod ξ = a
    fin_cases a <;> decide

/-- For every `m : ℕ`, the odd Euler polynomial value `E_{2m+1}(0)` is a 3-adic unit:
`‖algebraMap ℚ ℂ_[3] ((Polynomial.euler (2 * m + 1)).eval 0)‖ = 1`. -/
theorem norm_eulerZero_odd_padicComplex_three (m : ℕ) :
    ‖algebraMap ℚ ℂ_[3] ((Polynomial.euler (2 * m + 1)).eval 0)‖ = 1 := by
  have hflt : ∀ ξ : ℤ_[3], ‖ξ ^ 3 - ξ‖ ≤ (3 : ℝ)⁻¹ := fun ξ ↦ by
    have hmod : PadicInt.toZMod (ξ ^ 3 - ξ) = 0 := by
      rw [map_sub, map_pow]
      generalize PadicInt.toZMod ξ = a
      fin_cases a <;> decide
    have hmem : ξ ^ 3 - ξ ∈ IsLocalRing.maximalIdeal ℤ_[3] :=
      PadicInt.ker_toZMod (p := 3) ▸ RingHom.mem_ker.mpr hmod
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨k, hk⟩
    rw [hk, norm_mul, PadicInt.norm_p (p := 3)]
    exact mul_le_of_le_one_right (by norm_num) (PadicInt.norm_le_one k)
  have hpow_le : ∀ (k : ℕ) (ξ : ℤ_[3]), ‖ξ ^ (2 * k + 1) - ξ‖ ≤ (3 : ℝ)⁻¹ := fun k ξ ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show ξ ^ (2 * (k + 1) + 1) - ξ =
          ξ ^ (2 * k) * (ξ ^ 3 - ξ) + (ξ ^ (2 * k + 1) - ξ) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one ξ))).trans (hflt ξ)
  have hdiff_le : ‖algebraMap ℚ ℂ_[3] ((Polynomial.euler (2 * m + 1)).eval 0) -
      algebraMap ℚ ℂ_[3] ((Polynomial.euler 1).eval 0)‖ ≤ (3 : ℝ)⁻¹ := by
    rw [← PadicInt.fermionicIntegral_pow (p := 3) (by decide) (K := ℂ_[3]) (2 * m + 1),
      ← PadicInt.fermionicIntegral_pow (p := 3) (by decide) (K := ℂ_[3]) 1, ← map_sub]
    refine (PadicInt.norm_fermionicIntegral_le (p := 3) (by decide) (K := ℂ_[3]) _).trans ?_
    rw [ContinuousMap.norm_le _ (by norm_num)]
    intro ξ
    change ‖(algebraMap ℚ_[3] ℂ_[3] (ξ : ℚ_[3])) ^ (2 * m + 1) -
        (algebraMap ℚ_[3] ℂ_[3] (ξ : ℚ_[3])) ^ 1‖ ≤ (3 : ℝ)⁻¹
    rw [pow_one, ← map_pow (algebraMap ℚ_[3] ℂ_[3]), ← map_sub, ← PadicInt.coe_pow,
      ← PadicInt.coe_sub, norm_algebraMap', PadicInt.norm_coe]
    exact hpow_le m ξ
  have he1_norm : ‖algebraMap ℚ ℂ_[3] ((Polynomial.euler 1).eval 0)‖ = 1 := by
    rw [Polynomial.euler_one]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, map_neg,
      map_div₀, map_one, map_ofNat, norm_neg, norm_div, norm_one,
      PadicInt.norm_two_eq_one_of_ne_two (p := 3) (by decide), div_one]
  rw [show algebraMap ℚ ℂ_[3] ((Polynomial.euler (2 * m + 1)).eval 0) =
      algebraMap ℚ ℂ_[3] ((Polynomial.euler 1).eval 0) +
        (algebraMap ℚ ℂ_[3] ((Polynomial.euler (2 * m + 1)).eval 0) -
          algebraMap ℚ ℂ_[3] ((Polynomial.euler 1).eval 0)) by ring,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [he1_norm]; exact (hdiff_le.trans_lt (by norm_num)).ne'),
    he1_norm, max_eq_left (hdiff_le.trans (by norm_num))]

/-- For any `x ∈ ℂ_[3]` with `‖x‖ = 1`, the power series
`∑_{n=1}^∞ (-1)^{n+1} / (n (n + 1)) * (1^{n+1} / x^n)` is not summable. -/
theorem domain_not_summable_eq1_17 {x : ℂ_[3]} (hx : ‖x‖ = 1) :
    ¬ Summable (fun n : ℕ ↦ (-1 : ℂ_[3]) ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[3]) *
      ((1 : ℂ_[3]) ^ (n + 2) / x ^ (n + 1))) := by
  intro hs
  have ht := hs.tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) 1 one_pos
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_div, norm_div,
    norm_pow, norm_neg, norm_one, one_pow, one_pow, norm_pow, hx, one_pow, div_one, norm_one,
    mul_one, one_div] at hlt
  have hge : 1 ≤ ‖(((N + 1) * (N + 2) : ℕ) : ℂ_[3])‖⁻¹ := by
    rw [one_le_inv₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr
      (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))))]
    exact IsUltrametricDist.norm_natCast_le_one ℂ_[3] _
  linarith

/-- For any `x ∈ ℂ_[3]` with `‖x‖ = 1` (in particular `√2 ∈ ℂ_[3] \ ℤ_[3]`), the Genocchi series
`∑_{n=1}^∞ (-1)^{n+1} / (n (n + 1) (n + 2)) * (G_k / x^n)` diverges for both `k = n + 2` and
`k = n + 1`. -/
theorem domain_not_summable_cor1 {x : ℂ_[3]} (hx : ‖x‖ = 1) :
    ¬ Summable (fun n : ℕ ↦ (-1 : ℂ_[3]) ^ (n + 2) /
        (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[3]) *
        (algebraMap ℚ ℂ_[3] (genocchiNumber (n + 3)) / x ^ (n + 1))) ∧
    ¬ Summable (fun n : ℕ ↦ (-1 : ℂ_[3]) ^ (n + 2) /
        (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[3]) *
        (algebraMap ℚ ℂ_[3] (genocchiNumber (n + 2)) / x ^ (n + 1))) := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  constructor
  · intro hs
    have ht := hs.tendsto_atTop_zero.norm
    rw [norm_zero] at ht
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) 1 one_pos
    have hlt := hN (2 * N + 1) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    have hrew : (-1 : ℂ_[3]) ^ (2 * N + 1 + 2) /
          (((2 * N + 1 + 1) * (2 * N + 1 + 2) * (2 * N + 1 + 3) : ℕ) : ℂ_[3]) *
          (algebraMap ℚ ℂ_[3] (genocchiNumber (2 * N + 1 + 3)) / x ^ (2 * N + 1 + 1)) =
        (-1 : ℂ_[3]) ^ (2 * N + 3) *
          algebraMap ℚ ℂ_[3] ((Polynomial.euler (2 * (N + 1) + 1)).eval 0) /
          ((((2 * N + 2) * (2 * N + 3) : ℕ) : ℂ_[3]) * x ^ (2 * N + 2)) := by
      have h1 : 2 * (N + 1) + 1 + 1 = 2 * N + 1 + 3 := by omega
      have hg := congrArg (algebraMap ℚ ℂ_[3]) (eulerZero_eq_genocchiNumber_div (2 * (N + 1) + 1))
      rw [map_div₀, map_natCast, h1] at hg
      have hden : ((2 * N + 4 : ℕ) : ℂ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm1 : ((2 * N + 2 : ℕ) : ℂ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm2 : ((2 * N + 3 : ℕ) : ℂ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hg]
      have hxp : x ^ (2 * N + 1 + 1) ≠ 0 := pow_ne_zero _ hx0
      rw [show (2 * N + 1 + 1 : ℕ) = 2 * N + 2 by omega,
        show (2 * N + 1 + 2 : ℕ) = 2 * N + 3 by omega,
        show (2 * N + 1 + 3 : ℕ) = 2 * N + 4 by omega,
        show (2 * (N + 1) + 1 + 1 : ℕ) = 2 * N + 4 by omega] at *
      push_cast; field_simp [hden, hm1, hm2, hxp]
    rw [hrew, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_eulerZero_odd_padicComplex_three (N + 1), norm_mul, norm_pow, hx, one_pow, mul_one,
      one_div] at hlt
    have hge : 1 ≤ ‖(((2 * N + 2) * (2 * N + 3) : ℕ) : ℂ_[3])‖⁻¹ := by
      rw [one_le_inv₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr
        (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))))]
      exact IsUltrametricDist.norm_natCast_le_one ℂ_[3] _
    linarith
  · intro hs
    have ht := hs.tendsto_atTop_zero.norm
    rw [norm_zero] at ht
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) 1 one_pos
    have hlt := hN (2 * N) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    have hrew : (-1 : ℂ_[3]) ^ (2 * N + 2) /
          (((2 * N + 1) * (2 * N + 2) * (2 * N + 3) : ℕ) : ℂ_[3]) *
          (algebraMap ℚ ℂ_[3] (genocchiNumber (2 * N + 2)) / x ^ (2 * N + 1)) =
        (-1 : ℂ_[3]) ^ (2 * N + 2) *
          algebraMap ℚ ℂ_[3] ((Polynomial.euler (2 * N + 1)).eval 0) /
          ((((2 * N + 1) * (2 * N + 3) : ℕ) : ℂ_[3]) * x ^ (2 * N + 1)) := by
      have hg := congrArg (algebraMap ℚ ℂ_[3]) (eulerZero_eq_genocchiNumber_div (2 * N + 1))
      rw [map_div₀, map_natCast] at hg
      have hden : ((2 * N + 2 : ℕ) : ℂ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm1 : ((2 * N + 1 : ℕ) : ℂ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm3 : ((2 * N + 3 : ℕ) : ℂ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hxp : x ^ (2 * N + 1) ≠ 0 := pow_ne_zero _ hx0
      rw [hg, show (2 * N + 1 + 1 : ℕ) = 2 * N + 2 by omega]
      push_cast; field_simp [hden, hm1, hm3, hxp]
    rw [hrew, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_eulerZero_odd_padicComplex_three N, norm_mul, norm_pow, hx, one_pow, mul_one,
      one_div] at hlt
    have hge : 1 ≤ ‖(((2 * N + 1) * (2 * N + 3) : ℕ) : ℂ_[3])‖⁻¹ := by
      rw [one_le_inv₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr
        (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))))]
      exact IsUltrametricDist.norm_natCast_le_one ℂ_[3] _
    linarith

/-- For any `x ∈ ℂ_[3]` with `‖x‖ = 1` (in particular `√2 ∈ ℂ_[3] \ ℤ_[3]`), the Euler series
`∑_{n=1}^∞ (-1)^{n+1} / (n (n + 1)) * (E_k(0) / x^n)` diverges for both `k = n + 1` and
`k = n`. -/
theorem domain_not_summable_cor2 {x : ℂ_[3]} (hx : ‖x‖ = 1) :
    ¬ Summable (fun n : ℕ ↦ (-1 : ℂ_[3]) ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[3]) *
        (algebraMap ℚ ℂ_[3] ((Polynomial.euler (n + 2)).eval 0) / x ^ (n + 1))) ∧
    ¬ Summable (fun n : ℕ ↦ (-1 : ℂ_[3]) ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[3]) *
        (algebraMap ℚ ℂ_[3] ((Polynomial.euler (n + 1)).eval 0) / x ^ (n + 1))) := by
  constructor
  · intro hs
    have ht := hs.tendsto_atTop_zero.norm
    rw [norm_zero] at ht
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) 1 one_pos
    have hlt := hN (2 * N + 1) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_div, norm_div,
      norm_pow, norm_neg, norm_one, one_pow, norm_pow, hx, one_pow, div_one, one_div,
      show (2 * N + 1 + 2 : ℕ) = 2 * (N + 1) + 1 by omega,
      norm_eulerZero_odd_padicComplex_three (N + 1), mul_one] at hlt
    have hge : 1 ≤ ‖(((2 * N + 1 + 1) * (2 * N + 1 + 2) : ℕ) : ℂ_[3])‖⁻¹ := by
      rw [one_le_inv₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr
        (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))))]
      exact IsUltrametricDist.norm_natCast_le_one ℂ_[3] _
    rw [show 2 * N + 1 + 2 = 2 * (N + 1) + 1 by omega] at hge
    linarith
  · intro hs
    have ht := hs.tendsto_atTop_zero.norm
    rw [norm_zero] at ht
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) 1 one_pos
    have hlt := hN (2 * N) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_div, norm_div,
      norm_pow, norm_neg, norm_one, one_pow, norm_pow, hx, one_pow, div_one, one_div,
      norm_eulerZero_odd_padicComplex_three N, mul_one] at hlt
    have hge : 1 ≤ ‖(((2 * N + 1) * (2 * N + 2) : ℕ) : ℂ_[3])‖⁻¹ := by
      rw [one_le_inv₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr
        (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))))]
      exact IsUltrametricDist.norm_natCast_le_one ℂ_[3] _
    linarith

/-- Sharpness of the `q`-power convergence-disc condition `‖x‖ * (‖α‖ * ‖q - 1‖) < expRadius p`:
in `ℂ_[3]` at `q = 4` (`‖q - 1‖ = 1/3 < expRadius 3`), `α = 1`, and `x = 3⁻¹` (`1 < ‖x‖ = 3`),
the defining exponential series `∑_{k=0}^∞ (k!)⁻¹ (x log(q))^k` of `qPow 4 (3⁻¹)` diverges
because `‖x * logOneAdd (4 - 1)‖ = 1 ≮ expRadius 3`. -/
theorem domain_not_summable_qPow_exp :
    ‖(4 : ℂ_[3]) - 1‖ < Padic.expRadius 3 ∧
      1 < ‖((3 : ℂ_[3])⁻¹)‖ ∧
      ¬ Summable (fun k : ℕ ↦ (k ! : ℂ_[3])⁻¹ *
        (((3 : ℂ_[3])⁻¹) * logOneAdd ((4 : ℂ_[3]) - 1)) ^ k) := by
  have h3_norm : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
    simpa only [Nat.cast_ofNat] using PadicComplex.norm_p 3
  have hq : ‖(4 : ℂ_[3]) - 1‖ < Padic.expRadius 3 := by
    rw [show (4 : ℂ_[3]) - 1 = 3 by norm_num, h3_norm]
    exact Padic.inv_lt_expRadius (p := 3) (by decide)
  have hx : 1 < ‖((3 : ℂ_[3])⁻¹)‖ := by rw [norm_inv, h3_norm]; norm_num
  refine ⟨hq, hx, fun hs ↦ ?_⟩
  have hz_norm : ‖((3 : ℂ_[3])⁻¹) * logOneAdd ((4 : ℂ_[3]) - 1)‖ = 1 := by
    rw [norm_mul, norm_inv, norm_logOneAdd_eq hq,
      show (4 : ℂ_[3]) - 1 = 3 by norm_num, h3_norm]
    norm_num
  have ht := hs.tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) 1 one_pos
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow, hz_norm,
    one_pow, mul_one, norm_inv] at hlt
  have hge : 1 ≤ ‖(N ! : ℂ_[3])‖⁻¹ := by
    rw [one_le_inv₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)))]
    exact IsUltrametricDist.norm_natCast_le_one ℂ_[3] (N !)
  linarith

/-- In `ℂ_[3]`, the series `∑_{n=1}^∞ (-1)^{n+1} / (n (n + 1) (n + 2)) * (G_{n+1} / x)` with linear
denominator `x` (instead of `x^n`) fails to be summable for every `x ≠ 0` (even when `1 < ‖x‖`). -/
theorem cor1_printed_not_summable {x : ℂ_[3]} (hx : x ≠ 0) :
    ¬ Summable (fun n : ℕ ↦ (-1 : ℂ_[3]) ^ (n + 2) /
      (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[3]) *
      (algebraMap ℚ ℂ_[3] (genocchiNumber (n + 2)) / x)) := by
  intro hs
  have ht := hs.tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  have hxpos : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) ‖x‖⁻¹ hxpos
  have hlt := hN (2 * N) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
  have hrew : (-1 : ℂ_[3]) ^ (2 * N + 2) /
        (((2 * N + 1) * (2 * N + 2) * (2 * N + 3) : ℕ) : ℂ_[3]) *
        (algebraMap ℚ ℂ_[3] (genocchiNumber (2 * N + 2)) / x) =
      (-1 : ℂ_[3]) ^ (2 * N + 2) *
        algebraMap ℚ ℂ_[3] ((Polynomial.euler (2 * N + 1)).eval 0) /
        ((((2 * N + 1) * (2 * N + 3) : ℕ) : ℂ_[3]) * x) := by
    have hg := congrArg (algebraMap ℚ ℂ_[3]) (eulerZero_eq_genocchiNumber_div (2 * N + 1))
    rw [map_div₀, map_natCast] at hg
    have hden : ((2 * N + 2 : ℕ) : ℂ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1 : ((2 * N + 1 : ℕ) : ℂ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm3 : ((2 * N + 3 : ℕ) : ℂ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hg, show (2 * N + 1 + 1 : ℕ) = 2 * N + 2 by omega]
    push_cast; field_simp [hden, hm1, hm3, hx]
  rw [hrew, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_eulerZero_odd_padicComplex_three N, norm_mul, one_div, mul_inv] at hlt
  have hge : 1 ≤ ‖(((2 * N + 1) * (2 * N + 3) : ℕ) : ℂ_[3])‖⁻¹ := by
    rw [one_le_inv₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr
      (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))))]
    exact IsUltrametricDist.norm_natCast_le_one ℂ_[3] _
  have hprod : ‖x‖⁻¹ ≤ ‖(((2 * N + 1) * (2 * N + 3) : ℕ) : ℂ_[3])‖⁻¹ * ‖x‖⁻¹ :=
    le_mul_of_one_le_left hxpos.le hge
  linarith

/-- At `x = 5⁻¹ ∈ ℂ_[5]`, replacing `G_{n+2}` by `G_{n+1}` in the classical Genocchi series for
`G_{5,1}(5⁻¹)` (even with `x^n` in the denominator) produces an error of 5-adic norm `1 / 5`. -/
theorem cor1_index_counterexample :
    fermionicLogGamma (p := 5) (by decide) ((5 : ℂ_[5])⁻¹) ≠
      ((5 : ℂ_[5])⁻¹ + algebraMap ℚ ℂ_[5] (genocchiNumber 2) / 2) * iwasawaLog ((5 : ℂ_[5])⁻¹) +
        (∑' n : ℕ, (-1 : ℂ_[5]) ^ (n + 2) /
          (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[5]) *
          (algebraMap ℚ ℂ_[5] (genocchiNumber (n + 2)) / ((5 : ℂ_[5])⁻¹) ^ (n + 1))) -
        (5 : ℂ_[5])⁻¹ := by
  rw [modQLogGamma_one_eq_tsum_genocchi (p := 5) (by decide) one_lt_norm_inv_five]
  have hG_le : ∀ m : ℕ, ‖algebraMap ℚ ℂ_[5] (genocchiNumber (m + 1))‖ ≤ 1 := fun m ↦ by
    have h := norm_modQGenocchi_div_le_one (p := 5) (by decide) (q := (1 : ℂ_[5])) (α := 1) (β := 1)
      (by simp [Padic.expRadius_pos]) (by simp [Padic.expRadius_pos])
      (by simp [Padic.expRadius_pos]) m
    rw [modQGenocchi_one_eq_genocchiNumber] at h
    have hm : ((m + 1 : ℕ) : ℂ_[5]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hrew := (div_mul_cancel₀ (algebraMap ℚ ℂ_[5] (genocchiNumber (m + 1))) hm).symm
    rw [hrew, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one ℂ_[5] (m + 1))).trans h
  have h0_norm : ‖algebraMap ℚ ℂ_[5] (genocchiNumber 3) - algebraMap ℚ ℂ_[5] (genocchiNumber 2)‖ =
      1 := by
    simp only [genocchiNumber_three, genocchiNumber_two, map_zero, map_neg, map_one, zero_sub,
      neg_neg, norm_one]
  intro heq
  exact tsum_five_cube_ne_of_zero_norm (by simp : ‖(-1 : ℂ_[5])‖ = 1) norm_inv_five
    (fun n ↦ hG_le (n + 2)) (fun n ↦ hG_le (n + 1)) h0_norm (by linear_combination heq)

/-- At `q = 26 ≠ 1`, `α = 1`, `x = 5⁻¹` in `ℂ_[5]`, replacing `ξ̃_{n+1,q}^{(α)}` by
`ξ̃_{n,q}^{(α)}` in the modified `q`-Euler series for `G_{5,26}^{(1,1)}(5⁻¹)` produces an error of
5-adic norm `1 / 5`. -/
theorem thm3_counterexample :
    modQLogGamma (p := 5) (by decide) (26 : ℂ_[5]) 1 1 ((5 : ℂ_[5])⁻¹) ≠
      (qBracket (26 : ℂ_[5]) (2 : ℂ_[5]) / 2 * qBracket (qPow (26 : ℂ_[5]) 1) ((5 : ℂ_[5])⁻¹) +
          qPow (26 : ℂ_[5]) (1 * (5 : ℂ_[5])⁻¹) *
            modQEuler (p := 5) (by decide) (26 : ℂ_[5]) 1 1) *
          iwasawaLog (qBracket (qPow (26 : ℂ_[5]) 1) ((5 : ℂ_[5])⁻¹)) +
        (∑' n : ℕ, (-qPow (26 : ℂ_[5]) (1 * (5 : ℂ_[5])⁻¹)) ^ (n + 2) /
          (((n + 1) * (n + 2) : ℕ) : ℂ_[5]) *
          (modQEuler (p := 5) (by decide) (26 : ℂ_[5]) 1 (n + 1) /
            qBracket (qPow (26 : ℂ_[5]) 1) ((5 : ℂ_[5])⁻¹) ^ (n + 1))) -
        qBracket (26 : ℂ_[5]) (2 : ℂ_[5]) / 2 *
          qBracket (qPow (26 : ℂ_[5]) 1) ((5 : ℂ_[5])⁻¹) := by
  have hq := norm_26_sub_one_lt_expRadius_five
  have h1 := norm_one_mul_26_sub_one_lt
  have hx := norm_inv_five_mul_26_sub_one_lt
  rw [modQLogGamma_one_beta_eq_tsum_modQEuler (p := 5) (by decide) hq h1 hx one_lt_norm_inv_five]
  have hA_norm : ‖qBracket (qPow (26 : ℂ_[5]) 1) ((5 : ℂ_[5])⁻¹)‖ = 5 := by
    rw [qPow_one_right hq, norm_qBracket_eq hq (by simpa only [norm_one, one_mul] using hx),
      norm_inv_five]
  have hc_norm : ‖-qPow (26 : ℂ_[5]) (1 * (5 : ℂ_[5])⁻¹)‖ = 1 := by
    rw [norm_neg]; exact norm_qPow_eq_one hq (by simpa only [one_mul, norm_one, one_mul] using hx)
  have he2_lt : ‖modQEuler (p := 5) (by decide) (26 : ℂ_[5]) 1 2‖ < (5 : ℝ)⁻¹ := by
    rw [modQEuler_eq_modQGenocchi_div (p := 5) (by decide) hq h1 2, norm_div,
      norm_natCast_eq_one_of_not_dvd (p := 5) (by decide), div_one]
    have hlt := norm_modQGenocchi_26_sub_one_lt 2
    simpa only [Nat.reduceAdd, genocchiNumber_three, map_zero, sub_zero] using hlt
  have he1_lt : ‖modQEuler (p := 5) (by decide) (26 : ℂ_[5]) 1 1 - (-1 / 2 : ℂ_[5])‖ <
      (5 : ℝ)⁻¹ := by
    rw [modQEuler_eq_modQGenocchi_div (p := 5) (by decide) hq h1 1,
      show modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) 1 1 2 / ((2 : ℕ) : ℂ_[5]) -
          (-1 / 2 : ℂ_[5]) =
        (modQGenocchi (p := 5) (by decide) (26 : ℂ_[5]) 1 1 2 - (-1 : ℂ_[5])) / 2 by
          push_cast; ring,
      norm_div, PadicInt.norm_two_eq_one_of_ne_two (p := 5) (by decide), div_one]
    have hlt := norm_modQGenocchi_26_sub_one_lt 1
    simpa only [Nat.reduceAdd, genocchiNumber_two, map_neg, map_one] using hlt
  have hdiff_norm : ‖modQEuler (p := 5) (by decide) (26 : ℂ_[5]) 1 2 -
      modQEuler (p := 5) (by decide) (26 : ℂ_[5]) 1 1‖ = 1 := by
    have hhalf : ‖(1 / 2 : ℂ_[5])‖ = 1 := by
      rw [norm_div, norm_one, PadicInt.norm_two_eq_one_of_ne_two (p := 5) (by decide), div_one]
    have hlt : ‖(modQEuler (p := 5) (by decide) (26 : ℂ_[5]) 1 2 -
        modQEuler (p := 5) (by decide) (26 : ℂ_[5]) 1 1) - (1 / 2 : ℂ_[5])‖ < 1 := by
      rw [show modQEuler (p := 5) (by decide) (26 : ℂ_[5]) 1 2 -
          modQEuler (p := 5) (by decide) (26 : ℂ_[5]) 1 1 - (1 / 2 : ℂ_[5]) =
          modQEuler (p := 5) (by decide) (26 : ℂ_[5]) 1 2 +
            (-(modQEuler (p := 5) (by decide) (26 : ℂ_[5]) 1 1 - (-1 / 2 : ℂ_[5]))) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · exact he2_lt.trans (by norm_num)
      · rw [norm_neg]; exact he1_lt.trans (by norm_num)
    rw [show modQEuler (p := 5) (by decide) (26 : ℂ_[5]) 1 2 -
        modQEuler (p := 5) (by decide) (26 : ℂ_[5]) 1 1 =
        (1 / 2 : ℂ_[5]) + ((modQEuler (p := 5) (by decide) (26 : ℂ_[5]) 1 2 -
          modQEuler (p := 5) (by decide) (26 : ℂ_[5]) 1 1) - (1 / 2 : ℂ_[5])) by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hhalf]; exact hlt.ne'),
      hhalf, max_eq_left hlt.le]
  intro heq
  exact tsum_five_quad_ne_of_zero_norm hc_norm hA_norm
    (fun n ↦ norm_modQEuler_le_one (p := 5) (by decide) hq h1 (n + 2))
    (fun n ↦ norm_modQEuler_le_one (p := 5) (by decide) hq h1 (n + 1))
    hdiff_norm (by linear_combination heq)

/-- At `x = 5⁻¹` in `ℂ_[5]`, replacing `E_{n+1}(0)` by `E_n(0)` in the classical Euler series for
`G_{5,1}(5⁻¹)` produces an error of 5-adic norm `1 / 5`. -/
theorem cor2_counterexample :
    fermionicLogGamma (p := 5) (by decide) ((5 : ℂ_[5])⁻¹) ≠
      ((5 : ℂ_[5])⁻¹ + algebraMap ℚ ℂ_[5] ((Polynomial.euler 1).eval 0)) *
          iwasawaLog ((5 : ℂ_[5])⁻¹) +
        (∑' n : ℕ, (-1 : ℂ_[5]) ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[5]) *
          (algebraMap ℚ ℂ_[5] ((Polynomial.euler (n + 1)).eval 0) / ((5 : ℂ_[5])⁻¹) ^ (n + 1))) -
        (5 : ℂ_[5])⁻¹ := by
  rw [modQLogGamma_one_eq_tsum_eulerZero (p := 5) (by decide) one_lt_norm_inv_five]
  have hE_le : ∀ m : ℕ, ‖algebraMap ℚ ℂ_[5] ((Polynomial.euler m).eval 0)‖ ≤ 1 := fun m ↦ by
    have h := norm_modQEuler_le_one (p := 5) (by decide) (q := (1 : ℂ_[5])) (α := 1)
      (by simp [Padic.expRadius_pos]) (by simp [Padic.expRadius_pos]) m
    simpa only [modQEuler_one_eq_eulerZero] using h
  have h0_norm : ‖algebraMap ℚ ℂ_[5] ((Polynomial.euler 2).eval 0) -
      algebraMap ℚ ℂ_[5] ((Polynomial.euler 1).eval 0)‖ = 1 := by
    rw [Polynomial.euler_two, Polynomial.euler_one]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      zero_pow (by decide : 2 ≠ 0), sub_self, map_zero, zero_sub, map_neg, neg_neg, map_div₀,
      map_one, map_ofNat, norm_div, norm_one,
      PadicInt.norm_two_eq_one_of_ne_two (p := 5) (by decide), div_one]
  intro heq
  exact tsum_five_quad_ne_of_zero_norm (by simp : ‖(-1 : ℂ_[5])‖ = 1) norm_inv_five
    (fun n ↦ hE_le (n + 2)) (fun n ↦ hE_le (n + 1)) h0_norm (by linear_combination heq)

end DiscrepancyCounterexamples

end Papers.arxiv_1201_1309

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Crowley, "Two New Zeta Constants:
   Fractal String, Continued Fraction, and Hypergeometric Aspects of the Riemann Zeta Function",
   arXiv:1207.1126v1, https://arxiv.org/abs/1207.1126v1. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1207_1126.HypergeometricFoundations
public import Papers.arxiv_1207_1126.PrimeFunctions

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues

/-!
# Higher Zeta Continuations (`ζ^F(2) → ζ^F(3) → ζ^F(4)`)

This module formalizes Sections 3.2.2 and 3.2.3 of Stephen Crowley's preprint *Two New Zeta
Constants: Fractal String, Continued Fraction, and Hypergeometric Aspects of the Riemann Zeta
Function* (`arXiv:1207.1126v1`):

1. **Continuation `ζ^F(2) → ζ^F(3)`**:
   the hypergeometric summand `r3Term m = ₃F₂(1, 1, 1; 2, m + 3; 1) / ((m + 1)(m + 2))`, its
   identifications with `Real.polygamma 1 (m + 2) / (m + 1)`, `(π² / 6) / (m + 1) + q3Rat m`,
   `hurwitzZetaReal 2 (m + 2) / (m + 1)`, the repaired partial-sum and tail-sum formulas, the
   shifted `₃F₂(1, m + 2, m + 2; m + 3, m + 3; 1)` representation, the counterexample
   `r3Term_eq1495_literal_ne` to the unnormalized/index-shifted literal equation, and the sum
   evaluations `hasSum_r3Term` and `hasSum_polygamma_one_div` to `(riemannZeta 3).re`.
2. **Continuation `ζ^F(3) → ζ^F(4)` and `ζ(4)` polygamma series**:
   the hypergeometric `₄F₃` series evaluation `hasSum_zetaFFour`, and the trigamma/tetragamma
   series evaluations `hasSum_zeta_four_polygamma` and `hasSum_zeta_four_polygamma_nested` to
   `π⁴ / 90`.

## Main declarations

- `Papers.arxiv_1207_1126.r3Term`, `Papers.arxiv_1207_1126.r3Term_def`
- `Papers.arxiv_1207_1126.r3Term_eq_polygamma_one_div`,
  `Papers.arxiv_1207_1126.q3Rat_cast_eq_polygamma_sub_pi_sq_div`,
  `Papers.arxiv_1207_1126.r3Term_eq_pi_sq_div_six_add_q3Rat`,
  `Papers.arxiv_1207_1126.r3Term_eq_hurwitzZetaReal_div`,
  `Papers.arxiv_1207_1126.r3Term_eq_pi_sq_div_six_sub_sum_div`,
  `Papers.arxiv_1207_1126.r3Term_eq_tsum_div`,
  `Papers.arxiv_1207_1126.r3Term_eq_generalized_shifted`,
  `Papers.arxiv_1207_1126.r3Term_eq1495_literal_ne`,
  `Papers.arxiv_1207_1126.r3Term_tsum_literal_ne`, `Papers.arxiv_1207_1126.hasSum_r3Term`,
  `Papers.arxiv_1207_1126.hasSum_polygamma_one_div`
- `Papers.arxiv_1207_1126.hasSum_zetaFFour`,
  `Papers.arxiv_1207_1126.hasSum_zeta_four_polygamma`,
  `Papers.arxiv_1207_1126.hasSum_zeta_four_polygamma_nested`

## Source correspondence

- `TwoNewZetaConstants.tex`:
  - Section 3.2.2, Eqs (103)–(110): `r3Term`, `r3Term_def`,
    `r3Term_eq_polygamma_one_div`, `q3Rat_cast_eq_polygamma_sub_pi_sq_div`,
    `r3Term_eq_pi_sq_div_six_add_q3Rat`, `r3Term_eq_hurwitzZetaReal_div`,
    `r3Term_eq_pi_sq_div_six_sub_sum_div`, `r3Term_eq_tsum_div`, `r3Term_eq_generalized_shifted`,
    `r3Term_eq1495_literal_ne`, `r3Term_tsum_literal_ne`, `hasSum_r3Term`,
    `hasSum_polygamma_one_div`.
  - Section 3.2.3 ($\zeta^F(3) \to \zeta^F(4)$ and polygamma $\zeta(4)$ series):
    `hasSum_zetaFFour`, `hasSum_zeta_four_polygamma`, `hasSum_zeta_four_polygamma_nested`.

## Formalization notes

- In Section 3.2.2 (Eq (109)), the preprint writes
  `r_3(m) = π² / 6 - ∑_{k=1}^{m-1} 1 / k²` (missing the divisor `m + 1` and stopping at `m - 1`
  rather than `m + 1`) and `(∑_{k=1}^∞ 1 / (k + m - 1)²) / (m + 1)` (shifted index `k + m - 1`
  instead of `k + m + 1`); we formalize the repaired identities
  `r3Term_eq_pi_sq_div_six_sub_sum_div` and `r3Term_eq_tsum_div`, together with the
  counterexamples `r3Term_eq1495_literal_ne` and `r3Term_tsum_literal_ne` at `m = 1`.
-/

@[expose] public section

namespace Papers.arxiv_1207_1126

open Finset Filter Polynomial
open scoped Nat Real Topology

/-! ### 1. Pochhammer, Telescoping, and Double-Sum Helpers -/
section Helpers

private lemma ascPochhammer_eval_one_real (k : ℕ) :
    (ascPochhammer ℝ k).eval (1 : ℝ) = (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma ascPochhammer_eval_two_real (k : ℕ) :
    (ascPochhammer ℝ k).eval (2 : ℝ) = ((k + 1)! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]
    push_cast
    ring

private lemma ascPochhammer_eval_add_three_mul (m k : ℕ) :
    (ascPochhammer ℝ k).eval ((m : ℝ) + 3) * ((m + 2)! : ℝ) = ((m + k + 2)! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : m + (k + 1) + 2 = (m + k + 2) + 1 := by omega
    rw [ascPochhammer_succ_eval, mul_right_comm, ih]
    conv_rhs => rw [hadd, Nat.factorial_succ]
    push_cast
    ring

private lemma ascPochhammer_eval_add_two_div_add_three (m k : ℕ) :
    (ascPochhammer ℝ k).eval ((m : ℝ) + 2) / (ascPochhammer ℝ k).eval ((m : ℝ) + 3) =
      ((m : ℝ) + 2) / ((m : ℝ) + 2 + k) := by
  have hden : (ascPochhammer ℝ k).eval ((m : ℝ) + 3) ≠ 0 :=
    (ascPochhammer_pos k ((m : ℝ) + 3) (by positivity)).ne'
  have h1 : (ascPochhammer ℝ (k + 1)).eval ((m : ℝ) + 2) =
      (ascPochhammer ℝ k).eval ((m : ℝ) + 2) * ((m : ℝ) + 2 + k) :=
    ascPochhammer_succ_eval k ((m : ℝ) + 2)
  have h2 : (ascPochhammer ℝ (k + 1)).eval ((m : ℝ) + 2) =
      ((m : ℝ) + 2) * (ascPochhammer ℝ k).eval ((m : ℝ) + 3) := by
    rw [Hypergeometric.ascPochhammer_eval_succ_left]
    ring_nf
  rw [div_eq_div_iff hden (by positivity)]
  linear_combination h1.symm.trans h2

private lemma generalizedCoeff_r3Term_div (m k : ℕ) :
    Hypergeometric.generalizedCoeff ![(1 : ℝ), 1, 1] ![2, (m : ℝ) + 3] 1 k /
        (((m + 1 : ℝ)) * (m + 2)) =
      (k ! : ℝ) * (m ! : ℝ) / (((k + 1 : ℝ)) * ((m + k + 2)! : ℝ)) := by
  have hpoch := ascPochhammer_eval_add_three_mul m k
  have hm2 : ((m + 2)! : ℝ) = ((m + 2 : ℝ)) * ((m + 1 : ℝ)) * (m ! : ℝ) := by
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    push_cast
    ring
  have hk1 : ((k + 1)! : ℝ) = (k + 1 : ℝ) * (k ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, ascPochhammer_eval_one_real, ascPochhammer_eval_two_real]
  have hden_pos : 0 < (k ! : ℝ) * (((k + 1)! : ℝ) * (ascPochhammer ℝ k).eval ((m : ℝ) + 3)) *
      (((m + 1 : ℝ)) * (m + 2)) :=
    mul_pos (mul_pos (by positivity)
      (mul_pos (by positivity) (ascPochhammer_pos k ((m : ℝ) + 3) (by positivity))))
      (by positivity)
  rw [div_div, div_eq_div_iff hden_pos.ne' (by positivity)]
  calc
    (k ! : ℝ) * (k ! : ℝ) * (k ! : ℝ) * (((k + 1 : ℝ)) * ((m + k + 2)! : ℝ))
      = (k ! : ℝ) * (k ! : ℝ) * (k ! : ℝ) * (k + 1 : ℝ) *
          ((ascPochhammer ℝ k).eval ((m : ℝ) + 3) * ((m + 2)! : ℝ)) := by
        rw [hpoch]; ring
    _ = (k ! : ℝ) * (m ! : ℝ) *
          ((k ! : ℝ) * ((k + 1 : ℝ) * (k ! : ℝ) * (ascPochhammer ℝ k).eval ((m : ℝ) + 3)) *
            (((m + 1 : ℝ)) * (m + 2))) := by
        rw [hm2]; ring
    _ = (k ! : ℝ) * (m ! : ℝ) *
          ((k ! : ℝ) * (((k + 1)! : ℝ) * (ascPochhammer ℝ k).eval ((m : ℝ) + 3)) *
            (((m + 1 : ℝ)) * (m + 2))) := by
        rw [← hk1]

private lemma generalizedCoeff_zetaFFour_div (m k : ℕ) :
    Hypergeometric.generalizedCoeff ![(1 : ℝ), 1, 1, 1] ![2, 2, (m : ℝ) + 3] 1 k /
        (((m + 1 : ℝ)) * (m + 2)) =
      (k ! : ℝ) * (m ! : ℝ) / (((k + 1 : ℝ) ^ 2) * ((m + k + 2)! : ℝ)) := by
  have hpoch := ascPochhammer_eval_add_three_mul m k
  have hm2 : ((m + 2)! : ℝ) = ((m + 2 : ℝ)) * ((m + 1 : ℝ)) * (m ! : ℝ) := by
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    push_cast
    ring
  have hk1 : ((k + 1)! : ℝ) = (k + 1 : ℝ) * (k ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, ascPochhammer_eval_one_real,
    ascPochhammer_eval_two_real]
  have hden_pos : 0 < (k ! : ℝ) * (((k + 1)! : ℝ) * ((k + 1)! : ℝ) *
      (ascPochhammer ℝ k).eval ((m : ℝ) + 3)) * (((m + 1 : ℝ)) * (m + 2)) :=
    mul_pos (mul_pos (by positivity)
      (mul_pos (mul_pos (by positivity) (by positivity))
        (ascPochhammer_pos k ((m : ℝ) + 3) (by positivity))))
      (by positivity)
  rw [div_div, div_eq_div_iff hden_pos.ne' (by positivity)]
  calc
    (k ! : ℝ) * (k ! : ℝ) * (k ! : ℝ) * (k ! : ℝ) * ((k + 1 : ℝ) ^ 2 * ((m + k + 2)! : ℝ))
      = (k ! : ℝ) * (k ! : ℝ) * (k ! : ℝ) * (k ! : ℝ) * (k + 1 : ℝ) ^ 2 *
          ((ascPochhammer ℝ k).eval ((m : ℝ) + 3) * ((m + 2)! : ℝ)) := by
        rw [hpoch]; ring
    _ = (k ! : ℝ) * (m ! : ℝ) *
          ((k ! : ℝ) * (((k + 1 : ℝ) * (k ! : ℝ)) * ((k + 1 : ℝ) * (k ! : ℝ)) *
            (ascPochhammer ℝ k).eval ((m : ℝ) + 3)) * (((m + 1 : ℝ)) * (m + 2))) := by
        rw [hm2]; ring
    _ = (k ! : ℝ) * (m ! : ℝ) *
          ((k ! : ℝ) * (((k + 1)! : ℝ) * ((k + 1)! : ℝ) *
            (ascPochhammer ℝ k).eval ((m : ℝ) + 3)) * (((m + 1 : ℝ)) * (m + 2))) := by
        rw [← hk1]

private lemma hasSum_telescope_of_tendsto_zero {f : ℕ → ℝ}
    (hanti : ∀ k : ℕ, f (k + 1) ≤ f k) (htend : Tendsto f atTop (𝓝 0)) :
    HasSum (fun k : ℕ ↦ f k - f (k + 1)) (f 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ sub_nonneg.mpr (hanti k))]
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, (f k - f (k + 1)) = f 0 - f N :=
    fun N ↦ Finset.sum_range_sub' f N
  simp_rw [hsum]
  simpa using tendsto_const_nhds.sub htend

private lemma hasSum_inv_mul_succ (a : ℕ) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (((k + a + 1 : ℝ)) * (k + a + 2 : ℝ)))
      (1 / ((a : ℝ) + 1)) := by
  let f : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + a + 1)
  have hanti : ∀ k : ℕ, f (k + 1) ≤ f k := fun k ↦
    one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have htend : Tendsto f atTop (𝓝 0) := by
    have ht := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop ((a : ℝ) + 1) tendsto_natCast_atTop_atTop)
    refine ht.congr fun k ↦ ?_
    dsimp [f]
    rw [one_div, add_assoc]
  have htele := hasSum_telescope_of_tendsto_zero hanti htend
  have hf0 : f 0 = 1 / ((a : ℝ) + 1) := by simp [f]
  rw [hf0] at htele
  refine htele.congr_fun fun k ↦ ?_
  dsimp [f]
  have h1 : (k : ℝ) + a + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 1 + a + 1 ≠ 0 := by positivity
  push_cast
  field_simp [h1, h2]
  ring

private lemma hasSum_zeta_two_shifted :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero] at h
  refine h.congr_fun fun k ↦ ?_
  push_cast
  rfl

private lemma hasSum_zeta_four_shifted :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 4)) (Real.pi ^ 4 / 90) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero] at h
  refine h.congr_fun fun k ↦ ?_
  push_cast
  rfl

private lemma hasSum_zeta_three_shifted :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 3)) (riemannZeta 3).re := by
  have hs : Summable fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 3) := by
    have h0 := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
  have hzeta : riemannZeta 3 = ∑' k : ℕ, (1 : ℂ) / ((k + 1 : ℂ) ^ (3 : ℂ)) :=
    zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : 1 < (3 : ℂ).re)
  have hC : riemannZeta 3 = (((∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ 3)) : ℝ) : ℂ) := by
    rw [hzeta, Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast
    rfl
  have hre : (riemannZeta 3).re = ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ 3) := by
    rw [hC, Complex.ofReal_re]
  exact hre ▸ hs.hasSum

private lemma hasSum_row_of_col_nonneg {F : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {L : ℝ}
    (hnn : ∀ m k : ℕ, 0 ≤ F m k) (hcol : ∀ k : ℕ, HasSum (fun m : ℕ ↦ F m k) (g k))
    (hsum : HasSum g L) :
    HasSum (fun m : ℕ ↦ ∑' k : ℕ, F m k) L := by
  have hProdSwap : Summable (fun p : ℕ × ℕ ↦ F p.2 p.1) :=
    (summable_prod_of_nonneg fun p ↦ hnn p.2 p.1).mpr
      ⟨fun k ↦ (hcol k).summable, hsum.summable.congr fun k ↦ (hcol k).tsum_eq.symm⟩
  have hProd : Summable (Function.uncurry F) := hProdSwap.prod_symm
  have hRow : ∀ m : ℕ, Summable (F m) := fun m ↦ hProd.prod_factor m
  have hCol : ∀ k : ℕ, Summable (fun m : ℕ ↦ F m k) := fun k ↦ (hcol k).summable
  have hComm : (∑' m : ℕ, ∑' k : ℕ, F m k) = L := by
    rw [← hProd.tsum_comm' hRow hCol]
    exact (hsum.congr_fun fun k ↦ (hcol k).tsum_eq).tsum_eq
  exact hComm ▸ hProd.prod.hasSum

private lemma hasSum_factorial_div_add_add_two (k : ℕ) :
    HasSum (fun m : ℕ ↦ (k ! : ℝ) * (m ! : ℝ) / (((m + k + 2)! : ℝ)))
      (1 / ((k + 1 : ℝ) ^ 2)) := by
  let f : ℕ → ℝ := fun m ↦ (k ! : ℝ) * (m ! : ℝ) / (((k + 1 : ℝ)) * ((m + k + 1)! : ℝ))
  have hstep : ∀ m : ℕ,
      f m - f (m + 1) = (k ! : ℝ) * (m ! : ℝ) / (((m + k + 2)! : ℝ)) := by
    intro m
    dsimp [f]
    have hfac1 : ((m + 1)! : ℝ) = (m + 1 : ℝ) * (m ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : (((m + 1 + k + 1)! : ℕ) : ℝ) = ((m + k + 2 : ℝ)) * (((m + k + 1)! : ℕ) : ℝ) := by
      rw [show m + 1 + k + 1 = (m + k + 1) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    have hfac3 : (((m + k + 2)! : ℕ) : ℝ) = ((m + k + 2 : ℝ)) * (((m + k + 1)! : ℕ) : ℝ) := by
      rw [show m + k + 2 = (m + k + 1) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    rw [hfac1, hfac2, hfac3]
    field_simp
    ring
  have hanti : ∀ m : ℕ, f (m + 1) ≤ f m := fun m ↦ by
    rw [← sub_nonneg, hstep m]
    positivity
  have hle : ∀ m : ℕ, f m ≤ ((k ! : ℝ) / (k + 1 : ℝ)) * (1 / ((m : ℝ) + 1)) := by
    intro m
    dsimp [f]
    have hfac_le : ((m + 1)! : ℝ) ≤ (((m + k + 1)! : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : m + 1 ≤ m + k + 1)
    have hfac_m1 : ((m + 1)! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hmul_le : ((m : ℝ) + 1) * (m ! : ℝ) ≤ (((m + k + 1)! : ℕ) : ℝ) := by
      linarith
    have h1 : (m ! : ℝ) / (((m + k + 1)! : ℕ) : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hkf_nn : 0 ≤ (k ! : ℝ) / (k + 1 : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (by positivity)
    calc (k ! : ℝ) * (m ! : ℝ) / (((k + 1 : ℝ)) * (((m + k + 1)! : ℕ) : ℝ))
        = ((k ! : ℝ) / (k + 1 : ℝ)) * ((m ! : ℝ) / (((m + k + 1)! : ℕ) : ℝ)) := by
          field_simp
      _ ≤ ((k ! : ℝ) / (k + 1 : ℝ)) * (1 / ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h1 hkf_nn
  have ht0 : Tendsto (fun m : ℕ ↦ ((k ! : ℝ) / (k + 1 : ℝ)) * (1 / ((m : ℝ) + 1)))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa only [mul_zero] using hinv.const_mul ((k ! : ℝ) / (k + 1 : ℝ))
  have htend : Tendsto f atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ by dsimp [f]; positivity) hle ht0
  have htele := hasSum_telescope_of_tendsto_zero hanti htend
  have hf0 : f 0 = 1 / ((k + 1 : ℝ) ^ 2) := by
    dsimp [f]
    have hk1 : ((k + 1)! : ℝ) = (k + 1 : ℝ) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [zero_add, hk1]
    simp only [Nat.cast_one]
    field_simp
  rw [hf0] at htele
  exact htele.congr_fun fun m ↦ (hstep m).symm

private lemma hasSum_mul_r3Term (m : ℕ) :
    HasSum (fun k : ℕ ↦ (k ! : ℝ) * ((m + 1)! : ℝ) / (((k + 1 : ℝ)) * ((m + k + 2)! : ℝ)))
      (Real.polygamma 1 (m + 2 : ℝ)) := by
  induction m with
  | zero =>
    have hsub := hasSum_zeta_two_shifted.sub (hasSum_inv_mul_succ 0)
    have hrhs : Real.pi ^ 2 / 6 - 1 / (((0 : ℕ) : ℝ) + 1) =
        Real.polygamma 1 ((0 : ℕ) + 2 : ℝ) := by
      have hp := polygamma_one_nat_eq_pi_sq_div_six_sub_sum (x := 2) (by omega)
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Finset.sum_range_one, Nat.cast_zero,
        zero_add, one_pow, div_one] at hp
      simp only [Nat.cast_zero, zero_add, div_one, hp]
    rw [hrhs] at hsub
    refine hsub.congr_fun fun k ↦ ?_
    have hfac2 : ((k + 2)! : ℝ) = (k + 2 : ℝ) * (k + 1 : ℝ) * (k ! : ℝ) := by
      rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]; push_cast; ring
    rw [zero_add, zero_add, Nat.factorial_one, Nat.cast_one, mul_one, hfac2]
    field_simp
    ring
  | succ m ih =>
    let b : ℕ → ℝ := fun k ↦ (k ! : ℝ) * ((m + 1)! : ℝ) / ((m + 2 : ℝ) * ((m + k + 2)! : ℝ))
    have hstep : ∀ k : ℕ,
        b k - b (k + 1) = (k ! : ℝ) * ((m + 1)! : ℝ) / (((m + k + 3)! : ℝ)) := by
      intro k
      dsimp [b]
      have hfac1 : ((k + 1)! : ℝ) = (k + 1 : ℝ) * (k ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac2 : ((m + (k + 1) + 2)! : ℝ) = (m + k + 3 : ℝ) * ((m + k + 2)! : ℝ) := by
        rw [show m + (k + 1) + 2 = (m + k + 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      have hfac3 : ((m + k + 3)! : ℝ) = (m + k + 3 : ℝ) * ((m + k + 2)! : ℝ) := by
        rw [show m + k + 3 = (m + k + 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      rw [hfac1, hfac2, hfac3]
      field_simp
      ring
    have hanti : ∀ k : ℕ, b (k + 1) ≤ b k := fun k ↦ by
      rw [← sub_nonneg, hstep k]
      positivity
    have hle : ∀ k : ℕ, b k ≤ (((m + 1)! : ℝ) / (m + 2 : ℝ)) * (1 / ((k : ℝ) + 1)) := by
      intro k
      dsimp [b]
      have hfac_le : ((k + 1)! : ℝ) ≤ ((m + k + 2)! : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega : k + 1 ≤ m + k + 2)
      have hfac_k1 : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hmul_le : ((k : ℝ) + 1) * (k ! : ℝ) ≤ ((m + k + 2)! : ℝ) := by linarith
      have h1 : (k ! : ℝ) / ((m + k + 2)! : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hmf_nn : 0 ≤ (((m + 1)! : ℝ) / (m + 2 : ℝ)) :=
        div_nonneg (Nat.cast_nonneg _) (by positivity)
      calc (k ! : ℝ) * ((m + 1)! : ℝ) / ((m + 2 : ℝ) * ((m + k + 2)! : ℝ))
          = (((m + 1)! : ℝ) / (m + 2 : ℝ)) * ((k ! : ℝ) / ((m + k + 2)! : ℝ)) := by
            field_simp
        _ ≤ (((m + 1)! : ℝ) / (m + 2 : ℝ)) * (1 / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h1 hmf_nn
    have ht0 : Tendsto (fun k : ℕ ↦ (((m + 1)! : ℝ) / (m + 2 : ℝ)) * (1 / ((k : ℝ) + 1)))
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa only [mul_zero] using hinv.const_mul (((m + 1)! : ℝ) / (m + 2 : ℝ))
    have htend : Tendsto b atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ by dsimp [b]; positivity) hle ht0
    have htele := (hasSum_telescope_of_tendsto_zero hanti htend).congr_fun
      fun k ↦ (hstep k).symm
    have hb0 : b 0 = 1 / ((m + 2 : ℝ) ^ 2) := by
      dsimp [b]
      have hm2 : ((m + 2)! : ℝ) = (m + 2 : ℝ) * ((m + 1)! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [Nat.cast_one, one_mul, hm2]
      field_simp
    rw [hb0] at htele
    have hdiff := ih.sub htele
    have hrhs : Real.polygamma 1 (m + 2 : ℝ) - 1 / ((m + 2 : ℝ) ^ 2) =
        Real.polygamma 1 ((m + 1 : ℕ) + 2 : ℝ) := by
      have hrec := Real.polygamma_add_one_of_pos (le_refl 1) (by positivity : (0 : ℝ) < (m : ℝ) + 2)
      rw [show ((m : ℝ) + 2) + 1 = ((m + 1 : ℕ) + 2 : ℝ) by push_cast; ring] at hrec
      rw [hrec]
      norm_num
      ring
    rw [hrhs] at hdiff
    refine hdiff.congr_fun fun k ↦ ?_
    have hm2 : ((m + 2)! : ℝ) = (m + 2 : ℝ) * ((m + 1)! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hmk3 : (((m + 1 + k + 2)! : ℕ) : ℝ) = (m + k + 3 : ℝ) * ((m + k + 2)! : ℝ) := by
      rw [show m + 1 + k + 2 = (m + k + 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hmk3' : ((m + k + 3)! : ℝ) = (m + k + 3 : ℝ) * ((m + k + 2)! : ℝ) := by
      rw [show m + k + 3 = (m + k + 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    rw [show m + 1 + 1 = m + 2 by omega, hm2, hmk3, hmk3']
    field_simp
    ring

end Helpers

/-! ### 2. Section 3.2.2: Continuation `ζ^F(2) → ζ^F(3)` -/
section Section322

/-- The `m`-th term `r_3(m) = ₃F₂(1, 1, 1; 2, m + 3; 1) / ((m + 1)(m + 2))` in the
hypergeometric continuation series for `ζ^F(3)`. -/
noncomputable def r3Term (m : ℕ) : ℝ :=
  Hypergeometric.generalized ![(1 : ℝ), 1, 1] ![2, (m : ℝ) + 3] 1 / (((m + 1 : ℝ)) * (m + 2))

/-- Definitional expansion of `Papers.arxiv_1207_1126.r3Term`. -/
theorem r3Term_def (m : ℕ) :
    r3Term m =
      Hypergeometric.generalized ![(1 : ℝ), 1, 1] ![2, (m : ℝ) + 3] 1 /
        (((m + 1 : ℝ)) * (m + 2)) := rfl

/-- Trigamma representation of `r3Term m`: `r_3(m) = ψ^{(1)}(m + 2) / (m + 1)`. -/
theorem r3Term_eq_polygamma_one_div (m : ℕ) :
    r3Term m = Real.polygamma 1 (m + 2 : ℝ) / (m + 1 : ℝ) := by
  have hdiv := (hasSum_mul_r3Term m).div_const (m + 1 : ℝ)
  have hterm : (fun k : ℕ ↦
      (k ! : ℝ) * ((m + 1)! : ℝ) / (((k + 1 : ℝ)) * ((m + k + 2)! : ℝ)) / (m + 1 : ℝ)) =
      fun k : ℕ ↦
        Hypergeometric.generalizedCoeff ![(1 : ℝ), 1, 1] ![2, (m : ℝ) + 3] 1 k /
          (((m + 1 : ℝ)) * (m + 2)) := by
    funext k
    rw [generalizedCoeff_r3Term_div]
    have hm1 : ((m + 1)! : ℝ) = (m + 1 : ℝ) * (m ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hm1]
    field_simp
  rw [hterm] at hdiv
  rw [r3Term_def, Hypergeometric.generalized_def, ← tsum_div_const, hdiv.tsum_eq]

/-- Trigamma representation of the rational sequence `q_3(m)`:
`(q3Rat m : ℝ) = (ψ^{(1)}(m + 2) - π² / 6) / (m + 1)`. -/
theorem q3Rat_cast_eq_polygamma_sub_pi_sq_div (m : ℕ) :
    (q3Rat m : ℝ) = (Real.polygamma 1 (m + 2 : ℝ) - Real.pi ^ 2 / 6) / (m + 1 : ℝ) := by
  have hp := polygamma_one_nat_eq_pi_sq_div_six_sub_sum (x := m + 2) (by omega)
  simp only [Nat.cast_add, Nat.cast_ofNat, show m + 2 - 1 = m + 1 by omega] at hp
  rw [hp, q3Rat_def]
  push_cast
  ring

/-- Decomposition of `r3Term m` into its `ζ(2) / (m + 1)` part and rational part `q_3(m)`:
`r_3(m) = (π² / 6) / (m + 1) + q_3(m)`. -/
theorem r3Term_eq_pi_sq_div_six_add_q3Rat (m : ℕ) :
    r3Term m = (Real.pi ^ 2 / 6) / (m + 1 : ℝ) + (q3Rat m : ℝ) := by
  rw [r3Term_eq_polygamma_one_div, q3Rat_cast_eq_polygamma_sub_pi_sq_div]
  ring

/-- Hurwitz zeta representation of `r3Term m`: `r_3(m) = ζ(2, m + 2) / (m + 1)`. -/
theorem r3Term_eq_hurwitzZetaReal_div (m : ℕ) :
    r3Term m = hurwitzZetaReal 2 (m + 2 : ℝ) / (m + 1 : ℝ) := by
  have hpoly := polygamma_eq_mul_hurwitzZetaReal (n := 1) (le_refl 1)
    (by positivity : (0 : ℝ) < (m : ℝ) + 2)
  norm_num at hpoly
  rw [r3Term_eq_polygamma_one_div, hpoly]

/-- Repaired finite-sum formula for `r3Term m`:
`r_3(m) = (π² / 6 - ∑ k ∈ range (m + 1), 1 / (k + 1)²) / (m + 1)`. -/
theorem r3Term_eq_pi_sq_div_six_sub_sum_div (m : ℕ) :
    r3Term m =
      (Real.pi ^ 2 / 6 - ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) /
        (m + 1 : ℝ) := by
  rw [r3Term_eq_pi_sq_div_six_add_q3Rat, q3Rat_def]
  push_cast
  ring

/-- Repaired tail-sum formula for `r3Term m`:
`r_3(m) = (∑' k : ℕ, 1 / ((k + 1) + (m + 1))²) / (m + 1)`. -/
theorem r3Term_eq_tsum_div (m : ℕ) :
    r3Term m = (∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℝ) + (m + 1 : ℝ)) ^ 2)) / (m + 1 : ℝ) := by
  rw [r3Term_eq_hurwitzZetaReal_div, hurwitzZetaReal_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hpos : (0 : ℝ) < (k : ℝ) + (m + 2 : ℝ) := by positivity
  rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    one_div]
  congr 2
  ring

/-- Shifted `₃F₂` representation of `r3Term m`:
`r_3(m) = ₃F₂(1, m + 2, m + 2; m + 3, m + 3; 1) / ((m + 1)(m + 2)²)`. -/
theorem r3Term_eq_generalized_shifted (m : ℕ) :
    r3Term m =
      Hypergeometric.generalized ![(1 : ℝ), (m : ℝ) + 2, (m : ℝ) + 2]
          ![(m : ℝ) + 3, (m : ℝ) + 3] 1 /
        (((m + 1 : ℝ)) * ((m : ℝ) + 2) ^ 2) := by
  rw [r3Term_eq_tsum_div, Hypergeometric.generalized_def,
    ← tsum_div_const (a := (m : ℝ) + 1),
    ← tsum_div_const (a := (((m + 1 : ℝ)) * ((m : ℝ) + 2) ^ 2))]
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, ascPochhammer_eval_one_real]
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hden : (ascPochhammer ℝ k).eval ((m : ℝ) + 3) ≠ 0 :=
    (ascPochhammer_pos k ((m : ℝ) + 3) (by positivity)).ne'
  have hdiv : (ascPochhammer ℝ k).eval ((m : ℝ) + 2) /
      (ascPochhammer ℝ k).eval ((m : ℝ) + 3) = ((m : ℝ) + 2) / ((m : ℝ) + 2 + k) :=
    ascPochhammer_eval_add_two_div_add_three m k
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hmk : (k + 1 : ℝ) + (m + 1 : ℝ) ≠ 0 := by positivity
  have hmk' : (m : ℝ) + 2 + k = (k + 1 : ℝ) + (m + 1 : ℝ) := by ring
  rw [hmk'] at hdiv
  calc
    (1 : ℝ) / ((k + 1 : ℝ) + (m + 1 : ℝ)) ^ 2 / (m + 1 : ℝ)
      = (((m : ℝ) + 2) / ((k + 1 : ℝ) + (m + 1 : ℝ))) ^ 2 /
          (((m + 1 : ℝ)) * ((m : ℝ) + 2) ^ 2) := by
        field_simp [hm1, hm2, hmk]
    _ = ((ascPochhammer ℝ k).eval ((m : ℝ) + 2) /
          (ascPochhammer ℝ k).eval ((m : ℝ) + 3)) ^ 2 /
          (((m + 1 : ℝ)) * ((m : ℝ) + 2) ^ 2) := by rw [hdiv]
    _ = (k ! : ℝ) * (ascPochhammer ℝ k).eval ((m : ℝ) + 2) *
          (ascPochhammer ℝ k).eval ((m : ℝ) + 2) /
          ((k ! : ℝ) * ((ascPochhammer ℝ k).eval ((m : ℝ) + 3) *
            (ascPochhammer ℝ k).eval ((m : ℝ) + 3))) /
          (((m + 1 : ℝ)) * ((m : ℝ) + 2) ^ 2) := by
        congr 1
        field_simp [hkf, hden]

/-- Counterexample showing that the literal unnormalized and index-shifted finite-sum formula
fails at `m = 1`: `r_3(1) = π² / 12 - 5 / 8 ≠ π² / 6`. -/
theorem r3Term_eq1495_literal_ne :
    r3Term 1 ≠ Real.pi ^ 2 / 6 - ∑ k ∈ Finset.range (1 - 1), (1 : ℝ) / ((k + 1 : ℝ) ^ 2) := by
  rw [r3Term_eq_pi_sq_div_six_add_q3Rat, q3Rat_one]
  simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_one]
  push_cast
  have hpi : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  linarith

/-- Counterexample showing that the index-shifted tail-sum formula `(∑_{k=1}^∞ 1/(k + m - 1)^2) /
(m + 1)` in Eq (109) fails at `m = 1`: `r_3(1) = π² / 12 - 5 / 8 ≠ π² / 12`.
-/
theorem r3Term_tsum_literal_ne :
    r3Term 1 ≠ (∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℝ) + 1 - 1) ^ 2)) / (1 + 1 : ℝ) := by
  rw [r3Term_eq_pi_sq_div_six_add_q3Rat, q3Rat_one]
  have hsum : (∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℝ) + 1 - 1) ^ 2)) = Real.pi ^ 2 / 6 := by
    simpa only [add_sub_cancel_right] using hasSum_zeta_two_shifted.tsum_eq
  rw [hsum]
  push_cast
  linarith

/-- Continuation series evaluation for `ζ^F(3)`: `∑_{m=0}^∞ r_3(m) = Re(ζ(3))`. -/
theorem hasSum_r3Term : HasSum r3Term (riemannZeta 3).re := by
  let F : ℕ → ℕ → ℝ := fun m k ↦ (k ! : ℝ) * (m ! : ℝ) / (((k + 1 : ℝ)) * ((m + k + 2)! : ℝ))
  have hnn : ∀ m k : ℕ, 0 ≤ F m k := fun m k ↦ by dsimp [F]; positivity
  have hcol : ∀ k : ℕ, HasSum (fun m : ℕ ↦ F m k) ((1 : ℝ) / ((k + 1 : ℝ) ^ 3)) := by
    intro k
    have h := (hasSum_factorial_div_add_add_two k).div_const (k + 1 : ℝ)
    rw [div_div, ← pow_succ] at h
    exact h.congr_fun fun m ↦ by dsimp [F]; field_simp
  have hrow := hasSum_row_of_col_nonneg hnn hcol hasSum_zeta_three_shifted
  refine hrow.congr_fun fun m ↦ ?_
  rw [r3Term_def, Hypergeometric.generalized_def, ← tsum_div_const]
  exact tsum_congr fun k ↦ generalizedCoeff_r3Term_div m k

/-- Trigamma series evaluation for `ζ(3)`: `∑_{m=0}^∞ ψ^{(1)}(m + 2) / (m + 1) = Re(ζ(3))`. -/
theorem hasSum_polygamma_one_div :
    HasSum (fun m : ℕ ↦ Real.polygamma 1 (m + 2 : ℝ) / (m + 1 : ℝ)) (riemannZeta 3).re :=
  hasSum_r3Term.congr_fun fun m ↦ (r3Term_eq_polygamma_one_div m).symm

end Section322

/-! ### 3. Section 3.2.3: Continuation `ζ^F(3) → ζ^F(4)` and `ζ(4)` Polygamma Series -/
section Section323

/-- Hypergeometric continuation series evaluation for `ζ^F(4)`:
`∑_{m=0}^∞ ₄F₃(1, 1, 1, 1; 2, 2, m + 3; 1) / ((m + 1)(m + 2)) = π⁴ / 90`. -/
theorem hasSum_zetaFFour :
    HasSum
      (fun m : ℕ ↦
        Hypergeometric.generalized ![(1 : ℝ), 1, 1, 1] ![2, 2, (m : ℝ) + 3] 1 /
          (((m + 1 : ℝ)) * (m + 2)))
      (Real.pi ^ 4 / 90) := by
  let F : ℕ → ℕ → ℝ :=
    fun m k ↦ (k ! : ℝ) * (m ! : ℝ) / (((k + 1 : ℝ) ^ 2) * ((m + k + 2)! : ℝ))
  have hnn : ∀ m k : ℕ, 0 ≤ F m k := fun m k ↦ by dsimp [F]; positivity
  have hcol : ∀ k : ℕ, HasSum (fun m : ℕ ↦ F m k) ((1 : ℝ) / ((k + 1 : ℝ) ^ 4)) := by
    intro k
    have h := (hasSum_factorial_div_add_add_two k).div_const ((k + 1 : ℝ) ^ 2)
    rw [div_div, ← pow_add] at h
    exact h.congr_fun fun m ↦ by dsimp [F]; field_simp
  have hrow := hasSum_row_of_col_nonneg hnn hcol hasSum_zeta_four_shifted
  refine hrow.congr_fun fun m ↦ ?_
  rw [Hypergeometric.generalized_def, ← tsum_div_const]
  exact tsum_congr fun k ↦ generalizedCoeff_zetaFFour_div m k

private lemma polygamma_two_add_two_mul_riemannZeta_three (n : ℕ) :
    Real.polygamma 2 ((n + 1 : ℕ) + 1 : ℝ) + 2 * (riemannZeta 3).re =
      2 * ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((k + 1 : ℝ) ^ 3) := by
  have hp1 : Real.polygamma 2 1 = -2 * (riemannZeta 3).re := by
    have hs1 := Real.hasSum_polygamma_of_pos (m := 2) (by omega) zero_lt_one
    have hs2 := hasSum_zeta_three_shifted.mul_left (-2 : ℝ)
    refine hs1.unique (hs2.congr_fun fun k ↦ ?_)
    rw [show (2 + 1 : ℕ) = 3 by rfl, Nat.factorial_two, Nat.cast_ofNat]
    rw [add_comm (1 : ℝ) (k : ℝ)]
    ring
  have hrec := Real.polygamma_add_nat_of_pos (m := 2) (by omega) zero_lt_one (n + 1)
  rw [add_comm (1 : ℝ) ((n + 1 : ℕ) : ℝ), hp1] at hrec
  have hsum : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ 2 * ((2 : ℕ).factorial : ℝ) / ((1 : ℝ) + k) ^ (2 + 1) =
      2 * ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((k + 1 : ℝ) ^ 3) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.factorial_two, Nat.cast_ofNat, add_comm (1 : ℝ) (k : ℝ)]
    ring
  rw [hsum] at hrec
  push_cast at hrec ⊢
  linarith

/-- Polygamma series evaluation for `ζ(4)`:
`∑_{n=1}^∞ (ψ^{(2)}(n + 1) + 2 Re(ζ(3))) / (2 n (n + 1)) = π⁴ / 90`. -/
theorem hasSum_zeta_four_polygamma :
    HasSum
      (fun n : ℕ ↦
        (Real.polygamma 2 ((n + 1 : ℕ) + 1 : ℝ) + 2 * (riemannZeta 3).re) /
          (2 * ((n + 1 : ℝ)) * (n + 2)))
      (Real.pi ^ 4 / 90) := by
  let F : ℕ → ℕ → ℝ := fun n k ↦
    if k ≤ n then (1 : ℝ) / (((k + 1 : ℝ) ^ 3) * (n + 1 : ℝ) * (n + 2 : ℝ)) else 0
  have hnn : ∀ n k : ℕ, 0 ≤ F n k := fun n k ↦ by
    dsimp [F]
    split_ifs <;> positivity
  have hcol : ∀ k : ℕ, HasSum (fun n : ℕ ↦ F n k) ((1 : ℝ) / ((k + 1 : ℝ) ^ 4)) := by
    intro k
    rw [← hasSum_nat_add_iff' k]
    have hzero : ∑ i ∈ Finset.range k, F i k = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hlt : i < k := Finset.mem_range.mp hi
        simp [F, Nat.not_le.mpr hlt]
    rw [hzero, sub_zero]
    have hmul := (hasSum_inv_mul_succ k).mul_left ((1 : ℝ) / ((k + 1 : ℝ) ^ 3))
    rw [one_div_mul_one_div, ← pow_succ] at hmul
    refine hmul.congr_fun fun j ↦ ?_
    simp only [F, Nat.le_add_left, ↓reduceIte]
    push_cast
    field_simp
  have hrow := hasSum_row_of_col_nonneg hnn hcol hasSum_zeta_four_shifted
  refine hrow.congr_fun fun n ↦ ?_
  have htsum : ∑' k : ℕ, F n k =
      (∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((k + 1 : ℝ) ^ 3)) /
        (((n + 1 : ℝ)) * (n + 2)) := by
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [F, hle, ↓reduceIte]
      field_simp
    · intro k hk
      have hgt : ¬ k ≤ n := fun hle ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      simp [F, hgt]
  rw [htsum, polygamma_two_add_two_mul_riemannZeta_three]
  field_simp

/-- Nested polygamma series evaluation for `ζ(4)` using
`Re(ζ(3)) = ∑_{m=0}^∞ ψ^{(1)}(m + 2) / (m + 1)`:
`∑_{n=1}^∞ (ψ^{(2)}(n + 1) + 2 ∑_{m=0}^∞ ψ^{(1)}(m + 2) / (m + 1)) / (2 n (n + 1)) = π⁴ / 90`. -/
theorem hasSum_zeta_four_polygamma_nested :
    HasSum
      (fun n : ℕ ↦
        (Real.polygamma 2 ((n + 1 : ℕ) + 1 : ℝ) +
            2 * ∑' m : ℕ, Real.polygamma 1 (m + 2 : ℝ) / (m + 1 : ℝ)) /
          (2 * ((n + 1 : ℝ)) * (n + 2)))
      (Real.pi ^ 4 / 90) := by
  simpa only [hasSum_polygamma_one_div.tsum_eq] using hasSum_zeta_four_polygamma

end Section323

end Papers.arxiv_1207_1126

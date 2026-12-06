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

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_1207_1126.HypergeometricFoundations
public import Papers.arxiv_1207_1126.PrimeFunctions

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi

/-!
# The Two New Zeta Constants and $\mathrm{Li}_2^F$

This module formalizes the headline results of Sections 3.2 and 3.2.1 of Stephen Crowley's
preprint *Two New Zeta Constants: Fractal String, Continued Fraction, and Hypergeometric
Aspects of the Riemann Zeta Function* (`arXiv:1207.1126v1`):

1. **The two new zeta constants $\zeta^F(0) = I_0(2) - 1$ and
   $\zeta^F(1) = \mathrm{Ei}(1) - \gamma$** (Section 3.2): hypergeometric series definitions
   `zetaFZero` and `zetaFOne`, termwise modified Bessel and upper incomplete Gamma identities,
   the repaired incomplete Gamma hypergeometric identity together with a counterexample to the
   preprint's $\Gamma(z)$ typo, the two headline summation theorems, verified numerical enclosures
   for both constants and their reciprocals, and the separation
   $\zeta^F(0) \neq \mathrm{Re}(\zeta(0)) = -1/2$.
2. **$\zeta^F(1) \to \zeta^F(2)$ and $\mathrm{Li}_1^F(t) \to \mathrm{Li}_2^F(t)$**
   (Section 3.2.1): closed evaluation of ${}_2F_1(1, 1; m + 3; 1) = (m + 2)/(m + 1)$, the Basel
   sum $\pi^2 / 6$, the summand `r2Term m t`, its digamma-logarithm closed form (both simplified
   and with the paper's cancelling $e^{\psi(m+2)}$ factor), and the hypergeometric series
   $\sum_{m=0}^\infty r_2(m, t) = {}_3F_2(1, 1, 1; 2, 2; t)$ for $|t| < 1$.

## Main declarations

- **Two new zeta constants**: `Papers.arxiv_1207_1126.zetaFZero`,
  `Papers.arxiv_1207_1126.zetaFZero_def`,
  `Papers.arxiv_1207_1126.zetaFOne`, `Papers.arxiv_1207_1126.zetaFOne_def`,
  `Papers.arxiv_1207_1126.zetaFZero_term_eq_besselI`, `Papers.arxiv_1207_1126.hasSum_zetaFZero`,
  `Papers.arxiv_1207_1126.zetaFZero_eq`,
  `Papers.arxiv_1207_1126.zetaFOne_term_eq_upperIncompleteGamma`,
  `Papers.arxiv_1207_1126.upperIncompleteGamma_eq_gamma_sub_generalized`,
  `Papers.arxiv_1207_1126.eq1351_gamma_z_typo_ne`, `Papers.arxiv_1207_1126.hasSum_zetaFOne`,
  `Papers.arxiv_1207_1126.zetaFOne_eq`, `Papers.arxiv_1207_1126.zetaFZero_bounds`,
  `Papers.arxiv_1207_1126.zetaFZero_inv_bounds`, `Papers.arxiv_1207_1126.zetaFOne_bounds`,
  `Papers.arxiv_1207_1126.zetaFOne_inv_bounds`,
  `Papers.arxiv_1207_1126.zetaFZero_ne_riemannZeta_zero_re`.
- **$\zeta^F(2)$ and $\mathrm{Li}_2^F$**:
  `Papers.arxiv_1207_1126.generalized_one_one_nat_add_three_one`,
  `Papers.arxiv_1207_1126.hasSum_zetaFTwo`,
  `Papers.arxiv_1207_1126.r2Term`, `Papers.arxiv_1207_1126.r2Term_def`,
  `Papers.arxiv_1207_1126.r2Term_zero_right`,
  `Papers.arxiv_1207_1126.r2Term_eq_sum_digamma_sub_log`,
  `Papers.arxiv_1207_1126.r2Term_eq_sum_digamma_exp_psi_sub_log`,
  `Papers.arxiv_1207_1126.hasSum_r2Term`,
  `Papers.arxiv_1207_1126.hasSum_r2Term_digamma`,
  `Papers.arxiv_1207_1126.polylogHG_two_half_ne_generalized`.

## Source correspondence

- `TwoNewZetaConstants.tex`:
  - Section 3.2 (two new zeta constants $\zeta^F(0)$ and $\zeta^F(1)$): `zetaFZero`, `zetaFOne`,
    `zetaFZero_term_eq_besselI`, `hasSum_zetaFZero`, `zetaFZero_eq`,
    `zetaFOne_term_eq_upperIncompleteGamma`, `upperIncompleteGamma_eq_gamma_sub_generalized`,
    `eq1351_gamma_z_typo_ne`, `hasSum_zetaFOne`, `zetaFOne_eq`, numerical bounds, and
    `zetaFZero_ne_riemannZeta_zero_re`.
  - Section 3.2.1 ($\zeta^F(1) \to \zeta^F(2)$ and $\mathrm{Li}_1^F(t) \to \mathrm{Li}_2^F(t)$):
    `generalized_one_one_nat_add_three_one`, `hasSum_zetaFTwo`, `r2Term`,
    `r2Term_eq_sum_digamma_sub_log`, `r2Term_eq_sum_digamma_exp_psi_sub_log`, `hasSum_r2Term`,
    `hasSum_r2Term_digamma`, `polylogHG_two_half_ne_generalized`.

## Formalization notes

- In Section 3.2, Eq (96), the incomplete Gamma identity is printed as
  $\Gamma(a, z) = \Gamma(z) - \frac{z^a}{a} {}_1F_1(a; a + 1; -z)$ with $\Gamma(z)$ instead of
  $\Gamma(a)$; we formalize the repaired identity in
  `upperIncompleteGamma_eq_gamma_sub_generalized` and witness the discrepancy at $a = 3, z = 1$ in
  `eq1351_gamma_z_typo_ne`.
- In Section 3.2.1, Eqs (99) and (101), $\mathrm{Li}_2^F(t)$ is written without the leading
  factor $t$ multiplying
  ${}_3F_2(1, 1, 1; 2, 2; t)$, so the series $\sum_{m=0}^\infty r_2(m, t)$ equals
  ${}_3F_2(1, 1, 1; 2, 2; t) = \mathrm{Li}_2(t) / t$; we formalize the exact identity in
  `hasSum_r2Term` and `hasSum_r2Term_digamma` and witness the missing factor at $t = 1 / 2$ in
  `polylogHG_two_half_ne_generalized`.
-/

@[expose] public section

namespace Papers.arxiv_1207_1126

open Finset Filter Polynomial Set
open scoped Nat Real Topology

/-! ### 0. Shared Pochhammer, Telescoping, and Tonelli Infrastructure -/
section SharedInfrastructure

private lemma ascPochhammer_eval_one_real (k : ℕ) :
    (ascPochhammer ℝ k).eval (1 : ℝ) = (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma ascPochhammer_eval_ne_zero {x : ℝ} (n : ℕ) (hx : ∀ i < n, x + (i : ℝ) ≠ 0) :
    (ascPochhammer ℝ n).eval x ≠ 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero (ih fun i hi ↦ hx i (by omega)) (hx k (Nat.lt_succ_self k))

private lemma ascPochhammer_eval_nat_add_one (n k : ℕ) :
    (ascPochhammer ℝ k).eval ((n : ℝ) + 1) * (n ! : ℝ) = ((n + k)! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, mul_right_comm, ih,
      show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring

private lemma ascPochhammer_eval_nat_add_three_mul (m k : ℕ) :
    (ascPochhammer ℝ k).eval ((m : ℝ) + 3) * (((m + 1 : ℝ)) * (m + 2)) * (m ! : ℝ) =
      (((m + k + 2)! : ℝ)) := by
  have h := ascPochhammer_eval_nat_add_one (m + 2) k
  have hcast : (((m + 2 : ℕ) : ℝ) + 1) = (m : ℝ) + 3 := by push_cast; ring
  have hfac : (((m + 2)! : ℝ)) = (((m + 1 : ℝ)) * (m + 2)) * (m ! : ℝ) := by
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    push_cast
    ring
  rw [hcast, hfac, ← mul_assoc, show m + 2 + k = m + k + 2 by omega] at h
  exact h

private lemma inv_ascPochhammer_nat_add_three_div (m k : ℕ) :
    ((ascPochhammer ℝ k).eval ((m : ℝ) + 3) * (((m + 1 : ℝ)) * (m + 2)))⁻¹ =
      (m ! : ℝ) / (((m + k + 2)! : ℝ)) := by
  have hmul := ascPochhammer_eval_nat_add_three_mul m k
  have hden : ((m + k + 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hleft : (ascPochhammer ℝ k).eval ((m : ℝ) + 3) * (((m + 1 : ℝ)) * (m + 2)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact hden hmul.symm
  rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff hfac]
  exact hmul

private lemma hasSum_factorial_div_add_two (k : ℕ) :
    HasSum (fun m : ℕ ↦ (m ! : ℝ) / (((m + k + 2)! : ℝ)))
      (1 / (((k + 1 : ℝ)) * ((k + 1)! : ℝ))) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ by positivity)]
  have hpart : ∀ N : ℕ,
      ∑ m ∈ range N, (m ! : ℝ) / (((m + k + 2)! : ℝ)) =
        1 / (((k + 1 : ℝ)) * ((k + 1)! : ℝ)) -
          (N ! : ℝ) / (((k + 1 : ℝ)) * (((N + k + 1)! : ℝ))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have hN1 : ((N + k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hN2 : ((N + k + 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac1 : (((N + 1)! : ℝ)) = (N + 1 : ℝ) * (N ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac2 : (((N + 1 + k + 1)! : ℝ)) = (N + k + 2 : ℝ) * (((N + k + 1)! : ℝ)) := by
        rw [show N + 1 + k + 1 = (N + k + 1) + 1 by omega, Nat.factorial_succ]
        push_cast
        ring
      have hfac3 : (((N + k + 2)! : ℝ)) = (N + k + 2 : ℝ) * (((N + k + 1)! : ℝ)) := by
        rw [show N + k + 2 = (N + k + 1) + 1 by omega, Nat.factorial_succ]
        push_cast
        ring
      rw [hfac1, hfac2, hfac3]
      have hNk2 : (N + k + 2 : ℝ) ≠ 0 := by positivity
      field_simp [hk1, hN1, hNk2]
      ring
  simp_rw [hpart]
  have htail : Tendsto (fun N : ℕ ↦ (N ! : ℝ) / (((k + 1 : ℝ)) * (((N + k + 1)! : ℝ))))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ ?_)
      (show Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) by
        simpa only [one_div, Function.comp_def] using
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
    have hfac_ge : ((N + 1)! : ℝ) ≤ ((N + k + 1)! : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    have hN1 : (N + 1 : ℝ) * (N ! : ℝ) = ((N + 1)! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hden_ge : (N + 1 : ℝ) * (N ! : ℝ) ≤ (k + 1 : ℝ) * ((N + k + 1)! : ℝ) := by
      calc (N + 1 : ℝ) * (N ! : ℝ) = ((N + 1)! : ℝ) := hN1
        _ ≤ 1 * ((N + k + 1)! : ℝ) := by linarith
        _ ≤ (k + 1 : ℝ) * ((N + k + 1)! : ℝ) := by
          gcongr
          linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) (N !)]
  simpa using tendsto_const_nhds.sub htail

private lemma hasSum_tsum_mul_factorial_div (c : ℕ → ℝ) (S : ℝ)
    (habs : Summable fun k : ℕ ↦ |c k| / (((k + 1 : ℝ)) * ((k + 1)! : ℝ)))
    (hS : HasSum (fun k : ℕ ↦ c k / (((k + 1 : ℝ)) * ((k + 1)! : ℝ))) S) :
    HasSum (fun m : ℕ ↦ ∑' k : ℕ, c k * ((m ! : ℝ) / (((m + k + 2)! : ℝ)))) S := by
  let f : ℕ × ℕ → ℝ := fun p ↦ c p.1 * ((p.2 ! : ℝ) / (((p.2 + p.1 + 2)! : ℝ)))
  have hinner_abs : ∀ k : ℕ,
      HasSum (fun m : ℕ ↦ |f (k, m)|) (|c k| / (((k + 1 : ℝ)) * ((k + 1)! : ℝ))) := by
    intro k
    have h : HasSum (fun m : ℕ ↦ |c k| * ((m ! : ℝ) / (((m + k + 2)! : ℝ))))
        (|c k| / (((k + 1 : ℝ)) * ((k + 1)! : ℝ))) := by
      simpa only [mul_one_div] using (hasSum_factorial_div_add_two k).mul_left |c k|
    refine h.congr_fun fun m ↦ ?_
    dsimp [f]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m ! : ℝ) / (((m + k + 2)! : ℝ)))]
  have hprod_abs : Summable (fun p : ℕ × ℕ ↦ |f p|) := by
    refine (summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)).mpr
      ⟨fun k ↦ (hinner_abs k).summable, ?_⟩
    refine habs.congr fun k ↦ ?_
    exact ((hinner_abs k).tsum_eq).symm
  have hprod : Summable f := hprod_abs.of_abs
  have hprod_swap : Summable (fun p : ℕ × ℕ ↦ f (p.2, p.1)) :=
    hprod.comp_injective (Equiv.prodComm ℕ ℕ).injective
  have hrow_sum : HasSum (fun m : ℕ ↦ ∑' k : ℕ, f (k, m)) (∑' p : ℕ × ℕ, f (p.2, p.1)) :=
    hprod_swap.hasSum.prod_fiberwise fun m ↦ (hprod_swap.prod_factor m).hasSum
  have hcol_eq : (∑' p : ℕ × ℕ, f (p.2, p.1)) = S := by
    have hcomm : (∑' p : ℕ × ℕ, f (p.2, p.1)) = ∑' p : ℕ × ℕ, f p :=
      Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) f
    rw [hcomm, hprod.tsum_prod]
    have hinner : ∀ k : ℕ, (∑' m : ℕ, f (k, m)) = c k / (((k + 1 : ℝ)) * ((k + 1)! : ℝ)) := by
      intro k
      have h := (hasSum_factorial_div_add_two k).mul_left (c k)
      rw [h.tsum_eq]
      ring
    simp_rw [hinner]
    exact hS.tsum_eq
  rw [hcol_eq] at hrow_sum
  exact hrow_sum

end SharedInfrastructure

/-! ### 1. The Two New Zeta Constants $\zeta^F(0) = I_0(2) - 1$ and
$\zeta^F(1) = \mathrm{Ei}(1) - \gamma$ -/
section TwoNewZetaConstants

/-- The first new hypergeometrically continued zeta constant
$\zeta^F(0) = \sum_{m=0}^\infty \frac{{}_0F_1(; m + 3; 1)}{(m + 1)(m + 2)}$. -/
noncomputable def zetaFZero : ℝ :=
  ∑' m : ℕ,
    Hypergeometric.generalized (Fin.elim0 : Fin 0 → ℝ) ![(m : ℝ) + 3] 1 /
      (((m + 1 : ℝ)) * (m + 2))

/-- Definitional unfolding of `zetaFZero`. -/
theorem zetaFZero_def :
    zetaFZero =
      ∑' m : ℕ,
        Hypergeometric.generalized (Fin.elim0 : Fin 0 → ℝ) ![(m : ℝ) + 3] 1 /
          (((m + 1 : ℝ)) * (m + 2)) := rfl

/-- The second new hypergeometrically continued zeta constant
$\zeta^F(1) = \sum_{m=0}^\infty \frac{{}_1F_1(1; m + 3; 1)}{(m + 1)(m + 2)}$. -/
noncomputable def zetaFOne : ℝ :=
  ∑' m : ℕ,
    Hypergeometric.generalized ![(1 : ℝ)] ![(m : ℝ) + 3] 1 / (((m + 1 : ℝ)) * (m + 2))

/-- Definitional unfolding of `zetaFOne`. -/
theorem zetaFOne_def :
    zetaFOne =
      ∑' m : ℕ,
        Hypergeometric.generalized ![(1 : ℝ)] ![(m : ℝ) + 3] 1 /
          (((m + 1 : ℝ)) * (m + 2)) := rfl

/-- Modified Bessel function form of the $m$-th term of $\zeta^F(0)$:
$$\frac{{}_0F_1(; m + 3; 1)}{(m + 1)(m + 2)} =
  \frac{-(I_{m+1}(2) m + I_{m+1}(2) - I_m(2)) \Gamma(m + 3)}{(m + 1)(m + 2)}.$$ -/
theorem zetaFZero_term_eq_besselI (m : ℕ) :
    Hypergeometric.generalized (Fin.elim0 : Fin 0 → ℝ) ![(m : ℝ) + 3] 1 /
        (((m + 1 : ℝ)) * (m + 2)) =
      -(Real.besselI (m + 1 : ℕ) 2 * m + Real.besselI (m + 1 : ℕ) 2 - Real.besselI (m : ℕ) 2) *
        Real.Gamma (m + 3) / (((m + 1 : ℝ)) * (m + 2)) := by
  have hb := besselI_eq_generalized (m + 2) 2
  have harg : (2 : ℝ) ^ 2 / 4 = 1 := by norm_num
  have hvec : (![((m + 2 : ℕ) : ℝ) + 1] : Fin 1 → ℝ) = ![(m : ℝ) + 3] := by
    funext i; fin_cases i; push_cast; ring
  have hGamma : Real.Gamma (((m + 2 : ℕ) : ℝ) + 1) = Real.Gamma ((m : ℝ) + 3) := by
    congr 1; push_cast; ring
  have hGne : Real.Gamma ((m : ℝ) + 3) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 3)).ne'
  have h2ne : (2 : ℝ) ^ (m + 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [harg, hvec, hGamma] at hb
  have hF : Hypergeometric.generalized (Fin.elim0 : Fin 0 → ℝ) ![(m : ℝ) + 3] 1 =
      Real.besselI (m + 2 : ℕ) 2 * Real.Gamma ((m : ℝ) + 3) := by
    have h1 : (2 : ℝ) ^ (m + 2) / (Real.Gamma ((m : ℝ) + 3) * (2 : ℝ) ^ (m + 2)) =
        (Real.Gamma ((m : ℝ) + 3))⁻¹ := by
      field_simp [hGne, h2ne]
    rw [h1] at hb
    rw [hb, mul_comm ((Real.Gamma ((m : ℝ) + 3))⁻¹ * _), mul_inv_cancel_left₀ hGne]
  have hrec := Real.besselI_sub_besselI ((m + 1 : ℕ) : ℝ) (x := 2) two_ne_zero
  have hsub1 : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have hadd1 : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hsub1, hadd1] at hrec
  have hb2 : Real.besselI (m + 2 : ℕ) 2 =
      -(Real.besselI (m + 1 : ℕ) 2 * m + Real.besselI (m + 1 : ℕ) 2 - Real.besselI (m : ℕ) 2) := by
    have hmul : 2 * ((m + 1 : ℕ) : ℝ) / 2 * Real.besselI (m + 1 : ℕ) 2 =
        Real.besselI (m + 1 : ℕ) 2 * m + Real.besselI (m + 1 : ℕ) 2 := by
      push_cast; ring
    linarith
  rw [hF, hb2]

private lemma hasSum_inv_succ_factorial_sq :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (((k + 1)! : ℝ) ^ 2)) (Real.besselI 0 2 - 1) := by
  have hb := Real.hasSum_besselI_natCast 0 2
  rw [Nat.cast_zero] at hb
  have hb' : HasSum (fun j : ℕ ↦ (1 : ℝ) / ((j ! : ℝ) ^ 2)) (Real.besselI 0 2) := by
    refine hb.congr_fun fun j ↦ ?_
    simp [sq]
  have hshift := (hasSum_nat_add_iff' 1).mpr hb'
  simpa only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, one_pow, div_one] using
    hshift

/-- **Headline Theorem 1 (`HasSum` form)**:
$$\sum_{m=0}^\infty \frac{{}_0F_1(; m + 3; 1)}{(m + 1)(m + 2)} = I_0(2) - 1.$$ -/
theorem hasSum_zetaFZero :
    HasSum
      (fun m : ℕ ↦
        Hypergeometric.generalized (Fin.elim0 : Fin 0 → ℝ) ![(m : ℝ) + 3] 1 /
          (((m + 1 : ℝ)) * (m + 2)))
      (Real.besselI 0 2 - 1) := by
  have hS : HasSum (fun k : ℕ ↦ ((k ! : ℝ)⁻¹) / (((k + 1 : ℝ)) * ((k + 1)! : ℝ)))
      (Real.besselI 0 2 - 1) := by
    refine hasSum_inv_succ_factorial_sq.congr_fun fun k ↦ ?_
    have hfac : (((k + 1)! : ℝ)) = (k + 1 : ℝ) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    rw [hfac]
    field_simp [hkf, hk1]
  have habs : Summable (fun k : ℕ ↦ |(k ! : ℝ)⁻¹| / (((k + 1 : ℝ)) * ((k + 1)! : ℝ))) := by
    refine hS.summable.congr fun k ↦ ?_
    rw [abs_of_nonneg (by positivity)]
  refine (hasSum_tsum_mul_factorial_div (fun k ↦ (k ! : ℝ)⁻¹) (Real.besselI 0 2 - 1) habs
    hS).congr_fun fun m ↦ ?_
  rw [Hypergeometric.generalized_def, ← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_zero, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, one_pow, mul_one]
  rw [div_div, ← inv_ascPochhammer_nat_add_three_div m k]
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [mul_inv, mul_comm ((k ! : ℝ)⁻¹)]
  field_simp [hkf]

/-- **Headline Theorem 1**: $\zeta^F(0) = I_0(2) - 1$. -/
theorem zetaFZero_eq : zetaFZero = Real.besselI 0 2 - 1 :=
  hasSum_zetaFZero.tsum_eq

/-- Upper incomplete Gamma form of the $m$-th term of $\zeta^F(1)$:
$$\frac{{}_1F_1(1; m + 3; 1)}{(m + 1)(m + 2)} =
  \frac{e (\Gamma(m + 3) - \Gamma(m + 2, 1) m - 2 \Gamma(m + 2, 1))}{(m + 1)(m + 2)}.$$ -/
theorem zetaFOne_term_eq_upperIncompleteGamma (m : ℕ) :
    Hypergeometric.generalized ![(1 : ℝ)] ![(m : ℝ) + 3] 1 / (((m + 1 : ℝ)) * (m + 2)) =
      Real.exp 1 *
        (Real.Gamma (m + 3) - Real.upperIncompleteGamma (m + 2) 1 * m -
          2 * Real.upperIncompleteGamma (m + 2) 1) /
        (((m + 1 : ℝ)) * (m + 2)) := by
  have hexp : HasSum (fun j : ℕ ↦ (1 : ℝ) / (j ! : ℝ)) (Real.exp 1) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  have hshift := (hasSum_nat_add_iff' (m + 2)).mpr hexp
  have hsum : HasSum (fun k : ℕ ↦ ((m + 2)! : ℝ) / (((k + (m + 2))! : ℝ)))
      (((m + 2)! : ℝ) * (Real.exp 1 - ∑ j ∈ range (m + 2), (1 : ℝ) / (j ! : ℝ))) := by
    refine (hshift.mul_left ((m + 2)! : ℝ)).congr_fun fun k ↦ ?_
    ring
  have hF : Hypergeometric.generalized ![(1 : ℝ)] ![(m : ℝ) + 3] 1 =
      ((m + 2)! : ℝ) * (Real.exp 1 - ∑ j ∈ range (m + 2), (1 : ℝ) / (j ! : ℝ)) := by
    rw [Hypergeometric.generalized_def, ← hsum.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, ascPochhammer_eval_one_real, one_pow, mul_one]
    have hpoch := ascPochhammer_eval_nat_add_one (m + 2) k
    have hcast : (((m + 2 : ℕ) : ℝ) + 1) = (m : ℝ) + 3 := by push_cast; ring
    rw [hcast] at hpoch
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmkf : (((m + 2 + k)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpne : (ascPochhammer ℝ k).eval ((m : ℝ) + 3) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hpoch; exact hmkf hpoch.symm
    rw [show k + (m + 2) = m + 2 + k by omega]
    rw [← hpoch]
    field_simp [hkf, hpne]
  have hug := Real.upperIncompleteGamma_nat_add_one (m + 1) (zero_le_one : (0 : ℝ) ≤ 1)
  have hug_cast : (((m + 1 + 1 : ℕ) : ℝ)) = (m : ℝ) + 2 := by push_cast; ring
  rw [hug_cast] at hug
  have hsum_ug : Real.exp 1 * Real.upperIncompleteGamma ((m : ℝ) + 2) 1 =
      ((m + 1)! : ℝ) * ∑ j ∈ range (m + 2), (1 : ℝ) / (j ! : ℝ) := by
    rw [hug]
    have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : ∀ j ∈ range (m + 2), (1 : ℝ) ^ j / (j ! : ℝ) = (1 : ℝ) / (j ! : ℝ) := by
      intro j _; simp
    rw [Finset.sum_congr rfl h1]
    calc Real.exp 1 * (((m + 1)! : ℝ) * Real.exp (-1) * ∑ j ∈ range (m + 2), (1 : ℝ) / (j ! : ℝ))
        = (Real.exp 1 * Real.exp (-1)) *
            (((m + 1)! : ℝ) * ∑ j ∈ range (m + 2), (1 : ℝ) / (j ! : ℝ)) := by ring
      _ = ((m + 1)! : ℝ) * ∑ j ∈ range (m + 2), (1 : ℝ) / (j ! : ℝ) := by rw [hexp1, one_mul]
  have hG : Real.Gamma ((m : ℝ) + 3) = ((m + 2)! : ℝ) := by
    rw [show (m : ℝ) + 3 = ((m + 2 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  have hfac2 : ((m + 2)! : ℝ) = ((m : ℝ) + 2) * ((m + 1)! : ℝ) := by
    rw [Nat.factorial_succ (m + 1)]; push_cast; ring
  rw [hF, hG]
  congr 1
  calc ((m + 2)! : ℝ) * (Real.exp 1 - ∑ j ∈ range (m + 2), (1 : ℝ) / (j ! : ℝ))
      = Real.exp 1 * ((m + 2)! : ℝ) -
          ((m : ℝ) + 2) * (((m + 1)! : ℝ) * ∑ j ∈ range (m + 2), (1 : ℝ) / (j ! : ℝ)) := by
        rw [mul_sub, hfac2]; ring
    _ = Real.exp 1 * ((m + 2)! : ℝ) -
          ((m : ℝ) + 2) * (Real.exp 1 * Real.upperIncompleteGamma ((m : ℝ) + 2) 1) := by
        rw [hsum_ug]
    _ = Real.exp 1 *
          (((m + 2)! : ℝ) - Real.upperIncompleteGamma ((m : ℝ) + 2) 1 * m -
            2 * Real.upperIncompleteGamma ((m : ℝ) + 2) 1) := by ring

/-- Repaired hypergeometric identity for the upper incomplete Gamma function: for every `a > 0`
and `z ≥ 0`,
$$\Gamma(a, z) = \Gamma(a) - \frac{z^a}{a} \, {}_1F_1(a; a + 1; -z).$$ -/
theorem upperIncompleteGamma_eq_gamma_sub_generalized {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) :
    Real.upperIncompleteGamma a z =
      Real.Gamma a - (z ^ a / a) * Hypergeometric.generalized ![a] ![a + 1] (-z) := by
  rw [Real.upperIncompleteGamma_eq_gamma_sub ha z]
  congr 1
  rcases hz.eq_or_lt with rfl | hz_pos
  · rw [TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right a le_rfl, Real.zero_rpow ha.ne',
      zero_div, zero_mul]
  have ha_ne : ∀ n : ℕ, (a : ℂ) ≠ -n := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have htric_sum :=
    (Complex.hasSum_tricomiIncompleteGamma_of_ne_neg_natCast ha_ne (z : ℂ)).mul_left
      (Complex.Gamma (a : ℂ))
  have hGne : Complex.Gamma (a : ℂ) ≠ 0 := Complex.Gamma_ne_zero ha_ne
  have htric_int := Complex.tricomiIncompleteGamma_eq_integral
    (by simpa using ha : 0 < (a : ℂ).re) (z : ℂ)
  have hval : Complex.Gamma (a : ℂ) * Complex.tricomiIncompleteGamma (a : ℂ) (z : ℂ) =
      ∫ t in (0 : ℝ)..1, (t : ℂ) ^ ((a : ℂ) - 1) * Complex.exp (-((z : ℂ) * t)) := by
    rw [htric_int, mul_inv_cancel_left₀ hGne]
  rw [hval] at htric_sum
  have hreal_sum : HasSum (fun k : ℕ ↦ (-z) ^ k / ((k ! : ℝ) * (a + k)))
      (∫ t in (0 : ℝ)..1, t ^ (a - 1) * Real.exp (-(z * t))) := by
    have hre := Complex.hasSum_re htric_sum
    have hint_re : (∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ ((a : ℂ) - 1) * Complex.exp (-((z : ℂ) * t))).re =
        ∫ t in (0 : ℝ)..1, t ^ (a - 1) * Real.exp (-(z * t)) := by
      have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          (t : ℂ) ^ ((a : ℂ) - 1) * Complex.exp (-((z : ℂ) * t)) =
            ((t ^ (a - 1) * Real.exp (-(z * t)) : ℝ) : ℂ) := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        rw [show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow ht.1, Complex.ofReal_mul, Complex.ofReal_exp]
        push_cast
        rfl
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal,
        Complex.ofReal_re]
    rw [hint_re] at hre
    refine hre.congr_fun fun k ↦ ?_
    rw [← mul_assoc, mul_inv_cancel₀ hGne, one_mul]
    have hcast : (-(z : ℂ)) ^ k / ((k ! : ℂ) * ((a : ℂ) + k)) =
        (((-z) ^ k / ((k ! : ℝ) * (a + k)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have hsub : ∫ t in (0 : ℝ)..1, t ^ (a - 1) * Real.exp (-(z * t)) =
      z ^ (-a) * TauCeti.lowerIncompleteGamma a z := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hz_pos.le]
    have hch := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u)) (a := (0 : ℝ)) (b := 1) hz_pos.ne'
    simp only [mul_zero, mul_one] at hch
    have hEq : ∫ t in (0 : ℝ)..1, (z * t) ^ (a - 1) * Real.exp (-(z * t)) =
        z ^ (a - 1) * ∫ t in (0 : ℝ)..1, t ^ (a - 1) * Real.exp (-(z * t)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [Real.mul_rpow hz_pos.le ht.1]
      ring
    rw [hEq, smul_eq_mul] at hch
    have hz_a1 : z ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hz_pos _).ne'
    have h1 : ∫ t in (0 : ℝ)..1, t ^ (a - 1) * Real.exp (-(z * t)) =
        (z ^ (a - 1))⁻¹ * (z⁻¹ * ∫ u in (0 : ℝ)..z, u ^ (a - 1) * Real.exp (-u)) := by
      rw [← hch, inv_mul_cancel_left₀ hz_a1]
    rw [h1, ← mul_assoc]
    congr 1
    rw [← Real.rpow_neg hz_pos.le, ← Real.rpow_neg_one z, ← Real.rpow_add hz_pos]
    congr 1
    ring
  have hlow : TauCeti.lowerIncompleteGamma a z =
      z ^ a * ∑' k : ℕ, (-z) ^ k / ((k ! : ℝ) * (a + k)) := by
    rw [hreal_sum.tsum_eq, hsub, ← mul_assoc, ← Real.rpow_add hz_pos, add_neg_cancel,
      Real.rpow_zero, one_mul]
  rw [hlow, Hypergeometric.generalized_def, div_mul_eq_mul_div, mul_div_assoc, ← tsum_div_const]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero]
  have hden : (ascPochhammer ℝ k).eval (a + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero k (fun i _ ↦ by positivity)
  have hpoch : (ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval (a + 1) = a / (a + k) := by
    have h1 : (ascPochhammer ℝ (k + 1)).eval a = (ascPochhammer ℝ k).eval a * (a + k) :=
      ascPochhammer_succ_eval k a
    have h2 : (ascPochhammer ℝ (k + 1)).eval a = a * (ascPochhammer ℝ k).eval (a + 1) :=
      Hypergeometric.ascPochhammer_eval_succ_left k a
    rw [div_eq_div_iff hden (by positivity)]
    linear_combination h1.symm.trans h2
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hak : a + (k : ℝ) ≠ 0 := by positivity
  calc (-z) ^ k / ((k ! : ℝ) * (a + k))
      = (a / (a + k)) * (-z) ^ k / (k ! : ℝ) / a := by field_simp [ha.ne', hkf, hak]
    _ = ((ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval (a + 1)) * (-z) ^ k /
          (k ! : ℝ) / a := by rw [hpoch]
    _ = (ascPochhammer ℝ k).eval a / ((k ! : ℝ) * (ascPochhammer ℝ k).eval (a + 1)) * (-z) ^ k /
          a := by field_simp [hkf, hden]
    _ = (ascPochhammer ℝ k).eval a * (-z) ^ k /
          ((k ! : ℝ) * (ascPochhammer ℝ k).eval (a + 1)) / a := by ring

/-- Counterexample showing that replacing $\Gamma(a)$ by $\Gamma(z)$ in the incomplete Gamma
formula fails at $a = 3, z = 1$ (since $\Gamma(3) = 2 \neq 1 = \Gamma(1)$). -/
theorem eq1351_gamma_z_typo_ne :
    Real.upperIncompleteGamma 3 1 ≠
      Real.Gamma 1 -
        ((1 : ℝ) ^ (3 : ℝ) / 3) * Hypergeometric.generalized ![(3 : ℝ)] ![3 + 1] (-1) := by
  rw [upperIncompleteGamma_eq_gamma_sub_generalized (by norm_num) zero_le_one]
  intro h
  have hG : Real.Gamma 3 = Real.Gamma 1 := by linarith
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hG3, Real.Gamma_one] at hG
  norm_num at hG

private lemma hasSum_inv_succ_mul_succ_factorial :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℝ)) * ((k + 1)! : ℝ)))
      (Real.cauchyExpIntegral 1 - Real.eulerMascheroniConstant) := by
  have hEi : Real.cauchyExpIntegral 1 - Real.eulerMascheroniConstant =
      Real.expIntegralSeries 1 := by
    rw [Real.cauchyExpIntegral_of_ne_zero one_ne_zero, abs_one, Real.log_one]
    ring
  rw [hEi]
  refine (Real.hasSum_expIntegralSeries 1).congr_fun fun k ↦ ?_
  simp

/-- **Headline Theorem 2 (`HasSum` form)**:
$$\sum_{m=0}^\infty \frac{{}_1F_1(1; m + 3; 1)}{(m + 1)(m + 2)} = \mathrm{Ei}(1) - \gamma.$$ -/
theorem hasSum_zetaFOne :
    HasSum
      (fun m : ℕ ↦
        Hypergeometric.generalized ![(1 : ℝ)] ![(m : ℝ) + 3] 1 / (((m + 1 : ℝ)) * (m + 2)))
      (Real.cauchyExpIntegral 1 - Real.eulerMascheroniConstant) := by
  have hS := hasSum_inv_succ_mul_succ_factorial
  have habs : Summable (fun k : ℕ ↦ |(1 : ℝ)| / (((k + 1 : ℝ)) * ((k + 1)! : ℝ))) := by
    simpa only [abs_one] using hS.summable
  refine (hasSum_tsum_mul_factorial_div (fun _ ↦ 1)
    (Real.cauchyExpIntegral 1 - Real.eulerMascheroniConstant) habs hS).congr_fun fun m ↦ ?_
  rw [Hypergeometric.generalized_def, ← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, ascPochhammer_eval_one_real, one_pow, mul_one, one_mul]
  rw [div_div, ← inv_ascPochhammer_nat_add_three_div m k]
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [mul_assoc (k ! : ℝ)]
  conv_lhs => arg 1; rw [← mul_one (k ! : ℝ)]
  rw [mul_div_mul_left _ _ hkf, one_div]

/-- **Headline Theorem 2**: $\zeta^F(1) = \mathrm{Ei}(1) - \gamma$. -/
theorem zetaFOne_eq : zetaFOne = Real.cauchyExpIntegral 1 - Real.eulerMascheroniConstant :=
  hasSum_zetaFOne.tsum_eq

private lemma tsum_tail_le_two_mul_first {f : ℕ → ℝ} {N : ℕ}
    (hf_sum : Summable f) (hstep : ∀ j : ℕ, f (j + N) ≤ f N * (1 / 2 : ℝ) ^ j) :
    (∑' k : ℕ, f (k + N)) ≤ 2 * f N := by
  have hgeom : HasSum (fun j : ℕ ↦ f N * (1 / 2 : ℝ) ^ j) (2 * f N) := by
    simpa only [show f N * (1 - 1 / 2 : ℝ)⁻¹ = 2 * f N by ring] using
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (f N)
  rw [← hgeom.tsum_eq]
  exact ((summable_nat_add_iff N).mpr hf_sum).tsum_le_tsum hstep hgeom.summable

private lemma two_pow_mul_factorial_le (N j : ℕ) (hN : 2 ≤ N) :
    2 ^ j * N ! ≤ (j + N)! := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', show j + 1 + N = (j + N) + 1 by omega, Nat.factorial_succ, mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

/-- Verified numerical enclosure $1.27958 < \zeta^F(0) < 1.27959$. -/
theorem zetaFZero_bounds : (1.27958 : ℝ) < zetaFZero ∧ zetaFZero < 1.27959 := by
  rw [zetaFZero_eq, ← hasSum_inv_succ_factorial_sq.tsum_eq]
  let f : ℕ → ℝ := fun k ↦ (1 : ℝ) / (((k + 1)! : ℝ) ^ 2)
  have hf_sum : Summable f := hasSum_inv_succ_factorial_sq.summable
  have hpart : ∑ k ∈ range 6, f k = 663337 / 518400 := by
    norm_num [f, Finset.sum_range_succ, Nat.factorial]
  have htail_pos : 0 ≤ ∑' k : ℕ, f (k + 6) := tsum_nonneg fun _ ↦ by dsimp [f]; positivity
  have htail_le : (∑' k : ℕ, f (k + 6)) ≤ 2 * f 6 := by
    refine tsum_tail_le_two_mul_first hf_sum fun j ↦ ?_
    dsimp [f]
    have hfac : (2 : ℝ) ^ j * ((7 ! : ℕ) : ℝ) ≤ (((j + 7)! : ℕ) : ℝ) := by
      exact_mod_cast two_pow_mul_factorial_le 7 j (by omega)
    have hsq : ((2 : ℝ) ^ j) * ((7 ! : ℕ) : ℝ) ^ 2 ≤ (((j + 7)! : ℕ) : ℝ) ^ 2 := by
      have h1 : ((2 : ℝ) ^ j) ^ 2 * ((7 ! : ℕ) : ℝ) ^ 2 ≤ (((j + 7)! : ℕ) : ℝ) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hfac 2
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      nlinarith [sq_nonneg ((7 ! : ℕ) : ℝ)]
    rw [one_div_pow, one_div_mul_one_div, mul_comm (((7 ! : ℕ) : ℝ) ^ 2)]
    exact one_div_le_one_div_of_le (by positivity) hsq
  have hf6 : f 6 = 1 / 25401600 := by norm_num [f, Nat.factorial]
  rw [hf6] at htail_le
  have hsum_eq : ∑' k : ℕ, f k = 663337 / 518400 + ∑' k : ℕ, f (k + 6) := by
    rw [← hpart, hf_sum.sum_add_tsum_nat_add 6]
  change (1.27958 : ℝ) < ∑' k : ℕ, f k ∧ ∑' k : ℕ, f k < 1.27959
  rw [hsum_eq]
  constructor <;> linarith

/-- Verified numerical enclosure $0.7814 < \zeta^F(0)^{-1} < 0.7816$. -/
theorem zetaFZero_inv_bounds : (0.7814 : ℝ) < zetaFZero⁻¹ ∧ zetaFZero⁻¹ < 0.7816 := by
  obtain ⟨hlo, hhi⟩ := zetaFZero_bounds
  have hpos : 0 < zetaFZero := by linarith
  constructor
  · rw [← one_div, lt_div_iff₀ hpos]; linarith
  · rw [inv_lt_iff_one_lt_mul₀ hpos]; linarith

/-- Verified numerical enclosure $1.31790 < \zeta^F(1) < 1.31791$. -/
theorem zetaFOne_bounds : (1.31790 : ℝ) < zetaFOne ∧ zetaFOne < 1.31791 := by
  rw [zetaFOne_eq, ← hasSum_inv_succ_mul_succ_factorial.tsum_eq]
  let f : ℕ → ℝ := fun k ↦ (1 : ℝ) / (((k + 1 : ℝ)) * ((k + 1)! : ℝ))
  have hf_sum : Summable f := hasSum_inv_succ_mul_succ_factorial.summable
  have hpart : ∑ k ∈ range 9, f k = 1205165611 / 914457600 := by
    norm_num [f, Finset.sum_range_succ, Nat.factorial]
  have htail_pos : 0 ≤ ∑' k : ℕ, f (k + 9) := tsum_nonneg fun _ ↦ by dsimp [f]; positivity
  have htail_le : (∑' k : ℕ, f (k + 9)) ≤ 2 * f 9 := by
    refine tsum_tail_le_two_mul_first hf_sum fun j ↦ ?_
    dsimp [f]
    have hfac : (2 : ℝ) ^ j * ((10 ! : ℕ) : ℝ) ≤ (((j + 10)! : ℕ) : ℝ) := by
      exact_mod_cast two_pow_mul_factorial_le 10 j (by omega)
    have hlin : (10 : ℝ) ≤ (j : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hprod : (10 : ℝ) * ((10 ! : ℕ) : ℝ) * (2 : ℝ) ^ j ≤
        ((j : ℝ) + 10) * (((j + 10)! : ℕ) : ℝ) := by
      calc (10 : ℝ) * ((10 ! : ℕ) : ℝ) * (2 : ℝ) ^ j
          = (10 : ℝ) * ((2 : ℝ) ^ j * ((10 ! : ℕ) : ℝ)) := by ring
        _ ≤ ((j : ℝ) + 10) * (((j + 10)! : ℕ) : ℝ) :=
          mul_le_mul hlin hfac (by positivity) (by positivity)
    rw [show ((j + 9 : ℕ) : ℝ) + 1 = (j : ℝ) + 10 by push_cast; ring,
      show j + 9 + 1 = j + 10 by omega, show (9 : ℝ) + 1 = 10 by norm_num,
      one_div_pow, one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) hprod
  have hf9 : f 9 = 1 / 36288000 := by
    norm_num [f, Nat.factorial_succ, Nat.factorial_zero]
  rw [hf9] at htail_le
  have hsum_eq : ∑' k : ℕ, f k = 1205165611 / 914457600 + ∑' k : ℕ, f (k + 9) := by
    rw [← hpart, hf_sum.sum_add_tsum_nat_add 9]
  change (1.31790 : ℝ) < ∑' k : ℕ, f k ∧ ∑' k : ℕ, f k < 1.31791
  rw [hsum_eq]
  constructor <;> linarith

/-- Verified numerical enclosure $0.7587 < \zeta^F(1)^{-1} < 0.7589$. -/
theorem zetaFOne_inv_bounds : (0.7587 : ℝ) < zetaFOne⁻¹ ∧ zetaFOne⁻¹ < 0.7589 := by
  obtain ⟨hlo, hhi⟩ := zetaFOne_bounds
  have hpos : 0 < zetaFOne := by linarith
  constructor
  · rw [← one_div, lt_div_iff₀ hpos]; linarith
  · rw [inv_lt_iff_one_lt_mul₀ hpos]; linarith

/-- Separation between the hypergeometrically continued constant $\zeta^F(0) = I_0(2) - 1$ and
the classical analytic continuation $\zeta(0) = -1/2$. -/
theorem zetaFZero_ne_riemannZeta_zero_re : zetaFZero ≠ (riemannZeta 0).re := by
  rw [riemannZeta_zero]
  have hre : ((-1 / 2 : ℂ)).re = -1 / 2 := by norm_num
  rw [hre]
  linarith [zetaFZero_bounds.1]

end TwoNewZetaConstants

/-! ### 2. $\zeta^F(1) \to \zeta^F(2)$ and $\mathrm{Li}_1^F(t) \to \mathrm{Li}_2^F(t)$ -/
section ZetaTwoAndLiTwo

/-- Evaluation of the Gaussian hypergeometric summand at $t = 1$:
$${}_2F_1(1, 1; m + 3; 1) = \frac{m + 2}{m + 1}.$$ -/
theorem generalized_one_one_nat_add_three_one (m : ℕ) :
    Hypergeometric.generalized ![(1 : ℝ), 1] ![(m : ℝ) + 3] 1 =
      ((m : ℝ) + 2) / ((m : ℝ) + 1) := by
  have hsum := (hasSum_factorial_div_add_two m).mul_left ((m + 2)! : ℝ)
  have hval : ((m + 2)! : ℝ) * (1 / (((m + 1 : ℝ)) * ((m + 1)! : ℝ))) =
      ((m : ℝ) + 2) / ((m : ℝ) + 1) := by
    have hfac : ((m + 2)! : ℝ) = ((m : ℝ) + 2) * ((m + 1)! : ℝ) := by
      rw [Nat.factorial_succ (m + 1)]; push_cast; ring
    have hmf : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [hfac]
    field_simp [hmf, hm1]
  rw [hval] at hsum
  rw [Hypergeometric.generalized_def, ← hsum.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ascPochhammer_eval_one_real, one_pow,
    mul_one]
  have hpoch := ascPochhammer_eval_nat_add_one (m + 2) k
  have hcast : (((m + 2 : ℕ) : ℝ) + 1) = (m : ℝ) + 3 := by push_cast; ring
  rw [hcast] at hpoch
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmkf : ((m + 2 + k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpne : (ascPochhammer ℝ k).eval ((m : ℝ) + 3) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hpoch; exact hmkf hpoch.symm
  rw [show k + m + 2 = m + 2 + k by omega, ← hpoch]
  field_simp [hkf, hpne]

/-- Continuation $\zeta^F(1) \to \zeta^F(2)$:
$$\sum_{m=0}^\infty \frac{{}_2F_1(1, 1; m + 3; 1)}{(m + 1)(m + 2)} = \frac{\pi^2}{6}.$$ -/
theorem hasSum_zetaFTwo :
    HasSum
      (fun m : ℕ ↦
        Hypergeometric.generalized ![(1 : ℝ), 1] ![(m : ℝ) + 3] 1 / (((m + 1 : ℝ)) * (m + 2)))
      (Real.pi ^ 2 / 6) := by
  have hbasel : HasSum (fun m : ℕ ↦ (1 : ℝ) / (((m + 1 : ℝ) ^ 2))) (Real.pi ^ 2 / 6) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa only [Finset.sum_range_one, Nat.cast_zero, zero_pow two_ne_zero, div_zero, sub_zero]
      using hshift.congr_fun fun m ↦ by push_cast; ring
  refine hbasel.congr_fun fun m ↦ ?_
  rw [generalized_one_one_nat_add_three_one]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hm1, hm2]

/-- The $m$-th summand $r_2(m, t) = \frac{{}_2F_1(1, 1; m + 3; t)}{(m + 1)(m + 2)}$ in the
hypergeometric continuation of $\mathrm{Li}_2^F(t) / t$. -/
noncomputable def r2Term (m : ℕ) (t : ℝ) : ℝ :=
  Hypergeometric.generalized ![(1 : ℝ), 1] ![(m : ℝ) + 3] t / (((m + 1 : ℝ)) * (m + 2))

/-- Definitional unfolding of `r2Term`. -/
theorem r2Term_def (m : ℕ) (t : ℝ) :
    r2Term m t =
      Hypergeometric.generalized ![(1 : ℝ), 1] ![(m : ℝ) + 3] t /
        (((m + 1 : ℝ)) * (m + 2)) := rfl

/-- Evaluation of `r2Term` at $t = 0$. -/
@[simp, grind =]
theorem r2Term_zero_right (m : ℕ) : r2Term m 0 = 1 / (((m + 1 : ℝ)) * (m + 2)) := by
  rw [r2Term_def, Hypergeometric.generalized_zero]

private lemma sum_alternating_choose_div (d : ℕ) {x : ℝ} (hx : ∀ i ≤ d, x + (i : ℝ) ≠ 0) :
    ∑ i ∈ range (d + 1), (-1 : ℝ) ^ i * (d.choose i : ℝ) / (x + (i : ℝ)) =
      (d ! : ℝ) / (ascPochhammer ℝ (d + 1)).eval x := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    have hx0 : ∀ i ≤ d, x + (i : ℝ) ≠ 0 := fun i hi ↦ hx i (by omega)
    have hx1 : ∀ i ≤ d, (x + 1) + (i : ℝ) ≠ 0 := fun i hi ↦ by
      simpa [add_assoc, add_comm (1 : ℝ)] using hx (i + 1) (by omega)
    have hsplit : ∑ i ∈ range (d + 2), (-1 : ℝ) ^ i * ((d + 1).choose i : ℝ) / (x + (i : ℝ)) =
        (∑ i ∈ range (d + 1), (-1 : ℝ) ^ i * (d.choose i : ℝ) / (x + (i : ℝ))) -
          ∑ i ∈ range (d + 1), (-1 : ℝ) ^ i * (d.choose i : ℝ) / ((x + 1) + (i : ℝ)) := by
      rw [sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.cast_zero, add_zero]
      have hterm : ∀ i ∈ range (d + 1),
          (-1 : ℝ) ^ (i + 1) * ((d + 1).choose (i + 1) : ℝ) / (x + ((i + 1 : ℕ) : ℝ)) =
            (-1 : ℝ) ^ (i + 1) * (d.choose (i + 1) : ℝ) / (x + ((i + 1 : ℕ) : ℝ)) -
              (-1 : ℝ) ^ i * (d.choose i : ℝ) / ((x + 1) + (i : ℝ)) := by
        intro i _
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ (-1 : ℝ)]
        have hden : x + ((i + 1 : ℕ) : ℝ) = (x + 1) + (i : ℝ) := by push_cast; ring
        rw [hden]
        ring
      rw [Finset.sum_congr rfl hterm, sum_sub_distrib]
      have hshift : (1 : ℝ) / x +
          ∑ i ∈ range (d + 1),
            (-1 : ℝ) ^ (i + 1) * (d.choose (i + 1) : ℝ) / (x + ((i + 1 : ℕ) : ℝ)) =
          ∑ i ∈ range (d + 1), (-1 : ℝ) ^ i * (d.choose i : ℝ) / (x + (i : ℝ)) := by
        rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d), Nat.cast_zero,
          mul_zero, zero_div, add_zero]
        conv_rhs => rw [sum_range_succ']
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero,
          add_zero, one_div]
        rw [add_comm]
      linarith
    rw [hsplit, ih hx0, ih hx1]
    have hp1 : (ascPochhammer ℝ (d + 2)).eval x =
        (ascPochhammer ℝ (d + 1)).eval x * (x + ((d + 1 : ℕ) : ℝ)) :=
      ascPochhammer_succ_eval (d + 1) x
    have hp2 : (ascPochhammer ℝ (d + 2)).eval x = x * (ascPochhammer ℝ (d + 1)).eval (x + 1) :=
      Hypergeometric.ascPochhammer_eval_succ_left (d + 1) x
    have hne0 : (ascPochhammer ℝ (d + 1)).eval x ≠ 0 :=
      ascPochhammer_eval_ne_zero (d + 1) (fun i hi ↦ hx0 i (by omega))
    have hne1 : (ascPochhammer ℝ (d + 1)).eval (x + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero (d + 1) (fun i hi ↦ hx1 i (by omega))
    have hne2 : (ascPochhammer ℝ (d + 2)).eval x ≠ 0 := by
      rw [hp1]
      exact mul_ne_zero hne0 (hx (d + 1) le_rfl)
    have hfac : ((d + 1)! : ℝ) = ((d : ℝ) + 1) * (d ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [div_sub_div _ _ hne0 hne1, div_eq_div_iff (mul_ne_zero hne0 hne1) hne2, hfac]
    have hdiff : (ascPochhammer ℝ (d + 1)).eval (x + 1) - (ascPochhammer ℝ (d + 1)).eval x =
        ((d : ℝ) + 1) * (ascPochhammer ℝ (d + 1)).eval x *
          (ascPochhammer ℝ (d + 1)).eval (x + 1) / (ascPochhammer ℝ (d + 2)).eval x := by
      rw [eq_div_iff hne2]
      have hsub : (ascPochhammer ℝ (d + 2)).eval x * (ascPochhammer ℝ (d + 1)).eval (x + 1) -
          (ascPochhammer ℝ (d + 2)).eval x * (ascPochhammer ℝ (d + 1)).eval x =
          ((x + ((d + 1 : ℕ) : ℝ)) - x) * (ascPochhammer ℝ (d + 1)).eval x *
            (ascPochhammer ℝ (d + 1)).eval (x + 1) := by
        calc (ascPochhammer ℝ (d + 2)).eval x * (ascPochhammer ℝ (d + 1)).eval (x + 1) -
              (ascPochhammer ℝ (d + 2)).eval x * (ascPochhammer ℝ (d + 1)).eval x
            = (ascPochhammer ℝ (d + 1)).eval x * (x + ((d + 1 : ℕ) : ℝ)) *
                (ascPochhammer ℝ (d + 1)).eval (x + 1) -
              x * (ascPochhammer ℝ (d + 1)).eval (x + 1) * (ascPochhammer ℝ (d + 1)).eval x := by
              conv_lhs => arg 1; rw [hp1]
              conv_lhs => arg 2; rw [hp2]
          _ = ((x + ((d + 1 : ℕ) : ℝ)) - x) * (ascPochhammer ℝ (d + 1)).eval x *
                (ascPochhammer ℝ (d + 1)).eval (x + 1) := by ring
      have hxsub : (x + ((d + 1 : ℕ) : ℝ)) - x = (d : ℝ) + 1 := by push_cast; ring
      rw [hxsub] at hsub
      linear_combination hsub
    have hmul := congrArg (· * (ascPochhammer ℝ (d + 2)).eval x) hdiff
    rw [div_mul_cancel₀ _ hne2] at hmul
    linear_combination (d ! : ℝ) * hmul

private lemma sum_alternating_choose_div_sub (d : ℕ) :
    ∀ n < d,
      ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (d.choose j : ℝ) / ((n - j + 1 : ℕ) : ℝ) =
        (-1 : ℝ) ^ n * (d.choose (n + 1) : ℝ) *
          ((harmonic d : ℝ) - (harmonic (d - 1 - n) : ℝ)) := by
  induction d with
  | zero => intro n hn; omega
  | succ d ih =>
    intro n hn
    cases n with
    | zero =>
      simp only [Nat.zero_add, range_one, sum_singleton, pow_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one, Nat.sub_zero, div_one, Nat.choose_one_right, one_mul,
        Nat.add_sub_cancel]
      rw [harmonic_succ]
      push_cast
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hd1]
      ring
    | succ k =>
      have hpascal :
          ∑ j ∈ range (k + 2), (-1 : ℝ) ^ j * ((d + 1).choose j : ℝ) /
              ((k + 1 - j + 1 : ℕ) : ℝ) =
            (∑ j ∈ range (k + 2), (-1 : ℝ) ^ j * (d.choose j : ℝ) /
                ((k + 1 - j + 1 : ℕ) : ℝ)) -
              ∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * (d.choose j : ℝ) /
                ((k - j + 1 : ℕ) : ℝ) := by
        rw [sum_range_succ']
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        have hterm : ∀ j ∈ range (k + 1),
            (-1 : ℝ) ^ (j + 1) * ((d + 1).choose (j + 1) : ℝ) /
                ((k + 1 - (j + 1) + 1 : ℕ) : ℝ) =
              (-1 : ℝ) ^ (j + 1) * (d.choose (j + 1) : ℝ) /
                  ((k + 1 - (j + 1) + 1 : ℕ) : ℝ) -
                (-1 : ℝ) ^ j * (d.choose j : ℝ) / ((k - j + 1 : ℕ) : ℝ) := by
          intro j _
          rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ (-1 : ℝ),
            show k + 1 - (j + 1) + 1 = k - j + 1 by omega]
          ring
        rw [Finset.sum_congr rfl hterm, sum_sub_distrib]
        have hleft :
            (1 : ℝ) / ((k + 1 + 1 : ℕ) : ℝ) +
              ∑ j ∈ range (k + 1),
                (-1 : ℝ) ^ (j + 1) * (d.choose (j + 1) : ℝ) /
                  ((k + 1 - (j + 1) + 1 : ℕ) : ℝ) =
            ∑ j ∈ range (k + 2),
              (-1 : ℝ) ^ j * (d.choose j : ℝ) / ((k + 1 - j + 1 : ℕ) : ℝ) := by
          conv_rhs => rw [sum_range_succ']
          simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
            one_div]
          rw [add_comm]
        linarith
      rw [hpascal]
      by_cases hk : k + 1 < d
      · rw [ih (k + 1) hk, ih k (by omega)]
        have hch1 : ((d + 1).choose (k + 2) : ℝ) =
            (d.choose (k + 2) : ℝ) + (d.choose (k + 1) : ℝ) := by
          rw [Nat.choose_succ_succ, Nat.cast_add]; ring
        have hch2 : ((k + 2 : ℝ)) * ((d + 1).choose (k + 2) : ℝ) =
            ((d : ℝ) + 1) * (d.choose (k + 1) : ℝ) := by
          have := Nat.add_one_mul_choose_eq d (k + 1)
          have hcast : (((d + 1) * d.choose (k + 1) : ℕ) : ℝ) =
              (((d + 1).choose (k + 2) * (k + 2) : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at hcast
          linarith
        have hH1 : (harmonic (d + 1) : ℝ) = (harmonic d : ℝ) + 1 / ((d : ℝ) + 1) := by
          rw [harmonic_succ]; push_cast; rw [one_div]
        have hsub_eq : d + 1 - 1 - (k + 1) = d - 1 - k := by omega
        have hsub_succ : d - 1 - k = (d - 1 - (k + 1)) + 1 := by omega
        have hH2 : (harmonic (d - 1 - k) : ℝ) =
            (harmonic (d - 1 - (k + 1)) : ℝ) + 1 / ((d - 1 - k : ℕ) : ℝ) := by
          rw [hsub_succ, harmonic_succ]
          push_cast
          ring
        have hd_sub : ((d - 1 - k : ℕ) : ℝ) = (d : ℝ) - ((k : ℝ) + 1) := by
          have hnat : (d - 1 - k) + (k + 1) = d := by omega
          have hcast : ((d - 1 - k : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) = (d : ℝ) := by
            exact_mod_cast hnat
          push_cast at hcast
          linarith
        have hden1 : (d : ℝ) + 1 ≠ 0 := by positivity
        have hden2 : (d : ℝ) - ((k : ℝ) + 1) ≠ 0 := by
          have : (k : ℝ) + 1 < (d : ℝ) := by exact_mod_cast hk
          linarith
        rw [hsub_eq, hH1, hH2, hd_sub, pow_succ (-1 : ℝ)]
        have hkey : ((d + 1).choose (k + 2) : ℝ) *
              (1 / ((d : ℝ) + 1) - 1 / ((d : ℝ) - ((k : ℝ) + 1))) =
            -(d.choose (k + 1) : ℝ) / ((d : ℝ) - ((k : ℝ) + 1)) := by
          field_simp [hden1, hden2]
          linear_combination -hch2
        have hgoal :
            (d.choose (k + 2) : ℝ) * ((harmonic d : ℝ) - (harmonic (d - 1 - (k + 1)) : ℝ)) +
              (d.choose (k + 1) : ℝ) *
                ((harmonic d : ℝ) - ((harmonic (d - 1 - (k + 1)) : ℝ) +
                  1 / ((d : ℝ) - ((k : ℝ) + 1)))) =
            ((d + 1).choose (k + 2) : ℝ) *
              (((harmonic d : ℝ) + 1 / ((d : ℝ) + 1)) -
                ((harmonic (d - 1 - (k + 1)) : ℝ) + 1 / ((d : ℝ) - ((k : ℝ) + 1)))) := by
          linear_combination -hch1 * ((harmonic d : ℝ) - (harmonic (d - 1 - (k + 1)) : ℝ)) - hkey
        linear_combination (-1 : ℝ) ^ k * (-hgoal)
      · have hkd : k + 1 = d := by omega
        have hdiag :
            ∑ j ∈ range (d + 1), (-1 : ℝ) ^ j * (d.choose j : ℝ) / ((d - j + 1 : ℕ) : ℝ) =
              (-1 : ℝ) ^ d / ((d : ℝ) + 1) := by
          have hrev :
              ∑ j ∈ range (d + 1), (-1 : ℝ) ^ j * (d.choose j : ℝ) / ((d - j + 1 : ℕ) : ℝ) =
                (-1 : ℝ) ^ d *
                  ∑ i ∈ range (d + 1), (-1 : ℝ) ^ i * (d.choose i : ℝ) / ((1 : ℝ) + (i : ℝ)) := by
            rw [Finset.mul_sum, ← Finset.sum_range_reflect]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [show d + 1 - 1 - j = d - j by omega, Nat.choose_symm hjd,
              show d - (d - j) + 1 = 1 + j by omega]
            have hpow : (-1 : ℝ) ^ (d - j) = (-1 : ℝ) ^ d * (-1 : ℝ) ^ j := by
              rw [← pow_add, show d + j = 2 * j + (d - j) by omega, pow_add, pow_mul]
              norm_num
            rw [hpow]
            push_cast
            ring
          rw [hrev, sum_alternating_choose_div d (fun i _ ↦ by positivity),
            ascPochhammer_eval_one_real (d + 1), Nat.factorial_succ]
          have hdf : (d ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
          have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
          push_cast
          field_simp [hdf, hd1]
        have hdiag' :
            ∑ j ∈ range (k + 2), (-1 : ℝ) ^ j * (d.choose j : ℝ) / ((k + 1 - j + 1 : ℕ) : ℝ) =
              (-1 : ℝ) ^ d / ((d : ℝ) + 1) := by
          rwa [show k + 2 = d + 1 by omega, hkd]
        have hklt : k < d := by omega
        rw [hdiag', ih k hklt]
        have hk_sub : d - 1 - k = 0 := by omega
        have hd_sub : d + 1 - 1 - (k + 1) = 0 := by omega
        have hch_k : d.choose (k + 1) = 1 := by rw [hkd, Nat.choose_self]
        have hch_d : (d + 1).choose (k + 2) = 1 := by
          rw [show k + 2 = d + 1 by omega, Nat.choose_self]
        rw [hk_sub, hd_sub, hch_k, hch_d, harmonic_zero, Rat.cast_zero, sub_zero,
          harmonic_succ, Nat.cast_one, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
          show (-1 : ℝ) ^ d = (-1 : ℝ) ^ (k + 1) by rw [hkd], pow_succ (-1 : ℝ)]
        push_cast
        have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hd1]
        ring

private lemma r2Term_mul_pow_eq (m : ℕ) {t : ℝ} (ht0 : t ≠ 0) (ht1 : |t| < 1) :
    ((m : ℝ) + 1) * t ^ (m + 1) * r2Term m t =
      (∑ n ∈ range (m + 1),
        (-1 : ℝ) ^ (m + n + 1) * ((m + 1).choose (n + 1) : ℝ) *
          ((harmonic (m - n) : ℝ) - (harmonic (m + 1) : ℝ)) * t ^ n) -
        (t - 1) ^ (m + 1) * t⁻¹ * Real.log (1 - t) := by
  have hlog : HasSum (fun r : ℕ ↦ t ^ r / ((r : ℝ) + 1)) (-(t⁻¹ * Real.log (1 - t))) := by
    have h : HasSum (fun r : ℕ ↦ t⁻¹ * (t ^ (r + 1) / ((r : ℝ) + 1)))
        (-(t⁻¹ * Real.log (1 - t))) := by
      simpa only [mul_neg] using (Real.hasSum_pow_div_log_of_abs_lt_one ht1).mul_left t⁻¹
    refine h.congr_fun fun r ↦ ?_
    rw [pow_succ', ← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
  have hbinom : (t - 1) ^ (m + 1) =
      ∑ j ∈ range (m + 2), (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) * t ^ j := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hterm_hasSum : ∀ j ∈ range (m + 2),
      HasSum
        (fun k : ℕ ↦
          (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) *
            (t ^ (m + 1 + k) / (((m + 1 - j + k : ℕ) : ℝ) + 1)))
        ((-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) *
          (t ^ j * (-(t⁻¹ * Real.log (1 - t))) -
            ∑ r ∈ range (m + 1 - j), t ^ (j + r) / ((r : ℝ) + 1))) := by
    intro j hj
    have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hmul := (hlog.mul_left (t ^ j)).congr_fun fun r ↦ by
      rw [mul_div_assoc', ← pow_add]
    have hshift := (hasSum_nat_add_iff' (m + 1 - j)).mpr hmul
    refine (hshift.mul_left ((-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ))).congr_fun fun k ↦ ?_
    rw [show j + (k + (m + 1 - j)) = m + 1 + k by omega,
      show k + (m + 1 - j) = m + 1 - j + k by omega]
  have hsum_all := hasSum_sum hterm_hasSum
  have hfin_eq :
      ∑ j ∈ range (m + 2),
        (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) *
          ∑ r ∈ range (m + 1 - j), t ^ (j + r) / ((r : ℝ) + 1) =
        ∑ n ∈ range (m + 1),
          ((-1 : ℝ) ^ (m + n + 1) * ((m + 1).choose (n + 1) : ℝ) *
            ((harmonic (m + 1) : ℝ) - (harmonic (m - n) : ℝ))) * t ^ n := by
    have hswap :
        ∑ j ∈ range (m + 2),
          (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) *
            ∑ r ∈ range (m + 1 - j), t ^ (j + r) / ((r : ℝ) + 1) =
          ∑ n ∈ range (m + 1),
            (∑ j ∈ range (n + 1),
              (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) / ((n - j + 1 : ℕ) : ℝ)) * t ^ n := by
      simp_rw [Finset.mul_sum]
      have h1 :
          ∑ j ∈ range (m + 2), ∑ r ∈ range (m + 1 - j),
              (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) * (t ^ (j + r) / ((r : ℝ) + 1)) =
            ∑ j ∈ range (m + 1), ∑ r ∈ range (m + 1 - j),
              (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) * (t ^ (j + r) / ((r : ℝ) + 1)) := by
        rw [sum_range_succ]
        simp
      rw [h1]
      have h2 :
          ∑ j ∈ range (m + 1), ∑ r ∈ range (m + 1 - j),
              (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) * (t ^ (j + r) / ((r : ℝ) + 1)) =
            ∑ j ∈ range (m + 1), ∑ n ∈ Ico j (m + 1),
              (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) *
                (t ^ n / ((n - j + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 2
        rw [show j + r - j + 1 = r + 1 by omega]
        push_cast
        rfl
      rw [h2]
      have h3 :
          ∑ j ∈ range (m + 1), ∑ n ∈ Ico j (m + 1),
              (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) *
                (t ^ n / ((n - j + 1 : ℕ) : ℝ)) =
            ∑ n ∈ range (m + 1), ∑ j ∈ range (n + 1),
              (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) *
                (t ^ n / ((n - j + 1 : ℕ) : ℝ)) := by
        have hI : ∀ j ∈ range (m + 1),
            ∑ n ∈ Ico j (m + 1),
                (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) *
                  (t ^ n / ((n - j + 1 : ℕ) : ℝ)) =
              ∑ n ∈ range (m + 1),
                if j ≤ n then
                  (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) *
                    (t ^ n / ((n - j + 1 : ℕ) : ℝ))
                else 0 := by
          intro j _
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext n
          simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
          omega
        rw [Finset.sum_congr rfl hI, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnm : n < m + 1 := Finset.mem_range.mp hn
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [h3]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hswap]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnm : n < m + 1 := mem_range.mp hn
    congr 1
    have hfactor :
        ∑ j ∈ range (n + 1),
            (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) / ((n - j + 1 : ℕ) : ℝ) =
          (-1 : ℝ) ^ (m + 1) *
            ∑ j ∈ range (n + 1),
              (-1 : ℝ) ^ j * ((m + 1).choose j : ℝ) / ((n - j + 1 : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hpow : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (m + 1 - j) := by
        rw [← pow_add, show m + 1 + j = 2 * j + (m + 1 - j) by omega, pow_add, pow_mul]
        norm_num
      rw [← mul_div_assoc, ← mul_assoc, hpow]
    rw [hfactor, sum_alternating_choose_div_sub (m + 1) n hnm, show m + 1 - 1 - n = m - n by omega,
      ← mul_assoc, ← mul_assoc, ← pow_add, show m + 1 + n = m + n + 1 by omega]
  have hrhs_eq :
      ∑ j ∈ range (m + 2),
        (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) *
          (t ^ j * (-(t⁻¹ * Real.log (1 - t))) -
            ∑ r ∈ range (m + 1 - j), t ^ (j + r) / ((r : ℝ) + 1)) =
        (∑ n ∈ range (m + 1),
          (-1 : ℝ) ^ (m + n + 1) * ((m + 1).choose (n + 1) : ℝ) *
            ((harmonic (m - n) : ℝ) - (harmonic (m + 1) : ℝ)) * t ^ n) -
          (t - 1) ^ (m + 1) * t⁻¹ * Real.log (1 - t) := by
    have hsplit :
        ∑ j ∈ range (m + 2),
          (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) *
            (t ^ j * (-(t⁻¹ * Real.log (1 - t))) -
              ∑ r ∈ range (m + 1 - j), t ^ (j + r) / ((r : ℝ) + 1)) =
          (∑ j ∈ range (m + 2),
            (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) * t ^ j) *
            (-(t⁻¹ * Real.log (1 - t))) -
          ∑ j ∈ range (m + 2),
            (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) *
              ∑ r ∈ range (m + 1 - j), t ^ (j + r) / ((r : ℝ) + 1) := by
      rw [Finset.sum_mul, ← sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, ← hbinom, hfin_eq]
    have hneg :
        -(∑ n ∈ range (m + 1),
          ((-1 : ℝ) ^ (m + n + 1) * ((m + 1).choose (n + 1) : ℝ) *
            ((harmonic (m + 1) : ℝ) - (harmonic (m - n) : ℝ))) * t ^ n) =
        ∑ n ∈ range (m + 1),
          (-1 : ℝ) ^ (m + n + 1) * ((m + 1).choose (n + 1) : ℝ) *
            ((harmonic (m - n) : ℝ) - (harmonic (m + 1) : ℝ)) * t ^ n := by
      rw [← sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    linarith
  rw [hrhs_eq] at hsum_all
  rw [← hsum_all.tsum_eq, r2Term_def, Hypergeometric.generalized_def, mul_div_assoc',
    ← tsum_mul_left, ← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  have hrev :
      ∑ j ∈ range (m + 2),
          (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) *
            (t ^ (m + 1 + k) / (((m + 1 - j + k : ℕ) : ℝ) + 1)) =
        t ^ (m + 1 + k) *
          ∑ i ∈ range (m + 2),
            (-1 : ℝ) ^ i * ((m + 1).choose i : ℝ) / (((k : ℝ) + 1) + (i : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show m + 2 - 1 - j = m + 1 - j by omega, Nat.choose_symm hjle,
      show m + 1 - (m + 1 - j) = j by omega,
      show ((j + k : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + (j : ℝ) by push_cast; ring]
    ring
  rw [hrev, sum_alternating_choose_div (m + 1) (fun i _ ↦ by positivity)]
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ascPochhammer_eval_one_real]
  have hpoch1 : (ascPochhammer ℝ (m + 2)).eval ((k : ℝ) + 1) * (k ! : ℝ) = ((k + m + 2)! : ℝ) := by
    simpa [add_assoc] using ascPochhammer_eval_nat_add_one k (m + 2)
  have hpoch2 := ascPochhammer_eval_nat_add_three_mul m k
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hmkf : ((m + k + 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp1ne : (ascPochhammer ℝ (m + 2)).eval ((k : ℝ) + 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hpoch1
    rw [show k + m + 2 = m + k + 2 by omega] at hpoch1
    exact hmkf hpoch1.symm
  have hp2ne : (ascPochhammer ℝ k).eval ((m : ℝ) + 3) ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul] at hpoch2; exact hmkf hpoch2.symm
  have hfac_m1 : (((m + 1)! : ℝ)) = ((m : ℝ) + 1) * (m ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hrat :
      ((m + 1)! : ℝ) / (ascPochhammer ℝ (m + 2)).eval ((k : ℝ) + 1) =
        ((m : ℝ) + 1) * (k ! : ℝ) /
          ((ascPochhammer ℝ k).eval ((m : ℝ) + 3) * (((m + 1 : ℝ)) * (m + 2))) := by
    rw [div_eq_div_iff hp1ne (mul_ne_zero hp2ne (mul_ne_zero hm1 hm2)), hfac_m1]
    have hpoch1' :
        (ascPochhammer ℝ (m + 2)).eval ((k : ℝ) + 1) * (k ! : ℝ) = ((m + k + 2)! : ℝ) := by
      rwa [show k + m + 2 = m + k + 2 by omega] at hpoch1
    calc ((m : ℝ) + 1) * (m ! : ℝ) *
          ((ascPochhammer ℝ k).eval ((m : ℝ) + 3) * (((m + 1 : ℝ)) * (m + 2)))
        = ((m : ℝ) + 1) *
            ((ascPochhammer ℝ k).eval ((m : ℝ) + 3) * (((m + 1 : ℝ)) * (m + 2)) * (m ! : ℝ)) := by
          ring
      _ = ((m : ℝ) + 1) * ((m + k + 2)! : ℝ) := by rw [hpoch2]
      _ = ((m : ℝ) + 1) * ((ascPochhammer ℝ (m + 2)).eval ((k : ℝ) + 1) * (k ! : ℝ)) := by
          rw [hpoch1']
      _ = ((m : ℝ) + 1) * (k ! : ℝ) * (ascPochhammer ℝ (m + 2)).eval ((k : ℝ) + 1) := by ring
  rw [hrat, show t ^ (m + 1 + k) = t ^ (m + 1) * t ^ k by rw [pow_add]]
  field_simp [hkf, hp2ne, hm1, hm2]

/-- Closed-form digamma-logarithm expression for $r_2(m, t)$ on $0 < |t| < 1$:
$$r_2(m, t) =
  \frac{\sum_{n=0}^m \frac{(-1)^{n+1} \Gamma(m+2) (\psi(m-n+1) - \psi(m+2)) (-1)^m t^n}
    {\Gamma(n+2)\Gamma(m-n+1)}}{(m + 1) t^{m+1}} -
  \frac{(t - 1)^{m+1} t^{-(m+2)} \log(1 - t)}{m + 1}.$$ -/
theorem r2Term_eq_sum_digamma_sub_log (m : ℕ) {t : ℝ} (ht0 : 0 < |t|) (ht1 : |t| < 1) :
    r2Term m t =
      (∑ n ∈ range (m + 1),
        (-1 : ℝ) ^ (n + 1) * Real.Gamma (m + 2) *
          (Real.digamma (m - n + 1 : ℕ) - Real.digamma (m + 2 : ℕ)) * (-1 : ℝ) ^ m * t ^ n /
          (Real.Gamma (n + 2) * Real.Gamma (m - n + 1 : ℕ))) /
        (((m + 1 : ℝ)) * t ^ (m + 1)) -
      (t - 1) ^ (m + 1) * t ^ (-(m + 2 : ℤ)) * Real.log (1 - t) / (m + 1 : ℝ) := by
  have htne : t ≠ 0 := abs_pos.mp ht0
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have htp : t ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) htne
  have hmain := r2Term_mul_pow_eq m htne ht1
  have hsum_eq :
      ∑ n ∈ range (m + 1),
        (-1 : ℝ) ^ (n + 1) * Real.Gamma (m + 2) *
          (Real.digamma (m - n + 1 : ℕ) - Real.digamma (m + 2 : ℕ)) * (-1 : ℝ) ^ m * t ^ n /
          (Real.Gamma (n + 2) * Real.Gamma (m - n + 1 : ℕ)) =
      ∑ n ∈ range (m + 1),
        (-1 : ℝ) ^ (m + n + 1) * ((m + 1).choose (n + 1) : ℝ) *
          ((harmonic (m - n) : ℝ) - (harmonic (m + 1) : ℝ)) * t ^ n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnm : n ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hn)
    have hdig1 : Real.digamma (m - n + 1 : ℕ) =
        (harmonic (m - n) : ℝ) - Real.eulerMascheroniConstant := by
      rw [Nat.cast_add, Nat.cast_one, harmonic_eq_digamma_add_eulerMascheroni (m - n)]
      ring
    have hdig2 : Real.digamma (m + 2 : ℕ) =
        (harmonic (m + 1) : ℝ) - Real.eulerMascheroniConstant := by
      rw [show ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        harmonic_eq_digamma_add_eulerMascheroni (m + 1)]
      ring
    have hGm : Real.Gamma ((m : ℝ) + 2) = ((m + 1)! : ℝ) := by
      rw [show (m : ℝ) + 2 = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
    have hGn : Real.Gamma ((n : ℝ) + 2) = ((n + 1)! : ℝ) := by
      rw [show (n : ℝ) + 2 = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
    have hGmn : Real.Gamma ((m - n + 1 : ℕ) : ℝ) = ((m - n)! : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
    have hchoose : ((m + 1).choose (n + 1) : ℝ) * (((n + 1)! : ℝ) * ((m - n)! : ℝ)) =
        ((m + 1)! : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ m + 1 by omega)
      rw [show m + 1 - (n + 1) = m - n by omega] at h
      have hcast :
          (((m + 1).choose (n + 1) * (n + 1)! * (m - n)! : ℕ) : ℝ) = (((m + 1)! : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at hcast
      linarith
    have hden : (((n + 1)! : ℝ) * ((m - n)! : ℝ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [hdig1, hdig2, hGm, hGn, hGmn, ← hchoose, sub_sub_sub_cancel_right]
    have hpow : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m + n + 1) := by
      rw [← pow_add, show n + 1 + m = m + n + 1 by omega]
    field_simp [hden]
    linear_combination
      ((m + 1).choose (n + 1) : ℝ) * ((harmonic (m - n) : ℝ) - (harmonic (m + 1) : ℝ)) * t ^ n *
        hpow
  rw [hsum_eq]
  have hzpow : t ^ (-(m + 2 : ℤ)) = (t ^ (m + 1))⁻¹ * t⁻¹ := by
    rw [zpow_neg, show (m + 2 : ℤ) = ((m + 1 + 1 : ℕ) : ℤ) by omega, zpow_natCast, pow_succ,
      mul_inv]
  rw [hzpow]
  have hdiv := congrArg (· / (((m : ℝ) + 1) * t ^ (m + 1))) hmain
  rw [mul_div_cancel_left₀ _ (mul_ne_zero hm1 htp)] at hdiv
  rw [hdiv]
  field_simp [hm1, htp, htne]

/-- Equivalent form of `r2Term_eq_sum_digamma_sub_log` retaining the preprint's cancelling
Chebyshev exponential factor $e^{\psi(m+2)}$. -/
theorem r2Term_eq_sum_digamma_exp_psi_sub_log (m : ℕ) {t : ℝ} (ht0 : 0 < |t|) (ht1 : |t| < 1) :
    r2Term m t =
      (∑ n ∈ range (m + 1),
        (-1 : ℝ) ^ (n + 1) * Real.Gamma (m + 2) *
          (Real.digamma (m - n + 1 : ℕ) - Real.digamma (m + 2 : ℕ)) * (-1 : ℝ) ^ m *
          Real.exp (Chebyshev.psi (m + 2)) * t ^ n /
          (Real.Gamma (n + 2) * Real.Gamma (m - n + 1 : ℕ))) /
        (((m + 1 : ℝ)) * Real.exp (Chebyshev.psi (m + 2)) * t ^ (m + 1)) -
      (t - 1) ^ (m + 1) * t ^ (-(m + 2 : ℤ)) * Real.log (1 - t) / (m + 1 : ℝ) := by
  rw [r2Term_eq_sum_digamma_sub_log m ht0 ht1]
  congr 1
  have hexp : Real.exp (Chebyshev.psi (m + 2)) ≠ 0 := Real.exp_ne_zero _
  have hnum :
      ∑ n ∈ range (m + 1),
        (-1 : ℝ) ^ (n + 1) * Real.Gamma (m + 2) *
          (Real.digamma (m - n + 1 : ℕ) - Real.digamma (m + 2 : ℕ)) * (-1 : ℝ) ^ m *
          Real.exp (Chebyshev.psi (m + 2)) * t ^ n /
          (Real.Gamma (n + 2) * Real.Gamma (m - n + 1 : ℕ)) =
      Real.exp (Chebyshev.psi (m + 2)) *
        ∑ n ∈ range (m + 1),
          (-1 : ℝ) ^ (n + 1) * Real.Gamma (m + 2) *
            (Real.digamma (m - n + 1 : ℕ) - Real.digamma (m + 2 : ℕ)) * (-1 : ℝ) ^ m * t ^ n /
            (Real.Gamma (n + 2) * Real.Gamma (m - n + 1 : ℕ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hnum, show ((m + 1 : ℝ)) * Real.exp (Chebyshev.psi (m + 2)) * t ^ (m + 1) =
    Real.exp (Chebyshev.psi (m + 2)) * (((m + 1 : ℝ)) * t ^ (m + 1)) by ring,
    mul_div_mul_left _ _ hexp]

/-- Hypergeometric continuation series for $\mathrm{Li}_2(t) / t = {}_3F_2(1, 1, 1; 2, 2; t)$ on
$|t| < 1$:
$$\sum_{m=0}^\infty r_2(m, t) = {}_3F_2(1, 1, 1; 2, 2; t).$$ -/
theorem hasSum_r2Term {t : ℝ} (ht : |t| < 1) :
    HasSum (fun m : ℕ ↦ r2Term m t) (Hypergeometric.generalized ![(1 : ℝ), 1, 1] ![2, 2] t) := by
  have habs_geom : Summable (fun k : ℕ ↦ |t| ^ k) :=
    summable_geometric_of_lt_one (abs_nonneg t) ht
  have habs : Summable (fun k : ℕ ↦ |(k ! : ℝ) * t ^ k| / (((k + 1 : ℝ)) * ((k + 1)! : ℝ))) := by
    refine habs_geom.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k ! : ℝ)), abs_pow]
    have hfac : ((k + 1)! : ℝ) = (k + 1 : ℝ) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℝ) ^ 2) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [hfac, show (k + 1 : ℝ) * ((k + 1 : ℝ) * (k ! : ℝ)) = (k ! : ℝ) * ((k + 1 : ℝ) ^ 2) by ring,
      mul_div_mul_left _ _ hkf]
    exact div_le_self (by positivity) hk1
  have hsum_c : Summable (fun k : ℕ ↦ ((k ! : ℝ) * t ^ k) / (((k + 1 : ℝ)) * ((k + 1)! : ℝ))) := by
    refine Summable.of_abs ?_
    refine habs.congr fun k ↦ ?_
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℝ)) * ((k + 1)! : ℝ))]
  have hEq_F :
      Hypergeometric.generalized ![(1 : ℝ), 1, 1] ![2, 2] t =
        ∑' k : ℕ, ((k ! : ℝ) * t ^ k) / (((k + 1 : ℝ)) * ((k + 1)! : ℝ)) := by
    rw [Hypergeometric.generalized_def]
    refine tsum_congr fun k ↦ ?_
    have hvec1 : (![(1 : ℝ), 1, 1] : Fin 3 → ℝ) = constVec (1 : ℝ) 3 := by
      funext i; fin_cases i <;> rfl
    have hvec2 : (![(2 : ℝ), 2] : Fin 2 → ℝ) = constVec (2 : ℝ) 2 := by
      funext i; fin_cases i <;> rfl
    rw [hvec1, hvec2, generalizedCoeff_constOne_constTwo 2 t k]
    have hfac : ((k + 1)! : ℝ) = (k + 1 : ℝ) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    rw [hfac]
    field_simp [hkf, hk1]
  rw [hEq_F]
  refine (hasSum_tsum_mul_factorial_div (fun k ↦ (k ! : ℝ) * t ^ k) _ habs
    hsum_c.hasSum).congr_fun fun m ↦ ?_
  rw [r2Term_def, Hypergeometric.generalized_def, ← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ascPochhammer_eval_one_real]
  rw [mul_div_assoc', div_div]
  have hpoch := ascPochhammer_eval_nat_add_three_mul m k
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmkf : ((m + k + 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden : (k ! : ℝ) * (ascPochhammer ℝ k).eval ((m : ℝ) + 3) *
      (((m + 1 : ℝ)) * (m + 2)) ≠ 0 := by
    intro h0
    have h0' : (k ! : ℝ) * ((ascPochhammer ℝ k).eval ((m : ℝ) + 3) *
        (((m + 1 : ℝ)) * (m + 2)) * (m ! : ℝ)) = 0 := by
      calc (k ! : ℝ) * ((ascPochhammer ℝ k).eval ((m : ℝ) + 3) *
              (((m + 1 : ℝ)) * (m + 2)) * (m ! : ℝ))
          = ((k ! : ℝ) * (ascPochhammer ℝ k).eval ((m : ℝ) + 3) *
              (((m + 1 : ℝ)) * (m + 2))) * (m ! : ℝ) := by ring
        _ = 0 := by rw [h0, zero_mul]
    rw [hpoch] at h0'
    exact absurd h0' (mul_ne_zero hkf hmkf)
  rw [div_eq_div_iff hden hmkf, ← hpoch]
  ring

/-- Digamma-logarithm series representation of ${}_3F_2(1, 1, 1; 2, 2; t) = \mathrm{Li}_2(t)/t$
for $0 < |t| < 1$. -/
theorem hasSum_r2Term_digamma {t : ℝ} (ht0 : 0 < |t|) (ht1 : |t| < 1) :
    HasSum
      (fun m : ℕ ↦
        (∑ n ∈ range (m + 1),
          (-1 : ℝ) ^ (n + 1) * Real.Gamma (m + 2) *
            (Real.digamma (m - n + 1 : ℕ) - Real.digamma (m + 2 : ℕ)) * (-1 : ℝ) ^ m * t ^ n /
            (Real.Gamma (n + 2) * Real.Gamma (m - n + 1 : ℕ))) /
          (((m + 1 : ℝ)) * t ^ (m + 1)) -
        (t - 1) ^ (m + 1) * t ^ (-(m + 2 : ℤ)) * Real.log (1 - t) / (m + 1 : ℝ))
      (Hypergeometric.generalized ![(1 : ℝ), 1, 1] ![2, 2] t) :=
  (hasSum_r2Term ht1).congr_fun fun m ↦ (r2Term_eq_sum_digamma_sub_log m ht0 ht1).symm

/-- Counterexample to the missing outer factor $t$ in the Section 3.2.1 display
$\mathrm{Li}_2^F(t) = {}_3F_2(1, 1, 1; 2, 2; t)$: at $t = 1 / 2$,
$\mathrm{Li}_2^F(1 / 2) = \frac{1}{2} {}_3F_2(1, 1, 1; 2, 2; 1 / 2) \neq
{}_3F_2(1, 1, 1; 2, 2; 1 / 2)$. -/
theorem polylogHG_two_half_ne_generalized :
    polylogHG 2 (1 / 2 : ℂ) ≠
      Hypergeometric.generalized ![(1 : ℂ), 1, 1] ![2, 2] (1 / 2 : ℂ) := by
  have hv1 : (![(1 : ℂ), 1, 1] : Fin 3 → ℂ) = constVec (1 : ℂ) 3 := by
    funext i; fin_cases i <;> rfl
  have hv2 : (![(2 : ℂ), 2] : Fin 2 → ℂ) = constVec (2 : ℂ) 2 := by
    funext i; fin_cases i <;> rfl
  rw [polylogHG_def, hv1, hv2]
  have hsum : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k / ((k + 1 : ℝ) ^ 2)) := by
    have hg := summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    refine hg.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    exact div_le_self (by positivity)
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hF : Hypergeometric.generalized (constVec (1 : ℂ) 3) (constVec (2 : ℂ) 2) (1 / 2 : ℂ) =
      (((∑' k : ℕ, (1 / 2 : ℝ) ^ k / ((k + 1 : ℝ) ^ 2)) : ℝ) : ℂ) := by
    rw [Hypergeometric.generalized_def, Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [generalizedCoeff_constOne_constTwo]
    push_cast
    rfl
  rw [hF]
  intro heq
  have hre := congrArg Complex.re heq
  have hge : (1 : ℝ) ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k / ((k + 1 : ℝ) ^ 2) := by
    have h0 := hsum.le_tsum 0 (fun _ _ ↦ by positivity)
    simpa using h0
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  rw [hhalf] at hre
  linarith

end ZetaTwoAndLiTwo

end Papers.arxiv_1207_1126

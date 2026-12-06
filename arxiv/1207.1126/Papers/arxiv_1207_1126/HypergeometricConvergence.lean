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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Convergence Classification and General Differential Equation of Generalized Hypergeometric Series

This module formalizes the four-regime convergence classification of the generalized hypergeometric
series `_pF_q(a_1, ..., a_p; b_1, ..., b_q; t)` over `ℂ` (Appendix Section 4.1.1, Eq (118)) and
the general `(p, q)` differential equation (Appendix Section 4.1.1, Eq (119)) from the Appendix of
Stephen Crowley's preprint
*Two New Zeta Constants: Fractal String, Continued Fraction, and Hypergeometric Aspects of the
Riemann Zeta Function* (`arXiv:1207.1126v1`).

## Main declarations

- **Entire convergence (`p ≤ q`)**:
  `Papers.arxiv_1207_1126.summable_generalizedCoeff_of_le`,
  `Papers.arxiv_1207_1126.hasSum_generalizedCoeff_of_le`,
  `Papers.arxiv_1207_1126.analyticOnNhd_generalized_of_le`.
- **Unit-disk convergence (`p = q + 1`, `‖t‖ < 1`)**:
  `Papers.arxiv_1207_1126.summable_generalizedCoeff_succ_of_norm_lt_one`,
  `Papers.arxiv_1207_1126.hasSum_generalizedCoeff_succ_of_norm_lt_one`.
- **Unit-circle convergence (`p = q + 1`, `‖t‖ = 1`, `0 < Re(bal)`)**:
  `Papers.arxiv_1207_1126.summable_norm_generalizedCoeff_of_norm_eq_one`,
  `Papers.arxiv_1207_1126.summable_generalizedCoeff_of_norm_eq_one`,
  `Papers.arxiv_1207_1126.summable_norm_generalizedCoeff_of_norm_eq_one_of_one_le_re`,
  `Papers.arxiv_1207_1126.not_summable_generalizedCoeff_one_of_balanceExcess_zero`.
- **Supercritical regime (`p > q + 1`) and terminating counterexample**:
  `Papers.arxiv_1207_1126.summable_generalizedCoeff_zero`,
  `Papers.arxiv_1207_1126.generalized_zero`,
  `Papers.arxiv_1207_1126.not_summable_generalizedCoeff_of_gt`,
  `Papers.arxiv_1207_1126.generalizedCoeff_gt_terminating_counterexample`.
- **General `(p, q)` hypergeometric differential equation (Appendix Section 4.1.1, Eq (119))**:
  `Papers.arxiv_1207_1126.genHypergeometricDiffOp`,
  `Papers.arxiv_1207_1126.genHypergeometricDiffOp_eq_hypergeometricDiffOp`,
  `Papers.arxiv_1207_1126.genHypergeometricDiffOp_generalized_eq_zero_of_le`,
  `Papers.arxiv_1207_1126.genHypergeometricDiffOp_generalized_eq_zero_of_norm_lt_one`.

## Source correspondence

- `TwoNewZetaConstants.tex`:
  - Appendix Section 4.1, Eqs (116)–(117): generalized hypergeometric
    series and parameter balance excess `bal(_pF_q) = ∑ b_j - ∑ a_i`.
  - Appendix Section 4.1.1, Eqs (118)–(119): convergence regimes for
    `p ≤ q`, `p = q + 1` (`|t| < 1` and `|t| = 1`), and `p > q + 1`, together with the Euler-theta
    differential equation `(θ_t ∏_{j=1}^q (θ_t + b_j - 1) - t ∏_{i=1}^p (θ_t + a_i)) f(t) = 0`.

## Formalization notes

- In Appendix Section 4.1.1, Eq (118), the `p > q + 1` clause lists convergence only at `t = 0`
  without
  excluding nonpositive integer upper parameters `a_i ∈ -ℕ` for which the series terminates as a
  polynomial and converges for all `t ∈ ℂ`; we formalize non-terminating divergence for `t ≠ 0` in
  `not_summable_generalizedCoeff_of_gt` and provide the terminating polynomial witness
  `generalizedCoeff_gt_terminating_counterexample` (`_3F_1(-1, 1, 1; 1; 2)`).
-/

@[expose] public section

namespace Papers.arxiv_1207_1126

open Finset Filter Polynomial Set
open scoped Asymptotics Nat Real Topology

/-! ### 1. Case 1 (`p ≤ q`): Entire Convergence on `ℂ` -/
section EntireConvergence

/-- **Case 1 of Eq (118) (`p ≤ q`)**: when `p ≤ q` and no lower parameter `b_j` is a
nonpositive integer (`Hypergeometric.NonResonantLower b`), the generalized hypergeometric series
`_pF_q(a; b; t)` is summable at every `t ∈ ℂ`. -/
theorem summable_generalizedCoeff_of_le {p q : ℕ} (hpq : p ≤ q) (a : Fin p → ℂ) {b : Fin q → ℂ}
    (hb : Hypergeometric.NonResonantLower b) (t : ℂ) :
    Summable (Hypergeometric.generalizedCoeff a b t) := by
  have hcard : (Multiset.ofList (List.ofFn a)).card ≤ (Multiset.ofList (List.ofFn b)).card := by
    simpa using hpq
  have hmem : t ∈ Metric.eball (0 : ℂ) (Complex.regularizedHGFunSeries
      (Multiset.ofList (List.ofFn a)) (Multiset.ofList (List.ofFn b))).radius := by
    rw [Complex.radius_regularizedHGFunSeries_eq_top hcard]
    simp
  refine (((Complex.regularizedHGFunSeries _ _).summable hmem).mul_left
    (∏ j : Fin q, Complex.Gamma (b j))).congr fun k ↦ ?_
  rw [← Hypergeometric.gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff a b t k hb]
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]
  ring

/-- Entire `HasSum` representation of `Hypergeometric.generalized a b t` for `p ≤ q` under
`Hypergeometric.NonResonantLower b`. -/
theorem hasSum_generalizedCoeff_of_le {p q : ℕ} (hpq : p ≤ q) (a : Fin p → ℂ) {b : Fin q → ℂ}
    (hb : Hypergeometric.NonResonantLower b) (t : ℂ) :
    HasSum (Hypergeometric.generalizedCoeff a b t) (Hypergeometric.generalized a b t) := by
  rw [Hypergeometric.generalized_def]
  exact (summable_generalizedCoeff_of_le hpq a hb t).hasSum

/-- When `p ≤ q` and `Hypergeometric.NonResonantLower b`, `Hypergeometric.generalized a b` is
analytic on all of `ℂ`. -/
theorem analyticOnNhd_generalized_of_le {p q : ℕ} (hpq : p ≤ q) (a : Fin p → ℂ) {b : Fin q → ℂ}
    (hb : Hypergeometric.NonResonantLower b) :
    AnalyticOnNhd ℂ (Hypergeometric.generalized a b) Set.univ := by
  have hcard : (Multiset.ofList (List.ofFn a)).card ≤ (Multiset.ofList (List.ofFn b)).card := by
    simpa using hpq
  have hfun : Hypergeometric.generalized a b = fun z ↦
      (∏ j : Fin q, Complex.Gamma (b j)) *
        Complex.regularizedHGFun
          (Multiset.ofList (List.ofFn a)) (Multiset.ofList (List.ofFn b)) z :=
    funext fun z ↦ Hypergeometric.generalized_eq_gamma_prod_mul_regularizedHGFun a hb z
  rw [hfun]
  refine analyticOnNhd_const.mul fun z _ ↦ (Complex.regularizedHGFunSeries _ _).analyticOnNhd z ?_
  rw [Complex.radius_regularizedHGFunSeries_eq_top hcard]
  simp

end EntireConvergence

/-! ### 2. Case 2 (`p = q + 1`, `‖t‖ < 1`): Open Unit-Disk Convergence -/
section UnitDiskConvergence

/-- **Case 2 of Eq (118) (`p = q + 1`, `‖t‖ < 1`)**: under
`Hypergeometric.NonResonantLower b`, the series `_{q+1}F_q(a; b; t)` converges on the open unit
disk `‖t‖ < 1`. -/
theorem summable_generalizedCoeff_succ_of_norm_lt_one {q : ℕ} (a : Fin (q + 1) → ℂ)
    {b : Fin q → ℂ} (hb : Hypergeometric.NonResonantLower b) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable (Hypergeometric.generalizedCoeff a b t) :=
  Hypergeometric.summable_generalizedCoeff_of_norm_lt_one (le_refl (q + 1)) a hb ht

/-- `HasSum` representation of `_{q+1}F_q(a; b; t)` on the open unit disk `‖t‖ < 1`. -/
theorem hasSum_generalizedCoeff_succ_of_norm_lt_one {q : ℕ} (a : Fin (q + 1) → ℂ)
    {b : Fin q → ℂ} (hb : Hypergeometric.NonResonantLower b) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (Hypergeometric.generalizedCoeff a b t) (Hypergeometric.generalized a b t) := by
  rw [Hypergeometric.generalized_def]
  exact (summable_generalizedCoeff_succ_of_norm_lt_one a hb ht).hasSum

end UnitDiskConvergence

/-! ### 3. Case 3 (`p = q + 1`, `‖t‖ = 1`): Unit-Circle Convergence via Balance Excess -/
section UnitCircleConvergence

private lemma ascPochhammer_eval_neg_natCast_eq_zero {m k : ℕ} (hmk : m < k) :
    (ascPochhammer ℂ k).eval (-(m : ℂ)) = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hmk
  clear hmk
  induction r with
  | zero =>
    rw [Nat.add_zero, ascPochhammer_succ_eval, neg_add_cancel, mul_zero]
  | succ r ih =>
    rw [show m + (r + 1) + 1 = (m + r + 1) + 1 by omega, ascPochhammer_succ_eval, ih, zero_mul]

private lemma fin_prod_le_prod {n : ℕ} {f g : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hfg : ∀ i, f i ≤ g i) : (∏ i : Fin n, f i) ≤ ∏ i : Fin n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact mul_le_mul (hfg 0) (ih (fun i ↦ hf i.succ) (fun i ↦ hfg i.succ))
      (Finset.prod_nonneg fun i _ ↦ hf i.succ) ((hf 0).trans (hfg 0))

private lemma isEquivalent_fin_prod {m : ℕ} {f g : Fin m → ℕ → ℂ}
    (h : ∀ i : Fin m, f i ~[atTop] g i) :
    (fun k : ℕ ↦ ∏ i : Fin m, f i k) ~[atTop] fun k : ℕ ↦ ∏ i : Fin m, g i k := by
  induction m with
  | zero =>
    simpa [Fin.prod_univ_zero] using (Asymptotics.IsEquivalent.refl (l := atTop) (u := fun _ ↦ 1))
  | succ m ih =>
    have htail := ih (fun i ↦ h i.succ)
    have hmul := (h 0).mul htail
    refine (hmul.congr_left ?_).congr_right ?_
    · exact Eventually.of_forall fun k ↦ (Fin.prod_univ_succ fun i ↦ f i k).symm
    · exact Eventually.of_forall fun k ↦ (Fin.prod_univ_succ fun i ↦ g i k).symm

private lemma prod_cpow_eq_cpow_sum {m : ℕ} (s : Fin m → ℂ) {z : ℂ} (hz : z ≠ 0) :
    (∏ i : Fin m, z ^ (s i)) = z ^ (∑ i : Fin m, s i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih (fun i ↦ s i.succ),
      ← Complex.cpow_add _ _ hz]

private lemma isEquivalent_generalizedCoeff_one {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (ha : ∀ i : Fin (q + 1), ∀ m : ℕ, a i ≠ -m) (hb : Hypergeometric.NonResonantLower b) :
    (Hypergeometric.generalizedCoeff a b 1) ~[atTop]
      fun k : ℕ ↦ ((∏ j : Fin q, Complex.Gamma (b j)) / (∏ i : Fin (q + 1), Complex.Gamma (a i))) *
        (k : ℂ) ^ (-Hypergeometric.balanceExcess a b - 1) := by
  have hb' : ∀ j : Fin q, ∀ m : ℕ, b j ≠ -m := fun j m hm ↦
    hb j m (by linear_combination hm)
  have hGa : ∏ i : Fin (q + 1), Complex.Gamma (a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.Gamma_ne_zero (ha i)
  have hGb : ∏ j : Fin q, Complex.Gamma (b j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Complex.Gamma_ne_zero (hb' j)
  have htop := isEquivalent_fin_prod fun i : Fin (q + 1) ↦
    Complex.isEquivalent_Gamma_natCast_add_one_add (a i - 1)
  have hbot := (Complex.isEquivalent_Gamma_natCast_add_one_add 0).mul
    (isEquivalent_fin_prod fun j : Fin q ↦
      Complex.isEquivalent_Gamma_natCast_add_one_add (b j - 1))
  let C : ℂ := (∏ j : Fin q, Complex.Gamma (b j)) / (∏ i : Fin (q + 1), Complex.Gamma (a i))
  have hquot := (Asymptotics.IsEquivalent.refl (l := atTop) (u := fun _ : ℕ ↦ C)).mul
    (htop.div hbot)
  refine (hquot.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun k ↦ ?_
    have hfac : Complex.Gamma ((k : ℂ) + 1 + 0) = (k ! : ℂ) := by
      rw [add_zero, Complex.Gamma_nat_eq_factorial]
    have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hGbk : ∏ j : Fin q, Complex.Gamma (b j + k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦
        Complex.Gamma_ne_zero fun m hm ↦ hb j (k + m) (by push_cast; linear_combination hm)
    have hp_a : ∏ i : Fin (q + 1), (ascPochhammer ℂ k).eval (a i) =
        (∏ i : Fin (q + 1), Complex.Gamma (a i + k)) /
          (∏ i : Fin (q + 1), Complex.Gamma (a i)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact (Complex.Gamma_add_nat_div_Gamma_eq (a i) (ha i)).symm
    have hp_b : ∏ j : Fin q, (ascPochhammer ℂ k).eval (b j) =
        (∏ j : Fin q, Complex.Gamma (b j + k)) /
          (∏ j : Fin q, Complex.Gamma (b j)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact (Complex.Gamma_add_nat_div_Gamma_eq (b j) (hb' j)).symm
    have hshift_a : (∏ i : Fin (q + 1), Complex.Gamma ((k : ℂ) + 1 + (a i - 1))) =
        ∏ i : Fin (q + 1), Complex.Gamma (a i + k) :=
      Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
    have hshift_b : (∏ j : Fin q, Complex.Gamma ((k : ℂ) + 1 + (b j - 1))) =
        ∏ j : Fin q, Complex.Gamma (b j + k) :=
      Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
    simp only [Pi.mul_apply, Pi.div_apply, C]
    rw [hfac, hshift_a, hshift_b, Hypergeometric.generalizedCoeff_def, one_pow, mul_one,
      hp_a, hp_b]
    field_simp [hGa, hGb, hGbk, hkf]
  · filter_upwards [eventually_ne_atTop 0] with k hk
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hprod_top : (∏ i : Fin (q + 1), ((k : ℂ) ^ (a i - 1) * (k ! : ℂ))) =
        (∏ i : Fin (q + 1), (k : ℂ) ^ (a i - 1)) * (k ! : ℂ) ^ (q + 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod_bot : (∏ j : Fin q, ((k : ℂ) ^ (b j - 1) * (k ! : ℂ))) =
        (∏ j : Fin q, (k : ℂ) ^ (b j - 1)) * (k ! : ℂ) ^ q := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [Pi.mul_apply, Pi.div_apply, Complex.cpow_zero, one_mul, C]
    congr 1
    rw [hprod_top, hprod_bot, prod_cpow_eq_cpow_sum _ hk_ne, prod_cpow_eq_cpow_sum _ hk_ne,
      pow_succ (k ! : ℂ) q]
    have hkf_pow : (k ! : ℂ) ^ q ≠ 0 := pow_ne_zero q hkf
    have hdiv : ((k : ℂ) ^ (∑ i : Fin (q + 1), (a i - 1)) * ((k ! : ℂ) ^ q * (k ! : ℂ))) /
        ((k ! : ℂ) * ((k : ℂ) ^ (∑ j : Fin q, (b j - 1)) * (k ! : ℂ) ^ q)) =
        (k : ℂ) ^ (∑ i : Fin (q + 1), (a i - 1)) / (k : ℂ) ^ (∑ j : Fin q, (b j - 1)) := by
      field_simp [hkf, hkf_pow]
    rw [hdiv, ← Complex.cpow_sub _ _ hk_ne]
    congr 1
    rw [Hypergeometric.balanceExcess_def, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
    ring

/-- **Case 3 of Eq (118) (`p = q + 1`, `‖t‖ = 1`, `0 < Re(bal)`)**:
when `Hypergeometric.NonResonantLower b` and `0 < (Hypergeometric.balanceExcess a b).re`, the
generalized hypergeometric series `_{q+1}F_q(a; b; t)` is absolutely summable at every point of
the unit circle `‖t‖ = 1`. -/
theorem summable_norm_generalizedCoeff_of_norm_eq_one {q : ℕ} (a : Fin (q + 1) → ℂ)
    {b : Fin q → ℂ} (hb : Hypergeometric.NonResonantLower b)
    (hbal : 0 < (Hypergeometric.balanceExcess a b).re) {t : ℂ} (ht : ‖t‖ = 1) :
    Summable (fun k : ℕ ↦ ‖Hypergeometric.generalizedCoeff a b t k‖) := by
  have hnorm_eq : (fun k : ℕ ↦ ‖Hypergeometric.generalizedCoeff a b t k‖) =
      fun k : ℕ ↦ ‖Hypergeometric.generalizedCoeff a b 1 k‖ := by
    funext k
    rw [Hypergeometric.generalizedCoeff_eq_mul_pow, norm_mul, norm_pow, ht, one_pow, mul_one]
  rw [hnorm_eq]
  by_cases hneg : ∃ i : Fin (q + 1), ∃ m : ℕ, a i = -(m : ℂ)
  · obtain ⟨i, m, hi⟩ := hneg
    refine summable_of_ne_finset_zero (s := range (m + 1)) fun k hk ↦ ?_
    have hlt : m < k := by rw [Finset.mem_range, not_lt] at hk; omega
    have hzero : (ascPochhammer ℂ k).eval (a i) = 0 := by
      rw [hi]
      exact ascPochhammer_eval_neg_natCast_eq_zero hlt
    have hprod0 : (∏ l : Fin (q + 1), (ascPochhammer ℂ k).eval (a l)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    rw [Hypergeometric.generalizedCoeff_def, hprod0, zero_mul, zero_div, norm_zero]
  · push Not at hneg
    let C : ℂ := (∏ j : Fin q, Complex.Gamma (b j)) / (∏ i : Fin (q + 1), Complex.Gamma (a i))
    have hexp : (-Hypergeometric.balanceExcess a b - 1).re < -1 := by
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      linarith
    have hsum := (Real.summable_nat_rpow.mpr hexp).mul_left ‖C‖
    refine summable_of_isBigO_nat hsum
      ((isEquivalent_generalizedCoeff_one a b hneg hb).isBigO.norm_left.trans ?_)
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ne_atTop 0] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [one_mul, norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hk_pos.le _))]

/-- Summability of `Hypergeometric.generalizedCoeff a b t` on the unit circle `‖t‖ = 1` when
`0 < (Hypergeometric.balanceExcess a b).re`. -/
theorem summable_generalizedCoeff_of_norm_eq_one {q : ℕ} (a : Fin (q + 1) → ℂ)
    {b : Fin q → ℂ} (hb : Hypergeometric.NonResonantLower b)
    (hbal : 0 < (Hypergeometric.balanceExcess a b).re) {t : ℂ} (ht : ‖t‖ = 1) :
    Summable (Hypergeometric.generalizedCoeff a b t) :=
  (summable_norm_generalizedCoeff_of_norm_eq_one a hb hbal ht).of_norm

/-- Specialization of unit-circle absolute summability to the preprint's `k`-balanced threshold
`1 ≤ (Hypergeometric.balanceExcess a b).re` in Eq (118). -/
theorem summable_norm_generalizedCoeff_of_norm_eq_one_of_one_le_re {q : ℕ} (a : Fin (q + 1) → ℂ)
    {b : Fin q → ℂ} (hb : Hypergeometric.NonResonantLower b)
    (hbal : 1 ≤ (Hypergeometric.balanceExcess a b).re) {t : ℂ} (ht : ‖t‖ = 1) :
    Summable (fun k : ℕ ↦ ‖Hypergeometric.generalizedCoeff a b t k‖) :=
  summable_norm_generalizedCoeff_of_norm_eq_one a hb (zero_lt_one.trans_le hbal) ht

/-- Sharpness witness for integer balance on the unit circle: for `a = ![1, 1]` and `b = ![2]`,
the balance excess is `0` and `_2F_1(1, 1; 2; 1) = ∑' k, 1 / (k + 1)` diverges. -/
theorem not_summable_generalizedCoeff_one_of_balanceExcess_zero :
    Hypergeometric.balanceExcess ![(1 : ℂ), 1] ![(2 : ℂ)] = 0 ∧
      ¬ Summable (Hypergeometric.generalizedCoeff ![(1 : ℂ), 1] ![(2 : ℂ)] 1) := by
  refine ⟨?_, ?_⟩
  · rw [Hypergeometric.balanceExcess_def, Fin.sum_univ_one, Fin.sum_univ_two]
    norm_num
  · have heq : Hypergeometric.generalizedCoeff ![(1 : ℂ), 1] ![(2 : ℂ)] 1 =
        ordinaryHypergeometricCoefficient (1 : ℂ) 1 2 := by
      funext k
      rw [Hypergeometric.generalizedCoeff_def, ordinaryHypergeometricCoefficient,
        Fin.prod_univ_two, Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
      ring
    rw [heq]
    exact Complex.not_summable_ordinaryHypergeometricCoefficient_one_one_two

end UnitCircleConvergence

/-! ### 4. Case 4 (`p > q + 1`): Origin Convergence, Divergence off `0`, and Polynomial Exception -/
section SupercriticalRegime

/-- **Case 4a of Eq (118) (`t = 0`)**: for arbitrary `(p, q)` and parameter vectors
`a : Fin p → ℂ`, `b : Fin q → ℂ`, `Hypergeometric.generalizedCoeff a b 0` has finite support `{0}`
and is summable. -/
theorem summable_generalizedCoeff_zero {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) :
    Summable (Hypergeometric.generalizedCoeff a b 0) := by
  refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by simpa using hk
  rw [Hypergeometric.generalizedCoeff_def, zero_pow hk0, mul_zero, zero_div]

/-- At `t = 0`, `_pF_q(a; b; 0) = 1` for every `(p, q)` and parameter vectors `a, b`. -/
theorem generalized_zero {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) :
    Hypergeometric.generalized a b 0 = 1 :=
  Hypergeometric.generalized_zero a b

private lemma norm_generalizedCoeff_succ_div {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (t : ℂ)
    (k : ℕ) (ha : ∀ i : Fin p, ∀ m : ℕ, a i + (m : ℂ) ≠ 0)
    (hb : Hypergeometric.NonResonantLower b) (ht : t ≠ 0) :
    Hypergeometric.generalizedCoeff a b t k ≠ 0 ∧
      Hypergeometric.generalizedCoeff a b t (k + 1) / Hypergeometric.generalizedCoeff a b t k =
        t * (∏ i : Fin p, (a i + k)) / (((k : ℂ) + 1) * ∏ j : Fin q, (b j + k)) := by
  have hpoch_ne : ∀ (z : ℂ), (∀ m : ℕ, z + (m : ℂ) ≠ 0) → (ascPochhammer ℂ k).eval z ≠ 0 := by
    intro z hz
    induction k with
    | zero => simp
    | succ r ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_ne_zero ih (hz r)
  have htop_ne : (∏ i : Fin p, (ascPochhammer ℂ k).eval (a i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hpoch_ne (a i) (ha i)
  have hbot_ne : (∏ j : Fin q, (ascPochhammer ℂ k).eval (b j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hpoch_ne (b j) (hb j)
  have hbot_succ_ne : (∏ j : Fin q, (b j + (k : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hb j k
  have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have htk : t ^ k ≠ 0 := pow_ne_zero k ht
  have hck_ne : Hypergeometric.generalizedCoeff a b t k ≠ 0 := by
    rw [Hypergeometric.generalizedCoeff_def]
    exact div_ne_zero (mul_ne_zero htop_ne htk) (mul_ne_zero hkf hbot_ne)
  refine ⟨hck_ne, ?_⟩
  have htop_succ : (∏ i : Fin p, (ascPochhammer ℂ (k + 1)).eval (a i)) =
      (∏ i : Fin p, (ascPochhammer ℂ k).eval (a i)) * ∏ i : Fin p, (a i + (k : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ ascPochhammer_succ_eval k (a i)
  have hbot_succ : (∏ j : Fin q, (ascPochhammer ℂ (k + 1)).eval (b j)) =
      (∏ j : Fin q, (ascPochhammer ℂ k).eval (b j)) * ∏ j : Fin q, (b j + (k : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ ascPochhammer_succ_eval k (b j)
  have hfac_succ : ((k + 1)! : ℂ) = ((k : ℂ) + 1) * (k ! : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def, htop_succ,
    hbot_succ, hfac_succ, pow_succ]
  field_simp [htop_ne, hbot_ne, hbot_succ_ne, hkf, hk1, htk]

/-- **Case 4b (`p > q + 1`, non-terminating divergence off `0`)**: when `q + 1 < p`, no upper
parameter `a_i` is a nonpositive integer (`∀ i m, a i + m ≠ 0`), and
`Hypergeometric.NonResonantLower b`, the hypergeometric series `_pF_q(a; b; t)` diverges at every
nonzero `t ≠ 0`. -/
theorem not_summable_generalizedCoeff_of_gt {p q : ℕ} (hpq : q + 1 < p) {a : Fin p → ℂ}
    (ha : ∀ i : Fin p, ∀ m : ℕ, a i + (m : ℂ) ≠ 0) {b : Fin q → ℂ}
    (hb : Hypergeometric.NonResonantLower b) {t : ℂ} (ht : t ≠ 0) :
    ¬ Summable (Hypergeometric.generalizedCoeff a b t) := by
  intro hsum
  let A : ℝ := 1 + ∑ i : Fin p, ‖a i‖
  let B : ℝ := 1 + ∑ j : Fin q, ‖b j‖
  have hA_ge : ∀ i : Fin p, ‖a i‖ ≤ A := fun i ↦ by
    have hle : ‖a i‖ ≤ ∑ l : Fin p, ‖a l‖ :=
      Finset.single_le_sum (f := fun l : Fin p ↦ ‖a l‖) (fun _ _ ↦ norm_nonneg _) (mem_univ i)
    dsimp [A]; linarith
  have hB_ge : ∀ j : Fin q, ‖b j‖ ≤ B := fun j ↦ by
    have hle : ‖b j‖ ≤ ∑ l : Fin q, ‖b l‖ :=
      Finset.single_le_sum (f := fun l : Fin q ↦ ‖b l‖) (fun _ _ ↦ norm_nonneg _) (mem_univ j)
    dsimp [B]; linarith
  have hB1 : (1 : ℝ) ≤ B := by
    have : 0 ≤ ∑ j : Fin q, ‖b j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [B]; linarith
  have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  obtain ⟨K, hK⟩ := exists_nat_gt
    (max (2 * A) (max B ((2 : ℝ) ^ p * (2 : ℝ) ^ (q + 1) / ‖t‖)))
  have hgrow : ∀ k : ℕ, K ≤ k →
      ‖Hypergeometric.generalizedCoeff a b t k‖ ≤
        ‖Hypergeometric.generalizedCoeff a b t (k + 1)‖ := by
    intro k hk
    have hkK : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk2A : 2 * A < (k : ℝ) := (le_max_left _ _).trans_lt (hK.trans_le hkK)
    have hkB : B < (k : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hK.trans_le hkK)
    have hkR : (2 : ℝ) ^ p * (2 : ℝ) ^ (q + 1) / ‖t‖ < (k : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hK.trans_le hkK)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
    have hk_pos : 0 < (k : ℝ) := by positivity
    obtain ⟨hck_ne, hdiv⟩ := norm_generalizedCoeff_succ_div a b t k ha hb ht
    have htop_lb : ((k : ℝ) / 2) ^ p ≤ ∏ i : Fin p, ‖a i + (k : ℂ)‖ := by
      have h1 : (∏ _i : Fin p, ((k : ℝ) / 2)) ≤ ∏ i : Fin p, ‖a i + (k : ℂ)‖ := by
        refine fin_prod_le_prod (fun _ ↦ by positivity) fun i ↦ ?_
        have htri := norm_sub_norm_le (k : ℂ) (-a i)
        rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_natCast] at htri
        have hi := hA_ge i
        linarith
      rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    have hbot_ub : (‖(k : ℂ) + 1‖ * ∏ j : Fin q, ‖b j + (k : ℂ)‖) ≤ (2 * (k : ℝ)) ^ (q + 1) := by
      have hk1_ub : ‖(k : ℂ) + 1‖ ≤ 2 * (k : ℝ) := by
        have htri := norm_add_le (k : ℂ) 1
        rw [Complex.norm_natCast, norm_one] at htri
        linarith
      have hprod_ub : (∏ j : Fin q, ‖b j + (k : ℂ)‖) ≤ (2 * (k : ℝ)) ^ q := by
        have h1 : (∏ j : Fin q, ‖b j + (k : ℂ)‖) ≤ ∏ _j : Fin q, (2 * (k : ℝ)) := by
          refine fin_prod_le_prod (fun _ ↦ norm_nonneg _) fun j ↦ ?_
          have htri := norm_add_le (b j) (k : ℂ)
          rw [Complex.norm_natCast] at htri
          have hj := hB_ge j
          linarith
        rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      calc ‖(k : ℂ) + 1‖ * ∏ j : Fin q, ‖b j + (k : ℂ)‖
          ≤ (2 * (k : ℝ)) * (2 * (k : ℝ)) ^ q :=
            mul_le_mul hk1_ub hprod_ub (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
        _ = (2 * (k : ℝ)) ^ (q + 1) := (pow_succ' _ q).symm
    have hbot_pos : 0 < ‖(k : ℂ) + 1‖ * ∏ j : Fin q, ‖b j + (k : ℂ)‖ := by
      have hk1_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hprod_ne : (∏ j : Fin q, (b j + (k : ℂ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ hb j k
      rw [← norm_prod, ← norm_mul]
      exact norm_pos_iff.mpr (mul_ne_zero hk1_ne hprod_ne)
    have hrat_ge_one : 1 ≤ ‖Hypergeometric.generalizedCoeff a b t (k + 1) /
        Hypergeometric.generalizedCoeff a b t k‖ := by
      rw [hdiv, norm_div, norm_mul, norm_mul, norm_prod, norm_prod,
        one_le_div hbot_pos]
      have hpow_split : (k : ℝ) ^ p = (k : ℝ) ^ (q + 1) * (k : ℝ) * (k : ℝ) ^ (p - (q + 2)) := by
        rw [← pow_succ, ← pow_add, show q + 1 + 1 + (p - (q + 2)) = p by omega]
      have hpow_extra : 1 ≤ (k : ℝ) ^ (p - (q + 2)) := one_le_pow₀ hk1
      have htk_gt : (2 : ℝ) ^ p * (2 : ℝ) ^ (q + 1) ≤ ‖t‖ * (k : ℝ) := by
        have := (div_lt_iff₀ ht_pos).mp hkR
        linarith
      calc ‖(k : ℂ) + 1‖ * ∏ j : Fin q, ‖b j + (k : ℂ)‖
          ≤ (2 * (k : ℝ)) ^ (q + 1) := hbot_ub
        _ = (2 : ℝ) ^ (q + 1) * (k : ℝ) ^ (q + 1) := mul_pow _ _ _
        _ ≤ (‖t‖ * ((k : ℝ) / 2) ^ p) := by
            rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity), hpow_split]
            calc (2 : ℝ) ^ (q + 1) * (k : ℝ) ^ (q + 1) * (2 : ℝ) ^ p
                = ((2 : ℝ) ^ p * (2 : ℝ) ^ (q + 1)) * (k : ℝ) ^ (q + 1) * 1 := by ring
              _ ≤ (‖t‖ * (k : ℝ)) * (k : ℝ) ^ (q + 1) * (k : ℝ) ^ (p - (q + 2)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right htk_gt (by positivity)) hpow_extra
                     zero_le_one (by positivity)
              _ = ‖t‖ * ((k : ℝ) ^ (q + 1) * (k : ℝ) * (k : ℝ) ^ (p - (q + 2))) := by ring
        _ ≤ ‖t‖ * ∏ i : Fin p, ‖a i + (k : ℂ)‖ :=
            mul_le_mul_of_nonneg_left htop_lb ht_pos.le
    rw [norm_div] at hrat_ge_one
    exact (one_le_div (norm_pos_iff.mpr hck_ne)).mp hrat_ge_one
  have hge_K : ∀ m : ℕ,
      ‖Hypergeometric.generalizedCoeff a b t K‖ ≤
        ‖Hypergeometric.generalizedCoeff a b t (K + m)‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => exact ih.trans (hgrow (K + m) (Nat.le_add_right K m))
  have hcK_pos : 0 < ‖Hypergeometric.generalizedCoeff a b t K‖ :=
    norm_pos_iff.mpr (norm_generalizedCoeff_succ_div a b t K ha hb ht).1
  have htend0 : Tendsto (fun m : ℕ ↦ ‖Hypergeometric.generalizedCoeff a b t (K + m)‖)
      atTop (𝓝 0) := by
    have h0 := tendsto_norm_zero.comp hsum.tendsto_atTop_zero
    exact (h0.comp (tendsto_add_atTop_nat K)).congr fun m ↦ by simp [add_comm]
  have hle0 : ‖Hypergeometric.generalizedCoeff a b t K‖ ≤ 0 :=
    ge_of_tendsto' htend0 hge_K
  linarith

/-- **Terminating polynomial counterexample (`p > q + 1`, `t ≠ 0`)**: when an upper parameter is a
nonpositive integer (`a_0 = -1`), `_3F_1(-1, 1, 1; 1; 2)` terminates after `k = 1`, so its series
is summable at `t = 2 ≠ 0` despite `p = 3 > 2 = q + 1`. -/
theorem generalizedCoeff_gt_terminating_counterexample :
    1 + 1 < 3 ∧ (2 : ℂ) ≠ 0 ∧
      Hypergeometric.NonResonantLower ![(1 : ℂ)] ∧
      Summable (Hypergeometric.generalizedCoeff ![-(1 : ℂ), 1, 1] ![(1 : ℂ)] 2) := by
  refine ⟨by omega, two_ne_zero, ?_, ?_⟩
  · intro j m hm
    fin_cases j
    change (1 : ℂ) + (m : ℂ) = 0 at hm
    have hre := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · refine summable_of_ne_finset_zero (s := range 2) fun k hk ↦ ?_
    have hlt : 1 < k := by rw [Finset.mem_range, not_lt] at hk; omega
    have hzero : (ascPochhammer ℂ k).eval (-(1 : ℂ)) = 0 := by
      simpa using ascPochhammer_eval_neg_natCast_eq_zero (m := 1) hlt
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, hzero, zero_mul, zero_div]

end SupercriticalRegime

/-! ### 5. General `(p, q)` Hypergeometric Differential Equation (Eq (119)) -/
section GeneralHypergeometricODE

/-- The general `(p, q)` hypergeometric differential operator from Eq (119):
`(θ_t ∏_{j=1}^q (θ_t + b_j - 1) - t ∏_{i=1}^p (θ_t + a_i)) f(t)`, of order `max p (q + 1)`. -/
noncomputable def genHypergeometricDiffOp {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (f : ℂ → ℂ) (t : ℂ) : ℂ :=
  Hypergeometric.evalThetaOp (X * Hypergeometric.hypergeometricPolyRight b) f t -
    t * Hypergeometric.evalThetaOp (Hypergeometric.hypergeometricPolyLeft a) f t

/-- Definitional expansion of `genHypergeometricDiffOp`. -/
theorem genHypergeometricDiffOp_def {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (f : ℂ → ℂ) :
    genHypergeometricDiffOp a b f = fun t ↦
      Hypergeometric.evalThetaOp (X * Hypergeometric.hypergeometricPolyRight b) f t -
        t * Hypergeometric.evalThetaOp (Hypergeometric.hypergeometricPolyLeft a) f t := rfl

/-- Pointwise evaluation of `genHypergeometricDiffOp`. -/
@[simp, grind =]
theorem genHypergeometricDiffOp_apply {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (f : ℂ → ℂ) (t : ℂ) :
    genHypergeometricDiffOp a b f t =
      Hypergeometric.evalThetaOp (X * Hypergeometric.hypergeometricPolyRight b) f t -
        t * Hypergeometric.evalThetaOp (Hypergeometric.hypergeometricPolyLeft a) f t := rfl

/-- When `p = q + 1`, `genHypergeometricDiffOp a b` agrees identically with
`Hypergeometric.hypergeometricDiffOp a (Fin.cons 1 b)`. -/
theorem genHypergeometricDiffOp_eq_hypergeometricDiffOp {q : ℕ} (a : Fin (q + 1) → ℂ)
    (b : Fin q → ℂ) (f : ℂ → ℂ) (t : ℂ) :
    genHypergeometricDiffOp a b f t =
      Hypergeometric.hypergeometricDiffOp a (Fin.cons 1 b) f t := by
  rw [genHypergeometricDiffOp_apply, Hypergeometric.hypergeometricDiffOp_apply]
  congr 2
  rw [Hypergeometric.hypergeometricPolyRight_def, Hypergeometric.hypergeometricPolyRight_def,
    Fin.prod_univ_succ, Fin.cons_zero, sub_self, C_0, add_zero]
  simp only [Fin.cons_succ]

private lemma genHypergeometricDiffOp_pow_series_eq_zero {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℂ) {b : Fin q → ℂ} (hb : Hypergeometric.NonResonantLower b)
    {t : ℂ} (ht : ‖t‖ < 1) :
    genHypergeometricDiffOp a b (Hypergeometric.generalized a b) t = 0 := by
  let g := Hypergeometric.generalized a b
  have hg_sum : ∀ w : ℂ, ‖w‖ < 1 →
      HasSum (fun m : ℕ ↦ Hypergeometric.generalizedCoeff a b 1 m * w ^ m) (g w) :=
    fun w hw ↦ Hypergeometric.hasSum_generalized_of_norm_lt_one hpq a hb hw
  have hR := Hypergeometric.hasSum_evalThetaOp_pow_series
    (X * Hypergeometric.hypergeometricPolyRight b) hg_sum ht
  have hL := (Hypergeometric.hasSum_evalThetaOp_pow_series
    (Hypergeometric.hypergeometricPolyLeft a) hg_sum ht).mul_left t
  rw [← hasSum_nat_add_iff' 1] at hR
  simp only [Finset.sum_range_one, Nat.cast_zero, eval_mul, eval_X, zero_mul, sub_zero] at hR
  rw [genHypergeometricDiffOp_apply]
  refine sub_eq_zero.mpr (hR.unique (hL.congr_fun fun m ↦ ?_))
  have hbot_ne : (∏ j : Fin q, (ascPochhammer ℂ m).eval (b j)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    induction m with
    | zero => simp
    | succ r ih => rw [ascPochhammer_succ_eval]; exact mul_ne_zero ih (hb j r)
  simp only [Hypergeometric.eval_hypergeometricPolyRight,
    Hypergeometric.eval_hypergeometricPolyLeft, Nat.cast_add, Nat.cast_one]
  have hpoch_b : ∀ j : Fin q, ((ascPochhammer ℂ (m + 1)).eval (b j)) =
      (ascPochhammer ℂ m).eval (b j) * ((m : ℂ) + 1 + (b j - 1)) := fun j ↦ by
    rw [ascPochhammer_succ_eval]; congr 1; ring
  have hpoch_a : ∀ i : Fin p, ((ascPochhammer ℂ (m + 1)).eval (a i)) =
      (ascPochhammer ℂ m).eval (a i) * ((m : ℂ) + a i) := fun i ↦ by
    rw [ascPochhammer_succ_eval]; congr 1; ring
  have hbot_succ_ne : (∏ j : Fin q, ((m : ℂ) + 1 + (b j - 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      have := hb j m; convert this using 1; ring
  have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def, one_pow, one_pow,
    mul_one, mul_one, show ((m + 1)! : ℂ) = ((m : ℂ) + 1) * (m ! : ℂ) by
      rw [Nat.factorial_succ]; push_cast; ring,
    Finset.prod_congr rfl (fun i _ ↦ hpoch_a i), Finset.prod_mul_distrib,
    Finset.prod_congr rfl (fun j _ ↦ hpoch_b j), Finset.prod_mul_distrib, pow_succ']
  field_simp [hbot_ne, hbot_succ_ne, hmf, hm1]

/-- **General Eq (119) solution theorem on the open unit disk (`p ≤ q + 1`, `‖t‖ < 1`)**:
under `Hypergeometric.NonResonantLower b`, `_pF_q(a; b; t)` satisfies Eq (119) on `‖t‖ < 1`.
-/
theorem genHypergeometricDiffOp_generalized_eq_zero_of_norm_lt_one {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℂ) {b : Fin q → ℂ} (hb : Hypergeometric.NonResonantLower b)
    {t : ℂ} (ht : ‖t‖ < 1) :
    genHypergeometricDiffOp a b (Hypergeometric.generalized a b) t = 0 :=
  genHypergeometricDiffOp_pow_series_eq_zero hpq a hb ht

/-- **General Eq (119) entire solution theorem (`p ≤ q`, all `t ∈ ℂ`)**:
when `p ≤ q` and `Hypergeometric.NonResonantLower b`, `_pF_q(a; b; t)` satisfies Eq (119) on
the entire complex plane `ℂ`. -/
theorem genHypergeometricDiffOp_generalized_eq_zero_of_le {p q : ℕ} (hpq : p ≤ q)
    (a : Fin p → ℂ) {b : Fin q → ℂ} (hb : Hypergeometric.NonResonantLower b) (t : ℂ) :
    genHypergeometricDiffOp a b (Hypergeometric.generalized a b) t = 0 := by
  let F : ℂ → ℂ := genHypergeometricDiffOp a b (Hypergeometric.generalized a b)
  have hg_ana : AnalyticOnNhd ℂ (Hypergeometric.generalized a b) Set.univ :=
    analyticOnNhd_generalized_of_le hpq a hb
  have hF_ana : AnalyticOnNhd ℂ F Set.univ := fun z _ ↦
    (Hypergeometric.analyticAt_evalThetaOp _ (hg_ana z trivial)).sub
      (analyticAt_id.mul (Hypergeometric.analyticAt_evalThetaOp _ (hg_ana z trivial)))
  have hev : F =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with w hw
    exact genHypergeometricDiffOp_pow_series_eq_zero (hpq.trans (Nat.le_succ q)) a hb
      (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  exact hF_ana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    trivial hev trivial

end GeneralHypergeometricODE

end Papers.arxiv_1207_1126

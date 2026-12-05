module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, and Aynur
   Gursul, "Analytic Continuation of weighted q-Genocchi numbers and polynomials", arXiv:1204.1996
   (v1), https://arxiv.org/abs/1204.1996 (also Commun. Korean Math. Soc. 28 (2013), no. 3,
   457-462, DOI: 10.4134/CKMS.2013.28.3.457). Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_1204_1996.QGenocchiPoly

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Weighted $q$-Genocchi-Zeta Function and Analytic Continuation of Weighted $q$-Genocchi Numbers

This module formalizes the weighted $q$-Genocchi Hurwitz-Zeta function
$\widetilde{\zeta}_{G,q}(s, x \mid \alpha)$, the weighted $q$-Genocchi-Zeta function
$\widetilde{\zeta}_{G,q}(s \mid \alpha)$, the analytic continuation
$\widetilde{G}_q(s : \alpha)$ of weighted $q$-Genocchi numbers, its corrected derivative
identity, and the asymptotic limit $\lim_{n\to\infty} \widetilde{\zeta}_{G,q}(n \mid \alpha)
= -q^2 [2 : q^{-1}]$ from Section 3 of Araci, Acikgoz, and Gursul (`arXiv:1204.1996v1`,
lines 293–426).

## Main declarations

- `Papers.arxiv_1204_1996.weightedQGenocchiHurwitzZeta`: Hurwitz-type weighted $q$-Genocchi-Zeta
  function $\widetilde{\zeta}_{G,q}(s, x \mid \alpha)$, entire in $s \in \mathbb{C}$ when
  $\|q\| < 1$ and $[m + x : q^\alpha] \neq 0$ for all $m \in \mathbb{N}$
  (`differentiable_weightedQGenocchiHurwitzZeta`,
  `analyticOnNhd_weightedQGenocchiHurwitzZeta`), with negative-integer interpolation
  $\widetilde{\zeta}_{G,q}(-n, x \mid \alpha) = \widetilde{G}_{n+1,q}(x \mid \alpha) / (n + 1)$
  for all $n \in \mathbb{N}$ (`weightedQGenocchiHurwitzZeta_neg_nat`).
- `Papers.arxiv_1204_1996.weightedQGenocchiZeta`: weighted $q$-Genocchi-Zeta function
  $\widetilde{\zeta}_{G,q}(s \mid \alpha)$, entire on $\mathbb{C}$ for all $\|q\| < 1$ and
  $\alpha \in \mathbb{N}$ (`differentiable_weightedQGenocchiZeta`,
  `analyticOnNhd_weightedQGenocchiZeta`), satisfying
  $\widetilde{\zeta}_{G,q}(0 \mid \alpha) = -q$ (`weightedQGenocchiZeta_zero`) and
  $\widetilde{\zeta}_{G,q}(-n \mid \alpha) = \widetilde{G}_{n+1,q}(\alpha) / (n + 1)$ for all
  $n \ge 1$ (`weightedQGenocchiZeta_neg_nat`), with counterexample at $n = 0$
  (`weightedQGenocchiZeta_zero_ne_genocchi`).
- `Papers.arxiv_1204_1996.weightedQGenocchiCont`: entire analytic continuation
  $\widetilde{G}_q(s : \alpha) = s\,\widetilde{\zeta}_{G,q}(1 - s \mid \alpha)$, agreeing with
  $\widetilde{G}_{n,q}(\alpha)$ at $n = 0$ and all $n \ge 2$ (`weightedQGenocchiCont_natCast`),
  satisfying the functional equations (`weightedQGenocchiCont_add_one_div`,
  `weightedQGenocchiCont_one_sub_div`, `weightedQGenocchiCont_one_sub_nat_div`) and the
  repaired derivative identity (`hasDerivAt_weightedQGenocchiCont_add_one`,
  `deriv_weightedQGenocchiCont_add_one_div`, `deriv_weightedQGenocchiCont_two_mul_add_one_div`),
  together with counterexamples to the printed derivative display and $n = 1$ interpolation
  (`weightedQGenocchiCont_one_ne_num_one`, `printed_deriv_eq_counterexample_zero`,
  `printed_deriv_eq_counterexample_two`).
- `Papers.arxiv_1204_1996.tendsto_weightedQGenocchiZeta_natCast`,
  `Papers.arxiv_1204_1996.tendsto_weightedQGenocchiCont_one_sub_div`,
  `Papers.arxiv_1204_1996.tendsto_weightedQGenocchiZeta_natCast_of_nonneg`: asymptotic limit
  $\lim_{n\to\infty} \widetilde{G}_q(-n+1 : \alpha) / (-n+1) = -q^2 [2 : q^{-1}]$ under the
  uniform lower bound on $\|[m : q^\alpha]\|$ (automatic for $q \in [0, 1)$), paired with the
  $q = -1/2$ divergence counterexample (`not_tendsto_weightedQGenocchiZeta_neg_half`).

## Source correspondence

- `main.tex` (`arXiv:1204.1996v1`, Section 3, lines 293–426):
  - Lines 293–298: `weightedQGenocchiHurwitzZeta`,
    `differentiable_weightedQGenocchiHurwitzZeta`, `hasSum_deriv_weightedQGenocchiHurwitzZeta`,
    `deriv_weightedQGenocchiHurwitzZeta`, `weightedQGenocchiHurwitzZeta_neg_nat`
  - Lines 300–316: `weightedQGenocchiZeta`, `differentiable_weightedQGenocchiZeta`,
    `weightedQGenocchiZeta_neg_nat`, `weightedQGenocchiZeta_zero_ne_genocchi`
  - Lines 318–323: `weightedQGenocchiCont`, `weightedQGenocchiCont_natCast`,
    `weightedQGenocchiCont_one_ne_num_one`
  - Lines 325–388: `weightedQGenocchiCont_add_one_div`, `weightedQGenocchiCont_one_sub_div`,
    `hasDerivAt_weightedQGenocchiCont_add_one`, `deriv_weightedQGenocchiCont_add_one_div`,
    `deriv_weightedQGenocchiCont_two_mul_add_one_div`, `printed_deriv_eq_counterexample_zero`,
    `printed_deriv_eq_counterexample_two`
  - Lines 390–426: `weightedQGenocchiCont_one_sub_nat_div`,
    `tendsto_weightedQGenocchiZeta_natCast`, `tendsto_weightedQGenocchiCont_one_sub_div`,
    `tendsto_weightedQGenocchiZeta_natCast_of_nonneg`,
    `tendsto_norm_weightedQGenocchiCont_neg_add_one_atTop`,
    `not_tendsto_weightedQGenocchiZeta_neg_half`

## Formalization Notes

1. At $n = 0$ (line 314), $\widetilde{\zeta}_{G,q}(-n \mid \alpha) =
   \widetilde{G}_{n+1,q}(\alpha)/(n + 1)$ fails for every $\|q\| < 1$, since
   $\widetilde{\zeta}_{G,q}(0 \mid \alpha) = -q \ne 1 = \widetilde{G}_{1,q}(\alpha)$
   (`weightedQGenocchiZeta_zero_ne_genocchi`), because the zeta sum starts at $m = 1$ while
   $\widetilde{G}_{1,q}(\alpha)$ includes $m = 0$; the identity holds for all $n \ge 1$
   (`weightedQGenocchiZeta_neg_nat`). Consequently $\widetilde{G}_q(n : \alpha)$ matches
   $\widetilde{G}_{n,q}(\alpha)$ at $n = 0$ and $n \ge 2$ (`weightedQGenocchiCont_natCast`), while
   $\widetilde{G}_q(1 : \alpha) = -q \ne 1 = \widetilde{G}_{1,q}(\alpha)$
   (`weightedQGenocchiCont_one_ne_num_one`).
2. Differentiating $\widetilde{G}_q(s + 1 : \alpha) = (s + 1)\,\widetilde{\zeta}_{G,q}(-s \mid
   \alpha)$ yields $\widetilde{G}'_q(s + 1 : \alpha)/(s + 1) = \widetilde{\zeta}_{G,q}(-s \mid
   \alpha)/(s + 1) - \widetilde{\zeta}'_{G,q}(-s \mid \alpha)$; the printed displays at lines
   344 and 359 omit the quotient-rule term and invert the chain-rule sign
   (`printed_deriv_eq_counterexample_zero`, `printed_deriv_eq_counterexample_two`).
3. The asymptotic limit $\lim_{n\to\infty} \widetilde{\zeta}_{G,q}(n \mid \alpha) =
   -q^2[2 : q^{-1}]$ (line 417) requires $\inf_{m \ge 2} \|[m : q^\alpha]\| > 1$ (automatic for
   $q \in (0, 1)$, but false in general on the open unit disk $\|q\| < 1$, e.g. at $q = -1/2$,
   $\alpha = 1$, where $\|\widetilde{\zeta}_{G,-1/2}(n \mid 1)\| \to \infty$, proved in
   `not_tendsto_weightedQGenocchiZeta_neg_half`).
-/

public section

namespace Papers.arxiv_1204_1996

open scoped Topology

section WeightedQZetaDefs

/-- Weighted $q$-Genocchi Hurwitz-Zeta type function:
$\widetilde{\zeta}_{G,q}(s, x \mid \alpha) =
[2 : q] \sum_{m=0}^\infty \frac{(-1)^m q^m}{[m + x : q^\alpha]^s}$. -/
@[nolint defsWithUnderscore]
noncomputable def weightedQGenocchiHurwitzZeta (q : ℂ) (α : ℕ) (s x : ℂ) : ℂ :=
  qInt q 2 * ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m / (weightedQInt q α (m + x)) ^ s

/-- Unfolding of `weightedQGenocchiHurwitzZeta`. -/
theorem weightedQGenocchiHurwitzZeta_def (q : ℂ) (α : ℕ) (s x : ℂ) :
    weightedQGenocchiHurwitzZeta q α s x =
      qInt q 2 * ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m / (weightedQInt q α (m + x)) ^ s := by rfl

/-- Weighted $q$-Genocchi-Zeta function:
$\widetilde{\zeta}_{G,q}(s \mid \alpha) =
[2 : q] \sum_{m=1}^\infty \frac{(-1)^m q^m}{[m : q^\alpha]^s}$ (reindexed over `m : ℕ` via
`m + 1`). -/
@[nolint defsWithUnderscore]
noncomputable def weightedQGenocchiZeta (q : ℂ) (α : ℕ) (s : ℂ) : ℂ :=
  qInt q 2 *
    ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * q ^ (m + 1) / (weightedQInt q α ((m + 1 : ℕ) : ℂ)) ^ s

/-- Unfolding of `weightedQGenocchiZeta`. -/
theorem weightedQGenocchiZeta_def (q : ℂ) (α : ℕ) (s : ℂ) :
    weightedQGenocchiZeta q α s =
      qInt q 2 *
        ∑' m : ℕ,
          (-1 : ℂ) ^ (m + 1) * q ^ (m + 1) / (weightedQInt q α ((m + 1 : ℕ) : ℂ)) ^ s := by rfl

/-- Analytic continuation of weighted $q$-Genocchi numbers:
$\widetilde{G}_q(s : \alpha) = s\,\widetilde{\zeta}_{G,q}(1 - s \mid \alpha)$. -/
@[nolint defsWithUnderscore]
noncomputable def weightedQGenocchiCont (q : ℂ) (α : ℕ) (s : ℂ) : ℂ :=
  s * weightedQGenocchiZeta q α (1 - s)

/-- Unfolding of `weightedQGenocchiCont`. -/
theorem weightedQGenocchiCont_def (q : ℂ) (α : ℕ) (s : ℂ) :
    weightedQGenocchiCont q α s = s * weightedQGenocchiZeta q α (1 - s) := by rfl

/-- At $s = 0$, the analytic continuation vanishes: $\widetilde{G}_q(0 : \alpha) = 0$. -/
@[simp, grind =] theorem weightedQGenocchiCont_zero (q : ℂ) (α : ℕ) :
    weightedQGenocchiCont q α 0 = 0 := by
  simp [weightedQGenocchiCont_def]

end WeightedQZetaDefs

section HurwitzZetaProperties

private lemma norm_cpow_neg_le_of_ball {w s : ℂ} {c C R : ℝ}
    (hc : 0 < c) (hcw : c ≤ ‖w‖) (hwC : ‖w‖ ≤ C) (hR : 0 ≤ R) (hs : ‖s‖ ≤ R) :
    ‖w ^ (-s)‖ ≤ (C ^ R + c ^ (-R)) * Real.exp (Real.pi * R) := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hc.trans_le hcw)
  rw [Complex.norm_cpow_of_ne_zero hw0, Complex.neg_re, Complex.neg_im, div_eq_mul_inv,
    ← Real.exp_neg]
  have hsre_le : -s.re ≤ R := by
    have h1 : |-s.re| ≤ ‖s‖ := by simpa [abs_neg] using Complex.abs_re_le_norm s
    exact (le_abs_self (-s.re)).trans (h1.trans hs)
  have hsre_ge : -R ≤ -s.re := by
    have h1 : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
    linarith [le_abs_self s.re]
  have hpow : ‖w‖ ^ (-s.re) ≤ C ^ R + c ^ (-R) := by
    rcases le_or_gt 1 ‖w‖ with hw1 | hw1
    · have h1 : ‖w‖ ^ (-s.re) ≤ ‖w‖ ^ R := Real.rpow_le_rpow_of_exponent_le hw1 hsre_le
      have h2 : ‖w‖ ^ R ≤ C ^ R := Real.rpow_le_rpow (norm_nonneg w) hwC hR
      linarith [Real.rpow_nonneg hc.le (-R)]
    · have hw_pos : 0 < ‖w‖ := hc.trans_le hcw
      have h1 : ‖w‖ ^ (-s.re) ≤ ‖w‖ ^ (-R) :=
        Real.rpow_le_rpow_of_exponent_ge hw_pos hw1.le hsre_ge
      have h2 : ‖w‖ ^ (-R) ≤ c ^ (-R) := by
        rw [Real.rpow_neg hw_pos.le, Real.rpow_neg hc.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hc R) (Real.rpow_le_rpow hc.le hcw hR)
      have hC_pos : 0 ≤ C := (norm_nonneg w).trans hwC
      linarith [Real.rpow_nonneg hC_pos R]
  have hexp : Real.exp (-(w.arg * -s.im)) ≤ Real.exp (Real.pi * R) := by
    refine Real.exp_le_exp.mpr ?_
    have harg : |w.arg| ≤ Real.pi := Complex.abs_arg_le_pi w
    have him : |s.im| ≤ R := (Complex.abs_im_le_norm s).trans hs
    have hneg : -(w.arg * -s.im) = w.arg * s.im := by ring
    rw [hneg]
    calc w.arg * s.im
        ≤ |w.arg * s.im| := le_abs_self _
      _ = |w.arg| * |s.im| := abs_mul _ _
      _ ≤ Real.pi * R := mul_le_mul harg him (abs_nonneg _) Real.pi_pos.le
  have hC0 : 0 ≤ C := (norm_nonneg w).trans hwC
  exact mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)

private lemma exists_lower_upper_weightedQInt {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) (x : ℂ)
    (hx : ∀ m : ℕ, weightedQInt q α (m + x) ≠ 0) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧
      (∀ m : ℕ, c ≤ ‖weightedQInt q α (m + x)‖) ∧
      (∀ m : ℕ, ‖weightedQInt q α (m + x)‖ ≤ K * ((m : ℝ) + 1)) := by
  by_cases hα : α = 0
  · subst hα
    obtain ⟨M, hM⟩ := exists_nat_gt (‖x‖ + 1)
    have hM_tail : ∀ m : ℕ, M ≤ m → (1 : ℝ) ≤ ‖weightedQInt q 0 (m + x)‖ := by
      intro m hm
      rw [weightedQInt_zero_left]
      have hmM : (M : ℝ) ≤ m := by exact_mod_cast hm
      have htri : (m : ℝ) ≤ ‖(m : ℂ) + x‖ + ‖x‖ := by
        simpa [Complex.norm_natCast, add_comm] using norm_le_norm_add_norm_sub' (m : ℂ) (-x)
      linarith
    have hpos_lt : ∀ m ∈ Finset.range M, 0 < ‖weightedQInt q 0 (m + x)‖ := fun m _ ↦
      norm_pos_iff.mpr (hx m)
    let c : ℝ :=
      if hne : (Finset.range M).Nonempty then
        min 1 ((Finset.range M).inf' hne fun m ↦ ‖weightedQInt q 0 (m + x)‖)
      else 1
    have hcpos : 0 < c := by
      dsimp only [c]
      split_ifs with hne
      · refine lt_min one_pos ?_
        rw [Finset.lt_inf'_iff hne]
        exact hpos_lt
      · exact one_pos
    have hclb : ∀ m : ℕ, c ≤ ‖weightedQInt q 0 (m + x)‖ := by
      intro m
      rcases le_or_gt M m with hm | hm
      · refine le_trans ?_ (hM_tail m hm)
        dsimp only [c]
        split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      · have hne : (Finset.range M).Nonempty := ⟨m, Finset.mem_range.mpr hm⟩
        dsimp only [c]
        split_ifs
        exact le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_range.mpr hm))
    refine ⟨c, ‖x‖ + 1, hcpos, by linarith [norm_nonneg x], hclb, fun m ↦ ?_⟩
    rw [weightedQInt_zero_left]
    calc ‖(m : ℂ) + x‖
        ≤ ‖(m : ℂ)‖ + ‖x‖ := norm_add_le _ _
      _ = (m : ℝ) + ‖x‖ := by rw [Complex.norm_natCast]
      _ ≤ (‖x‖ + 1) * ((m : ℝ) + 1) := by
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          nlinarith [norm_nonneg x]
  · have hqα_ne : q ^ α - 1 ≠ 0 := by
      intro h
      have h1 : q ^ α = 1 := sub_eq_zero.mp h
      have hn : ‖q ^ α‖ = 1 := by rw [h1, norm_one]
      rw [norm_pow] at hn
      have hlt : ‖q‖ ^ α < 1 := pow_lt_one₀ (norm_nonneg q) hq hα
      linarith
    have htail : ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
        1 / (2 * ‖q ^ α - 1‖) ≤ ‖weightedQInt q α (m + x)‖ := by
      by_cases hq0 : q = 0
      · subst hq0
        obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
        refine ⟨M, fun m hm ↦ ?_⟩
        have hmx : (m : ℂ) + x ≠ 0 := by
          intro h0
          have heq : (m : ℂ) = -x := eq_neg_of_add_eq_zero_left h0
          have hnm : ‖(m : ℂ)‖ = ‖-x‖ := congrArg norm heq
          rw [Complex.norm_natCast, norm_neg] at hnm
          have hmM : (M : ℝ) ≤ m := by exact_mod_cast hm
          linarith
        have hexp : (α : ℂ) * ((m : ℂ) + x) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr hα) hmx
        rw [weightedQInt_of_ne_zero 0 hα, Complex.zero_cpow hexp, zero_pow hα]
        norm_num
      · have hlim : Filter.Tendsto (fun m : ℕ ↦ ‖q ^ ((α : ℂ) * (m + x))‖)
            Filter.atTop (nhds 0) := by
          have heq : (fun m : ℕ ↦ ‖q ^ ((α : ℂ) * (m + x))‖) =
              fun m : ℕ ↦ ‖q ^ ((α : ℂ) * x)‖ * (‖q‖ ^ α) ^ m := by
            ext m
            rw [mul_add, Complex.cpow_add _ _ hq0, norm_mul, ← Nat.cast_mul,
              Complex.cpow_natCast, norm_pow, ← pow_mul, mul_comm α m]
            ring
          rw [heq]
          have hqα_lt : ‖q‖ ^ α < 1 := pow_lt_one₀ (norm_nonneg q) hq hα
          simpa using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg (norm_nonneg q) α) hqα_lt).const_mul
              ‖q ^ ((α : ℂ) * x)‖
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
        refine ⟨M, fun m hm ↦ ?_⟩
        have hlt := hM m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
        rw [weightedQInt_of_ne_zero q hα, norm_div]
        have hnum : 1 / 2 ≤ ‖q ^ ((α : ℂ) * (m + x)) - 1‖ := by
          have h1 : ‖(1 : ℂ)‖ ≤ ‖q ^ ((α : ℂ) * (m + x)) - 1‖ + ‖q ^ ((α : ℂ) * (m + x))‖ := by
            simpa [norm_sub_rev, add_comm] using
              norm_le_norm_add_norm_sub' (1 : ℂ) (q ^ ((α : ℂ) * (m + x)))
          rw [norm_one] at h1
          linarith
        have hden : 0 < ‖q ^ α - 1‖ := norm_pos_iff.mpr hqα_ne
        rw [div_eq_mul_inv, show (1 : ℝ) * (2 * ‖q ^ α - 1‖)⁻¹ = (1 / 2) * ‖q ^ α - 1‖⁻¹ by
          field_simp [hden.ne']]
        exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hden.le)
    obtain ⟨M, hM⟩ := htail
    have hden_pos : 0 < ‖q ^ α - 1‖ := norm_pos_iff.mpr hqα_ne
    let c₀ : ℝ := 1 / (2 * ‖q ^ α - 1‖)
    have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
    let c : ℝ :=
      if hne : (Finset.range M).Nonempty then
        min c₀ ((Finset.range M).inf' hne fun m ↦ ‖weightedQInt q α (m + x)‖)
      else c₀
    have hcpos : 0 < c := by
      dsimp only [c]
      split_ifs with hne
      · refine lt_min hc₀ ?_
        rw [Finset.lt_inf'_iff hne]
        exact fun m _ ↦ norm_pos_iff.mpr (hx m)
      · exact hc₀
    have hclb : ∀ m : ℕ, c ≤ ‖weightedQInt q α (m + x)‖ := by
      intro m
      rcases le_or_gt M m with hm | hm
      · refine le_trans ?_ (hM m hm)
        dsimp only [c]
        split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      · have hne : (Finset.range M).Nonempty := ⟨m, Finset.mem_range.mpr hm⟩
        dsimp only [c]
        split_ifs
        exact le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_range.mpr hm))
    let C : ℝ := (max 1 ‖q ^ ((α : ℂ) * x)‖ + 1) / ‖q ^ α - 1‖
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    refine ⟨c, max 1 C, hcpos, le_max_left _ _, hclb, fun m ↦ ?_⟩
    have hle := norm_weightedQInt_nat_add_le hq hα x m
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    calc ‖weightedQInt q α (m + x)‖
        ≤ C := hle
      _ ≤ max 1 C := le_max_right _ _
      _ ≤ max 1 C * ((m : ℝ) + 1) := le_mul_of_one_le_right (by positivity) hm1

private lemma summable_ball_bound_weightedQGenocchiHurwitzZeta {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ)
    (x : ℂ) (hx : ∀ m : ℕ, weightedQInt q α (m + x) ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (m : ℕ) (s : ℂ), ‖s‖ ≤ R →
      ‖(-1 : ℂ) ^ m * q ^ m / (weightedQInt q α (m + x)) ^ s‖ ≤ u m := by
  obtain ⟨c, K, hc, hK, hlb, hub⟩ := exists_lower_upper_weightedQInt hq α x hx
  let N : ℕ := Nat.ceil R
  have hRN : R ≤ (N : ℝ) := Nat.le_ceil R
  let u : ℕ → ℝ := fun m ↦
    ‖q‖ ^ m * ((((m : ℝ) + 1) ^ N * K ^ R + c ^ (-R)) * Real.exp (Real.pi * R))
  have hu : Summable u := by
    have hsum_pow : ∀ j : ℕ, Summable (fun m : ℕ ↦ ‖q‖ ^ m * (m : ℝ) ^ j) := fun j ↦ by
      have hq' : ‖‖q‖‖ < 1 := by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq
      simpa only [mul_comm] using summable_pow_mul_geometric_of_norm_lt_one j hq'
    have hexp : Summable (fun m : ℕ ↦ ‖q‖ ^ m * ((m : ℝ) + 1) ^ N) := by
      have heq : (fun m : ℕ ↦ ‖q‖ ^ m * ((m : ℝ) + 1) ^ N) =
          fun m : ℕ ↦ ∑ j ∈ Finset.range (N + 1),
            (N.choose j : ℝ) * (‖q‖ ^ m * (m : ℝ) ^ j) := by
        ext m
        rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [one_pow, mul_one]
        ring
      rw [heq]
      exact summable_sum fun j _ ↦ (hsum_pow j).mul_left _
    have hc_sum : Summable (fun m : ℕ ↦ ‖q‖ ^ m * c ^ (-R)) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right _
    have hcomb : Summable (fun m : ℕ ↦
        ‖q‖ ^ m * (((m : ℝ) + 1) ^ N * K ^ R + c ^ (-R))) := by
      simpa [mul_add, mul_assoc] using (hexp.mul_right (K ^ R)).add hc_sum
    simpa [u, mul_assoc] using hcomb.mul_right (Real.exp (Real.pi * R))
  refine ⟨u, hu, fun m s hs ↦ ?_⟩
  rw [div_eq_mul_inv, ← Complex.cpow_neg, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg q) m)
  have hb := norm_cpow_neg_le_of_ball hc (hlb m) (hub m) hR hs
  refine hb.trans ?_
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hK0 : 0 ≤ K := by linarith
  have hpow : (K * ((m : ℝ) + 1)) ^ R ≤ ((m : ℝ) + 1) ^ N * K ^ R := by
    rw [Real.mul_rpow hK0 (by positivity), mul_comm (K ^ R)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hK0 R)
    exact (Real.rpow_le_rpow_of_exponent_le hm1 hRN).trans_eq (Real.rpow_natCast _ N)
  gcongr

private lemma summable_ball_bound_weightedQGenocchiZeta {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (m : ℕ) (s : ℂ), ‖s‖ ≤ R →
      ‖(-1 : ℂ) ^ (m + 1) * q ^ (m + 1) / (weightedQInt q α ((m + 1 : ℕ) : ℂ)) ^ s‖ ≤ u m := by
  have hx : ∀ m : ℕ, weightedQInt q α (m + (1 : ℂ)) ≠ 0 := fun m ↦ by
    simpa only [← Nat.cast_add_one] using weightedQInt_ne_zero_of_pos hq α m
  obtain ⟨u, hu, hle⟩ := summable_ball_bound_weightedQGenocchiHurwitzZeta hq α 1 hx hR
  refine ⟨fun m ↦ ‖q‖ * u m, hu.mul_left ‖q‖, fun m s hs ↦ ?_⟩
  have hterm :
      (-1 : ℂ) ^ (m + 1) * q ^ (m + 1) / (weightedQInt q α ((m + 1 : ℕ) : ℂ)) ^ s =
        -q * ((-1 : ℂ) ^ m * q ^ m / (weightedQInt q α (m + (1 : ℂ))) ^ s) := by
    rw [pow_succ, pow_succ, Nat.cast_add_one]
    ring
  rw [hterm, norm_mul, norm_neg]
  exact mul_le_mul_of_nonneg_left (hle m s hs) (norm_nonneg q)

/-- Positivity of real shifts guarantees non-vanishing of weighted $q$-integers: for $\|q\| < 1$,
$\alpha \in \mathbb{N}$, and $x \in \mathbb{R}$ with $0 < x$, every $[m + x : q^\alpha] \ne 0$. -/
theorem weightedQInt_nat_add_ne_zero_of_ofReal_pos {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) {x : ℝ}
    (hx : 0 < x) (m : ℕ) :
    weightedQInt q α ((m : ℂ) + (x : ℂ)) ≠ 0 := by
  have hpos : (0 : ℝ) < (m : ℝ) + x := by positivity
  by_cases hα : α = 0
  · subst hα
    rw [weightedQInt_zero_left]
    have hcast : ((m : ℂ) + (x : ℂ)) = (((m : ℝ) + x : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_ne_zero]
    exact hpos.ne'
  · rw [weightedQInt_of_ne_zero q hα]
    have hd : q ^ α - 1 ≠ 0 := by
      intro h
      have h1 : q ^ α = 1 := sub_eq_zero.mp h
      have hn : ‖q ^ α‖ = 1 := by rw [h1, norm_one]
      rw [norm_pow] at hn
      have hlt : ‖q‖ ^ α < 1 := pow_lt_one₀ (norm_nonneg q) hq hα
      linarith
    refine div_ne_zero ?_ hd
    by_cases hq0 : q = 0
    · subst hq0
      have hexp : (α : ℂ) * ((m : ℂ) + (x : ℂ)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hα) (by
          have hcast : ((m : ℂ) + (x : ℂ)) = (((m : ℝ) + x : ℝ) : ℂ) := by push_cast; rfl
          rw [hcast, Complex.ofReal_ne_zero]; exact hpos.ne')
      rw [Complex.zero_cpow hexp]
      norm_num
    · intro hsub
      have h1 : q ^ ((α : ℂ) * ((m : ℂ) + (x : ℂ))) = 1 := sub_eq_zero.mp hsub
      have hn : ‖q ^ ((α : ℂ) * ((m : ℂ) + (x : ℂ)))‖ = 1 := by rw [h1, norm_one]
      have hreal : (α : ℂ) * ((m : ℂ) + (x : ℂ)) = (((α : ℝ) * ((m : ℝ) + x) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hreal, Complex.norm_cpow_real] at hn
      have hlt : ‖q‖ ^ ((α : ℝ) * ((m : ℝ) + x)) < 1 :=
        Real.rpow_lt_one (norm_nonneg q) hq
          (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hα)) hpos)
      linarith

/-- Absolute summability of the series defining $\widetilde{\zeta}_{G,q}(s, x \mid \alpha)$ for
all $\|q\| < 1$, $\alpha \in \mathbb{N}$, $s \in \mathbb{C}$, and $x \in \mathbb{C}$ with
$[m + x : q^\alpha] \ne 0$ for all $m \in \mathbb{N}$. -/
theorem summable_weightedQGenocchiHurwitzZetaTerm {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) (s x : ℂ)
    (hx : ∀ m : ℕ, weightedQInt q α (m + x) ≠ 0) :
    Summable (fun m : ℕ ↦ (-1 : ℂ) ^ m * q ^ m / (weightedQInt q α (m + x)) ^ s) := by
  obtain ⟨u, hu, hle⟩ :=
    summable_ball_bound_weightedQGenocchiHurwitzZeta hq α x hx (norm_nonneg s)
  exact Summable.of_norm_bounded hu fun m ↦ hle m s le_rfl

/-- For every $\|q\| < 1$, $\alpha \in \mathbb{N}$, and $x \in \mathbb{C}$ with
$[m + x : q^\alpha] \ne 0$ for all $m \in \mathbb{N}$, the Hurwitz-type weighted
$q$-Genocchi-Zeta function $s \mapsto \widetilde{\zeta}_{G,q}(s, x \mid \alpha)$ is entire on
$\mathbb{C}$. -/
theorem differentiable_weightedQGenocchiHurwitzZeta {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) (x : ℂ)
    (hx : ∀ m : ℕ, weightedQInt q α (m + x) ≠ 0) :
    Differentiable ℂ (fun s : ℂ ↦ weightedQGenocchiHurwitzZeta q α s x) := by
  intro s
  let R : ℝ := ‖s‖ + 1
  obtain ⟨u, hu, hle⟩ :=
    summable_ball_bound_weightedQGenocchiHurwitzZeta hq α x hx (by positivity : 0 ≤ R)
  have hdiff_term : ∀ m : ℕ, DifferentiableOn ℂ
      (fun z : ℂ ↦ (-1 : ℂ) ^ m * q ^ m / (weightedQInt q α (m + x)) ^ z) (Metric.ball 0 R) := by
    intro m
    refine Differentiable.differentiableOn ?_
    simp_rw [div_eq_mul_inv, ← Complex.cpow_neg]
    exact (differentiable_neg.const_cpow (.inl (hx m))).const_mul _
  have hdiff_on := Complex.differentiableOn_tsum_of_summable_norm hu hdiff_term Metric.isOpen_ball
    fun m z hz ↦ hle m z (by simpa [dist_zero_right] using (Metric.mem_ball.mp hz).le)
  have hs_mem : s ∈ Metric.ball (0 : ℂ) R := by
    simp only [Metric.mem_ball, dist_zero_right, R]
    linarith
  have hsum_diff : DifferentiableAt ℂ
      (fun z : ℂ ↦ ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m / (weightedQInt q α (m + x)) ^ z) s :=
    hdiff_on.differentiableAt (Metric.isOpen_ball.mem_nhds hs_mem)
  simpa only [weightedQGenocchiHurwitzZeta_def] using hsum_diff.const_mul (qInt q 2)

/-- For $\|q\| < 1$, $\alpha \in \mathbb{N}$, and $x \in \mathbb{C}$ with
$[m + x : q^\alpha] \ne 0$ for all $m \in \mathbb{N}$,
$s \mapsto \widetilde{\zeta}_{G,q}(s, x \mid \alpha)$ is complex analytic on all of
$\mathbb{C}$. -/
theorem analyticOnNhd_weightedQGenocchiHurwitzZeta {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) (x : ℂ)
    (hx : ∀ m : ℕ, weightedQInt q α (m + x) ≠ 0) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ weightedQGenocchiHurwitzZeta q α s x) Set.univ :=
  (differentiable_weightedQGenocchiHurwitzZeta hq α x hx).differentiableOn.analyticOnNhd
    isOpen_univ

/-- Termwise complex derivative of $\widetilde{\zeta}_{G,q}(s, x \mid \alpha)$: for $\|q\| < 1$,
$\alpha \in \mathbb{N}$, $s, x \in \mathbb{C}$ with $[m + x : q^\alpha] \ne 0$ for all $m$,
$\widetilde{\zeta}'_{G,q}(s, x \mid \alpha) =
-[2 : q] \sum_{m=0}^\infty \frac{(-1)^m q^m \log [m + x : q^\alpha]}{[m + x : q^\alpha]^s}$. -/
theorem hasSum_deriv_weightedQGenocchiHurwitzZeta {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) (s x : ℂ)
    (hx : ∀ m : ℕ, weightedQInt q α (m + x) ≠ 0) :
    HasSum
      (fun m : ℕ ↦
        (-1 : ℂ) ^ m * q ^ m * Complex.log (weightedQInt q α (m + x)) /
          (weightedQInt q α (m + x)) ^ s)
      (-(deriv (fun z : ℂ ↦ weightedQGenocchiHurwitzZeta q α z x) s / qInt q 2)) := by
  let R : ℝ := ‖s‖ + 1
  obtain ⟨u, hu, hle⟩ :=
    summable_ball_bound_weightedQGenocchiHurwitzZeta hq α x hx (by positivity : 0 ≤ R)
  have hdiff_term : ∀ m : ℕ, DifferentiableOn ℂ
      (fun z : ℂ ↦ (-1 : ℂ) ^ m * q ^ m / (weightedQInt q α (m + x)) ^ z) (Metric.ball 0 R) := by
    intro m
    refine Differentiable.differentiableOn ?_
    simp_rw [div_eq_mul_inv, ← Complex.cpow_neg]
    exact (differentiable_neg.const_cpow (.inl (hx m))).const_mul _
  have hs_mem : s ∈ Metric.ball (0 : ℂ) R := by
    simp only [Metric.mem_ball, dist_zero_right, R]
    linarith
  have hhas := Complex.hasSum_deriv_of_summable_norm hu hdiff_term Metric.isOpen_ball
    (fun m z hz ↦ hle m z (by simpa [dist_zero_right] using (Metric.mem_ball.mp hz).le)) hs_mem
  have hdiff_sum : DifferentiableAt ℂ
      (fun z : ℂ ↦ ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m / (weightedQInt q α (m + x)) ^ z) s :=
    (Complex.differentiableOn_tsum_of_summable_norm hu hdiff_term Metric.isOpen_ball
      fun m z hz ↦ hle m z (by simpa [dist_zero_right] using (Metric.mem_ball.mp hz).le))
      |>.differentiableAt (Metric.isOpen_ball.mem_nhds hs_mem)
  have hderiv_mul :
      deriv (fun z : ℂ ↦ weightedQGenocchiHurwitzZeta q α z x) s = qInt q 2 *
        deriv (fun z : ℂ ↦ ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m / (weightedQInt q α (m + x)) ^ z) s := by
    have heq : (fun z : ℂ ↦ weightedQGenocchiHurwitzZeta q α z x) =
        fun z : ℂ ↦ qInt q 2 *
          ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m / (weightedQInt q α (m + x)) ^ z := rfl
    rw [heq, deriv_const_mul _ hdiff_sum]
  have hq2 : qInt q 2 ≠ 0 := by
    rw [qInt_two]
    intro h
    have hqneg : q = -1 := eq_neg_of_add_eq_zero_right h
    rw [hqneg, norm_neg, norm_one] at hq
    exact lt_irrefl 1 hq
  rw [hderiv_mul, mul_div_cancel_left₀ _ hq2]
  refine hhas.neg.congr_fun fun m ↦ ?_
  have hterm :
      (fun z : ℂ ↦ (-1 : ℂ) ^ m * q ^ m / (weightedQInt q α (m + x)) ^ z) =
        fun z : ℂ ↦ ((-1 : ℂ) ^ m * q ^ m) * (weightedQInt q α (m + x)) ^ (-z) := by
    ext z; rw [div_eq_mul_inv, ← Complex.cpow_neg]
  have hder : HasDerivAt (fun z : ℂ ↦ ((-1 : ℂ) ^ m * q ^ m) * (weightedQInt q α (m + x)) ^ (-z))
      (((-1 : ℂ) ^ m * q ^ m) *
        ((weightedQInt q α (m + x)) ^ (-s) * Complex.log (weightedQInt q α (m + x)) * (-1))) s :=
    ((hasDerivAt_neg s).const_cpow (.inl (hx m))).const_mul _
  rw [hterm, hder.deriv, div_eq_mul_inv, ← Complex.cpow_neg]
  ring

/-- Derivative of $\widetilde{\zeta}_{G,q}(s, x \mid \alpha)$ as an infinite sum. -/
theorem deriv_weightedQGenocchiHurwitzZeta {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) (s x : ℂ)
    (hx : ∀ m : ℕ, weightedQInt q α (m + x) ≠ 0) :
    deriv (fun z : ℂ ↦ weightedQGenocchiHurwitzZeta q α z x) s =
      -qInt q 2 * ∑' m : ℕ,
        (-1 : ℂ) ^ m * q ^ m * Complex.log (weightedQInt q α (m + x)) /
          (weightedQInt q α (m + x)) ^ s := by
  have hsum := (hasSum_deriv_weightedQGenocchiHurwitzZeta hq α s x hx).tsum_eq
  rw [hsum]
  have hq2 : qInt q 2 ≠ 0 := by
    rw [qInt_two]
    intro h
    have hqneg : q = -1 := eq_neg_of_add_eq_zero_right h
    rw [hqneg, norm_neg, norm_one] at hq
    exact lt_irrefl 1 hq
  field_simp [hq2]

/-- Negative-integer interpolation for the Hurwitz-type weighted $q$-Genocchi-Zeta function: for
all $\|q\| < 1$, $\alpha, n \in \mathbb{N}$ (including $n = 0$), and $x \in \mathbb{C}$,
$\widetilde{\zeta}_{G,q}(-n, x \mid \alpha) =
\frac{\widetilde{G}_{n+1,q}(x \mid \alpha)}{n + 1}$. -/
theorem weightedQGenocchiHurwitzZeta_neg_nat (q : ℂ) (α n : ℕ) (x : ℂ) :
    weightedQGenocchiHurwitzZeta q α (-(n : ℂ)) x =
      weightedQGenocchiPoly q α (n + 1) x / ((n + 1 : ℕ) : ℂ) := by
  rw [weightedQGenocchiHurwitzZeta_def, weightedQGenocchiPoly_succ_div]
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [div_eq_mul_inv, ← Complex.cpow_neg, neg_neg, Complex.cpow_natCast]

end HurwitzZetaProperties

section WeightedQZetaProperties

/-- Bridge between the weighted $q$-Genocchi-Zeta function and the Hurwitz-type function at $x = 1$:
$\widetilde{\zeta}_{G,q}(s \mid \alpha) = -q\,\widetilde{\zeta}_{G,q}(s, 1 \mid \alpha)$ for all
$q, s \in \mathbb{C}$ and $\alpha \in \mathbb{N}$. -/
theorem weightedQGenocchiZeta_eq_neg_mul_hurwitzZeta_one (q : ℂ) (α : ℕ) (s : ℂ) :
    weightedQGenocchiZeta q α s = -q * weightedQGenocchiHurwitzZeta q α s 1 := by
  rw [weightedQGenocchiZeta_def, weightedQGenocchiHurwitzZeta_def]
  have hterm :
      (fun m : ℕ ↦
        (-1 : ℂ) ^ (m + 1) * q ^ (m + 1) / (weightedQInt q α ((m + 1 : ℕ) : ℂ)) ^ s) =
      fun m : ℕ ↦
        (-q) * ((-1 : ℂ) ^ m * q ^ m / (weightedQInt q α (m + (1 : ℂ))) ^ s) := by
    ext m
    rw [pow_succ, pow_succ, Nat.cast_add_one]
    ring
  rw [hterm, tsum_mul_left]
  ring

/-- Absolute summability of the defining series of $\widetilde{\zeta}_{G,q}(s \mid \alpha)$ for all
$\|q\| < 1$, $\alpha \in \mathbb{N}$, and $s \in \mathbb{C}$. -/
theorem summable_weightedQGenocchiZetaTerm {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) (s : ℂ) :
    Summable (fun m : ℕ ↦
      (-1 : ℂ) ^ (m + 1) * q ^ (m + 1) / (weightedQInt q α ((m + 1 : ℕ) : ℂ)) ^ s) := by
  obtain ⟨u, hu, hle⟩ :=
    summable_ball_bound_weightedQGenocchiZeta hq α (norm_nonneg s)
  exact Summable.of_norm_bounded hu fun m ↦ hle m s le_rfl

/-- For every $\|q\| < 1$ and $\alpha \in \mathbb{N}$, the weighted $q$-Genocchi-Zeta function
$s \mapsto \widetilde{\zeta}_{G,q}(s \mid \alpha)$ is entire on $\mathbb{C}$. -/
theorem differentiable_weightedQGenocchiZeta {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) :
    Differentiable ℂ (weightedQGenocchiZeta q α) := by
  have heq : weightedQGenocchiZeta q α =
      fun s : ℂ ↦ -q * weightedQGenocchiHurwitzZeta q α s 1 :=
    funext (weightedQGenocchiZeta_eq_neg_mul_hurwitzZeta_one q α)
  rw [heq]
  exact (differentiable_weightedQGenocchiHurwitzZeta hq α 1 fun m ↦ by
    simpa only [← Nat.cast_add_one] using weightedQInt_ne_zero_of_pos hq α m).const_mul (-q)

/-- For every $\|q\| < 1$ and $\alpha \in \mathbb{N}$,
$s \mapsto \widetilde{\zeta}_{G,q}(s \mid \alpha)$ is complex analytic on all of $\mathbb{C}$. -/
theorem analyticOnNhd_weightedQGenocchiZeta {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) :
    AnalyticOnNhd ℂ (weightedQGenocchiZeta q α) Set.univ :=
  (differentiable_weightedQGenocchiZeta hq α).differentiableOn.analyticOnNhd isOpen_univ

/-- Derivative of $\widetilde{\zeta}_{G,q}(s \mid \alpha)$ as an infinite sum for $\|q\| < 1$
and $\alpha \in \mathbb{N}$:
$\widetilde{\zeta}'_{G,q}(s \mid \alpha) = -[2 : q] \sum_{m=1}^\infty
\frac{(-1)^m q^m \log [m : q^\alpha]}{[m : q^\alpha]^s}$. -/
theorem deriv_weightedQGenocchiZeta {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) (s : ℂ) :
    deriv (weightedQGenocchiZeta q α) s =
      -qInt q 2 * ∑' m : ℕ,
        (-1 : ℂ) ^ (m + 1) * q ^ (m + 1) * Complex.log (weightedQInt q α ((m + 1 : ℕ) : ℂ)) /
          (weightedQInt q α ((m + 1 : ℕ) : ℂ)) ^ s := by
  have hx : ∀ m : ℕ, weightedQInt q α (m + (1 : ℂ)) ≠ 0 := fun m ↦ by
    simpa only [← Nat.cast_add_one] using weightedQInt_ne_zero_of_pos hq α m
  have heq : weightedQGenocchiZeta q α =
      fun z : ℂ ↦ -q * weightedQGenocchiHurwitzZeta q α z 1 :=
    funext (weightedQGenocchiZeta_eq_neg_mul_hurwitzZeta_one q α)
  rw [heq, deriv_const_mul _ ((differentiable_weightedQGenocchiHurwitzZeta hq α 1 hx) s),
    deriv_weightedQGenocchiHurwitzZeta hq α s 1 hx]
  have hterm :
      (fun m : ℕ ↦
        (-1 : ℂ) ^ (m + 1) * q ^ (m + 1) * Complex.log (weightedQInt q α ((m + 1 : ℕ) : ℂ)) /
          (weightedQInt q α ((m + 1 : ℕ) : ℂ)) ^ s) =
      fun m : ℕ ↦
        (-q) *
          ((-1 : ℂ) ^ m * q ^ m * Complex.log (weightedQInt q α (m + (1 : ℂ))) /
            (weightedQInt q α (m + (1 : ℂ))) ^ s) := by
    ext m
    rw [pow_succ, pow_succ, Nat.cast_add_one]
    ring
  rw [hterm, tsum_mul_left]
  ring

/-- Evaluation at $s = 0$: $\widetilde{\zeta}_{G,q}(0 \mid \alpha) = -q$ for all $\|q\| < 1$ and
$\alpha \in \mathbb{N}$. -/
@[simp, grind =] theorem weightedQGenocchiZeta_zero {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) :
    weightedQGenocchiZeta q α 0 = -q := by
  rw [weightedQGenocchiZeta_eq_neg_mul_hurwitzZeta_one,
    show (0 : ℂ) = -((0 : ℕ) : ℂ) by simp,
    weightedQGenocchiHurwitzZeta_neg_nat q α 0 1,
    zero_add, Nat.cast_one, div_one, weightedQGenocchiPoly_one hq]
  ring

/-- Negative-integer interpolation for the weighted $q$-Genocchi-Zeta function: for all
$\|q\| < 1$, $\alpha \in \mathbb{N}$, and $n \ge 1$,
$\widetilde{\zeta}_{G,q}(-n \mid \alpha) = \frac{\widetilde{G}_{n+1,q}(\alpha)}{n + 1}$. -/
theorem weightedQGenocchiZeta_neg_nat {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    weightedQGenocchiZeta q α (-(n : ℂ)) =
      weightedQGenocchiNum q α (n + 1) / ((n + 1 : ℕ) : ℂ) := by
  rw [weightedQGenocchiZeta_eq_neg_mul_hurwitzZeta_one,
    weightedQGenocchiHurwitzZeta_neg_nat]
  have halt := weightedQGenocchi_alternating_sum hq α n 1
  simp only [Nat.cast_zero, Nat.cast_one, pow_one, one_mul, neg_mul, sub_neg_eq_add,
    Finset.range_one, Finset.sum_singleton, pow_zero, weightedQInt_zero,
    zero_pow (Nat.ne_zero_of_lt hn), mul_zero] at halt
  linear_combination -halt

/-- Counterexample showing that $\widetilde{\zeta}_{G,q}(-n \mid \alpha) =
\widetilde{G}_{n+1,q}(\alpha)/(n + 1)$ fails at $n = 0$ for every $\|q\| < 1$ and
$\alpha \in \mathbb{N}$, since $\widetilde{\zeta}_{G,q}(0 \mid \alpha) = -q$ while
$\widetilde{G}_{1,q}(\alpha) = 1$. -/
theorem weightedQGenocchiZeta_zero_ne_genocchi {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) :
    weightedQGenocchiZeta q α 0 ≠ weightedQGenocchiNum q α 1 / 1 := by
  rw [weightedQGenocchiZeta_zero hq, weightedQGenocchiNum_one hq, div_one]
  intro h
  have hqneg : q = -1 := by linear_combination -h
  rw [hqneg, norm_neg, norm_one] at hq
  exact lt_irrefl 1 hq

end WeightedQZetaProperties

section AnalyticContinuationNumbers

/-- For $\|q\| < 1$ and $\alpha \in \mathbb{N}$, $\widetilde{G}_q(1 : \alpha) = -q$. -/
@[simp, grind =] theorem weightedQGenocchiCont_one {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) :
    weightedQGenocchiCont q α 1 = -q := by
  rw [weightedQGenocchiCont_def, sub_self, weightedQGenocchiZeta_zero hq, one_mul]

/-- Interpolation property of $\widetilde{G}_q(n : \alpha)$: for all $\|q\| < 1$,
$\alpha \in \mathbb{N}$, and $n \in \mathbb{N}$ with $n \ne 1$ (i.e., $n = 0$ or $n \ge 2$),
$\widetilde{G}_q(n : \alpha) = \widetilde{G}_{n,q}(\alpha)$. -/
theorem weightedQGenocchiCont_natCast {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) {n : ℕ} (hn : n ≠ 1) :
    weightedQGenocchiCont q α n = weightedQGenocchiNum q α n := by
  rcases n with _ | _ | k
  · simp
  · exact absurd rfl hn
  · have hge : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    rw [weightedQGenocchiCont_def, show (1 : ℂ) - ((k + 2 : ℕ) : ℂ) = -((k + 1 : ℕ) : ℂ) by
      push_cast; ring, weightedQGenocchiZeta_neg_nat hq α hge]
    have hk2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact mul_div_cancel₀ _ hk2

/-- Counterexample showing that $\widetilde{G}_q(n : \alpha) = \widetilde{G}_{n,q}(\alpha)$ fails
at $n = 1$ for every $\|q\| < 1$ and $\alpha \in \mathbb{N}$:
$\widetilde{G}_q(1 : \alpha) = -q \ne 1 = \widetilde{G}_{1,q}(\alpha)$. -/
theorem weightedQGenocchiCont_one_ne_num_one {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) :
    weightedQGenocchiCont q α 1 ≠ weightedQGenocchiNum q α 1 := by
  rw [weightedQGenocchiCont_one hq, weightedQGenocchiNum_one hq]
  intro h
  have hqneg : q = -1 := by linear_combination -h
  rw [hqneg, norm_neg, norm_one] at hq
  exact lt_irrefl 1 hq

/-- For every $\|q\| < 1$ and $\alpha \in \mathbb{N}$, the analytic continuation
$s \mapsto \widetilde{G}_q(s : \alpha)$ is entire on $\mathbb{C}$. -/
theorem differentiable_weightedQGenocchiCont {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) :
    Differentiable ℂ (weightedQGenocchiCont q α) := by
  have heq : weightedQGenocchiCont q α = fun s : ℂ ↦ s * weightedQGenocchiZeta q α (1 - s) := rfl
  rw [heq]
  exact differentiable_id.mul
    ((differentiable_weightedQGenocchiZeta hq α).comp (differentiable_const (1 : ℂ) |>.sub
      differentiable_id))

/-- For every $\|q\| < 1$ and $\alpha \in \mathbb{N}$,
$s \mapsto \widetilde{G}_q(s : \alpha)$ is complex analytic on all of $\mathbb{C}$. -/
theorem analyticOnNhd_weightedQGenocchiCont {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) :
    AnalyticOnNhd ℂ (weightedQGenocchiCont q α) Set.univ :=
  (differentiable_weightedQGenocchiCont hq α).differentiableOn.analyticOnNhd isOpen_univ

/-- Forward functional relation: for all $q \in \mathbb{C}$, $\alpha \in \mathbb{N}$, and
$s \ne -1$,
$\frac{\widetilde{G}_q(s + 1 : \alpha)}{s + 1} = \widetilde{\zeta}_{G,q}(-s \mid \alpha)$. -/
theorem weightedQGenocchiCont_add_one_div (q : ℂ) (α : ℕ) {s : ℂ} (hs : s ≠ -1) :
    weightedQGenocchiCont q α (s + 1) / (s + 1) = weightedQGenocchiZeta q α (-s) := by
  have hs1 : s + 1 ≠ 0 := by
    intro h
    exact hs (eq_neg_of_add_eq_zero_left h)
  rw [weightedQGenocchiCont_def, show (1 : ℂ) - (s + 1) = -s by ring, mul_div_cancel_left₀ _ hs1]

/-- Reflected functional relation: for all $q \in \mathbb{C}$, $\alpha \in \mathbb{N}$, and
$s \ne 1$,
$\frac{\widetilde{G}_q(-s + 1 : \alpha)}{-s + 1} = \widetilde{\zeta}_{G,q}(s \mid \alpha)$. -/
theorem weightedQGenocchiCont_one_sub_div (q : ℂ) (α : ℕ) {s : ℂ} (hs : s ≠ 1) :
    weightedQGenocchiCont q α (-s + 1) / (-s + 1) = weightedQGenocchiZeta q α s := by
  have hns : -s ≠ -1 := fun h ↦ hs (neg_inj.mp h)
  simpa only [neg_neg] using weightedQGenocchiCont_add_one_div q α hns

/-- Integer-point specialization for $n \in \mathbb{N} \setminus \{1\}$:
$\frac{\widetilde{G}_q(-n + 1 : \alpha)}{-n + 1} = \widetilde{\zeta}_{G,q}(n \mid \alpha)$. -/
theorem weightedQGenocchiCont_one_sub_nat_div (q : ℂ) (α : ℕ) {n : ℕ} (hn : n ≠ 1) :
    weightedQGenocchiCont q α (-(n : ℂ) + 1) / (-(n : ℂ) + 1) = weightedQGenocchiZeta q α n :=
  weightedQGenocchiCont_one_sub_div q α (by exact_mod_cast hn)

/-- Repaired derivative identity for $\widetilde{G}_q(s + 1 : \alpha)$: for $\|q\| < 1$,
$\alpha \in \mathbb{N}$, and $s \in \mathbb{C}$,
$\frac{d}{ds}\widetilde{G}_q(s + 1 : \alpha) = \widetilde{\zeta}_{G,q}(-s \mid \alpha) -
(s + 1)\,\widetilde{\zeta}'_{G,q}(-s \mid \alpha)$. -/
theorem hasDerivAt_weightedQGenocchiCont_add_one {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ weightedQGenocchiCont q α (z + 1))
      (weightedQGenocchiZeta q α (-s) - (s + 1) * deriv (weightedQGenocchiZeta q α) (-s)) s := by
  have heq : (fun z : ℂ ↦ weightedQGenocchiCont q α (z + 1)) =
      fun z : ℂ ↦ (z + 1) * weightedQGenocchiZeta q α (-z) := by
    ext z
    rw [weightedQGenocchiCont_def, show (1 : ℂ) - (z + 1) = -z by ring]
  rw [heq]
  have hlin : HasDerivAt (fun z : ℂ ↦ z + 1) 1 s := (hasDerivAt_id s).add_const 1
  have hneg : HasDerivAt (fun z : ℂ ↦ -z) (-1) s := (hasDerivAt_id s).neg
  have hzeta : HasDerivAt (fun z : ℂ ↦ weightedQGenocchiZeta q α (-z))
      (deriv (weightedQGenocchiZeta q α) (-s) * -1) s :=
    ((differentiable_weightedQGenocchiZeta hq α) (-s)).hasDerivAt.comp s hneg
  convert hlin.mul hzeta using 1
  ring

/-- Repaired divided derivative relation: for $\|q\| < 1$, $\alpha \in \mathbb{N}$, and $s \ne -1$,
$\frac{\widetilde{G}'_q(s + 1 : \alpha)}{s + 1} =
\frac{\widetilde{\zeta}_{G,q}(-s \mid \alpha)}{s + 1} -
\widetilde{\zeta}'_{G,q}(-s \mid \alpha)$. -/
theorem deriv_weightedQGenocchiCont_add_one_div {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) {s : ℂ}
    (hs : s ≠ -1) :
    deriv (weightedQGenocchiCont q α) (s + 1) / (s + 1) =
      weightedQGenocchiZeta q α (-s) / (s + 1) - deriv (weightedQGenocchiZeta q α) (-s) := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z + 1) 1 s := (hasDerivAt_id s).add_const 1
  have hcomp : HasDerivAt (weightedQGenocchiCont q α ∘ fun z : ℂ ↦ z + 1)
      (deriv (weightedQGenocchiCont q α) (s + 1) * 1) s :=
    ((differentiable_weightedQGenocchiCont hq α) (s + 1)).hasDerivAt.comp s h1
  have hd := hcomp.unique (hasDerivAt_weightedQGenocchiCont_add_one hq α s)
  rw [mul_one] at hd
  have hs1 : s + 1 ≠ 0 := by
    intro h
    exact hs (eq_neg_of_add_eq_zero_left h)
  rw [hd, sub_div, mul_div_cancel_left₀ _ hs1]

/-- Even-integer specialization ($s = 2n$) of the repaired derivative relation: for $\|q\| < 1$
and $n, \alpha \in \mathbb{N}$,
$\frac{\widetilde{G}'_q(2n + 1 : \alpha)}{2n + 1} =
\frac{\widetilde{\zeta}_{G,q}(-2n \mid \alpha)}{2n + 1} -
\widetilde{\zeta}'_{G,q}(-2n \mid \alpha)$. -/
theorem deriv_weightedQGenocchiCont_two_mul_add_one_div {q : ℂ} (hq : ‖q‖ < 1) (α n : ℕ) :
    deriv (weightedQGenocchiCont q α) (2 * (n : ℂ) + 1) / (2 * (n : ℂ) + 1) =
      weightedQGenocchiZeta q α (-(2 * (n : ℂ))) / (2 * (n : ℂ) + 1) -
        deriv (weightedQGenocchiZeta q α) (-(2 * (n : ℂ))) := by
  refine deriv_weightedQGenocchiCont_add_one_div hq α ?_
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat,
    Complex.natCast_im, mul_zero, sub_zero, Complex.neg_re, Complex.one_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma norm_deriv_weightedQGenocchiZeta_le_of_quarter :
    ‖deriv (weightedQGenocchiZeta (1 / 4 : ℂ) 1) 0‖ ≤ 5 / 144 := by
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  rw [deriv_weightedQGenocchiZeta hq 1 0]
  have hq2 : ‖-qInt (1 / 4 : ℂ) 2‖ = 5 / 4 := by
    rw [norm_neg, qInt_two]
    norm_num
  have hterm0 :
      (-1 : ℂ) ^ (0 + 1) * (1 / 4 : ℂ) ^ (0 + 1) *
          Complex.log (weightedQInt (1 / 4 : ℂ) 1 ((0 + 1 : ℕ) : ℂ)) /
        (weightedQInt (1 / 4 : ℂ) 1 ((0 + 1 : ℕ) : ℂ)) ^ (0 : ℂ) = 0 := by
    simp [weightedQInt_of_ne_zero _ one_ne_zero]
  have hs : Summable (fun m : ℕ ↦
      (-1 : ℂ) ^ (m + 1) * (1 / 4 : ℂ) ^ (m + 1) *
        Complex.log (weightedQInt (1 / 4 : ℂ) 1 ((m + 1 : ℕ) : ℂ)) /
        (weightedQInt (1 / 4 : ℂ) 1 ((m + 1 : ℕ) : ℂ)) ^ (0 : ℂ)) := by
    have hq2ne : qInt (1 / 4 : ℂ) 2 ≠ 0 := by rw [qInt_two]; norm_num
    have hhas := hasSum_deriv_weightedQGenocchiHurwitzZeta hq 1 0 1 (fun m ↦ by
      simpa only [← Nat.cast_add_one] using weightedQInt_ne_zero_of_pos hq 1 m)
    have hmul := hhas.summable.mul_left (-(1 / 4 : ℂ))
    refine hmul.congr fun m ↦ ?_
    rw [pow_succ, pow_succ, Nat.cast_add_one]
    ring
  rw [norm_mul, hq2, ← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one, hterm0, zero_add]
  have hdom : HasSum (fun m : ℕ ↦ (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (m + 2)) (1 / 36 : ℝ) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
      ((1 / 3 : ℝ) * (1 / 4 : ℝ) ^ 2)
    have hval : (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ 2 * (1 - 1 / 4 : ℝ)⁻¹ = 1 / 36 := by norm_num
    rw [hval] at hg
    refine hg.congr_fun fun m ↦ ?_
    rw [pow_add]
    ring
  have hle : ∀ m : ℕ,
      ‖(-1 : ℂ) ^ (m + 1 + 1) * (1 / 4 : ℂ) ^ (m + 1 + 1) *
          Complex.log (weightedQInt (1 / 4 : ℂ) 1 ((m + 1 + 1 : ℕ) : ℂ)) /
          (weightedQInt (1 / 4 : ℂ) 1 ((m + 1 + 1 : ℕ) : ℂ)) ^ (0 : ℂ)‖ ≤
        (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (m + 2) := by
    intro m
    rw [Complex.cpow_zero, div_one, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, norm_pow, show (‖(1 / 4 : ℂ)‖ : ℝ) = 1 / 4 by norm_num,
      show m + 1 + 1 = m + 2 by omega]
    have hval : weightedQInt (1 / 4 : ℂ) 1 ((m + 2 : ℕ) : ℂ) =
        (((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (m + 2)) : ℝ) : ℂ) := by
      rw [weightedQInt_of_ne_zero _ one_ne_zero, Nat.cast_one, one_mul, Complex.cpow_natCast,
        pow_one]
      push_cast
      ring
    have hpos : 0 < (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (m + 2)) := by
      have hp : (1 / 4 : ℝ) ^ (m + 2) ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hge1 : 1 ≤ (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (m + 2)) := by
      have hp : (1 / 4 : ℝ) ^ (m + 2) ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hle43 : (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (m + 2)) ≤ 4 / 3 := by
      have hp : 0 ≤ (1 / 4 : ℝ) ^ (m + 2) := pow_nonneg (by norm_num) _
      linarith
    rw [hval, ← Complex.ofReal_log hpos.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hge1)]
    have hlog_le : Real.log ((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (m + 2))) ≤ 1 / 3 := by
      calc Real.log ((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (m + 2)))
          ≤ (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (m + 2)) - 1 := Real.log_le_sub_one_of_pos hpos
        _ ≤ 4 / 3 - 1 := by linarith
        _ = 1 / 3 := by norm_num
    calc (1 / 4 : ℝ) ^ (m + 2) * Real.log ((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (m + 2)))
        ≤ (1 / 4 : ℝ) ^ (m + 2) * (1 / 3) :=
          mul_le_mul_of_nonneg_left hlog_le (pow_nonneg (by norm_num) _)
      _ = (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (m + 2) := by ring
  have htsum_le := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
    hdom.summable)
  have hsum_bd :
      ∑' m : ℕ, ‖(-1 : ℂ) ^ (m + 1 + 1) * (1 / 4 : ℂ) ^ (m + 1 + 1) *
          Complex.log (weightedQInt (1 / 4 : ℂ) 1 ((m + 1 + 1 : ℕ) : ℂ)) /
          (weightedQInt (1 / 4 : ℂ) 1 ((m + 1 + 1 : ℕ) : ℂ)) ^ (0 : ℂ)‖ ≤ 1 / 36 := by
    calc ∑' m : ℕ, _
        ≤ ∑' m : ℕ, (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (m + 2) :=
          Summable.tsum_le_tsum hle
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hdom.summable) hdom.summable
      _ = 1 / 36 := hdom.tsum_eq
  calc (5 / 4 : ℝ) * ‖∑' m : ℕ, _‖
      ≤ (5 / 4 : ℝ) * (1 / 36) := mul_le_mul_of_nonneg_left (htsum_le.trans hsum_bd) (by norm_num)
    _ = 5 / 144 := by norm_num

/-- Counterexample at $s = 0$ ($n = 0$, $q = 1/4$, $\alpha = 1$) refuting the printed derivative
identity $\widetilde{G}'_q(s + 1 : \alpha)/(s + 1) = \widetilde{\zeta}'_{G,q}(-s \mid \alpha)$
(and $\widetilde{G}'_q(2n + 1 : \alpha)/(2n + 1) = \widetilde{\zeta}'_{G,q}(-2n \mid \alpha)$),
as well as its sign-flipped variant without the quotient-rule term. -/
theorem printed_deriv_eq_counterexample_zero :
    deriv (weightedQGenocchiCont (1 / 4 : ℂ) 1) (2 * (0 : ℕ) + 1) / (2 * (0 : ℕ) + 1) ≠
        deriv (weightedQGenocchiZeta (1 / 4 : ℂ) 1) (-(2 * (0 : ℕ))) ∧
      deriv (weightedQGenocchiCont (1 / 4 : ℂ) 1) (2 * (0 : ℕ) + 1) / (2 * (0 : ℕ) + 1) ≠
        -deriv (weightedQGenocchiZeta (1 / 4 : ℂ) 1) (-(2 * (0 : ℕ))) := by
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hrep := deriv_weightedQGenocchiCont_two_mul_add_one_div hq 1 0
  simp only [Nat.cast_zero, mul_zero, zero_add, neg_zero, weightedQGenocchiZeta_zero hq,
    div_one] at hrep ⊢
  have hbd := norm_deriv_weightedQGenocchiZeta_le_of_quarter
  constructor
  · intro heq
    rw [heq] at hrep
    have h2 : 2 * deriv (weightedQGenocchiZeta (1 / 4 : ℂ) 1) 0 = -(1 / 4 : ℂ) := by
      linear_combination hrep
    have hn : ‖2 * deriv (weightedQGenocchiZeta (1 / 4 : ℂ) 1) 0‖ = 1 / 4 := by
      rw [h2]; norm_num
    rw [norm_mul, Complex.norm_ofNat] at hn
    linarith
  · intro heq
    rw [heq] at hrep
    have hz : (-(1 / 4 : ℂ)) = 0 := by linear_combination -hrep
    norm_num at hz

private lemma weightedQGenocchiNum_eighth_one_three :
    weightedQGenocchiNum (1 / 8 : ℂ) 1 3 = -448 / 1235 := by
  have hq : ‖(1 / 8 : ℂ)‖ < 1 := by norm_num
  have h := weightedQGenocchiNum_succ_div_eq_binomial_sum hq one_ne_zero 2
  simp only [qInt_two, Nat.cast_one, qInt_one, one_pow, one_mul, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.choose_zero_right, Nat.choose_self,
    show Nat.choose 2 1 = 2 by decide] at h
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  change weightedQGenocchiNum (1 / 8 : ℂ) 1 3 / (3 : ℂ) = _ at h
  rw [div_eq_iff h3] at h
  rw [h]
  norm_num

private lemma norm_deriv_weightedQGenocchiZeta_neg_two_le_of_eighth :
    ‖deriv (weightedQGenocchiZeta (1 / 8 : ℂ) 1) (-2)‖ ≤ 9 / 2401 := by
  have hq : ‖(1 / 8 : ℂ)‖ < 1 := by norm_num
  rw [deriv_weightedQGenocchiZeta hq 1 (-2)]
  have hq2 : ‖-qInt (1 / 8 : ℂ) 2‖ = 9 / 8 := by
    rw [norm_neg, qInt_two]
    norm_num
  have hterm0 :
      (-1 : ℂ) ^ (0 + 1) * (1 / 8 : ℂ) ^ (0 + 1) *
          Complex.log (weightedQInt (1 / 8 : ℂ) 1 ((0 + 1 : ℕ) : ℂ)) /
        (weightedQInt (1 / 8 : ℂ) 1 ((0 + 1 : ℕ) : ℂ)) ^ (-2 : ℂ) = 0 := by
    simp [weightedQInt_of_ne_zero _ one_ne_zero]
  have hs : Summable (fun m : ℕ ↦
      (-1 : ℂ) ^ (m + 1) * (1 / 8 : ℂ) ^ (m + 1) *
        Complex.log (weightedQInt (1 / 8 : ℂ) 1 ((m + 1 : ℕ) : ℂ)) /
        (weightedQInt (1 / 8 : ℂ) 1 ((m + 1 : ℕ) : ℂ)) ^ (-2 : ℂ)) := by
    have hhas := hasSum_deriv_weightedQGenocchiHurwitzZeta hq 1 (-2) 1 (fun m ↦ by
      simpa only [← Nat.cast_add_one] using weightedQInt_ne_zero_of_pos hq 1 m)
    have hmul := hhas.summable.mul_left (-(1 / 8 : ℂ))
    refine hmul.congr fun m ↦ ?_
    rw [pow_succ, pow_succ, Nat.cast_add_one]
    ring
  rw [norm_mul, hq2, ← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one, hterm0, zero_add]
  have hdom : HasSum (fun m : ℕ ↦ (64 / 343 : ℝ) * (1 / 8 : ℝ) ^ (m + 2)) (8 / 2401 : ℝ) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).mul_left
      ((64 / 343 : ℝ) * (1 / 8 : ℝ) ^ 2)
    have hval : (64 / 343 : ℝ) * (1 / 8 : ℝ) ^ 2 * (1 - 1 / 8 : ℝ)⁻¹ = 8 / 2401 := by norm_num
    rw [hval] at hg
    refine hg.congr_fun fun m ↦ ?_
    rw [pow_add]
    ring
  have hle : ∀ m : ℕ,
      ‖(-1 : ℂ) ^ (m + 1 + 1) * (1 / 8 : ℂ) ^ (m + 1 + 1) *
          Complex.log (weightedQInt (1 / 8 : ℂ) 1 ((m + 1 + 1 : ℕ) : ℂ)) /
          (weightedQInt (1 / 8 : ℂ) 1 ((m + 1 + 1 : ℕ) : ℂ)) ^ (-2 : ℂ)‖ ≤
        (64 / 343 : ℝ) * (1 / 8 : ℝ) ^ (m + 2) := by
    intro m
    have hval : weightedQInt (1 / 8 : ℂ) 1 ((m + 2 : ℕ) : ℂ) =
        (((8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ (m + 2)) : ℝ) : ℂ) := by
      rw [weightedQInt_of_ne_zero _ one_ne_zero, Nat.cast_one, one_mul, Complex.cpow_natCast,
        pow_one]
      push_cast
      ring
    have hpos : 0 < (8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ (m + 2)) := by
      have hp : (1 / 8 : ℝ) ^ (m + 2) ≤ (1 / 8 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hge1 : 1 ≤ (8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ (m + 2)) := by
      have hp : (1 / 8 : ℝ) ^ (m + 2) ≤ (1 / 8 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hle87 : (8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ (m + 2)) ≤ 8 / 7 := by
      have hp : 0 ≤ (1 / 8 : ℝ) ^ (m + 2) := pow_nonneg (by norm_num) _
      linarith
    rw [div_eq_mul_inv, ← Complex.cpow_neg, neg_neg, Complex.cpow_two, norm_mul, norm_mul,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow,
      show (‖(1 / 8 : ℂ)‖ : ℝ) = 1 / 8 by norm_num, show m + 1 + 1 = m + 2 by omega, hval,
      ← Complex.ofReal_log hpos.le, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hge1), abs_of_nonneg hpos.le]
    have hlog_le : Real.log ((8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ (m + 2))) ≤ 1 / 7 := by
      calc Real.log ((8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ (m + 2)))
          ≤ (8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ (m + 2)) - 1 := Real.log_le_sub_one_of_pos hpos
        _ ≤ 8 / 7 - 1 := by linarith
        _ = 1 / 7 := by norm_num
    have hsq_le : ((8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ (m + 2))) ^ 2 ≤ (8 / 7 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hpos.le hle87 2
    calc (1 / 8 : ℝ) ^ (m + 2) * Real.log ((8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ (m + 2))) *
          ((8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ (m + 2))) ^ 2
        ≤ (1 / 8 : ℝ) ^ (m + 2) * (1 / 7) * (8 / 7 : ℝ) ^ 2 := by
          have := Real.log_nonneg hge1
          gcongr
      _ = (64 / 343 : ℝ) * (1 / 8 : ℝ) ^ (m + 2) := by ring
  have htsum_le := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
    hdom.summable)
  have hsum_bd :
      ∑' m : ℕ, ‖(-1 : ℂ) ^ (m + 1 + 1) * (1 / 8 : ℂ) ^ (m + 1 + 1) *
          Complex.log (weightedQInt (1 / 8 : ℂ) 1 ((m + 1 + 1 : ℕ) : ℂ)) /
          (weightedQInt (1 / 8 : ℂ) 1 ((m + 1 + 1 : ℕ) : ℂ)) ^ (-2 : ℂ)‖ ≤ 8 / 2401 := by
    calc ∑' m : ℕ, _
        ≤ ∑' m : ℕ, (64 / 343 : ℝ) * (1 / 8 : ℝ) ^ (m + 2) :=
          Summable.tsum_le_tsum hle
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hdom.summable) hdom.summable
      _ = 8 / 2401 := hdom.tsum_eq
  calc (9 / 8 : ℝ) * ‖∑' m : ℕ, _‖
      ≤ (9 / 8 : ℝ) * (8 / 2401) := mul_le_mul_of_nonneg_left (htsum_le.trans hsum_bd) (by norm_num)
    _ = 9 / 2401 := by norm_num

/-- Positive-index ($n = 1$, $2n + 1 = 3$, $q = 1/8$, $\alpha = 1$) counterexample refuting the
printed derivative identity $\widetilde{G}'_q(2n + 1 : \alpha)/(2n + 1) =
\widetilde{\zeta}'_{G,q}(-2n \mid \alpha)$ and its sign-flipped variant even for $n \ge 1$
(where $\widetilde{G}_{2n+1,q}(\alpha) \ne 0$ for $0 < |q| < 1$). -/
theorem printed_deriv_eq_counterexample_two :
    deriv (weightedQGenocchiCont (1 / 8 : ℂ) 1) (2 * (1 : ℕ) + 1) / (2 * (1 : ℕ) + 1) ≠
        deriv (weightedQGenocchiZeta (1 / 8 : ℂ) 1) (-(2 * (1 : ℕ))) ∧
      deriv (weightedQGenocchiCont (1 / 8 : ℂ) 1) (2 * (1 : ℕ) + 1) / (2 * (1 : ℕ) + 1) ≠
        -deriv (weightedQGenocchiZeta (1 / 8 : ℂ) 1) (-(2 * (1 : ℕ))) := by
  have hq : ‖(1 / 8 : ℂ)‖ < 1 := by norm_num
  have hrep := deriv_weightedQGenocchiCont_two_mul_add_one_div hq 1 1
  simp only [Nat.cast_one, mul_one, show (2 : ℂ) + 1 = 3 by norm_num] at hrep ⊢
  have hzeta : weightedQGenocchiZeta (1 / 8 : ℂ) 1 (-2) = -448 / 3705 := by
    rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, weightedQGenocchiZeta_neg_nat hq 1 (by decide),
      show (2 + 1 : ℕ) = 3 by rfl, weightedQGenocchiNum_eighth_one_three]
    norm_num
  have hbd := norm_deriv_weightedQGenocchiZeta_neg_two_le_of_eighth
  rw [hzeta] at hrep
  constructor
  · intro heq
    rw [heq] at hrep
    have h2 : 2 * deriv (weightedQGenocchiZeta (1 / 8 : ℂ) 1) (-2) = (-448 / 3705 : ℂ) / 3 := by
      linear_combination hrep
    have hn : ‖2 * deriv (weightedQGenocchiZeta (1 / 8 : ℂ) 1) (-2)‖ = 448 / 11115 := by
      rw [h2]; norm_num
    rw [norm_mul, Complex.norm_ofNat] at hn
    linarith
  · intro heq
    rw [heq] at hrep
    have hz : (-448 / 3705 : ℂ) / 3 = 0 := by linear_combination -hrep
    norm_num at hz

end AnalyticContinuationNumbers

section AsymptoticsAndLimit

/-- Sufficient condition for the uniform lower bound $\|[m : q^\alpha]\| \ge c > 1$ ($m \ge 2$):
for positive real $q \in (0, 1)$ and any $\alpha \in \mathbb{N}$, there exists $c > 1$ with
$c \le \|[m : q^\alpha]\|$ for all $m \ge 2$. -/
theorem exists_norm_weightedQInt_ge_of_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α : ℕ) :
    ∃ c : ℝ, 1 < c ∧ ∀ m : ℕ, 2 ≤ m → c ≤ ‖weightedQInt (q : ℂ) α m‖ := by
  by_cases hα : α = 0
  · subst hα
    refine ⟨2, by norm_num, fun m hm ↦ ?_⟩
    rw [weightedQInt_zero_left, Complex.norm_natCast]
    exact_mod_cast hm
  · refine ⟨1 + q ^ α, by linarith [pow_pos hq0 α], fun m hm ↦ ?_⟩
    have hq_norm : ‖(q : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]
      exact hq1
    rw [weightedQInt_natCast_eq_qBracket_of_norm_lt_one hq_norm α m, qBracket_natCast]
    have hsum : (QAnalogue.qInt ((q : ℂ) ^ α) m) =
        ((∑ j ∈ Finset.range m, (q ^ α) ^ j : ℝ) : ℂ) := by
      have hcast : ((q : ℂ) ^ α) = (((q ^ α : ℝ) : ℂ)) := by push_cast; rfl
      rw [hcast, QAnalogue.qInt_def]
      push_cast
      rfl
    rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    · have h2 : (2 : ℕ) ≤ m := hm
      have hsub : Finset.range 2 ⊆ Finset.range m := Finset.range_mono h2
      have hle : ∑ j ∈ Finset.range 2, (q ^ α) ^ j ≤ ∑ j ∈ Finset.range m, (q ^ α) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg (pow_nonneg hq0.le α) _
      simpa [Finset.sum_range_succ, pow_zero, pow_one] using hle
    · exact Finset.sum_nonneg fun _ _ ↦ pow_nonneg (pow_nonneg hq0.le α) _

/-- General complex criterion for a uniform lower bound $\|[m : q^\alpha]\| \ge c > 1$ ($m \ge 2$):
for $\|q\| < 1$, if $\|[m : q^\alpha]\| > 1$ for every $m \ge 2$ and either $\alpha = 0$ or
$\|1 - q^\alpha\| < 1$, then $\inf_{m \ge 2} \|[m : q^\alpha]\| > 1$. -/
theorem exists_norm_weightedQInt_ge_of_forall_one_lt {q : ℂ} (hq : ‖q‖ < 1) {α : ℕ}
    (hm : ∀ m : ℕ, 2 ≤ m → 1 < ‖weightedQInt q α m‖)
    (hlim : α = 0 ∨ ‖1 - q ^ α‖ < 1) :
    ∃ c : ℝ, 1 < c ∧ ∀ m : ℕ, 2 ≤ m → c ≤ ‖weightedQInt q α m‖ := by
  by_cases hα : α = 0
  · subst hα
    refine ⟨2, by norm_num, fun m h2 ↦ ?_⟩
    rw [weightedQInt_zero_left, Complex.norm_natCast]
    exact_mod_cast h2
  · replace hlim : ‖1 - q ^ α‖ < 1 := hlim.resolve_left hα
    have h1q_pos : 0 < ‖1 - q ^ α‖ := by
      rw [norm_pos_iff]
      intro h0
      have h1 : q ^ α = 1 := (sub_eq_zero.mp h0).symm
      have hn : ‖q ^ α‖ = 1 := by rw [h1, norm_one]
      rw [norm_pow] at hn
      have hlt : ‖q‖ ^ α < 1 := pow_lt_one₀ (norm_nonneg q) hq hα
      linarith
    let c₀ : ℝ := (1 + 1 / ‖1 - q ^ α‖) / 2
    have hc₀_gt : 1 < c₀ := by
      have hgt : 1 < 1 / ‖1 - q ^ α‖ := (one_lt_div h1q_pos).mpr hlim
      dsimp [c₀]
      linarith
    have hqα_lt : ‖q‖ ^ α < 1 := pow_lt_one₀ (norm_nonneg q) hq hα
    let δ : ℝ := (1 - ‖1 - q ^ α‖) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg (norm_nonneg q) α) hqα_lt) δ hδ_pos
    let M' : ℕ := max 2 M
    have htail : ∀ m : ℕ, M' ≤ m → c₀ ≤ ‖weightedQInt q α m‖ := by
      intro m hm'
      have hmM : M ≤ m := (le_max_right 2 M).trans hm'
      have hq_lt : ‖q‖ ^ (α * m) < δ := by
        have hd := hM m hmM
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (pow_nonneg (norm_nonneg q) α) m),
          ← pow_mul] at hd
        exact hd
      rw [weightedQInt_of_ne_zero q hα, ← Nat.cast_mul, Complex.cpow_natCast, norm_div]
      have hnum : 1 - δ ≤ ‖q ^ (α * m) - 1‖ := by
        have htri : ‖(1 : ℂ)‖ ≤ ‖q ^ (α * m) - 1‖ + ‖q ^ (α * m)‖ := by
          simpa [norm_sub_rev, add_comm] using norm_le_norm_add_norm_sub' (1 : ℂ) (q ^ (α * m))
        rw [norm_one, norm_pow] at htri
        linarith
      have hden_eq : ‖q ^ α - 1‖ = ‖1 - q ^ α‖ := norm_sub_rev _ _
      rw [hden_eq]
      have hfrac : c₀ ≤ (1 - δ) / ‖1 - q ^ α‖ := by
        have hnum_eq : 1 - δ = (1 + ‖1 - q ^ α‖) / 2 := by dsimp [δ]; ring
        rw [hnum_eq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have heq : (1 + 1 / ‖1 - q ^ α‖) * ‖1 - q ^ α‖ = ‖1 - q ^ α‖ + 1 := by
          field_simp [h1q_pos.ne']
        have hsub : (1 + ‖1 - q ^ α‖) * 2 - (1 + 1 / ‖1 - q ^ α‖) / 2 * (2 * ‖1 - q ^ α‖) =
            1 + ‖1 - q ^ α‖ := by
          calc (1 + ‖1 - q ^ α‖) * 2 - (1 + 1 / ‖1 - q ^ α‖) / 2 * (2 * ‖1 - q ^ α‖)
              = (1 + ‖1 - q ^ α‖) * 2 - (1 + 1 / ‖1 - q ^ α‖) * ‖1 - q ^ α‖ := by ring
            _ = (1 + ‖1 - q ^ α‖) * 2 - (‖1 - q ^ α‖ + 1) := by rw [heq]
            _ = 1 + ‖1 - q ^ α‖ := by ring
        have hpos_sum : 0 ≤ 1 + ‖1 - q ^ α‖ := by linarith [h1q_pos]
        change (1 + 1 / ‖1 - q ^ α‖) * (2 * ‖1 - q ^ α‖) ≤ (1 + ‖1 - q ^ α‖) * 2
        have hmul_pos : 0 < (1 / 2 : ℝ) := by norm_num
        nlinarith [hsub]
      exact hfrac.trans (div_le_div_of_nonneg_right hnum h1q_pos.le)
    let S : Finset ℕ := Finset.Ico 2 M'
    by_cases hS : S.Nonempty
    · refine ⟨min c₀ (S.inf' hS fun m ↦ ‖weightedQInt q α m‖), ?_, fun m hm2 ↦ ?_⟩
      · exact lt_min hc₀_gt
          ((Finset.lt_inf'_iff hS).mpr fun m hmS ↦ hm m (Finset.mem_Ico.mp hmS).1)
      · rcases le_or_gt M' m with hm' | hm'
        · exact (min_le_left _ _).trans (htail m hm')
        · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hm2, hm'⟩))
    · refine ⟨c₀, hc₀_gt, fun m hm2 ↦ htail m ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty, Finset.Ico_eq_empty_iff] at hS
      omega

private lemma qInt_two_mul_neg_eq_neg_sq_mul_qInt_inv {q : ℂ} (hq0 : q ≠ 0) :
    -q * qInt q 2 = -q ^ 2 * qInt q⁻¹ 2 := by
  rw [qInt_two, qInt_two]; field_simp [hq0]; ring

/-- Asymptotic limit of $\widetilde{\zeta}_{G,q}(n \mid \alpha)$ as $n \to \infty$: for
$\|q\| < 1$, $\alpha \in \mathbb{N}$, and any uniform lower bound $\|[m : q^\alpha]\| \ge c > 1$
($m \ge 2$), $\lim_{n\to\infty} \widetilde{\zeta}_{G,q}(n \mid \alpha) = -q[2 : q]$ (and equals
$-q^2 [2 : q^{-1}]$ when $q \ne 0$). -/
theorem tendsto_weightedQGenocchiZeta_natCast {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ)
    (hc : ∃ c : ℝ, 1 < c ∧ ∀ m : ℕ, 2 ≤ m → c ≤ ‖weightedQInt q α m‖) :
    Filter.Tendsto (fun n : ℕ ↦ weightedQGenocchiZeta q α n) Filter.atTop
      (𝓝 (-q * qInt q 2)) := by
  obtain ⟨c, hc1, hcle⟩ := hc
  have hc0 : 0 < c := by linarith
  have hsplit : ∀ n : ℕ,
      weightedQGenocchiZeta q α n =
        -q * qInt q 2 +
          qInt q 2 * ∑' m : ℕ,
            (-1 : ℂ) ^ (m + 2) * q ^ (m + 2) / (weightedQInt q α ((m + 2 : ℕ) : ℂ)) ^ n := by
    intro n
    rw [weightedQGenocchiZeta_def]
    have hs := summable_weightedQGenocchiZetaTerm hq α n
    rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    have hw1 : weightedQInt q α ((0 + 1 : ℕ) : ℂ) = 1 := by
      rw [zero_add, Nat.cast_one]
      by_cases hα : α = 0
      · subst hα; simp
      · refine weightedQInt_one (Or.inr fun h ↦ ?_)
        have hn : ‖q ^ α‖ = 1 := by rw [h, norm_one]
        rw [norm_pow] at hn
        exact absurd (pow_lt_one₀ (norm_nonneg q) hq hα) (by linarith)
    rw [zero_add, pow_one, hw1, Complex.one_cpow, div_one]
    have htsum :
        ∑' m : ℕ, (-1 : ℂ) ^ (m + 1 + 1) * q ^ (m + 1 + 1) /
            (weightedQInt q α ((m + 1 + 1 : ℕ) : ℂ)) ^ (n : ℂ) =
          ∑' m : ℕ, (-1 : ℂ) ^ (m + 2) * q ^ (m + 2) /
            (weightedQInt q α ((m + 2 : ℕ) : ℂ)) ^ n := by
      refine tsum_congr fun m ↦ ?_
      rw [Complex.cpow_natCast, show m + 1 + 1 = m + 2 by omega]
    rw [htsum]; ring
  have hsum_q : Summable (fun m : ℕ ↦ ‖q‖ ^ (m + 2)) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective (add_left_injective 2)
  set S : ℝ := ∑' m : ℕ, ‖q‖ ^ (m + 2)
  have hbound : ∀ n : ℕ,
      ‖qInt q 2 * ∑' m : ℕ,
          (-1 : ℂ) ^ (m + 2) * q ^ (m + 2) / (weightedQInt q α ((m + 2 : ℕ) : ℂ)) ^ n‖ ≤
        ‖qInt q 2‖ * S * (c⁻¹) ^ n := by
    intro n
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hterm_le : ∀ m : ℕ,
        ‖(-1 : ℂ) ^ (m + 2) * q ^ (m + 2) / (weightedQInt q α ((m + 2 : ℕ) : ℂ)) ^ n‖ ≤
          (c⁻¹) ^ n * ‖q‖ ^ (m + 2) := by
      intro m
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow,
        div_eq_mul_inv, mul_comm ((c⁻¹) ^ n), ← inv_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (inv_anti₀ hc0 (hcle (m + 2) (by omega))) n)
        (pow_nonneg (norm_nonneg q) _)
    have hs_tail : Summable (fun m : ℕ ↦
        (-1 : ℂ) ^ (m + 2) * q ^ (m + 2) / (weightedQInt q α ((m + 2 : ℕ) : ℂ)) ^ n) :=
      Summable.of_norm_bounded (hsum_q.mul_left ((c⁻¹) ^ n)) hterm_le
    calc ‖∑' m : ℕ, (-1 : ℂ) ^ (m + 2) * q ^ (m + 2) /
            (weightedQInt q α ((m + 2 : ℕ) : ℂ)) ^ n‖
        ≤ ∑' m : ℕ, ‖(-1 : ℂ) ^ (m + 2) * q ^ (m + 2) /
            (weightedQInt q α ((m + 2 : ℕ) : ℂ)) ^ n‖ := norm_tsum_le_tsum_norm hs_tail.norm
      _ ≤ ∑' m : ℕ, (c⁻¹) ^ n * ‖q‖ ^ (m + 2) :=
          Summable.tsum_le_tsum hterm_le hs_tail.norm (hsum_q.mul_left ((c⁻¹) ^ n))
      _ = (c⁻¹) ^ n * S := tsum_mul_left
      _ = S * (c⁻¹) ^ n := by ring
  have htail_zero : Filter.Tendsto
      (fun n : ℕ ↦ qInt q 2 * ∑' m : ℕ,
        (-1 : ℂ) ^ (m + 2) * q ^ (m + 2) / (weightedQInt q α ((m + 2 : ℕ) : ℂ)) ^ n)
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm hbound ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hc1)).const_mul (‖qInt q 2‖ * S)
  have ht := (tendsto_const_nhds (x := -q * qInt q 2)).add htail_zero
  rw [add_zero] at ht
  exact ht.congr fun n ↦ (hsplit n).symm

/-- Asymptotic limit in terms of $-q^2 [2 : q^{-1}]$ for both
$\widetilde{\zeta}_{G,q}(n \mid \alpha)$ and $\widetilde{G}_q(-n + 1 : \alpha)/(-n + 1)$ as
$n \to \infty$ (with $q \ne 0$, $\|q\| < 1$, and uniform lower bound $\|[m : q^\alpha]\| \ge c > 1$
for $m \ge 2$). -/
theorem tendsto_weightedQGenocchiCont_one_sub_div {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (α : ℕ)
    (hc : ∃ c : ℝ, 1 < c ∧ ∀ m : ℕ, 2 ≤ m → c ≤ ‖weightedQInt q α m‖) :
    Filter.Tendsto
        (fun n : ℕ ↦ weightedQGenocchiCont q α (-(n : ℂ) + 1) / (-(n : ℂ) + 1))
        Filter.atTop (𝓝 (-q ^ 2 * qInt q⁻¹ 2)) ∧
      Filter.Tendsto (fun n : ℕ ↦ weightedQGenocchiZeta q α n)
        Filter.atTop (𝓝 (-q ^ 2 * qInt q⁻¹ 2)) := by
  have hzeta := tendsto_weightedQGenocchiZeta_natCast hq α hc
  rw [qInt_two_mul_neg_eq_neg_sq_mul_qInt_inv hq0] at hzeta
  refine ⟨?_, hzeta⟩
  refine hzeta.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact (weightedQGenocchiCont_one_sub_nat_div q α (by omega)).symm

/-- Real nonnegative specialization ($0 \le q < 1$): for every $\alpha \in \mathbb{N}$,
$\lim_{n\to\infty} \widetilde{\zeta}_{G,q}(n \mid \alpha) = -q[2 : q] = -q^2[2 : q^{-1}]$
(the latter equality holding for $q > 0$, and also under Lean totalization at $q = 0$). -/
theorem tendsto_weightedQGenocchiZeta_natCast_of_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (α : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ weightedQGenocchiZeta (q : ℂ) α n) Filter.atTop
      (𝓝 (-(q : ℂ) ^ 2 * qInt (q : ℂ)⁻¹ 2)) := by
  rcases eq_or_lt_of_le hq0 with rfl | hqp
  · simp only [Complex.ofReal_zero]
    rw [zero_pow two_ne_zero, neg_zero, zero_mul]
    exact tendsto_const_nhds.congr fun n ↦ by simp [weightedQGenocchiZeta_def]
  · have hq_norm : ‖(q : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hq0]; exact hq1
    exact (tendsto_weightedQGenocchiCont_one_sub_div hq_norm
      (Complex.ofReal_ne_zero.mpr hqp.ne') α (exists_norm_weightedQInt_ge_of_pos hqp hq1 α)).2

/-- Linear asymptotic growth $\widetilde{G}_q(-n + 1 : \alpha) \sim -q(1+q)(-n+1)$: when
$0 < \|q\| < 1$ and $\inf_{m \ge 2} \|[m : q^\alpha]\| > 1$,
$\|\widetilde{G}_q(-n + 1 : \alpha)\| \to \infty$ at rate $\asymp n$ as $n \to \infty$. -/
theorem tendsto_norm_weightedQGenocchiCont_neg_add_one_atTop {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (α : ℕ) (hc : ∃ c : ℝ, 1 < c ∧ ∀ m : ℕ, 2 ≤ m → c ≤ ‖weightedQInt q α m‖) :
    Filter.Tendsto (fun n : ℕ ↦ ‖weightedQGenocchiCont q α (-(n : ℂ) + 1)‖)
      Filter.atTop Filter.atTop := by
  have hdiv := (tendsto_weightedQGenocchiCont_one_sub_div hq hq0 α hc).1.norm
  have hlim_ne : ‖-q ^ 2 * qInt q⁻¹ 2‖ ≠ 0 := by
    rw [← qInt_two_mul_neg_eq_neg_sq_mul_qInt_inv hq0, norm_ne_zero_iff, qInt_two]
    refine mul_ne_zero (neg_ne_zero.mpr hq0) fun h ↦ ?_
    have hqneg : q = -1 := eq_neg_of_add_eq_zero_right h
    rw [hqneg, norm_neg, norm_one] at hq
    exact lt_irrefl 1 hq
  have hlim_pos : 0 < ‖-q ^ 2 * qInt q⁻¹ 2‖ := lt_of_le_of_ne (norm_nonneg _) hlim_ne.symm
  have hlin : Filter.Tendsto (fun n : ℕ ↦ ‖-(n : ℂ) + 1‖) Filter.atTop Filter.atTop := by
    have heq : (fun n : ℕ ↦ ‖-(n : ℂ) + 1‖) = fun n : ℕ ↦ |(1 : ℝ) - n| := by
      ext n; rw [show -(n : ℂ) + 1 = (((1 - (n : ℝ) : ℝ) : ℂ)) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    rw [heq]
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (max B 0 + 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hle : (1 : ℝ) - n ≤ 0 := by linarith [le_max_right B 0]
    rw [abs_of_nonpos hle]
    linarith [le_max_left B 0]
  have hmul := hlin.atTop_mul_pos hlim_pos hdiv
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn1 : (-(n : ℂ) + 1) ≠ 0 := by
    intro h
    have h1 : (n : ℂ) = 1 := by linear_combination -h
    have h2 : n = 1 := by exact_mod_cast h1
    omega
  rw [← norm_mul, mul_div_cancel₀ _ hn1]

/-- Counterexample showing that the standing open-unit-disk assumption $\|q\| < 1$ alone does
not suffice for $\lim_{n\to\infty} \widetilde{\zeta}_{G,q}(n \mid \alpha) = -q^2[2 : q^{-1}]$:
at $q = -1/2$ ($\|q\| = 1/2 < 1$) and $\alpha = 1$, $[2 : -1/2] = 1/2$ causes
$\|\widetilde{\zeta}_{G,-1/2}(n \mid 1)\| \to \infty$, refuting convergence to
$-(-1/2)^2 [2 : (-1/2)^{-1}] = 1/4$. -/
theorem not_tendsto_weightedQGenocchiZeta_neg_half :
    Filter.Tendsto (fun n : ℕ ↦ ‖weightedQGenocchiZeta (-1 / 2 : ℂ) 1 n‖) Filter.atTop
        Filter.atTop ∧
      ¬ Filter.Tendsto (fun n : ℕ ↦ weightedQGenocchiZeta (-1 / 2 : ℂ) 1 n) Filter.atTop
        (𝓝 (-(-1 / 2 : ℂ) ^ 2 * qInt (-1 / 2 : ℂ)⁻¹ 2)) := by
  have hq : ‖(-1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq2 : qInt (-1 / 2 : ℂ) 2 = 1 / 2 := by rw [qInt_two]; norm_num
  have hw2 : weightedQInt (-1 / 2 : ℂ) 1 ((2 : ℕ) : ℂ) = 1 / 2 := by
    rw [weightedQInt_of_ne_zero _ one_ne_zero, Nat.cast_one, one_mul, Complex.cpow_natCast,
      pow_one]
    norm_num
  have hsplit : ∀ n : ℕ,
      weightedQGenocchiZeta (-1 / 2 : ℂ) 1 n =
        1 / 4 + (1 / 8 : ℂ) * (2 : ℂ) ^ n +
          (1 / 2 : ℂ) * ∑' m : ℕ,
            (-1 : ℂ) ^ (m + 3) * (-1 / 2 : ℂ) ^ (m + 3) /
              (weightedQInt (-1 / 2 : ℂ) 1 ((m + 3 : ℕ) : ℂ)) ^ n := by
    intro n
    rw [weightedQGenocchiZeta_def, hq2]
    have hs := summable_weightedQGenocchiZetaTerm hq 1 n
    rw [← hs.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    have hw1 : weightedQInt (-1 / 2 : ℂ) 1 ((0 + 1 : ℕ) : ℂ) = 1 := by
      rw [zero_add, Nat.cast_one]
      exact weightedQInt_one (Or.inr (by norm_num : (-1 / 2 : ℂ) ^ 1 ≠ 1))
    rw [zero_add, pow_one, hw1, Complex.one_cpow, div_one,
      show ((1 + 1 : ℕ) : ℂ) = ((2 : ℕ) : ℂ) by push_cast; rfl, hw2, Complex.cpow_natCast]
    have htsum :
        ∑' m : ℕ, (-1 : ℂ) ^ (m + 2 + 1) * (-1 / 2 : ℂ) ^ (m + 2 + 1) /
            (weightedQInt (-1 / 2 : ℂ) 1 ((m + 2 + 1 : ℕ) : ℂ)) ^ (n : ℂ) =
          ∑' m : ℕ, (-1 : ℂ) ^ (m + 3) * (-1 / 2 : ℂ) ^ (m + 3) /
            (weightedQInt (-1 / 2 : ℂ) 1 ((m + 3 : ℕ) : ℂ)) ^ n := by
      refine tsum_congr fun m ↦ ?_
      rw [Complex.cpow_natCast, show m + 2 + 1 = m + 3 by omega]
    rw [htsum, show (1 / 2 : ℂ) ^ n = ((2 : ℂ) ^ n)⁻¹ by rw [one_div, inv_pow], div_inv_eq_mul]
    ring
  have hsum_half : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 3)) (1 / 4 : ℝ) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      ((1 / 2 : ℝ) ^ 3)
    have hval : (1 / 2 : ℝ) ^ 3 * (1 - 1 / 2 : ℝ)⁻¹ = 1 / 4 := by norm_num
    rw [hval] at hg
    refine hg.congr_fun fun m ↦ ?_
    rw [pow_add]
    ring
  have hw3 : ∀ m : ℕ, (7 / 12 : ℝ) ≤ ‖weightedQInt (-1 / 2 : ℂ) 1 ((m + 3 : ℕ) : ℂ)‖ := by
    intro m
    rw [weightedQInt_of_ne_zero _ one_ne_zero, Nat.cast_one, one_mul, Complex.cpow_natCast,
      pow_one, norm_div]
    have hden : ‖(-1 / 2 : ℂ) - 1‖ = 3 / 2 := by norm_num
    have hpow : ‖(-1 / 2 : ℂ) ^ (m + 3)‖ ≤ 1 / 8 := by
      rw [norm_pow, show ‖(-1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      calc (1 / 2 : ℝ) ^ (m + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 8 := by norm_num
    have hnum : 7 / 8 ≤ ‖(-1 / 2 : ℂ) ^ (m + 3) - 1‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖(-1 / 2 : ℂ) ^ (m + 3) - 1‖ + ‖(-1 / 2 : ℂ) ^ (m + 3)‖ := by
        simpa [norm_sub_rev, add_comm] using
          norm_le_norm_add_norm_sub' (1 : ℂ) ((-1 / 2 : ℂ) ^ (m + 3))
      rw [norm_one] at htri
      linarith
    rw [hden]
    linarith
  have htail_bd : ∀ n : ℕ,
      ‖(1 / 2 : ℂ) * ∑' m : ℕ,
          (-1 : ℂ) ^ (m + 3) * (-1 / 2 : ℂ) ^ (m + 3) /
            (weightedQInt (-1 / 2 : ℂ) 1 ((m + 3 : ℕ) : ℂ)) ^ n‖ ≤
        (1 / 8 : ℝ) * (12 / 7 : ℝ) ^ n := by
    intro n
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hterm_le : ∀ m : ℕ,
        ‖(-1 : ℂ) ^ (m + 3) * (-1 / 2 : ℂ) ^ (m + 3) /
            (weightedQInt (-1 / 2 : ℂ) 1 ((m + 3 : ℕ) : ℂ)) ^ n‖ ≤
          (12 / 7 : ℝ) ^ n * (1 / 2 : ℝ) ^ (m + 3) := by
      intro m
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow,
        show ‖(-1 / 2 : ℂ)‖ = 1 / 2 by norm_num, div_eq_mul_inv, mul_comm ((12 / 7 : ℝ) ^ n),
        ← inv_pow]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
      have hinv : ‖weightedQInt (-1 / 2 : ℂ) 1 ((m + 3 : ℕ) : ℂ)‖⁻¹ ≤ 12 / 7 := by
        have h := inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 12) (hw3 m)
        linarith
      exact pow_le_pow_left₀ (by positivity) hinv n
    have hs_tail : Summable (fun m : ℕ ↦
        (-1 : ℂ) ^ (m + 3) * (-1 / 2 : ℂ) ^ (m + 3) /
          (weightedQInt (-1 / 2 : ℂ) 1 ((m + 3 : ℕ) : ℂ)) ^ n) :=
      Summable.of_norm_bounded (hsum_half.summable.mul_left ((12 / 7 : ℝ) ^ n)) hterm_le
    calc (1 / 2 : ℝ) * ‖∑' m : ℕ, _‖
        ≤ (1 / 2 : ℝ) * ∑' m : ℕ, ‖(-1 : ℂ) ^ (m + 3) * (-1 / 2 : ℂ) ^ (m + 3) /
            (weightedQInt (-1 / 2 : ℂ) 1 ((m + 3 : ℕ) : ℂ)) ^ n‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs_tail.norm) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑' m : ℕ, (12 / 7 : ℝ) ^ n * (1 / 2 : ℝ) ^ (m + 3) :=
          mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hterm_le hs_tail.norm
            (hsum_half.summable.mul_left ((12 / 7 : ℝ) ^ n))) (by norm_num)
      _ = (1 / 2 : ℝ) * ((12 / 7 : ℝ) ^ n * (1 / 4 : ℝ)) := by
          rw [tsum_mul_left, hsum_half.tsum_eq]
      _ = (1 / 8 : ℝ) * (12 / 7 : ℝ) ^ n := by ring
  have hnorm_lb : ∀ n : ℕ,
      (1 / 8 : ℝ) * (2 : ℝ) ^ n - (1 / 4 + (1 / 8 : ℝ) * (12 / 7 : ℝ) ^ n) ≤
        ‖weightedQGenocchiZeta (-1 / 2 : ℂ) 1 n‖ := by
    intro n
    rw [hsplit n]
    have hlead : ‖(1 / 8 : ℂ) * (2 : ℂ) ^ n‖ = (1 / 8 : ℝ) * (2 : ℝ) ^ n := by
      rw [norm_mul, norm_pow]
      norm_num
    have htri1 :
        ‖(1 / 8 : ℂ) * (2 : ℂ) ^ n‖ ≤
          ‖1 / 4 + (1 / 8 : ℂ) * (2 : ℂ) ^ n +
              (1 / 2 : ℂ) * ∑' m : ℕ, (-1 : ℂ) ^ (m + 3) * (-1 / 2 : ℂ) ^ (m + 3) /
                (weightedQInt (-1 / 2 : ℂ) 1 ((m + 3 : ℕ) : ℂ)) ^ n‖ +
            ‖(1 / 4 : ℂ)‖ +
            ‖(1 / 2 : ℂ) * ∑' m : ℕ, (-1 : ℂ) ^ (m + 3) * (-1 / 2 : ℂ) ^ (m + 3) /
              (weightedQInt (-1 / 2 : ℂ) 1 ((m + 3 : ℕ) : ℂ)) ^ n‖ := by
      have h0 := norm_sub_le
        (1 / 4 + (1 / 8 : ℂ) * (2 : ℂ) ^ n +
          (1 / 2 : ℂ) * ∑' m : ℕ, (-1 : ℂ) ^ (m + 3) * (-1 / 2 : ℂ) ^ (m + 3) /
            (weightedQInt (-1 / 2 : ℂ) 1 ((m + 3 : ℕ) : ℂ)) ^ n)
        ((1 / 4 : ℂ) + (1 / 2 : ℂ) * ∑' m : ℕ, (-1 : ℂ) ^ (m + 3) * (-1 / 2 : ℂ) ^ (m + 3) /
          (weightedQInt (-1 / 2 : ℂ) 1 ((m + 3 : ℕ) : ℂ)) ^ n)
      have heq :
          (1 / 4 + (1 / 8 : ℂ) * (2 : ℂ) ^ n +
              (1 / 2 : ℂ) * ∑' m : ℕ, (-1 : ℂ) ^ (m + 3) * (-1 / 2 : ℂ) ^ (m + 3) /
                (weightedQInt (-1 / 2 : ℂ) 1 ((m + 3 : ℕ) : ℂ)) ^ n) -
            ((1 / 4 : ℂ) + (1 / 2 : ℂ) * ∑' m : ℕ, (-1 : ℂ) ^ (m + 3) * (-1 / 2 : ℂ) ^ (m + 3) /
              (weightedQInt (-1 / 2 : ℂ) 1 ((m + 3 : ℕ) : ℂ)) ^ n) =
            (1 / 8 : ℂ) * (2 : ℂ) ^ n := by ring
      rw [heq] at h0
      linarith [norm_add_le (1 / 4 : ℂ)
        ((1 / 2 : ℂ) * ∑' m : ℕ, (-1 : ℂ) ^ (m + 3) * (-1 / 2 : ℂ) ^ (m + 3) /
          (weightedQInt (-1 / 2 : ℂ) 1 ((m + 3 : ℕ) : ℂ)) ^ n)]
    have hqtr : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    linarith [htail_bd n]
  have hpow_div : Filter.Tendsto
      (fun n : ℕ ↦ (1 / 8 : ℝ) * (2 : ℝ) ^ n * (1 - (6 / 7 : ℝ) ^ n) - 1 / 4)
      Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - (6 / 7 : ℝ) ^ n) Filter.atTop (𝓝 1) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (6 / 7 : ℝ) < 1)
      simpa using tendsto_const_nhds.sub h0
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (1 / 8 : ℝ) * (2 : ℝ) ^ n) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    simpa [sub_eq_add_neg] using (h2.atTop_mul_pos one_pos h1).atTop_add tendsto_const_nhds
  have hnorm_atTop :
      Filter.Tendsto (fun n : ℕ ↦ ‖weightedQGenocchiZeta (-1 / 2 : ℂ) 1 n‖)
        Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun n ↦ ?_) hpow_div
    have hrew : (1 / 8 : ℝ) * (2 : ℝ) ^ n * (1 - (6 / 7 : ℝ) ^ n) - 1 / 4 =
        (1 / 8 : ℝ) * (2 : ℝ) ^ n - (1 / 4 + (1 / 8 : ℝ) * (12 / 7 : ℝ) ^ n) := by
      rw [show (6 / 7 : ℝ) = (12 / 7 : ℝ) / 2 by norm_num, div_pow]
      have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
      field_simp [h2ne]
      ring
    rw [hrew]
    exact hnorm_lb n
  refine ⟨hnorm_atTop, fun hconv ↦ ?_⟩
  have hnorm_conv := hconv.norm
  exact not_tendsto_nhds_of_tendsto_atTop hnorm_atTop _ hnorm_conv

end AsymptoticsAndLimit

end Papers.arxiv_1204_1996

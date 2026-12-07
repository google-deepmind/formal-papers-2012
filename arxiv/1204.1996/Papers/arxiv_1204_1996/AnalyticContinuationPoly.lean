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

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_1204_1996.WeightedQGenocchiZeta

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Analytic Continuation of Weighted $q$-Genocchi Polynomials

This module formalizes Section 4 of Serkan Araci, Mehmet Acikgoz, and Aynur Gursul,
"Analytic Continuation of weighted $q$-Genocchi numbers and polynomials" (`arXiv:1204.1996v2`,
lines 428–482), defining the piecewise-analytic extension
$\widetilde{G}_q(s, w : \alpha)$ of weighted $q$-Genocchi polynomials for $s \in \mathbb{R}$ and
$w \in \mathbb{C}$, establishing its index-shifted form, characterizing its values at natural
numbers (including the exact discrepancy $n\,(1 + q)\,[w : q^\alpha]^{n-1}$ at $n \ge 1$ arising
from $\widetilde{G}_q(1 : \alpha) = -q \ne 1 = \widetilde{G}_{1,q}(\alpha)$), proving continuity
across all integer points $m \in \mathbb{N}$ on $[0, \infty)$, proving real differentiability on
each open interval $(n, n + 1)$, and proving joint continuity in $(s, w)$ on
$[0, \infty) \times \mathbb{C}$ (for $q \ne 0$) and on the deformation region
$[1, 2] \times [-1/2, 1/2]$.

## Main declarations

- `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont`: the analytically continued weighted
  $q$-Genocchi polynomial $\widetilde{G}_q(s, w : \alpha)$ for $q, w \in \mathbb{C}$,
  $\alpha \in \mathbb{N}$, and $s \in \mathbb{R}$.
- `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_eq_shifted`: exact equivalence between the
  $k \in [-1, \lfloor s \rfloor]$ sum and the $j \in [0, \lfloor s \rfloor + 1]$ shifted-index sum.
- `Papers.arxiv_1204_1996.weightedQGenocchiCont_ne_weightedQGenocchiZeta_neg`: counterexample to
  the omitted factor $u$ and shift at `main.tex` line 454, showing
  $\widetilde{G}_q(u : \alpha) \ne \widetilde{\zeta}_{G,q}(-u \mid \alpha)$ at $q = 1/2$,
  $\alpha = 1$, $u = 1$.
- `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_zero`,
  `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_one`,
  `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_natCast`,
  `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_natCast_add`,
  `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_natCast_eq`,
  `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_one_ne_poly`,
  `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_two_ne_poly`: integer-point evaluations and
  exact comparison with $\widetilde{G}_{n,q}(w \mid \alpha)$, including compiling counterexamples
  for $n = 1$ and $n = 2$ ($w \ne 0$).
- `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_at_zero_arg`: evaluation at $w = 0$ matching
  $\widetilde{G}_q(s : \alpha)$ on $[0, \infty)$.
- `Papers.arxiv_1204_1996.analyticOnNhd_weightedQGenocchiPolyCont_Ioo`,
  `Papers.arxiv_1204_1996.contDiffOn_weightedQGenocchiPolyCont_Ioo`,
  `Papers.arxiv_1204_1996.differentiableOn_weightedQGenocchiPolyCont_Ioo`,
  `Papers.arxiv_1204_1996.continuousOn_weightedQGenocchiPolyCont_Ici`,
  `Papers.arxiv_1204_1996.continuousOn_weightedQGenocchiPolyCont_prod`,
  `Papers.arxiv_1204_1996.continuousOn_weightedQGenocchiPolyCont_deform`: real-analyticity,
  $C^\infty$ smoothness, and differentiability on each open interval $(n, n + 1)$, continuity across
  integers on $[0, \infty)$, and joint continuity in $(s, w)$ on $[0, \infty) \times \mathbb{C}$ and
  $[1, 2] \times [-1/2, 1/2]$.

## Source correspondence

- `main.tex` (`arXiv:1204.1996v2`, Section 4, lines 428–482):
  - Lines 431–459: `weightedQGenocchiCont_ne_weightedQGenocchiZeta_neg`
  - Lines 460–466: `weightedQGenocchiPolyCont`
  - Lines 467–473: `weightedQGenocchiPolyCont_eq_shifted`
  - Lines 475–482: `weightedQGenocchiPolyCont_zero`, `weightedQGenocchiPolyCont_one`,
    `weightedQGenocchiPolyCont_natCast`, `weightedQGenocchiPolyCont_natCast_add`,
    `weightedQGenocchiPolyCont_natCast_eq`, `weightedQGenocchiPolyCont_one_ne_poly`,
    `weightedQGenocchiPolyCont_two_ne_poly`, `weightedQGenocchiPolyCont_at_zero_arg`,
    `analyticOnNhd_weightedQGenocchiPolyCont_Ioo`, `contDiffOn_weightedQGenocchiPolyCont_Ioo`,
    `differentiableOn_weightedQGenocchiPolyCont_Ioo`,
    `continuousOn_weightedQGenocchiPolyCont_Ici`,
    `continuousOn_weightedQGenocchiPolyCont_prod`,
    `continuousOn_weightedQGenocchiPolyCont_deform`

## Formalization Notes

1. Line 454 prints $\widetilde{G}_q(k + s - [s] : \alpha) =
   \widetilde{\zeta}_{G,q}(-(k + s - [s]) \mid \alpha)$, whereas by definition
   $\widetilde{G}_q(u : \alpha) = u\,\widetilde{\zeta}_{G,q}(1 - u \mid \alpha)$, missing both the
   factor $u$ and the shift $1 - u$ (`weightedQGenocchiCont_ne_weightedQGenocchiZeta_neg`).
2. Line 460 writes $\widetilde{G}_{s,q}(w \mid \alpha) \mapsto \widetilde{G}_q(s, w : \alpha)$ as
   an analytic continuation of $\widetilde{G}_{n,q}(w \mid \alpha)$ at integers $n$. Because
   $\widetilde{G}_q(1 : \alpha) = -q \ne 1 = \widetilde{G}_{1,q}(\alpha)$, the $k = 1$ binomial
   term differs by $n\,(1 + q)\,[w : q^\alpha]^{n-1}$ for all $n \ge 1$
   (`weightedQGenocchiPolyCont_natCast_add`): equality holds at $n = 0$ and at $w = 0$ ($n \ge 2$),
   but fails at $n = 1$ for every $w \in \mathbb{C}$ (`weightedQGenocchiPolyCont_one_ne_poly`) and
   at $n = 2$, $w = 1$, $q = 1/2$, $\alpha = 1$ (`weightedQGenocchiPolyCont_two_ne_poly`).
-/

public section

namespace Papers.arxiv_1204_1996

open Complex Filter Finset Real
open scoped Topology

section AnalyticPolyDefs

/-- Analytically continued weighted $q$-Genocchi polynomial $\widetilde{G}_q(s, w : \alpha)$ for
$q, w \in \mathbb{C}$, $\alpha \in \mathbb{N}$, and $s \in \mathbb{R}$, defined via Euler's Gamma
function and $\widetilde{G}_q(\cdot : \alpha)$ using Mathlib's reciprocal-Gamma convention
(`1 / Complex.Gamma 0 = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def weightedQGenocchiPolyCont (q : ℂ) (α : ℕ) (s : ℝ) (w : ℂ) : ℂ :=
  q ^ (-((α : ℂ) * w)) *
    ∑ k ∈ Finset.Icc (-1 : ℤ) ⌊s⌋,
      Complex.Gamma ((s : ℂ) + 1) *
        weightedQGenocchiCont q α ((k : ℂ) + ((Int.fract s : ℝ) : ℂ)) *
        q ^ ((α : ℂ) * w * ((k : ℂ) + ((Int.fract s : ℝ) : ℂ))) *
        (Complex.Gamma (1 + (k : ℂ) + ((Int.fract s : ℝ) : ℂ)))⁻¹ *
        (Complex.Gamma (1 + (⌊s⌋ : ℂ) - (k : ℂ)))⁻¹ *
        (weightedQInt q α w) ^ (⌊s⌋ - k).toNat

/-- Unfolding of `weightedQGenocchiPolyCont`. -/
theorem weightedQGenocchiPolyCont_def (q : ℂ) (α : ℕ) (s : ℝ) (w : ℂ) :
    weightedQGenocchiPolyCont q α s w =
      q ^ (-((α : ℂ) * w)) *
        ∑ k ∈ Finset.Icc (-1 : ℤ) ⌊s⌋,
          Complex.Gamma ((s : ℂ) + 1) *
            weightedQGenocchiCont q α ((k : ℂ) + ((Int.fract s : ℝ) : ℂ)) *
            q ^ ((α : ℂ) * w * ((k : ℂ) + ((Int.fract s : ℝ) : ℂ))) *
            (Complex.Gamma (1 + (k : ℂ) + ((Int.fract s : ℝ) : ℂ)))⁻¹ *
            (Complex.Gamma (1 + (⌊s⌋ : ℂ) - (k : ℂ)))⁻¹ *
            (weightedQInt q α w) ^ (⌊s⌋ - k).toNat := by rfl

/-- Equivalent shifted-index representation of $\widetilde{G}_q(s, w : \alpha)$ summing over
$j \in \{0, \dots, \lfloor s \rfloor + 1\}$ (`main.tex` lines 467–473). -/
theorem weightedQGenocchiPolyCont_eq_shifted (q : ℂ) (α : ℕ) (s : ℝ) (w : ℂ) :
    weightedQGenocchiPolyCont q α s w =
      q ^ (-((α : ℂ) * w)) *
        ∑ j ∈ Finset.Icc (0 : ℤ) (⌊s⌋ + 1),
          Complex.Gamma ((s : ℂ) + 1) *
            weightedQGenocchiCont q α (-1 + (j : ℂ) + ((Int.fract s : ℝ) : ℂ)) *
            q ^ ((α : ℂ) * w * ((j : ℂ) - 1 + ((Int.fract s : ℝ) : ℂ))) *
            (Complex.Gamma ((j : ℂ) + ((Int.fract s : ℝ) : ℂ)))⁻¹ *
            (Complex.Gamma (2 + (⌊s⌋ : ℂ) - (j : ℂ)))⁻¹ *
            (weightedQInt q α w) ^ (⌊s⌋ + 1 - j).toNat := by
  rw [weightedQGenocchiPolyCont_def]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ _ k₂ _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k _
    have h1 : ((-1 : ℂ) + ((k + 1 : ℤ) : ℂ) + ((Int.fract s : ℝ) : ℂ)) =
        ((k : ℂ) + ((Int.fract s : ℝ) : ℂ)) := by push_cast; ring
    have h2 : (((k + 1 : ℤ) : ℂ) - 1 + ((Int.fract s : ℝ) : ℂ)) =
        ((k : ℂ) + ((Int.fract s : ℝ) : ℂ)) := by push_cast; ring
    have h3 : (((k + 1 : ℤ) : ℂ) + ((Int.fract s : ℝ) : ℂ)) =
        1 + (k : ℂ) + ((Int.fract s : ℝ) : ℂ) := by push_cast; ring
    have h4 : (2 + (⌊s⌋ : ℂ) - ((k + 1 : ℤ) : ℂ)) = 1 + (⌊s⌋ : ℂ) - (k : ℂ) := by
      push_cast; ring
    have h5 : (⌊s⌋ + 1 - (k + 1)).toNat = (⌊s⌋ - k).toNat := by
      congr 1; omega
    rw [h1, h2, h3, h4, h5]

end AnalyticPolyDefs

section CounterexampleLine454

/-- Counterexample refuting line 454 of `main.tex`: at $q = 1/2$, $\alpha = 1$, and $u = 1$,
$\widetilde{G}_{1/2}(1 : 1) = -1/2 \ne -2/5 = \widetilde{\zeta}_{G, 1/2}(-1 \mid 1)$. -/
theorem weightedQGenocchiCont_ne_weightedQGenocchiZeta_neg :
    weightedQGenocchiCont (1 / 2 : ℂ) 1 1 ≠
      weightedQGenocchiZeta (1 / 2 : ℂ) 1 (-1) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [weightedQGenocchiCont_one hq 1, show (-1 : ℂ) = -((1 : ℕ) : ℂ) by norm_num,
    weightedQGenocchiZeta_neg_nat hq 1 le_rfl, show (1 + 1 : ℕ) = 2 by rfl,
    weightedQGenocchiNum_half_one_two]
  norm_num

end CounterexampleLine454

section IntegerValues

private lemma natCast_sum_Icc_of_nonneg (n : ℕ) (f : ℤ → ℂ) (hf_neg : f (-1) = 0) :
    ∑ k ∈ Finset.Icc (-1 : ℤ) (n : ℤ), f k = ∑ j ∈ Finset.range (n + 1), f (j : ℤ) := by
  have hmem : (-1 : ℤ) ∈ Finset.Icc (-1 : ℤ) (n : ℤ) := by simp
  rw [← Finset.add_sum_erase _ _ hmem, hf_neg, zero_add]
  refine Finset.sum_bij (fun k _ ↦ k.toNat) ?_ ?_ ?_ ?_
  · intro k hk
    have hne : k ≠ -1 := (Finset.mem_erase.mp hk).1
    have hcc := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
    rw [Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    have hne₁ : k₁ ≠ -1 := (Finset.mem_erase.mp hk₁).1
    have hne₂ : k₂ ≠ -1 := (Finset.mem_erase.mp hk₂).1
    have hcc₁ := Finset.mem_Icc.mp (Finset.mem_erase.mp hk₁).2
    have hcc₂ := Finset.mem_Icc.mp (Finset.mem_erase.mp hk₂).2
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨(j : ℤ), Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
    simp
  · intro k hk
    have hne : k ≠ -1 := (Finset.mem_erase.mp hk).1
    have hcc := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
    congr 1
    omega

/-- At natural numbers $s = n \in \mathbb{N}$, $\widetilde{G}_q(n, w : \alpha)$ collapses to the
binomial sum with `weightedQGenocchiCont q α k` in place of `weightedQGenocchiNum q α k`. -/
theorem weightedQGenocchiPolyCont_natCast (q : ℂ) (α n : ℕ) (w : ℂ) :
    weightedQGenocchiPolyCont q α (n : ℝ) w =
      q ^ (-((α : ℂ) * w)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * q ^ ((α : ℂ) * (k : ℂ) * w) *
            weightedQGenocchiCont q α k * (weightedQInt q α w) ^ (n - k) := by
  rw [weightedQGenocchiPolyCont_def, Int.floor_natCast, Int.fract_natCast, Complex.ofReal_zero]
  congr 1
  have hneg :
      Complex.Gamma (((n : ℝ) : ℂ) + 1) * weightedQGenocchiCont q α (((-1 : ℤ) : ℂ) + 0) *
          q ^ ((α : ℂ) * w * (((-1 : ℤ) : ℂ) + 0)) *
          (Complex.Gamma (1 + ((-1 : ℤ) : ℂ) + 0))⁻¹ *
          (Complex.Gamma (1 + ((n : ℤ) : ℂ) - ((-1 : ℤ) : ℂ)))⁻¹ *
          (weightedQInt q α w) ^ ((n : ℤ) - (-1 : ℤ)).toNat = 0 := by
    have hz : (1 : ℂ) + ((-1 : ℤ) : ℂ) + 0 = 0 := by norm_num
    rw [hz, Complex.Gamma_zero, inv_zero, mul_zero, zero_mul, zero_mul]
  rw [natCast_sum_Icc_of_nonneg n _ hneg]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hgn : Complex.Gamma (((n : ℝ) : ℂ) + 1) = (n.factorial : ℂ) := by
    simpa [Complex.ofReal_natCast] using Complex.Gamma_nat_eq_factorial n
  have hgk : Complex.Gamma (1 + ((k : ℤ) : ℂ) + 0) = (k.factorial : ℂ) := by
    rw [add_zero, Int.cast_natCast, add_comm]
    exact Complex.Gamma_nat_eq_factorial k
  have hgnk : Complex.Gamma (1 + ((n : ℤ) : ℂ) - ((k : ℤ) : ℂ)) = ((n - k).factorial : ℂ) := by
    rw [Int.cast_natCast, Int.cast_natCast,
      show (1 : ℂ) + (n : ℂ) - (k : ℂ) = ((n - k : ℕ) : ℂ) + 1 by rw [Nat.cast_sub hkn]; ring]
    exact Complex.Gamma_nat_eq_factorial (n - k)
  have htoNat : ((n : ℤ) - (k : ℤ)).toNat = n - k := by omega
  have hfac : (n.factorial : ℂ) * (k.factorial : ℂ)⁻¹ * ((n - k).factorial : ℂ)⁻¹ =
      (n.choose k : ℂ) := by
    have hmul : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
        (n.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk_ne : ((n - k).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    rw [← hmul]
    field_simp [hk_ne, hnk_ne]
  rw [hgn, hgk, hgnk, htoNat, add_zero, Int.cast_natCast]
  calc (n.factorial : ℂ) * weightedQGenocchiCont q α k * q ^ ((α : ℂ) * w * (k : ℂ)) *
          (k.factorial : ℂ)⁻¹ * ((n - k).factorial : ℂ)⁻¹ * (weightedQInt q α w) ^ (n - k)
      = ((n.factorial : ℂ) * (k.factorial : ℂ)⁻¹ * ((n - k).factorial : ℂ)⁻¹) *
          q ^ ((α : ℂ) * (k : ℂ) * w) * weightedQGenocchiCont q α k *
          (weightedQInt q α w) ^ (n - k) := by
        have hexp : (α : ℂ) * w * (k : ℂ) = (α : ℂ) * (k : ℂ) * w := by ring
        rw [hexp]; ring
    _ = _ := by rw [hfac]

/-- At $s = 0$, $\widetilde{G}_q(0, w : \alpha) = 0 = \widetilde{G}_{0,q}(w \mid \alpha)$. -/
@[simp, grind =] theorem weightedQGenocchiPolyCont_zero (q : ℂ) (α : ℕ) (w : ℂ) :
    weightedQGenocchiPolyCont q α 0 w = 0 := by
  have h0 : weightedQGenocchiPolyCont q α ((0 : ℕ) : ℝ) w = _ :=
    weightedQGenocchiPolyCont_natCast q α 0 w
  simpa using h0

/-- At $s = 1$, $\widetilde{G}_q(1, w : \alpha) = -q$ for $\|q\| < 1$, independent of $w$ and
$\alpha$. -/
@[simp, grind =] theorem weightedQGenocchiPolyCont_one {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) (w : ℂ) :
    weightedQGenocchiPolyCont q α 1 w = -q := by
  have h1 := weightedQGenocchiPolyCont_natCast q α 1 w
  rw [Nat.cast_one] at h1
  rw [h1]
  by_cases hq0 : q = 0
  · subst hq0
    simp [Finset.sum_range_succ, weightedQGenocchiCont_one hq]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, mul_zero,
      zero_mul, Complex.cpow_zero, weightedQGenocchiCont_zero, Nat.choose_self, Nat.cast_one,
      one_mul, mul_one, weightedQGenocchiCont_one hq, Nat.sub_self, pow_zero]
    rw [← mul_assoc, ← Complex.cpow_add _ _ hq0, neg_add_cancel, Complex.cpow_zero, one_mul]

/-- Exact comparison at natural numbers $n \ge 1$ ($n, \alpha \in \mathbb{N}$, $\|q\| < 1$,
$q \ne 0$): because $\widetilde{G}_q(1 : \alpha) = -q$ while $\widetilde{G}_{1,q}(\alpha) = 1$,
$\widetilde{G}_{n,q}(w \mid \alpha) = \widetilde{G}_q(n, w : \alpha) +
n\,(1 + q)\,[w : q^\alpha]^{n-1}$. -/
theorem weightedQGenocchiPolyCont_natCast_add {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (α : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    weightedQGenocchiPoly q α n w =
      weightedQGenocchiPolyCont q α (n : ℝ) w +
        (n : ℂ) * (1 + q) * (weightedQInt q α w) ^ (n - 1) := by
  rw [weightedQGenocchiPoly_eq_sum_choose hq hq0 α n w, weightedQGenocchiPolyCont_natCast]
  have h1mem : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hsplit :
      (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * q ^ ((α : ℂ) * (k : ℂ) * w) *
            weightedQGenocchiNum q α k * (weightedQInt q α w) ^ (n - k)) -
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * q ^ ((α : ℂ) * (k : ℂ) * w) *
            weightedQGenocchiCont q α k * (weightedQInt q α w) ^ (n - k)) =
      (n : ℂ) * q ^ ((α : ℂ) * w) * (1 + q) * (weightedQInt q α w) ^ (n - 1) := by
    rw [← Finset.sum_sub_distrib]
    have hsingle : ∀ k ∈ Finset.range (n + 1), k ≠ 1 →
        (n.choose k : ℂ) * q ^ ((α : ℂ) * (k : ℂ) * w) *
            weightedQGenocchiNum q α k * (weightedQInt q α w) ^ (n - k) -
          (n.choose k : ℂ) * q ^ ((α : ℂ) * (k : ℂ) * w) *
            weightedQGenocchiCont q α k * (weightedQInt q α w) ^ (n - k) = 0 := by
      intro k _ hk1
      rw [weightedQGenocchiCont_natCast hq α hk1, sub_self]
    rw [Finset.sum_eq_single_of_mem 1 h1mem hsingle]
    simp only [Nat.choose_one_right, Nat.cast_one, mul_one, weightedQGenocchiNum_one hq,
      weightedQGenocchiCont_one hq]
    ring
  have hqpow : q ^ (-((α : ℂ) * w)) * q ^ ((α : ℂ) * w) = 1 := by
    rw [← Complex.cpow_add _ _ hq0, neg_add_cancel, Complex.cpow_zero]
  have hdiff :
      q ^ (-((α : ℂ) * w)) *
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℂ) * q ^ ((α : ℂ) * (k : ℂ) * w) *
              weightedQGenocchiNum q α k * (weightedQInt q α w) ^ (n - k) -
        q ^ (-((α : ℂ) * w)) *
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℂ) * q ^ ((α : ℂ) * (k : ℂ) * w) *
              weightedQGenocchiCont q α k * (weightedQInt q α w) ^ (n - k) =
      (n : ℂ) * (1 + q) * (weightedQInt q α w) ^ (n - 1) := by
    rw [← mul_sub, hsplit]
    calc q ^ (-((α : ℂ) * w)) *
          ((n : ℂ) * q ^ ((α : ℂ) * w) * (1 + q) * (weightedQInt q α w) ^ (n - 1))
        = (q ^ (-((α : ℂ) * w)) * q ^ ((α : ℂ) * w)) *
            ((n : ℂ) * (1 + q) * (weightedQInt q α w) ^ (n - 1)) := by ring
      _ = (n : ℂ) * (1 + q) * (weightedQInt q α w) ^ (n - 1) := by rw [hqpow, one_mul]
  linear_combination hdiff

/-- Exact equality $\widetilde{G}_q(n, w : \alpha) = \widetilde{G}_{n,q}(w \mid \alpha)$ holds
when $n = 0$, or when $n \ge 2$ and $[w : q^\alpha] = 0$ (e.g. $w = 0$). -/
theorem weightedQGenocchiPolyCont_natCast_eq {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (α : ℕ)
    {n : ℕ} {w : ℂ} (hcond : n = 0 ∨ (2 ≤ n ∧ weightedQInt q α w = 0)) :
    weightedQGenocchiPolyCont q α (n : ℝ) w = weightedQGenocchiPoly q α n w := by
  rcases hcond with rfl | ⟨hn2, hw⟩
  · simp
  · have h := weightedQGenocchiPolyCont_natCast_add hq hq0 α (by omega : 1 ≤ n) w
    have hsub : n - 1 ≠ 0 := by omega
    have hpow : (weightedQInt q α w) ^ (n - 1) = 0 := by rw [hw]; exact zero_pow hsub
    rw [hpow, mul_zero, add_zero] at h
    exact h.symm

/-- Counterexample showing that
$\widetilde{G}_q(n, w : \alpha) = \widetilde{G}_{n,q}(w \mid \alpha)$ fails at $n = 1$ for every
$\|q\| < 1$, $\alpha \in \mathbb{N}$, and $w \in \mathbb{C}$, since
$\widetilde{G}_q(1, w : \alpha) = -q \ne 1 = \widetilde{G}_{1,q}(w \mid \alpha)$. -/
theorem weightedQGenocchiPolyCont_one_ne_poly {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) (w : ℂ) :
    weightedQGenocchiPolyCont q α 1 w ≠ weightedQGenocchiPoly q α 1 w := by
  rw [weightedQGenocchiPolyCont_one hq, weightedQGenocchiPoly_one hq]
  intro h
  have hqneg : q = -1 := by linear_combination -h
  rw [hqneg, norm_neg, norm_one] at hq
  exact lt_irrefl 1 hq

/-- Counterexample showing that
$\widetilde{G}_q(n, w : \alpha) = \widetilde{G}_{n,q}(w \mid \alpha)$ also fails at $n = 2$
when $w \ne 0$: at $q = 1/2$, $\alpha = 1$, $w = 1$,
$\widetilde{G}_{1/2}(2, 1 : 1) = -7/5 \ne 8/5 = \widetilde{G}_{2, 1/2}(1 \mid 1)$. -/
theorem weightedQGenocchiPolyCont_two_ne_poly :
    weightedQGenocchiPolyCont (1 / 2 : ℂ) 1 2 1 ≠ weightedQGenocchiPoly (1 / 2 : ℂ) 1 2 1 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have h := weightedQGenocchiPolyCont_natCast_add hq hq0 1 (by omega : 1 ≤ 2) 1
  have hw : weightedQInt (1 / 2 : ℂ) 1 1 = 1 :=
    weightedQInt_one (Or.inr (by norm_num : (1 / 2 : ℂ) ^ 1 ≠ 1))
  rw [hw, show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat] at h
  intro heq
  rw [heq] at h
  have hdiff : (↑(2 : ℕ) : ℂ) * (1 + (1 / 2 : ℂ)) * 1 = 0 := by
    linear_combination -h
  norm_num at hdiff

/-- At $w = 0$, $\widetilde{G}_q(s, 0 : \alpha) = \widetilde{G}_q(s : \alpha)$ for all $s \ge 0$
(and all $q \in \mathbb{C}$, $\alpha \in \mathbb{N}$). -/
theorem weightedQGenocchiPolyCont_at_zero_arg (q : ℂ) (α : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    weightedQGenocchiPolyCont q α s 0 = weightedQGenocchiCont q α s := by
  rw [weightedQGenocchiPolyCont_def]
  simp only [mul_zero, weightedQInt_zero]
  rw [neg_zero, Complex.cpow_zero, one_mul]
  have hzero : (fun k : ℤ ↦
      Complex.Gamma ((s : ℂ) + 1) *
        weightedQGenocchiCont q α ((k : ℂ) + ((Int.fract s : ℝ) : ℂ)) *
        q ^ (0 * ((k : ℂ) + ((Int.fract s : ℝ) : ℂ))) *
        (Complex.Gamma (1 + (k : ℂ) + ((Int.fract s : ℝ) : ℂ)))⁻¹ *
        (Complex.Gamma (1 + (⌊s⌋ : ℂ) - (k : ℂ)))⁻¹ *
        (0 : ℂ) ^ (⌊s⌋ - k).toNat) =
      fun k : ℤ ↦
        Complex.Gamma ((s : ℂ) + 1) *
          weightedQGenocchiCont q α ((k : ℂ) + ((Int.fract s : ℝ) : ℂ)) * 1 *
          (Complex.Gamma (1 + (k : ℂ) + ((Int.fract s : ℝ) : ℂ)))⁻¹ *
          (Complex.Gamma (1 + (⌊s⌋ : ℂ) - (k : ℂ)))⁻¹ *
          (0 : ℂ) ^ (⌊s⌋ - k).toNat := by
    ext k; rw [zero_mul, Complex.cpow_zero]
  rw [hzero]
  have hfl_nonneg : 0 ≤ ⌊s⌋ := Int.floor_nonneg.mpr hs
  have hfl_mem : ⌊s⌋ ∈ Finset.Icc (-1 : ℤ) ⌊s⌋ := by
    rw [Finset.mem_Icc]
    exact ⟨by omega, le_rfl⟩
  have hsingle : ∀ k ∈ Finset.Icc (-1 : ℤ) ⌊s⌋, k ≠ ⌊s⌋ →
      Complex.Gamma ((s : ℂ) + 1) *
          weightedQGenocchiCont q α ((k : ℂ) + ((Int.fract s : ℝ) : ℂ)) * 1 *
          (Complex.Gamma (1 + (k : ℂ) + ((Int.fract s : ℝ) : ℂ)))⁻¹ *
          (Complex.Gamma (1 + (⌊s⌋ : ℂ) - (k : ℂ)))⁻¹ *
          (0 : ℂ) ^ (⌊s⌋ - k).toNat = 0 := by
    intro k hk hkfl
    have hle : k ≤ ⌊s⌋ := (Finset.mem_Icc.mp hk).2
    have hpos : 0 < (⌊s⌋ - k).toNat := by omega
    rw [zero_pow hpos.ne', mul_zero]
  rw [Finset.sum_eq_single_of_mem ⌊s⌋ hfl_mem hsingle]
  have harg : (⌊s⌋ : ℂ) + ((Int.fract s : ℝ) : ℂ) = (s : ℂ) := by
    rw [Int.fract]
    push_cast
    ring
  have hs1 : Complex.Gamma ((s : ℂ) + 1) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m h ↦ ?_
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.neg_re,
      Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [harg, show (1 : ℂ) + (⌊s⌋ : ℂ) - (⌊s⌋ : ℂ) = 1 by ring, Complex.Gamma_one, inv_one,
    show ⌊s⌋ - ⌊s⌋ = 0 by omega, Int.toNat_zero, pow_zero, mul_one, mul_one,
    show 1 + (⌊s⌋ : ℂ) + ((Int.fract s : ℝ) : ℂ) =
      1 + ((⌊s⌋ : ℂ) + ((Int.fract s : ℝ) : ℂ)) by ring,
    harg, show 1 + (s : ℂ) = (s : ℂ) + 1 by ring]
  calc Complex.Gamma ((s : ℂ) + 1) * weightedQGenocchiCont q α s * 1 *
          (Complex.Gamma ((s : ℂ) + 1))⁻¹
      = (Complex.Gamma ((s : ℂ) + 1) * (Complex.Gamma ((s : ℂ) + 1))⁻¹) *
          weightedQGenocchiCont q α s := by ring
    _ = weightedQGenocchiCont q α s := by rw [mul_inv_cancel₀ hs1, one_mul]

end IntegerValues

section RegularityAndContinuity

/-- Fixed-index smooth/holomorphic branch expression coinciding with `weightedQGenocchiPolyCont`
on `[m, m + 1)`. -/
private noncomputable def weightedQGenocchiPolyContBranch (q : ℂ) (α m : ℕ) (z : ℂ) (w : ℂ) : ℂ :=
  q ^ (-((α : ℂ) * w)) *
    ∑ k ∈ Finset.Icc (-1 : ℤ) (m : ℤ),
      Complex.Gamma (z + 1) *
        weightedQGenocchiCont q α ((k : ℂ) + (z - (m : ℂ))) *
        q ^ ((α : ℂ) * w * ((k : ℂ) + (z - (m : ℂ)))) *
        (Complex.Gamma (1 + (k : ℂ) + (z - (m : ℂ))))⁻¹ *
        (Complex.Gamma (1 + (m : ℂ) - (k : ℂ)))⁻¹ *
        (weightedQInt q α w) ^ (m - k).toNat

/-- On any fixed integer-indexed interval `[m, m + 1)`, `⌊s⌋ = m` and `s - ⌊s⌋ = s - m`, so
`weightedQGenocchiPolyCont` coincides with `weightedQGenocchiPolyContBranch q α m s w`. -/
private lemma weightedQGenocchiPolyCont_joint_Ico_eq (q : ℂ) (α m : ℕ) {s : ℝ}
    (hs : s ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1)) (w : ℂ) :
    weightedQGenocchiPolyCont q α s w = weightedQGenocchiPolyContBranch q α m (s : ℂ) w := by
  have hfl : ⌊s⌋ = (m : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
  have hfr : ((Int.fract s : ℝ) : ℂ) = (s : ℂ) - (m : ℂ) := by
    rw [Int.fract, hfl]
    push_cast
    ring
  rw [weightedQGenocchiPolyCont_def, weightedQGenocchiPolyContBranch, hfl, hfr]
  simp only [Int.cast_natCast]

private lemma differentiableAt_complex_weightedQGenocchiPolyContBranch {q : ℂ} (hq : ‖q‖ < 1)
    (α m : ℕ) {z : ℂ} (hz : ∀ j : ℕ, z + 1 ≠ -(j : ℂ)) (w : ℂ) (hqw : q ≠ 0 ∨ w = 0) :
    DifferentiableAt ℂ (fun ζ : ℂ ↦ weightedQGenocchiPolyContBranch q α m ζ w) z := by
  have hg_gam : DifferentiableAt ℂ (fun ζ : ℂ ↦ Complex.Gamma (ζ + 1)) z :=
    (Complex.differentiableAt_Gamma _ hz).comp z (differentiableAt_id.add_const 1)
  have hsum : DifferentiableAt ℂ
      (fun ζ : ℂ ↦ ∑ k ∈ Finset.Icc (-1 : ℤ) (m : ℤ),
        Complex.Gamma (ζ + 1) *
          weightedQGenocchiCont q α ((k : ℂ) + (ζ - (m : ℂ))) *
          q ^ ((α : ℂ) * w * ((k : ℂ) + (ζ - (m : ℂ)))) *
          (Complex.Gamma (1 + (k : ℂ) + (ζ - (m : ℂ))))⁻¹ *
          (Complex.Gamma (1 + (m : ℂ) - (k : ℂ)))⁻¹ *
          (weightedQInt q α w) ^ (m - k).toNat) z := by
    refine DifferentiableAt.fun_sum fun k _ ↦ ?_
    have hcont : DifferentiableAt ℂ
        (fun ζ : ℂ ↦ weightedQGenocchiCont q α ((k : ℂ) + (ζ - (m : ℂ)))) z :=
      (differentiable_weightedQGenocchiCont hq α _).comp z
        ((differentiableAt_id.sub_const _).const_add _)
    have hpow : DifferentiableAt ℂ
        (fun ζ : ℂ ↦ q ^ ((α : ℂ) * w * ((k : ℂ) + (ζ - (m : ℂ))))) z := by
      rcases hqw with hq0 | rfl
      · exact (((differentiableAt_id.sub_const _).const_add _).const_mul _).const_cpow (.inl hq0)
      · have hconst :
            (fun ζ : ℂ ↦ q ^ ((α : ℂ) * (0 : ℂ) * ((k : ℂ) + (ζ - (m : ℂ))))) =
              fun _ ↦ 1 := by
          ext ζ; simp
        rw [hconst]
        exact differentiableAt_const 1
    have hinvg : DifferentiableAt ℂ
        (fun ζ : ℂ ↦ (Complex.Gamma (1 + (k : ℂ) + (ζ - (m : ℂ))))⁻¹) z :=
      (Complex.differentiable_one_div_Gamma _).comp z
        ((differentiableAt_id.sub_const _).const_add _)
    exact (((((hg_gam.mul hcont).mul hpow).mul hinvg).mul_const _).mul_const _)
  exact hsum.const_mul _

/-- On each open interval `(m, m + 1)` (`m : ℕ`), $s \mapsto \widetilde{G}_q(s, w : \alpha)$ is
real-analytic whenever $\|q\| < 1$ and ($q \ne 0$ or $w = 0$). -/
theorem analyticOnNhd_weightedQGenocchiPolyCont_Ioo {q : ℂ} (hq : ‖q‖ < 1) (α m : ℕ) (w : ℂ)
    (hqw : q ≠ 0 ∨ w = 0) :
    AnalyticOnNhd ℝ (fun s : ℝ ↦ weightedQGenocchiPolyCont q α s w)
      (Set.Ioo (m : ℝ) ((m : ℝ) + 1)) := by
  let U : Set ℂ := {ζ : ℂ | 0 < ζ.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hdiffU : DifferentiableOn ℂ (fun ζ : ℂ ↦ weightedQGenocchiPolyContBranch q α m ζ w) U := by
    intro ζ hζ
    have hnot : ∀ j : ℕ, ζ + 1 ≠ -(j : ℂ) := fun j h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
      have hpos : 0 < ζ.re := hζ
      linarith [Nat.cast_nonneg (α := ℝ) j]
    exact (differentiableAt_complex_weightedQGenocchiPolyContBranch hq α m hnot w
      hqw).differentiableWithinAt
  have hanaC : AnalyticOnNhd ℂ (fun ζ : ℂ ↦ weightedQGenocchiPolyContBranch q α m ζ w) U :=
    hdiffU.analyticOnNhd hU_open
  have hanaR : AnalyticOnNhd ℝ (fun s : ℝ ↦ weightedQGenocchiPolyContBranch q α m (s : ℂ) w)
      (Set.Ioo (m : ℝ) ((m : ℝ) + 1)) := by
    intro s hs
    have hsU : (s : ℂ) ∈ U := by
      change 0 < (s : ℂ).re
      rw [Complex.ofReal_re]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith [hs.1]
    have h1 : AnalyticAt ℝ (fun ζ : ℂ ↦ weightedQGenocchiPolyContBranch q α m ζ w) (s : ℂ) :=
      (hanaC (s : ℂ) hsU).restrictScalars
    exact h1.comp (Complex.ofRealCLM.analyticAt s)
  have heq : Set.EqOn (fun s : ℝ ↦ weightedQGenocchiPolyContBranch q α m (s : ℂ) w)
      (fun s : ℝ ↦ weightedQGenocchiPolyCont q α s w) (Set.Ioo (m : ℝ) ((m : ℝ) + 1)) :=
    fun s hs ↦ (weightedQGenocchiPolyCont_joint_Ico_eq q α m (Set.Ioo_subset_Ico_self hs) w).symm
  exact hanaR.congr isOpen_Ioo heq

/-- On each open interval `(m, m + 1)` (`m : ℕ`), $s \mapsto \widetilde{G}_q(s, w : \alpha)$ is
$C^\infty$-smooth whenever $\|q\| < 1$ and ($q \ne 0$ or $w = 0$). -/
theorem contDiffOn_weightedQGenocchiPolyCont_Ioo {q : ℂ} (hq : ‖q‖ < 1) (α m : ℕ) (w : ℂ)
    (hqw : q ≠ 0 ∨ w = 0) :
    ContDiffOn ℝ ⊤ (fun s : ℝ ↦ weightedQGenocchiPolyCont q α s w)
      (Set.Ioo (m : ℝ) ((m : ℝ) + 1)) :=
  fun s hs ↦
    ((analyticOnNhd_weightedQGenocchiPolyCont_Ioo hq α m w hqw s hs).contDiffAt).contDiffWithinAt

/-- On each open interval `(m, m + 1)` (`m : ℕ`), $s \mapsto \widetilde{G}_q(s, w : \alpha)$ is
real-differentiable whenever $\|q\| < 1$ and ($q \ne 0$ or $w = 0$). -/
theorem differentiableOn_weightedQGenocchiPolyCont_Ioo {q : ℂ} (hq : ‖q‖ < 1) (α m : ℕ) (w : ℂ)
    (hqw : q ≠ 0 ∨ w = 0) :
    DifferentiableOn ℝ (fun s : ℝ ↦ weightedQGenocchiPolyCont q α s w)
      (Set.Ioo (m : ℝ) ((m : ℝ) + 1)) :=
  fun s hs ↦ ((analyticOnNhd_weightedQGenocchiPolyCont_Ioo hq α m w hqw s
    hs).differentiableAt).differentiableWithinAt

private lemma continuous_weightedQInt {q : ℂ} (hq0 : q ≠ 0) (α : ℕ) :
    Continuous (fun w : ℂ ↦ weightedQInt q α w) := by
  by_cases hα : α = 0
  · subst hα
    simp only [weightedQInt_zero_left]
    exact continuous_id
  · have hfun : (fun w : ℂ ↦ weightedQInt q α w) =
        fun w ↦ (q ^ ((α : ℂ) * w) - 1) / (q ^ α - 1) := by
      ext w
      exact weightedQInt_of_ne_zero q hα w
    rw [hfun]
    exact (((continuous_const.mul continuous_id).const_cpow (Or.inl hq0)).sub
      continuous_const).div_const _

private lemma continuousAt_weightedQGenocchiPolyCont_branch {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (α m : ℕ) (p : ℝ × ℂ) (hp1 : (m : ℝ) ≤ p.1) :
    ContinuousAt (fun p : ℝ × ℂ ↦ weightedQGenocchiPolyContBranch q α m (p.1 : ℂ) p.2) p := by
  have hgam1 : ContinuousAt (fun p : ℝ × ℂ ↦ Complex.Gamma ((p.1 : ℂ) + 1)) p := by
    have hnot : ∀ j : ℕ, (p.1 : ℂ) + 1 ≠ -(j : ℂ) := fun j h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.neg_re,
        Complex.natCast_re] at hre
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith [hp1, Nat.cast_nonneg (α := ℝ) j]
    have hsum_ca : ContinuousAt (fun p : ℝ × ℂ ↦ (p.1 : ℂ) + 1) p :=
      (Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).add continuousAt_const
    exact ((Complex.differentiableAt_Gamma _ hnot).continuousAt.comp_of_eq hsum_ca rfl)
  have hpre : ContinuousAt (fun p : ℝ × ℂ ↦ q ^ (-((α : ℂ) * p.2))) p :=
    ((continuousAt_const.mul continuousAt_snd).neg).const_cpow (Or.inl hq0)
  have hwint : ContinuousAt (fun p : ℝ × ℂ ↦ weightedQInt q α p.2) p :=
    (continuous_weightedQInt hq0 α).continuousAt.comp continuousAt_snd
  have hsum : ContinuousAt
      (fun p : ℝ × ℂ ↦ ∑ k ∈ Finset.Icc (-1 : ℤ) (m : ℤ),
        Complex.Gamma ((p.1 : ℂ) + 1) *
          weightedQGenocchiCont q α ((k : ℂ) + ((p.1 : ℂ) - (m : ℂ))) *
          q ^ ((α : ℂ) * p.2 * ((k : ℂ) + ((p.1 : ℂ) - (m : ℂ)))) *
          (Complex.Gamma (1 + (k : ℂ) + ((p.1 : ℂ) - (m : ℂ))))⁻¹ *
          (Complex.Gamma (1 + (m : ℂ) - (k : ℂ)))⁻¹ *
          (weightedQInt q α p.2) ^ (m - k).toNat) p := by
    change Filter.Tendsto _ (𝓝 p) (𝓝 _)
    refine tendsto_finsetSum (Finset.Icc (-1 : ℤ) (m : ℤ)) fun k _ ↦ ?_
    have harg : ContinuousAt (fun p : ℝ × ℂ ↦ (k : ℂ) + ((p.1 : ℂ) - (m : ℂ))) p :=
      continuousAt_const.add
        ((Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).sub continuousAt_const)
    have hcont : ContinuousAt
        (fun p : ℝ × ℂ ↦ weightedQGenocchiCont q α ((k : ℂ) + ((p.1 : ℂ) - (m : ℂ)))) p :=
      (differentiable_weightedQGenocchiCont hq α).continuous.continuousAt.comp harg
    have hpow : ContinuousAt
        (fun p : ℝ × ℂ ↦ q ^ ((α : ℂ) * p.2 * ((k : ℂ) + ((p.1 : ℂ) - (m : ℂ))))) p :=
      ((continuousAt_const.mul continuousAt_snd).mul harg).const_cpow (Or.inl hq0)
    have hinvg : ContinuousAt
        (fun p : ℝ × ℂ ↦ (Complex.Gamma (1 + (k : ℂ) + ((p.1 : ℂ) - (m : ℂ))))⁻¹) p := by
      have harg1 : ContinuousAt (fun p : ℝ × ℂ ↦ 1 + (k : ℂ) + ((p.1 : ℂ) - (m : ℂ))) p :=
        ((continuousAt_const.add continuousAt_const).add
          ((Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).sub
            continuousAt_const))
      exact Complex.differentiable_one_div_Gamma.continuous.continuousAt.comp harg1
    exact (((((hgam1.mul hcont).mul hpow).mul hinvg).mul continuousAt_const).mul
      (hwint.pow _)).tendsto
  exact hpre.mul hsum

private lemma continuousOn_weightedQGenocchiPolyCont_Ico_prod {q : ℂ} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (α m : ℕ) :
    ContinuousOn (fun p : ℝ × ℂ ↦ weightedQGenocchiPolyCont q α p.1 p.2)
      (Set.Ico (m : ℝ) ((m : ℝ) + 1) ×ˢ Set.univ) := by
  have heq : Set.EqOn (fun p : ℝ × ℂ ↦ weightedQGenocchiPolyCont q α p.1 p.2)
      (fun p : ℝ × ℂ ↦ weightedQGenocchiPolyContBranch q α m (p.1 : ℂ) p.2)
      (Set.Ico (m : ℝ) ((m : ℝ) + 1) ×ˢ Set.univ) := fun p hp ↦
    weightedQGenocchiPolyCont_joint_Ico_eq q α m hp.1 p.2
  refine ContinuousOn.congr (fun p hp ↦ ?_) heq
  exact (continuousAt_weightedQGenocchiPolyCont_branch hq hq0 α m p hp.1.1).continuousWithinAt

/-- Left-hand limit identity at positive integer transitions `m + 1`: for every `m : ℕ` and
`w₀ : ℂ`, as `(s, w) → ((m + 1 : ℝ), w₀)` with `s ∈ [m, m + 1)`, the shifted formula on
`[m, m + 1)` converges to `weightedQGenocchiPolyCont q α (m + 1 : ℝ) w₀`. -/
private lemma tendsto_weightedQGenocchiPolyCont_Ico_left {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (α m : ℕ) (w₀ : ℂ) :
    Filter.Tendsto (fun p : ℝ × ℂ ↦ weightedQGenocchiPolyCont q α p.1 p.2)
      (𝓝[Set.Ico (m : ℝ) ((m : ℝ) + 1) ×ˢ Set.univ] (((m + 1 : ℕ) : ℝ), w₀))
      (𝓝 (weightedQGenocchiPolyCont q α ((m + 1 : ℕ) : ℝ) w₀)) := by
  have heq : Set.EqOn (fun p : ℝ × ℂ ↦ weightedQGenocchiPolyCont q α p.1 p.2)
      (fun p : ℝ × ℂ ↦ weightedQGenocchiPolyContBranch q α m (p.1 : ℂ) p.2)
      (Set.Ico (m : ℝ) ((m : ℝ) + 1) ×ˢ Set.univ) := fun p hp ↦
    weightedQGenocchiPolyCont_joint_Ico_eq q α m hp.1 p.2
  have hg_cont :
      ContinuousAt (fun p : ℝ × ℂ ↦ weightedQGenocchiPolyContBranch q α m (p.1 : ℂ) p.2)
        (((m + 1 : ℕ) : ℝ), w₀) :=
    continuousAt_weightedQGenocchiPolyCont_branch hq hq0 α m (((m + 1 : ℕ) : ℝ), w₀)
      (by push_cast; linarith)
  have hg_val : weightedQGenocchiPolyContBranch q α m (((m + 1 : ℕ) : ℝ) : ℂ) w₀ =
      weightedQGenocchiPolyCont q α ((m + 1 : ℕ) : ℝ) w₀ := by
    rw [weightedQGenocchiPolyContBranch, weightedQGenocchiPolyCont_natCast]
    congr 1
    have hsub : ((((m + 1 : ℕ) : ℝ) : ℂ) - (m : ℂ)) = 1 := by push_cast; ring
    have hgn : Complex.Gamma ((((m + 1 : ℕ) : ℝ) : ℂ) + 1) = (((m + 1).factorial : ℕ) : ℂ) := by
      simpa [Complex.ofReal_natCast] using Complex.Gamma_nat_eq_factorial (m + 1)
    have hneg :
        Complex.Gamma ((((m + 1 : ℕ) : ℝ) : ℂ) + 1) *
            weightedQGenocchiCont q α (((-1 : ℤ) : ℂ) + ((((m + 1 : ℕ) : ℝ) : ℂ) - (m : ℂ))) *
            q ^ ((α : ℂ) * w₀ * (((-1 : ℤ) : ℂ) + ((((m + 1 : ℕ) : ℝ) : ℂ) - (m : ℂ)))) *
            (Complex.Gamma (1 + ((-1 : ℤ) : ℂ) + ((((m + 1 : ℕ) : ℝ) : ℂ) - (m : ℂ))))⁻¹ *
            (Complex.Gamma (1 + (m : ℂ) - ((-1 : ℤ) : ℂ)))⁻¹ *
            (weightedQInt q α w₀) ^ (m - (-1 : ℤ)).toNat = 0 := by
      rw [hsub]
      simp only [Int.cast_neg, Int.cast_one, neg_add_cancel, weightedQGenocchiCont_zero, mul_zero,
        zero_mul]
    rw [natCast_sum_Icc_of_nonneg m _ hneg]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, weightedQGenocchiCont_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hgk : Complex.Gamma (1 + ((k : ℤ) : ℂ) + ((((m + 1 : ℕ) : ℝ) : ℂ) - (m : ℂ))) =
        (((k + 1).factorial : ℕ) : ℂ) := by
      rw [hsub, Int.cast_natCast, show 1 + (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) + 1 by push_cast; ring]
      exact Complex.Gamma_nat_eq_factorial (k + 1)
    have hgnk : Complex.Gamma (1 + (m : ℂ) - ((k : ℤ) : ℂ)) = ((m - k).factorial : ℂ) := by
      rw [Int.cast_natCast, show 1 + (m : ℂ) - (k : ℂ) = ((m - k : ℕ) : ℂ) + 1 by
        rw [Nat.cast_sub hkm]; ring]
      exact Complex.Gamma_nat_eq_factorial (m - k)
    have htoNat : ((m : ℤ) - (k : ℤ)).toNat = m - k := by omega
    have hsub_eq : m + 1 - (k + 1) = m - k := Nat.succ_sub_succ m k
    have hfac : (((m + 1).factorial : ℕ) : ℂ) * (((k + 1).factorial : ℕ) : ℂ)⁻¹ *
        ((m - k).factorial : ℂ)⁻¹ = ((m + 1).choose (k + 1) : ℂ) := by
      have hmul : ((m + 1).choose (k + 1) : ℂ) *
          (((k + 1).factorial : ℕ) : ℂ) * ((m - k).factorial : ℂ) =
          (((m + 1).factorial : ℕ) : ℂ) := by
        rw [← hsub_eq]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkm)
      have hk_ne : (((k + 1).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      have hnk_ne : ((m - k).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
      rw [← hmul]
      field_simp [hk_ne, hnk_ne]
    rw [hgn, hgk, hgnk, htoNat, hsub_eq, hsub]
    have harg1 : ((k : ℤ) : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    have hexp : (α : ℂ) * w₀ * ((k + 1 : ℕ) : ℂ) = (α : ℂ) * ((k + 1 : ℕ) : ℂ) * w₀ := by ring
    rw [harg1, hexp]
    calc (((m + 1).factorial : ℕ) : ℂ) * weightedQGenocchiCont q α ((k + 1 : ℕ) : ℂ) *
            q ^ ((α : ℂ) * ((k + 1 : ℕ) : ℂ) * w₀) *
            (((k + 1).factorial : ℕ) : ℂ)⁻¹ * ((m - k).factorial : ℂ)⁻¹ *
            (weightedQInt q α w₀) ^ (m - k)
        = ((((m + 1).factorial : ℕ) : ℂ) * (((k + 1).factorial : ℕ) : ℂ)⁻¹ *
              ((m - k).factorial : ℂ)⁻¹) *
            q ^ ((α : ℂ) * ((k + 1 : ℕ) : ℂ) * w₀) *
            weightedQGenocchiCont q α ((k + 1 : ℕ) : ℂ) * (weightedQInt q α w₀) ^ (m - k) := by
          ring
      _ = _ := by rw [hfac]
  exact ((hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventuallyEq_nhdsWithin_of_eqOn heq.symm)).trans_eq (congrArg nhds hg_val)

/-- Joint continuity of $(s, w) \mapsto \widetilde{G}_q(s, w : \alpha)$ on
$[0, \infty) \times \mathbb{C}$ for every $\|q\| < 1$ with $q \ne 0$ and $\alpha \in \mathbb{N}$
(stitching across all integer transitions $s = m + 1$). -/
theorem continuousOn_weightedQGenocchiPolyCont_prod {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (α : ℕ) :
    ContinuousOn (fun p : ℝ × ℂ ↦ weightedQGenocchiPolyCont q α p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  intro p₀ hp₀
  rcases p₀ with ⟨s₀, w₀⟩
  have hs₀ : 0 ≤ s₀ := hp₀.1
  have hfl_nonneg : 0 ≤ ⌊s₀⌋ := Int.floor_nonneg.mpr hs₀
  set m : ℕ := ⌊s₀⌋.toNat
  have hm_eq : (m : ℤ) = ⌊s₀⌋ := Int.toNat_of_nonneg hfl_nonneg
  have hmem_Ico : (s₀, w₀) ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1) ×ˢ Set.univ := by
    refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
    · exact_mod_cast hm_eq ▸ Int.floor_le s₀
    · exact_mod_cast hm_eq ▸ Int.lt_floor_add_one s₀
  rcases lt_or_eq_of_le hmem_Ico.1.1 with hlt | heq
  · have hopen : IsOpen (Set.Ioo (m : ℝ) ((m : ℝ) + 1) ×ˢ (Set.univ : Set ℂ)) :=
      isOpen_Ioo.prod isOpen_univ
    have hmem_open : (s₀, w₀) ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1) ×ˢ (Set.univ : Set ℂ) :=
      ⟨⟨hlt, hmem_Ico.1.2⟩, Set.mem_univ _⟩
    have hcont := (continuousOn_weightedQGenocchiPolyCont_Ico_prod hq hq0 α m).mono
      (Set.prod_mono Set.Ioo_subset_Ico_self Set.Subset.rfl)
    exact (hcont.continuousAt (hopen.mem_nhds hmem_open)).continuousWithinAt
  · rcases m with _ | k
    · have hs₀_zero : s₀ = 0 := by simpa using heq.symm
      subst hs₀_zero
      have hnb : (Set.Ico (0 : ℝ) 1 ×ˢ (Set.univ : Set ℂ)) ∈
          𝓝[Set.Ici (0 : ℝ) ×ˢ Set.univ] ((0 : ℝ), w₀) := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        refine ⟨Set.Iio (1 : ℝ) ×ˢ Set.univ,
          (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨zero_lt_one, Set.mem_univ _⟩, ?_⟩
        rintro ⟨s, w⟩ ⟨hs1, hs0⟩
        exact ⟨⟨hs0.1, hs1.1⟩, Set.mem_univ _⟩
      have hmem0 : ((0 : ℝ), w₀) ∈ Set.Ico ((0 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + 1) ×ˢ Set.univ := by
        simp
      have hc := continuousOn_weightedQGenocchiPolyCont_Ico_prod hq hq0 α 0 ((0 : ℝ), w₀) hmem0
      simp only [Nat.cast_zero, zero_add] at hc
      exact hc.mono_of_mem_nhdsWithin hnb
    · have hs₀_eq : s₀ = ((k + 1 : ℕ) : ℝ) := heq.symm
      subst hs₀_eq
      have hleft :
          ContinuousWithinAt (fun p : ℝ × ℂ ↦ weightedQGenocchiPolyCont q α p.1 p.2)
            (Set.Ico (k : ℝ) ((k : ℝ) + 1) ×ˢ Set.univ) (((k + 1 : ℕ) : ℝ), w₀) :=
        tendsto_weightedQGenocchiPolyCont_Ico_left hq hq0 α k w₀
      have hright := continuousOn_weightedQGenocchiPolyCont_Ico_prod hq hq0 α (k + 1)
        (((k + 1 : ℕ) : ℝ), w₀) ⟨⟨le_rfl, by linarith⟩, Set.mem_univ _⟩
      have hunion :
          ((Set.Ico (k : ℝ) ((k : ℝ) + 1) ×ˢ (Set.univ : Set ℂ)) ∪
            (Set.Ico ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) + 1) ×ˢ (Set.univ : Set ℂ))) ∈
            𝓝[Set.Ici (0 : ℝ) ×ˢ Set.univ] (((k + 1 : ℕ) : ℝ), w₀) := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        refine ⟨Set.Ioo (k : ℝ) (((k + 1 : ℕ) : ℝ) + 1) ×ˢ Set.univ,
          (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by push_cast; linarith, by push_cast; linarith⟩,
            Set.mem_univ _⟩, ?_⟩
        rintro ⟨s, w⟩ ⟨⟨hs_low, _⟩, ⟨hs_ge, _⟩⟩
        rcases lt_or_ge s ((k + 1 : ℕ) : ℝ) with hlt' | hge'
        · exact Or.inl ⟨⟨hs_low.1.le, by push_cast at hlt' ⊢; exact hlt'⟩, Set.mem_univ _⟩
        · exact Or.inr ⟨⟨hge', hs_low.2⟩, Set.mem_univ _⟩
      exact (ContinuousWithinAt.union hleft hright).mono_of_mem_nhdsWithin hunion

/-- Continuity of $s \mapsto \widetilde{G}_q(s, w : \alpha)$ on $[0, \infty)$ for all $\|q\| < 1$,
$\alpha \in \mathbb{N}$, and $w \in \mathbb{C}$ (whenever $q \ne 0$ or $w = 0$). -/
theorem continuousOn_weightedQGenocchiPolyCont_Ici {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) (w : ℂ)
    (hqw : q ≠ 0 ∨ w = 0) :
    ContinuousOn (fun s : ℝ ↦ weightedQGenocchiPolyCont q α s w) (Set.Ici (0 : ℝ)) := by
  rcases hqw with hq0 | rfl
  · exact (continuousOn_weightedQGenocchiPolyCont_prod hq hq0 α).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨hs, Set.mem_univ _⟩
  · have heq : Set.EqOn (fun s : ℝ ↦ weightedQGenocchiPolyCont q α s 0)
        (fun s : ℝ ↦ weightedQGenocchiCont q α s) (Set.Ici (0 : ℝ)) :=
      fun s hs ↦ weightedQGenocchiPolyCont_at_zero_arg q α hs
    refine ContinuousOn.congr ?_ heq
    exact ((differentiable_weightedQGenocchiCont hq α).continuous.comp
      Complex.continuous_ofReal).continuousOn

/-- Joint continuity on the deformation region $1 \le s \le 2$, $-1/2 \le w \le 1/2$
(`main.tex` lines 478–481): $(s, w) \mapsto \widetilde{G}_q(s, w : \alpha)$ is continuous on
`Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)` for every $\|q\| < 1$ with $q \ne 0$ and
$\alpha \in \mathbb{N}$, interpolating continuously from $\widetilde{G}_q(1, w : \alpha)$ to
$\widetilde{G}_q(2, w : \alpha)$. -/
theorem continuousOn_weightedQGenocchiPolyCont_deform {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (α : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ weightedQGenocchiPolyCont q α p.1 (p.2 : ℂ))
      (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
  refine (continuousOn_weightedQGenocchiPolyCont_prod hq hq0 α).comp
    (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)).continuousOn ?_
  rintro ⟨s, w⟩ ⟨hs, _⟩
  have hs0 : (0 : ℝ) ≤ s := le_trans zero_le_one hs.1
  exact ⟨hs0, Set.mem_univ _⟩

end RegularityAndContinuity

end Papers.arxiv_1204_1996

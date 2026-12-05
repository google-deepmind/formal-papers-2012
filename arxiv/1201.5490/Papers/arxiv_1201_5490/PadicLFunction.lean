/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Hassan
   Jolany, "p-adic interpolating function associated with modified Dirichlet's type of twisted
   q-euler numbers and polynomials with weight alpha", arXiv:1201.5490 (v1),
   https://arxiv.org/abs/1201.5490, DOI: https://doi.org/10.7153/jca-02-04. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1201_5490.Combinatorial
public import Papers.arxiv_1201_5490.TeichmullerTwist

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# $p$-adic Twisted $q$-Euler $L$-Function and Power-Series Analyticity (`arxiv-1201.5490`, §4)

This module defines the modified Dirichlet's type of twisted $p$-adic $q$-Euler $L$-function
$l_{p,q}^{(\alpha,w)}(s \mid \chi)$ (`padicEulerLFunction`) and its $[F]_{-q}$-normalized version
(`padicEulerLFunctionNormalized`), and establishes summability, convergent power-series
representations, and continuity on Washington's disc `washingtonDisc p K` when $p \mid F$
(`arXiv:1201.5490v1`, Section 4, Eq. (4.1)).

## Main declarations

* `Papers.arxiv_1201_5490.norm_pow_sub_one_lt_one`
* `Papers.arxiv_1201_5490.norm_sub_one_lt_one_of_one_sub_le`
* `Papers.arxiv_1201_5490.norm_one_sub_lt_expRadius_of_le`
* `Papers.arxiv_1201_5490.norm_sub_one_lt_one_of_expRadius`
* `Papers.arxiv_1201_5490.norm_ratCast_add_div_mul_pow_lt`
* `Papers.arxiv_1201_5490.norm_ratCast_div_mul_pow_lt`
* `Papers.arxiv_1201_5490.norm_one_sub_qPow_le_inv`
* `Papers.arxiv_1201_5490.padicEulerLFunction`
* `Papers.arxiv_1201_5490.padicEulerLFunction_eq_sum_Icc`
* `Papers.arxiv_1201_5490.padicEulerLFunctionNormalized`
* `Papers.arxiv_1201_5490.summable_padicEulerLFunction_term`
* `Papers.arxiv_1201_5490.exists_powerSeries_padicEulerLFunction`
* `Papers.arxiv_1201_5490.exists_powerSeries_padicEulerLFunctionNormalized`
* `Papers.arxiv_1201_5490.continuousOn_padicEulerLFunction`
* `Papers.arxiv_1201_5490.continuousOn_padicEulerLFunctionNormalized`

## Source correspondence

* Section 4, Eq. (4.1) (lines 1296–1305) and Theorem 10 first equality (lines 1390–1395):
  `padicEulerLFunction`, `padicEulerLFunction_eq_sum_Icc`, `padicEulerLFunctionNormalized`,
  `summable_padicEulerLFunction_term`, `exists_powerSeries_padicEulerLFunction`,
  `continuousOn_padicEulerLFunction`.
-/

public section

open Filter Topology

namespace Papers.arxiv_1201_5490

section NormHelpers

/-- Bound `‖u ^ m - 1‖ < 1` deduced from `‖u - 1‖ < 1` in an ultrametric normed field. -/
theorem norm_pow_sub_one_lt_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {u : K} (hu : ‖u - 1‖ < 1) (m : ℕ) : ‖u ^ m - 1‖ < 1 := by
  simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hu m

/-- Bound `‖u - 1‖ < 1` deduced from `‖1 - u‖ ≤ p⁻¹` for `p ≠ 2`. -/
theorem norm_sub_one_lt_one_of_one_sub_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] {u : K} (hu : ‖1 - u‖ ≤ (p : ℝ)⁻¹) : ‖u - 1‖ < 1 := by
  rw [norm_sub_rev]
  exact (hu.trans_lt (Padic.inv_lt_expRadius hp2)).trans Padic.expRadius_lt_one

/-- Bound `‖1 - u‖ < Padic.expRadius p` deduced from `‖1 - u‖ ≤ p⁻¹` for `p ≠ 2`. -/
theorem norm_one_sub_lt_expRadius_of_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] {u : K} (hu : ‖1 - u‖ ≤ (p : ℝ)⁻¹) : ‖1 - u‖ < Padic.expRadius p :=
  hu.trans_lt (Padic.inv_lt_expRadius hp2)

/-- Bound `‖u - 1‖ < 1` deduced from `‖1 - u‖ < Padic.expRadius p`. -/
theorem norm_sub_one_lt_one_of_expRadius {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    {u : K} (hu : ‖1 - u‖ < Padic.expRadius p) : ‖u - 1‖ < 1 := by
  rw [norm_sub_rev]; exact hu.trans Padic.expRadius_lt_one

private lemma norm_pow_sub_one_lt_one_of_one_sub_le_local {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] {u : K} (hu : ‖1 - u‖ ≤ (p : ℝ)⁻¹)
    (m : ℕ) : ‖u ^ m - 1‖ < 1 :=
  norm_pow_sub_one_lt_one (norm_sub_one_lt_one_of_one_sub_le hp2 hu) m

/-- Rational argument bound `‖((m + a : ℚ) / k : K)‖ * ‖1 - q_α ^ M‖ < Padic.expRadius p`
when `k ≠ 0` and `k ∣ M`. -/
theorem norm_ratCast_add_div_mul_pow_lt {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q_α : K}
    (hq_α : ‖1 - q_α‖ < Padic.expRadius p) (m : ℤ) (a : ℕ) {k M : ℕ} (hk : k ≠ 0)
    (hkM : k ∣ M) :
    ‖(((m + a : ℚ) / k : ℚ) : K)‖ * ‖1 - q_α ^ M‖ < Padic.expRadius p := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨c, rfl⟩ := hkM
  have hnorm_k : ‖(k : K)‖ ≠ 0 := norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hk)
  rw [Padic.norm_one_sub_pow_eq hq_α (k * c), Nat.cast_mul, norm_mul, Rat.cast_div, Rat.cast_add,
    Rat.cast_intCast, Rat.cast_natCast a, Rat.cast_natCast k, norm_div]
  have hcast : ((m : ℤ) : K) + (a : K) = (((m + a : ℤ) : ℤ) : K) := by
    rw [Int.cast_add, Int.cast_natCast]
  rw [hcast, show (‖(((m + a : ℤ) : ℤ) : K)‖ / ‖(k : K)‖) *
      ((‖(k : K)‖ * ‖(c : K)‖) * ‖1 - q_α‖) =
      ‖((m + a : ℤ) : K)‖ * ‖(c : K)‖ * ‖1 - q_α‖ * (‖(k : K)‖ / ‖(k : K)‖) by ring,
    div_self hnorm_k, mul_one]
  have h1 : ‖((m + a : ℤ) : K)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one K _
  have h2 : ‖(c : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K c
  have h12 : ‖((m + a : ℤ) : K)‖ * ‖(c : K)‖ ≤ 1 :=
    (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
  exact (mul_le_of_le_one_left (norm_nonneg _) h12).trans_lt hq_α

/-- Rational argument bound `‖((a : ℚ) / k : K)‖ * ‖1 - q_α ^ M‖ < Padic.expRadius p`
when `k ≠ 0` and `k ∣ M`. -/
theorem norm_ratCast_div_mul_pow_lt {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q_α : K}
    (hq_α : ‖1 - q_α‖ < Padic.expRadius p) (a : ℕ) {k M : ℕ} (hk : k ≠ 0) (hkM : k ∣ M) :
    ‖(((a : ℚ) / k : ℚ) : K)‖ * ‖1 - q_α ^ M‖ < Padic.expRadius p := by
  simpa only [Int.cast_zero, zero_add] using norm_ratCast_add_div_mul_pow_lt hq_α 0 a hk hkM

end NormHelpers

section PadicLFunctionDefs

/-- If `‖1 - q‖ ≤ p⁻¹` and `‖α‖ ≤ 1`, then the analytic $q$-power `Padic.qPow q α` satisfies
`‖1 - Padic.qPow q α‖ ≤ p⁻¹`. -/
theorem norm_one_sub_qPow_le_inv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {q α : K} (hq : ‖1 - q‖ ≤ (p : ℝ)⁻¹) (hα : ‖α‖ ≤ 1) :
    ‖1 - Padic.qPow q α‖ ≤ (p : ℝ)⁻¹ := by
  have hrad := norm_one_sub_lt_expRadius_of_le hp2 hq
  have harg : ‖α * Padic.qLog q‖ < Padic.expRadius p := by
    rw [norm_mul, Padic.norm_qLog_eq hrad]
    exact (mul_le_of_le_one_left (norm_nonneg _) hα).trans_lt hrad
  rw [Padic.qPow_def, norm_sub_rev, Padic.norm_exp_sub_one_eq harg, norm_mul,
    Padic.norm_qLog_eq hrad]
  exact (mul_le_of_le_one_left (norm_nonneg _) hα).trans hq

/-- The modified Dirichlet's type of twisted $p$-adic $q$-Euler $L$-function with weight $\alpha$,
$l_{p,q}^{(\alpha,w)}(s \mid \chi)$ (Eq. (4.1) with the $p \nmid a$ restriction):
$$\sum_{\substack{0 \le a < F \\ p \nmid a}} \chi(a) (-1)^a w^a
  \langle a \rangle_{q_\alpha}^{-s}
  \sum_{l=0}^{\infty} \binom{-s}{l} q_\alpha^{a l}
  \left(\frac{[F]_{q_\alpha}}{[a]_{q_\alpha}}\right)^l
  \boldsymbol{E}_{l, q^F}^{(\alpha, w^F)}.$$ -/
noncomputable def padicEulerLFunction (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {f : ℕ}
    (χ : DirichletCharacter K f) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ ≤ (p : ℝ)⁻¹) (hw : ‖w - 1‖ < 1) (F : ℕ) (s : K) : K :=
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  ∑ a ∈ (Finset.range F).filter (fun a ↦ ¬ p ∣ a),
    χ a * (-1 : K) ^ a * w ^ a *
      Padic.qPow (padicQDiamond p q_α a) (-s) *
      ∑' l : ℕ,
        Ring.choose (-s) l * q_α ^ (a * l) *
          (Padic.qBracket q_α (F : K) / Padic.qBracket q_α (a : K)) ^ l *
          modifiedEulerNumber p hp2 (q ^ F) (q_α ^ F) (w ^ F)
            (norm_pow_sub_one_lt_one hq F)
            (norm_pow_sub_one_lt_one_of_one_sub_le_local hp2 hq_α F)
            (norm_pow_sub_one_lt_one hw F) l

/-- Definitional unfolding of `padicEulerLFunction`. -/
theorem padicEulerLFunction_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {f : ℕ}
    (χ : DirichletCharacter K f) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ ≤ (p : ℝ)⁻¹) (hw : ‖w - 1‖ < 1) (F : ℕ) (s : K) :
    let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    padicEulerLFunction p hp2 χ q q_α w hq hq_α hw F s =
      ∑ a ∈ (Finset.range F).filter (fun a ↦ ¬ p ∣ a),
        χ a * (-1 : K) ^ a * w ^ a *
          Padic.qPow (padicQDiamond p q_α a) (-s) *
          ∑' l : ℕ,
            Ring.choose (-s) l * q_α ^ (a * l) *
              (Padic.qBracket q_α (F : K) / Padic.qBracket q_α (a : K)) ^ l *
              modifiedEulerNumber p hp2 (q ^ F) (q_α ^ F) (w ^ F)
                (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq F)
                (by have hq1 := norm_sub_one_lt_one_of_one_sub_le hp2 hq_α
                    simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq1 F)
                (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hw F) l := by
  rfl

/-- Equivalence of the `0 ≤ a < F` and `1 ≤ a ≤ F` outer summations for `padicEulerLFunction`
when `p ∣ F` (since `p ∣ 0` and `p ∣ F`, both endpoints are excluded by `¬ p ∣ a`). -/
theorem padicEulerLFunction_eq_sum_Icc (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {f : ℕ}
    (χ : DirichletCharacter K f) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ ≤ (p : ℝ)⁻¹) (hw : ‖w - 1‖ < 1) {F : ℕ} (hpF : p ∣ F) (s : K) :
    let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    padicEulerLFunction p hp2 χ q q_α w hq hq_α hw F s =
      ∑ a ∈ (Finset.Icc 1 F).filter (fun a ↦ ¬ p ∣ a),
        χ a * (-1 : K) ^ a * w ^ a * Padic.qPow (padicQDiamond p q_α a) (-s) *
          ∑' l : ℕ, Ring.choose (-s) l * q_α ^ (a * l) *
            (Padic.qBracket q_α (F : K) / Padic.qBracket q_α (a : K)) ^ l *
            modifiedEulerNumber p hp2 (q ^ F) (q_α ^ F) (w ^ F) (norm_pow_sub_one_lt_one hq F)
              (norm_pow_sub_one_lt_one (norm_sub_one_lt_one_of_one_sub_le hp2 hq_α) F)
              (norm_pow_sub_one_lt_one hw F) l := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  rw [padicEulerLFunction_def]
  have hfilter : (Finset.range F).filter (fun a ↦ ¬ p ∣ a) =
      (Finset.Icc 1 F).filter (fun a ↦ ¬ p ∣ a) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨haF, hna⟩
      refine ⟨⟨?_, haF.le⟩, hna⟩
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · exact (hna (dvd_zero p)).elim
      · exact hpos
    · rintro ⟨⟨_, haF⟩, hna⟩
      refine ⟨lt_of_le_of_ne haF ?_, hna⟩
      rintro rfl
      exact hna hpF
  rw [hfilter]

/-- The $[F]_{-q}$-normalized $p$-adic twisted $q$-Euler $L$-function
`([F]_{-q})⁻¹ * l_{p,q}^{(α,w)}(s | χ)`, independent of the auxiliary period `F` on
`washingtonDisc p K`. -/
noncomputable def padicEulerLFunctionNormalized (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {f : ℕ} (χ : DirichletCharacter K f) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ ≤ (p : ℝ)⁻¹) (hw : ‖w - 1‖ < 1) (F : ℕ) (s : K) : K :=
  (QAnalogue.qInt (-q) F)⁻¹ * padicEulerLFunction p hp2 χ q q_α w hq hq_α hw F s

/-- Definitional unfolding of `padicEulerLFunctionNormalized`. -/
theorem padicEulerLFunctionNormalized_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {f : ℕ} (χ : DirichletCharacter K f) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ ≤ (p : ℝ)⁻¹) (hw : ‖w - 1‖ < 1) (F : ℕ) (s : K) :
    padicEulerLFunctionNormalized p hp2 χ q q_α w hq hq_α hw F s =
      (QAnalogue.qInt (-q) F)⁻¹ * padicEulerLFunction p hp2 χ q q_α w hq hq_α hw F s := by
  rfl

end PadicLFunctionDefs

section Analyticity

private lemma norm_qBracket_div_le_inv {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q_α : K}
    (hq_α : ‖1 - q_α‖ ≤ (p : ℝ)⁻¹) {F a : ℕ} (hpF : p ∣ F) (ha : ¬ p ∣ a) :
    ‖Padic.qBracket q_α (F : K) / Padic.qBracket q_α (a : K)‖ ≤ (p : ℝ)⁻¹ := by
  have hrad := norm_one_sub_lt_expRadius_of_le hp2 hq_α
  have hF_mul : ‖(F : K)‖ * ‖1 - q_α‖ < Padic.expRadius p :=
    (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K F)).trans_lt hrad
  have ha_mul : ‖(a : K)‖ * ‖1 - q_α‖ < Padic.expRadius p :=
    (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K a)).trans_lt hrad
  have hF_norm : ‖(F : K)‖ ≤ (p : ℝ)⁻¹ := by
    rcases hpF with ⟨k, rfl⟩
    rw [Nat.cast_mul, norm_mul, TauCeti.norm_natCast_eq_norm_padic (p := p), Padic.norm_p]
    exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one K k)
  have ha_norm : ‖(a : K)‖ = 1 := by
    rw [TauCeti.norm_natCast_eq_norm_padic (p := p), Padic.norm_natCast_eq_one_iff]
    exact hp.out.coprime_iff_not_dvd.mpr ha
  rw [norm_div, Padic.norm_qBracket_eq hrad hF_mul, Padic.norm_qBracket_eq hrad ha_mul, ha_norm,
    div_one]
  exact hF_norm

/-- Summability of the inner binomial series in `padicEulerLFunction` whenever `p ∣ F`, `¬ p ∣ a`,
and `s ∈ washingtonDisc p K`. -/
theorem summable_padicEulerLFunction_term {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {q q_α w : K} (hq : ‖q - 1‖ < 1) (hq_α : ‖1 - q_α‖ ≤ (p : ℝ)⁻¹) (hw : ‖w - 1‖ < 1)
    {F a : ℕ} (hpF : p ∣ F) (ha : ¬ p ∣ a) {s : K} (hs : s ∈ washingtonDisc p K) :
    let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    Summable fun l : ℕ ↦
      Ring.choose (-s) l * q_α ^ (a * l) *
        (Padic.qBracket q_α (F : K) / Padic.qBracket q_α (a : K)) ^ l *
        modifiedEulerNumber p hp2 (q ^ F) (q_α ^ F) (w ^ F)
          (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq F)
          (by have hq1 := norm_sub_one_lt_one_of_one_sub_le hp2 hq_α
              simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq1 F)
          (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hw F) l := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  set z : K := Padic.qBracket q_α (F : K) / Padic.qBracket q_α (a : K)
  have hz := norm_qBracket_div_le_inv hp2 hq_α hpF ha
  have hlt := (norm_ringChoose_neg_mul_pow_le hp2 hs hz 0).2
  have hpos : 0 ≤ max ‖s‖ 1 / washingtonRadius p :=
    div_nonneg (le_trans zero_le_one (le_max_right _ _)) (washingtonRadius_pos p).le
  have hq_α_norm : ‖q_α‖ = 1 :=
    PadicInt.norm_eq_one_of_norm_sub_one_lt_one (norm_sub_one_lt_one_of_one_sub_le hp2 hq_α)
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hpos hlt) fun l ↦ ?_
  have hch := (norm_ringChoose_neg_mul_pow_le hp2 hs hz l).1
  have hqF : ‖q ^ F - 1‖ < 1 := by
    simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq F
  have hq_αF : ‖q_α ^ F - 1‖ < 1 := by
    have hq1 := norm_sub_one_lt_one_of_one_sub_le hp2 hq_α
    simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq1 F
  have hwF : ‖w ^ F - 1‖ < 1 := by
    simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hw F
  have hE := norm_modifiedEulerNumber_le_one hp2 (q ^ F) (q_α ^ F) (w ^ F) hqF hq_αF hwF l
  rw [norm_mul, norm_mul, norm_mul, norm_pow q_α (a * l), hq_α_norm, one_pow, mul_one,
    ← norm_mul (Ring.choose (-s) l) (z ^ l)]
  exact (mul_le_mul hch hE (norm_nonneg _) (pow_nonneg hpos l)).trans_eq (mul_one _)

private lemma exists_powerSeries_qPow_neg {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {u : K} (hu : ‖1 - u‖ ≤ (p : ℝ)⁻¹) :
    ∃ G : PowerSeries K, PowerSeries.IsBoundedPadic (washingtonRadius p) G ∧
      ∀ s ∈ washingtonDisc p K, PowerSeries.ultrametricEval G s = Padic.qPow u (-s) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hrad := norm_one_sub_lt_expRadius_of_le hp2 hu
  let lam : K := -Padic.qLog u
  let G : PowerSeries K := PowerSeries.mk fun k : ℕ ↦ (k.factorial : K)⁻¹ * lam ^ k
  refine ⟨G, ⟨1, zero_le_one, fun k ↦ ?_⟩, fun s _ ↦ ?_⟩
  · rw [PowerSeries.coeff_mk, norm_mul, norm_pow]
    have hlam : ‖lam‖ ≤ (p : ℝ)⁻¹ := by
      dsimp only [lam]; rw [norm_neg, Padic.norm_qLog_eq hrad]; exact hu
    have hrw : ‖lam‖ * washingtonRadius p ≤ Padic.expRadius p := by
      rw [washingtonRadius_eq_mul_expRadius]
      calc ‖lam‖ * ((p : ℝ) * Padic.expRadius p)
          ≤ (p : ℝ)⁻¹ * ((p : ℝ) * Padic.expRadius p) :=
            mul_le_mul_of_nonneg_right hlam (mul_nonneg hp_pos.le Padic.expRadius_pos.le)
        _ = Padic.expRadius p := by rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]
    calc ‖((k.factorial : K)⁻¹)‖ * ‖lam‖ ^ k * washingtonRadius p ^ k
        = ‖((k.factorial : K)⁻¹)‖ * (‖lam‖ * washingtonRadius p) ^ k := by rw [mul_pow, mul_assoc]
      _ ≤ ‖((k.factorial : K)⁻¹)‖ * Padic.expRadius p ^ k :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (washingtonRadius_pos p).le) hrw k)
            (norm_nonneg _)
      _ ≤ 1 := Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one k
  · rw [PowerSeries.ultrametricEval_def, Padic.qPow_def, Padic.exp_def]
    refine tsum_congr fun k ↦ ?_
    rw [PowerSeries.coeff_mk, show (-s) * Padic.qLog u = lam * s by dsimp only [lam]; ring,
      mul_pow, mul_assoc]

private lemma ringChoose_neg_eq_sum_range {K : Type*} [Field K] [CharZero K] (s : K) (l : ℕ) :
    Ring.choose (-s) l = ∑ k ∈ Finset.range (l + 1),
      ((l.factorial : K)⁻¹ * ((((descPochhammer ℤ l).comp (-Polynomial.X)).coeff k : ℤ) : K)) *
        s ^ k := by
  let P : Polynomial ℤ := (descPochhammer ℤ l).comp (-Polynomial.X)
  have hdeg : P.natDegree ≤ l := by
    simpa only [P, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one,
      descPochhammer_natDegree] using
      Polynomial.natDegree_comp_le (p := descPochhammer ℤ l) (q := -Polynomial.X)
  have heval : (descPochhammer ℤ l).smeval (-s) =
      ∑ k ∈ Finset.range (l + 1), ((P.coeff k : ℤ) : K) * s ^ k := by
    rw [← Polynomial.eval₂_smulOneHom_eq_smeval,
      show (RingHom.smulOneHom : ℤ →+* K) = Int.castRingHom K by ext; simp]
    have hcomp : Polynomial.eval₂ (Int.castRingHom K) s P =
        Polynomial.eval₂ (Int.castRingHom K) (-s) (descPochhammer ℤ l) := by
      dsimp only [P]; rw [Polynomial.eval₂_comp, Polynomial.eval₂_neg, Polynomial.eval₂_X]
    rw [← hcomp, Polynomial.eval₂_eq_sum_range' (Int.castRingHom K) (Nat.lt_succ_of_le hdeg)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  rw [Ring.choose_eq_smul, smul_eq_mul, heval, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma exists_powerSeries_binomial_tail {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (c : ℕ → K) (hc : ∀ l : ℕ, ‖c l‖ ≤ (p : ℝ)⁻¹ ^ l)
    (hsumm : ∀ s ∈ washingtonDisc p K,
      let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
      Summable fun l : ℕ ↦ Ring.choose (-s) l * c l) :
    let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    ∃ G : PowerSeries K, PowerSeries.IsBoundedPadic (washingtonRadius p) G ∧
      ∀ s ∈ washingtonDisc p K,
        PowerSeries.ultrametricEval G s = ∑' l : ℕ, Ring.choose (-s) l * c l := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let P (l : ℕ) : Polynomial ℤ := (descPochhammer ℤ l).comp (-Polynomial.X)
  let term (k l : ℕ) : K :=
    if k ≤ l then ((l.factorial : K)⁻¹ * (((P l).coeff k : ℤ) : K)) * c l else 0
  have hw_pos := washingtonRadius_pos p
  have hinv_nonneg : 0 ≤ (washingtonRadius p)⁻¹ := inv_nonneg.mpr hw_pos.le
  have hinv_lt1 : (washingtonRadius p)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_washingtonRadius hp2)
  have hterm_le_l : ∀ k l : ℕ, ‖term k l‖ ≤ (washingtonRadius p)⁻¹ ^ l := fun k l ↦ by
    dsimp only [term]; split_ifs with hkl
    · have hexp_inv_nn : 0 ≤ (Padic.expRadius p ^ l)⁻¹ :=
        inv_nonneg.mpr (pow_nonneg Padic.expRadius_pos.le l)
      have hfac : ‖((l.factorial : K)⁻¹)‖ ≤ (Padic.expRadius p ^ l)⁻¹ := by
        rw [← one_mul (Padic.expRadius p ^ l)⁻¹]
        calc ‖((l.factorial : K)⁻¹)‖
            = ‖((l.factorial : K)⁻¹)‖ * Padic.expRadius p ^ l * (Padic.expRadius p ^ l)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ (pow_pos Padic.expRadius_pos l).ne', mul_one]
          _ ≤ 1 * (Padic.expRadius p ^ l)⁻¹ :=
              mul_le_mul_of_nonneg_right
                (Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one l) hexp_inv_nn
      have hmul1 : ‖((l.factorial : K)⁻¹)‖ * ‖(((P l).coeff k : ℤ) : K)‖ ≤
          (Padic.expRadius p ^ l)⁻¹ :=
        (mul_le_mul hfac (IsUltrametricDist.norm_intCast_le_one K _) (norm_nonneg _)
          hexp_inv_nn).trans_eq (mul_one _)
      rw [norm_mul, norm_mul]
      calc ‖((l.factorial : K)⁻¹)‖ * ‖(((P l).coeff k : ℤ) : K)‖ * ‖c l‖
          ≤ (Padic.expRadius p ^ l)⁻¹ * (p : ℝ)⁻¹ ^ l :=
            mul_le_mul hmul1 (hc l) (norm_nonneg _) hexp_inv_nn
        _ = (washingtonRadius p)⁻¹ ^ l := by
            rw [← inv_pow, ← mul_pow, mul_comm (Padic.expRadius p)⁻¹, ← mul_inv,
              ← washingtonRadius_eq_mul_expRadius]
    · simp only [norm_zero]; exact pow_nonneg hinv_nonneg l
  have hterm_le_k : ∀ k l : ℕ, ‖term k l‖ ≤ (washingtonRadius p)⁻¹ ^ k := fun k l ↦ by
    by_cases hkl : k ≤ l
    · exact (hterm_le_l k l).trans (pow_le_pow_of_le_one hinv_nonneg hinv_lt1.le hkl)
    · simp only [term, ite_eq_right_iff.mpr fun h ↦ (hkl h).elim, norm_zero]
      exact pow_nonneg hinv_nonneg k
  have hsumm_k : ∀ k : ℕ, Summable (term k) := fun k ↦
    Summable.of_norm_bounded (summable_geometric_of_lt_one hinv_nonneg hinv_lt1) (hterm_le_l k)
  let a : ℕ → ℕ → K := fun j k ↦ ∑ l ∈ Finset.range j, term k l
  let a₀ : ℕ → K := fun k ↦ ∑' l : ℕ, term k l
  have ha_le : ∀ j k : ℕ, ‖a j k‖ ≤ (washingtonRadius p)⁻¹ ^ k := fun j k ↦
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hinv_nonneg k) fun l _ ↦
      hterm_le_k k l
  have ha₀_le : ∀ k : ℕ, ‖a₀ k‖ ≤ (washingtonRadius p)⁻¹ ^ k := fun k ↦
    IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (pow_nonneg hinv_nonneg k) fun l ↦
      hterm_le_k k l
  have hW := tendsto_tsum_washingtonDisc_of_norm_lt a a₀
    (fun k ↦ (hsumm_k k).hasSum.tendsto_sum_nat)
    (fun s hs ε hε ↦ by
      have hs_lt : ‖s‖ < washingtonRadius p := (mem_washingtonDisc_iff p K s).mp hs
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (norm_nonneg _) hw_pos.le) ((div_lt_one hw_pos).mpr hs_lt)) (gt_mem_nhds hε))
      refine ⟨n₀, fun k hk j ↦ ?_⟩
      calc ‖a j k * s ^ k‖ = ‖a j k‖ * ‖s‖ ^ k := by rw [norm_mul, norm_pow]
        _ ≤ (washingtonRadius p)⁻¹ ^ k * ‖s‖ ^ k :=
            mul_le_mul_of_nonneg_right (ha_le j k) (pow_nonneg (norm_nonneg _) k)
        _ = (‖s‖ / washingtonRadius p) ^ k := by rw [div_eq_inv_mul, mul_pow, mul_comm]
        _ < ε := hn₀ k hk)
  refine ⟨PowerSeries.mk a₀, ⟨1, zero_le_one, fun k ↦ ?_⟩, fun s hs ↦ ?_⟩
  · rw [PowerSeries.coeff_mk]
    calc ‖a₀ k‖ * washingtonRadius p ^ k
        ≤ (washingtonRadius p)⁻¹ ^ k * washingtonRadius p ^ k :=
          mul_le_mul_of_nonneg_right (ha₀_le k) (pow_nonneg hw_pos.le k)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hw_pos.ne', one_pow]
  · rw [PowerSeries.ultrametricEval_def, tsum_congr fun k ↦ by rw [PowerSeries.coeff_mk]]
    have hpartial : ∀ j : ℕ, (∑' k : ℕ, a j k * s ^ k) =
        ∑ l ∈ Finset.range j, Ring.choose (-s) l * c l := fun j ↦ by
      rw [tsum_eq_sum (s := Finset.range j) (fun k hk ↦ by
        simp only [Finset.mem_range, not_lt] at hk
        dsimp only [a]
        rw [Finset.sum_eq_zero fun l hl ↦ by
          simp [term, show ¬ k ≤ l by have := Finset.mem_range.mp hl; omega], zero_mul])]
      simp_rw [a, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlj := Finset.mem_range.mp hl
      rw [← Finset.sum_subset (Finset.range_mono (by omega : l + 1 ≤ j)) (fun k _ hkl ↦ by
          simp only [Finset.mem_range, not_lt] at hkl; simp [term, show ¬ k ≤ l by omega]),
        ringChoose_neg_eq_sum_range s l, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [term, P]; split_ifs; ring
    exact tendsto_nhds_unique ((hW s hs).congr hpartial) (hsumm s hs).hasSum.tendsto_sum_nat

private lemma isBoundedPadic_and_ultrametricEval_sum {K : Type*} [NormedField K] [CompleteSpace K]
    {ι : Type*} (t : Finset ι) (r : ℝ) (hr : 0 ≤ r) (G : ι → PowerSeries K)
    (hG : ∀ i ∈ t, PowerSeries.IsBoundedPadic r (G i)) :
    PowerSeries.IsBoundedPadic r (∑ i ∈ t, G i) ∧
      ∀ s : K, ‖s‖ < r → PowerSeries.ultrametricEval (∑ i ∈ t, G i) s =
        ∑ i ∈ t, PowerSeries.ultrametricEval (G i) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨by simpa only [Finset.sum_empty] using PowerSeries.IsBoundedPadic.zero (K := K) r,
      fun s _ ↦ by simp [PowerSeries.ultrametricEval_zero]⟩
  | insert a t ha ih =>
    have ha_bd := hG a (Finset.mem_insert_self a t)
    have ih' := ih fun i hi ↦ hG i (Finset.mem_insert_of_mem hi)
    refine ⟨by rw [Finset.sum_insert ha]; exact ha_bd.add hr ih'.1, fun s hs ↦ ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      PowerSeries.ultrametricEval_add ha_bd ih'.1 hs, ih'.2 s hs]

private lemma exists_powerSeries_padicEulerLCoset {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {q_α : K} (hq_α : ‖1 - q_α‖ ≤ (p : ℝ)⁻¹) {F a : ℕ} (hpF : p ∣ F) (ha : ¬ p ∣ a)
    (pref : K) (E : ℕ → K) (hE : ∀ l : ℕ, ‖E l‖ ≤ 1)
    (hsumm : ∀ s ∈ washingtonDisc p K,
      let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
      Summable fun l : ℕ ↦ Ring.choose (-s) l * (q_α ^ (a * l) *
        (Padic.qBracket q_α (F : K) / Padic.qBracket q_α (a : K)) ^ l * E l)) :
    let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    ∃ Ga : PowerSeries K, PowerSeries.IsBoundedPadic (washingtonRadius p) Ga ∧
      ∀ s ∈ washingtonDisc p K, PowerSeries.ultrametricEval Ga s =
        pref * Padic.qPow (padicQDiamond p q_α a) (-s) *
          ∑' l : ℕ, Ring.choose (-s) l * q_α ^ (a * l) *
            (Padic.qBracket q_α (F : K) / Padic.qBracket q_α (a : K)) ^ l * E l := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hq_α_norm : ‖q_α‖ = 1 :=
    PadicInt.norm_eq_one_of_norm_sub_one_lt_one (norm_sub_one_lt_one_of_one_sub_le hp2 hq_α)
  obtain ⟨G₁, hG₁_bd, hG₁_ev⟩ := exists_powerSeries_qPow_neg hp2
    (u := padicQDiamond p q_α a)
    (by rw [norm_sub_rev]; exact norm_padicQDiamond_sub_one_le hp2 hq_α ha)
  let c : ℕ → K := fun l ↦
    q_α ^ (a * l) * (Padic.qBracket q_α (F : K) / Padic.qBracket q_α (a : K)) ^ l * E l
  have hc_bd : ∀ l : ℕ, ‖c l‖ ≤ (p : ℝ)⁻¹ ^ l := fun l ↦ by
    dsimp only [c]; rw [norm_mul, norm_mul, norm_pow, hq_α_norm, one_pow, one_mul, norm_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
      (norm_qBracket_div_le_inv hp2 hq_α hpF ha) l) (hE l)
      (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  obtain ⟨G₂, hG₂_bd, hG₂_ev⟩ := exists_powerSeries_binomial_tail hp2 c hc_bd hsumm
  refine ⟨pref • (G₁ * G₂),
    (hG₁_bd.mul (washingtonRadius_pos p).le hG₂_bd).smul (washingtonRadius_pos p).le pref,
    fun s hs ↦ ?_⟩
  have hs_lt : ‖s‖ < washingtonRadius p := (mem_washingtonDisc_iff p K s).mp hs
  rw [PowerSeries.ultrametricEval_smul pref
      (hG₁_bd.mul (washingtonRadius_pos p).le hG₂_bd) hs_lt,
    PowerSeries.ultrametricEval_mul hG₁_bd hG₂_bd hs_lt, hG₁_ev s hs, hG₂_ev s hs]
  dsimp only [c]; simp_rw [mul_assoc]

/-- Power-series analyticity of `padicEulerLFunction` on Washington's disc `washingtonDisc p K`
when `p ∣ F`. -/
theorem exists_powerSeries_padicEulerLFunction {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {f : ℕ} (χ : DirichletCharacter K f) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ ≤ (p : ℝ)⁻¹) (hw : ‖w - 1‖ < 1) {F : ℕ} (hpF : p ∣ F) :
    ∃ G : PowerSeries K,
      (∀ r : ℝ, 0 ≤ r → r < washingtonRadius p → PowerSeries.IsBoundedPadic r G) ∧
        ∀ s ∈ washingtonDisc p K,
          HasSum (fun k : ℕ ↦ PowerSeries.coeff k G * s ^ k)
            (padicEulerLFunction p hp2 χ q q_α w hq hq_α hw F s) ∧
          PowerSeries.ultrametricEval G s =
            padicEulerLFunction p hp2 χ q q_α w hq hq_α hw F s := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let S : Finset ℕ := (Finset.range F).filter (fun a ↦ ¬ p ∣ a)
  let E : ℕ → K := modifiedEulerNumber p hp2 (q ^ F) (q_α ^ F) (w ^ F)
    (norm_pow_sub_one_lt_one hq F) (norm_pow_sub_one_lt_one_of_one_sub_le_local hp2 hq_α F)
    (norm_pow_sub_one_lt_one hw F)
  have hE : ∀ l : ℕ, ‖E l‖ ≤ 1 := fun l ↦
    norm_modifiedEulerNumber_le_one hp2 (q ^ F) (q_α ^ F) (w ^ F) _ _ _ l
  have hterm : ∀ a ∈ S, ∃ Ga : PowerSeries K,
      PowerSeries.IsBoundedPadic (washingtonRadius p) Ga ∧
        ∀ s ∈ washingtonDisc p K, PowerSeries.ultrametricEval Ga s =
          (χ a * (-1 : K) ^ a * w ^ a) * Padic.qPow (padicQDiamond p q_α a) (-s) *
            ∑' l : ℕ, Ring.choose (-s) l * q_α ^ (a * l) *
              (Padic.qBracket q_α (F : K) / Padic.qBracket q_α (a : K)) ^ l * E l :=
    fun a haS ↦ exists_powerSeries_padicEulerLCoset hp2 hq_α hpF (Finset.mem_filter.mp haS).2
      (χ a * (-1 : K) ^ a * w ^ a) E hE fun s hs ↦ by
        simpa only [mul_assoc] using summable_padicEulerLFunction_term hp2 hq hq_α hw hpF
          (Finset.mem_filter.mp haS).2 hs
  choose G_of hG_bd hG_ev using fun a (ha : a ∈ S) ↦ hterm a ha
  let G : PowerSeries K := ∑ a ∈ S.attach, G_of a.1 a.2
  obtain ⟨hG_bd_full, hG_ev_full⟩ := isBoundedPadic_and_ultrametricEval_sum S.attach
    (washingtonRadius p) (washingtonRadius_pos p).le (fun a ↦ G_of a.1 a.2) fun a _ ↦ hG_bd a.1 a.2
  refine ⟨G, fun r hr0 hr_lt ↦ hG_bd_full.of_le hr0 hr_lt.le, fun s hs ↦ ?_⟩
  have hs_lt : ‖s‖ < washingtonRadius p := (mem_washingtonDisc_iff p K s).mp hs
  have hev : PowerSeries.ultrametricEval G s =
      padicEulerLFunction p hp2 χ q q_α w hq hq_α hw F s := by
    rw [hG_ev_full s hs_lt, padicEulerLFunction_def]
    dsimp only [S]; rw [← Finset.sum_attach S]
    exact Finset.sum_congr rfl fun a _ ↦ hG_ev a.1 a.2 s hs
  exact ⟨hev ▸ hG_bd_full.hasSum hs_lt, hev⟩

/-- Power-series analyticity of `padicEulerLFunctionNormalized` on `washingtonDisc p K` when
`p ∣ F`. -/
theorem exists_powerSeries_padicEulerLFunctionNormalized {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {f : ℕ} (χ : DirichletCharacter K f) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ ≤ (p : ℝ)⁻¹) (hw : ‖w - 1‖ < 1) {F : ℕ} (hpF : p ∣ F) :
    ∃ G : PowerSeries K,
      (∀ r : ℝ, 0 ≤ r → r < washingtonRadius p → PowerSeries.IsBoundedPadic r G) ∧
        ∀ s ∈ washingtonDisc p K,
          HasSum (fun k : ℕ ↦ PowerSeries.coeff k G * s ^ k)
            (padicEulerLFunctionNormalized p hp2 χ q q_α w hq hq_α hw F s) ∧
          PowerSeries.ultrametricEval G s =
            padicEulerLFunctionNormalized p hp2 χ q q_α w hq hq_α hw F s := by
  obtain ⟨G₀, hG₀_bd, hG₀_ev⟩ := exists_powerSeries_padicEulerLFunction hp2 χ q q_α w hq hq_α hw hpF
  let c : K := (QAnalogue.qInt (-q) F)⁻¹
  refine ⟨c • G₀, fun r hr0 hr_lt ↦ (hG₀_bd r hr0 hr_lt).smul hr0 c, fun s hs ↦ ?_⟩
  obtain ⟨_, hev⟩ := hG₀_ev s hs
  have hs_lt : ‖s‖ < washingtonRadius p := (mem_washingtonDisc_iff p K s).mp hs
  have hr_nonneg : 0 ≤ (‖s‖ + washingtonRadius p) / 2 :=
    div_nonneg (add_nonneg (norm_nonneg _) (washingtonRadius_pos p).le) zero_le_two
  have hr_lt : ‖s‖ < (‖s‖ + washingtonRadius p) / 2 := by linarith
  have hr_bd := hG₀_bd ((‖s‖ + washingtonRadius p) / 2) hr_nonneg (by linarith)
  have hev' : PowerSeries.ultrametricEval (c • G₀) s =
      padicEulerLFunctionNormalized p hp2 χ q q_α w hq hq_α hw F s := by
    rw [PowerSeries.ultrametricEval_smul c hr_bd hr_lt, hev, padicEulerLFunctionNormalized_def]
  exact ⟨hev' ▸ ((hr_bd.smul hr_nonneg c).hasSum hr_lt), hev'⟩

/-- Continuity of `padicEulerLFunction` on Washington's disc `washingtonDisc p K` for `p ∣ F`. -/
theorem continuousOn_padicEulerLFunction {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {f : ℕ}
    (χ : DirichletCharacter K f) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ ≤ (p : ℝ)⁻¹) (hw : ‖w - 1‖ < 1) {F : ℕ} (hpF : p ∣ F) :
    ContinuousOn (padicEulerLFunction p hp2 χ q q_α w hq hq_α hw F) (washingtonDisc p K) := by
  obtain ⟨G, hG_bd, hG_ev⟩ :=
    exists_powerSeries_padicEulerLFunction hp2 χ q q_α w hq hq_α hw hpF
  intro s₀ hs₀
  have hs₀_lt : ‖s₀‖ < washingtonRadius p := (mem_washingtonDisc_iff p K s₀).mp hs₀
  set r : ℝ := (‖s₀‖ + washingtonRadius p) / 2
  set r' : ℝ := (r + washingtonRadius p) / 2
  have hs0_nn : 0 ≤ ‖s₀‖ := norm_nonneg s₀
  have hw_pos : 0 < washingtonRadius p := washingtonRadius_pos p
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hrr' : r < r' := by dsimp only [r, r']; linarith
  have hr'_lt : r' < washingtonRadius p := by dsimp only [r, r']; linarith
  have hr'_pos : 0 < r' := hr_pos.trans hrr'
  obtain ⟨C, _, hC⟩ := hG_bd r' hr'_pos.le hr'_lt
  have hsumm_u : Summable (fun k : ℕ ↦ C * (r / r') ^ k) :=
    (summable_geometric_of_lt_one (div_nonneg hr_pos.le hr'_pos.le)
      ((div_lt_one hr'_pos).mpr hrr')).mul_left C
  have hcont_ball : ContinuousOn (PowerSeries.ultrametricEval G) (Metric.ball (0 : K) r) := by
    rw [show PowerSeries.ultrametricEval G = fun s : K ↦ ∑' k : ℕ, PowerSeries.coeff k G * s ^ k
        from funext fun s ↦ PowerSeries.ultrametricEval_def G s]
    refine continuousOn_tsum (fun k ↦ (continuous_const.mul (continuous_pow k)).continuousOn)
      hsumm_u fun k s hs ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hs
    have hrr_eq : r = r' * (r / r') := (mul_div_cancel₀ r hr'_pos.ne').symm
    calc ‖PowerSeries.coeff k G * s ^ k‖ = ‖PowerSeries.coeff k G‖ * ‖s‖ ^ k := by
          rw [norm_mul, norm_pow]
      _ ≤ ‖PowerSeries.coeff k G‖ * r ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs.le k) (norm_nonneg _)
      _ = (‖PowerSeries.coeff k G‖ * r' ^ k) * (r / r') ^ k := by
          conv_lhs => rw [hrr_eq, mul_pow, ← mul_assoc]
      _ ≤ C * (r / r') ^ k :=
          mul_le_mul_of_nonneg_right (hC k) (pow_nonneg (div_nonneg hr_pos.le hr'_pos.le) k)
  have hcontAt : ContinuousAt (PowerSeries.ultrametricEval G) s₀ :=
    hcont_ball.continuousAt (Metric.isOpen_ball.mem_nhds
      (by rw [Metric.mem_ball, dist_zero_right]; dsimp only [r]; linarith))
  exact hcontAt.continuousWithinAt.congr_of_eventuallyEq
    (Eventually.mono self_mem_nhdsWithin fun s hs ↦ (hG_ev s hs).2.symm) (hG_ev s₀ hs₀).2.symm

/-- Continuity of `padicEulerLFunctionNormalized` on `washingtonDisc p K` for `p ∣ F`. -/
theorem continuousOn_padicEulerLFunctionNormalized {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {f : ℕ} (χ : DirichletCharacter K f) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ ≤ (p : ℝ)⁻¹) (hw : ‖w - 1‖ < 1) {F : ℕ} (hpF : p ∣ F) :
    ContinuousOn (padicEulerLFunctionNormalized p hp2 χ q q_α w hq hq_α hw F)
      (washingtonDisc p K) := by
  rw [show padicEulerLFunctionNormalized p hp2 χ q q_α w hq hq_α hw F =
      fun s ↦ (QAnalogue.qInt (-q) F)⁻¹ * padicEulerLFunction p hp2 χ q q_α w hq hq_α hw F s from
      funext fun s ↦ padicEulerLFunctionNormalized_def p hp2 χ q q_α w hq hq_α hw F s]
  exact continuousOn_const.mul (continuousOn_padicEulerLFunction hp2 χ q q_α w hq hq_α hw hpF)

end Analyticity

end Papers.arxiv_1201_5490

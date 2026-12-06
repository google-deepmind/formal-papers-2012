/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, "A note on
   the Frobenius-Euler numbers and polynomials associated with Bernstein polynomials",
   arXiv:1205.6590v1, https://arxiv.org/abs/1205.6590. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.FrobeniusEuler
public import PaperLib.NumberTheory.Padics.FermionicDistribution

/-!
# Fermionic $p$-adic Moments of $u^\eta$ and Frobenius--Euler Polynomial Identities

This module formalizes Sections 1 and 2 of Serkan Araci and Mehmet Acikgoz, *"A note on the
Frobenius-Euler numbers and polynomials associated with Bernstein polynomials"*
(`arXiv:1205.6590v1`, *Adv. Stud. Contemp. Math.* 22 (2012), no. 3) over an odd prime $p \ne 2$, a
complete ultrametric normed field extension $K / \mathbb{Q}_p$ (such as $\mathbb{Q}_p$ or
$\mathbb{C}_p$), and a parameter $u \in K$ with $\lVert u - 1 \rVert < 1$:

* **Section 1**: umbral recurrence `(H(u) + 1)^n - u H_n(u) = \delta_{n,0}(1 - u)` (`Lemma 1`,
  `Eq. (1.6)`) and generating-function characterization via `Bernoulli.frobeniusEulerPolyEGF`.
* **Section 2**: twisted monomial moments $\int_{\mathbb{Z}_p} u^\eta \eta^n\, d\mu_{-1}(\eta) =
  \frac{2}{u + 1} H_n(-u^{-1})$ (`Eq. (2.1)`) and formal exponential generating series, shifted
  moments $\int_{\mathbb{Z}_p} u^\eta (x + \eta)^n\, d\mu_{-1}(\eta) = \frac{2}{u + 1}
  H_n(-u^{-1}, x)$ (`Theorem 1`, `Eq. (2.2)`), binomial expansion `Eq. (2.3)`, reflection symmetry
  $H_n(-u^{-1}, 1 - x) = (-1)^n H_n(-u, x)$, two-step identities `Eq. (2.4)` and
  $H_n(-u, 2) = 1 + u + u^2 H_n(-u)$, and reflected moments
  $\int_{\mathbb{Z}_p} u^\eta (1 - \eta)^n\, d\mu_{-1}(\eta) = \frac{2}{u + 1} H_n(-u, 2) =
  2 + \frac{2 u^2}{u + 1} H_n(-u)$ (`Theorem 2` / `Eq. (2.6)`, `Eq. (2.7)`, `Corollary 1`).

## Main declarations

* `Papers.arxiv_1205_6590.padicEmbedding`, `Papers.arxiv_1205_6590.padicQPowMonomial`,
  `Papers.arxiv_1205_6590.padicQPowShiftPow`, `Papers.arxiv_1205_6590.padicQPowOneSubPow`:
  continuous integrands on $\mathbb{Z}_p$
* `Papers.arxiv_1205_6590.lemma_one_umbral_recurrence`: Lemma 1 (`Eq. (1.6)`)
* `Papers.arxiv_1205_6590.fermionicIntegral_padicQPow_mul_pow`,
  `Papers.arxiv_1205_6590.exp_sub_C_mul_momentEGF_eq`: `Eq. (2.1)` and its formal EGF
* `Papers.arxiv_1205_6590.theorem_one_fermionicIntegral_padicQPow_add_pow`,
  `Papers.arxiv_1205_6590.eq_twenty_four_frobeniusEuler_inv_neg`: Theorem 1 (`Eq. (2.2)`) and
  `Eq. (2.3)`
* `Papers.arxiv_1205_6590.frobeniusEuler_inv_neg_one_sub`,
  `Papers.arxiv_1205_6590.eq_six_frobeniusEuler_inv_neg_two`,
  `Papers.arxiv_1205_6590.frobeniusEuler_neg_two`: reflection symmetry and two-step formulas
* `Papers.arxiv_1205_6590.eq_thirteen_fermionicIntegral_padicQPow_one_sub_pow`,
  `Papers.arxiv_1205_6590.theorem_two_fermionicIntegral_padicQPow_one_sub_pow`,
  `Papers.arxiv_1205_6590.eq_eight_corollary_one_fermionicIntegral_padicQPow_one_sub_pow`:
  repaired `Eq. (2.5)`, Theorem 2 (`Eq. (2.6)`), `Eq. (2.7)`, and Corollary 1
* `Papers.arxiv_1205_6590.add_one_ne_zero_of_norm_sub_one_lt_one`,
  `Papers.arxiv_1205_6590.norm_four_sub_one_padic_three`,
  `Papers.arxiv_1205_6590.witness_theorem_one_padic_three`,
  `Papers.arxiv_1205_6590.counterexample_reflection_symmetry_line_316`,
  `Papers.arxiv_1205_6590.counterexample_theorem_two_eq_15`,
  `Papers.arxiv_1205_6590.counterexample_eq_eight_corollary_one`: $3$-adic witnesses and
  counterexamples on $\mathbb{Q}_3$

## Source correspondence

* `main.tex` (`arXiv:1205.6590v1`, compiled with `\numberwithin{equation}{section}`):
  - **Lemma 1** (`Eq. (1.6)`, `main.tex:234-251`, label: `equation 21`):
    `lemma_one_umbral_recurrence`
  - `Eq. (2.1)` (`main.tex:261-269`, label: `equation 22`):
    `fermionicIntegral_padicQPow_mul_pow`, `exp_sub_C_mul_momentEGF_eq`
  - **Theorem 1** (`Eq. (2.2)`, `main.tex:274-284`, label: `equation 23`):
    `theorem_one_fermionicIntegral_padicQPow_add_pow`
  - `Eq. (2.3)` (`main.tex:304-308`, label: `equation 24`):
    `eq_twenty_four_frobeniusEuler_inv_neg`
  - Reflection symmetry (`main.tex:316-318`): `frobeniusEuler_inv_neg_one_sub`,
    `counterexample_reflection_symmetry_line_316`
  - `Eq. (2.4)` (`main.tex:325-328`, label: `equation 6`): `eq_six_frobeniusEuler_inv_neg_two`,
    `frobeniusEuler_neg_two`
  - `Eq. (2.5)` (`main.tex:331-348`, label: `equation 13`) & **Theorem 2** (`Eq. (2.6)`,
    `main.tex:352-364`, label: `equation 15`):
    `eq_thirteen_fermionicIntegral_padicQPow_one_sub_pow`,
    `theorem_two_fermionicIntegral_padicQPow_one_sub_pow`, `counterexample_theorem_two_eq_15`
  - `Eq. (2.7)` (`main.tex:372-381`, label: `equation 8`) & **Corollary 1** (`main.tex:385-401`):
    `eq_eight_corollary_one_fermionicIntegral_padicQPow_one_sub_pow`,
    `counterexample_eq_eight_corollary_one`

## Formalization notes

See `README.md` (`## Formalization Notes`) for full details and counterexamples:
1. Line 316 states $H_n(-u^{-1}, 1 - x) = (-1)^n H_n(-u^{-1}, x)$ without inverting the parameter
   $-u^{-1} \mapsto -u$; the true identity is $H_n(-u^{-1}, 1 - x) = (-1)^n H_n(-u, x)$
   (`counterexample_reflection_symmetry_line_316`).
2. `Eq. (2.5)` and Theorem 2 (`Eq. (2.6)`, `main.tex:346-364`) consequently evaluate the integral as
   $\frac{2}{u + 1} H_n(-u^{-1}, 2)$ instead of $\frac{2}{u + 1} H_n(-u, 2)$
   (`counterexample_theorem_two_eq_15`).
3. `Eq. (2.7)` and Corollary 1 (`main.tex:378-400`) inherit the un-inverted parameter $-u^{-1}$
   and factor $u^{-2}$ from `Eq. (2.4)` (with an additional denominator typo $u^3 + u$ vs.
   $u^3 + u^2$) instead of $2 + \frac{2 u^2}{u + 1} H_n(-u)$
   (`counterexample_eq_eight_corollary_one`).
-/

public section

namespace Papers.arxiv_1205_6590

open Bernoulli Finset PadicInt Polynomial

/-! ### 1. Continuous integrands and unit-ball parameter properties -/

section Integrands

/-- Canonical continuous embedding of $\mathbb{Z}_p$ into a normed $\mathbb{Q}_p$-algebra $K$. -/
@[expose] noncomputable def padicEmbedding (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] : C(ℤ_[p], K) :=
  ⟨fun η ↦ TauCeti.padicIntAlgebraMap p K η, TauCeti.continuous_padicIntAlgebraMap⟩

@[simp] theorem padicEmbedding_apply {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (η : ℤ_[p]) :
    padicEmbedding p K η = TauCeti.padicIntAlgebraMap p K η := rfl

/-- Continuous integrand $\eta \mapsto u^\eta \eta^n$ on $\mathbb{Z}_p$ for
$\lVert u - 1 \rVert < 1$. -/
@[expose] noncomputable def padicQPowMonomial (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (u : K) (hu : ‖u - 1‖ < 1) (n : ℕ) :
    C(ℤ_[p], K) :=
  padicQPow p u hu * (padicEmbedding p K) ^ n

@[simp] theorem padicQPowMonomial_apply {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (u : K) (hu : ‖u - 1‖ < 1) (n : ℕ) (η : ℤ_[p]) :
    padicQPowMonomial p u hu n η =
      padicQPow p u hu η * (TauCeti.padicIntAlgebraMap p K η) ^ n := rfl

/-- Continuous integrand $\eta \mapsto u^\eta (x + \eta)^n$ on $\mathbb{Z}_p$. -/
@[expose] noncomputable def padicQPowShiftPow (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (u : K) (hu : ‖u - 1‖ < 1) (x : K) (n : ℕ) :
    C(ℤ_[p], K) :=
  padicQPow p u hu * (ContinuousMap.const ℤ_[p] x + padicEmbedding p K) ^ n

@[simp] theorem padicQPowShiftPow_apply {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (u : K) (hu : ‖u - 1‖ < 1) (x : K) (n : ℕ)
    (η : ℤ_[p]) :
    padicQPowShiftPow p u hu x n η =
      padicQPow p u hu η * (x + TauCeti.padicIntAlgebraMap p K η) ^ n := rfl

/-- Continuous integrand $\eta \mapsto u^\eta (1 - \eta)^n$ on $\mathbb{Z}_p$. -/
@[expose] noncomputable def padicQPowOneSubPow (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (u : K) (hu : ‖u - 1‖ < 1) (n : ℕ) :
    C(ℤ_[p], K) :=
  padicQPow p u hu * (1 - padicEmbedding p K) ^ n

@[simp] theorem padicQPowOneSubPow_apply {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (u : K) (hu : ‖u - 1‖ < 1) (n : ℕ) (η : ℤ_[p]) :
    padicQPowOneSubPow p u hu n η =
      padicQPow p u hu η * (1 - TauCeti.padicIntAlgebraMap p K η) ^ n := rfl

end Integrands

section ParameterHelpers

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K]

theorem add_one_ne_zero_of_norm_sub_one_lt_one (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1) :
    u + 1 ≠ 0 := by
  simpa only [add_comm, zpow_one] using one_add_zpow_ne_zero hp2 hu 1

theorem neg_inv_ne_one_of_norm_sub_one_lt_one (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1) :
    -u⁻¹ ≠ 1 := by
  have hu0 : u ≠ 0 := ne_zero_of_norm_sub_one_lt_one hu
  have hu1 : u + 1 ≠ 0 := add_one_ne_zero_of_norm_sub_one_lt_one hp2 hu
  intro h
  apply hu1
  have hmul : u * (-u⁻¹) = u * 1 := congrArg (u * ·) h
  rw [mul_neg, mul_inv_cancel₀ hu0, mul_one] at hmul
  linear_combination -hmul

theorem neg_ne_one_of_norm_sub_one_lt_one (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1) :
    -u ≠ 1 := by
  have hu1 : u + 1 ≠ 0 := add_one_ne_zero_of_norm_sub_one_lt_one hp2 hu
  intro h
  apply hu1
  linear_combination -h

theorem neg_inv_ne_zero_of_norm_sub_one_lt_one {u : K} (hu : ‖u - 1‖ < 1) :
    -u⁻¹ ≠ 0 :=
  neg_ne_zero.mpr (inv_ne_zero (ne_zero_of_norm_sub_one_lt_one hu))

theorem neg_ne_zero_of_norm_sub_one_lt_one {u : K} (hu : ‖u - 1‖ < 1) :
    -u ≠ 0 :=
  neg_ne_zero.mpr (ne_zero_of_norm_sub_one_lt_one hu)

end ParameterHelpers

/-! ### 2. Lemma 1, twisted moments (Eq. (2.1)), Theorem 1 (Eq. (2.2)), and Eq. (2.3) -/

section MomentsAndTheoremOne

/-- **Lemma 1** (`Eq. (1.6)`, `main.tex:234-251`, label: `equation 21`): umbral recurrence
$\sum_{k=0}^n \binom{n}{k} H_k(u) - u H_n(u) = \delta_{n,0}(1 - u)$ for $u \ne 1$. -/
theorem lemma_one_umbral_recurrence {K : Type*} [Field K] {u : K} (hu : u ≠ 1) (n : ℕ) :
    (∑ k ∈ range (n + 1), (n.choose k : K) * frobeniusEulerNumber u k) -
        u * frobeniusEulerNumber u n =
      if n = 0 then 1 - u else 0 :=
  sum_choose_frobeniusEulerNumber_sub_mul hu n

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **Eq. (2.1)** (`main.tex:261-269`, label: `equation 22`): for an odd prime $p \ne 2$ and
$\lVert u - 1 \rVert < 1$,
$\int_{\mathbb{Z}_p} u^\eta \eta^n\, d\mu_{-1}(\eta) = \frac{2}{u + 1} H_n(-u^{-1})$. -/
theorem fermionicIntegral_padicQPow_mul_pow (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1) (n : ℕ) :
    fermionicIntegral p hp2 (K := K) (padicQPowMonomial p u hu n) =
      (2 / (u + 1)) * frobeniusEulerNumber (-u⁻¹) n := by
  have hu0 : u ≠ 0 := ne_zero_of_norm_sub_one_lt_one hu
  have hu1 : u + 1 ≠ 0 := add_one_ne_zero_of_norm_sub_one_lt_one hp2 hu
  have hinv1 : -u⁻¹ ≠ 1 := neg_inv_ne_one_of_norm_sub_one_lt_one hp2 hu
  set M : ℕ → K := fun m ↦ fermionicIntegral p hp2 (K := K) (padicQPowMonomial p u hu m)
  have hrec : ∀ m : ℕ,
      u * ∑ k ∈ range (m + 1), (m.choose k : K) * M k + M m =
        if m = 0 then 2 else 0 := by
    intro m
    have hshift := fermionicIntegral_shift_add hp2 (K := K) (padicQPowMonomial p u hu m)
    have hdecomp :
        (padicQPowMonomial p u hu m).comp ⟨fun η : ℤ_[p] ↦ η + 1, by fun_prop⟩ =
          ∑ k ∈ range (m + 1), (u * (m.choose k : K)) • padicQPowMonomial p u hu k := by
      ext η
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, padicQPowMonomial_apply,
        ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, padicQPow_add,
        padicQPow_one_right, map_add, map_one, add_pow, one_pow, mul_one, Finset.mul_sum]
      refine sum_congr rfl fun k _ ↦ by ring
    rw [hdecomp, map_sum] at hshift
    simp only [map_smul, smul_eq_mul] at hshift
    have hsum_eq :
        ∑ x ∈ range (m + 1), u * (m.choose x : K) * M x =
          u * ∑ k ∈ range (m + 1), (m.choose k : K) * M k := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun k _ ↦ by ring
    have hzero : (2 : K) * padicQPowMonomial p u hu m 0 = if m = 0 then 2 else 0 := by
      cases m with
      | zero => simp [padicQPowMonomial_apply]
      | succ r => simp [padicQPowMonomial_apply]
    rw [hsum_eq, hzero] at hshift
    exact hshift
  have h2 : (2 : K) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
  have hg : ∀ m : ℕ, m ≤ n →
      (∑ k ∈ range (m + 1), (m.choose k : K) * (((u + 1) / 2) * M k)) -
          (-u⁻¹) * (((u + 1) / 2) * M m) =
        if m = 0 then 1 - (-u⁻¹) else 0 := by
    intro m _
    have hm := hrec m
    have hlin :
        (∑ k ∈ range (m + 1), (m.choose k : K) * (((u + 1) / 2) * M k)) -
            (-u⁻¹) * (((u + 1) / 2) * M m) =
          ((u + 1) / (2 * u)) * (u * ∑ k ∈ range (m + 1), (m.choose k : K) * M k + M m) := by
      have hsum :
          ∑ k ∈ range (m + 1), (m.choose k : K) * (((u + 1) / 2) * M k) =
            ((u + 1) / 2) * ∑ k ∈ range (m + 1), (m.choose k : K) * M k := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun k _ ↦ by ring
      rw [hsum]
      field_simp [hu0, h2]
      ring
    rw [hlin, hm]
    cases m with
    | zero =>
      simp only [↓reduceIte]
      field_simp [hu0, h2]
      ring
    | succ r =>
      simp
  have heq := eq_frobeniusEulerNumber_of_umbral hinv1 (g := fun m ↦ ((u + 1) / 2) * M m) hg
  calc M n = (2 / (u + 1)) * (((u + 1) / 2) * M n) := by field_simp [hu1, h2]
    _ = (2 / (u + 1)) * frobeniusEulerNumber (-u⁻¹) n := by rw [heq]

/-- Formal exponential generating series of the twisted moments
$\mathcal{M}(u, X) = \sum_{n=0}^\infty \left(\int_{\mathbb{Z}_p} u^\eta \eta^n\,
d\mu_{-1}(\eta)\right) \frac{X^n}{n!} \in K\llbracket X \rrbracket$. -/
noncomputable def twistedMomentEGF (hp2 : p ≠ 2) [Algebra ℚ K] (u : K)
    (hu : ‖u - 1‖ < 1) : PowerSeries K :=
  PowerSeries.mk fun n ↦
    (n.factorial : ℚ)⁻¹ • fermionicIntegral p hp2 (K := K) (padicQPowMonomial p u hu n)

/-- Generating-function form of **Eq. (2.1)**:
$\mathcal{M}(u, X) = C\bigl(\frac{2}{u + 1}\bigr) \mathcal{H}(-u^{-1}, 0, X)$ and
$(\exp(X) - C(-u^{-1}))\,\mathcal{M}(u, X) = C\bigl(\frac{2(1 + u^{-1})}{u + 1}\bigr)$. -/
theorem exp_sub_C_mul_momentEGF_eq (hp2 : p ≠ 2) [Algebra ℚ K] {u : K} (hu : ‖u - 1‖ < 1) :
    twistedMomentEGF hp2 u hu =
        PowerSeries.C (2 / (u + 1)) * frobeniusEulerPolyEGF (-u⁻¹) 0 ∧
      (PowerSeries.exp K - PowerSeries.C (-u⁻¹)) * twistedMomentEGF hp2 u hu =
        PowerSeries.C ((2 * (1 + u⁻¹)) / (u + 1)) := by
  have h1 : twistedMomentEGF hp2 u hu =
      PowerSeries.C (2 / (u + 1)) * frobeniusEulerPolyEGF (-u⁻¹) 0 := by
    ext n
    rw [twistedMomentEGF, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      coeff_frobeniusEulerPolyEGF, frobeniusEulerPoly_eval_zero,
      fermionicIntegral_padicQPow_mul_pow hp2 hu n, Algebra.smul_def, Algebra.smul_def]
    ring
  refine ⟨h1, ?_⟩
  have hrescale0 : PowerSeries.rescale (0 : K) (PowerSeries.exp K) = 1 := by
    ext m
    cases m <;> simp
  rw [h1, ← mul_assoc, mul_comm (PowerSeries.exp K - PowerSeries.C (-u⁻¹)) _, mul_assoc,
    exp_sub_C_mul_frobeniusEulerPolyEGF (neg_inv_ne_one_of_norm_sub_one_lt_one hp2 hu),
    hrescale0, mul_one, ← map_mul]
  congr 1
  ring

/-- **Theorem 1** (`Eq. (2.2)`, `main.tex:274-284`, label: `equation 23`): for an odd prime
$p \ne 2$, $\lVert u - 1 \rVert < 1$, $x \in K$, and $n \in \mathbb{N}$,
$\int_{\mathbb{Z}_p} u^\eta (x + \eta)^n\, d\mu_{-1}(\eta) = \frac{2}{u + 1} H_n(-u^{-1}, x)$. -/
theorem theorem_one_fermionicIntegral_padicQPow_add_pow (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1)
    (x : K) (n : ℕ) :
    fermionicIntegral p hp2 (K := K) (padicQPowShiftPow p u hu x n) =
      (2 / (u + 1)) * (frobeniusEulerPoly (-u⁻¹) n).eval x := by
  have hexp : padicQPowShiftPow p u hu x n =
      ∑ k ∈ range (n + 1), ((n.choose k : K) * x ^ (n - k)) • padicQPowMonomial p u hu k := by
    ext η
    simp only [padicQPowShiftPow_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, padicQPowMonomial_apply, add_comm x _, add_pow, Finset.mul_sum]
    refine sum_congr rfl fun k _ ↦ by ring
  rw [hexp, map_sum]
  simp only [map_smul, smul_eq_mul, fermionicIntegral_padicQPow_mul_pow hp2 hu,
    eval_frobeniusEulerPoly, Finset.mul_sum]
  refine sum_congr rfl fun k _ ↦ by ring

/-- **Eq. (2.3)** (`main.tex:304-308`, label: `equation 24`):
$H_n(-u^{-1}, x) = \sum_{k=0}^n \binom{n}{k} x^{n-k} H_k(-u^{-1})$. -/
theorem eq_twenty_four_frobeniusEuler_inv_neg {L : Type*} [Field L] (u x : L) (n : ℕ) :
    (frobeniusEulerPoly (-u⁻¹) n).eval x =
      ∑ k ∈ range (n + 1), (n.choose k : L) * x ^ (n - k) * frobeniusEulerNumber (-u⁻¹) k := by
  rw [eval_frobeniusEulerPoly]
  refine sum_congr rfl fun k _ ↦ by ring

end MomentsAndTheoremOne

/-! ### 3. Reflection symmetry, Eq. (2.4), repaired Theorem 2, Eq. (2.7), and Corollary 1 -/

section ReflectedMoments

/-- Repaired reflection symmetry (`main.tex:316-318`): for $u \notin \{0, -1\}$,
$H_n(-u^{-1}, 1 - x) = (-1)^n H_n(-u, x)$. -/
theorem frobeniusEuler_inv_neg_one_sub {L : Type*} [Field L] {u : L} (hu0 : u ≠ 0) (hu1 : u ≠ -1)
    (n : ℕ) (x : L) :
    (frobeniusEulerPoly (-u⁻¹) n).eval (1 - x) =
      (-1) ^ n * (frobeniusEulerPoly (-u) n).eval x := by
  have hinv0 : -u⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hu0)
  have hinv1 : -u⁻¹ ≠ 1 := by
    intro h
    apply hu1
    have hmul : u * (-u⁻¹) = u * 1 := congrArg (u * ·) h
    rw [mul_neg, mul_inv_cancel₀ hu0, mul_one] at hmul
    linear_combination -hmul
  rw [eval_frobeniusEulerPoly_one_sub hinv0 hinv1 n x, inv_neg, inv_inv]

/-- **Eq. (2.4)** (`main.tex:325-328`, label: `equation 6`): for $u \notin \{0, -1\}$ and $n \ge 1$,
$u^2 H_n(-u^{-1}, 2) = u^2 + u + H_n(-u^{-1})$. -/
theorem eq_six_frobeniusEuler_inv_neg_two {L : Type*} [Field L] {u : L} (hu0 : u ≠ 0)
    (hu1 : u ≠ -1) {n : ℕ} (hn : 1 ≤ n) :
    u ^ 2 * (frobeniusEulerPoly (-u⁻¹) n).eval 2 =
      u ^ 2 + u + frobeniusEulerNumber (-u⁻¹) n := by
  have hinv1 : -u⁻¹ ≠ 1 := by
    intro h
    apply hu1
    have hmul : u * (-u⁻¹) = u * 1 := congrArg (u * ·) h
    rw [mul_neg, mul_inv_cancel₀ hu0, mul_one] at hmul
    linear_combination -hmul
  rw [eval_frobeniusEulerPoly_two hinv1 hn]
  field_simp [hu0]
  ring

/-- Counterpart of **Eq. (2.4)** at parameter $-u$: for $u \ne -1$ and $n \ge 1$,
$H_n(-u, 2) = 1 + u + u^2 H_n(-u)$. -/
theorem frobeniusEuler_neg_two {L : Type*} [Field L] {u : L} (hu1 : u ≠ -1) {n : ℕ} (hn : 1 ≤ n) :
    (frobeniusEulerPoly (-u) n).eval 2 = 1 + u + u ^ 2 * frobeniusEulerNumber (-u) n := by
  have hneg1 : -u ≠ 1 := fun h ↦ hu1 (by linear_combination -h)
  rw [eval_frobeniusEulerPoly_two hneg1 hn]
  ring

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **Eq. (2.5)** (`main.tex:331-348`, label: `equation 13`, repaired):
$\int_{\mathbb{Z}_p} u^\eta (1 - \eta)^n\, d\mu_{-1}(\eta) =
\frac{2}{u + 1} (-1)^n H_n(-u^{-1}, -1) = \frac{2}{u + 1} H_n(-u, 2)$. -/
theorem eq_thirteen_fermionicIntegral_padicQPow_one_sub_pow (hp2 : p ≠ 2) {u : K}
    (hu : ‖u - 1‖ < 1) (n : ℕ) :
    fermionicIntegral p hp2 (K := K) (padicQPowOneSubPow p u hu n) =
        (2 / (u + 1)) * ((-1) ^ n * (frobeniusEulerPoly (-u⁻¹) n).eval (-1)) ∧
      (2 / (u + 1)) * ((-1) ^ n * (frobeniusEulerPoly (-u⁻¹) n).eval (-1)) =
        (2 / (u + 1)) * (frobeniusEulerPoly (-u) n).eval 2 := by
  have h1 : padicQPowOneSubPow p u hu n = ((-1 : K) ^ n) • padicQPowShiftPow p u hu (-1) n := by
    ext η
    simp only [padicQPowOneSubPow_apply, ContinuousMap.smul_apply, smul_eq_mul,
      padicQPowShiftPow_apply]
    have hsub : 1 - TauCeti.padicIntAlgebraMap p K η =
        (-1 : K) * (-1 + TauCeti.padicIntAlgebraMap p K η) := by ring
    rw [hsub, mul_pow]
    ring
  have hstep1 : fermionicIntegral p hp2 (K := K) (padicQPowOneSubPow p u hu n) =
      (2 / (u + 1)) * ((-1) ^ n * (frobeniusEulerPoly (-u⁻¹) n).eval (-1)) := by
    rw [h1, map_smul, smul_eq_mul, theorem_one_fermionicIntegral_padicQPow_add_pow hp2 hu (-1) n]
    ring
  refine ⟨hstep1, ?_⟩
  have hu0 : u ≠ 0 := ne_zero_of_norm_sub_one_lt_one hu
  have hu1 : u ≠ -1 := fun h ↦
    add_one_ne_zero_of_norm_sub_one_lt_one hp2 hu (by linear_combination h)
  have href := frobeniusEuler_inv_neg_one_sub hu0 hu1 n (2 : K)
  rw [show (1 - (2 : K)) = -1 by norm_num] at href
  rw [href]
  have hnegone : (-1 : K) ^ n * ((-1 : K) ^ n * (frobeniusEulerPoly (-u) n).eval 2) =
      (frobeniusEulerPoly (-u) n).eval 2 := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  rw [hnegone]

/-- **Theorem 2** (`Eq. (2.6)`, `main.tex:352-364`, label: `equation 15`, repaired): for an odd
prime $p \ne 2$, $\lVert u - 1 \rVert < 1$, and $n \in \mathbb{N}$,
$\int_{\mathbb{Z}_p} u^\eta (1 - \eta)^n\, d\mu_{-1}(\eta) = \frac{2}{u + 1} H_n(-u, 2)$. -/
theorem theorem_two_fermionicIntegral_padicQPow_one_sub_pow (hp2 : p ≠ 2) {u : K}
    (hu : ‖u - 1‖ < 1) (n : ℕ) :
    fermionicIntegral p hp2 (K := K) (padicQPowOneSubPow p u hu n) =
      (2 / (u + 1)) * (frobeniusEulerPoly (-u) n).eval 2 :=
  (eq_thirteen_fermionicIntegral_padicQPow_one_sub_pow hp2 hu n).1.trans
    (eq_thirteen_fermionicIntegral_padicQPow_one_sub_pow hp2 hu n).2

/-- **Eq. (2.7)** (`main.tex:372-381`, label: `equation 8`) and **Corollary 1**
(`main.tex:385-401`, repaired): for an odd prime $p \ne 2$, $\lVert u - 1 \rVert < 1$, and
$n \ge 1$,
$\int_{\mathbb{Z}_p} u^\eta (1 - \eta)^n\, d\mu_{-1}(\eta) =
2 + \frac{2 u^2}{u + 1} H_n(-u) = \frac{2}{u + 1}\bigl(1 + u + u^2 H_n(-u)\bigr)$. -/
theorem eq_eight_corollary_one_fermionicIntegral_padicQPow_one_sub_pow (hp2 : p ≠ 2) {u : K}
    (hu : ‖u - 1‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    fermionicIntegral p hp2 (K := K) (padicQPowOneSubPow p u hu n) =
        2 + ((2 * u ^ 2) / (u + 1)) * frobeniusEulerNumber (-u) n ∧
      fermionicIntegral p hp2 (K := K) (padicQPowOneSubPow p u hu n) =
        (2 / (u + 1)) * (1 + u + u ^ 2 * frobeniusEulerNumber (-u) n) := by
  have hu1 : u ≠ -1 := fun h ↦
    add_one_ne_zero_of_norm_sub_one_lt_one hp2 hu (by linear_combination h)
  have huadd1 : u + 1 ≠ 0 := add_one_ne_zero_of_norm_sub_one_lt_one hp2 hu
  have h2 := theorem_two_fermionicIntegral_padicQPow_one_sub_pow hp2 hu n
  rw [frobeniusEuler_neg_two hu1 hn] at h2
  refine ⟨?_, h2⟩
  rw [h2]
  field_simp [huadd1]
  ring

end ReflectedMoments

/-! ### 4. $3$-adic witnesses and source-statement counterexamples on $\mathbb{Q}_3$ -/

section WitnessesAndErrata

/-- Parameter $u = 4 \in \mathbb{Q}_3$ lies in the open unit disk around $1$. -/
theorem norm_four_sub_one_padic_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num

/-- Non-vacuity witness on $\mathbb{Q}_3$ ($p = 3, u = 4, x = 2, n = 1$):
$\int_{\mathbb{Z}_3} 4^\eta (2 + \eta)\, d\mu_{-1}(\eta) =
\frac{2}{5} H_1(-4^{-1}, 2) = \frac{12}{25}$. -/
theorem witness_theorem_one_padic_three :
    fermionicIntegral 3 (by decide) (K := ℚ_[3])
        (padicQPowShiftPow 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three 2 1) = 12 / 25 ∧
      (2 / ((4 : ℚ_[3]) + 1)) * (frobeniusEulerPoly (-(4 : ℚ_[3])⁻¹) 1).eval 2 = 12 / 25 := by
  have hrhs : (2 / ((4 : ℚ_[3]) + 1)) *
      (frobeniusEulerPoly (-(4 : ℚ_[3])⁻¹) 1).eval 2 = 12 / 25 := by
    rw [frobeniusEulerPoly_one, eval_add, eval_X, eval_C]
    norm_num
  refine ⟨?_, hrhs⟩
  rw [theorem_one_fermionicIntegral_padicQPow_add_pow (by decide) norm_four_sub_one_padic_three 2 1,
    hrhs]

/-- Counterexample to printed reflection symmetry (line 316) on $\mathbb{Q}_3$
($p = 3, u = 4, n = 1, x = 0$):
$H_1(-4^{-1}, 1 - 0) = \frac{1}{5} \ne \frac{4}{5} = (-1)^1 H_1(-4^{-1}, 0)$. -/
theorem counterexample_reflection_symmetry_line_316 :
    (frobeniusEulerPoly (-(4 : ℚ_[3])⁻¹) 1).eval (1 - 0) = 1 / 5 ∧
      (-1 : ℚ_[3]) ^ 1 * (frobeniusEulerPoly (-(4 : ℚ_[3])⁻¹) 1).eval 0 = 4 / 5 ∧
      (frobeniusEulerPoly (-(4 : ℚ_[3])⁻¹) 1).eval (1 - 0) ≠
        (-1 : ℚ_[3]) ^ 1 * (frobeniusEulerPoly (-(4 : ℚ_[3])⁻¹) 1).eval 0 := by
  have hlhs : (frobeniusEulerPoly (-(4 : ℚ_[3])⁻¹) 1).eval (1 - 0) = 1 / 5 := by
    rw [frobeniusEulerPoly_one, eval_add, eval_X, eval_C]; norm_num
  have hrhs : (-1 : ℚ_[3]) ^ 1 * (frobeniusEulerPoly (-(4 : ℚ_[3])⁻¹) 1).eval 0 = 4 / 5 := by
    rw [frobeniusEulerPoly_one, eval_add, eval_X, eval_C]; norm_num
  exact ⟨hlhs, hrhs, fun h ↦ by
    rw [hlhs, hrhs] at h
    apply (by norm_num : (1 : ℚ_[3]) ≠ 4)
    linear_combination 5 * h⟩

/-- Counterexample to printed Theorem 2 (`Eq. (2.6)`, line 355) on $\mathbb{Q}_3$
($p = 3, u = 4, n = 1$):
$\int_{\mathbb{Z}_3} 4^\eta (1 - \eta)^1\, d\mu_{-1}(\eta) = \frac{18}{25} \ne \frac{12}{25} =
\frac{2}{4 + 1} H_1(-4^{-1}, 2)$. -/
theorem counterexample_theorem_two_eq_15 :
    fermionicIntegral 3 (by decide) (K := ℚ_[3])
        (padicQPowOneSubPow 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three 1) = 18 / 25 ∧
      (2 / ((4 : ℚ_[3]) + 1)) * (frobeniusEulerPoly (-(4 : ℚ_[3])⁻¹) 1).eval 2 = 12 / 25 ∧
      fermionicIntegral 3 (by decide) (K := ℚ_[3])
          (padicQPowOneSubPow 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three 1) ≠
        (2 / ((4 : ℚ_[3]) + 1)) * (frobeniusEulerPoly (-(4 : ℚ_[3])⁻¹) 1).eval 2 := by
  have hlhs : fermionicIntegral 3 (by decide) (K := ℚ_[3])
      (padicQPowOneSubPow 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three 1) = 18 / 25 := by
    rw [theorem_two_fermionicIntegral_padicQPow_one_sub_pow (by decide)
      norm_four_sub_one_padic_three 1, frobeniusEulerPoly_one, eval_add, eval_X, eval_C]
    norm_num
  have hrhs : (2 / ((4 : ℚ_[3]) + 1)) * (frobeniusEulerPoly (-(4 : ℚ_[3])⁻¹) 1).eval 2 = 12 / 25 :=
    witness_theorem_one_padic_three.2
  exact ⟨hlhs, hrhs, fun h ↦ by
    rw [hlhs, hrhs] at h
    apply (by norm_num : (18 : ℚ_[3]) ≠ 12)
    linear_combination 25 * h⟩

/-- Counterexample to printed `Eq. (2.7)` & Corollary 1 (lines 378--400, including the
$u^3 + u$ denominator typo) on $\mathbb{Q}_3$ ($p = 3, u = 4, n = 1$):
$\int_{\mathbb{Z}_3} 4^\eta (1 - \eta)^1\, d\mu_{-1}(\eta) = \frac{18}{25} \ne \frac{81}{170} =
\frac{2}{4 + 1} + \frac{2}{4^2 + 4} + \frac{2}{4^3 + 4} H_1(-4^{-1})$. -/
theorem counterexample_eq_eight_corollary_one :
    fermionicIntegral 3 (by decide) (K := ℚ_[3])
        (padicQPowOneSubPow 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three 1) = 18 / 25 ∧
      (2 / ((4 : ℚ_[3]) + 1) + 2 / ((4 : ℚ_[3]) ^ 2 + 4) +
        (2 / ((4 : ℚ_[3]) ^ 3 + 4)) * frobeniusEulerNumber (-(4 : ℚ_[3])⁻¹) 1) = 81 / 170 ∧
      fermionicIntegral 3 (by decide) (K := ℚ_[3])
          (padicQPowOneSubPow 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three 1) ≠
        (2 / ((4 : ℚ_[3]) + 1) + 2 / ((4 : ℚ_[3]) ^ 2 + 4) +
          (2 / ((4 : ℚ_[3]) ^ 3 + 4)) * frobeniusEulerNumber (-(4 : ℚ_[3])⁻¹) 1) := by
  have hlhs := counterexample_theorem_two_eq_15.1
  have hrhs : (2 / ((4 : ℚ_[3]) + 1) + 2 / ((4 : ℚ_[3]) ^ 2 + 4) +
      (2 / ((4 : ℚ_[3]) ^ 3 + 4)) * frobeniusEulerNumber (-(4 : ℚ_[3])⁻¹) 1) = 81 / 170 := by
    have hinv : (-(4 : ℚ_[3])⁻¹ - 1)⁻¹ = -4 / 5 := by
      field_simp
      norm_num
    rw [frobeniusEulerNumber_one, hinv]
    norm_num
  exact ⟨hlhs, hrhs, fun h ↦ by
    rw [hlhs, hrhs] at h
    apply (by norm_num : (612 : ℚ_[3]) ≠ 405)
    linear_combination 850 * h⟩

end WitnessesAndErrata

end Papers.arxiv_1205_6590

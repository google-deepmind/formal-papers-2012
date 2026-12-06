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

public import Mathlib.RingTheory.Polynomial.Bernstein
public import Papers.arxiv_1205_6590.FrobeniusEulerMoments

/-!
# Fermionic $p$-adic Integrals of Bernstein Polynomials and Frobenius--Euler Identities

This module formalizes Section 3 (*"Some identities on the Frobenius-Euler numbers"*) of Serkan
Araci and Mehmet Acikgoz, *"A note on the Frobenius-Euler numbers and polynomials associated with
Bernstein polynomials"* (`arXiv:1205.6590v1`, *Adv. Stud. Contemp. Math.* 22 (2012), no. 3) over
an odd prime $p \ne 2$, a complete ultrametric normed field extension $K / \mathbb{Q}_p$, and
$u \in K$ with $\lVert u - 1 \rVert < 1$:

* **Bernstein polynomial symmetries and twisted integrals**: reflection symmetry
  $B_{k, n}(x) = B_{n - k, n}(1 - x)$ (`Eq. (3.2)`), two dual evaluations of
  $\int_{\mathbb{Z}_p} B_{k, n}(\eta) u^\eta\, d\mu_{-1}(\eta)$ via $(1 - \eta)^{n - l}$
  (`Eq. (3.3)`) and via $\eta^{l + k}$ (`Eq. (3.4)`), and the resulting combinatorial identity for
  Frobenius--Euler numbers (`Theorem 3`).
* **Products of two Bernstein polynomials**: evaluation of
  $\int_{\mathbb{Z}_p} B_{k, n_1}(\eta) B_{k, n_2}(\eta) u^\eta\, d\mu_{-1}(\eta)$ in two ways
  (`Theorem 4` and `Eq. (3.5)`) and the resulting alternating binomial identity (`Corollary 2`).
* **Products of $s \ge 2$ Bernstein polynomials**: evaluation of
  $\int_{\mathbb{Z}_p} \bigl(\prod_{i=1}^s B_{k, n_i}(\eta)\bigr) u^\eta\, d\mu_{-1}(\eta)$ in
  two ways (`Theorem 5` and `Eq. (3.6)`) and the resulting $s$-fold alternating binomial identity
  (`Corollary 3`).

## Main declarations

* `Papers.arxiv_1205_6590.bernsteinEval`,
  `Papers.arxiv_1205_6590.padicQPowBernstein`,
  `Papers.arxiv_1205_6590.padicQPowBernsteinProd`: continuous Bernstein integrands on
  $\mathbb{Z}_p$
* `Papers.arxiv_1205_6590.eq_nine_bernstein_def`,
  `Papers.arxiv_1205_6590.eq_ten_bernstein_flip`: `Eq. (3.1)` and `Eq. (3.2)`
* `Papers.arxiv_1205_6590.eq_eleven_fermionicIntegral_padicQPow_bernstein`,
  `Papers.arxiv_1205_6590.eq_twelve_fermionicIntegral_padicQPow_bernstein`,
  `Papers.arxiv_1205_6590.theorem_three_frobeniusEuler_bernstein_identity`: `Eq. (3.3)`,
  `Eq. (3.4)`, and repaired Theorem 3
* `Papers.arxiv_1205_6590.theorem_four_fermionicIntegral_padicQPow_bernstein_mul`,
  `Papers.arxiv_1205_6590.eq_fourteen_fermionicIntegral_padicQPow_bernstein_mul`,
  `Papers.arxiv_1205_6590.corollary_two_frobeniusEuler_bernstein_mul`: repaired Theorem 4,
  `Eq. (3.5)`, and repaired Corollary 2
* `Papers.arxiv_1205_6590.theorem_five_fermionicIntegral_padicQPow_bernstein_prod`,
  `Papers.arxiv_1205_6590.eq_seventeen_fermionicIntegral_padicQPow_bernstein_prod`,
  `Papers.arxiv_1205_6590.corollary_three_frobeniusEuler_bernstein_prod`,
  `Papers.arxiv_1205_6590.corollary_three_frobeniusEuler_bernstein_prod_rescaled`: repaired
  Theorem 5, `Eq. (3.6)`, and repaired Corollary 3
* `Papers.arxiv_1205_6590.witness_theorem_three_padic_three`,
  `Papers.arxiv_1205_6590.counterexample_theorem_three`,
  `Papers.arxiv_1205_6590.counterexample_theorem_four_and_corollary_two`,
  `Papers.arxiv_1205_6590.counterexample_theorem_five_and_corollary_three`: $3$-adic witnesses
  and counterexamples on $\mathbb{Q}_3$

## Source correspondence

* `main.tex` (`arXiv:1205.6590v1`, Section 3, compiled with `\numberwithin{equation}{section}`):
  - `Eq. (3.1)` (`main.tex:411-419`, label: `equation 9`) & `Eq. (3.2)` (`main.tex:423-426`,
    label: `equation 10`): `eq_nine_bernstein_def`, `eq_ten_bernstein_flip`
  - `Eq. (3.3)` (`main.tex:460-476`, label: `equation 11`):
    `eq_eleven_fermionicIntegral_padicQPow_bernstein`
  - `Eq. (3.4)` (`main.tex:484-500`, label: `equation 12`):
    `eq_twelve_fermionicIntegral_padicQPow_bernstein`
  - **Theorem 3** (`main.tex:505-515`): `theorem_three_frobeniusEuler_bernstein_identity`,
    `witness_theorem_three_padic_three`, `counterexample_theorem_three`
  - **Theorem 4** (`main.tex:553-575`): `theorem_four_fermionicIntegral_padicQPow_bernstein_mul`,
    `counterexample_theorem_four_and_corollary_two`
  - `Eq. (3.5)` (`main.tex:578-596`, label: `equation 14`):
    `eq_fourteen_fermionicIntegral_padicQPow_bernstein_mul`
  - **Corollary 2** (`main.tex:600-616`): `corollary_two_frobeniusEuler_bernstein_mul`
  - **Theorem 5** (`main.tex:675-703`): `theorem_five_fermionicIntegral_padicQPow_bernstein_prod`,
    `counterexample_theorem_five_and_corollary_three`
  - `Eq. (3.6)` (`main.tex:707-726`, label: `equation 17`):
    `eq_seventeen_fermionicIntegral_padicQPow_bernstein_prod`
  - **Corollary 3** (`main.tex:731-752`): `corollary_three_frobeniusEuler_bernstein_prod`,
    `corollary_three_frobeniusEuler_bernstein_prod_rescaled`

## Formalization notes

See `README.md` (`## Formalization Notes`) for full details and counterexamples:
1. `Eq. (3.3)`, Theorem 3, Theorem 4, Corollary 2, Theorem 5, and Corollary 3 inherit the
   un-inverted parameter $-u^{-1}$ and factor $u^{-2}$ from Corollary 1 instead of
   $2 + \frac{2 u^2}{u + 1} H_m(-u)$ (for integral formulas) and $1 + u + u^2 H_m(-u)$ (for
   binomial sum identities).
2. Theorem 3's formal statement (`main.tex:505-515`) omits the hypothesis $k < n$ used in the
   preceding paragraph (`main.tex:459`). In Corollary 3 (`main.tex:731-752`), the binomial index
   $\sum_{d=1}^s (n_d - k)$ is written as $(\sum_{i=1}^s n_i) - s k$ over $\mathbb{N}$ to match
   its value over $\mathbb{Z}$ without `Nat.sub` truncation when some $n_i < k$, so both
   Corollary 2 and Corollary 3 hold under just $2k < n_1 + n_2$ and $s k < \sum_i n_i$.
3. Theorem 5's display (`main.tex:693`) prints $u^\eta$ twice inside the integrand, whereas the
   surrounding derivation (`main.tex:647`, `main.tex:714`) has a single factor $u^\eta$.
-/

public section

namespace Papers.arxiv_1205_6590

open Bernoulli Finset PadicInt Polynomial

/-! ### 1. Continuous Bernstein integrands and polynomial identities (Eqs. (3.1) and (3.2)) -/

section BernsteinIntegrands

/-- Evaluation of the Bernstein polynomial $B_{k, n}(X) = \binom{n}{k} X^k (1 - X)^{n - k}$
(`bernsteinPolynomial K n k`) along $\mathbb{Z}_p \hookrightarrow K$. -/
@[expose] noncomputable def bernsteinEval (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (n k : ℕ) : C(ℤ_[p], K) :=
  ⟨fun η ↦ (bernsteinPolynomial K n k).eval (TauCeti.padicIntAlgebraMap p K η),
    (bernsteinPolynomial K n k).continuous.comp TauCeti.continuous_padicIntAlgebraMap⟩

@[simp] theorem bernsteinEval_apply {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (n k : ℕ) (η : ℤ_[p]) :
    bernsteinEval p (K := K) n k η =
      (bernsteinPolynomial K n k).eval (TauCeti.padicIntAlgebraMap p K η) := rfl

/-- Continuous integrand $\eta \mapsto u^\eta B_{k, n}(\eta)$ on $\mathbb{Z}_p$. -/
@[expose] noncomputable def padicQPowBernstein (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (u : K) (hu : ‖u - 1‖ < 1) (n k : ℕ) :
    C(ℤ_[p], K) :=
  padicQPow p u hu * bernsteinEval p n k

@[simp] theorem padicQPowBernstein_apply {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (u : K) (hu : ‖u - 1‖ < 1) (n k : ℕ)
    (η : ℤ_[p]) :
    padicQPowBernstein p u hu n k η =
      padicQPow p u hu η * (bernsteinPolynomial K n k).eval (TauCeti.padicIntAlgebraMap p K η) :=
  rfl

/-- Continuous integrand $\eta \mapsto u^\eta \prod_{i : \mathrm{Fin}\, s} B_{k, n_i}(\eta)$
on $\mathbb{Z}_p$. -/
@[expose] noncomputable def padicQPowBernsteinProd (p : ℕ) [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (u : K) (hu : ‖u - 1‖ < 1)
    {s : ℕ} (n : Fin s → ℕ) (k : ℕ) : C(ℤ_[p], K) :=
  padicQPow p u hu * ∏ i : Fin s, bernsteinEval p (n i) k

@[simp] theorem padicQPowBernsteinProd_apply {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (u : K) (hu : ‖u - 1‖ < 1) {s : ℕ}
    (n : Fin s → ℕ) (k : ℕ) (η : ℤ_[p]) :
    padicQPowBernsteinProd p u hu n k η =
      padicQPow p u hu η *
        ∏ i : Fin s, (bernsteinPolynomial K (n i) k).eval (TauCeti.padicIntAlgebraMap p K η) := by
  simp [padicQPowBernsteinProd, Finset.prod_apply]

/-- **Eq. (3.1)** (`main.tex:411-419`, label: `equation 9`):
$B_{k, n}(x) = \binom{n}{k} x^k (1 - x)^{n - k}$. -/
theorem eq_nine_bernstein_def {R : Type*} [CommRing R] (n k : ℕ) (x : R) :
    (bernsteinPolynomial R n k).eval x = (n.choose k : R) * x ^ k * (1 - x) ^ (n - k) := by
  simp [bernsteinPolynomial]

/-- **Eq. (3.2)** (`main.tex:423-426`, label: `equation 10`): for $k \le n$,
$B_{k, n}(x) = B_{n - k, n}(1 - x)$. -/
theorem eq_ten_bernstein_flip {R : Type*} [CommRing R] {n k : ℕ} (hkn : k ≤ n) (x : R) :
    (bernsteinPolynomial R n k).eval x = (bernsteinPolynomial R n (n - k)).eval (1 - x) := by
  have h := congrArg (eval x) (bernsteinPolynomial.flip' R n k hkn)
  simpa only [eval_comp, eval_sub, eval_one, eval_X] using h

end BernsteinIntegrands

/-! ### 2. Algebraic binomial expansion helpers -/

section AlgebraicHelpers

private lemma pow_mul_one_sub_pow_expand_one_sub {R : Type*} [CommRing R] (x : R)
    {k n : ℕ} (hkn : k ≤ n) :
    x ^ k * (1 - x) ^ (n - k) =
      ∑ l ∈ range (k + 1), (k.choose l : R) * (-1 : R) ^ (k + l) * (1 - x) ^ (n - l) := by
  have hx : x = -(1 - x) + 1 := by ring
  have hpow : x ^ k =
      ∑ l ∈ range (k + 1), (-(1 - x)) ^ l * (1 : R) ^ (k - l) * (k.choose l : R) := by
    conv_lhs => rw [hx]
    exact add_pow (-(1 - x)) (1 : R) k
  rw [hpow, ← sum_range_reflect, sum_mul]
  refine sum_congr rfl fun l hl ↦ ?_
  have hlk : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
  have hsub : k + 1 - 1 - l = k - l := by omega
  rw [hsub]
  have hch : (k.choose (k - l) : R) = (k.choose l : R) := by
    congr 1; exact Nat.choose_symm hlk
  have hneg : (-(1 - x)) ^ (k - l) = (-1 : R) ^ (k - l) * (1 - x) ^ (k - l) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hsign : (-1 : R) ^ (k - l) = (-1 : R) ^ (k + l) := by
    have hev : Even (2 * l) := ⟨l, by ring⟩
    have hpow2 : (-1 : R) ^ (2 * l) = 1 := hev.neg_one_pow
    calc (-1 : R) ^ (k - l) = (-1 : R) ^ (k - l) * (-1 : R) ^ (2 * l) := by rw [hpow2, mul_one]
      _ = (-1 : R) ^ ((k - l) + 2 * l) := (pow_add _ _ _).symm
      _ = (-1 : R) ^ (k + l) := by congr 1; omega
  have hexp : (1 - x) ^ (k - l) * (1 - x) ^ (n - k) = (1 - x) ^ (n - l) := by
    rw [← pow_add]; congr 1; omega
  rw [hch, hneg, hsign, one_pow, mul_one]
  calc ((-1 : R) ^ (k + l) * (1 - x) ^ (k - l) * (k.choose l : R)) * (1 - x) ^ (n - k)
    _ = (k.choose l : R) * (-1 : R) ^ (k + l) *
          ((1 - x) ^ (k - l) * (1 - x) ^ (n - k)) := by ring
    _ = (k.choose l : R) * (-1 : R) ^ (k + l) * (1 - x) ^ (n - l) := by rw [hexp]

private lemma pow_mul_one_sub_pow_expand_pow {R : Type*} [CommRing R] (x : R) (a m : ℕ) :
    x ^ a * (1 - x) ^ m =
      ∑ l ∈ range (m + 1), (m.choose l : R) * (-1 : R) ^ l * x ^ (a + l) := by
  have hsub : 1 - x = (-x) + 1 := by ring
  have hpow : (1 - x) ^ m =
      ∑ l ∈ range (m + 1), (-x) ^ l * (1 : R) ^ (m - l) * (m.choose l : R) := by
    conv_lhs => rw [hsub]
    exact add_pow (-x) (1 : R) m
  rw [hpow, Finset.mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  have hneg : (-x) ^ l = (-1 : R) ^ l * x ^ l := by rw [neg_eq_neg_one_mul, mul_pow]
  rw [hneg, one_pow, mul_one, pow_add]
  ring

private lemma choose_ne_zero_in_padic_ext (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : K) ≠ 0 := by
  have hpos : 0 < n.choose k := Nat.choose_pos hkn
  rw [← map_natCast (algebraMap ℚ_[p] K)]
  exact (_root_.map_ne_zero (algebraMap ℚ_[p] K)).mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos))

private lemma cancel_frobeniusEuler_bernstein_identity {K : Type*} [Field K] {u c I lhs : K}
    (h2 : (2 : K) ≠ 0) (huadd1 : u + 1 ≠ 0) (hc : c ≠ 0) {N m k : ℕ}
    (hm0 : k = 0 → m = 0) (hc0 : k = 0 → c = 1)
    (hlhs : I = (2 / (u + 1)) * c * lhs)
    (hrhs : I = if k = 0 then
        2 + ((2 * u ^ 2) / (u + 1)) * frobeniusEulerNumber (-u) N
      else
        c * ∑ l ∈ range (m + 1), (m.choose l : K) * (-1 : K) ^ (m + l) *
          (2 + ((2 * u ^ 2) / (u + 1)) * frobeniusEulerNumber (-u) (N - l))) :
    lhs = if k = 0 then
        1 + u + u ^ 2 * frobeniusEulerNumber (-u) N
      else
        ∑ l ∈ range (m + 1), (m.choose l : K) * (-1 : K) ^ (m + l) *
          (1 + u + u ^ 2 * frobeniusEulerNumber (-u) (N - l)) := by
  have h2u1 : (2 / (u + 1)) ≠ 0 := div_ne_zero h2 huadd1
  have heq : (2 / (u + 1)) * c * lhs =
      (2 / (u + 1)) * c *
        (∑ l ∈ range (m + 1), (m.choose l : K) * (-1 : K) ^ (m + l) *
          (1 + u + u ^ 2 * frobeniusEulerNumber (-u) (N - l))) := by
    rw [← hlhs, hrhs]
    have hterm : ∀ l : ℕ, 2 + ((2 * u ^ 2) / (u + 1)) * frobeniusEulerNumber (-u) (N - l) =
        (2 / (u + 1)) * (1 + u + u ^ 2 * frobeniusEulerNumber (-u) (N - l)) := fun l ↦ by
      field_simp [huadd1]
      ring
    split_ifs with hk0
    · simp [hm0 hk0, hc0 hk0]
      simpa using hterm 0
    · simp_rw [hterm]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun l _ ↦ by ring
  have hcancel := mul_left_cancel₀ (mul_ne_zero h2u1 hc) heq
  rw [hcancel]
  split_ifs with hk0
  · simp [hm0 hk0]
  · rfl

end AlgebraicHelpers

/-! ### 3. Single Bernstein polynomial integrals (Eqs. (3.3) and (3.4)) and Theorem 3 -/

section SingleBernstein

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **Eq. (3.3)** (`main.tex:460-476`, label: `equation 11`, repaired): for $k < n$,
$\int_{\mathbb{Z}_p} B_{k, n}(\eta) u^\eta\, d\mu_{-1}(\eta)$ equals
$2 + \frac{2 u^2}{u + 1} H_n(-u)$ when $k = 0$, and
$\binom{n}{k} \sum_{l=0}^k \binom{k}{l} (-1)^{k + l}\bigl(2 + \frac{2 u^2}{u + 1}
H_{n - l}(-u)\bigr)$ when $k > 0$. -/
theorem eq_eleven_fermionicIntegral_padicQPow_bernstein (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1)
    {n k : ℕ} (hkn : k < n) :
    fermionicIntegral p hp2 (K := K) (padicQPowBernstein p u hu n k) =
      if k = 0 then
        2 + ((2 * u ^ 2) / (u + 1)) * frobeniusEulerNumber (-u) n
      else
        (n.choose k : K) * ∑ l ∈ range (k + 1), (k.choose l : K) * (-1 : K) ^ (k + l) *
          (2 + ((2 * u ^ 2) / (u + 1)) * frobeniusEulerNumber (-u) (n - l)) := by
  have hexp : padicQPowBernstein p u hu n k =
      ∑ l ∈ range (k + 1),
        ((n.choose k : K) * (k.choose l : K) * (-1 : K) ^ (k + l)) •
          padicQPowOneSubPow p u hu (n - l) := by
    ext η
    simp only [padicQPowBernstein_apply, eq_nine_bernstein_def, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, padicQPowOneSubPow_apply]
    have h1 := congrArg (((n.choose k : K) * padicQPow p u hu η) * ·)
      (pow_mul_one_sub_pow_expand_one_sub (TauCeti.padicIntAlgebraMap p K η) hkn.le)
    rw [Finset.mul_sum] at h1
    calc padicQPow p u hu η *
            ((n.choose k : K) * (TauCeti.padicIntAlgebraMap p K η) ^ k *
              (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n - k))
      _ = ((n.choose k : K) * padicQPow p u hu η) *
            ((TauCeti.padicIntAlgebraMap p K η) ^ k *
              (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n - k)) := by ring
      _ = ∑ l ∈ range (k + 1), ((n.choose k : K) * padicQPow p u hu η) *
            ((k.choose l : K) * (-1 : K) ^ (k + l) *
              (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n - l)) := h1
      _ = ∑ l ∈ range (k + 1),
            (n.choose k : K) * (k.choose l : K) * (-1 : K) ^ (k + l) *
              (padicQPow p u hu η * (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n - l)) := by
          refine sum_congr rfl fun l _ ↦ by ring
  have hmain : fermionicIntegral p hp2 (K := K) (padicQPowBernstein p u hu n k) =
      (n.choose k : K) * ∑ l ∈ range (k + 1), (k.choose l : K) * (-1 : K) ^ (k + l) *
        (2 + ((2 * u ^ 2) / (u + 1)) * frobeniusEulerNumber (-u) (n - l)) := by
    rw [hexp, map_sum, Finset.mul_sum]
    refine sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have hnl : 1 ≤ n - l := by omega
    rw [map_smul, smul_eq_mul,
      (eq_eight_corollary_one_fermionicIntegral_padicQPow_one_sub_pow hp2 hu hnl).1]
    ring
  rw [hmain]
  split_ifs with hk0
  · subst hk0
    simp
  · rfl

/-- **Eq. (3.4)** (`main.tex:484-500`, label: `equation 12`): for $k, n \in \mathbb{N}$,
$\int_{\mathbb{Z}_p} B_{k, n}(\eta) u^\eta\, d\mu_{-1}(\eta) =
\frac{2}{u + 1} \binom{n}{k} \sum_{l=0}^{n - k} \binom{n - k}{l} (-1)^l H_{l + k}(-u^{-1})$. -/
theorem eq_twelve_fermionicIntegral_padicQPow_bernstein (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1)
    (n k : ℕ) :
    fermionicIntegral p hp2 (K := K) (padicQPowBernstein p u hu n k) =
      (2 / (u + 1)) * (n.choose k : K) *
        ∑ l ∈ range (n - k + 1),
          ((n - k).choose l : K) * (-1 : K) ^ l * frobeniusEulerNumber (-u⁻¹) (l + k) := by
  have hexp : padicQPowBernstein p u hu n k =
      ∑ l ∈ range (n - k + 1),
        ((n.choose k : K) * ((n - k).choose l : K) * (-1 : K) ^ l) •
          padicQPowMonomial p u hu (l + k) := by
    ext η
    simp only [padicQPowBernstein_apply, eq_nine_bernstein_def, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, padicQPowMonomial_apply]
    have h1 := congrArg (((n.choose k : K) * padicQPow p u hu η) * ·)
      (pow_mul_one_sub_pow_expand_pow (TauCeti.padicIntAlgebraMap p K η) k (n - k))
    rw [Finset.mul_sum] at h1
    calc padicQPow p u hu η *
            ((n.choose k : K) * (TauCeti.padicIntAlgebraMap p K η) ^ k *
              (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n - k))
      _ = ((n.choose k : K) * padicQPow p u hu η) *
            ((TauCeti.padicIntAlgebraMap p K η) ^ k *
              (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n - k)) := by ring
      _ = ∑ l ∈ range (n - k + 1), ((n.choose k : K) * padicQPow p u hu η) *
            (((n - k).choose l : K) * (-1 : K) ^ l *
              (TauCeti.padicIntAlgebraMap p K η) ^ (k + l)) := h1
      _ = ∑ l ∈ range (n - k + 1),
            (n.choose k : K) * ((n - k).choose l : K) * (-1 : K) ^ l *
              (padicQPow p u hu η * (TauCeti.padicIntAlgebraMap p K η) ^ (l + k)) := by
          refine sum_congr rfl fun l _ ↦ ?_
          rw [add_comm k l]; ring
  rw [hexp, map_sum, Finset.mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, fermionicIntegral_padicQPow_mul_pow hp2 hu (l + k)]
  ring

/-- **Theorem 3** (`main.tex:505-515`, repaired): for an odd prime $p \ne 2$,
$\lVert u - 1 \rVert < 1$, and $k < n$,
$\sum_{l=0}^{n - k} \binom{n - k}{l} (-1)^l H_{l + k}(-u^{-1})$ equals
$1 + u + u^2 H_n(-u)$ when $k = 0$, and
$\sum_{l=0}^k \binom{k}{l} (-1)^{k + l}\bigl(1 + u + u^2 H_{n - l}(-u)\bigr)$ when $k > 0$. -/
theorem theorem_three_frobeniusEuler_bernstein_identity (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1)
    {n k : ℕ} (hkn : k < n) :
    (∑ l ∈ range (n - k + 1),
        ((n - k).choose l : K) * (-1 : K) ^ l * frobeniusEulerNumber (-u⁻¹) (l + k)) =
      if k = 0 then
        1 + u + u ^ 2 * frobeniusEulerNumber (-u) n
      else
        ∑ l ∈ range (k + 1), (k.choose l : K) * (-1 : K) ^ (k + l) *
          (1 + u + u ^ 2 * frobeniusEulerNumber (-u) (n - l)) :=
  cancel_frobeniusEuler_bernstein_identity
    (norm_ne_zero_iff.mp (by rw [norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero))
    (add_one_ne_zero_of_norm_sub_one_lt_one hp2 hu)
    (choose_ne_zero_in_padic_ext p hkn.le)
    (fun hk ↦ by simp [hk]) (fun hk ↦ by simp [hk])
    (eq_twelve_fermionicIntegral_padicQPow_bernstein hp2 hu n k)
    (eq_eleven_fermionicIntegral_padicQPow_bernstein hp2 hu hkn)

end SingleBernstein

/-! ### 4. Product of two Bernstein polynomials (Theorem 4, Eq. (3.5), and Corollary 2) -/

section DoubleBernstein

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

private lemma bernstein_mul_eq_zero_of_lt {R : Type*} [CommRing R] {n₁ n₂ k : ℕ}
    (h : n₁ < k ∨ n₂ < k) :
    bernsteinPolynomial R n₁ k * bernsteinPolynomial R n₂ k = 0 := by
  rcases h with h1 | h2
  · rw [bernsteinPolynomial.eq_zero_of_lt R h1, zero_mul]
  · rw [bernsteinPolynomial.eq_zero_of_lt R h2, mul_zero]

/-- **Theorem 4** (`main.tex:553-575`, repaired): for $n_1, n_2, k \in \mathbb{N}$ with
$n_1 + n_2 > 2k$,
$\int_{\mathbb{Z}_p} B_{k, n_1}(\eta) B_{k, n_2}(\eta) u^\eta\, d\mu_{-1}(\eta)$ equals
$2 + \frac{2 u^2}{u + 1} H_{n_1 + n_2}(-u)$ when $k = 0$, and
$\binom{n_1}{k}\binom{n_2}{k} \sum_{l=0}^{2k} \binom{2k}{l} (-1)^{2k + l}
\bigl(2 + \frac{2 u^2}{u + 1} H_{n_1 + n_2 - l}(-u)\bigr)$ when $k \ne 0$. -/
theorem theorem_four_fermionicIntegral_padicQPow_bernstein_mul (hp2 : p ≠ 2) {u : K}
    (hu : ‖u - 1‖ < 1) {n₁ n₂ k : ℕ} (hsum : 2 * k < n₁ + n₂) :
    fermionicIntegral p hp2 (K := K)
        (padicQPow p u hu * (bernsteinEval p n₁ k * bernsteinEval p n₂ k)) =
      if k = 0 then
        2 + ((2 * u ^ 2) / (u + 1)) * frobeniusEulerNumber (-u) (n₁ + n₂)
      else
        (n₁.choose k : K) * (n₂.choose k : K) *
          ∑ l ∈ range (2 * k + 1), ((2 * k).choose l : K) * (-1 : K) ^ (2 * k + l) *
            (2 + ((2 * u ^ 2) / (u + 1)) * frobeniusEulerNumber (-u) (n₁ + n₂ - l)) := by
  by_cases hle : k ≤ n₁ ∧ k ≤ n₂
  · rcases hle with ⟨hk1, hk2⟩
    have hexp : padicQPow p u hu * (bernsteinEval p n₁ k * bernsteinEval p n₂ k) =
        ∑ l ∈ range (2 * k + 1),
          ((n₁.choose k : K) * (n₂.choose k : K) * ((2 * k).choose l : K) *
            (-1 : K) ^ (2 * k + l)) •
            padicQPowOneSubPow p u hu (n₁ + n₂ - l) := by
      ext η
      simp only [ContinuousMap.mul_apply, bernsteinEval_apply, eq_nine_bernstein_def,
        ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, padicQPowOneSubPow_apply]
      have hprod :
          ((TauCeti.padicIntAlgebraMap p K η) ^ k *
              (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n₁ - k)) *
            ((TauCeti.padicIntAlgebraMap p K η) ^ k *
              (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n₂ - k)) =
            (TauCeti.padicIntAlgebraMap p K η) ^ (2 * k) *
              (1 - TauCeti.padicIntAlgebraMap p K η) ^ ((n₁ + n₂) - 2 * k) := by
        rw [← mul_assoc, mul_assoc ((TauCeti.padicIntAlgebraMap p K η) ^ k),
          mul_comm ((1 - TauCeti.padicIntAlgebraMap p K η) ^ (n₁ - k)), ← mul_assoc, ← pow_add,
          mul_assoc, ← pow_add]
        congr 2 <;> omega
      have h1 := congrArg
        (((n₁.choose k : K) * (n₂.choose k : K) * padicQPow p u hu η) * ·)
        (pow_mul_one_sub_pow_expand_one_sub (TauCeti.padicIntAlgebraMap p K η) hsum.le)
      rw [Finset.mul_sum] at h1
      calc padicQPow p u hu η *
              (((n₁.choose k : K) * (TauCeti.padicIntAlgebraMap p K η) ^ k *
                  (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n₁ - k)) *
                ((n₂.choose k : K) * (TauCeti.padicIntAlgebraMap p K η) ^ k *
                  (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n₂ - k)))
        _ = ((n₁.choose k : K) * (n₂.choose k : K) * padicQPow p u hu η) *
              (((TauCeti.padicIntAlgebraMap p K η) ^ k *
                  (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n₁ - k)) *
                ((TauCeti.padicIntAlgebraMap p K η) ^ k *
                  (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n₂ - k))) := by ring
        _ = ((n₁.choose k : K) * (n₂.choose k : K) * padicQPow p u hu η) *
              ((TauCeti.padicIntAlgebraMap p K η) ^ (2 * k) *
                (1 - TauCeti.padicIntAlgebraMap p K η) ^ ((n₁ + n₂) - 2 * k)) := by rw [hprod]
        _ = ∑ l ∈ range (2 * k + 1),
              ((n₁.choose k : K) * (n₂.choose k : K) * padicQPow p u hu η) *
                (((2 * k).choose l : K) * (-1 : K) ^ (2 * k + l) *
                  (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n₁ + n₂ - l)) := h1
        _ = ∑ l ∈ range (2 * k + 1),
              (n₁.choose k : K) * (n₂.choose k : K) * ((2 * k).choose l : K) *
                (-1 : K) ^ (2 * k + l) *
                (padicQPow p u hu η * (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n₁ + n₂ - l)) := by
            refine sum_congr rfl fun l _ ↦ by ring
    have hmain : fermionicIntegral p hp2 (K := K)
        (padicQPow p u hu * (bernsteinEval p n₁ k * bernsteinEval p n₂ k)) =
        (n₁.choose k : K) * (n₂.choose k : K) *
          ∑ l ∈ range (2 * k + 1), ((2 * k).choose l : K) * (-1 : K) ^ (2 * k + l) *
            (2 + ((2 * u ^ 2) / (u + 1)) * frobeniusEulerNumber (-u) (n₁ + n₂ - l)) := by
      rw [hexp, map_sum, Finset.mul_sum]
      refine sum_congr rfl fun l hl ↦ ?_
      have hlk : l ≤ 2 * k := Nat.lt_succ_iff.mp (mem_range.mp hl)
      have hnl : 1 ≤ n₁ + n₂ - l := by omega
      rw [map_smul, smul_eq_mul,
        (eq_eight_corollary_one_fermionicIntegral_padicQPow_one_sub_pow hp2 hu hnl).1]
      ring
    rw [hmain]
    split_ifs with hk0
    · subst hk0; simp
    · rfl
  · have hlt : n₁ < k ∨ n₂ < k := by omega
    have hk0 : k ≠ 0 := by rcases hlt with h1 | h2 <;> omega
    have hzero : padicQPow p u hu * (bernsteinEval p n₁ k * bernsteinEval p n₂ k) = 0 := by
      ext η
      simp only [ContinuousMap.mul_apply, bernsteinEval_apply, ContinuousMap.zero_apply]
      have hp0 := congrArg (eval (TauCeti.padicIntAlgebraMap p K η))
        (bernstein_mul_eq_zero_of_lt (R := K) hlt)
      rw [eval_mul, eval_zero] at hp0
      rw [hp0, mul_zero]
    rw [hzero, map_zero]
    split_ifs with hk0'
    · exact absurd hk0' hk0
    · rcases hlt with h1 | h2
      · simp [Nat.choose_eq_zero_of_lt h1]
      · simp [Nat.choose_eq_zero_of_lt h2]

/-- **Eq. (3.5)** (`main.tex:578-596`, label: `equation 14`): for $n_1, n_2, k \in \mathbb{N}$,
$\int_{\mathbb{Z}_p} B_{k, n_1}(\eta) B_{k, n_2}(\eta) u^\eta\, d\mu_{-1}(\eta) =
\frac{2}{u + 1} \binom{n_1}{k}\binom{n_2}{k} \sum_{l=0}^{n_1 + n_2 - 2k}
\binom{n_1 + n_2 - 2k}{l} (-1)^l H_{2k + l}(-u^{-1})$. -/
theorem eq_fourteen_fermionicIntegral_padicQPow_bernstein_mul (hp2 : p ≠ 2) {u : K}
    (hu : ‖u - 1‖ < 1) (n₁ n₂ k : ℕ) :
    fermionicIntegral p hp2 (K := K)
        (padicQPow p u hu * (bernsteinEval p n₁ k * bernsteinEval p n₂ k)) =
      (2 / (u + 1)) * ((n₁.choose k : K) * (n₂.choose k : K)) *
        ∑ l ∈ range (n₁ + n₂ - 2 * k + 1),
          ((n₁ + n₂ - 2 * k).choose l : K) * (-1 : K) ^ l *
            frobeniusEulerNumber (-u⁻¹) (2 * k + l) := by
  by_cases hle : k ≤ n₁ ∧ k ≤ n₂
  · rcases hle with ⟨hk1, hk2⟩
    have hexp : padicQPow p u hu * (bernsteinEval p n₁ k * bernsteinEval p n₂ k) =
        ∑ l ∈ range (n₁ + n₂ - 2 * k + 1),
          ((n₁.choose k : K) * (n₂.choose k : K) * ((n₁ + n₂ - 2 * k).choose l : K) *
            (-1 : K) ^ l) •
            padicQPowMonomial p u hu (2 * k + l) := by
      ext η
      simp only [ContinuousMap.mul_apply, bernsteinEval_apply, eq_nine_bernstein_def,
        ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, padicQPowMonomial_apply]
      have hprod :
          ((TauCeti.padicIntAlgebraMap p K η) ^ k *
              (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n₁ - k)) *
            ((TauCeti.padicIntAlgebraMap p K η) ^ k *
              (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n₂ - k)) =
            (TauCeti.padicIntAlgebraMap p K η) ^ (2 * k) *
              (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n₁ + n₂ - 2 * k) := by
        rw [← mul_assoc, mul_assoc ((TauCeti.padicIntAlgebraMap p K η) ^ k),
          mul_comm ((1 - TauCeti.padicIntAlgebraMap p K η) ^ (n₁ - k)), ← mul_assoc, ← pow_add,
          mul_assoc, ← pow_add]
        congr 2 <;> omega
      have h1 := congrArg
        (((n₁.choose k : K) * (n₂.choose k : K) * padicQPow p u hu η) * ·)
        (pow_mul_one_sub_pow_expand_pow (TauCeti.padicIntAlgebraMap p K η)
          (2 * k) (n₁ + n₂ - 2 * k))
      rw [Finset.mul_sum] at h1
      calc padicQPow p u hu η *
              (((n₁.choose k : K) * (TauCeti.padicIntAlgebraMap p K η) ^ k *
                  (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n₁ - k)) *
                ((n₂.choose k : K) * (TauCeti.padicIntAlgebraMap p K η) ^ k *
                  (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n₂ - k)))
        _ = ((n₁.choose k : K) * (n₂.choose k : K) * padicQPow p u hu η) *
              (((TauCeti.padicIntAlgebraMap p K η) ^ k *
                  (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n₁ - k)) *
                ((TauCeti.padicIntAlgebraMap p K η) ^ k *
                  (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n₂ - k))) := by ring
        _ = ((n₁.choose k : K) * (n₂.choose k : K) * padicQPow p u hu η) *
              ((TauCeti.padicIntAlgebraMap p K η) ^ (2 * k) *
                (1 - TauCeti.padicIntAlgebraMap p K η) ^ (n₁ + n₂ - 2 * k)) := by rw [hprod]
        _ = ∑ l ∈ range (n₁ + n₂ - 2 * k + 1),
              ((n₁.choose k : K) * (n₂.choose k : K) * padicQPow p u hu η) *
                (((n₁ + n₂ - 2 * k).choose l : K) * (-1 : K) ^ l *
                  (TauCeti.padicIntAlgebraMap p K η) ^ (2 * k + l)) := h1
        _ = ∑ l ∈ range (n₁ + n₂ - 2 * k + 1),
              (n₁.choose k : K) * (n₂.choose k : K) * ((n₁ + n₂ - 2 * k).choose l : K) *
                (-1 : K) ^ l *
                (padicQPow p u hu η * (TauCeti.padicIntAlgebraMap p K η) ^ (2 * k + l)) := by
            refine sum_congr rfl fun l _ ↦ by ring
    rw [hexp, map_sum, Finset.mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_eq_mul, fermionicIntegral_padicQPow_mul_pow hp2 hu (2 * k + l)]
    ring
  · have hlt : n₁ < k ∨ n₂ < k := by omega
    have hzero : padicQPow p u hu * (bernsteinEval p n₁ k * bernsteinEval p n₂ k) = 0 := by
      ext η
      simp only [ContinuousMap.mul_apply, bernsteinEval_apply, ContinuousMap.zero_apply]
      have hp0 := congrArg (eval (TauCeti.padicIntAlgebraMap p K η))
        (bernstein_mul_eq_zero_of_lt (R := K) hlt)
      rw [eval_mul, eval_zero] at hp0
      rw [hp0, mul_zero]
    rw [hzero, map_zero]
    rcases hlt with h1 | h2
    · simp [Nat.choose_eq_zero_of_lt h1]
    · simp [Nat.choose_eq_zero_of_lt h2]

/-- **Corollary 2** (`main.tex:600-616`, repaired): for $n_1, n_2, k \in \mathbb{N}$ with
$n_1 + n_2 > 2k$,
$\sum_{l=0}^{n_1 + n_2 - 2k} \binom{n_1 + n_2 - 2k}{l} (-1)^l H_{2k + l}(-u^{-1})$ equals
$1 + u + u^2 H_{n_1 + n_2}(-u)$ when $k = 0$, and
$\sum_{l=0}^{2k} \binom{2k}{l} (-1)^{2k + l}\bigl(1 + u + u^2 H_{n_1 + n_2 - l}(-u)\bigr)$
when $k \ne 0$. -/
theorem corollary_two_frobeniusEuler_bernstein_mul (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1)
    {n₁ n₂ k : ℕ} (hsum : 2 * k < n₁ + n₂) :
    (∑ l ∈ range (n₁ + n₂ - 2 * k + 1),
        ((n₁ + n₂ - 2 * k).choose l : K) * (-1 : K) ^ l *
          frobeniusEulerNumber (-u⁻¹) (2 * k + l)) =
      if k = 0 then
        1 + u + u ^ 2 * frobeniusEulerNumber (-u) (n₁ + n₂)
      else
        ∑ l ∈ range (2 * k + 1), ((2 * k).choose l : K) * (-1 : K) ^ (2 * k + l) *
          (1 + u + u ^ 2 * frobeniusEulerNumber (-u) (n₁ + n₂ - l)) := by
  have h3 := theorem_three_frobeniusEuler_bernstein_identity (K := K) hp2 hu hsum
  have hlhs :
      (∑ l ∈ range (n₁ + n₂ - 2 * k + 1),
          ((n₁ + n₂ - 2 * k).choose l : K) * (-1 : K) ^ l *
            frobeniusEulerNumber (-u⁻¹) (2 * k + l)) =
        ∑ l ∈ range (n₁ + n₂ - 2 * k + 1),
          ((n₁ + n₂ - 2 * k).choose l : K) * (-1 : K) ^ l *
            frobeniusEulerNumber (-u⁻¹) (l + 2 * k) :=
    sum_congr rfl fun l _ ↦ by rw [add_comm (2 * k) l]
  rw [hlhs, h3]
  by_cases hk : k = 0 <;> simp [hk]

end DoubleBernstein

/-! ### 5. Product of $s \ge 2$ Bernstein polynomials (Theorem 5, Eq. (3.6), and Corollary 3) -/

section MultiBernstein

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

private lemma bernstein_prod_eval {R : Type*} [CommRing R] {s : ℕ} (n : Fin s → ℕ) (k : ℕ)
    (hle : ∀ i : Fin s, k ≤ n i) (x : R) :
    (∏ i : Fin s, (bernsteinPolynomial R (n i) k).eval x) =
      (∏ i : Fin s, ((n i).choose k : R)) * x ^ (s * k) *
        (1 - x) ^ ((∑ i : Fin s, n i) - s * k) := by
  simp_rw [eq_nine_bernstein_def, mul_assoc]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum]
  have hsk : (∑ _ : Fin s, k) = s * k := by simp
  have hsub : (∑ i : Fin s, (n i - k)) = (∑ i : Fin s, n i) - s * k := by
    have hadd : (∑ i : Fin s, (n i - k)) + (∑ _ : Fin s, k) = ∑ i : Fin s, n i := by
      rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
    omega
  rw [hsk, hsub]

/-- **Theorem 5** (`main.tex:675-703`, repaired): for $s, n_1, \dots, n_s, k \in \mathbb{N}$ with
$\sum_{i=1}^s n_i > s k$,
$\int_{\mathbb{Z}_p} \bigl(\prod_{i=1}^s B_{k, n_i}(\eta)\bigr) u^\eta\, d\mu_{-1}(\eta)$
equals $2 + \frac{2 u^2}{u + 1} H_{\sum_i n_i}(-u)$ when $k = 0$, and
$\bigl(\prod_{i=1}^s \binom{n_i}{k}\bigr) \sum_{l=0}^{s k} \binom{s k}{l} (-1)^{s k + l}
\bigl(2 + \frac{2 u^2}{u + 1} H_{\sum_i n_i - l}(-u)\bigr)$ when $k \ne 0$. -/
theorem theorem_five_fermionicIntegral_padicQPow_bernstein_prod (hp2 : p ≠ 2) {u : K}
    (hu : ‖u - 1‖ < 1) {s : ℕ} (n : Fin s → ℕ) (k : ℕ)
    (hsum : s * k < ∑ i : Fin s, n i) :
    fermionicIntegral p hp2 (K := K) (padicQPowBernsteinProd p u hu n k) =
      if k = 0 then
        2 + ((2 * u ^ 2) / (u + 1)) * frobeniusEulerNumber (-u) (∑ i : Fin s, n i)
      else
        (∏ i : Fin s, ((n i).choose k : K)) *
          ∑ l ∈ range (s * k + 1), ((s * k).choose l : K) * (-1 : K) ^ (s * k + l) *
            (2 + ((2 * u ^ 2) / (u + 1)) * frobeniusEulerNumber (-u) ((∑ i : Fin s, n i) - l)) := by
  by_cases hle : ∀ i : Fin s, k ≤ n i
  · have hexp : padicQPowBernsteinProd p u hu n k =
        ∑ l ∈ range (s * k + 1),
          ((∏ i : Fin s, ((n i).choose k : K)) * ((s * k).choose l : K) *
            (-1 : K) ^ (s * k + l)) •
            padicQPowOneSubPow p u hu ((∑ i : Fin s, n i) - l) := by
      ext η
      simp only [padicQPowBernsteinProd_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
        smul_eq_mul, padicQPowOneSubPow_apply]
      rw [bernstein_prod_eval n k hle (TauCeti.padicIntAlgebraMap p K η)]
      have h1 := congrArg
        (((∏ i : Fin s, ((n i).choose k : K)) * padicQPow p u hu η) * ·)
        (pow_mul_one_sub_pow_expand_one_sub (TauCeti.padicIntAlgebraMap p K η) hsum.le)
      rw [Finset.mul_sum] at h1
      calc padicQPow p u hu η *
              ((∏ i : Fin s, ((n i).choose k : K)) *
                (TauCeti.padicIntAlgebraMap p K η) ^ (s * k) *
                (1 - TauCeti.padicIntAlgebraMap p K η) ^ ((∑ i : Fin s, n i) - s * k))
        _ = ((∏ i : Fin s, ((n i).choose k : K)) * padicQPow p u hu η) *
              ((TauCeti.padicIntAlgebraMap p K η) ^ (s * k) *
                (1 - TauCeti.padicIntAlgebraMap p K η) ^ ((∑ i : Fin s, n i) - s * k)) := by ring
        _ = ∑ l ∈ range (s * k + 1),
              ((∏ i : Fin s, ((n i).choose k : K)) * padicQPow p u hu η) *
                (((s * k).choose l : K) * (-1 : K) ^ (s * k + l) *
                  (1 - TauCeti.padicIntAlgebraMap p K η) ^ ((∑ i : Fin s, n i) - l)) := h1
        _ = ∑ l ∈ range (s * k + 1),
              (∏ i : Fin s, ((n i).choose k : K)) * ((s * k).choose l : K) *
                (-1 : K) ^ (s * k + l) *
                (padicQPow p u hu η *
                  (1 - TauCeti.padicIntAlgebraMap p K η) ^ ((∑ i : Fin s, n i) - l)) := by
            refine sum_congr rfl fun l _ ↦ by ring
    have hmain : fermionicIntegral p hp2 (K := K) (padicQPowBernsteinProd p u hu n k) =
        (∏ i : Fin s, ((n i).choose k : K)) *
          ∑ l ∈ range (s * k + 1), ((s * k).choose l : K) * (-1 : K) ^ (s * k + l) *
            (2 + ((2 * u ^ 2) / (u + 1)) *
              frobeniusEulerNumber (-u) ((∑ i : Fin s, n i) - l)) := by
      rw [hexp, map_sum, Finset.mul_sum]
      refine sum_congr rfl fun l hl ↦ ?_
      have hlk : l ≤ s * k := Nat.lt_succ_iff.mp (mem_range.mp hl)
      have hnl : 1 ≤ (∑ i : Fin s, n i) - l := by omega
      rw [map_smul, smul_eq_mul,
        (eq_eight_corollary_one_fermionicIntegral_padicQPow_one_sub_pow hp2 hu hnl).1]
      ring
    rw [hmain]
    split_ifs with hk0
    · subst hk0; simp
    · rfl
  · push Not at hle
    rcases hle with ⟨i₀, hi₀⟩
    have hk0 : k ≠ 0 := by omega
    have hzero : padicQPowBernsteinProd p u hu n k = 0 := by
      ext η
      simp only [padicQPowBernsteinProd_apply, ContinuousMap.zero_apply]
      have hp0 : (∏ i : Fin s, (bernsteinPolynomial K (n i) k).eval
          (TauCeti.padicIntAlgebraMap p K η)) = 0 :=
        Finset.prod_eq_zero (mem_univ i₀) (by simp [bernsteinPolynomial.eq_zero_of_lt K hi₀])
      rw [hp0, mul_zero]
    rw [hzero, map_zero]
    split_ifs with hk0'
    · exact absurd hk0' hk0
    · simp [Nat.choose_eq_zero_of_lt hi₀, Finset.prod_eq_zero (mem_univ i₀)]

/-- **Eq. (3.6)** (`main.tex:707-726`, label: `equation 17`): for
$s, n_1, \dots, n_s, k \in \mathbb{N}$,
$\int_{\mathbb{Z}_p} \bigl(\prod_{i=1}^s B_{k, n_i}(\eta)\bigr) u^\eta\, d\mu_{-1}(\eta) =
\frac{2}{u + 1} \bigl(\prod_{i=1}^s \binom{n_i}{k}\bigr)
\sum_{l=0}^{\sum_i n_i - s k} \binom{\sum_i (n_i - k)}{l} (-1)^l H_{s k + l}(-u^{-1})$. -/
theorem eq_seventeen_fermionicIntegral_padicQPow_bernstein_prod (hp2 : p ≠ 2) {u : K}
    (hu : ‖u - 1‖ < 1) {s : ℕ} (n : Fin s → ℕ) (k : ℕ) :
    fermionicIntegral p hp2 (K := K) (padicQPowBernsteinProd p u hu n k) =
      (2 / (u + 1)) * (∏ i : Fin s, ((n i).choose k : K)) *
        ∑ l ∈ range ((∑ i : Fin s, n i) - s * k + 1),
          ((∑ i : Fin s, (n i - k)).choose l : K) * (-1 : K) ^ l *
            frobeniusEulerNumber (-u⁻¹) (s * k + l) := by
  by_cases hle : ∀ i : Fin s, k ≤ n i
  · have hsub : (∑ i : Fin s, (n i - k)) = (∑ i : Fin s, n i) - s * k := by
      have hadd : (∑ i : Fin s, (n i - k)) + (∑ _ : Fin s, k) = ∑ i : Fin s, n i := by
        rw [← Finset.sum_add_distrib]
        refine sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
      simp at hadd
      omega
    rw [hsub]
    have hexp : padicQPowBernsteinProd p u hu n k =
        ∑ l ∈ range ((∑ i : Fin s, n i) - s * k + 1),
          ((∏ i : Fin s, ((n i).choose k : K)) *
            (((∑ i : Fin s, n i) - s * k).choose l : K) * (-1 : K) ^ l) •
            padicQPowMonomial p u hu (s * k + l) := by
      ext η
      simp only [padicQPowBernsteinProd_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
        smul_eq_mul, padicQPowMonomial_apply]
      rw [bernstein_prod_eval n k hle (TauCeti.padicIntAlgebraMap p K η)]
      have h1 := congrArg
        (((∏ i : Fin s, ((n i).choose k : K)) * padicQPow p u hu η) * ·)
        (pow_mul_one_sub_pow_expand_pow (TauCeti.padicIntAlgebraMap p K η)
          (s * k) ((∑ i : Fin s, n i) - s * k))
      rw [Finset.mul_sum] at h1
      calc padicQPow p u hu η *
              ((∏ i : Fin s, ((n i).choose k : K)) *
                (TauCeti.padicIntAlgebraMap p K η) ^ (s * k) *
                (1 - TauCeti.padicIntAlgebraMap p K η) ^ ((∑ i : Fin s, n i) - s * k))
        _ = ((∏ i : Fin s, ((n i).choose k : K)) * padicQPow p u hu η) *
              ((TauCeti.padicIntAlgebraMap p K η) ^ (s * k) *
                (1 - TauCeti.padicIntAlgebraMap p K η) ^ ((∑ i : Fin s, n i) - s * k)) := by ring
        _ = ∑ l ∈ range ((∑ i : Fin s, n i) - s * k + 1),
              ((∏ i : Fin s, ((n i).choose k : K)) * padicQPow p u hu η) *
                ((((∑ i : Fin s, n i) - s * k).choose l : K) * (-1 : K) ^ l *
                  (TauCeti.padicIntAlgebraMap p K η) ^ (s * k + l)) := h1
        _ = ∑ l ∈ range ((∑ i : Fin s, n i) - s * k + 1),
              (∏ i : Fin s, ((n i).choose k : K)) *
                (((∑ i : Fin s, n i) - s * k).choose l : K) * (-1 : K) ^ l *
                (padicQPow p u hu η * (TauCeti.padicIntAlgebraMap p K η) ^ (s * k + l)) := by
            refine sum_congr rfl fun l _ ↦ by ring
    rw [hexp, map_sum, Finset.mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_eq_mul, fermionicIntegral_padicQPow_mul_pow hp2 hu (s * k + l)]
    ring
  · push Not at hle
    rcases hle with ⟨i₀, hi₀⟩
    have hzero : padicQPowBernsteinProd p u hu n k = 0 := by
      ext η
      simp only [padicQPowBernsteinProd_apply, ContinuousMap.zero_apply]
      have hp0 : (∏ i : Fin s, (bernsteinPolynomial K (n i) k).eval
          (TauCeti.padicIntAlgebraMap p K η)) = 0 :=
        Finset.prod_eq_zero (mem_univ i₀) (by simp [bernsteinPolynomial.eq_zero_of_lt K hi₀])
      rw [hp0, mul_zero]
    rw [hzero, map_zero]
    simp [Nat.choose_eq_zero_of_lt hi₀, Finset.prod_eq_zero (mem_univ i₀)]

/-- **Corollary 3** (`main.tex:731-752`, repaired): for $s, n_1, \dots, n_s, k \in \mathbb{N}$ with
$\sum_{i=1}^s n_i > s k$ (writing $\sum_i (n_i - k)$ over $\mathbb{Z}$ as $\sum_i n_i - s k$
to avoid `Nat.sub` truncation),
$\sum_{l=0}^{\sum_i n_i - s k} \binom{\sum_i n_i - s k}{l} (-1)^l H_{s k + l}(-u^{-1})$
equals $1 + u + u^2 H_{\sum_i n_i}(-u)$ when $k = 0$, and
$\sum_{l=0}^{s k} \binom{s k}{l} (-1)^{s k + l}\bigl(1 + u + u^2 H_{\sum_i n_i - l}(-u)\bigr)$
when $k \ne 0$. -/
theorem corollary_three_frobeniusEuler_bernstein_prod (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1)
    {s : ℕ} (n : Fin s → ℕ) (k : ℕ) (hsum : s * k < ∑ i : Fin s, n i) :
    (∑ l ∈ range ((∑ i : Fin s, n i) - s * k + 1),
        (((∑ i : Fin s, n i) - s * k).choose l : K) * (-1 : K) ^ l *
          frobeniusEulerNumber (-u⁻¹) (s * k + l)) =
      if k = 0 then
        1 + u + u ^ 2 * frobeniusEulerNumber (-u) (∑ i : Fin s, n i)
      else
        ∑ l ∈ range (s * k + 1), ((s * k).choose l : K) * (-1 : K) ^ (s * k + l) *
          (1 + u + u ^ 2 * frobeniusEulerNumber (-u) ((∑ i : Fin s, n i) - l)) := by
  have hs0 : s ≠ 0 := by
    intro hs
    subst hs
    simp at hsum
  have h3 := theorem_three_frobeniusEuler_bernstein_identity (K := K) hp2 hu hsum
  have hlhs :
      (∑ l ∈ range ((∑ i : Fin s, n i) - s * k + 1),
          (((∑ i : Fin s, n i) - s * k).choose l : K) * (-1 : K) ^ l *
            frobeniusEulerNumber (-u⁻¹) (s * k + l)) =
        ∑ l ∈ range ((∑ i : Fin s, n i) - s * k + 1),
          (((∑ i : Fin s, n i) - s * k).choose l : K) * (-1 : K) ^ l *
            frobeniusEulerNumber (-u⁻¹) (l + s * k) :=
    sum_congr rfl fun l _ ↦ by rw [add_comm (s * k) l]
  rw [hlhs, h3]
  by_cases hk : k = 0 <;> simp [hk, hs0]

/-- Rescaled form of **Corollary 3** (`main.tex:731-752`, matching the cleared-denominator layout of
`main.tex:744-750`): multiplying by $u^{-2}$ yields $u^{-2} + u^{-1} + H_{\sum_i n_i}(-u)$ for
$k = 0$ and
$\sum_{l=0}^{s k} \binom{s k}{l} (-1)^{s k + l}\bigl(u^{-2} + u^{-1} +
H_{\sum_i n_i - l}(-u)\bigr)$ for $k \ne 0$. -/
theorem corollary_three_frobeniusEuler_bernstein_prod_rescaled (hp2 : p ≠ 2) {u : K}
    (hu : ‖u - 1‖ < 1) {s : ℕ} (n : Fin s → ℕ) (k : ℕ) (hsum : s * k < ∑ i : Fin s, n i) :
    u⁻¹ ^ 2 * (∑ l ∈ range ((∑ i : Fin s, n i) - s * k + 1),
        (((∑ i : Fin s, n i) - s * k).choose l : K) * (-1 : K) ^ l *
          frobeniusEulerNumber (-u⁻¹) (s * k + l)) =
      if k = 0 then
        u⁻¹ ^ 2 + u⁻¹ + frobeniusEulerNumber (-u) (∑ i : Fin s, n i)
      else
        ∑ l ∈ range (s * k + 1), ((s * k).choose l : K) * (-1 : K) ^ (s * k + l) *
          (u⁻¹ ^ 2 + u⁻¹ + frobeniusEulerNumber (-u) ((∑ i : Fin s, n i) - l)) := by
  have hu0 : u ≠ 0 := ne_zero_of_norm_sub_one_lt_one hu
  rw [corollary_three_frobeniusEuler_bernstein_prod hp2 hu n k hsum]
  have hterm : ∀ m : ℕ,
      u⁻¹ ^ 2 * (1 + u + u ^ 2 * frobeniusEulerNumber (-u) m) =
        u⁻¹ ^ 2 + u⁻¹ + frobeniusEulerNumber (-u) m := fun m ↦ by
    field_simp [hu0]
  split_ifs with hk0
  · exact hterm _
  · rw [Finset.mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [← hterm ((∑ i : Fin s, n i) - l)]
    ring

end MultiBernstein

/-! ### 6. $3$-adic witnesses and source-statement counterexamples on $\mathbb{Q}_3$ -/

section WitnessesAndErrata

/-- Non-vacuity witness for **Theorem 3** on $\mathbb{Q}_3$ ($p = 3, u = 4, n = 1, k = 0$):
both sides equal $9 / 5$. -/
theorem witness_theorem_three_padic_three :
    (∑ l ∈ range 2, ((1 : ℕ).choose l : ℚ_[3]) * (-1 : ℚ_[3]) ^ l *
        frobeniusEulerNumber (-(4 : ℚ_[3])⁻¹) (l + 0)) = 9 / 5 ∧
      1 + (4 : ℚ_[3]) + (4 : ℚ_[3]) ^ 2 * frobeniusEulerNumber (-(4 : ℚ_[3])) 1 = 9 / 5 := by
  have h1 : frobeniusEulerNumber (-(4 : ℚ_[3])⁻¹) 1 = -4 / 5 := by
    rw [frobeniusEulerNumber_one]; norm_num
  have h2 : frobeniusEulerNumber (-(4 : ℚ_[3])) 1 = -1 / 5 := by
    rw [frobeniusEulerNumber_one]; norm_num
  refine ⟨?_, ?_⟩
  · simp [sum_range_succ, h1]; norm_num
  · rw [h2]; norm_num

/-- Counterexample to printed Theorem 3 (lines 505--515) on $\mathbb{Q}_3$
($p = 3, u = 4, n = 1, k = 0$):
$\sum_{l=0}^1 \binom{1}{l} (-1)^l H_l(-4^{-1}) = \frac{9}{5} \ne \frac{6}{5} =
1 + 4^{-1} + 4^{-2} H_1(-4^{-1})$ (also witnessing the $k$-cancelled Corollary 2 discrepancy
at $n_1 = 1, n_2 = 0, k = 0$). -/
theorem counterexample_theorem_three :
    (∑ l ∈ range 2, ((1 : ℕ).choose l : ℚ_[3]) * (-1 : ℚ_[3]) ^ l *
        frobeniusEulerNumber (-(4 : ℚ_[3])⁻¹) (l + 0)) = 9 / 5 ∧
      1 + (4 : ℚ_[3])⁻¹ + (4 : ℚ_[3])⁻¹ ^ 2 * frobeniusEulerNumber (-(4 : ℚ_[3])⁻¹) 1 = 6 / 5 ∧
      (∑ l ∈ range 2, ((1 : ℕ).choose l : ℚ_[3]) * (-1 : ℚ_[3]) ^ l *
          frobeniusEulerNumber (-(4 : ℚ_[3])⁻¹) (l + 0)) ≠
        1 + (4 : ℚ_[3])⁻¹ + (4 : ℚ_[3])⁻¹ ^ 2 * frobeniusEulerNumber (-(4 : ℚ_[3])⁻¹) 1 := by
  have h1 : frobeniusEulerNumber (-(4 : ℚ_[3])⁻¹) 1 = -4 / 5 := by
    rw [frobeniusEulerNumber_one]; norm_num
  have hrhs : 1 + (4 : ℚ_[3])⁻¹ + (4 : ℚ_[3])⁻¹ ^ 2 * frobeniusEulerNumber (-(4 : ℚ_[3])⁻¹) 1 =
      6 / 5 := by
    rw [h1]; norm_num
  exact ⟨witness_theorem_three_padic_three.1, hrhs, fun h ↦ by
    rw [witness_theorem_three_padic_three.1, hrhs] at h
    apply (by norm_num : (9 : ℚ_[3]) ≠ 6)
    linear_combination 5 * h⟩

/-- Counterexample to printed Theorem 4 (lines 553--575) on $\mathbb{Q}_3$
($p = 3, u = 4, n_1 = 1, n_2 = 0, k = 0$): Theorem 4's printed LHS equals $18 / 25 \ne 81 / 170$
(the $k$-cancelled Corollary 2 discrepancy $9 / 5 \ne 6 / 5$ is proved in
`counterexample_theorem_three`). -/
theorem counterexample_theorem_four_and_corollary_two :
    fermionicIntegral 3 (by decide) (K := ℚ_[3])
        (padicQPow 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three *
          (bernsteinEval 3 1 0 * bernsteinEval 3 0 0)) = 18 / 25 ∧
      fermionicIntegral 3 (by decide) (K := ℚ_[3])
          (padicQPow 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three *
            (bernsteinEval 3 1 0 * bernsteinEval 3 0 0)) ≠
        2 / ((4 : ℚ_[3]) + 1) + 2 / ((4 : ℚ_[3]) ^ 2 + 4) +
          (2 / ((4 : ℚ_[3]) ^ 3 + 4)) * frobeniusEulerNumber (-(4 : ℚ_[3])⁻¹) 1 := by
  have h4 := theorem_four_fermionicIntegral_padicQPow_bernstein_mul (p := 3) (by decide)
    norm_four_sub_one_padic_three (n₁ := 1) (n₂ := 0) (k := 0) (by decide)
  have h1 : frobeniusEulerNumber (-(4 : ℚ_[3])) 1 = -1 / 5 := by
    rw [frobeniusEulerNumber_one]; norm_num
  have hlhs : fermionicIntegral 3 (by decide) (K := ℚ_[3])
      (padicQPow 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three *
        (bernsteinEval 3 1 0 * bernsteinEval 3 0 0)) = 18 / 25 := by
    rw [h4]; simp [h1]; norm_num
  exact ⟨hlhs, fun h ↦ by
    rw [hlhs, counterexample_eq_eight_corollary_one.2.1] at h
    apply (by norm_num : (612 : ℚ_[3]) ≠ 405)
    linear_combination 850 * h⟩

/-- Counterexample to printed Theorem 5 (lines 675--703) on $\mathbb{Q}_3$
($p = 3, u = 4, s = 2, n = (1, 0), k = 0$):
the single-$u^\eta$ integral equals $18 / 25$, whereas the double-$u^\eta$ integrand printed in
Theorem 5's display equals $66 / 289 \ne 18 / 25$. -/
theorem counterexample_theorem_five_and_corollary_three :
    fermionicIntegral 3 (by decide) (K := ℚ_[3])
        (padicQPowBernsteinProd 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three ![1, 0] 0) = 18 / 25 ∧
      fermionicIntegral 3 (by decide) (K := ℚ_[3])
        (padicQPow 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three *
          padicQPowBernsteinProd 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three ![1, 0] 0) =
        66 / 289 ∧
      fermionicIntegral 3 (by decide) (K := ℚ_[3])
          (padicQPow 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three *
            padicQPowBernsteinProd 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three ![1, 0] 0) ≠
        fermionicIntegral 3 (by decide) (K := ℚ_[3])
          (padicQPowBernsteinProd 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three ![1, 0] 0) := by
  have h5 := theorem_five_fermionicIntegral_padicQPow_bernstein_prod (p := 3) (by decide)
    norm_four_sub_one_padic_three ![1, 0] 0 (by decide)
  have h1 : frobeniusEulerNumber (-(4 : ℚ_[3])) 1 = -1 / 5 := by
    rw [frobeniusEulerNumber_one]; norm_num
  have hsingle : fermionicIntegral 3 (by decide) (K := ℚ_[3])
      (padicQPowBernsteinProd 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three ![1, 0] 0) = 18 / 25 := by
    rw [h5]
    simp [Fin.sum_univ_two, h1]
    norm_num
  have h4sq : ‖(4 : ℚ_[3]) ^ (2 : ℕ) - 1‖ < 1 := by
    simpa using norm_zpow_sub_one_lt_one norm_four_sub_one_padic_three 2
  have hdouble_fn :
      padicQPow 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three *
        padicQPowBernsteinProd 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three ![1, 0] 0 =
      padicQPowOneSubPow 3 ((4 : ℚ_[3]) ^ (2 : ℕ)) h4sq 1 := by
    ext η
    simp only [ContinuousMap.mul_apply, padicQPowBernsteinProd_apply, Fin.prod_univ_two,
      eq_nine_bernstein_def, padicQPowOneSubPow_apply]
    have hmul := padicQPow_mul_exp (p := 3) norm_four_sub_one_padic_three 2 (hn := h4sq) η
    rw [hmul, sq]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, tsub_zero, pow_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hdouble : fermionicIntegral 3 (by decide) (K := ℚ_[3])
      (padicQPow 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three *
        padicQPowBernsteinProd 3 (4 : ℚ_[3]) norm_four_sub_one_padic_three ![1, 0] 0) =
      66 / 289 := by
    rw [hdouble_fn, theorem_two_fermionicIntegral_padicQPow_one_sub_pow (by decide) h4sq 1,
      frobeniusEulerPoly_one, eval_add, eval_X, eval_C]
    norm_num
  exact ⟨hsingle, hdouble, fun h ↦ by
    rw [hdouble, hsingle] at h
    apply (by norm_num : (1650 : ℚ_[3]) ≠ 5202)
    linear_combination 7225 * h⟩

end WitnessesAndErrata

end Papers.arxiv_1205_6590

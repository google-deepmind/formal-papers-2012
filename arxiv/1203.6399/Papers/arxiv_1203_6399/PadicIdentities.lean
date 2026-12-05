/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Jong Jin Seo,
   "Explicit Formulas involving q-Euler Numbers and Polynomials", arXiv:1203.6399 (v1),
   https://arxiv.org/abs/1203.6399, DOI: https://doi.org/10.1155/2012/298531. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1203_6399.GeneratingFunction
public import Papers.arxiv_1203_6399.ParityIdentities

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Fermionic and Bosonic $p$-Adic $q$-Integral Identities (Section 3)

This module formalizes Section 3 (`main.tex:514-858`) of Serkan Aracı, Mehmet Acikgoz, and
Jong Jin Seo, *Explicit Formulas involving $q$-Euler Numbers and Polynomials*
(`arXiv:1203.6399v1`), integrating the polynomial identities of Sections 2 against Kim's
fermionic $p$-adic $q$-integral $\int_{\mathbb{Z}_p} f(x)\,d\mu_{-q}(x)$ and bosonic
$q$-Volkenborn integral $\int_{\mathbb{Z}_p} f(x)\,d\mu_q(x)$.

## Main declarations

- `fermionicQIntegral_qEulerPoly`, `fermionicQIntegral_pow_mul_sub_one_pow`:
  fermionic $p$-adic $q$-integral evaluations of $\widetilde{E}_{n,q}(x)$ and $x^k (x - 1)^m$.
- `theorem4_fermionic_bilinear_qEuler` (**Theorem 4**): bilinear convolution identity for
  weight-$0$ $q$-Euler numbers obtained by fermionic $q$-integration of Eq. (2.8).
- `theorem5_fermionic_parity_bilinear_qEuler` (**Theorem 5**, repaired): parity-split bilinear
  convolution identity for weight-$0$ $q$-Euler numbers obtained by fermionic $q$-integration of
  Theorem 3 (Eq. (2.15)).
- `qVolkenbornIntegral_qEulerPoly`, `qVolkenbornIntegral_pow_mul_sub_one_pow`:
  bosonic $q$-Volkenborn integral evaluations of $\widetilde{E}_{n,q}(x)$ and $x^k (x - 1)^m$.
- `theorem6_qVolkenborn_bilinear_qEuler_qBernoulli` (**Theorem 6**): mixed bilinear convolution
  identity relating weight-$0$ $q$-Euler and weight-$0$ $q$-Bernoulli numbers.
- `corollary1_qVolkenborn_parity_bilinear_qEuler_qBernoulli` (**Corollary 1**, repaired):
  parity-split mixed bilinear convolution identity for weight-$0$ $q$-Euler and $q$-Bernoulli
  numbers.
- `theorem5_printed_counterexample`, `corollary1_printed_counterexample`: concrete counterexamples
  on $\mathbb{Q}_3$ ($p = 3, q = 4, k = 1$) for Theorem 5 and $\mathbb{Q}_5$ ($p = 5, q = 6, k = 1$)
  for Corollary 1 showing that their literal printed forms do not hold.

## Source correspondence

- `main.tex` (Section 3):
  - Intermediate evaluations $I_1, I_2$ (`main.tex:535-566`):
    `fermionicQIntegral_pow_mul_sub_one_pow`, `fermionicQIntegral_qEulerPoly`.
  - Theorem 4 (`main.tex:570-584`): `theorem4_fermionic_bilinear_qEuler`.
  - Theorem 5 (`main.tex:670-694`): `theorem5_fermionic_parity_bilinear_qEuler` (repaired;
    literal printed form shown not to hold in `theorem5_printed_counterexample`).
  - Theorem 6 (`main.tex:733-747`): `theorem6_qVolkenborn_bilinear_qEuler_qBernoulli`.
  - Corollary 1 (`main.tex:832-857`): `corollary1_qVolkenborn_parity_bilinear_qEuler_qBernoulli`
    (repaired; literal printed form shown not to hold in `corollary1_printed_counterexample`).

## Formalization notes

- **Theorem 5** (`main.tex:670-694`): inherits the two typographical slips of Theorem 3 (Eq. (2.15))
  together with one dummy-index slip in the third term (`[k/2]` instead of `[(k+1)/2]` in the
  second sum, dummy index `j` instead of `l` in the first inner sum of the third term, and upper
  limit `2k - 2j + 1` with index `2k - 2j - l + 1` instead of `2k - 2j - 1` with index
  `2k - 2j - 1 - l`). Verified not to hold as literally printed on $\mathbb{Q}_3$ at
  $p = 3, q = 4, k = 1$ in `theorem5_printed_counterexample`.
- **Theorem 6 & Corollary 1** (`main.tex:733-747`, `main.tex:832-857`): assume the bosonic
  $q$-Volkenborn convergence disc $\lVert 1 - q \rVert < p^{-1/(p-1)}$ (`Padic.expRadius p`).
  Corollary 1 also inherits the same three typographical slips as Theorem 5; verified not to hold
  as literally printed on $\mathbb{Q}_5$ at $p = 5, q = 6, k = 1$ in
  `corollary1_printed_counterexample`. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1203_6399

open Filter Topology Finset
open PaperLib
open scoped Polynomial

/-! ### 1. Fermionic $p$-adic $q$-integral evaluations and Theorems 4–5 -/

section FermionicIdentities

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma ne_zero_of_norm_sub_one_lt_one {q : K} (hq : ‖q - 1‖ < 1) : q ≠ 0 := by
  rintro rfl
  simp at hq

omit [CompleteSpace K] in
private lemma one_add_ne_zero_of_norm_sub_one_lt_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) :
    1 + q ≠ 0 := by
  have hq0 := ne_zero_of_norm_sub_one_lt_one hq
  have hne := PadicInt.neg_inv_ne_one hp2 hq
  intro h1q
  apply hne
  have hq_eq : q = -1 := by linear_combination h1q
  rw [hq_eq]
  norm_num

/-- Fermionic $p$-adic $q$-integral of the $n$-th weight-$0$ $q$-Euler polynomial:
$$\int_{\mathbb{Z}_p} \widetilde{E}_{n,q}(y) \, d\mu_{-q}(y) =
\sum_{l=0}^n \binom{n}{l} \widetilde{E}_{n-l,q} \widetilde{E}_{l,q}.$$ -/
theorem fermionicQIntegral_qEulerPoly (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (n : ℕ) :
    PadicInt.fermionicQIntegral p hp2 q hq
        ⟨fun y : ℤ_[p] ↦ (qEulerPoly q n).eval (TauCeti.padicIntAlgebraMap p K y), by fun_prop⟩ =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : K) * qEulerNumber q (n - l) * qEulerNumber q l := by
  have hfun :
      (⟨fun y : ℤ_[p] ↦ (qEulerPoly q n).eval (TauCeti.padicIntAlgebraMap p K y),
          by fun_prop⟩ : C(ℤ_[p], K)) =
        ∑ l ∈ Finset.range (n + 1),
          ((n.choose l : K) * qEulerNumber q (n - l)) •
            (⟨fun y : ℤ_[p] ↦ TauCeti.padicIntAlgebraMap p K y ^ l, by fun_prop⟩ :
              C(ℤ_[p], K)) := by
    ext y
    simp only [ContinuousMap.coe_mk, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, qEulerPoly_eval_eq_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hfun, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, fermionicQIntegral_pow_eq_qEulerNumber hp2 hq l]

/-- Fermionic $p$-adic $q$-integral of $y^k (y - 1)^m$:
$$\int_{\mathbb{Z}_p} y^k (y - 1)^m \, d\mu_{-q}(y) =
\sum_{l=0}^m \binom{m}{l} (-1)^{m-l} \widetilde{E}_{k+l,q}.$$ -/
theorem fermionicQIntegral_pow_mul_sub_one_pow (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k m : ℕ) :
    PadicInt.fermionicQIntegral p hp2 q hq
        ⟨fun y : ℤ_[p] ↦
          TauCeti.padicIntAlgebraMap p K y ^ k * (TauCeti.padicIntAlgebraMap p K y - 1) ^ m,
          by fun_prop⟩ =
      ∑ l ∈ Finset.range (m + 1),
        (m.choose l : K) * (-1 : K) ^ (m - l) * qEulerNumber q (k + l) := by
  have hfun :
      (⟨fun y : ℤ_[p] ↦
          TauCeti.padicIntAlgebraMap p K y ^ k * (TauCeti.padicIntAlgebraMap p K y - 1) ^ m,
          by fun_prop⟩ : C(ℤ_[p], K)) =
        ∑ l ∈ Finset.range (m + 1),
          ((m.choose l : K) * (-1 : K) ^ (m - l)) •
            (⟨fun y : ℤ_[p] ↦ TauCeti.padicIntAlgebraMap p K y ^ (k + l), by fun_prop⟩ :
              C(ℤ_[p], K)) := by
    ext y
    simp only [ContinuousMap.coe_mk, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [pow_add]
    ring
  rw [hfun, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, fermionicQIntegral_pow_eq_qEulerNumber hp2 hq (k + l)]

/-- **Theorem 4** (`main.tex:570-584`): for all $k, m \in \mathbb{N}$, odd prime $p \neq 2$, and
$q \in K$ with $\lVert q - 1 \rVert < 1$,
$$\sum_{j=0}^{\max\{k,m\}} \left[ q \binom{k}{j} + (-1)^j \binom{m}{j} \right]
\sum_{l=0}^{k+m-j} \binom{k+m-j}{l} \widetilde{E}_{k+m-j-l,q} \widetilde{E}_{l,q} =
[2]_q \sum_{l=0}^m \binom{m}{l} (-1)^{m-l} \widetilde{E}_{k+l,q}.$$ -/
theorem theorem4_fermionic_bilinear_qEuler (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k m : ℕ) :
    ∑ j ∈ Finset.range (max k m + 1),
      (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) *
        (∑ l ∈ Finset.range (k + m - j + 1),
          ((k + m - j).choose l : K) * qEulerNumber q (k + m - j - l) * qEulerNumber q l) =
      QAnalogue.qInt q 2 *
        ∑ l ∈ Finset.range (m + 1),
          (m.choose l : K) * (-1 : K) ^ (m - l) * qEulerNumber q (k + l) := by
  have hq0 := ne_zero_of_norm_sub_one_lt_one hq
  have hq1 := one_add_ne_zero_of_norm_sub_one_lt_one hp2 hq
  let I : C(ℤ_[p], K) →L[K] K := PadicInt.fermionicQIntegral p hp2 q hq
  have hlhs_fn :
      (⟨fun y : ℤ_[p] ↦
          ∑ j ∈ Finset.range (max k m + 1),
            (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) *
              (qEulerPoly q (k + m - j)).eval (TauCeti.padicIntAlgebraMap p K y),
          by fun_prop⟩ : C(ℤ_[p], K)) =
        ∑ j ∈ Finset.range (max k m + 1),
          (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) •
            (⟨fun y : ℤ_[p] ↦
              (qEulerPoly q (k + m - j)).eval (TauCeti.padicIntAlgebraMap p K y),
              by fun_prop⟩ : C(ℤ_[p], K)) := by
    ext y
    simp only [ContinuousMap.coe_mk, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hrhs_fn :
      (⟨fun y : ℤ_[p] ↦
          QAnalogue.qInt q 2 *
            (TauCeti.padicIntAlgebraMap p K y ^ k *
              (TauCeti.padicIntAlgebraMap p K y - 1) ^ m),
          by fun_prop⟩ : C(ℤ_[p], K)) =
        QAnalogue.qInt q 2 •
          (⟨fun y : ℤ_[p] ↦
            TauCeti.padicIntAlgebraMap p K y ^ k *
              (TauCeti.padicIntAlgebraMap p K y - 1) ^ m,
            by fun_prop⟩ : C(ℤ_[p], K)) := by
    ext y
    simp only [ContinuousMap.coe_mk, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  have heq_fn :
      (⟨fun y : ℤ_[p] ↦
          ∑ j ∈ Finset.range (max k m + 1),
            (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) *
              (qEulerPoly q (k + m - j)).eval (TauCeti.padicIntAlgebraMap p K y),
          by fun_prop⟩ : C(ℤ_[p], K)) =
        ⟨fun y : ℤ_[p] ↦
          QAnalogue.qInt q 2 *
            (TauCeti.padicIntAlgebraMap p K y ^ k *
              (TauCeti.padicIntAlgebraMap p K y - 1) ^ m),
          by fun_prop⟩ := by
    ext y
    simp only [ContinuousMap.coe_mk, ← mul_assoc]
    exact sum_max_choose_mul_qEulerPoly_eval hq0 hq1 (TauCeti.padicIntAlgebraMap p K y) k m
  have hint := congr_arg I heq_fn
  rw [hlhs_fn, hrhs_fn, map_sum, map_smul, smul_eq_mul,
    fermionicQIntegral_pow_mul_sub_one_pow hp2 hq k m] at hint
  refine Eq.trans ?_ hint
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, fermionicQIntegral_qEulerPoly hp2 hq (k + m - j)]

/-- **Theorem 5** (repaired, `main.tex:670-694`): for all $k \in \mathbb{N}$, odd prime $p \neq 2$,
and $q \in K$ with $\lVert q - 1 \rVert < 1$,
$$\sum_{l=0}^k \binom{k}{l} (-1)^{k-l}
\left( [2]_q \widetilde{E}_{k+l+1,q} - q \widetilde{E}_{k+l,q} \right) =
[2]_q \sum_{j=0}^{\lfloor k/2 \rfloor} \binom{k}{2j}
  \sum_{l=0}^{2k+1-2j} \binom{2k+1-2j}{l} \widetilde{E}_{2k+1-2j-l,q} \widetilde{E}_{l,q} +
\sum_{j=1}^{\lfloor (k+1)/2 \rfloor} \binom{k}{2j-1}
  \sum_{l=0}^{2k+1-2j} \binom{2k+1-2j}{l} \widetilde{E}_{2k+1-2j-l,q} \widetilde{E}_{l,q} +
(q - 1) \sum_{j=0}^{\lfloor k/2 \rfloor} \binom{k}{2j+1}
  \left( \sum_{l=0}^{2k-2j} \binom{2k-2j}{l} \widetilde{E}_{2k-2j-l,q} \widetilde{E}_{l,q} +
    \frac{1}{1 + q} \sum_{l=0}^{2k-2j-1} \binom{2k-2j-1}{l}
      \widetilde{E}_{2k-2j-1-l,q} \widetilde{E}_{l,q} \right).$$ -/
theorem theorem5_fermionic_parity_bilinear_qEuler (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) :
    ∑ l ∈ Finset.range (k + 1),
      (k.choose l : K) * (-1 : K) ^ (k - l) *
        (QAnalogue.qInt q 2 * qEulerNumber q (k + l + 1) - q * qEulerNumber q (k + l)) =
      QAnalogue.qInt q 2 *
          ∑ j ∈ Finset.range (k / 2 + 1),
            (k.choose (2 * j) : K) *
              (∑ l ∈ Finset.range (2 * k + 1 - 2 * j + 1),
                ((2 * k + 1 - 2 * j).choose l : K) *
                  qEulerNumber q (2 * k + 1 - 2 * j - l) * qEulerNumber q l) +
        ∑ j ∈ Finset.Icc 1 ((k + 1) / 2),
          (k.choose (2 * j - 1) : K) *
            (∑ l ∈ Finset.range (2 * k + 1 - 2 * j + 1),
              ((2 * k + 1 - 2 * j).choose l : K) *
                qEulerNumber q (2 * k + 1 - 2 * j - l) * qEulerNumber q l) +
        (q - 1) *
          ∑ j ∈ Finset.range (k / 2 + 1),
            (k.choose (2 * j + 1) : K) *
              ((∑ l ∈ Finset.range (2 * k - 2 * j + 1),
                  ((2 * k - 2 * j).choose l : K) *
                    qEulerNumber q (2 * k - 2 * j - l) * qEulerNumber q l) +
                (1 + q)⁻¹ *
                  (∑ l ∈ Finset.range (2 * k - 2 * j - 1 + 1),
                    ((2 * k - 2 * j - 1).choose l : K) *
                      qEulerNumber q (2 * k - 2 * j - 1 - l) * qEulerNumber q l)) := by
  have hq0 := ne_zero_of_norm_sub_one_lt_one hq
  have hq1 := one_add_ne_zero_of_norm_sub_one_lt_one hp2 hq
  let I : C(ℤ_[p], K) →L[K] K := PadicInt.fermionicQIntegral p hp2 q hq
  let E : ℕ → C(ℤ_[p], K) := fun n ↦
    ⟨fun y : ℤ_[p] ↦ (qEulerPoly q n).eval (TauCeti.padicIntAlgebraMap p K y), by fun_prop⟩
  let P : ℕ → C(ℤ_[p], K) := fun n ↦
    ⟨fun y : ℤ_[p] ↦ TauCeti.padicIntAlgebraMap p K y ^ n, by fun_prop⟩
  have hE : ∀ n, I (E n) = ∑ l ∈ Finset.range (n + 1),
      (n.choose l : K) * qEulerNumber q (n - l) * qEulerNumber q l :=
    fun n ↦ fermionicQIntegral_qEulerPoly hp2 hq n
  have hP : ∀ n, I (P n) = qEulerNumber q n :=
    fun n ↦ fermionicQIntegral_pow_eq_qEulerNumber hp2 hq n
  let F_lhs : C(ℤ_[p], K) :=
    QAnalogue.qInt q 2 •
        ∑ j ∈ Finset.range (k / 2 + 1), (k.choose (2 * j) : K) • E (2 * k + 1 - 2 * j) +
      ∑ j ∈ Finset.Icc 1 ((k + 1) / 2), (k.choose (2 * j - 1) : K) • E (2 * k + 1 - 2 * j) +
      (q - 1) •
        ∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j + 1) : K) •
            (E (2 * k - 2 * j) + (1 + q)⁻¹ • E (2 * k - 2 * j - 1))
  let F_rhs : C(ℤ_[p], K) :=
    QAnalogue.qInt q 2 •
        ∑ l ∈ Finset.range (k + 1), ((k.choose l : K) * (-1 : K) ^ (k - l)) • P (k + l + 1) -
      q • ∑ l ∈ Finset.range (k + 1), ((k.choose l : K) * (-1 : K) ^ (k - l)) • P (k + l)
  have hF : F_lhs = F_rhs := by
    ext y
    have hpt := theorem3_qEulerPoly_parity_identity_eval hq0 hq1
      (TauCeti.padicIntAlgebraMap p K y) k
    simp only [F_lhs, F_rhs, E, P, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      smul_eq_mul, ContinuousMap.coe_mk]
    rw [hpt]
    set x := TauCeti.padicIntAlgebraMap p K y
    have hsub : (x - 1) ^ k = ∑ l ∈ Finset.range (k + 1),
        (k.choose l : K) * x ^ l * (-1 : K) ^ (k - l) := by
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hsub, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hp1 : x ^ (k + l + 1) = x ^ k * x ^ l * x := by rw [pow_add, pow_add, pow_one]
    have hp0 : x ^ (k + l) = x ^ k * x ^ l := by rw [pow_add]
    rw [hp1, hp0]
    ring
  have hint := congr_arg I hF
  simp only [F_lhs, F_rhs, map_add, map_sub, map_smul, map_sum, smul_eq_mul, hE, hP] at hint
  rw [Finset.mul_sum (s := Finset.range (k + 1)),
    Finset.mul_sum (s := Finset.range (k + 1)), ← Finset.sum_sub_distrib] at hint
  have hrhs_eq :
      (∑ l ∈ Finset.range (k + 1),
        (QAnalogue.qInt q 2 *
            ((k.choose l : K) * (-1 : K) ^ (k - l) * qEulerNumber q (k + l + 1)) -
          q * ((k.choose l : K) * (-1 : K) ^ (k - l) * qEulerNumber q (k + l)))) =
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : K) * (-1 : K) ^ (k - l) *
            (QAnalogue.qInt q 2 * qEulerNumber q (k + l + 1) - q * qEulerNumber q (k + l)) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hrhs_eq] at hint
  exact hint.symm

end FermionicIdentities

/-! ### 2. Bosonic $q$-Volkenborn evaluations, Theorem 6, and Corollary 1 -/

section BosonicIdentities

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma contDiffOne_padicInt_coe_pow (n : ℕ) :
    PadicInt.ContDiffOne (fun y : ℤ_[p] ↦ (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n) := by
  have hid : PadicInt.ContDiffOne (fun y : ℤ_[p] ↦ algebraMap ℚ_[p] K (y : ℚ_[p])) := by
    simpa [Algebra.smul_def, mul_comm] using PadicInt.ContDiffOne.coord_smul (p := p) (1 : K)
  exact hid.pow n

omit [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] in
private lemma norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) : ‖q - 1‖ < 1 := by
  rw [norm_sub_rev]
  exact hq.trans Padic.expRadius_lt_one

/-- Bosonic $q$-Volkenborn integral of the $n$-th weight-$0$ $q$-Euler polynomial:
$$\int_{\mathbb{Z}_p} \widetilde{E}_{n,q}(y) \, d\mu_q(y) =
\sum_{l=0}^n \binom{n}{l} \widetilde{E}_{n-l,q} \widetilde{B}_{l,q}.$$ -/
theorem qVolkenbornIntegral_qEulerPoly {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) (n : ℕ) :
    PadicInt.qVolkenbornIntegral p q
        (fun y : ℤ_[p] ↦ (qEulerPoly q n).eval (algebraMap ℚ_[p] K (y : ℚ_[p]))) =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : K) * qEulerNumber q (n - l) * qBernoulliZeroWeightNumber p q l := by
  have hcongr :
      PadicInt.qVolkenbornIntegral p q
          (fun y : ℤ_[p] ↦ (qEulerPoly q n).eval (algebraMap ℚ_[p] K (y : ℚ_[p]))) =
        PadicInt.qVolkenbornIntegral p q
          (fun y : ℤ_[p] ↦ ∑ l ∈ Finset.range (n + 1),
            ((n.choose l : K) * qEulerNumber q (n - l)) *
              (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ l) := by
    refine PadicInt.qVolkenbornIntegral_congr fun y ↦ ?_
    rw [qEulerPoly_eval_eq_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hcongr, PadicInt.qVolkenbornIntegral_finset_sum (Finset.range (n + 1)) hq
    (f := fun l (y : ℤ_[p]) ↦
      ((n.choose l : K) * qEulerNumber q (n - l)) * (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ l)
    (fun l _ ↦ (PadicInt.ContDiffOne.const _).mul (contDiffOne_padicInt_coe_pow l))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [PadicInt.qVolkenbornIntegral_const_mul hq _ (contDiffOne_padicInt_coe_pow l),
    qBernoulliZeroWeightNumber_def]

/-- Bosonic $q$-Volkenborn integral of $y^k (y - 1)^m$:
$$\int_{\mathbb{Z}_p} y^k (y - 1)^m \, d\mu_q(y) =
\sum_{l=0}^m \binom{m}{l} (-1)^{m-l} \widetilde{B}_{k+l,q}.$$ -/
theorem qVolkenbornIntegral_pow_mul_sub_one_pow {q : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    (k m : ℕ) :
    PadicInt.qVolkenbornIntegral p q
        (fun y : ℤ_[p] ↦
          (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ k *
            (algebraMap ℚ_[p] K (y : ℚ_[p]) - 1) ^ m) =
      ∑ l ∈ Finset.range (m + 1),
        (m.choose l : K) * (-1 : K) ^ (m - l) * qBernoulliZeroWeightNumber p q (k + l) := by
  have hcongr :
      PadicInt.qVolkenbornIntegral p q
          (fun y : ℤ_[p] ↦
            (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ k *
              (algebraMap ℚ_[p] K (y : ℚ_[p]) - 1) ^ m) =
        PadicInt.qVolkenbornIntegral p q
          (fun y : ℤ_[p] ↦ ∑ l ∈ Finset.range (m + 1),
            ((m.choose l : K) * (-1 : K) ^ (m - l)) *
              (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ (k + l)) := by
    refine PadicInt.qVolkenbornIntegral_congr fun y ↦ ?_
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [pow_add]
    ring
  rw [hcongr, PadicInt.qVolkenbornIntegral_finset_sum (Finset.range (m + 1)) hq
    (f := fun l (y : ℤ_[p]) ↦
      ((m.choose l : K) * (-1 : K) ^ (m - l)) * (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ (k + l))
    (fun l _ ↦ (PadicInt.ContDiffOne.const _).mul (contDiffOne_padicInt_coe_pow (k + l)))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [PadicInt.qVolkenbornIntegral_const_mul hq _ (contDiffOne_padicInt_coe_pow (k + l)),
    qBernoulliZeroWeightNumber_def]

/-- **Theorem 6** (`main.tex:733-747`): for all $k, m \in \mathbb{N}$, odd prime $p \neq 2$, and
$q \in K$ with $\lVert 1 - q \rVert < r_p$,
$$[2]_q \sum_{l=0}^m \binom{m}{l} (-1)^{m-l} \widetilde{B}_{l+k,q} =
\sum_{j=0}^{\max\{k,m\}} \left[ q \binom{k}{j} + (-1)^j \binom{m}{j} \right]
  \sum_{l=0}^{k+m-j} \binom{k+m-j}{l}
    \widetilde{E}_{k+m-j-l,q} \widetilde{B}_{l,q}.$$ -/
theorem theorem6_qVolkenborn_bilinear_qEuler_qBernoulli (hp2 : p ≠ 2) {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) (k m : ℕ) :
    QAnalogue.qInt q 2 *
        ∑ l ∈ Finset.range (m + 1),
          (m.choose l : K) * (-1 : K) ^ (m - l) * qBernoulliZeroWeightNumber p q (l + k) =
      ∑ j ∈ Finset.range (max k m + 1),
        (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) *
          (∑ l ∈ Finset.range (k + m - j + 1),
            ((k + m - j).choose l : K) * qEulerNumber q (k + m - j - l) *
              qBernoulliZeroWeightNumber p q l) := by
  have hq' := norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hq
  have hq0 := ne_zero_of_norm_sub_one_lt_one hq'
  have hq1 := one_add_ne_zero_of_norm_sub_one_lt_one hp2 hq'
  have hc1_poly : ∀ n : ℕ,
      PadicInt.ContDiffOne (fun y : ℤ_[p] ↦
        (qEulerPoly q n).eval (algebraMap ℚ_[p] K (y : ℚ_[p]))) := by
    intro n
    simpa only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      Algebra.algebraMap_self, Polynomial.map_id] using
      PadicInt.ContDiffOne.aeval_polynomial (p := p) (qEulerPoly q n)
  have hc1_term : ∀ j ∈ Finset.range (max k m + 1),
      PadicInt.ContDiffOne (fun y : ℤ_[p] ↦
        (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) *
          (qEulerPoly q (k + m - j)).eval (algebraMap ℚ_[p] K (y : ℚ_[p]))) :=
    fun j _ ↦ (PadicInt.ContDiffOne.const _).mul (hc1_poly (k + m - j))
  have hc1_id : PadicInt.ContDiffOne (fun y : ℤ_[p] ↦ algebraMap ℚ_[p] K (y : ℚ_[p])) := by
    simpa [Algebra.smul_def, mul_comm] using PadicInt.ContDiffOne.coord_smul (p := p) (1 : K)
  have hc1_rhs :
      PadicInt.ContDiffOne (fun y : ℤ_[p] ↦
        (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ k *
          (algebraMap ℚ_[p] K (y : ℚ_[p]) - 1) ^ m) :=
    (contDiffOne_padicInt_coe_pow (p := p) k).mul
      ((hc1_id.sub (PadicInt.ContDiffOne.const (p := p) (1 : K))).pow m)
  have hlhs_int :
      PadicInt.qVolkenbornIntegral p q
          (fun y : ℤ_[p] ↦
            ∑ j ∈ Finset.range (max k m + 1),
              (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) *
                (qEulerPoly q (k + m - j)).eval (algebraMap ℚ_[p] K (y : ℚ_[p]))) =
        ∑ j ∈ Finset.range (max k m + 1),
          (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) *
            (∑ l ∈ Finset.range (k + m - j + 1),
              ((k + m - j).choose l : K) * qEulerNumber q (k + m - j - l) *
                qBernoulliZeroWeightNumber p q l) := by
    rw [PadicInt.qVolkenbornIntegral_finset_sum (Finset.range (max k m + 1)) hq hc1_term]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PadicInt.qVolkenbornIntegral_const_mul hq _ (hc1_poly (k + m - j)),
      qVolkenbornIntegral_qEulerPoly hq (k + m - j)]
  have hrhs_int :
      PadicInt.qVolkenbornIntegral p q
          (fun y : ℤ_[p] ↦
            QAnalogue.qInt q 2 *
              ((algebraMap ℚ_[p] K (y : ℚ_[p])) ^ k *
                (algebraMap ℚ_[p] K (y : ℚ_[p]) - 1) ^ m)) =
        QAnalogue.qInt q 2 *
          ∑ l ∈ Finset.range (m + 1),
            (m.choose l : K) * (-1 : K) ^ (m - l) * qBernoulliZeroWeightNumber p q (l + k) := by
    rw [PadicInt.qVolkenbornIntegral_const_mul hq _ hc1_rhs,
      qVolkenbornIntegral_pow_mul_sub_one_pow hq k m]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Nat.add_comm l k]
  have hcongr :
      PadicInt.qVolkenbornIntegral p q
          (fun y : ℤ_[p] ↦
            ∑ j ∈ Finset.range (max k m + 1),
              (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) *
                (qEulerPoly q (k + m - j)).eval (algebraMap ℚ_[p] K (y : ℚ_[p]))) =
        PadicInt.qVolkenbornIntegral p q
          (fun y : ℤ_[p] ↦
            QAnalogue.qInt q 2 *
              ((algebraMap ℚ_[p] K (y : ℚ_[p])) ^ k *
                (algebraMap ℚ_[p] K (y : ℚ_[p]) - 1) ^ m)) := by
    refine PadicInt.qVolkenbornIntegral_congr fun y ↦ ?_
    rw [← mul_assoc]
    exact sum_max_choose_mul_qEulerPoly_eval hq0 hq1 (algebraMap ℚ_[p] K (y : ℚ_[p])) k m
  rw [← hrhs_int, ← hlhs_int, hcongr]

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma contDiffOne_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℤ_[p] → K}
    (hf : ∀ i ∈ s, PadicInt.ContDiffOne (f i)) :
    PadicInt.ContDiffOne (fun y : ℤ_[p] ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using PadicInt.ContDiffOne.const (p := p) (0 : K)
  | @insert a s ha ih =>
    have heq : (fun y : ℤ_[p] ↦ ∑ i ∈ insert a s, f i y) =
        fun y : ℤ_[p] ↦ f a y + ∑ i ∈ s, f i y := by
      ext y
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Corollary 1** (repaired, `main.tex:832-857`): for all $k \in \mathbb{N}$, odd prime
$p \neq 2$, and $q \in K$ with $\lVert 1 - q \rVert < r_p$,
$$\sum_{l=0}^k \binom{k}{l} (-1)^{k-l}
\left( [2]_q \widetilde{B}_{k+l+1,q} - q \widetilde{B}_{k+l,q} \right) =
[2]_q \sum_{j=0}^{\lfloor k/2 \rfloor} \binom{k}{2j}
  \sum_{l=0}^{2k+1-2j} \binom{2k+1-2j}{l}
    \widetilde{E}_{2k+1-2j-l,q} \widetilde{B}_{l,q} +
\sum_{j=1}^{\lfloor (k+1)/2 \rfloor} \binom{k}{2j-1}
  \sum_{l=0}^{2k+1-2j} \binom{2k+1-2j}{l}
    \widetilde{E}_{2k+1-2j-l,q} \widetilde{B}_{l,q} +
(q - 1) \sum_{j=0}^{\lfloor k/2 \rfloor} \binom{k}{2j+1}
  \left( \sum_{l=0}^{2k-2j} \binom{2k-2j}{l}
    \widetilde{E}_{2k-2j-l,q} \widetilde{B}_{l,q} +
    \frac{1}{1 + q} \sum_{l=0}^{2k-2j-1} \binom{2k-2j-1}{l}
      \widetilde{E}_{2k-2j-1-l,q} \widetilde{B}_{l,q} \right).$$ -/
theorem corollary1_qVolkenborn_parity_bilinear_qEuler_qBernoulli (hp2 : p ≠ 2) {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) (k : ℕ) :
    ∑ l ∈ Finset.range (k + 1),
      (k.choose l : K) * (-1 : K) ^ (k - l) *
        (QAnalogue.qInt q 2 * qBernoulliZeroWeightNumber p q (k + l + 1) -
          q * qBernoulliZeroWeightNumber p q (k + l)) =
      QAnalogue.qInt q 2 *
          ∑ j ∈ Finset.range (k / 2 + 1),
            (k.choose (2 * j) : K) *
              (∑ l ∈ Finset.range (2 * k + 1 - 2 * j + 1),
                ((2 * k + 1 - 2 * j).choose l : K) *
                  qEulerNumber q (2 * k + 1 - 2 * j - l) *
                  qBernoulliZeroWeightNumber p q l) +
        ∑ j ∈ Finset.Icc 1 ((k + 1) / 2),
          (k.choose (2 * j - 1) : K) *
            (∑ l ∈ Finset.range (2 * k + 1 - 2 * j + 1),
              ((2 * k + 1 - 2 * j).choose l : K) *
                qEulerNumber q (2 * k + 1 - 2 * j - l) *
                qBernoulliZeroWeightNumber p q l) +
        (q - 1) *
          ∑ j ∈ Finset.range (k / 2 + 1),
            (k.choose (2 * j + 1) : K) *
              ((∑ l ∈ Finset.range (2 * k - 2 * j + 1),
                  ((2 * k - 2 * j).choose l : K) *
                    qEulerNumber q (2 * k - 2 * j - l) *
                    qBernoulliZeroWeightNumber p q l) +
                (1 + q)⁻¹ *
                  (∑ l ∈ Finset.range (2 * k - 2 * j - 1 + 1),
                    ((2 * k - 2 * j - 1).choose l : K) *
                      qEulerNumber q (2 * k - 2 * j - 1 - l) *
                      qBernoulliZeroWeightNumber p q l)) := by
  have hq' := norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hq
  have hq0 := ne_zero_of_norm_sub_one_lt_one hq'
  have hq1 := one_add_ne_zero_of_norm_sub_one_lt_one hp2 hq'
  let E : ℕ → ℤ_[p] → K := fun n y ↦
    (qEulerPoly q n).eval (algebraMap ℚ_[p] K (y : ℚ_[p]))
  let P : ℕ → ℤ_[p] → K := fun n y ↦
    (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n
  have hc1_E : ∀ n, PadicInt.ContDiffOne (E n) := by
    intro n
    simpa only [E, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      Algebra.algebraMap_self, Polynomial.map_id] using
      PadicInt.ContDiffOne.aeval_polynomial (p := p) (qEulerPoly q n)
  have hc1_P : ∀ n, PadicInt.ContDiffOne (P n) := fun n ↦ contDiffOne_padicInt_coe_pow n
  let s1 : ℤ_[p] → K := fun y ↦
    ∑ j ∈ Finset.range (k / 2 + 1), (k.choose (2 * j) : K) * E (2 * k + 1 - 2 * j) y
  let s2 : ℤ_[p] → K := fun y ↦
    ∑ j ∈ Finset.Icc 1 ((k + 1) / 2), (k.choose (2 * j - 1) : K) * E (2 * k + 1 - 2 * j) y
  let s3 : ℤ_[p] → K := fun y ↦
    ∑ j ∈ Finset.range (k / 2 + 1),
      (k.choose (2 * j + 1) : K) * (E (2 * k - 2 * j) y + (1 + q)⁻¹ * E (2 * k - 2 * j - 1) y)
  let r1 : ℤ_[p] → K := fun y ↦
    ∑ l ∈ Finset.range (k + 1), ((k.choose l : K) * (-1 : K) ^ (k - l)) * P (k + l + 1) y
  let r2 : ℤ_[p] → K := fun y ↦
    ∑ l ∈ Finset.range (k + 1), ((k.choose l : K) * (-1 : K) ^ (k - l)) * P (k + l) y
  have hs1_c1 : PadicInt.ContDiffOne s1 :=
    contDiffOne_finset_sum (Finset.range (k / 2 + 1))
      (fun j _ ↦ (PadicInt.ContDiffOne.const _).mul (hc1_E _))
  have hs2_c1 : PadicInt.ContDiffOne s2 :=
    contDiffOne_finset_sum (Finset.Icc 1 ((k + 1) / 2))
      (fun j _ ↦ (PadicInt.ContDiffOne.const _).mul (hc1_E _))
  have hs3_c1 : PadicInt.ContDiffOne s3 :=
    contDiffOne_finset_sum (Finset.range (k / 2 + 1))
      (fun j _ ↦ (PadicInt.ContDiffOne.const _).mul
        ((hc1_E _).add ((PadicInt.ContDiffOne.const _).mul (hc1_E _))))
  have hr1_c1 : PadicInt.ContDiffOne r1 :=
    contDiffOne_finset_sum (Finset.range (k + 1))
      (fun l _ ↦ (PadicInt.ContDiffOne.const _).mul (hc1_P _))
  have hr2_c1 : PadicInt.ContDiffOne r2 :=
    contDiffOne_finset_sum (Finset.range (k + 1))
      (fun l _ ↦ (PadicInt.ContDiffOne.const _).mul (hc1_P _))
  have hcongr :
      PadicInt.qVolkenbornIntegral p q
          (fun y : ℤ_[p] ↦ QAnalogue.qInt q 2 * s1 y + s2 y + (q - 1) * s3 y) =
        PadicInt.qVolkenbornIntegral p q
          (fun y : ℤ_[p] ↦ QAnalogue.qInt q 2 * r1 y - q * r2 y) := by
    refine PadicInt.qVolkenbornIntegral_congr fun y ↦ ?_
    have hpt := theorem3_qEulerPoly_parity_identity_eval hq0 hq1
      (algebraMap ℚ_[p] K (y : ℚ_[p])) k
    dsimp only [s1, s2, s3, r1, r2, E, P]
    rw [hpt]
    set x := algebraMap ℚ_[p] K (y : ℚ_[p])
    have hsub : (x - 1) ^ k = ∑ l ∈ Finset.range (k + 1),
        (k.choose l : K) * x ^ l * (-1 : K) ^ (k - l) := by
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hsub, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hp1 : x ^ (k + l + 1) = x ^ k * x ^ l * x := by rw [pow_add, pow_add, pow_one]
    have hp0 : x ^ (k + l) = x ^ k * x ^ l := by rw [pow_add]
    rw [hp1, hp0]
    ring
  rw [PadicInt.qVolkenbornIntegral_add (f := fun y ↦ QAnalogue.qInt q 2 * s1 y + s2 y)
      (g := fun y ↦ (q - 1) * s3 y) hq
      (((PadicInt.ContDiffOne.const _).mul hs1_c1).add hs2_c1)
      ((PadicInt.ContDiffOne.const _).mul hs3_c1),
    PadicInt.qVolkenbornIntegral_add (f := fun y ↦ QAnalogue.qInt q 2 * s1 y)
      (g := s2) hq ((PadicInt.ContDiffOne.const _).mul hs1_c1) hs2_c1,
    PadicInt.qVolkenbornIntegral_const_mul hq _ hs1_c1,
    PadicInt.qVolkenbornIntegral_const_mul hq _ hs3_c1] at hcongr
  have hrhs_sub :
      PadicInt.qVolkenbornIntegral p q
          (fun y : ℤ_[p] ↦ QAnalogue.qInt q 2 * r1 y - q * r2 y) =
        QAnalogue.qInt q 2 * PadicInt.qVolkenbornIntegral p q r1 -
          q * PadicInt.qVolkenbornIntegral p q r2 := by
    have hsub_eq :
        (fun y : ℤ_[p] ↦ QAnalogue.qInt q 2 * r1 y - q * r2 y) =
          (fun y : ℤ_[p] ↦ QAnalogue.qInt q 2 * r1 y + (-q) * r2 y) := by
      ext y; ring
    rw [hsub_eq, PadicInt.qVolkenbornIntegral_add
        (f := fun y : ℤ_[p] ↦ QAnalogue.qInt q 2 * r1 y)
        (g := fun y : ℤ_[p] ↦ (-q) * r2 y) hq
        ((PadicInt.ContDiffOne.const _).mul hr1_c1) ((PadicInt.ContDiffOne.const _).mul hr2_c1),
      PadicInt.qVolkenbornIntegral_const_mul hq _ hr1_c1,
      PadicInt.qVolkenbornIntegral_const_mul hq _ hr2_c1]
    ring
  rw [hrhs_sub] at hcongr
  have hs1_val :
      PadicInt.qVolkenbornIntegral p q s1 =
        ∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j) : K) *
            (∑ l ∈ Finset.range (2 * k + 1 - 2 * j + 1),
              ((2 * k + 1 - 2 * j).choose l : K) *
                qEulerNumber q (2 * k + 1 - 2 * j - l) *
                qBernoulliZeroWeightNumber p q l) := by
    rw [PadicInt.qVolkenbornIntegral_finset_sum (Finset.range (k / 2 + 1)) hq
      (f := fun j (y : ℤ_[p]) ↦ (k.choose (2 * j) : K) * E (2 * k + 1 - 2 * j) y)
      (fun j _ ↦ (PadicInt.ContDiffOne.const _).mul (hc1_E _))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PadicInt.qVolkenbornIntegral_const_mul hq _ (hc1_E _), qVolkenbornIntegral_qEulerPoly hq]
  have hs2_val :
      PadicInt.qVolkenbornIntegral p q s2 =
        ∑ j ∈ Finset.Icc 1 ((k + 1) / 2),
          (k.choose (2 * j - 1) : K) *
            (∑ l ∈ Finset.range (2 * k + 1 - 2 * j + 1),
              ((2 * k + 1 - 2 * j).choose l : K) *
                qEulerNumber q (2 * k + 1 - 2 * j - l) *
                qBernoulliZeroWeightNumber p q l) := by
    rw [PadicInt.qVolkenbornIntegral_finset_sum (Finset.Icc 1 ((k + 1) / 2)) hq
      (f := fun j (y : ℤ_[p]) ↦ (k.choose (2 * j - 1) : K) * E (2 * k + 1 - 2 * j) y)
      (fun j _ ↦ (PadicInt.ContDiffOne.const _).mul (hc1_E _))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PadicInt.qVolkenbornIntegral_const_mul hq _ (hc1_E _), qVolkenbornIntegral_qEulerPoly hq]
  have hs3_val :
      PadicInt.qVolkenbornIntegral p q s3 =
        ∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j + 1) : K) *
            ((∑ l ∈ Finset.range (2 * k - 2 * j + 1),
                ((2 * k - 2 * j).choose l : K) *
                  qEulerNumber q (2 * k - 2 * j - l) *
                  qBernoulliZeroWeightNumber p q l) +
              (1 + q)⁻¹ *
                (∑ l ∈ Finset.range (2 * k - 2 * j - 1 + 1),
                  ((2 * k - 2 * j - 1).choose l : K) *
                    qEulerNumber q (2 * k - 2 * j - 1 - l) *
                    qBernoulliZeroWeightNumber p q l)) := by
    rw [PadicInt.qVolkenbornIntegral_finset_sum (Finset.range (k / 2 + 1)) hq
      (f := fun j (y : ℤ_[p]) ↦ (k.choose (2 * j + 1) : K) *
        (E (2 * k - 2 * j) y + (1 + q)⁻¹ * E (2 * k - 2 * j - 1) y))
      (fun j _ ↦ (PadicInt.ContDiffOne.const _).mul
        ((hc1_E _).add ((PadicInt.ContDiffOne.const _).mul (hc1_E _))))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PadicInt.qVolkenbornIntegral_const_mul
        (f := fun y : ℤ_[p] ↦ E (2 * k - 2 * j) y + (1 + q)⁻¹ * E (2 * k - 2 * j - 1) y) hq _
        ((hc1_E _).add ((PadicInt.ContDiffOne.const _).mul (hc1_E _))),
      PadicInt.qVolkenbornIntegral_add
        (f := fun y : ℤ_[p] ↦ E (2 * k - 2 * j) y)
        (g := fun y : ℤ_[p] ↦ (1 + q)⁻¹ * E (2 * k - 2 * j - 1) y) hq (hc1_E _)
        ((PadicInt.ContDiffOne.const _).mul (hc1_E _)),
      PadicInt.qVolkenbornIntegral_const_mul hq _ (hc1_E _),
      qVolkenbornIntegral_qEulerPoly hq, qVolkenbornIntegral_qEulerPoly hq]
  have hr1_val :
      PadicInt.qVolkenbornIntegral p q r1 =
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : K) * (-1 : K) ^ (k - l) * qBernoulliZeroWeightNumber p q (k + l + 1) := by
    rw [PadicInt.qVolkenbornIntegral_finset_sum (Finset.range (k + 1)) hq
      (f := fun l (y : ℤ_[p]) ↦ ((k.choose l : K) * (-1 : K) ^ (k - l)) * P (k + l + 1) y)
      (fun l _ ↦ (PadicInt.ContDiffOne.const _).mul (hc1_P _))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [PadicInt.qVolkenbornIntegral_const_mul hq _ (hc1_P _), qBernoulliZeroWeightNumber_def]
  have hr2_val :
      PadicInt.qVolkenbornIntegral p q r2 =
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : K) * (-1 : K) ^ (k - l) * qBernoulliZeroWeightNumber p q (k + l) := by
    rw [PadicInt.qVolkenbornIntegral_finset_sum (Finset.range (k + 1)) hq
      (f := fun l (y : ℤ_[p]) ↦ ((k.choose l : K) * (-1 : K) ^ (k - l)) * P (k + l) y)
      (fun l _ ↦ (PadicInt.ContDiffOne.const _).mul (hc1_P _))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [PadicInt.qVolkenbornIntegral_const_mul hq _ (hc1_P _), qBernoulliZeroWeightNumber_def]
  rw [hs1_val, hs2_val, hs3_val, hr1_val, hr2_val] at hcongr
  rw [Finset.mul_sum (s := Finset.range (k + 1)),
    Finset.mul_sum (s := Finset.range (k + 1)), ← Finset.sum_sub_distrib] at hcongr
  have hrhs_eq :
      (∑ l ∈ Finset.range (k + 1),
        (QAnalogue.qInt q 2 *
            ((k.choose l : K) * (-1 : K) ^ (k - l) * qBernoulliZeroWeightNumber p q (k + l + 1)) -
          q * ((k.choose l : K) * (-1 : K) ^ (k - l) * qBernoulliZeroWeightNumber p q (k + l)))) =
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : K) * (-1 : K) ^ (k - l) *
            (QAnalogue.qInt q 2 * qBernoulliZeroWeightNumber p q (k + l + 1) -
              q * qBernoulliZeroWeightNumber p q (k + l)) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hrhs_eq] at hcongr
  exact hcongr.symm

end BosonicIdentities

/-! ### 3. Concrete $3$-adic and $5$-adic counterexamples for printed Theorem 5 and Corollary 1 -/

section Section3Errata

private lemma qEulerNumber_four_one : qEulerNumber (4 : ℚ_[3]) 1 = -4 / 5 := by
  rw [qEulerNumber_one (by norm_num) (by norm_num)]
  norm_num

private lemma qEulerNumber_four_two : qEulerNumber (4 : ℚ_[3]) 2 = 12 / 25 := by
  rw [qEulerNumber_def, PaperLib.frobeniusEuler_two_right (by norm_num)]
  norm_num

private lemma qEulerNumber_four_three : qEulerNumber (4 : ℚ_[3]) 3 = -4 / 125 := by
  have h := qEulerNumber_umbral (q := (4 : ℚ_[3])) (by norm_num) (by norm_num) 3
  simp only [Nat.reduceEqDiff, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose_zero_right, Nat.cast_one, qEulerNumber_zero, mul_one,
    Nat.choose_one_right, qEulerNumber_four_one, qEulerNumber_four_two] at h
  norm_num at h
  linear_combination (1 / 5 : ℚ_[3]) * h

/-- Concrete $3$-adic counterexample ($p = 3, q = 4, k = 1$) showing that the literal printed
statement of Theorem 5 (`main.tex:670-694`) does not hold: the printed LHS evaluates to
$-192 / 25$ whereas the printed RHS evaluates to $-4088 / 625$. -/
theorem theorem5_printed_counterexample :
    let q : ℚ_[3] := 4
    let k : ℕ := 1
    ∑ l ∈ Finset.range (k + 1),
      (k.choose l : ℚ_[3]) * (-1 : ℚ_[3]) ^ (k - l) *
        (QAnalogue.qInt q 2 * qEulerNumber q (k + l + 1) - q * qEulerNumber q (k + l)) ≠
      QAnalogue.qInt q 2 *
          ∑ j ∈ Finset.range (k / 2 + 1),
            (k.choose (2 * j) : ℚ_[3]) *
              (∑ l ∈ Finset.range (2 * k - 2 * j + 1 + 1),
                ((2 * k - 2 * j + 1).choose l : ℚ_[3]) *
                  qEulerNumber q (2 * k + 1 - 2 * j - l) * qEulerNumber q l) +
        ∑ j ∈ Finset.Icc 1 (k / 2),
          (k.choose (2 * j - 1) : ℚ_[3]) *
            (∑ l ∈ Finset.range (2 * k - 2 * j + 1 + 1),
              ((2 * k - 2 * j + 1).choose l : ℚ_[3]) *
                qEulerNumber q (2 * k + 1 - 2 * j - l) * qEulerNumber q l) +
        ∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j + 1) : ℚ_[3]) *
            ((q - 1) *
                (∑ l ∈ Finset.range (2 * k - 2 * j + 1),
                  ((2 * k - 2 * j).choose l : ℚ_[3]) *
                    qEulerNumber q (2 * k - 2 * j - l) * qEulerNumber q l) +
              ((q - 1) / (1 + q)) *
                (∑ l ∈ Finset.range (2 * k - 2 * j + 1 + 1),
                  ((2 * k - 2 * j + 1).choose l : ℚ_[3]) *
                    qEulerNumber q (2 * k - 2 * j - l + 1) * qEulerNumber q l)) := by
  have hq2 : QAnalogue.qInt (4 : ℚ_[3]) 2 = 5 := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
    norm_num
  dsimp only
  simp only [Nat.reduceDiv, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, zero_add,
    Finset.range_one, Finset.sum_singleton, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0),
    Finset.sum_empty, add_zero, Finset.sum_range_succ, mul_zero,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_one_right, hq2,
    qEulerNumber_zero, qEulerNumber_four_one, qEulerNumber_four_two,
    qEulerNumber_four_three]
  norm_num

private lemma qEulerNumber_six_one (hp5 : Fact (Nat.Prime 5)) :
    qEulerNumber (6 : ℚ_[5]) 1 = -6 / 7 := by
  rw [qEulerNumber_one (by norm_num) (by norm_num)]
  norm_num

private lemma qEulerNumber_six_two (hp5 : Fact (Nat.Prime 5)) :
    qEulerNumber (6 : ℚ_[5]) 2 = 30 / 49 := by
  rw [qEulerNumber_def, PaperLib.frobeniusEuler_two_right (by norm_num)]
  norm_num

private lemma qEulerNumber_six_three (hp5 : Fact (Nat.Prime 5)) :
    qEulerNumber (6 : ℚ_[5]) 3 = -78 / 343 := by
  have h := qEulerNumber_umbral (q := (6 : ℚ_[5])) (by norm_num) (by norm_num) 3
  simp only [Nat.reduceEqDiff, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose_zero_right, Nat.cast_one, qEulerNumber_zero, mul_one,
    Nat.choose_one_right, qEulerNumber_six_one hp5, qEulerNumber_six_two hp5] at h
  norm_num at h
  linear_combination (1 / 7 : ℚ_[5]) * h

private lemma norm_five_padic_five (hp5 : Fact (Nat.Prime 5)) :
    ‖(5 : ℚ_[5])‖ = (1 / 5 : ℝ) := by
  have h : ‖((5 : ℕ) : ℚ_[5])‖ = ((5 : ℕ) : ℝ)⁻¹ := Padic.norm_p (p := 5)
  norm_num at h
  exact h

private lemma norm_natCast_padic_five_le_one (hp5 : Fact (Nat.Prime 5)) (n : ℕ) :
    ‖(n : ℚ_[5])‖ ≤ 1 := by
  have h : ‖((n : ℤ_[5]) : ℚ_[5])‖ = ‖(n : ℤ_[5])‖ := PadicInt.norm_coe (n : ℤ_[5])
  rw [PadicInt.coe_natCast] at h
  rw [h]
  exact PadicInt.norm_le_one (n : ℤ_[5])

private lemma norm_one_sub_six_lt_expRadius_five (hp5 : Fact (Nat.Prime 5)) :
    ‖1 - (6 : ℚ_[5])‖ < Padic.expRadius 5 := by
  have h1 : ‖1 - (6 : ℚ_[5])‖ = (1 / 5 : ℝ) := by
    have heq : 1 - (6 : ℚ_[5]) = -(5 : ℚ_[5]) := by norm_num
    rw [heq, norm_neg, norm_five_padic_five hp5]
  have h2 : Padic.expRadius 5 = (5 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [Padic.expRadius_def]
    norm_num
  rw [h1, h2]
  have h3 : (1 / 5 : ℝ) = (5 : ℝ) ^ (-(1 : ℝ)) := by norm_num
  rw [h3]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

private lemma qBernoulliZeroWeightNumber_six_shift (hp5 : Fact (Nat.Prime 5)) (m : ℕ) :
    (6 : ℚ_[5]) *
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℚ_[5]) * qBernoulliZeroWeightNumber 5 (6 : ℚ_[5]) j -
      qBernoulliZeroWeightNumber 5 (6 : ℚ_[5]) m =
      (5 : ℚ_[5]) * (0 : ℚ_[5]) ^ m +
        ((5 : ℚ_[5]) / Padic.qLog (6 : ℚ_[5])) *
          ((m : ℚ_[5]) * (0 : ℚ_[5]) ^ (m - 1)) := by
  have hq := norm_one_sub_six_lt_expRadius_five hp5
  have hq1 : (6 : ℚ_[5]) ≠ 1 := by norm_num
  have hc1_pow : ∀ n : ℕ, PadicInt.ContDiffOne (fun y : ℤ_[5] ↦ (y : ℚ_[5]) ^ n) := by
    intro n
    have hid : PadicInt.ContDiffOne (fun y : ℤ_[5] ↦ (y : ℚ_[5])) := by
      simpa using PadicInt.ContDiffOne.coord_smul (p := 5) (1 : ℚ_[5])
    exact hid.pow n
  let f : ℤ_[5] → ℚ_[5] := fun y ↦ (y : ℚ_[5]) ^ m
  have hf : PadicInt.ContDiffOne f := hc1_pow m
  have hshift := hf.qVolkenbornIntegral_shift hq hq1
  have hf_shift :
      PadicInt.qVolkenbornIntegral 5 (6 : ℚ_[5]) (fun x : ℤ_[5] ↦ f (x + 1)) =
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℚ_[5]) * qBernoulliZeroWeightNumber 5 (6 : ℚ_[5]) j := by
    have hcongr :
        PadicInt.qVolkenbornIntegral 5 (6 : ℚ_[5]) (fun x : ℤ_[5] ↦ f (x + 1)) =
          PadicInt.qVolkenbornIntegral 5 (6 : ℚ_[5])
            (fun x : ℤ_[5] ↦ ∑ j ∈ Finset.range (m + 1),
              (m.choose j : ℚ_[5]) * (x : ℚ_[5]) ^ j) := by
      refine PadicInt.qVolkenbornIntegral_congr fun x ↦ ?_
      dsimp only [f]
      rw [PadicInt.coe_add, PadicInt.coe_one, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, mul_comm]
    rw [hcongr, PadicInt.qVolkenbornIntegral_finset_sum (Finset.range (m + 1)) hq
      (f := fun j (x : ℤ_[5]) ↦ (m.choose j : ℚ_[5]) * (x : ℚ_[5]) ^ j)
      (fun j _ ↦ (PadicInt.ContDiffOne.const _).mul (hc1_pow j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PadicInt.qVolkenbornIntegral_const_mul hq _ (hc1_pow j)]
    congr 1
  have hf_deriv : PadicInt.padicDeriv f 0 = (m : ℚ_[5]) * (0 : ℚ_[5]) ^ (m - 1) := by
    have hpoly : f = fun x : ℤ_[5] ↦
        Polynomial.aeval (algebraMap ℚ_[5] ℚ_[5] (x : ℚ_[5]))
          ((Polynomial.X : Polynomial ℚ_[5]) ^ m) := by
      ext x
      simp [f]
    rw [hpoly, PadicInt.padicDeriv_aeval_polynomial, Polynomial.derivative_X_pow]
    simp
  have hf_zero : f 0 = (0 : ℚ_[5]) ^ m := by simp [f]
  have hf_int : PadicInt.qVolkenbornIntegral 5 (6 : ℚ_[5]) f =
      qBernoulliZeroWeightNumber 5 (6 : ℚ_[5]) m := by
    rw [qBernoulliZeroWeightNumber_def]
    simp [f]
  rw [hf_shift, hf_int, hf_zero, hf_deriv] at hshift
  norm_num at hshift ⊢
  exact hshift

private lemma qBernoulliZeroWeightNumber_six_one (hp5 : Fact (Nat.Prime 5)) :
    qBernoulliZeroWeightNumber 5 (6 : ℚ_[5]) 1 =
      (Padic.qLog (6 : ℚ_[5]))⁻¹ - 6 / 5 := by
  have h := qBernoulliZeroWeightNumber_six_shift hp5 1
  simp only [pow_one, mul_zero, Nat.cast_one, zero_add,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    qBernoulliZeroWeightNumber_zero (norm_one_sub_six_lt_expRadius_five hp5),
    Nat.choose_one_right] at h
  norm_num at h
  linear_combination (1 / 5 : ℚ_[5]) * h

private lemma qBernoulliZeroWeightNumber_six_two (hp5 : Fact (Nat.Prime 5)) :
    qBernoulliZeroWeightNumber 5 (6 : ℚ_[5]) 2 =
      -(12 / 5 : ℚ_[5]) * (Padic.qLog (6 : ℚ_[5]))⁻¹ + 42 / 25 := by
  have h := qBernoulliZeroWeightNumber_six_shift hp5 2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose_zero_right, Nat.cast_one,
    qBernoulliZeroWeightNumber_zero (norm_one_sub_six_lt_expRadius_five hp5),
    Nat.choose_one_right, qBernoulliZeroWeightNumber_six_one hp5] at h
  norm_num at h
  linear_combination (1 / 5 : ℚ_[5]) * h

private lemma qBernoulliZeroWeightNumber_six_three (hp5 : Fact (Nat.Prime 5)) :
    qBernoulliZeroWeightNumber 5 (6 : ℚ_[5]) 3 =
      (126 / 25 : ℚ_[5]) * (Padic.qLog (6 : ℚ_[5]))⁻¹ - 366 / 125 := by
  have h := qBernoulliZeroWeightNumber_six_shift hp5 3
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose_zero_right, Nat.cast_one,
    qBernoulliZeroWeightNumber_zero (norm_one_sub_six_lt_expRadius_five hp5),
    Nat.choose_one_right, qBernoulliZeroWeightNumber_six_one hp5,
    qBernoulliZeroWeightNumber_six_two hp5] at h
  norm_num at h
  linear_combination (1 / 5 : ℚ_[5]) * h

/-- Concrete $5$-adic counterexample ($p = 5, q = 6, k = 1$) showing that the literal printed
statement of Corollary 1 (`main.tex:832-857`) does not hold: clearing denominators by
$300125 \cdot \log_p(6)$ yields $276150 + 149070 \log_p(6) = 0$, i.e.
$\log_p(6) = -276150 / 149070$, which differs from the $4$-term $5$-adic logarithm partial sum
$5 - 25/2 + 125/3 - 625/4 = -1465/12$ by $7169125/59628$ (of $5$-adic norm $1/125$), whereas
the $5$-adic logarithm tail has norm at most $1/625$. -/
theorem corollary1_printed_counterexample :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let q : ℚ_[5] := 6
    let k : ℕ := 1
    ∑ l ∈ Finset.range (k + 1),
      (k.choose l : ℚ_[5]) * (-1 : ℚ_[5]) ^ (k - l) *
        (QAnalogue.qInt q 2 * qBernoulliZeroWeightNumber 5 q (k + l + 1) -
          q * qBernoulliZeroWeightNumber 5 q (k + l)) ≠
      QAnalogue.qInt q 2 *
          ∑ j ∈ Finset.range (k / 2 + 1),
            (k.choose (2 * j) : ℚ_[5]) *
              (∑ l ∈ Finset.range (2 * k - 2 * j + 1 + 1),
                ((2 * k - 2 * j + 1).choose l : ℚ_[5]) *
                  qEulerNumber q (2 * k + 1 - 2 * j - l) *
                  qBernoulliZeroWeightNumber 5 q l) +
        ∑ j ∈ Finset.Icc 1 (k / 2),
          (k.choose (2 * j - 1) : ℚ_[5]) *
            (∑ l ∈ Finset.range (2 * k - 2 * j + 1 + 1),
              ((2 * k - 2 * j + 1).choose l : ℚ_[5]) *
                qEulerNumber q (2 * k + 1 - 2 * j - l) *
                qBernoulliZeroWeightNumber 5 q l) +
        ∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j + 1) : ℚ_[5]) *
            ((q - 1) *
                (∑ l ∈ Finset.range (2 * k - 2 * j + 1),
                  ((2 * k - 2 * j).choose l : ℚ_[5]) *
                    qEulerNumber q (2 * k - 2 * j - l) *
                    qBernoulliZeroWeightNumber 5 q l) +
              ((q - 1) / (1 + q)) *
                (∑ l ∈ Finset.range (2 * k - 2 * j + 1 + 1),
                  ((2 * k - 2 * j + 1).choose l : ℚ_[5]) *
                    qEulerNumber q (2 * k - 2 * j - l + 1) *
                    qBernoulliZeroWeightNumber 5 q l)) := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hq2 : QAnalogue.qInt (6 : ℚ_[5]) 2 = 7 := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
    norm_num
  dsimp only
  simp only [Nat.reduceDiv, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, zero_add,
    Finset.range_one, Finset.sum_singleton, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0),
    Finset.sum_empty, Finset.sum_range_succ, mul_zero,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_one_right, hq2,
    qEulerNumber_zero, qEulerNumber_six_one hp5, qEulerNumber_six_two hp5,
    qEulerNumber_six_three hp5,
    qBernoulliZeroWeightNumber_zero (norm_one_sub_six_lt_expRadius_five hp5),
    qBernoulliZeroWeightNumber_six_one hp5, qBernoulliZeroWeightNumber_six_two hp5,
    qBernoulliZeroWeightNumber_six_three hp5]
  set L := Padic.qLog (6 : ℚ_[5])
  have hL_ne : L ≠ 0 := Padic.qLog_ne_zero (by norm_num) (norm_one_sub_six_lt_expRadius_five hp5)
  intro heq
  norm_num at heq
  have hmul := congr_arg (fun z : ℚ_[5] ↦ 300125 * L * z) heq
  have hlin : (276150 : ℚ_[5]) + (149070 : ℚ_[5]) * L = 0 := by
    have hdiff : (276150 : ℚ_[5]) + (149070 : ℚ_[5]) * L =
        -(300125 * L * (
          (-1 * (7 * (-(12 / 5) * L⁻¹ + 42 / 25) - 6 * (L⁻¹ - 6 / 5)) +
            (7 * ((126 / 25) * L⁻¹ - 366 / 125) - 6 * (-(12 / 5) * L⁻¹ + 42 / 25))) -
          (7 *
              (-78 / 343 + 3 * (30 / 49) * (L⁻¹ - 6 / 5) +
                3 * (-6 / 7) * (-(12 / 5) * L⁻¹ + 42 / 25) +
                ((126 / 25) * L⁻¹ - 366 / 125)) +
            (5 * (30 / 49 + 2 * (-6 / 7) * (L⁻¹ - 6 / 5) +
                (-(12 / 5) * L⁻¹ + 42 / 25)) +
              (5 / 7) * (-78 / 343 + 3 * (30 / 49) * (L⁻¹ - 6 / 5) +
                3 * (-6 / 7) * (-(12 / 5) * L⁻¹ + 42 / 25) +
                (-6 / 7) * ((126 / 25) * L⁻¹ - 366 / 125)))))) := by
      have hLL : L * L⁻¹ = 1 := mul_inv_cancel₀ hL_ne
      linear_combination (-276150 : ℚ_[5]) * hLL
    rw [hdiff]
    linear_combination -hmul
  have hL_rat : L = -(276150 : ℚ_[5]) / 149070 := by
    have h149070 : (149070 : ℚ_[5]) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h149070
    linear_combination hlin
  have h15 : ‖(1 : ℚ_[5]) * (5 : ℚ_[5])‖ < 1 := by
    rw [one_mul, norm_five_padic_five hp5]
    norm_num
  have hsum_L := (Padic.summable_degLog_term (p := 5) (lam := (1 : ℚ_[5]))
    (t := (5 : ℚ_[5])) h15).sum_add_tsum_nat_add 4
  have hL_eq_degLog : L = Padic.degLog (1 : ℚ_[5]) (5 : ℚ_[5]) := by
    rw [show L = Padic.qLog (6 : ℚ_[5]) from rfl, Padic.qLog_def]
    norm_num
  rw [← (Padic.hasSum_degLog (p := 5) h15).tsum_eq] at hL_eq_degLog
  rw [← hL_eq_degLog] at hsum_L
  have hhead : (∑ i ∈ Finset.range 4,
      (-1 : ℚ_[5]) ^ i * (5 : ℚ_[5]) ^ (i + 1) / ((i + 1 : ℕ) : ℚ_[5])) = -1465 / 12 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hhead] at hsum_L
  have htail_bound :
      ‖∑' i : ℕ, (-1 : ℚ_[5]) ^ (i + 4) * (5 : ℚ_[5]) ^ (i + 4 + 1) /
        ((i + 4 + 1 : ℕ) : ℚ_[5])‖ ≤ (1 / 625 : ℝ) := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by norm_num) fun i ↦ ?_
    set m := i + 5
    have hm5 : 5 ≤ m := by omega
    have hterm_eq :
        (-1 : ℚ_[5]) ^ (i + 4) * (5 : ℚ_[5]) ^ (i + 4 + 1) / ((i + 4 + 1 : ℕ) : ℚ_[5]) =
          (-1 : ℚ_[5]) ^ (i + 4) * (5 : ℚ_[5]) ^ m * (((m - 1 + 1 : ℕ) : ℚ_[5])⁻¹) := by
      have hm_eq : i + 4 + 1 = m := by omega
      have hm_sub : m - 1 + 1 = m := by omega
      rw [hm_eq, hm_sub, div_eq_mul_inv]
    have hdiv_le : ‖(((m - 1 + 1 : ℕ) : ℚ_[5])⁻¹)‖ ≤ (Padic.expRadius 5 ^ (m - 1))⁻¹ := by
      have hleg := Padic.norm_inv_natCast_mul_expRadius_pow_le_one (p := 5) (K := ℚ_[5]) (m - 1)
      have hpos : 0 < Padic.expRadius 5 ^ (m - 1) := pow_pos Padic.expRadius_pos _
      rw [← one_div (Padic.expRadius 5 ^ (m - 1))]
      exact (le_div_iff₀ hpos).mpr hleg
    rw [hterm_eq, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, norm_five_padic_five hp5]
    have h_exp : (1 / 5 : ℝ) ^ m * (Padic.expRadius 5 ^ (m - 1))⁻¹ ≤ (1 / 625 : ℝ) := by
      rw [← Real.rpow_natCast (Padic.expRadius 5), Padic.expRadius_def, Nat.cast_ofNat,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_natCast (1 / 5 : ℝ)]
      have h15_eq : (1 / 5 : ℝ) = (5 : ℝ) ^ (-(1 : ℝ)) := by norm_num
      have h625_eq : (1 / 625 : ℝ) = (5 : ℝ) ^ (-(4 : ℝ)) := by norm_num
      rw [h15_eq, h625_eq, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hm_real : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
      have hm_sub_real : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
      rw [hm_sub_real]
      norm_num
      linarith
    exact (mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans h_exp
  have hnorm_sub_le : ‖L - (-1465 / 12)‖ ≤ (1 / 625 : ℝ) := by
    have hsub : L - (-1465 / 12) =
        ∑' i : ℕ, (-1 : ℚ_[5]) ^ (i + 4) * (5 : ℚ_[5]) ^ (i + 4 + 1) /
          ((i + 4 + 1 : ℕ) : ℚ_[5]) := by
      linear_combination -hsum_L
    rw [hsub]
    exact htail_bound
  have hn4 : ‖(4 : ℚ_[5])‖ = 1 := by
    have heq4 : (4 : ℚ_[5]) = (5 : ℚ_[5]) + (-1 : ℚ_[5]) := by norm_num
    rw [heq4, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_five_padic_five hp5, norm_neg, norm_one]; norm_num)]
    rw [norm_five_padic_five hp5, norm_neg, norm_one]
    norm_num
  have hn_not_dvd_five : ∀ r : ℚ_[5], ∀ b : ℕ, (r = 3 ∨ r = 4) →
      ‖r + (5 : ℚ_[5]) * (b : ℕ)‖ = 1 := by
    intro r b hr
    have h5b : ‖(5 : ℚ_[5]) * (b : ℕ)‖ ≤ (1 / 5 : ℝ) := by
      rw [norm_mul, norm_five_padic_five hp5]
      linarith [norm_natCast_padic_five_le_one hp5 b]
    have hr_norm : ‖r‖ = 1 := by
      rcases hr with rfl | rfl
      · have hsq : ‖(2 : ℚ_[5])‖ ^ 2 = 1 := by
          rw [← norm_pow]
          have h22 : (2 : ℚ_[5]) ^ 2 = (4 : ℚ_[5]) := by norm_num
          rw [h22, hn4]
        have hn2 : ‖(2 : ℚ_[5])‖ = 1 := by nlinarith [norm_nonneg (2 : ℚ_[5])]
        have heq3 : (3 : ℚ_[5]) = (5 : ℚ_[5]) + (-(2 : ℚ_[5])) := by norm_num
        rw [heq3, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (by rw [norm_five_padic_five hp5, norm_neg, hn2]; norm_num),
          norm_five_padic_five hp5, norm_neg, hn2]
        norm_num
      · exact hn4
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hr_norm]; linarith), hr_norm]
    exact max_eq_left (by linarith)
  have hnorm_sub_eq : ‖L - (-1465 / 12)‖ = (1 / 125 : ℝ) := by
    have hfrac : L - (-1465 / 12) = (7169125 : ℚ_[5]) / (59628 : ℚ_[5]) := by
      rw [hL_rat]
      norm_num
    have hnum : ‖(7169125 : ℚ_[5])‖ = (1 / 125 : ℝ) := by
      have hfac : (7169125 : ℚ_[5]) =
          (5 : ℚ_[5]) * ((5 : ℚ_[5]) * ((5 : ℚ_[5]) *
            ((3 : ℚ_[5]) + (5 : ℚ_[5]) * (11470 : ℕ)))) := by
        norm_num
      rw [hfac, norm_mul, norm_mul, norm_mul, norm_five_padic_five hp5,
        hn_not_dvd_five 3 11470 (Or.inl rfl)]
      norm_num
    have hden : ‖(59628 : ℚ_[5])‖ = 1 := by
      have hfac : (59628 : ℚ_[5]) = (3 : ℚ_[5]) + (5 : ℚ_[5]) * (11925 : ℕ) := by norm_num
      rw [hfac]
      exact hn_not_dvd_five 3 11925 (Or.inl rfl)
    rw [hfrac, norm_div, hnum, hden, div_one]
  linarith

end Section3Errata

end Papers.arxiv_1203_6399

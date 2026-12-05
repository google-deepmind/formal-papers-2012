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

public import PaperLib.NumberTheory.Bernoulli.FrobeniusEuler.Basic
public import PaperLib.NumberTheory.Bernoulli.FrobeniusEuler.PadicIntegral
public import PaperLib.NumberTheory.Padics.QVolkenborn

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Kim's $q$-Euler and Weight-0 $q$-Bernoulli Numbers and Polynomials

This module formalizes Section 1 (`PRELIMINARIES`) of Serkan Aracı, Mehmet Acikgoz, and
Jong Jin Seo, *Explicit Formulas involving $q$-Euler Numbers and Polynomials*
(`arXiv:1203.6399v1`), connecting Kim's weight-$0$ $q$-Euler numbers $\widetilde{E}_{n,q}$ and
polynomials $\widetilde{E}_{n,q}(x)$ and weight-$0$ $q$-Bernoulli numbers $\widetilde{B}_{n,q}$
and polynomials $\widetilde{B}_{n,q}(x)$ to canonical Frobenius–Euler polynomials and Kim's
fermionic and bosonic $p$-adic $q$-integrals on $\mathbb{Z}_p$.

## Main declarations

- `qEulerNumber`, `qEulerPoly`: Kim's weight-$0$ $q$-Euler numbers $\widetilde{E}_{n,q}$ and
  polynomials $\widetilde{E}_{n,q}(X)$, specialized from Frobenius–Euler numbers and polynomials at
  $u = -q^{-1}$.
- `qEulerNumber_umbral`, `qEulerPoly_eval_eq_sum`, `qEulerPoly_eval_add_one_eq_neg_inv_mul`:
  umbral recurrence $q(\widetilde{E}_q + 1)^n + \widetilde{E}_{n,q} = [2]_q \delta_{n,0}$, binomial
  expansion, and shift identity.
- `fermionicQIntegral_add_pow_eq_qEulerPoly`, `fermionicQIntegral_pow_eq_qEulerNumber`:
  fermionic $p$-adic $q$-integral representations on $\mathbb{Z}_p$ for odd $p \neq 2$ and
  $\lVert q - 1 \rVert < 1$.
- `qBernoulliZeroWeightNumber`, `qBernoulliZeroWeightPoly`,
  `qBernoulliZeroWeightPoly_eq_sum`: Kim's weight-$0$ $q$-Bernoulli numbers and polynomials via the
  bosonic $q$-Volkenborn integral on $\mathbb{Z}_p$ and their binomial expansion.

## Source correspondence

- `main.tex` (Section 1, `PRELIMINARIES`):
  - Eq. (1.1): `tendsto_qVolkenbornSum_add_pow` (via `PadicInt.qVolkenbornIntegral`).
  - Eq. (1.2): `fermionicQIntegral_add_pow_eq_qEulerPoly` (via
    `PadicInt.fermionicQIntegral`).
  - Eq. (1.3): `fermionicQIntegral_add_pow_eq_qEulerPoly`,
    `fermionicQIntegral_pow_eq_qEulerNumber`, `qEulerPoly_eval_eq_sum`, `qEulerNumber_umbral`.
  - Weight-$0$ $q$-Bernoulli definitions: `qBernoulliZeroWeightNumber`,
    `qBernoulliZeroWeightPoly`, `qBernoulliZeroWeightPoly_eq_sum`.

## Formalization notes

- The bosonic $q$-Volkenborn lemmas (`qBernoulliZeroWeightNumber_zero`,
  `qBernoulliZeroWeightPoly_eq_sum`, `tendsto_qVolkenbornSum_add_pow`) assume Kim's
  exponential-convergence disc $\lVert 1 - q \rVert < p^{-1/(p-1)}$ (`Padic.expRadius p`), which
  coincides with $|q - 1|_p < 1$ over $\mathbb{Q}_p$ for odd $p$ and excludes primitive $p$-power
  roots of unity over $\mathbb{C}_p$. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1203_6399

open Filter Topology Finset
open PaperLib
open scoped Polynomial

/-! ### 1. Kim's weight-$0$ $q$-Euler numbers and polynomials -/

section QEulerAlgebraic

variable {K : Type*} [Field K]

/-- Kim's weight-$0$ $q$-Euler number $\widetilde{E}_{n,q} = H_n(-q^{-1})$ in a field `K`. -/
noncomputable def qEulerNumber (q : K) (n : ℕ) : K :=
  PaperLib.frobeniusEuler (-q⁻¹) n

/-- Definitional unfolding of `qEulerNumber`. -/
theorem qEulerNumber_def (q : K) (n : ℕ) :
    qEulerNumber q n = PaperLib.frobeniusEuler (-q⁻¹) n := rfl

/-- Zeroth weight-$0$ $q$-Euler number $\widetilde{E}_{0,q} = 1$. -/
@[simp, grind =]
theorem qEulerNumber_zero (q : K) : qEulerNumber q 0 = 1 :=
  PaperLib.frobeniusEuler_zero (-q⁻¹)

/-- First weight-$0$ $q$-Euler number $\widetilde{E}_{1,q} = -q / (1 + q)$ for
$q \neq 0$ and $1 + q \neq 0$. -/
theorem qEulerNumber_one {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) :
    qEulerNumber q 1 = -q / (1 + q) :=
  PaperLib.frobeniusEuler_neg_inv_one_right hq0 hq1

/-- Kim's weight-$0$ $q$-Euler polynomial $\widetilde{E}_{n,q}(X) = H_n(-q^{-1}, X)$ in `K[X]`. -/
noncomputable def qEulerPoly (q : K) (n : ℕ) : K[X] :=
  Polynomial.frobeniusEuler (-q⁻¹) n

/-- Definitional unfolding of `qEulerPoly`. -/
theorem qEulerPoly_def (q : K) (n : ℕ) :
    qEulerPoly q n = Polynomial.frobeniusEuler (-q⁻¹) n := rfl

/-- Zeroth weight-$0$ $q$-Euler polynomial $\widetilde{E}_{0,q}(X) = 1$. -/
@[simp, grind =]
theorem qEulerPoly_zero (q : K) : qEulerPoly q 0 = 1 :=
  Polynomial.frobeniusEuler_zero_right (-q⁻¹)

/-- Constant term evaluation $\widetilde{E}_{n,q}(0) = \widetilde{E}_{n,q}$. -/
@[simp, grind =]
theorem qEulerPoly_eval_zero (q : K) (n : ℕ) :
    (qEulerPoly q n).eval 0 = qEulerNumber q n :=
  Polynomial.eval_zero_frobeniusEuler (-q⁻¹) n

/-- Binomial expansion $\widetilde{E}_{n,q}(x) = \sum_{l=0}^n \binom{n}{l} x^l
\widetilde{E}_{n-l,q}$ (Eq. (1.3) consequence). -/
theorem qEulerPoly_eval_eq_sum (q x : K) (n : ℕ) :
    (qEulerPoly q n).eval x =
      ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * x ^ l * qEulerNumber q (n - l) := by
  rw [qEulerPoly_def, Polynomial.eval_frobeniusEuler, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  simp only [Nat.add_sub_cancel, Nat.choose_symm hle, Nat.sub_sub_self hle, qEulerNumber_def]
  ring

/-- Non-unit condition $-q^{-1} \neq 1$ derived from $q \neq 0$ and $1 + q \neq 0$. -/
theorem neg_inv_ne_one_of_add_ne_zero {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) :
    -q⁻¹ ≠ (1 : K) := by
  intro h
  have hmul := congr_arg (q * ·) h
  rw [mul_neg, mul_inv_cancel₀ hq0, mul_one] at hmul
  exact hq1 (by linear_combination -hmul)

/-- Umbral defining recurrence for Kim's weight-$0$ $q$-Euler numbers:
$q (\widetilde{E}_q + 1)^n + \widetilde{E}_{n,q} = [2]_q$ if $n = 0$, and $0$ if $n \neq 0$. -/
theorem qEulerNumber_umbral {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (n : ℕ) :
    q * (∑ l ∈ Finset.range (n + 1), (n.choose l : K) * qEulerNumber q l) +
        qEulerNumber q n =
      if n = 0 then QAnalogue.qInt q 2 else 0 := by
  cases n with
  | zero =>
    simp only [↓reduceIte]
    rw [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one,
      qEulerNumber_zero, mul_one, QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
    ring
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hrec := PaperLib.sum_choose_frobeniusEuler_eq_mul
      (neg_inv_ne_one_of_add_ne_zero hq0 hq1) (Nat.succ_ne_zero m)
    change ∑ l ∈ Finset.range (m + 2), ((m + 1).choose l : K) * qEulerNumber q l =
      -q⁻¹ * qEulerNumber q (m + 1) at hrec
    rw [hrec]
    field_simp [hq0]
    ring

/-- Unit-shift identity $\widetilde{E}_{n,q}(1) = -q^{-1} \widetilde{E}_{n,q}$ for $n \ge 1$. -/
theorem qEulerPoly_eval_one_of_ne_zero {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0)
    {n : ℕ} (hn : n ≠ 0) :
    (qEulerPoly q n).eval 1 = -q⁻¹ * qEulerNumber q n := by
  have h := Polynomial.eval_frobeniusEuler_add_one_sub
    (neg_inv_ne_one_of_add_ne_zero hq0 hq1) (0 : K) n
  rw [zero_add, zero_pow hn, mul_zero] at h
  change (qEulerPoly q n).eval 1 - -q⁻¹ * (qEulerPoly q n).eval 0 = 0 at h
  rw [qEulerPoly_eval_zero] at h
  exact sub_eq_zero.mp h

/-- Endpoint difference $\widetilde{E}_{n+1,q}(1) - \widetilde{E}_{n+1,q} =
-[2]_{q^{-1}} \widetilde{E}_{n+1,q}$ for all $n \in \mathbb{N}$ (Eq. (2.10) numerator). -/
theorem qEulerPoly_eval_one_sub_eval_zero {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (n : ℕ) :
    (qEulerPoly q (n + 1)).eval 1 - (qEulerPoly q (n + 1)).eval 0 =
      -QAnalogue.qInt q⁻¹ 2 * qEulerNumber q (n + 1) := by
  rw [qEulerPoly_eval_one_of_ne_zero hq0 hq1 (Nat.succ_ne_zero n), qEulerPoly_eval_zero,
    QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
  ring

end QEulerAlgebraic

/-! ### 2. Fermionic $p$-adic $q$-integral representation of weight-$0$ $q$-Euler polynomials -/

section QEulerPadic

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Fermionic $p$-adic $q$-integral representation $\int_{\mathbb{Z}_p} (x + y)^n \, d\mu_{-q}(y) =
\widetilde{E}_{n,q}(x)$ (Eq. (1.3)). -/
theorem fermionicQIntegral_add_pow_eq_qEulerPoly (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (x : K) (n : ℕ) :
    PadicInt.fermionicQIntegral p hp2 q hq
        ⟨fun y : ℤ_[p] ↦ (x + TauCeti.padicIntAlgebraMap p K y) ^ n, by fun_prop⟩ =
      (qEulerPoly q n).eval x :=
  PadicInt.fermionicQIntegral_const_add_pow hp2 hq x n

/-- Fermionic $p$-adic $q$-integral representation $\int_{\mathbb{Z}_p} y^n \, d\mu_{-q}(y) =
\widetilde{E}_{n,q}$. -/
theorem fermionicQIntegral_pow_eq_qEulerNumber (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (n : ℕ) :
    PadicInt.fermionicQIntegral p hp2 q hq
        ⟨fun y : ℤ_[p] ↦ TauCeti.padicIntAlgebraMap p K y ^ n, by fun_prop⟩ =
      qEulerNumber q n :=
  PadicInt.fermionicQIntegral_pow hp2 hq n

/-- Convergence of the fermionic Riemann sums (Eq. (1.2)) to $\widetilde{E}_{n,q}(x)$. -/
theorem tendsto_fermionicQSum_add_pow (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (x : K) (n : ℕ) :
    Tendsto
      (PadicInt.fermionicQSum p q
        ⟨fun y : ℤ_[p] ↦ (x + TauCeti.padicIntAlgebraMap p K y) ^ n, by fun_prop⟩)
      atTop (𝓝 ((qEulerPoly q n).eval x)) := by
  rw [← fermionicQIntegral_add_pow_eq_qEulerPoly hp2 hq x n]
  exact PadicInt.tendsto_fermionicQSum hp2 hq _

end QEulerPadic

/-! ### 3. Kim's weight-$0$ $q$-Bernoulli numbers and polynomials via $q$-Volkenborn integration -/

section QBernoulliZeroWeight

/-- Kim's weight-$0$ $q$-Bernoulli number $\widetilde{B}_{n,q} =
\int_{\mathbb{Z}_p} y^n \, d\mu_q(y)$ via the bosonic $q$-Volkenborn integral. -/
noncomputable def qBernoulliZeroWeightNumber (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (q : K) (n : ℕ) : K :=
  PadicInt.qVolkenbornIntegral p q fun y : ℤ_[p] ↦ (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n

/-- Kim's weight-$0$ $q$-Bernoulli polynomial $\widetilde{B}_{n,q}(x) =
\int_{\mathbb{Z}_p} (x + y)^n \, d\mu_q(y)$ via the bosonic $q$-Volkenborn integral. -/
noncomputable def qBernoulliZeroWeightPoly (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (q : K) (n : ℕ) (x : K) : K :=
  PadicInt.qVolkenbornIntegral p q fun y : ℤ_[p] ↦ (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- Definitional unfolding of `qBernoulliZeroWeightNumber`. -/
theorem qBernoulliZeroWeightNumber_def (q : K) (n : ℕ) :
    qBernoulliZeroWeightNumber p q n =
      PadicInt.qVolkenbornIntegral p q fun y : ℤ_[p] ↦ (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n :=
  rfl

/-- Definitional unfolding of `qBernoulliZeroWeightPoly`. -/
theorem qBernoulliZeroWeightPoly_def (q : K) (n : ℕ) (x : K) :
    qBernoulliZeroWeightPoly p q n x =
      PadicInt.qVolkenbornIntegral p q
        fun y : ℤ_[p] ↦ (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n :=
  rfl

/-- Evaluation at zero $\widetilde{B}_{n,q}(0) = \widetilde{B}_{n,q}$. -/
@[simp, grind =]
theorem qBernoulliZeroWeightPoly_zero_arg (q : K) (n : ℕ) :
    qBernoulliZeroWeightPoly p q n 0 = qBernoulliZeroWeightNumber p q n := by
  rw [qBernoulliZeroWeightPoly_def, qBernoulliZeroWeightNumber_def]
  exact PadicInt.qVolkenbornIntegral_congr fun y ↦ by simp

private lemma contDiffOne_padicInt_coe_pow (n : ℕ) :
    PadicInt.ContDiffOne (fun y : ℤ_[p] ↦ (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n) := by
  have hid : PadicInt.ContDiffOne (fun y : ℤ_[p] ↦ algebraMap ℚ_[p] K (y : ℚ_[p])) := by
    simpa [Algebra.smul_def, mul_comm] using PadicInt.ContDiffOne.coord_smul (p := p) (1 : K)
  exact hid.pow n

private lemma contDiffOne_const_add_padicInt_coe_pow (x : K) (n : ℕ) :
    PadicInt.ContDiffOne (fun y : ℤ_[p] ↦ (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n) :=
  ((PadicInt.ContDiffOne.const x).add (by
    simpa [Algebra.smul_def, mul_comm] using
      PadicInt.ContDiffOne.coord_smul (p := p) (1 : K))).pow n

variable [IsUltrametricDist K] [CompleteSpace K]

/-- Zeroth weight-$0$ $q$-Bernoulli number $\widetilde{B}_{0,q} = 1$ on
$\lVert 1 - q \rVert < r_p$. -/
@[simp, grind =]
theorem qBernoulliZeroWeightNumber_zero {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) :
    qBernoulliZeroWeightNumber p q 0 = 1 := by
  rw [qBernoulliZeroWeightNumber_def]
  simpa only [pow_zero] using PadicInt.qVolkenbornIntegral_const hq (1 : K)

/-- Binomial expansion $\widetilde{B}_{n,q}(x) = \sum_{l=0}^n \binom{n}{l} x^l
\widetilde{B}_{n-l,q}$ on $\lVert 1 - q \rVert < r_p$. -/
theorem qBernoulliZeroWeightPoly_eq_sum {q : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    (n : ℕ) (x : K) :
    qBernoulliZeroWeightPoly p q n x =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : K) * x ^ l * qBernoulliZeroWeightNumber p q (n - l) := by
  rw [qBernoulliZeroWeightPoly_def]
  have hsum := PadicInt.qVolkenbornIntegral_finset_sum (Finset.range (n + 1)) hq
    (f := fun l (y : ℤ_[p]) ↦
      ((n.choose l : K) * x ^ l) * (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ (n - l))
    (fun l _ ↦ (PadicInt.ContDiffOne.const _).mul (contDiffOne_padicInt_coe_pow (n - l)))
  have hcongr :
      PadicInt.qVolkenbornIntegral p q
          (fun y : ℤ_[p] ↦ (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n) =
        PadicInt.qVolkenbornIntegral p q
          (fun y : ℤ_[p] ↦ ∑ l ∈ Finset.range (n + 1),
            ((n.choose l : K) * x ^ l) * (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ (n - l)) := by
    refine PadicInt.qVolkenbornIntegral_congr fun y ↦ ?_
    rw [add_pow]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hcongr, hsum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [PadicInt.qVolkenbornIntegral_const_mul hq _ (contDiffOne_padicInt_coe_pow (n - l)),
    qBernoulliZeroWeightNumber_def]

/-- Convergence of the bosonic $q$-Volkenborn block sums (Eq. (1.1)) to
$\widetilde{B}_{n,q}(x)$ on $\lVert 1 - q \rVert < r_p$. -/
theorem tendsto_qVolkenbornSum_add_pow {q : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    (n : ℕ) (x : K) :
    Tendsto
      (PadicInt.qVolkenbornSum p q 1
        fun y : ℤ_[p] ↦ (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n)
      atTop (𝓝 (qBernoulliZeroWeightPoly p q n x)) := by
  rw [qBernoulliZeroWeightPoly_def]
  exact (contDiffOne_const_add_padicInt_coe_pow x n).tendsto_qVolkenbornSum hq (by decide)

end QBernoulliZeroWeight

end Papers.arxiv_1203_6399

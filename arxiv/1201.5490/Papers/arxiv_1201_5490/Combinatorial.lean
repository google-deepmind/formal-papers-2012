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

public import Papers.arxiv_1201_5490.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Combinatorial Identities, Shift Relations, and Multiplication Theorem (`arxiv-1201.5490`, §2)

This module formalizes Section 2 of Araci, Acikgoz, and Jolany (*p-adic interpolating function
associated with modified Dirichlet's type of twisted q-euler numbers and polynomials with weight
alpha*, `arXiv:1201.5490v1`), together with the algebraic translation identities for
$\boldsymbol{E}_{n,q}^{(\alpha,w)}(x)$ from Section 1:

1. Appell / $q$-binomial translation identities (`modifiedEulerPoly_eq_sum_binomial_sub`,
   `modifiedEulerPoly_eq_sum_binomial`, `modifiedEulerPolyRat_eq_sum_binomial`,
   `modifiedDirichletEulerPoly_eq_sum_binomial`).
2. The repaired $n$-step difference formulas (`modifiedDirichletEulerPoly_add_natCast_shifted`,
   `modifiedDirichletEulerPoly_add_natCast_dvd`,
   `modifiedDirichletEulerPoly_add_natCast_dvd_qInt`, and `modifiedEulerPoly_add_natCast`), plus
   the counterexample `exists_counterexample_difference_theorem_not_dvd` when $d \nmid n$.
3. The multiplication / distribution theorem for odd conductors $d$, in cleared-denominator and
   divided forms (`modifiedDirichletEulerPoly_eq_distribution`,
   `modifiedDirichletEulerPoly_eq_div_distribution`,
   `modifiedDirichletEulerPoly_intCast_eq_distribution`,
   `modifiedDirichletEulerPoly_intCast_eq_div_distribution`).

## Main declarations

* `Papers.arxiv_1201_5490.modifiedEulerPoly_eq_sum_binomial`
* `Papers.arxiv_1201_5490.modifiedEulerPoly_eq_sum_binomial_sub`
* `Papers.arxiv_1201_5490.modifiedEulerPolyRat_eq_sum_binomial`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerPoly_eq_sum_binomial`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerPoly_add_natCast_shifted`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerPoly_add_natCast_dvd`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerPoly_add_natCast_dvd_qInt`
* `Papers.arxiv_1201_5490.modifiedEulerPoly_add_natCast`
* `Papers.arxiv_1201_5490.exists_counterexample_difference_theorem_not_dvd`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerPoly_eq_distribution`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerPoly_eq_div_distribution`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerPoly_intCast_eq_distribution`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerPoly_intCast_eq_div_distribution`

## Source correspondence

* Section 1, Eq. (1.7) (lines 540–546): `modifiedEulerPoly_eq_sum_binomial_sub`,
  `modifiedEulerPoly_eq_sum_binomial`, `modifiedEulerPolyRat_eq_sum_binomial`
* Section 2, Theorem 3 / Eq. (2.8) (lines 830–849):
  `modifiedDirichletEulerPoly_eq_sum_binomial`
* Section 2, Theorem 4 (lines 866–885): `modifiedDirichletEulerPoly_add_natCast_shifted`,
  `modifiedDirichletEulerPoly_add_natCast_dvd`,
  `modifiedDirichletEulerPoly_add_natCast_dvd_qInt`, `modifiedEulerPoly_add_natCast`,
  `exists_counterexample_difference_theorem_not_dvd`
* Section 2, Theorem 5 / Eq. (2.10) (lines 887–931):
  `modifiedDirichletEulerPoly_eq_distribution`,
  `modifiedDirichletEulerPoly_eq_div_distribution`,
  `modifiedDirichletEulerPoly_intCast_eq_distribution`,
  `modifiedDirichletEulerPoly_intCast_eq_div_distribution`

## Formalization notes

* Section 2, Theorem 4 (lines 866–885): the displayed $n$-step difference identity treats
  $\chi(\xi + n)$ as $\chi(\xi)$, which holds unconditionally when $d \mid n$
  (`modifiedDirichletEulerPoly_add_natCast_dvd`,
  `modifiedDirichletEulerPoly_add_natCast_dvd_qInt`) or when $\chi(\xi + n)$ is retained inside
  the integral (`modifiedDirichletEulerPoly_add_natCast_shifted`). When $d \nmid n$, the
  unguarded identity fails (`exists_counterexample_difference_theorem_not_dvd`).
-/

public section

namespace Papers.arxiv_1201_5490

section TranslationIdentities

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Translation / $q$-binomial formula for `modifiedEulerPoly` on `ℤ_[p]`:
$\boldsymbol{E}_{n,q}^{(\alpha,w)}(x) =
\sum_{l=0}^n \binom{n}{l} q_\alpha^{x l} \boldsymbol{E}_{l,q}^{(\alpha,w)}
[x]_{q_\alpha}^{n-l}$. -/
theorem modifiedEulerPoly_eq_sum_binomial (hp2 : p ≠ 2) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1) (n : ℕ) (x : ℤ_[p]) :
    modifiedEulerPoly p hp2 q q_α w hq hq_α hw n x =
      ∑ l ∈ Finset.range (n + 1), (n.choose l : K) *
        PadicInt.padicQPow p q_α hq_α x ^ l *
        modifiedEulerNumber p hp2 q q_α w hq hq_α hw l *
        PadicInt.padicQBracket p q_α hq_α x ^ (n - l) := by
  have hfn :
      (⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ) * PadicInt.padicQPow p w hw ξ *
          PadicInt.padicQBracket p q_α hq_α (x + ξ) ^ n, by fun_prop⟩ : C(ℤ_[p], K)) =
      ∑ l ∈ Finset.range (n + 1),
        ((n.choose l : K) * PadicInt.padicQPow p q_α hq_α x ^ l *
            PadicInt.padicQBracket p q_α hq_α x ^ (n - l)) •
          (⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ) * PadicInt.padicQPow p w hw ξ *
              PadicInt.padicQBracket p q_α hq_α (0 + ξ) ^ l, by fun_prop⟩ : C(ℤ_[p], K)) := by
    ext ξ
    simp only [ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, zero_add]
    rw [PadicInt.padicQBracket_add, add_comm (PadicInt.padicQBracket p q_α hq_α x), add_pow,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_pow]
    ring
  rw [modifiedEulerPoly_def, hfn, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← modifiedEulerPoly_def, ← modifiedEulerNumber_def]
  ring

/-- Reflected $q$-binomial translation formula for `modifiedEulerPoly` on `ℤ_[p]`:
$\boldsymbol{E}_{n,q}^{(\alpha,w)}(x) =
\sum_{k=0}^n \binom{n}{k} q_\alpha^{(n-k)x} \boldsymbol{E}_{n-k,q}^{(\alpha,w)}
[x]_{q_\alpha}^k$. -/
theorem modifiedEulerPoly_eq_sum_binomial_sub (hp2 : p ≠ 2) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1) (n : ℕ) (x : ℤ_[p]) :
    modifiedEulerPoly p hp2 q q_α w hq hq_α hw n x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : K) *
        PadicInt.padicQPow p q_α hq_α x ^ (n - k) *
        modifiedEulerNumber p hp2 q q_α w hq hq_α hw (n - k) *
        PadicInt.padicQBracket p q_α hq_α x ^ k := by
  rw [modifiedEulerPoly_eq_sum_binomial, ← Finset.sum_range_reflect _ (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Nat.add_sub_cancel, Nat.choose_symm hkn, Nat.sub_sub_self hkn]

/-- Translation / $q$-binomial formula for `modifiedEulerPolyRat` at `x : ℚ`:
$\boldsymbol{E}_{n,q}^{(\alpha,w)}(x) =
\sum_{l=0}^n \binom{n}{l} q_\alpha^{x l} \boldsymbol{E}_{l,q}^{(\alpha,w)}
[x]_{q_\alpha}^{n-l}$. -/
theorem modifiedEulerPolyRat_eq_sum_binomial (hp2 : p ≠ 2) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ < Padic.expRadius p) (hw : ‖w - 1‖ < 1) (n : ℕ) (x : ℚ)
    (hx : ‖(x : K)‖ * ‖1 - q_α‖ < Padic.expRadius p) :
    modifiedEulerPolyRat p hp2 q q_α w hq hq_α hw n x hx =
      ∑ l ∈ Finset.range (n + 1), (n.choose l : K) *
        Padic.qPow q_α (x : K) ^ l *
        modifiedEulerNumber p hp2 q q_α w hq
          (by rw [norm_sub_rev]; exact hq_α.trans Padic.expRadius_lt_one) hw l *
        Padic.qBracket q_α (x : K) ^ (n - l) := by
  have hq_α1 : ‖q_α - 1‖ < 1 := by
    rw [norm_sub_rev]; exact hq_α.trans Padic.expRadius_lt_one
  have hc_qbr : Continuous fun ξ : ℤ_[p] ↦
      Padic.qBracket q_α ((x : K) + algebraMap ℚ_[p] K (ξ : ℚ_[p])) := by
    have hc :=
      (Padic.contDiffOne_qBracket_affine (p := p) (K := K) hq_α hx norm_one.le).continuous
    simpa only [one_mul] using hc
  have hfn :
      (⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ) * PadicInt.padicQPow p w hw ξ *
          Padic.qBracket q_α ((x : K) + algebraMap ℚ_[p] K (ξ : ℚ_[p])) ^ n,
          Continuous.mul
            ((PadicInt.padicQPow p q hq).continuous.comp continuous_neg |>.mul
              (PadicInt.padicQPow p w hw).continuous)
            (hc_qbr.pow n)⟩ :
        C(ℤ_[p], K)) =
      ∑ l ∈ Finset.range (n + 1),
        ((n.choose l : K) * Padic.qPow q_α (x : K) ^ l *
            Padic.qBracket q_α (x : K) ^ (n - l)) •
          (⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ) * PadicInt.padicQPow p w hw ξ *
              PadicInt.padicQBracket p q_α hq_α1 (0 + ξ) ^ l, by fun_prop⟩ : C(ℤ_[p], K)) := by
    ext ξ
    simp only [ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, zero_add]
    have hξ : ‖algebraMap ℚ_[p] K (ξ : ℚ_[p])‖ * ‖1 - q_α‖ < Padic.expRadius p := by
      rw [norm_algebraMap', PadicInt.norm_coe]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one ξ)).trans_lt hq_α
    rw [Padic.qBracket_add hq_α hx hξ, add_comm (Padic.qBracket q_α (x : K)), add_pow,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_pow, Padic.qBracket_eq_padicQBracket hq_α ξ]
    ring
  rw [modifiedEulerPolyRat_def, hfn, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← modifiedEulerPoly_def, ← modifiedEulerNumber_def]
  ring

/-- Translation / $q$-binomial formula for `modifiedDirichletEulerPoly`:
$\widetilde{E}_{n,q}^{(\alpha,w)}(x \mid \chi) =
\sum_{l=0}^n \binom{n}{l} q_\alpha^{x l} \widetilde{E}_{l,q}^{(\alpha,w)}(\chi)
[x]_{q_\alpha}^{n-l}$. -/
theorem modifiedDirichletEulerPoly_eq_sum_binomial (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (q q_α w : K) (hq : ‖q - 1‖ < 1) (hq_α : ‖q_α - 1‖ < 1)
    (hw : ‖w - 1‖ < 1) (n : ℕ) (x : ℤ_[p]) :
    modifiedDirichletEulerPoly p hp2 hd χ q q_α w hq hq_α hw n x =
      ∑ l ∈ Finset.range (n + 1), (n.choose l : K) *
        PadicInt.padicQPow p q_α hq_α (x * (l : ℤ_[p])) *
        modifiedDirichletEulerNumber p hp2 hd χ q q_α w hq hq_α hw l *
        PadicInt.padicQBracket p q_α hq_α x ^ (n - l) := by
  have hfn :
      (⟨fun ξ : Xd p d ↦ PadicInt.padicQPow p q hq (-ξ.toPadicInt) * χ ξ.toZMod *
          PadicInt.padicQPow p w hw ξ.toPadicInt *
          PadicInt.padicQBracket p q_α hq_α (x + ξ.toPadicInt) ^ n, by fun_prop⟩ :
        C(Xd p d, K)) =
      ∑ l ∈ Finset.range (n + 1),
        ((n.choose l : K) * PadicInt.padicQPow p q_α hq_α (x * (l : ℤ_[p])) *
            PadicInt.padicQBracket p q_α hq_α x ^ (n - l)) •
          (⟨fun ξ : Xd p d ↦ PadicInt.padicQPow p q hq (-ξ.toPadicInt) * χ ξ.toZMod *
              PadicInt.padicQPow p w hw ξ.toPadicInt *
              PadicInt.padicQBracket p q_α hq_α (0 + ξ.toPadicInt) ^ l, by fun_prop⟩ :
            C(Xd p d, K)) := by
    ext ξ
    simp only [ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, zero_add]
    rw [PadicInt.padicQBracket_add, add_comm (PadicInt.padicQBracket p q_α hq_α x), add_pow,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hpow_l : PadicInt.padicQPow p q_α hq_α x ^ l =
        PadicInt.padicQPow p q_α hq_α (x * (l : ℤ_[p])) := by
      have hql : ‖q_α ^ l - 1‖ < 1 := by
        simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq_α l
      rw [← PadicInt.padicQPow_mul_exp hq_α l x (hn := hql)]
      have hz := PadicInt.padicQPow_zpow_left hq_α (l : ℤ)
        (hm := by simpa only [zpow_natCast] using hql) x
      simpa only [zpow_natCast, Int.cast_natCast, mul_comm] using hz
    rw [mul_pow, hpow_l]
    ring
  rw [modifiedDirichletEulerPoly_def, hfn, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← modifiedDirichletEulerPoly_def, ← modifiedDirichletEulerNumber_def]
  ring

end TranslationIdentities

section DifferenceTheorem

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- General $n$-step difference relation on $X_d$: retaining the shifted character $\chi(\xi + n)$
inside the $X_d$ integral gives an identity valid for every positive integer $n \ge 1$. -/
theorem modifiedDirichletEulerPoly_add_natCast_shifted (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (q q_α w : K) (hq : ‖q - 1‖ < 1) (hq_α : ‖q_α - 1‖ < 1)
    (hw : ‖w - 1‖ < 1) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    w ^ n * fermionicQIntegralXd p d hp2 hd q hq
        ⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ.toPadicInt) * χ (ξ.toZMod + n) *
            PadicInt.padicQPow p w hw ξ.toPadicInt *
            PadicInt.padicQBracket p q_α hq_α (n + ξ.toPadicInt) ^ m,
          by fun_prop⟩ +
      (-1 : K) ^ (n - 1) * modifiedDirichletEulerNumber p hp2 hd χ q q_α w hq hq_α hw m =
      (-1 : K) ^ (n - 1) * (1 + q) * ∑ l ∈ Finset.range n,
        (-1 : K) ^ l * χ l * w ^ l * PadicInt.padicQBracket p q_α hq_α l ^ m := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let f : C(Xd p d, K) :=
    ⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ.toPadicInt) * χ ξ.toZMod *
        PadicInt.padicQPow p w hw ξ.toPadicInt *
        PadicInt.padicQBracket p q_α hq_α ξ.toPadicInt ^ m,
      by fun_prop⟩
  let g : C(Xd p d, K) :=
    ⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ.toPadicInt) *
        χ (ξ.toZMod + ((n + 1 : ℕ) : ZMod d)) *
        PadicInt.padicQPow p w hw ξ.toPadicInt *
        PadicInt.padicQBracket p q_α hq_α (((n + 1 : ℕ) : ℤ_[p]) + ξ.toPadicInt) ^ m,
      by fun_prop⟩
  have hshift := fermionicQIntegralXd_add_natCast hp2 hd hq f (n + 1)
  have hq0 : q ≠ 0 := PadicInt.ne_zero_of_norm_sub_one_lt_one hq
  have hf_shift : f.comp (Xd.shiftMap p d hd.pos.ne' (n + 1)) =
      ((q⁻¹ ^ (n + 1)) * w ^ (n + 1)) • g := by
    ext ξ
    simp only [f, g, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
      smul_eq_mul, Xd.toZMod_shiftMap, Xd.toPadicInt_shiftMap]
    have hqp : PadicInt.padicQPow p q hq (-(ξ.toPadicInt + ((n + 1 : ℕ) : ℤ_[p]))) =
        (q⁻¹) ^ (n + 1) * PadicInt.padicQPow p q hq (-ξ.toPadicInt) := by
      rw [neg_add, PadicInt.padicQPow_add,
        PadicInt.padicQPow_neg q hq ((n + 1 : ℕ) : ℤ_[p]), PadicInt.padicQPow_natCast, inv_pow]
      ring
    have hwp : PadicInt.padicQPow p w hw (ξ.toPadicInt + ((n + 1 : ℕ) : ℤ_[p])) =
        w ^ (n + 1) * PadicInt.padicQPow p w hw ξ.toPadicInt := by
      rw [PadicInt.padicQPow_add, PadicInt.padicQPow_natCast]; ring
    rw [show ((n + 1 : ℕ) : ℤ_[p]) + ξ.toPadicInt = ξ.toPadicInt + ((n + 1 : ℕ) : ℤ_[p]) from
      add_comm _ _, hqp, hwp]
    ring
  rw [hf_shift, map_smul, smul_eq_mul, smul_eq_mul] at hshift
  have hfirst : (-q) ^ (n + 1) * ((q⁻¹ ^ (n + 1) * w ^ (n + 1)) *
      fermionicQIntegralXd p d hp2 hd q hq g) =
      (-1 : K) ^ (n + 1) * (w ^ (n + 1) * fermionicQIntegralXd p d hp2 hd q hq g) := by
    have hcancel : (-q) ^ (n + 1) * (q⁻¹ ^ (n + 1) * w ^ (n + 1)) =
        (-1 : K) ^ (n + 1) * w ^ (n + 1) := by
      rw [neg_eq_neg_one_mul q, mul_pow, inv_pow]
      calc ((-1 : K) ^ (n + 1) * q ^ (n + 1)) * ((q ^ (n + 1))⁻¹ * w ^ (n + 1))
          = (-1 : K) ^ (n + 1) * (q ^ (n + 1) * (q ^ (n + 1))⁻¹) * w ^ (n + 1) := by ring
        _ = (-1 : K) ^ (n + 1) * w ^ (n + 1) := by
            rw [mul_inv_cancel₀ (pow_ne_zero _ hq0), mul_one]
    rw [← mul_assoc, hcancel, mul_assoc]
  have hfinite : ∑ l ∈ Finset.range (n + 1), (-q) ^ l • f (Xd.ofNat p d hd.pos.ne' l) =
      ∑ l ∈ Finset.range (n + 1),
        (-1 : K) ^ l * χ l * w ^ l * PadicInt.padicQBracket p q_α hq_α l ^ m := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [f, ContinuousMap.coe_mk, Xd.toPadicInt_ofNat, Xd.toZMod_ofNat, smul_eq_mul]
    rw [PadicInt.padicQPow_neg, PadicInt.padicQPow_natCast, PadicInt.padicQPow_natCast,
      neg_eq_neg_one_mul q, mul_pow]
    calc (-1 : K) ^ l * q ^ l * ((q ^ l)⁻¹ * χ l * w ^ l *
          PadicInt.padicQBracket p q_α hq_α l ^ m)
        = (q ^ l * (q ^ l)⁻¹) *
            ((-1 : K) ^ l * χ l * w ^ l * PadicInt.padicQBracket p q_α hq_α l ^ m) := by ring
      _ = (-1 : K) ^ l * χ l * w ^ l * PadicInt.padicQBracket p q_α hq_α l ^ m := by
          rw [mul_inv_cancel₀ (pow_ne_zero l hq0), one_mul]
  have hf0 : fermionicQIntegralXd p d hp2 hd q hq f =
      modifiedDirichletEulerNumber p hp2 hd χ q q_α w hq hq_α hw m := by
    rw [modifiedDirichletEulerNumber_def, modifiedDirichletEulerPoly_def]
    congr 1; ext ξ; simp [f]
  rw [hfirst, hfinite, hf0, smul_eq_mul] at hshift
  have hmul := congrArg (fun z : K ↦ (-1 : K) ^ n * z) hshift
  have hneg1 : (-1 : K) ^ n * (-1 : K) ^ (n + 1) = (-1 : K) := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  simp only [mul_add] at hmul
  rw [← mul_assoc, hneg1, neg_one_mul] at hmul
  have hres : w ^ (n + 1) * fermionicQIntegralXd p d hp2 hd q hq g +
      (-1 : K) ^ n * modifiedDirichletEulerNumber p hp2 hd χ q q_α w hq hq_α hw m =
      (-1 : K) ^ n * ((1 + q) * ∑ l ∈ Finset.range (n + 1),
        (-1 : K) ^ l * χ l * w ^ l * PadicInt.padicQBracket p q_α hq_α l ^ m) := by
    linear_combination -hmul
  simpa only [g, Nat.add_sub_cancel, mul_assoc, Nat.cast_add, Nat.cast_one] using hres

/-- Period-aligned $n$-step difference theorem when $d \mid n$ and $1 \le n$ (where
$\chi(\xi + n) = \chi(\xi)$ holds identically on $X_d$):
$w^n \widetilde{E}_{m,q}^{(\alpha,w)}(n \mid \chi) + (-1)^{n-1}
\widetilde{E}_{m,q}^{(\alpha,w)}(\chi) =
(-1)^{n-1}(1 + q) \sum_{l=0}^{n-1} (-1)^l \chi(l) w^l [l]_{q_\alpha}^m$. -/
theorem modifiedDirichletEulerPoly_add_natCast_dvd (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (q q_α w : K) (hq : ‖q - 1‖ < 1) (hq_α : ‖q_α - 1‖ < 1)
    (hw : ‖w - 1‖ < 1) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (hdvd : d ∣ n) :
    w ^ n * modifiedDirichletEulerPoly p hp2 hd χ q q_α w hq hq_α hw m (n : ℤ_[p]) +
      (-1 : K) ^ (n - 1) * modifiedDirichletEulerNumber p hp2 hd χ q q_α w hq hq_α hw m =
      (-1 : K) ^ (n - 1) * (1 + q) * ∑ l ∈ Finset.range n,
        (-1 : K) ^ l * χ l * w ^ l * PadicInt.padicQBracket p q_α hq_α l ^ m := by
  have hn0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff n d).mpr hdvd
  have hsh := modifiedDirichletEulerPoly_add_natCast_shifted hp2 hd χ q q_α w hq hq_α hw m hn
  rwa [show fermionicQIntegralXd p d hp2 hd q hq
        ⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ.toPadicInt) * χ (ξ.toZMod + n) *
            PadicInt.padicQPow p w hw ξ.toPadicInt *
            PadicInt.padicQBracket p q_α hq_α (n + ξ.toPadicInt) ^ m,
          by fun_prop⟩ =
      modifiedDirichletEulerPoly p hp2 hd χ q q_α w hq hq_α hw m (n : ℤ_[p]) by
    rw [modifiedDirichletEulerPoly_def]
    congr 1; ext ξ; simp only [ContinuousMap.coe_mk, hn0, add_zero]] at hsh

/-- Period-aligned $n$-step difference theorem in $[2]_q$ form when $1 \le n$ and $d \mid n$:
$w^n \widetilde{E}_{m,q}^{(\alpha,w)}(n \mid \chi) + (-1)^{n-1}
\widetilde{E}_{m,q}^{(\alpha,w)}(\chi) =
[2]_q \sum_{l=0}^{n-1} (-1)^{n-1-l} \chi(l) w^l [l]_{q_\alpha}^m$. -/
theorem modifiedDirichletEulerPoly_add_natCast_dvd_qInt (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (q q_α w : K) (hq : ‖q - 1‖ < 1) (hq_α : ‖q_α - 1‖ < 1)
    (hw : ‖w - 1‖ < 1) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (hdvd : d ∣ n) :
    w ^ n * modifiedDirichletEulerPoly p hp2 hd χ q q_α w hq hq_α hw m (n : ℤ_[p]) +
      (-1 : K) ^ (n - 1) * modifiedDirichletEulerNumber p hp2 hd χ q q_α w hq hq_α hw m =
      QAnalogue.qInt q 2 * ∑ l ∈ Finset.range n,
        (-1 : K) ^ (n - 1 - l) * χ l * w ^ l * PadicInt.padicQBracket p q_α hq_α l ^ m := by
  rw [modifiedDirichletEulerPoly_add_natCast_dvd hp2 hd χ q q_α w hq hq_α hw m hn hdvd]
  have hq2 : QAnalogue.qInt q 2 = 1 + q := by simp [QAnalogue.qInt_succ, QAnalogue.qInt_zero]
  rw [hq2, mul_comm ((-1 : K) ^ (n - 1)) (1 + q), mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : n - 1 = (n - 1 - l) + l := by have := Finset.mem_range.mp hl; omega
  have hsign : (-1 : K) ^ (n - 1) * (-1 : K) ^ l = (-1 : K) ^ (n - 1 - l) := by
    conv_lhs => rw [hln, pow_add]
    rw [mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  calc (-1 : K) ^ (n - 1) * ((-1 : K) ^ l * χ l * w ^ l *
        PadicInt.padicQBracket p q_α hq_α l ^ m)
      = ((-1 : K) ^ (n - 1) * (-1 : K) ^ l) * χ l * w ^ l *
          PadicInt.padicQBracket p q_α hq_α l ^ m := by ring
    _ = (-1 : K) ^ (n - 1 - l) * χ l * w ^ l * PadicInt.padicQBracket p q_α hq_α l ^ m := by
        rw [hsign]

/-- Unweighted $n$-step difference relation (`d = 1`, `χ = 1`, `1 ≤ n`) for `modifiedEulerPoly`:
$w^n \boldsymbol{E}_{m,q}^{(\alpha,w)}(n) + (-1)^{n-1} \boldsymbol{E}_{m,q}^{(\alpha,w)} =
(-1)^{n-1}(1 + q) \sum_{l=0}^{n-1} (-1)^l w^l [l]_{q_\alpha}^m$. -/
theorem modifiedEulerPoly_add_natCast (hp2 : p ≠ 2) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    w ^ n * modifiedEulerPoly p hp2 q q_α w hq hq_α hw m (n : ℤ_[p]) +
      (-1 : K) ^ (n - 1) * modifiedEulerNumber p hp2 q q_α w hq hq_α hw m =
      (-1 : K) ^ (n - 1) * (1 + q) * ∑ l ∈ Finset.range n,
        (-1 : K) ^ l * w ^ l * PadicInt.padicQBracket p q_α hq_α l ^ m := by
  have h := modifiedDirichletEulerPoly_add_natCast_dvd hp2 odd_one (1 : DirichletCharacter K 1)
    q q_α w hq hq_α hw m hn (one_dvd n)
  have h1 : ∀ l : ℕ, ((1 : DirichletCharacter K 1) (l : ZMod 1)) = 1 := fun l ↦ by
    rw [Subsingleton.elim (l : ZMod 1) (0 : ZMod 1)]
    exact MulChar.one_apply (isUnit_of_subsingleton (0 : ZMod 1))
  simpa only [modifiedDirichletEulerPoly_one_eq, modifiedDirichletEulerNumber_def,
    modifiedEulerNumber_def, h1, mul_one] using h

end DifferenceTheorem

section DifferenceCounterexample

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Explicit counterexample over $\mathbb{C}_5$ (`p = 5`, odd conductor `d = 3`, primitive
quadratic character $\chi_3$, `q = q_α = 6`, `w = 1 ∈ T_5`, `m = 0`, `n = 1` with `d ∤ n`)
showing that the unguarded $n$-step difference identity fails without $d \mid n$. -/
theorem exists_counterexample_difference_theorem_not_dvd :
    ∃ (hp2 : (5 : ℕ) ≠ 2) (d : ℕ) (hd : Odd d) (χ : DirichletCharacter ℂ_[5] d)
      (q q_α w : ℂ_[5]) (hq : ‖q - 1‖ < 1) (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1)
      (m n : ℕ),
      χ.IsPrimitive ∧ χ.conductor = d ∧ ‖1 - q‖ < Padic.expRadius 5 ∧ q_α = q ∧ q_α ≠ 1 ∧
        IsPRootOfUnity 5 w ∧ 1 ≤ n ∧ ¬ d ∣ n ∧
        w ^ n * modifiedDirichletEulerPoly 5 hp2 hd χ q q_α w hq hq_α hw m (n : ℤ_[5]) +
            (-1 : ℂ_[5]) ^ (n - 1) *
              modifiedDirichletEulerNumber 5 hp2 hd χ q q_α w hq hq_α hw m ≠
          QAnalogue.qInt q 2 * ∑ l ∈ Finset.range n,
            (-1 : ℂ_[5]) ^ (n - 1 - l) * χ l * w ^ l *
              PadicInt.padicQBracket 5 q_α hq_α l ^ m := by
  have hp2 : (5 : ℕ) ≠ 2 := by decide
  have hd : Odd 3 := by decide
  let χ₃ : DirichletCharacter ℂ_[5] 3 :=
    (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ_[5])
  have hcond : χ₃.conductor = 3 := by
    have h := DirichletCharacter.conductor_changeLevel_quadraticChar
      (p := 3) (R := ℂ_[5]) (N := 3) (by rw [ringChar.eq_zero]; decide)
      (by decide) (dvd_refl 3)
    rwa [DirichletCharacter.changeLevel_self] at h
  have hprim : χ₃.IsPrimitive := (DirichletCharacter.isPrimitive_def χ₃).mpr hcond
  have h1q_rad : ‖(1 : ℂ_[5]) - (6 : ℂ_[5])‖ < Padic.expRadius 5 := by
    have hnorm : ‖(1 : ℂ_[5]) - (6 : ℂ_[5])‖ = (5 : ℝ)⁻¹ := by
      have h5 : (1 : ℂ_[5]) - (6 : ℂ_[5]) = -(algebraMap ℚ_[5] ℂ_[5] (5 : ℚ_[5])) := by
        rw [map_ofNat]; norm_num
      rw [h5, norm_neg, norm_algebraMap']
      exact Padic.norm_p (p := 5)
    rw [hnorm, Padic.expRadius_def, ← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hq : ‖(6 : ℂ_[5]) - 1‖ < 1 := by
    rw [norm_sub_rev]; exact h1q_rad.trans Padic.expRadius_lt_one
  have hq1 : (6 : ℂ_[5]) ≠ 1 := by norm_num
  have hw : ‖(1 : ℂ_[5]) - 1‖ < 1 := by simp
  refine ⟨hp2, 3, hd, χ₃, 6, 6, 1, hq, hq, hw, 0, 1, hprim, hcond, h1q_rad, rfl, hq1,
    isPRootOfUnity_one 5, le_rfl, by decide, ?_⟩
  have hχ0 : χ₃ (0 : ZMod 3) = 0 := χ₃.map_zero
  have hχ1 : χ₃ (1 : ZMod 3) = 1 := map_one χ₃
  have hχ2 : χ₃ (2 : ZMod 3) = -1 := by
    simp only [χ₃, MulChar.ringHomComp_apply, eq_intCast]
    have hns : ¬IsSquare (2 : ZMod 3) := by decide
    rw [quadraticChar_neg_one_iff_not_isSquare.mpr hns, Int.cast_neg, Int.cast_one]
  have heval : ∀ x : ℤ_[5],
      modifiedDirichletEulerPoly 5 hp2 hd χ₃ 6 6 1 hq hq hw 0 x = -7 := fun x ↦ by
    rw [modifiedDirichletEulerPoly_eq_closed_form hp2 hd χ₃ hq hq hq1 hw 0 x]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, hχ0, hχ1, hχ2]
    norm_num
  rw [modifiedDirichletEulerNumber_def, heval (1 : ℕ), heval 0]
  simp only [Finset.sum_range_one, Nat.cast_zero, hχ0, mul_zero, zero_mul]
  norm_num

end DifferenceCounterexample

section DistributionTheorem

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

omit [IsUltrametricDist K] in
private lemma padicQPow_natCast_mul_left {u : K} (hu : ‖u - 1‖ < 1)
    (d : ℕ) {hud : ‖u ^ d - 1‖ < 1} (x : ℤ_[p]) :
    PadicInt.padicQPow p u hu ((d : ℤ_[p]) * x) = PadicInt.padicQPow p (u ^ d) hud x := by
  rw [← Int.cast_natCast d, ← PadicInt.padicQPow_zpow_left hu (d : ℤ)
    (hm := by simpa only [zpow_natCast] using hud)]
  simp only [zpow_natCast]

omit [IsUltrametricDist K] in
private lemma padicQBracket_natCast_mul_left {u : K} (hu : ‖u - 1‖ < 1)
    (d : ℕ) {hud : ‖u ^ d - 1‖ < 1} (x : ℤ_[p]) :
    PadicInt.padicQBracket p u hu ((d : ℤ_[p]) * x) =
      QAnalogue.qInt u d * PadicInt.padicQBracket p (u ^ d) hud x := by
  by_cases hu1 : u = 1
  · subst hu1
    simp only [one_pow, PadicInt.padicQBracket_one_left, map_mul, map_natCast,
      QAnalogue.qInt_one_left]
  · refine mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hu1)) ?_
    rw [PadicInt.one_sub_mul_padicQBracket, ← mul_assoc, QAnalogue.one_sub_mul_qInt,
      PadicInt.one_sub_mul_padicQBracket, padicQPow_natCast_mul_left]

omit [hp : Fact p.Prime] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] in
private lemma one_add_mul_qInt_neg {d : ℕ} (hd : Odd d) (q : K) :
    (1 + q) * QAnalogue.qInt (-q) d = 1 + q ^ d := by
  have hmul := QAnalogue.one_sub_mul_qInt (-q) d
  rw [sub_neg_eq_add, show (-q) ^ d = -(q ^ d) by
    rw [neg_eq_neg_one_mul q, mul_pow, hd.neg_one_pow, neg_one_mul], sub_neg_eq_add] at hmul
  exact hmul

omit [CompleteSpace K] in
private lemma qInt_neg_ne_zero (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d) {q : K} (hq : ‖q - 1‖ < 1) :
    QAnalogue.qInt (-q) d ≠ 0 := by
  have hqd_ne : 1 + q ^ d ≠ 0 := by
    simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hq d
  exact right_ne_zero_of_mul (one_add_mul_qInt_neg hd q ▸ hqd_ne)

/-- **Multiplication / distribution theorem** on `ℤ_[p]`: for odd $d \ge 1$ with
$\lVert q_\alpha - 1 \rVert < 1$ and $p \nmid d$,
$[d]_{-q} \widetilde{E}_{n,q}^{(\alpha,w)}(x \mid \chi) =
[d]_{q_\alpha}^n \sum_{a=0}^{d-1} (-1)^a w^a \chi(a)
\boldsymbol{E}_{n,q^d}^{(\alpha,w^d)}\!\left(\frac{x+a}{d}\right)$,
where $(x + a)/d$ denotes $(x + a) \cdot d^{-1}$ in $\mathbb{Z}_p$. -/
theorem modifiedDirichletEulerPoly_eq_distribution (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hpd : ¬ p ∣ d) (χ : DirichletCharacter K d) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1) (n : ℕ) (x : ℤ_[p]) :
    QAnalogue.qInt (-q) d *
        modifiedDirichletEulerPoly p hp2 hd χ q q_α w hq hq_α hw n x =
      QAnalogue.qInt q_α d ^ n * ∑ a ∈ Finset.range d, (-1 : K) ^ a * w ^ a * χ a *
        modifiedEulerPoly p hp2 (q ^ d) (q_α ^ d) (w ^ d)
          (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq d)
          (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq_α d)
          (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hw d)
          n ((x + (a : ℤ_[p])) * (d : ℤ_[p]).inv) := by
  have hqd : ‖q ^ d - 1‖ < 1 := by
    simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq d
  have hq_αd : ‖q_α ^ d - 1‖ < 1 := by
    simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq_α d
  have hwd : ‖w ^ d - 1‖ < 1 := by
    simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hw d
  have hq0 : q ≠ 0 := PadicInt.ne_zero_of_norm_sub_one_lt_one hq
  have hqd_ne : 1 + q ^ d ≠ 0 := by
    simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hq d
  have hd_norm : ‖(d : ℤ_[p])‖ = 1 := by
    rw [PadicInt.norm_def, PadicInt.coe_natCast, Padic.norm_natCast_eq_one_iff]
    exact hp.out.coprime_iff_not_dvd.mpr hpd
  have hdd_inv : (d : ℤ_[p]) * (d : ℤ_[p]).inv = 1 := PadicInt.mul_inv hd_norm
  let fXd : C(Xd p d, K) :=
    ⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ.toPadicInt) * χ ξ.toZMod *
        PadicInt.padicQPow p w hw ξ.toPadicInt *
        PadicInt.padicQBracket p q_α hq_α (x + ξ.toPadicInt) ^ n, by fun_prop⟩
  let term (a : ℕ) : K := modifiedEulerPoly p hp2 (q ^ d) (q_α ^ d) (w ^ d) hqd hq_αd hwd n
    ((x + (a : ℤ_[p])) * (d : ℤ_[p]).inv)
  rw [modifiedDirichletEulerPoly_def,
    fermionicQIntegralXd_eq_sum_fermionicQIntegral hp2 hd hq fXd]
  have hcoset : ∀ a ∈ Finset.range d,
      (-q) ^ a * PadicInt.fermionicQIntegral p hp2 (q ^ d) hqd
          (fXd.comp (Xd.cosetMap p d hd.pos.ne' a)) =
        ((-1 : K) ^ a * w ^ a * χ a * QAnalogue.qInt q_α d ^ n) * term a := by
    intro a _
    have hfn : fXd.comp (Xd.cosetMap p d hd.pos.ne' a) =
        ((q⁻¹ ^ a * w ^ a * χ a * QAnalogue.qInt q_α d ^ n)) •
          (⟨fun η ↦ PadicInt.padicQPow p (q ^ d) hqd (-η) *
              PadicInt.padicQPow p (w ^ d) hwd η *
              PadicInt.padicQBracket p (q_α ^ d) hq_αd
                ((x + (a : ℤ_[p])) * (d : ℤ_[p]).inv + η) ^ n, by fun_prop⟩ : C(ℤ_[p], K)) := by
      ext η
      simp only [fXd, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Xd.cosetMap_apply,
        Xd.toZMod_coset, Xd.toPadicInt_coset, ContinuousMap.smul_apply, smul_eq_mul]
      have hqp : PadicInt.padicQPow p q hq (-((a : ℤ_[p]) + (d : ℤ_[p]) * η)) =
          q⁻¹ ^ a * PadicInt.padicQPow p (q ^ d) hqd (-η) := by
        rw [neg_add, PadicInt.padicQPow_add, PadicInt.padicQPow_neg, PadicInt.padicQPow_natCast,
          inv_pow, ← mul_neg, padicQPow_natCast_mul_left hq d (-η)]
      have hwp : PadicInt.padicQPow p w hw ((a : ℤ_[p]) + (d : ℤ_[p]) * η) =
          w ^ a * PadicInt.padicQPow p (w ^ d) hwd η := by
        rw [PadicInt.padicQPow_add, PadicInt.padicQPow_natCast, padicQPow_natCast_mul_left hw d η]
      have hxp : x + ((a : ℤ_[p]) + (d : ℤ_[p]) * η) =
          (d : ℤ_[p]) * ((x + (a : ℤ_[p])) * (d : ℤ_[p]).inv + η) := by
        calc x + ((a : ℤ_[p]) + (d : ℤ_[p]) * η)
            = (x + (a : ℤ_[p])) * ((d : ℤ_[p]) * (d : ℤ_[p]).inv) + (d : ℤ_[p]) * η := by
              rw [hdd_inv, mul_one, add_assoc]
          _ = (d : ℤ_[p]) * ((x + (a : ℤ_[p])) * (d : ℤ_[p]).inv + η) := by ring
      rw [hqp, hwp, hxp, padicQBracket_natCast_mul_left hq_α d (hud := hq_αd), mul_pow]
      ring
    rw [hfn, map_smul, smul_eq_mul, ← modifiedEulerPoly_def]
    calc (-q) ^ a * ((q⁻¹ ^ a * w ^ a * χ a * QAnalogue.qInt q_α d ^ n) * term a)
        = (q ^ a * (q ^ a)⁻¹) *
            (((-1 : K) ^ a * w ^ a * χ a * QAnalogue.qInt q_α d ^ n) * term a) := by
          rw [neg_eq_neg_one_mul q, mul_pow, inv_pow]; ring
      _ = ((-1 : K) ^ a * w ^ a * χ a * QAnalogue.qInt q_α d ^ n) * term a := by
          rw [mul_inv_cancel₀ (pow_ne_zero a hq0), one_mul]
  simp only [smul_eq_mul]
  rw [Finset.sum_congr rfl hcoset]
  have hfactor : ∑ a ∈ Finset.range d,
      ((-1 : K) ^ a * w ^ a * χ a * QAnalogue.qInt q_α d ^ n) * term a =
      QAnalogue.qInt q_α d ^ n * ∑ a ∈ Finset.range d, (-1 : K) ^ a * w ^ a * χ a * term a := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hfactor]
  calc QAnalogue.qInt (-q) d * (((1 + q) / (1 + q ^ d)) *
        (QAnalogue.qInt q_α d ^ n * ∑ a ∈ Finset.range d, (-1 : K) ^ a * w ^ a * χ a * term a))
      = (((1 + q) * QAnalogue.qInt (-q) d) / (1 + q ^ d)) *
          (QAnalogue.qInt q_α d ^ n *
            ∑ a ∈ Finset.range d, (-1 : K) ^ a * w ^ a * χ a * term a) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    _ = QAnalogue.qInt q_α d ^ n * ∑ a ∈ Finset.range d, (-1 : K) ^ a * w ^ a * χ a * term a := by
        rw [one_add_mul_qInt_neg hd q, div_self hqd_ne, one_mul]

/-- Divided multiplication / distribution formula on `ℤ_[p]` for odd $d$ with $p \nmid d$:
$\widetilde{E}_{n,q}^{(\alpha,w)}(x \mid \chi) =
\frac{[d]_{q_\alpha}^n}{[d]_{-q}} \sum_{a=0}^{d-1} (-1)^a w^a \chi(a)
\boldsymbol{E}_{n,q^d}^{(\alpha,w^d)}\!\left(\frac{x+a}{d}\right)$. -/
theorem modifiedDirichletEulerPoly_eq_div_distribution (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hpd : ¬ p ∣ d) (χ : DirichletCharacter K d) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1) (n : ℕ) (x : ℤ_[p]) :
    modifiedDirichletEulerPoly p hp2 hd χ q q_α w hq hq_α hw n x =
      (QAnalogue.qInt q_α d ^ n / QAnalogue.qInt (-q) d) *
        ∑ a ∈ Finset.range d, (-1 : K) ^ a * w ^ a * χ a *
          modifiedEulerPoly p hp2 (q ^ d) (q_α ^ d) (w ^ d)
            (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq d)
            (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq_α d)
            (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hw d)
            n ((x + (a : ℤ_[p])) * (d : ℤ_[p]).inv) := by
  have hne := qInt_neg_ne_zero hp2 hd hq
  apply mul_left_cancel₀ hne
  rw [modifiedDirichletEulerPoly_eq_distribution hp2 hd hpd χ q q_α w hq hq_α hw n x,
    ← mul_assoc, mul_div_cancel₀ _ hne]

/-- Rational-argument distribution formula for arbitrary odd conductor $d$ (including when
$p \mid d$) and integer $m \in \mathbb{Z}$:
$[d]_{-q} \widetilde{E}_{n,q}^{(\alpha,w)}(m \mid \chi) =
[d]_{q_\alpha}^n \sum_{a=0}^{d-1} (-1)^a w^a \chi(a)
\boldsymbol{E}_{n,q^d}^{(\alpha,w^d)}\!\left(\frac{m + a}{d}\right)$. -/
theorem modifiedDirichletEulerPoly_intCast_eq_distribution (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ < Padic.expRadius p) (hw : ‖w - 1‖ < 1) (n : ℕ) (m : ℤ)
    (hm : ∀ a ∈ Finset.range d,
      ‖((((m + a : ℚ) / d : ℚ) : K))‖ * ‖1 - q_α ^ d‖ < Padic.expRadius p) :
    QAnalogue.qInt (-q) d *
        modifiedDirichletEulerPoly p hp2 hd χ q q_α w hq
          (by rw [norm_sub_rev]; exact hq_α.trans Padic.expRadius_lt_one) hw n (m : ℤ_[p]) =
      QAnalogue.qInt q_α d ^ n * ∑ a ∈ (Finset.range d).attach, (-1 : K) ^ a.1 * w ^ a.1 *
        χ a.1 *
        modifiedEulerPolyRat p hp2 (q ^ d) (q_α ^ d) (w ^ d)
          (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq d)
          (Padic.norm_one_sub_pow_lt_expRadius hq_α d)
          (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hw d)
          n ((m + a.1 : ℚ) / d) (hm a.1 a.2) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hq_α1 : ‖q_α - 1‖ < 1 := by
    rw [norm_sub_rev]; exact hq_α.trans Padic.expRadius_lt_one
  have hqd : ‖q ^ d - 1‖ < 1 := by
    simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq d
  have hq_αd : ‖1 - q_α ^ d‖ < Padic.expRadius p := Padic.norm_one_sub_pow_lt_expRadius hq_α d
  have hwd : ‖w ^ d - 1‖ < 1 := by
    simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hw d
  have hq0 : q ≠ 0 := PadicInt.ne_zero_of_norm_sub_one_lt_one hq
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  have hqd_ne : 1 + q ^ d ≠ 0 := by
    simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hq d
  let fXd : C(Xd p d, K) :=
    ⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ.toPadicInt) * χ ξ.toZMod *
        PadicInt.padicQPow p w hw ξ.toPadicInt *
        PadicInt.padicQBracket p q_α hq_α1 ((m : ℤ_[p]) + ξ.toPadicInt) ^ n, by fun_prop⟩
  let term (a : {a // a ∈ Finset.range d}) : K :=
    modifiedEulerPolyRat p hp2 (q ^ d) (q_α ^ d) (w ^ d) hqd hq_αd hwd n
      ((m + a.1 : ℚ) / d) (hm a.1 a.2)
  rw [modifiedDirichletEulerPoly_def,
    fermionicQIntegralXd_eq_sum_fermionicQIntegral hp2 hd hq fXd]
  have hcoset : ∀ a : {a // a ∈ Finset.range d},
      (-q) ^ a.1 * PadicInt.fermionicQIntegral p hp2 (q ^ d) hqd
          (fXd.comp (Xd.cosetMap p d hd.pos.ne' a.1)) =
        ((-1 : K) ^ a.1 * w ^ a.1 * χ a.1 * QAnalogue.qInt q_α d ^ n) * term a := by
    intro a
    have hc_qbr : Continuous fun η : ℤ_[p] ↦
        Padic.qBracket (q_α ^ d)
          ((((m + a.1 : ℚ) / d : ℚ) : K) + algebraMap ℚ_[p] K (η : ℚ_[p])) := by
      have hc := (Padic.contDiffOne_qBracket_affine (p := p) (K := K)
        hq_αd (hm a.1 a.2) norm_one.le).continuous
      simpa only [one_mul] using hc
    have hfn : fXd.comp (Xd.cosetMap p d hd.pos.ne' a.1) =
        (q⁻¹ ^ a.1 * w ^ a.1 * χ a.1 * QAnalogue.qInt q_α d ^ n) •
          (⟨fun η ↦ PadicInt.padicQPow p (q ^ d) hqd (-η) *
              PadicInt.padicQPow p (w ^ d) hwd η *
              Padic.qBracket (q_α ^ d)
                ((((m + a.1 : ℚ) / d : ℚ) : K) + algebraMap ℚ_[p] K (η : ℚ_[p])) ^ n,
            Continuous.mul
              ((PadicInt.padicQPow p (q ^ d) hqd).continuous.comp continuous_neg |>.mul
                (PadicInt.padicQPow p (w ^ d) hwd).continuous)
              (hc_qbr.pow n)⟩ : C(ℤ_[p], K)) := by
      ext η
      simp only [fXd, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Xd.cosetMap_apply,
        Xd.toZMod_coset, Xd.toPadicInt_coset, ContinuousMap.smul_apply, smul_eq_mul]
      have hqp : PadicInt.padicQPow p q hq (-((a.1 : ℤ_[p]) + (d : ℤ_[p]) * η)) =
          q⁻¹ ^ a.1 * PadicInt.padicQPow p (q ^ d) hqd (-η) := by
        rw [neg_add, PadicInt.padicQPow_add, PadicInt.padicQPow_neg, PadicInt.padicQPow_natCast,
          inv_pow, ← mul_neg, padicQPow_natCast_mul_left hq d (-η)]
      have hwp : PadicInt.padicQPow p w hw ((a.1 : ℤ_[p]) + (d : ℤ_[p]) * η) =
          w ^ a.1 * PadicInt.padicQPow p (w ^ d) hwd η := by
        rw [PadicInt.padicQPow_add, PadicInt.padicQPow_natCast, padicQPow_natCast_mul_left hw d η]
      have hbr : PadicInt.padicQBracket p q_α hq_α1
            ((m : ℤ_[p]) + ((a.1 : ℤ_[p]) + (d : ℤ_[p]) * η)) =
          QAnalogue.qInt q_α d * Padic.qBracket (q_α ^ d)
            ((((m + a.1 : ℚ) / d : ℚ) : K) + algebraMap ℚ_[p] K (η : ℚ_[p])) := by
        rw [← Padic.qBracket_eq_padicQBracket hq_α]
        have harg : algebraMap ℚ_[p] K
              (((m : ℤ_[p]) + ((a.1 : ℤ_[p]) + (d : ℤ_[p]) * η) : ℤ_[p]) : ℚ_[p]) =
            (d : K) * ((((m + a.1 : ℚ) / d : ℚ) : K) + algebraMap ℚ_[p] K (η : ℚ_[p])) := by
          simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_intCast,
            PadicInt.coe_natCast, map_add, map_mul, map_intCast, map_natCast, Rat.cast_div,
            Rat.cast_add, Rat.cast_intCast, Rat.cast_natCast]
          field_simp [hd0]; ring
        rw [harg, Padic.qBracket_natCast_mul hq_α d]
      rw [hqp, hwp, hbr, mul_pow]; ring
    rw [hfn, map_smul, smul_eq_mul,
      ← modifiedEulerPolyRat_def hp2 (q ^ d) (q_α ^ d) (w ^ d) hqd hq_αd hwd n
        ((m + a.1 : ℚ) / d) (hm a.1 a.2)]
    calc (-q) ^ a.1 * ((q⁻¹ ^ a.1 * w ^ a.1 * χ a.1 * QAnalogue.qInt q_α d ^ n) * term a)
        = (q ^ a.1 * (q ^ a.1)⁻¹) *
            (((-1 : K) ^ a.1 * w ^ a.1 * χ a.1 * QAnalogue.qInt q_α d ^ n) * term a) := by
          rw [neg_eq_neg_one_mul q, mul_pow, inv_pow]; ring
      _ = ((-1 : K) ^ a.1 * w ^ a.1 * χ a.1 * QAnalogue.qInt q_α d ^ n) * term a := by
          rw [mul_inv_cancel₀ (pow_ne_zero a.1 hq0), one_mul]
  simp only [smul_eq_mul]
  rw [← Finset.sum_attach (Finset.range d), Finset.sum_congr rfl fun a _ ↦ hcoset a]
  have hfactor : ∑ a ∈ (Finset.range d).attach,
      ((-1 : K) ^ a.1 * w ^ a.1 * χ a.1 * QAnalogue.qInt q_α d ^ n) * term a =
      QAnalogue.qInt q_α d ^ n * ∑ a ∈ (Finset.range d).attach,
        (-1 : K) ^ a.1 * w ^ a.1 * χ a.1 * term a := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hfactor]
  calc QAnalogue.qInt (-q) d * (((1 + q) / (1 + q ^ d)) * (QAnalogue.qInt q_α d ^ n *
        ∑ a ∈ (Finset.range d).attach, (-1 : K) ^ a.1 * w ^ a.1 * χ a.1 * term a))
      = (((1 + q) * QAnalogue.qInt (-q) d) / (1 + q ^ d)) * (QAnalogue.qInt q_α d ^ n *
        ∑ a ∈ (Finset.range d).attach, (-1 : K) ^ a.1 * w ^ a.1 * χ a.1 * term a) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    _ = QAnalogue.qInt q_α d ^ n *
        ∑ a ∈ (Finset.range d).attach, (-1 : K) ^ a.1 * w ^ a.1 * χ a.1 * term a := by
        rw [one_add_mul_qInt_neg hd q, div_self hqd_ne, one_mul]

/-- Divided rational-argument distribution formula for arbitrary odd conductor $d$ (including
when $p \mid d$) and integer $m \in \mathbb{Z}$:
$\widetilde{E}_{n,q}^{(\alpha,w)}(m \mid \chi) =
\frac{[d]_{q_\alpha}^n}{[d]_{-q}} \sum_{a=0}^{d-1} (-1)^a w^a \chi(a)
\boldsymbol{E}_{n,q^d}^{(\alpha,w^d)}\!\left(\frac{m + a}{d}\right)$. -/
theorem modifiedDirichletEulerPoly_intCast_eq_div_distribution (hp2 : p ≠ 2) {d : ℕ}
    (hd : Odd d) (χ : DirichletCharacter K d) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ < Padic.expRadius p) (hw : ‖w - 1‖ < 1) (n : ℕ) (m : ℤ)
    (hm : ∀ a ∈ Finset.range d,
      ‖((((m + a : ℚ) / d : ℚ) : K))‖ * ‖1 - q_α ^ d‖ < Padic.expRadius p) :
    modifiedDirichletEulerPoly p hp2 hd χ q q_α w hq
        (by rw [norm_sub_rev]; exact hq_α.trans Padic.expRadius_lt_one) hw n (m : ℤ_[p]) =
      (QAnalogue.qInt q_α d ^ n / QAnalogue.qInt (-q) d) *
        ∑ a ∈ (Finset.range d).attach, (-1 : K) ^ a.1 * w ^ a.1 * χ a.1 *
          modifiedEulerPolyRat p hp2 (q ^ d) (q_α ^ d) (w ^ d)
            (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq d)
            (Padic.norm_one_sub_pow_lt_expRadius hq_α d)
            (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hw d)
            n ((m + a.1 : ℚ) / d) (hm a.1 a.2) := by
  have hne := qInt_neg_ne_zero hp2 hd hq
  apply mul_left_cancel₀ hne
  rw [modifiedDirichletEulerPoly_intCast_eq_distribution hp2 hd χ q q_α w hq hq_α hw n m hm,
    ← mul_assoc, mul_div_cancel₀ _ hne]

end DistributionTheorem

end Papers.arxiv_1201_5490

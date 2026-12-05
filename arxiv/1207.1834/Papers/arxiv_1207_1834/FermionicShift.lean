module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Deyao Gao,
   "On the Dirichlet's type of Eulerian polynomials", arXiv:1207.1834 (v1),
   https://arxiv.org/abs/1207.1834, DOI: https://doi.org/10.1007/s40096-014-0131-8. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Padics.DegenerateExp
public import PaperLib.NumberTheory.Padics.FermionicIntegral
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_1207_1834.Eulerian

/-!
# Fermionic $p$-adic $q$-Integral Shift Equations and Witt's Formula

This module formalizes the fermionic $p$-adic $q$-integral shift equations and Witt's formula
from Sections 1 and 2 of Serkan Araci, Mehmet Acikgoz, and Deyao Gao, *On the Dirichlet's type of
Eulerian polynomials* (`arXiv:1207.1834v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1207_1834.fermionicQIntegral_add_natCast_eq`,
  `Papers.arxiv_1207_1834.fermionicQIntegral_add_odd`,
  `Papers.arxiv_1207_1834.fermionicQIntegral_add_even`,
  `Papers.arxiv_1207_1834.fermionicQIntegral_shift_one`,
  `Papers.arxiv_1207_1834.fermionicQIntegral_inv_shift_one`,
  `Papers.arxiv_1207_1834.fermionicQIntegral_inv_add_odd`: shift equations for Kim's fermionic
  $p$-adic $q$-integral $I_{-q}$ and inverse-parameter integral $I_{-q^{-1}}$, including the
  repaired odd-shift exponent $q^{d - 1 - l}$.
* `Papers.arxiv_1207_1834.fermionicQIntegral_inv_exp`,
  `Papers.arxiv_1207_1834.fermionicQIntegral_inv_pow`: $p$-adic exponential generating
  evaluation $I_{-q^{-1}}(\exp(-x(1 + q)t)) = [2]_q / (\exp(-(1 + q)t) + q)$ and Witt's formula
  $I_{-q^{-1}}(x^n) = ((-1)^n / (1 + q)^n)\,\mathcal{A}_n(-q)$.
* `Papers.arxiv_1207_1834.fermionicQIntegral_inv_pow_two_padic_three`,
  `Papers.arxiv_1207_1834.fermionicQIntegral_inv_pow_two_padicComplex_three`,
  `Papers.arxiv_1207_1834.printed_eq9_counterexample_padic_three`: concrete $3$-adic witnesses
  on $\mathbb{Q}_3$ and $\mathbb{C}_3$, plus a counterexample on $\mathbb{Q}_3$ refuting the
  printed odd-shift exponent $q^{d - l + 1}$.

## Source correspondence

- `main.tex` (`arXiv:1207.1834v1`):
  - Section 1, Eq. (5) (`main.tex:400`): `fermionicQIntegral_add_natCast_eq`.
  - Section 1, Eq. (6) (`main.tex:410`): `fermionicQIntegral_add_odd`.
  - Section 1, Eq. (7) (`main.tex:417`): `fermionicQIntegral_add_even`.
  - Section 1, Eq. (8) (`main.tex:423`): `fermionicQIntegral_shift_one`.
  - Section 1, Eq. (9) (`main.tex:430`): `fermionicQIntegral_inv_shift_one`.
  - Section 1, Eq. (10) (`main.tex:445`): `fermionicQIntegral_inv_exp`,
    `fermionicQIntegral_inv_pow`, `fermionicQIntegral_inv_pow_two_padic_three`,
    `fermionicQIntegral_inv_pow_two_padicComplex_three`.
  - Section 2, Eq. (11) (`main.tex:468`): `fermionicQIntegral_inv_add_odd`,
    `printed_eq9_counterexample_padic_three`. Note that the printed Eq. (11) writes $q^{d - l + 1}$
    in place of $q^{d - 1 - l}$; substituting $q \mapsto q^{-1}$ into Eq. (6) and multiplying by
    $q^d$ gives $[2]_q \sum_{l = 0}^{d - 1} (-1)^l q^{d - 1 - l} f(l)$, and
    `Papers.arxiv_1207_1834.printed_eq9_counterexample_padic_three` records an explicit
    counterexample on $\mathbb{Q}_3$ at $p = d = 3$, $q = 4$, and $f \equiv 1$.
-/

public section

namespace Papers.arxiv_1207_1834

/-! ### 1. Fermionic $p$-adic $q$-integral shift equations -/

private lemma qInt_two {R : Type*} [Semiring R] (q : R) : QAnalogue.qInt q 2 = 1 + q := by
  rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]

section ShiftEquations

open PadicInt

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- General positive-integer shift equation for Kim's fermionic $p$-adic $q$-integral: for an odd
prime $p$, $\|q - 1\| < 1$, $f \in C(\mathbb{Z}_p, E)$, and $n \ge 1$,
$$
  q^n I_{-q}(f_n) + (-1)^{n - 1} I_{-q}(f) =
    [2]_q \sum_{l = 0}^{n - 1} (-1)^{n - 1 - l} q^l f(l).
$$ -/
theorem fermionicQIntegral_add_natCast_eq (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ℤ_[p], E)) {n : ℕ} (hn : 1 ≤ n) :
    q ^ n • fermionicQIntegral p hp2 q hq (f.comp ⟨fun x ↦ x + (n : ℤ_[p]), by fun_prop⟩) +
      (-1 : K) ^ (n - 1) • fermionicQIntegral p hp2 q hq f =
    QAnalogue.qInt q 2 •
      ∑ l ∈ Finset.range n, (-1 : K) ^ (n - 1 - l) • (q ^ l • f (l : ℤ_[p])) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  have hbase :=
    congr_arg (((-1 : K) ^ (m + 1)) • ·) (fermionicQIntegral_add_natCast hp2 hq f (m + 1))
  rw [smul_add, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
    show (-1 : K) ^ (m + 1) = -((-1 : K) ^ m) by rw [pow_succ', neg_one_mul],
    neg_smul, neg_smul, smul_comm ((-1 : K) ^ m) (1 + q), Finset.smul_sum] at hbase
  have hsum :
      ∑ l ∈ Finset.range (m + 1), (-1 : K) ^ m • ((-q) ^ l • f (l : ℤ_[p])) =
        ∑ l ∈ Finset.range (m + 1), (-1 : K) ^ (m - l) • (q ^ l • f (l : ℤ_[p])) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsign : (-1 : K) ^ m * (-1 : K) ^ l = (-1 : K) ^ (m - l) := by
      have hsplit : m = (m - l) + l := (Nat.sub_add_cancel hlm).symm
      conv_lhs => rw [hsplit, pow_add]
      rw [mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
    rw [neg_eq_neg_one_mul q, mul_pow, smul_smul, ← mul_assoc, hsign, mul_smul]
  rw [hsum, ← qInt_two q] at hbase
  simp only [Nat.add_sub_cancel]
  set A := q ^ (m + 1) •
    fermionicQIntegral p hp2 q hq (f.comp ⟨fun x ↦ x + ((m + 1 : ℕ) : ℤ_[p]), by fun_prop⟩)
  set B := QAnalogue.qInt q 2 •
    ∑ l ∈ Finset.range (m + 1), (-1 : K) ^ (m - l) • (q ^ l • f l)
  set C := (-1 : K) ^ m • fermionicQIntegral p hp2 q hq f
  calc
    A + C = (A + -B) + C + B := by abel
    _ = -C + C + B := by rw [hbase]
    _ = B := by abel

/-- Odd-shift equation for Kim's fermionic $p$-adic $q$-integral: for an odd prime $p$,
$\|q - 1\| < 1$, $f \in C(\mathbb{Z}_p, E)$, and odd $n \in \mathbb{N}$,
$$
  q^n I_{-q}(f_n) + I_{-q}(f) = [2]_q \sum_{l = 0}^{n - 1} (-1)^l q^l f(l).
$$ -/
theorem fermionicQIntegral_add_odd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ℤ_[p], E)) {n : ℕ} (hn : Odd n) :
    q ^ n • fermionicQIntegral p hp2 q hq (f.comp ⟨fun x ↦ x + (n : ℤ_[p]), by fun_prop⟩) +
      fermionicQIntegral p hp2 q hq f =
    QAnalogue.qInt q 2 • ∑ l ∈ Finset.range n, (-1 : K) ^ l • (q ^ l • f (l : ℤ_[p])) := by
  have h := fermionicQIntegral_add_natCast hp2 hq f n
  have hsum :
      ∑ l ∈ Finset.range n, (-q) ^ l • f (l : ℤ_[p]) =
        ∑ l ∈ Finset.range n, (-1 : K) ^ l • (q ^ l • f (l : ℤ_[p])) :=
    Finset.sum_congr rfl fun l _ ↦ by rw [neg_eq_neg_one_mul q, mul_pow, mul_smul]
  rw [hn.neg_pow, neg_smul, ← qInt_two q, hsum] at h
  rw [← h]
  abel

/-- Even-shift equation for Kim's fermionic $p$-adic $q$-integral: for an odd prime $p$,
$\|q - 1\| < 1$, $f \in C(\mathbb{Z}_p, E)$, and even $n \in \mathbb{N}$,
$$
  I_{-q}(f) - q^n I_{-q}(f_n) = [2]_q \sum_{l = 0}^{n - 1} (-1)^l q^l f(l).
$$ -/
theorem fermionicQIntegral_add_even (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ℤ_[p], E)) {n : ℕ} (hn : Even n) :
    fermionicQIntegral p hp2 q hq f -
      q ^ n • fermionicQIntegral p hp2 q hq (f.comp ⟨fun x ↦ x + (n : ℤ_[p]), by fun_prop⟩) =
    QAnalogue.qInt q 2 • ∑ l ∈ Finset.range n, (-1 : K) ^ l • (q ^ l • f (l : ℤ_[p])) := by
  have h := fermionicQIntegral_add_natCast hp2 hq f n
  have hsum :
      ∑ l ∈ Finset.range n, (-q) ^ l • f (l : ℤ_[p]) =
        ∑ l ∈ Finset.range n, (-1 : K) ^ l • (q ^ l • f (l : ℤ_[p])) :=
    Finset.sum_congr rfl fun l _ ↦ by rw [neg_eq_neg_one_mul q, mul_pow, mul_smul]
  rw [hn.neg_pow, ← qInt_two q, hsum] at h
  rw [← h]
  abel

/-- Unit-shift equation for Kim's fermionic $p$-adic $q$-integral:
$q\,I_{-q}(f_1) + I_{-q}(f) = [2]_q f(0)$. -/
theorem fermionicQIntegral_shift_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], E)) :
    q • fermionicQIntegral p hp2 q hq (f.comp ⟨fun x ↦ x + 1, by fun_prop⟩) +
      fermionicQIntegral p hp2 q hq f =
    QAnalogue.qInt q 2 • f 0 := by
  rw [qInt_two q]
  exact fermionicQIntegral_shift_eq hp2 hq f

/-- Unit-shift equation for Kim's inverse-parameter fermionic $p$-adic $q$-integral:
$I_{-q^{-1}}(f_1) + q\,I_{-q^{-1}}(f) = [2]_q f(0)$. -/
theorem fermionicQIntegral_inv_shift_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ℤ_[p], E)) :
    fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq)
        (f.comp ⟨fun x ↦ x + 1, by fun_prop⟩) +
      q • fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq) f =
    QAnalogue.qInt q 2 • f 0 := by
  have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one hq
  have h := congr_arg (q • ·) (fermionicQIntegral_shift_one hp2 (norm_inv_sub_one_lt_one hq) f)
  have hq1 : q * (1 + q⁻¹) = 1 + q := by
    rw [mul_add, mul_one, mul_inv_cancel₀ hq0, add_comm]
  rw [smul_add, smul_smul, mul_inv_cancel₀ hq0, one_smul, smul_smul, qInt_two q⁻¹, hq1] at h
  rw [qInt_two q]
  exact h

/-- Repaired odd-shift equation for Kim's inverse-parameter fermionic $p$-adic $q$-integral: for
an odd prime $p$, $\|q - 1\| < 1$, $f \in C(\mathbb{Z}_p, E)$, and odd $d \in \mathbb{N}$,
$$
  I_{-q^{-1}}(f_d) + q^d I_{-q^{-1}}(f) =
    [2]_q \sum_{l = 0}^{d - 1} (-1)^l q^{d - 1 - l} f(l).
$$ -/
theorem fermionicQIntegral_inv_add_odd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ℤ_[p], E)) {d : ℕ} (hd : Odd d) :
    fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq)
        (f.comp ⟨fun x ↦ x + (d : ℤ_[p]), by fun_prop⟩) +
      q ^ d • fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq) f =
    QAnalogue.qInt q 2 •
      ∑ l ∈ Finset.range d, (-1 : K) ^ l • (q ^ (d - 1 - l) • f (l : ℤ_[p])) := by
  have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one hq
  have h := congr_arg ((q ^ d) • ·)
    (fermionicQIntegral_add_odd hp2 (norm_inv_sub_one_lt_one hq) f hd)
  rw [smul_add, smul_smul, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, one_smul, smul_smul,
    qInt_two q⁻¹, Finset.smul_sum] at h
  rw [h, qInt_two q, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hld : l < d := Finset.mem_range.mp hl
  have hpow : q ^ d * (1 + q⁻¹) * (q⁻¹) ^ l = (1 + q) * q ^ (d - 1 - l) := by
    have hd_split : d = (d - 1 - l) + l + 1 := by omega
    conv_lhs => rw [hd_split, pow_add, pow_add, pow_one]
    have hql : q ^ l * (q⁻¹) ^ l = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
    have hq1 : q * (1 + q⁻¹) = 1 + q := by
      rw [mul_add, mul_one, mul_inv_cancel₀ hq0, add_comm]
    calc
      q ^ (d - 1 - l) * q ^ l * q * (1 + q⁻¹) * (q⁻¹) ^ l
        = (q * (1 + q⁻¹)) * q ^ (d - 1 - l) * (q ^ l * (q⁻¹) ^ l) := by ring
      _ = (1 + q) * q ^ (d - 1 - l) := by rw [hq1, hql, mul_one]
  rw [smul_smul, smul_smul, smul_smul, smul_smul]
  refine congr_arg (· • f (l : ℤ_[p])) ?_
  calc
    q ^ d * (1 + q⁻¹) * (-1 : K) ^ l * (q⁻¹) ^ l
      = (q ^ d * (1 + q⁻¹) * (q⁻¹) ^ l) * (-1 : K) ^ l := by ring
    _ = (1 + q) * (-1 : K) ^ l * q ^ (d - 1 - l) := by rw [hpow]; ring

end ShiftEquations

/-! ### 2. $p$-adic exponential integral and Witt's formula -/

section WittFormula

open PadicInt

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Closed-form inverse-parameter fermionic $p$-adic $q$-integral of the $p$-adic exponential
$x \mapsto \exp(-x(1 + q)t)$ on the sharp convergence disk $\|(1 + q) t\| < r_p$:
$$
  I_{-q^{-1}}\!\bigl(x \mapsto \exp(-x(1 + q)t)\bigr) = \frac{[2]_q}{\exp(-(1 + q)t) + q}.
$$ -/
theorem fermionicQIntegral_inv_exp (hp2 : p ≠ 2) {q t : K} (hq : ‖q - 1‖ < 1)
    (ht : ‖(1 + q) * t‖ < Padic.expRadius p) :
    fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq)
      ⟨fun x : ℤ_[p] ↦ Padic.exp (-(algebraMap ℚ_[p] K (x : ℚ_[p])) * (1 + q) * t), by
        have hw : max 1 ‖(0 : K)‖ * ‖-(1 + q) * t‖ < Padic.expRadius p := by
          simpa only [norm_zero, max_eq_left zero_le_one, one_mul, neg_mul, norm_neg] using ht
        exact (Padic.contDiffOne_exp_add hw).continuous.congr fun x ↦ by congr 1; ring⟩ =
      QAnalogue.qInt q 2 / (Padic.exp (-(1 + q) * t) + q) := by
  have hw : max 1 ‖(0 : K)‖ * ‖-(1 + q) * t‖ < Padic.expRadius p := by
    simpa only [norm_zero, max_eq_left zero_le_one, one_mul, neg_mul, norm_neg] using ht
  let g : C(ℤ_[p], K) :=
    ⟨fun x : ℤ_[p] ↦ Padic.exp (-(algebraMap ℚ_[p] K (x : ℚ_[p])) * (1 + q) * t),
      (Padic.contDiffOne_exp_add hw).continuous.congr fun x ↦ by congr 1; ring⟩
  have hshift := fermionicQIntegral_inv_shift_one hp2 hq g
  have hg1 : g.comp ⟨fun x ↦ x + 1, by fun_prop⟩ = Padic.exp (-(1 + q) * t) • g := by
    ext x
    simp only [g, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
      smul_eq_mul, PadicInt.coe_add, PadicInt.coe_one, map_add, map_one]
    have hx_lt : ‖-(algebraMap ℚ_[p] K (x : ℚ_[p])) * (1 + q) * t‖ < Padic.expRadius p := by
      rw [neg_mul, neg_mul, norm_neg, mul_assoc, norm_mul, norm_algebraMap']
      exact (mul_le_of_le_one_left (norm_nonneg _) x.norm_le_one).trans_lt ht
    have h1_lt : ‖-(1 + q) * t‖ < Padic.expRadius p := by
      simpa only [neg_mul, norm_neg] using ht
    rw [show -(algebraMap ℚ_[p] K (x : ℚ_[p]) + 1) * (1 + q) * t =
          (-(1 + q) * t) + (-(algebraMap ℚ_[p] K (x : ℚ_[p])) * (1 + q) * t) by ring,
      Padic.exp_add h1_lt hx_lt]
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg1, map_smul, hg0] at hshift
  simp only [smul_eq_mul, mul_one] at hshift
  have hden_ne : Padic.exp (-(1 + q) * t) + q ≠ 0 := by
    set c : K := Padic.exp (-(1 + q) * t)
    have hc1 : ‖c - 1‖ < 1 := by
      have h1_lt : ‖-(1 + q) * t‖ < Padic.expRadius p := by
        simpa only [neg_mul, norm_neg] using ht
      rw [Padic.norm_exp_sub_one_eq h1_lt]
      exact h1_lt.trans Padic.expRadius_lt_one
    have hlt2 : ‖(c - 1) + (q - 1)‖ < ‖(2 : K)‖ := by
      rw [norm_two_eq_one_of_ne_two hp2]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hc1 hq)
    have hnorm : ‖c + q‖ = 1 := by
      rw [show c + q = (2 : K) + ((c - 1) + (q - 1)) by ring,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt2.ne', max_eq_left hlt2.le,
        norm_two_eq_one_of_ne_two hp2]
    exact norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  refine eq_div_of_mul_eq hden_ne ?_
  linear_combination hshift

/-- **Witt's formula for classical Frobenius–Eulerian polynomials**: for an odd prime $p$,
$\|q - 1\| < 1$, and every $n \in \mathbb{N}$,
$$
  I_{-q^{-1}}(x^n) = \frac{(-1)^n}{(1 + q)^n}\,\mathcal{A}_n(-q).
$$ -/
theorem fermionicQIntegral_inv_pow (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (n : ℕ) :
    fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq)
        ⟨fun x : ℤ_[p] ↦ (algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n, by fun_prop⟩ =
      (-1 : K) ^ n / (1 + q) ^ n * (frobeniusEulerian K n).eval (-q) := by
  let mon : ℕ → C(ℤ_[p], K) :=
    fun k ↦ ⟨fun x : ℤ_[p] ↦ (algebraMap ℚ_[p] K (x : ℚ_[p])) ^ k, by fun_prop⟩
  let a : ℕ → K := fun k ↦
    (-1 : K) ^ k * (1 + q) ^ k *
      fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq) (mon k)
  have h1q : 1 + q ≠ 0 := by
    simpa only [zpow_one] using one_add_zpow_ne_zero hp2 hq 1
  have hreg : IsLeftRegular (1 - (-q)) := by
    rw [sub_neg_eq_add]
    exact (isUnit_iff_ne_zero.mpr h1q).isRegular.left
  have hrec : ∀ m ≤ n,
      (∑ k ∈ Finset.range (m + 1),
          (m.choose k : K) * (-q - 1) ^ (m - k) * a k) - (-q) * a m =
        if m = 0 then 1 - (-q) else 0 := by
    intro m _
    have hshift := fermionicQIntegral_inv_shift_one hp2 hq (mon m)
    have hcomp :
        (mon m).comp ⟨fun x ↦ x + 1, by fun_prop⟩ =
          ∑ k ∈ Finset.range (m + 1), (m.choose k : K) • mon k := by
      ext x
      simp only [mon, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.coe_sum,
        Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, PadicInt.coe_add,
        PadicInt.coe_one, map_add, map_one]
      rw [add_pow]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm]
    have hm0 : mon m 0 = if m = 0 then 1 else 0 := by
      cases m with
      | zero => simp [mon]
      | succ r => simp [mon]
    rw [hcomp, map_sum, hm0, qInt_two q] at hshift
    simp only [map_smul, smul_eq_mul] at hshift
    have hscaled := congr_arg (((-1 : K) ^ m * (1 + q) ^ m) * ·) hshift
    rw [mul_add, Finset.mul_sum] at hscaled
    have hsum_eq :
        ∑ k ∈ Finset.range (m + 1),
            (-1 : K) ^ m * (1 + q) ^ m *
              ((m.choose k : K) *
                fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq) (mon k)) =
          ∑ k ∈ Finset.range (m + 1), (m.choose k : K) * (-q - 1) ^ (m - k) * a k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsplit : m = (m - k) + k := (Nat.sub_add_cancel hkm).symm
      have hpow :
          (-1 : K) ^ m * (1 + q) ^ m =
            (-q - 1) ^ (m - k) * ((-1 : K) ^ k * (1 + q) ^ k) := by
        conv_lhs => rw [hsplit, pow_add, pow_add]
        have h1 : (-1 : K) ^ (m - k) * (1 + q) ^ (m - k) = (-q - 1) ^ (m - k) := by
          rw [← mul_pow]; congr 1; ring
        calc
          (-1 : K) ^ (m - k) * (-1 : K) ^ k * ((1 + q) ^ (m - k) * (1 + q) ^ k)
            = ((-1 : K) ^ (m - k) * (1 + q) ^ (m - k)) *
                ((-1 : K) ^ k * (1 + q) ^ k) := by ring
          _ = (-q - 1) ^ (m - k) * ((-1 : K) ^ k * (1 + q) ^ k) := by rw [h1]
      dsimp only [a]
      rw [hpow]
      ring
    have hrhs_eq :
        (-1 : K) ^ m * (1 + q) ^ m * ((1 + q) * if m = 0 then 1 else 0) =
          if m = 0 then 1 - (-q) else 0 := by
      split_ifs with hm
      · subst hm; simp
      · simp
    rw [hsum_eq, hrhs_eq] at hscaled
    linear_combination hscaled
  have han : a n = (frobeniusEulerian K n).eval (-q) :=
    eq_eval_frobeniusEulerian_of_recurrence hreg hrec n (le_refl n)
  have h1qn : (1 + q) ^ n ≠ 0 := pow_ne_zero n h1q
  have hsign : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq) (mon n)
      = (-1 : K) ^ n / (1 + q) ^ n * a n := by
          dsimp only [a]
          rw [div_eq_mul_inv]
          calc
            fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq) (mon n)
              = ((-1 : K) ^ n * (-1 : K) ^ n) *
                  (((1 + q) ^ n)⁻¹ * (1 + q) ^ n) *
                  fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq) (mon n) := by
                    rw [hsign, inv_mul_cancel₀ h1qn, one_mul, one_mul]
            _ = (-1 : K) ^ n * ((1 + q) ^ n)⁻¹ *
                  ((-1 : K) ^ n * (1 + q) ^ n *
                    fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq) (mon n)) := by ring
    _ = (-1 : K) ^ n / (1 + q) ^ n * (frobeniusEulerian K n).eval (-q) := by rw [han]

end WittFormula

/-! ### 3. Concrete $3$-adic witnesses and odd-shift counterexample -/

section Witnesses

open PadicInt

private lemma norm_four_sub_one_padic_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]
  norm_num

private lemma norm_four_sub_one_padicComplex_three : ‖(4 : ℂ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℂ_[3]) - 1 = ((3 : ℕ) : ℂ_[3]) by norm_num,
    TauCeti.norm_natCast_eq_norm_padic (p := 3) (K := ℂ_[3]) 3, Padic.norm_p]
  norm_num

/-- Concrete nontrivial evaluation of Witt's formula on $\mathbb{Q}_3$ at $p = 3$, $q = 4$, and
$n = 2$: $I_{-4^{-1}}(x^2) = -3 / 25 \neq 0$. -/
theorem fermionicQIntegral_inv_pow_two_padic_three :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3])⁻¹ (norm_inv_sub_one_lt_one hq)
          ⟨fun x : ℤ_[3] ↦ (x : ℚ_[3]) ^ 2, by fun_prop⟩ = -3 / 25 ∧
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3])⁻¹ (norm_inv_sub_one_lt_one hq)
          ⟨fun x : ℤ_[3] ↦ (x : ℚ_[3]) ^ 2, by fun_prop⟩ ≠ 0 := by
  have h := fermionicQIntegral_inv_pow (p := 3) (K := ℚ_[3]) (by decide)
    norm_four_sub_one_padic_three 2
  simp only [Algebra.algebraMap_self, RingHom.id_apply, frobeniusEulerian_two,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at h
  have hval : (-1 : ℚ_[3]) ^ 2 / (1 + 4) ^ 2 * (-4 + 1) = -3 / 25 := by norm_num
  rw [hval] at h
  exact ⟨norm_four_sub_one_padic_three, h, by rw [h]; norm_num⟩

/-- Concrete nontrivial evaluation of Witt's formula on $\mathbb{C}_3$ at $p = 3$, $q = 4$, and
$n = 2$: $I_{-4^{-1}}(x^2) = -3 / 25 \neq 0$. -/
theorem fermionicQIntegral_inv_pow_two_padicComplex_three :
    ∃ hq : ‖(4 : ℂ_[3]) - 1‖ < 1,
      fermionicQIntegral 3 (by decide) (4 : ℂ_[3])⁻¹ (norm_inv_sub_one_lt_one hq)
          ⟨fun x : ℤ_[3] ↦ (algebraMap ℚ_[3] ℂ_[3] (x : ℚ_[3])) ^ 2, by fun_prop⟩ =
        -3 / 25 ∧
      fermionicQIntegral 3 (by decide) (4 : ℂ_[3])⁻¹ (norm_inv_sub_one_lt_one hq)
          ⟨fun x : ℤ_[3] ↦ (algebraMap ℚ_[3] ℂ_[3] (x : ℚ_[3])) ^ 2, by fun_prop⟩ ≠ 0 := by
  have h := fermionicQIntegral_inv_pow (p := 3) (K := ℂ_[3]) (by decide)
    norm_four_sub_one_padicComplex_three 2
  simp only [frobeniusEulerian_two, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one] at h
  have hval : (-1 : ℂ_[3]) ^ 2 / (1 + 4) ^ 2 * (-4 + 1) = -3 / 25 := by norm_num
  rw [hval] at h
  exact ⟨norm_four_sub_one_padicComplex_three, h, by rw [h]; norm_num⟩

/-- Concrete counterexample on $\mathbb{Q}_3$ with odd prime $p = 3$, $d = 3$ (an odd multiple of
$p = 3$), $q = 4$ ($\|4 - 1\| = 1 / 3 < 1$), and $f \equiv 1$: the left-hand side
$I_{-q^{-1}}(f_d) + q^d I_{-q^{-1}}(f)$ equals $65$, whereas the right-hand sum with exponent
$q^{d - l + 1}$ evaluates to $1040 \neq 65$. -/
theorem printed_eq9_counterexample_padic_three :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3])⁻¹ (norm_inv_sub_one_lt_one hq)
            ((ContinuousMap.const ℤ_[3] (1 : ℚ_[3])).comp
              ⟨fun x ↦ x + (3 : ℤ_[3]), by fun_prop⟩) +
          (4 : ℚ_[3]) ^ 3 •
            fermionicQIntegral 3 (by decide) (4 : ℚ_[3])⁻¹ (norm_inv_sub_one_lt_one hq)
              (ContinuousMap.const ℤ_[3] (1 : ℚ_[3])) = 65 ∧
        QAnalogue.qInt (4 : ℚ_[3]) 2 •
            ∑ l ∈ Finset.range 3,
              (-1 : ℚ_[3]) ^ l •
                ((4 : ℚ_[3]) ^ (3 - l + 1) •
                  ContinuousMap.const ℤ_[3] (1 : ℚ_[3]) (l : ℤ_[3])) = 1040 ∧
        fermionicQIntegral 3 (by decide) (4 : ℚ_[3])⁻¹ (norm_inv_sub_one_lt_one hq)
              ((ContinuousMap.const ℤ_[3] (1 : ℚ_[3])).comp
                ⟨fun x ↦ x + (3 : ℤ_[3]), by fun_prop⟩) +
            (4 : ℚ_[3]) ^ 3 •
              fermionicQIntegral 3 (by decide) (4 : ℚ_[3])⁻¹ (norm_inv_sub_one_lt_one hq)
                (ContinuousMap.const ℤ_[3] (1 : ℚ_[3])) ≠
          QAnalogue.qInt (4 : ℚ_[3]) 2 •
            ∑ l ∈ Finset.range 3,
              (-1 : ℚ_[3]) ^ l •
                ((4 : ℚ_[3]) ^ (3 - l + 1) •
                  ContinuousMap.const ℤ_[3] (1 : ℚ_[3]) (l : ℤ_[3])) := by
  have hq : ‖(4 : ℚ_[3]) - 1‖ < 1 := norm_four_sub_one_padic_three
  have hcomp :
      (ContinuousMap.const ℤ_[3] (1 : ℚ_[3])).comp ⟨fun x ↦ x + (3 : ℤ_[3]), by fun_prop⟩ =
        ContinuousMap.const ℤ_[3] (1 : ℚ_[3]) := by
    ext x; simp
  have hlhs :
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3])⁻¹ (norm_inv_sub_one_lt_one hq)
          ((ContinuousMap.const ℤ_[3] (1 : ℚ_[3])).comp
            ⟨fun x ↦ x + (3 : ℤ_[3]), by fun_prop⟩) +
        (4 : ℚ_[3]) ^ 3 •
          fermionicQIntegral 3 (by decide) (4 : ℚ_[3])⁻¹ (norm_inv_sub_one_lt_one hq)
            (ContinuousMap.const ℤ_[3] (1 : ℚ_[3])) = 65 := by
    rw [hcomp, fermionicQIntegral_const, smul_eq_mul]
    norm_num
  have hrhs :
      QAnalogue.qInt (4 : ℚ_[3]) 2 •
          ∑ l ∈ Finset.range 3,
            (-1 : ℚ_[3]) ^ l •
              ((4 : ℚ_[3]) ^ (3 - l + 1) •
                ContinuousMap.const ℤ_[3] (1 : ℚ_[3]) (l : ℤ_[3])) = 1040 := by
    rw [qInt_two, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [ContinuousMap.const_apply, smul_eq_mul]
    norm_num
  exact ⟨hq, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

end Witnesses

end Papers.arxiv_1207_1834

end

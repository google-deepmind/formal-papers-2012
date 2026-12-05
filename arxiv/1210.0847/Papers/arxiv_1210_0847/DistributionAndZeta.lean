module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Hassan
   Jolany, Yuan He, "Identities involving q-Genocchi numbers and polynomials", arXiv:1210.0847,
   https://arxiv.org/abs/1210.0847. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1210_0847.Preliminaries
public import PaperLib.NumberTheory.LSeries.DirichletEta.Series
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.HurwitzZeta

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Distribution Formula, Power-Series Identities, and $q$-Hurwitz Zeta Function

Formalization of the closing distribution, series, Mellin-transform, and $q$-Hurwitz zeta results
in the conclusion of Serkan Araci, Mehmet Acikgoz, Hassan Jolany, and Yuan He,
*"Identities involving $q$-Genocchi numbers and polynomials"* (`arXiv:1210.0847`, compiled
`main.tex` before `\end{document}`):

* **$p$-adic distribution relation and repaired Theorem 10**: splitting the fermionic alternating
  limit over $\mathbb{Z}_p$ at odd modulus $d$ (`fermionicIntegral_padicQPow_add_pow_distribution`),
  the resulting $p$-adic distribution for $G_{n+1,q}$ (`eq_108_qGenocchiPoly_distribution`), the
  general multiplication law for `qGenocchiPoly` over any field (`qGenocchiPoly_comp_natCast_mul_X`,
  `eval_qGenocchiPoly_natCast_mul`, `thm_10_qGenocchiPoly`), and its $q = 1$ classical Genocchi
  polynomial specialization (`genocchi_comp_natCast_mul_X_odd`, `eval_genocchi_natCast_mul_odd`);
* **repaired series identity for $G_{m+1,q}(x)/(m+1)$**: absolute convergence on
  $\lVert q \rVert < 1$ and the power-series coefficient identity `eq_118_hasSum_qGenocchiPoly`
  equating $G_{m+1,q}(x)/(m+1)$ with $2 \sum_{n=0}^\infty (-1)^n q^n (n + x)^m$;
* **repaired $q$-Hurwitz zeta function `qHurwitzZeta`**: definition
  $\zeta(s, x : q) = 2 \sum_{n=0}^\infty (-1)^n q^n (n + x)^{-s}$, entire differentiability and
  analyticity in $s \in \mathbb{C}$ for $x > 0$ and $\lVert q \rVert < 1$, interpolation at
  nonpositive integers $\zeta(-m, x : q) = G_{m+1,q}(x)/(m+1)$, and Mellin transform
  representation $\zeta(s, x : q) = \Gamma(s)^{-1} \int_0^\infty t^{s-2}(-\mathcal{F}_q(x, -t))\,dt$
  for $\mathrm{Re}(s) > 0$;
* **$q \to 1^-$ limits and classical zeta bridges**: Abel-limit convergence as $q \to 1^-$ for
  $\mathrm{Re}(s) > 0$ and $x > 0$, specialization at $x = 1$ to $2\eta(s) = 2(1 - 2^{1-s})\zeta(s)$
  and $2 \ln 2$, and the Hurwitz zeta difference bridge
  $2^{1-s} (\zeta(s, x/2) - \zeta(s, (x+1)/2))$ for $0 < x \le 1$.

## Main declarations

- `fermionicIntegral_padicQPow_add_pow_distribution`, `eq_108_qGenocchiPoly_distribution`
- `qGenocchiPoly_comp_natCast_mul_X`, `eval_qGenocchiPoly_natCast_mul`, `thm_10_qGenocchiPoly`
- `genocchi_comp_natCast_mul_X_odd`, `eval_genocchi_natCast_mul_odd`
- `eq_118_hasSum_qGenocchiPoly`, `eq_118_tsum_qGenocchiPoly`, `eq_118_hasSum_qGenocchiNumber`
- `qHurwitzZeta`, `differentiable_qHurwitzZeta`, `analyticOnNhd_qHurwitzZeta`
- `qHurwitzZeta_neg_natCast`, `eq_119_mellin_qHurwitzZeta`, `hasMellin_neg_qGenocchiGenKernel_neg`
- `tendsto_qHurwitzZeta_nhdsWithin_lt`, `tendsto_qHurwitzZeta_one_nhdsWithin_lt_of_ne_one`,
  `tendsto_qHurwitzZeta_one_one_nhdsWithin_lt`, `tendsto_qHurwitzZeta_nhdsWithin_lt_eq_hurwitzZeta`

## Formalization Notes

- In `main.tex` (`arXiv:1210.0847`, ll. 690–719), the distribution
  derivation and Theorem 10 omit the requirement that $d$ be odd (for even $d$,
  $(-1)^{a + d\xi} = (-1)^a$ fails to alternate in $\xi$) and keep the unscaled parameter $q$
  instead of $q^d$ inside $G_{n, q^d}(x + a/d)$.
- In `main.tex` (`arXiv:1210.0847`, ll. 724–738, Eq. `(118)`), the
  coefficient identity prints $n^m$ instead of $(n + x)^m$, starts the sum at $n = 1$ instead of
  $n = 0$ (dropping the $n = 0$ term $2 x^m$), prints $[2]_q = 1 + q$ instead of $2$, and omits the
  convergence condition $\lVert q \rVert < 1$.
- In `main.tex` (`arXiv:1210.0847`, ll. 748–773, Eqs. `(119)`–`(120)`
  and the closing interpolation), the $\frac{1}{\Gamma(s)}$ factor is omitted in the middle line of
  `(119)`, $e^{-nt}$ and $n^{-s}$ drop the shift $+ x$ and start at $n = 1$ instead of $n = 0$
  (contradicting $\zeta(-n, x : q) = G_{n+1,q}(x)/(n + 1)$), and $\lVert q \rVert < 1$ is omitted.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_1210_0847

/-! ### 1. $p$-adic distribution formula and repaired multiplication theorem -/

section PadicDistribution

private lemma sum_range_mul_split_nat {G : Type*} [AddCommMonoid G] (g : ℕ → G) (d M : ℕ) :
    ∑ ξ ∈ Finset.range (d * M), g ξ =
      ∑ a ∈ Finset.range d, ∑ ξ ∈ Finset.range M, g (a + d * ξ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_range_succ, add_comm (d * M) a]

private lemma norm_pow_sub_one_lt_one_nat {K : Type*} [NormedField K]
    [IsUltrametricDist K] {q : K} (hq : ‖q - 1‖ < 1) (d : ℕ) : ‖q ^ d - 1‖ < 1 := by
  simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq d

/-- Finite-level odd-modulus splitting and $d p^N$-partial-sum limit of the fermionic $q$-moment
sum over $\mathbb{Z}_p$. -/
theorem tendsto_fermionicSum_mul_odd_qPow_add_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {q : K} (hq : ‖q - 1‖ < 1) {d : ℕ} (hd : Odd d) (x : K) (n : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ ξ ∈ Finset.range (d * p ^ N), (-1 : K) ^ ξ *
        (PadicInt.padicQPow p q hq (ξ : ℤ_[p]) *
          (x + TauCeti.padicIntAlgebraMap p K (ξ : ℤ_[p])) ^ n))
      atTop
      (𝓝 (PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun y : ℤ_[p] ↦ PadicInt.padicQPow p q hq y *
            (x + TauCeti.padicIntAlgebraMap p K y) ^ n, by fun_prop⟩)) :=
  (PadicInt.tendsto_fermionicSum_mul_odd (K := K) hp2 hd
    ⟨fun y : ℤ_[p] ↦ PadicInt.padicQPow p q hq y *
      (x + TauCeti.padicIntAlgebraMap p K y) ^ n, by fun_prop⟩).congr
    fun N ↦ by simp only [ContinuousMap.coe_mk, smul_eq_mul]

/-- Finite-level odd-modulus algebraic splitting matching the distribution calculation over
`Finset.range (d * p ^ N)`. -/
theorem sum_range_mul_odd_qPow_add_pow {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K} (hq : ‖q - 1‖ < 1)
    {d : ℕ} (hd : Odd d) (x : K) (n N : ℕ) :
    ∑ ξ ∈ Finset.range (d * p ^ N), (-1 : K) ^ ξ *
        (PadicInt.padicQPow p q hq (ξ : ℤ_[p]) *
          (x + TauCeti.padicIntAlgebraMap p K (ξ : ℤ_[p])) ^ n) =
      (d : K) ^ n * ∑ a ∈ Finset.range d, (-1 : K) ^ a * q ^ a *
        ∑ ξ ∈ Finset.range (p ^ N), (-1 : K) ^ ξ *
          (PadicInt.padicQPow p (q ^ d)
              (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq d)
              (ξ : ℤ_[p]) *
            ((x + (a : K)) / (d : K) +
              TauCeti.padicIntAlgebraMap p K (ξ : ℤ_[p])) ^ n) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  rw [sum_range_mul_split_nat _ d (p ^ N), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [PadicInt.padicQPow_natCast, PadicInt.padicQPow_natCast]
  simp only [pow_add, pow_mul, hd.neg_one_pow, map_add, map_mul, map_natCast, Nat.cast_add,
    Nat.cast_mul]
  have hbase : x + ((a : K) + (d : K) * (ξ : K)) =
      (d : K) * ((x + (a : K)) / (d : K) + (ξ : K)) := by
    field_simp [hd0]; ring
  rw [hbase, mul_pow]
  ring

/-- Repaired $p$-adic distribution formula for the $q$-weighted fermionic integral: for an odd
prime $p \neq 2$, $\lVert q - 1 \rVert < 1$, and an odd natural number $d$,
$$\int_{\mathbb{Z}_p} q^y (x + y)^n \, d\mu_{-1}(y) =
  d^n \sum_{a=0}^{d-1} (-1)^a q^a
  \int_{\mathbb{Z}_p} (q^d)^\xi \left(\frac{x + a}{d} + \xi\right)^n \, d\mu_{-1}(\xi).$$ -/
theorem fermionicIntegral_padicQPow_add_pow_distribution {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {q : K} (hq : ‖q - 1‖ < 1) {d : ℕ} (hd : Odd d) (x : K) (n : ℕ) :
    PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun y : ℤ_[p] ↦ PadicInt.padicQPow p q hq y *
            (x + TauCeti.padicIntAlgebraMap p K y) ^ n, by fun_prop⟩ =
      (d : K) ^ n * ∑ a ∈ Finset.range d, (-1 : K) ^ a * q ^ a *
        PadicInt.fermionicIntegral p hp2 (K := K)
          ⟨fun ξ : ℤ_[p] ↦
              PadicInt.padicQPow p (q ^ d)
                  (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq d) ξ *
                ((x + (a : K)) / (d : K) + TauCeti.padicIntAlgebraMap p K ξ) ^ n,
            by fun_prop⟩ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  let hqd : ‖q ^ d - 1‖ < 1 := norm_pow_sub_one_lt_one_nat hq d
  let f : C(ℤ_[p], K) :=
    ⟨fun y : ℤ_[p] ↦ PadicInt.padicQPow p q hq y *
      (x + TauCeti.padicIntAlgebraMap p K y) ^ n, by fun_prop⟩
  have hdist := PadicInt.fermionicIntegral_distribution_odd (K := K) hp2 hd f
  change PadicInt.fermionicIntegral p hp2 (K := K) f = _
  rw [hdist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let ga : C(ℤ_[p], K) :=
    ⟨fun ξ : ℤ_[p] ↦ PadicInt.padicQPow p (q ^ d) hqd ξ *
      ((x + (a : K)) / (d : K) + TauCeti.padicIntAlgebraMap p K ξ) ^ n, by fun_prop⟩
  have hcomp : f.comp ⟨fun ξ ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * ξ, by fun_prop⟩ =
      (q ^ a * (d : K) ^ n) • ga := by
    ext ξ
    simp only [f, ga, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
      smul_eq_mul]
    rw [PadicInt.padicQPow_add, PadicInt.padicQPow_natCast,
      show (d : ℤ_[p]) * ξ = ((d : ℤ) : ℤ_[p]) * ξ by push_cast; rfl,
      ← PadicInt.padicQPow_zpow_left hq (d : ℤ) (hm := by simpa only [zpow_natCast] using hqd),
      map_add, map_mul, map_natCast, map_intCast, Int.cast_natCast]
    have hpow : (x + ((a : K) + (d : K) * TauCeti.padicIntAlgebraMap p K ξ)) ^ n =
        (d : K) ^ n * ((x + (a : K)) / (d : K) + TauCeti.padicIntAlgebraMap p K ξ) ^ n := by
      rw [← mul_pow]; congr 1; field_simp [hd0]; ring
    rw [hpow]
    simp only [zpow_natCast]
    ring
  rw [hcomp, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Repaired $p$-adic distribution identity for $q$-Genocchi polynomials derived via the fermionic
moment formula. -/
theorem eq_108_qGenocchiPoly_distribution {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {q : K} (hq : ‖q - 1‖ < 1) {d : ℕ} (hd : Odd d) (x : K) (n : ℕ) :
    (qGenocchiPoly q (n + 1)).eval x =
      (d : K) ^ n * ∑ a ∈ Finset.range d, (-1 : K) ^ a * q ^ a *
        (qGenocchiPoly (q ^ d) (n + 1)).eval ((x + (a : K)) / (d : K)) := by
  have hqd := norm_pow_sub_one_lt_one_nat hq d
  have hL := eq_108_qGenocchiPoly_succ (p := p) hp2 hq x n
  have hdist := congr_arg (((n + 1 : ℕ) : K) * ·)
    (fermionicIntegral_padicQPow_add_pow_distribution hp2 hq hd x n)
  rw [hL, mul_left_comm, Finset.mul_sum] at hdist
  rw [hdist]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_left_comm ((n + 1 : ℕ) : K), eq_108_qGenocchiPoly_succ (p := p) hp2 hqd]

end PadicDistribution

section MultiplicationTheorem

open Finset

variable {F : Type*} [Field F]

private lemma neg_inv_ne_one_field {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) : -q⁻¹ ≠ 1 := by
  intro h; apply hq1
  have hmul := congr_arg (q * ·) h
  rw [mul_neg, mul_inv_cancel₀ hq0, mul_one] at hmul
  linear_combination -hmul

private lemma pow_mul_neg_inv_pow_sub_field {q : F} (hq0 : q ≠ 0) {d a : ℕ} (had : a ≤ d) :
    q ^ d * (-q⁻¹) ^ (d - a) = (-1 : F) ^ (d - a) * q ^ a := by
  have hexp : d = (d - a) + a := by omega
  calc
    q ^ d * (-q⁻¹) ^ (d - a) = (q ^ (d - a) * q ^ a) * (-q⁻¹) ^ (d - a) := by
      rw [← pow_add, ← hexp]
    _ = (q * -q⁻¹) ^ (d - a) * q ^ a := by rw [mul_pow]; ring
    _ = (-1 : F) ^ (d - a) * q ^ a := by rw [mul_neg, mul_inv_cancel₀ hq0]

private lemma neg_one_pow_sub_even {d a : ℕ} (hd : Even d) (had : a ≤ d) :
    (-1 : F) ^ (d - a) = (-1 : F) ^ a := by
  calc
    (-1 : F) ^ (d - a) = (-1 : F) ^ (d - a) * ((-1 : F) ^ a * (-1 : F) ^ a) := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
    _ = (-1 : F) ^ d * (-1 : F) ^ a := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel had]
    _ = (-1 : F) ^ a := by rw [hd.neg_one_pow, one_mul]

/-- Repaired multiplication theorem in $F[X]$ for `qGenocchiPoly`: for an odd natural number $d$
with $(d : F) \neq 0$, $1 + q \neq 0$, and $1 + q^d \neq 0$,
$$G_{n, q}(d X) = d^{n - 1} \sum_{a = 0}^{d - 1} (-1)^a q^a
G_{n, q^d}\!\left(X + \frac{a}{d}\right).$$ -/
theorem qGenocchiPoly_comp_natCast_mul_X {q : F} {d : ℕ} (hd : Odd d) (hd0 : (d : F) ≠ 0)
    (hq1 : 1 + q ≠ 0) (hqd : 1 + q ^ d ≠ 0) (n : ℕ) :
    (qGenocchiPoly q n).comp (Polynomial.C (d : F) * Polynomial.X) =
      Polynomial.C ((d : F) ^ (n - 1)) * ∑ a ∈ range d,
        Polynomial.C ((-1 : F) ^ a * q ^ a) *
          (qGenocchiPoly (q ^ d) n).comp (Polynomial.X + Polynomial.C ((a : F) / (d : F))) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    rcases eq_or_ne q 0 with rfl | hq0
    · have h0d : (0 : F) ^ d = 0 := zero_pow hd.pos.ne'
      rw [qGenocchiPoly_zero_left_succ, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.X_pow_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
        h0d, qGenocchiPoly_zero_left_succ]
      rw [Finset.sum_eq_single 0]
      · simp only [pow_zero, mul_one, Polynomial.C_1, one_mul, Nat.cast_zero, zero_div,
          Polynomial.C_0, add_zero, Polynomial.comp_X, ← mul_assoc, ← Polynomial.C_mul]
        congr 2; ring
      · intro a _ ha
        rw [zero_pow ha, mul_zero, Polynomial.C_0, zero_mul]
      · intro h0
        exact absurd (Finset.mem_range.mpr hd.pos) h0
    · have hqd0 : q ^ d ≠ 0 := pow_ne_zero d hq0
      have hu1 : -q⁻¹ ≠ 1 := neg_inv_ne_one_field hq0 hq1
      have hud_eq : (-q⁻¹) ^ d = -(q ^ d)⁻¹ := by rw [hd.neg_pow, inv_pow]
      have hud1 : (-q⁻¹) ^ d ≠ 1 := hud_eq ▸ neg_inv_ne_one_field hqd0 hqd
      have hfe := PaperLib.Polynomial.frobeniusEuler_comp_natCast_mul_X hd0 hu1 hud1 m
      rw [qGenocchiPoly_eq_mul_frobeniusEuler hq0 hq1 m, Polynomial.mul_comp, Polynomial.C_comp,
        hfe, hud_eq]
      have hd_pos : 1 ≤ d := hd.pos
      have heven : Even (d - 1) := by rcases hd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
      have hqd_split : q ^ d = q ^ (d - 1) * q := by
        conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ]
      have hscalar : ∀ a ∈ range d,
          2 * ((m + 1 : ℕ) : F) / (1 + q) * ((1 - -q⁻¹) / (1 - -(q ^ d)⁻¹)) * (d : F) ^ m *
              (-q⁻¹) ^ (d - 1 - a) =
            (d : F) ^ m * (-1 : F) ^ a * q ^ a * (2 * ((m + 1 : ℕ) : F) / (1 + q ^ d)) := by
        intro a ha
        have had : a ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp ha)
        have hnum : 1 - -q⁻¹ = (1 + q) * q⁻¹ := by field_simp [hq0]; ring
        have hden : 1 - -(q ^ d)⁻¹ = (1 + q ^ d) * (q ^ d)⁻¹ := by field_simp [hqd0]; ring
        have hden0 : (1 + q ^ d) * (q ^ d)⁻¹ ≠ 0 := mul_ne_zero hqd (inv_ne_zero hqd0)
        have hmain : 2 * ((m + 1 : ℕ) : F) / (1 + q) *
              ((1 - -q⁻¹) / (1 - -(q ^ d)⁻¹)) * (d : F) ^ m =
            (d : F) ^ m * q ^ (d - 1) * (2 * ((m + 1 : ℕ) : F) / (1 + q ^ d)) := by
          rw [hnum, hden]
          field_simp [hq0, hq1, hqd0, hqd, hden0]
          rw [hqd_split]; ring
        rw [hmain]
        calc
          (d : F) ^ m * q ^ (d - 1) * (2 * ((m + 1 : ℕ) : F) / (1 + q ^ d)) *
              (-q⁻¹) ^ (d - 1 - a)
            = (d : F) ^ m * (q ^ (d - 1) * (-q⁻¹) ^ (d - 1 - a)) *
                (2 * ((m + 1 : ℕ) : F) / (1 + q ^ d)) := by ring
          _ = (d : F) ^ m * ((-1 : F) ^ (d - 1 - a) * q ^ a) *
                (2 * ((m + 1 : ℕ) : F) / (1 + q ^ d)) := by
              rw [pow_mul_neg_inv_pow_sub_field hq0 had]
          _ = (d : F) ^ m * (-1 : F) ^ a * q ^ a *
                (2 * ((m + 1 : ℕ) : F) / (1 + q ^ d)) := by
              rw [neg_one_pow_sub_even heven had]; ring
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [qGenocchiPoly_eq_mul_frobeniusEuler hqd0 hqd m, Polynomial.mul_comp, Polynomial.C_comp]
      simp only [← mul_assoc, ← Polynomial.C_mul]
      rw [hscalar a ha]

/-- Repaired pointwise multiplication theorem for `qGenocchiPoly` over an arbitrary field $F$:
for odd $d$ with $(d : F) \neq 0$, $1 + q \neq 0$, and $1 + q^d \neq 0$,
$$G_{n, q}(d x) = d^{n - 1} \sum_{a = 0}^{d - 1} (-1)^a q^a
G_{n, q^d}\!\left(x + \frac{a}{d}\right).$$ -/
theorem eval_qGenocchiPoly_natCast_mul {q : F} {d : ℕ} (hd : Odd d) (hd0 : (d : F) ≠ 0)
    (hq1 : 1 + q ≠ 0) (hqd : 1 + q ^ d ≠ 0) (x : F) (n : ℕ) :
    (qGenocchiPoly q n).eval ((d : F) * x) =
      (d : F) ^ (n - 1) * ∑ a ∈ range d,
        (-1 : F) ^ a * q ^ a * (qGenocchiPoly (q ^ d) n).eval (x + (a : F) / (d : F)) := by
  have h := congr_arg (Polynomial.eval x) (qGenocchiPoly_comp_natCast_mul_X hd hd0 hq1 hqd n)
  simpa only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_add] using h

/-- Repaired multiplication theorem over a field $F$ of characteristic zero (covering
$n \ge 1$ as well as $n = 0$). -/
theorem thm_10_qGenocchiPoly [CharZero F] {q : F} {d : ℕ} (hd : Odd d) (hq1 : 1 + q ≠ 0)
    (hqd : 1 + q ^ d ≠ 0) (x : F) (n : ℕ) :
    (qGenocchiPoly q n).eval ((d : F) * x) =
      (d : F) ^ (n - 1) * ∑ a ∈ range d,
        (-1 : F) ^ a * q ^ a * (qGenocchiPoly (q ^ d) n).eval (x + (a : F) / (d : F)) :=
  eval_qGenocchiPoly_natCast_mul hd (Nat.cast_ne_zero.mpr hd.pos.ne') hq1 hqd x n

/-- Classical $q = 1$ polynomial multiplication theorem for `Polynomial.genocchi` in $\mathbb{Q}[X]$
at odd $d$. -/
theorem genocchi_comp_natCast_mul_X_odd {d : ℕ} (hd : Odd d) (n : ℕ) :
    (Polynomial.genocchi n).comp (Polynomial.C (d : ℚ) * Polynomial.X) =
      Polynomial.C ((d : ℚ) ^ (n - 1)) * ∑ a ∈ range d,
        Polynomial.C ((-1 : ℚ) ^ a) *
          (Polynomial.genocchi n).comp (Polynomial.X + Polynomial.C ((a : ℚ) / (d : ℚ))) := by
  have h := qGenocchiPoly_comp_natCast_mul_X (q := (1 : ℚ)) hd
    (Nat.cast_ne_zero.mpr hd.pos.ne') (by norm_num) (by norm_num) n
  simpa only [qGenocchiPoly_one_left_rat, one_pow, mul_one] using h

/-- Classical $q = 1$ pointwise multiplication theorem for `Polynomial.genocchi` over any
commutative $\mathbb{Q}$-algebra $A$ at odd $d$. -/
theorem eval_genocchi_natCast_mul_odd {d : ℕ} (hd : Odd d) (x : ℚ) (n : ℕ) :
    (Polynomial.genocchi n).eval ((d : ℚ) * x) =
      (d : ℚ) ^ (n - 1) * ∑ a ∈ range d,
        (-1 : ℚ) ^ a * (Polynomial.genocchi n).eval (x + (a : ℚ) / (d : ℚ)) := by
  have h := congr_arg (Polynomial.eval x) (genocchi_comp_natCast_mul_X_odd hd n)
  simpa only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_add] using h

end MultiplicationTheorem

/-! ### 2. Repaired power-series coefficient identity -/

section SeriesIdentity

open Complex

private lemma hasFPowerSeriesOnBall_ofScalars_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ}
    (hr : 0 < r) (hc : ∀ {t : ℂ}, ‖t‖ < r → HasSum (fun k : ℕ ↦ c k * t ^ k) (f t)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 (ENNReal.ofReal r) := by
  refine ⟨?_, ENNReal.ofReal_pos.mpr hr, ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_
    have hr'_lt : ‖(r' : ℂ)‖ < r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r'.coe_nonneg,
        ← ENNReal.ofReal_lt_ofReal_iff hr, ENNReal.ofReal_coe_nnreal]
      exact hr'
    have hnorm := (hc hr'_lt).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at hnorm
    refine (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_tendsto (l := 0)
      (hnorm.congr fun k ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg r'.coe_nonneg]
  · intro y hy
    have hy_lt : ‖y‖ < r := by
      simpa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hr]
        using hy
    rw [zero_add]
    refine (hc hy_lt).congr_fun fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma norm_neg_q_mul_exp_lt_one {q : ℂ} (hq : ‖q‖ < 1) {t : ℂ}
    (ht : ‖t‖ < Real.log ((1 + ‖q‖) / 2)⁻¹) : ‖-q * Complex.exp t‖ < 1 := by
  set a : ℝ := (1 + ‖q‖) / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith [norm_nonneg q]
  have hqa : ‖q‖ < a := by dsimp [a]; linarith
  have hexp_lt : Real.exp t.re < a⁻¹ := by
    refine (Real.exp_le_exp.mpr (Complex.re_le_norm t)).trans_lt ?_
    exact (Real.exp_lt_exp.mpr ht).trans_eq (Real.exp_log (inv_pos.mpr ha_pos))
  rw [norm_mul, norm_neg, Complex.norm_exp]
  calc
    ‖q‖ * Real.exp t.re ≤ ‖q‖ * a⁻¹ := mul_le_mul_of_nonneg_left hexp_lt.le (norm_nonneg q)
    _ < a * a⁻¹ := by
      rcases eq_or_lt_of_le (norm_nonneg q) with h0 | hpos
      · rw [← h0, zero_mul]; exact mul_pos ha_pos (inv_pos.mpr ha_pos)
      · exact mul_lt_mul_of_pos_right hqa (inv_pos.mpr ha_pos)
    _ = 1 := mul_inv_cancel₀ ha_pos.ne'

private lemma q_mul_exp_add_one_ne_zero_of_lt_log {q : ℂ} (hq : ‖q‖ < 1) {t : ℂ}
    (ht : ‖t‖ < Real.log ((1 + ‖q‖) / 2)⁻¹) : q * Complex.exp t + 1 ≠ 0 := by
  intro heq
  have h1 : -q * Complex.exp t = 1 := by linear_combination -heq
  have hlt := norm_neg_q_mul_exp_lt_one hq ht
  rw [h1, norm_one] at hlt
  exact lt_irrefl _ hlt

private lemma summable_double_exp_q {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) {t : ℂ}
    (ht : ‖t‖ < Real.log ((1 + ‖q‖) / 2)⁻¹) :
    Summable (fun p : ℕ × ℕ ↦
      2 * t * ((-1 : ℂ) ^ p.1 * q ^ p.1 * ((p.1 : ℂ) + x) ^ p.2 * t ^ p.2 /
        (p.2.factorial : ℂ))) := by
  let F : ℕ → ℕ → ℂ := fun n m ↦
    2 * t * ((-1 : ℂ) ^ n * q ^ n * ((n : ℂ) + x) ^ m * t ^ m / (m.factorial : ℂ))
  have hnorm_sum : Summable (fun p : ℕ × ℕ ↦ ‖F p.1 p.2‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    have hinner : ∀ n : ℕ, HasSum (fun m : ℕ ↦ ‖F n m‖)
        (2 * ‖t‖ * ‖q‖ ^ n * Real.exp (‖(n : ℂ) + x‖ * ‖t‖)) := fun n ↦ by
      have hexp : HasSum (fun m : ℕ ↦ (‖(n : ℂ) + x‖ * ‖t‖) ^ m / (m.factorial : ℝ))
          (Real.exp (‖(n : ℂ) + x‖ * ‖t‖)) := by
        simpa [div_eq_mul_inv, smul_eq_mul] using
          (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ)
            (‖(n : ℂ) + x‖ * ‖t‖))
      refine (hexp.mul_left (2 * ‖t‖ * ‖q‖ ^ n)).congr_fun fun m ↦ ?_
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_ofNat, norm_div, norm_mul, norm_mul, norm_mul, norm_pow,
        norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast,
        mul_pow]
      ring
    refine ⟨fun n ↦ (hinner n).summable, ?_⟩
    set a : ℝ := (1 + ‖q‖) / 2
    have ha_pos : 0 < a := by dsimp [a]; linarith [norm_nonneg q]
    have hqa : ‖q‖ < a := by dsimp [a]; linarith
    have hexp_t_lt : Real.exp ‖t‖ < a⁻¹ :=
      (Real.exp_lt_exp.mpr ht).trans_eq (Real.exp_log (inv_pos.mpr ha_pos))
    have hratio : ‖q‖ * Real.exp ‖t‖ < 1 := by
      calc
        ‖q‖ * Real.exp ‖t‖ ≤ ‖q‖ * a⁻¹ := mul_le_mul_of_nonneg_left hexp_t_lt.le (norm_nonneg q)
        _ < a * a⁻¹ := by
          rcases eq_or_lt_of_le (norm_nonneg q) with h0 | hpos
          · rw [← h0, zero_mul]; exact mul_pos ha_pos (inv_pos.mpr ha_pos)
          · exact mul_lt_mul_of_pos_right hqa (inv_pos.mpr ha_pos)
        _ = 1 := mul_inv_cancel₀ ha_pos.ne'
    have hgeo : Summable (fun n : ℕ ↦
        (2 * ‖t‖ * Real.exp (‖x‖ * ‖t‖)) * (‖q‖ * Real.exp ‖t‖) ^ n) :=
      (summable_geometric_of_lt_one (by positivity) hratio).mul_left _
    refine Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeo
    rw [(hinner n).tsum_eq]
    have hle : ‖(n : ℂ) + x‖ * ‖t‖ ≤ ((n : ℝ) + ‖x‖) * ‖t‖ :=
      mul_le_mul_of_nonneg_right
        ((norm_add_le _ _).trans_eq (by rw [Complex.norm_natCast])) (norm_nonneg t)
    calc
      2 * ‖t‖ * ‖q‖ ^ n * Real.exp (‖(n : ℂ) + x‖ * ‖t‖)
        ≤ 2 * ‖t‖ * ‖q‖ ^ n * Real.exp (((n : ℝ) + ‖x‖) * ‖t‖) := by
          gcongr
      _ = 2 * ‖t‖ * Real.exp (‖x‖ * ‖t‖) * (‖q‖ * Real.exp ‖t‖) ^ n := by
          rw [add_mul, Real.exp_add, Real.exp_nat_mul, mul_pow]; ring
  exact hnorm_sum.of_norm

/-- Summability of `n ↦ 2 * (-1)^n * q^n * (n + x)^m` on `‖q‖ < 1`. -/
theorem summable_two_mul_neg_one_pow_mul_q_pow_mul_add_pow {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ)
    (m : ℕ) : Summable (fun n : ℕ ↦ 2 * (-1 : ℂ) ^ n * q ^ n * ((n : ℂ) + x) ^ m) := by
  have ha_pos : 0 < (1 + ‖q‖) / 2 := by linarith [norm_nonneg q]
  have ha_lt : (1 + ‖q‖) / 2 < 1 := by linarith
  have hr_pos : 0 < Real.log ((1 + ‖q‖) / 2)⁻¹ := Real.log_pos ((one_lt_inv₀ ha_pos).mpr ha_lt)
  set t₀ : ℝ := Real.log ((1 + ‖q‖) / 2)⁻¹ / 2
  have ht₀_pos : 0 < t₀ := half_pos hr_pos
  have ht₀_lt : ‖(t₀ : ℂ)‖ < Real.log ((1 + ‖q‖) / 2)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀_pos]
    exact half_lt_self hr_pos
  have hsum := ((summable_double_exp_q hq x ht₀_lt).prod_symm.prod_factor m).mul_left
    ((t₀ : ℂ) ^ (m + 1) / (m.factorial : ℂ))⁻¹
  have ht₀_ne : (t₀ : ℂ) ^ (m + 1) / (m.factorial : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr ht₀_pos.ne'))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  refine hsum.congr fun n ↦ ?_
  dsimp only [Function.uncurry, Prod.swap]
  have heq : 2 * (t₀ : ℂ) * ((-1 : ℂ) ^ n * q ^ n * ((n : ℂ) + x) ^ m * (t₀ : ℂ) ^ m /
        (m.factorial : ℂ)) =
      ((t₀ : ℂ) ^ (m + 1) / (m.factorial : ℂ)) *
        (2 * (-1 : ℂ) ^ n * q ^ n * ((n : ℂ) + x) ^ m) := by
    rw [pow_succ]; ring
  rw [heq, ← mul_assoc, inv_mul_cancel₀ ht₀_ne, one_mul]

/-- Repaired power-series coefficient identity (replacing printed `n^m`, `n = 1`, and `[2]_q`):
for $\lVert q \rVert < 1$, $x \in \mathbb{C}$, and $m \in \mathbb{N}$,
$$\frac{G_{m+1, q}(x)}{m + 1} = 2 \sum_{n=0}^\infty (-1)^n q^n (n + x)^m.$$ -/
theorem eq_118_hasSum_qGenocchiPoly {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) (m : ℕ) :
    HasSum (fun n : ℕ ↦ 2 * (-1 : ℂ) ^ n * q ^ n * ((n : ℂ) + x) ^ m)
      ((qGenocchiPoly q (m + 1)).eval x / ((m + 1 : ℕ) : ℂ)) := by
  set a : ℝ := (1 + ‖q‖) / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith [norm_nonneg q]
  have ha_lt : a < 1 := by dsimp [a]; linarith
  set r : ℝ := Real.log a⁻¹
  have hr_pos : 0 < r := Real.log_pos ((one_lt_inv₀ ha_pos).mpr ha_lt)
  let c₁ : ℕ → ℂ := fun k ↦ (qGenocchiPoly q k).eval x / (k.factorial : ℂ)
  let c₂ : ℕ → ℂ := fun k ↦ match k with
    | 0 => 0
    | j + 1 => (∑' n : ℕ, 2 * (-1 : ℂ) ^ n * q ^ n * ((n : ℂ) + x) ^ j) / (j.factorial : ℂ)
  have h1 : ∀ {t : ℂ}, ‖t‖ < r → HasSum (fun k : ℕ ↦ c₁ k * t ^ k) (qGenocchiGenKernel q x t) :=
    fun {t} ht ↦ by
      have hball := hasSum_eval_qGenocchiPoly_div_factorial_of_ball q x
        (fun w hw ↦ q_mul_exp_add_one_ne_zero_of_lt_log hq
          (by simpa only [Metric.mem_ball, dist_zero_right] using hw)) ht
      exact hball.congr_fun fun k ↦ by dsimp only [c₁]; ring
  have h2 : ∀ {t : ℂ}, ‖t‖ < r → HasSum (fun k : ℕ ↦ c₂ k * t ^ k) (qGenocchiGenKernel q x t) :=
    fun {t} ht ↦ by
      let F : ℕ → ℕ → ℂ := fun n j ↦
        2 * t * ((-1 : ℂ) ^ n * q ^ n * ((n : ℂ) + x) ^ j * t ^ j / (j.factorial : ℂ))
      have hF : Summable (Function.uncurry F) := summable_double_exp_q hq x ht
      have hinner : ∀ n : ℕ, HasSum (fun j : ℕ ↦ F n j)
          (2 * t * Complex.exp (x * t) * (-q * Complex.exp t) ^ n) := fun n ↦ by
        have hexp : HasSum (fun j : ℕ ↦ (((n : ℂ) + x) * t) ^ j / (j.factorial : ℂ))
            (Complex.exp (((n : ℂ) + x) * t)) := by
          simpa [div_eq_mul_inv, smul_eq_mul] using
            (Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ)
              (((n : ℂ) + x) * t))
        have hmul := hexp.mul_left (2 * t * ((-1 : ℂ) ^ n * q ^ n))
        have hpow_q : (-q * Complex.exp t) ^ n =
            (-1 : ℂ) ^ n * q ^ n * Complex.exp t ^ n := by
          rw [mul_pow, neg_eq_neg_one_mul, mul_pow]
        have hrhs : 2 * t * ((-1 : ℂ) ^ n * q ^ n) * Complex.exp (((n : ℂ) + x) * t) =
            2 * t * Complex.exp (x * t) * (-q * Complex.exp t) ^ n := by
          rw [add_mul, Complex.exp_add, Complex.exp_nat_mul, hpow_q]; ring
        rw [hrhs] at hmul
        exact hmul.congr_fun fun j ↦ by dsimp only [F]; rw [mul_pow]; ring
      have houter : HasSum (fun n : ℕ ↦ 2 * t * Complex.exp (x * t) * (-q * Complex.exp t) ^ n)
          (qGenocchiGenKernel q x t) := by
        have hgeo := (hasSum_geometric_of_norm_lt_one (norm_neg_q_mul_exp_lt_one hq ht)).mul_left
          (2 * t * Complex.exp (x * t))
        have hrhs : 2 * t * Complex.exp (x * t) * (1 - -q * Complex.exp t)⁻¹ =
            qGenocchiGenKernel q x t := by
          rw [qGenocchiGenKernel_def]
          have hden : q * Complex.exp t + 1 ≠ 0 := q_mul_exp_add_one_ne_zero_of_lt_log hq ht
          have hden' : 1 - -q * Complex.exp t = q * Complex.exp t + 1 := by ring
          rw [hden']
          field_simp [hden]
        exact hrhs ▸ hgeo
      have hsum_nm : (∑' n : ℕ, ∑' j : ℕ, F n j) = qGenocchiGenKernel q x t := by
        have hrow : (fun n : ℕ ↦ ∑' j : ℕ, F n j) =
            fun n : ℕ ↦ 2 * t * Complex.exp (x * t) * (-q * Complex.exp t) ^ n :=
          funext fun n ↦ (hinner n).tsum_eq
        rw [hrow, houter.tsum_eq]
      have hcomm := hF.tsum_comm
      rw [hsum_nm] at hcomm
      have hcol := hF.prod_symm.prod.hasSum
      dsimp only [Function.uncurry, Prod.swap] at hcol
      rw [hcomm] at hcol
      refine (hasSum_nat_add_iff' 1).mp ?_
      rw [Finset.sum_range_one, pow_zero, mul_one, show c₂ 0 = 0 from rfl, sub_zero]
      refine hcol.congr_fun fun j ↦ ?_
      have hterm : (fun n : ℕ ↦ F n j) = fun n : ℕ ↦
          (t ^ (j + 1) / (j.factorial : ℂ)) * (2 * (-1 : ℂ) ^ n * q ^ n * ((n : ℂ) + x) ^ j) :=
        funext fun n ↦ by dsimp only [F]; rw [pow_succ]; ring
      symm
      rw [hterm, tsum_mul_left]
      dsimp only [c₂]; ring
  have hps1 := hasFPowerSeriesOnBall_ofScalars_of_hasSum hr_pos h1
  have hps2 := hasFPowerSeriesOnBall_ofScalars_of_hasSum hr_pos h2
  have heq_series := hps1.hasFPowerSeriesAt.eq_formalMultilinearSeries hps2.hasFPowerSeriesAt
  have heq_c : c₁ = c₂ := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ heq_series
  have hcoeff := congrFun heq_c (m + 1)
  dsimp only [c₁, c₂] at hcoeff
  have hfac_m : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hsum_eq : (∑' n : ℕ, 2 * (-1 : ℂ) ^ n * q ^ n * ((n : ℂ) + x) ^ m) =
      (qGenocchiPoly q (m + 1)).eval x / ((m + 1 : ℕ) : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul] at hcoeff
    have hmul := congr_arg (· * (m.factorial : ℂ)) hcoeff
    rw [div_mul_cancel₀ _ hfac_m, div_mul_eq_mul_div,
      show (qGenocchiPoly q (m + 1)).eval x * (m.factorial : ℂ) /
          (((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ)) =
        (qGenocchiPoly q (m + 1)).eval x / ((m + 1 : ℕ) : ℂ) by field_simp [hm1, hfac_m]]
      at hmul
    exact hmul.symm
  rw [← hsum_eq]
  exact (summable_two_mul_neg_one_pow_mul_q_pow_mul_add_pow hq x m).hasSum

/-- `tsum` form of the repaired series identity: for $\lVert q \rVert < 1$,
$\frac{G_{m+1, q}(x)}{m + 1} = 2 \sum_{n=0}^\infty (-1)^n q^n (n + x)^m$. -/
theorem eq_118_tsum_qGenocchiPoly {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) (m : ℕ) :
    2 * ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ n * ((n : ℂ) + x) ^ m =
      (qGenocchiPoly q (m + 1)).eval x / ((m + 1 : ℕ) : ℂ) := by
  have h := (eq_118_hasSum_qGenocchiPoly hq x m).tsum_eq
  simpa only [← tsum_mul_left, mul_assoc] using h

/-- Specialization of the repaired series identity at $x = 0$ for $q$-Genocchi numbers:
for $\lVert q \rVert < 1$, $\frac{G_{m+1, q}}{m + 1} = 2 \sum_{n=0}^\infty (-1)^n q^n n^m$. -/
theorem eq_118_hasSum_qGenocchiNumber {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    HasSum (fun n : ℕ ↦ 2 * (-1 : ℂ) ^ n * q ^ n * (n : ℂ) ^ m)
      (qGenocchiNumber q (m + 1) / ((m + 1 : ℕ) : ℂ)) := by
  simpa only [add_zero, eval_zero_qGenocchiPoly] using eq_118_hasSum_qGenocchiPoly hq 0 m

end SeriesIdentity

/-! ### 3. Repaired $q$-Hurwitz zeta function, analyticity, interpolation, and Mellin transform -/

section QHurwitzZeta

open Complex MeasureTheory Set

/-- Repaired $q$-Hurwitz zeta function:
$\zeta(s, x : q) = 2 \sum_{n=0}^\infty \frac{(-1)^n q^n}{(n + x)^s}$. -/
noncomputable def qHurwitzZeta (s x q : ℂ) : ℂ :=
  2 * ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ n / ((n : ℂ) + x) ^ s

/-- Definitional unfolding of `qHurwitzZeta`. -/
theorem qHurwitzZeta_def (s x q : ℂ) :
    qHurwitzZeta s x q = 2 * ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ n / ((n : ℂ) + x) ^ s := rfl

private lemma summable_add_pow_mul_norm_pow {q : ℂ} (hq : ‖q‖ < 1) (x : ℝ) (M : ℕ) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + x) ^ M * ‖q‖ ^ n) := by
  have heq : (fun n : ℕ ↦ ((n : ℝ) + x) ^ M * ‖q‖ ^ n) =
      fun n : ℕ ↦ ∑ j ∈ Finset.range (M + 1),
        (M.choose j : ℝ) * x ^ (M - j) * ((n : ℝ) ^ j * ‖q‖ ^ n) := by
    ext n; rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  have hterm : ∀ j : ℕ,
      Summable (fun n : ℕ ↦ (M.choose j : ℝ) * x ^ (M - j) * ((n : ℝ) ^ j * ‖q‖ ^ n)) := fun j ↦ by
    have hnorm := summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℝ) j (r := ‖q‖)
      (by simpa only [Real.norm_of_nonneg (norm_nonneg q)] using hq)
    refine (hnorm.congr fun n ↦ ?_).mul_left _
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) j)
      (pow_nonneg (norm_nonneg q) n))]
  have hsum_range : ∀ N : ℕ, Summable (fun n : ℕ ↦
      ∑ j ∈ Finset.range N, (M.choose j : ℝ) * x ^ (M - j) * ((n : ℝ) ^ j * ‖q‖ ^ n)) := by
    intro N; induction N with
    | zero => simp
    | succ N ih => simpa only [Finset.sum_range_succ] using ih.add (hterm N)
  exact hsum_range (M + 1)

private lemma norm_qHurwitzZeta_term_le {s₀ w : ℂ} (hw : w ∈ Metric.ball s₀ 1) {x : ℝ}
    (hx : 0 < x) (q : ℂ) (n : ℕ) :
    ‖(-1 : ℂ) ^ n * q ^ n / ((n : ℂ) + (x : ℂ)) ^ w‖ ≤
      (max 1 (x ^ (-(s₀.re + 1))) + ((n : ℝ) + x) ^ Nat.ceil (max (1 - s₀.re) 0)) * ‖q‖ ^ n := by
  have hnx_pos : 0 < (n : ℝ) + x := by positivity
  have hcast : (n : ℂ) + (x : ℂ) = (((n : ℝ) + x : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, hcast,
    Complex.norm_cpow_eq_rpow_re_of_pos hnx_pos, div_eq_mul_inv, ← Real.rpow_neg hnx_pos.le,
    mul_comm (‖q‖ ^ n)]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
  have hdist : |w.re - s₀.re| < 1 := by
    have hre : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s₀)
    exact hre.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
  have hw_gt : s₀.re - 1 < w.re := (abs_sub_lt_iff.mp hdist).2 |> fun h ↦ by linarith
  have hw_lt : w.re < s₀.re + 1 := (abs_sub_lt_iff.mp hdist).1 |> fun h ↦ by linarith
  rcases le_or_gt ((n : ℝ) + x) 1 with hle1 | hgt1
  · refine le_add_of_le_of_nonneg ?_ (pow_nonneg hnx_pos.le _)
    have h1 : ((n : ℝ) + x) ^ (-w.re) ≤ ((n : ℝ) + x) ^ (-(s₀.re + 1)) :=
      Real.rpow_le_rpow_of_exponent_ge hnx_pos hle1 (by linarith)
    refine h1.trans ?_
    rcases le_or_gt 0 (-(s₀.re + 1)) with hnonneg | hneg
    · exact (Real.rpow_le_one hnx_pos.le hle1 hnonneg).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hx (by linarith) hneg.le).trans (le_max_right _ _)
  · refine le_add_of_nonneg_of_le (le_max_of_le_left zero_le_one) ?_
    have hle_max : -w.re ≤ max (1 - s₀.re) 0 :=
      (by linarith : -w.re ≤ 1 - s₀.re).trans (le_max_left _ _)
    have hceil : -w.re ≤ (Nat.ceil (max (1 - s₀.re) 0) : ℝ) := hle_max.trans (Nat.le_ceil _)
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hgt1.le hceil

/-- Absolute summability of the series defining `qHurwitzZeta s (x : ℂ) q` for $\lVert q \rVert < 1$
and $0 < x$ at every $s \in \mathbb{C}$. -/
theorem summable_norm_qHurwitzZeta_term (s : ℂ) {x : ℝ} (hx : 0 < x) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(-1 : ℂ) ^ n * q ^ n / ((n : ℂ) + (x : ℂ)) ^ s‖) := by
  have hmaj : Summable (fun n : ℕ ↦
      (max 1 (x ^ (-(s.re + 1))) + ((n : ℝ) + x) ^ Nat.ceil (max (1 - s.re) 0)) * ‖q‖ ^ n) := by
    simp_rw [add_mul]
    exact ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _).add
      (summable_add_pow_mul_norm_pow hq x _)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_qHurwitzZeta_term_le (Metric.mem_ball_self zero_lt_one) hx q) hmaj

/-- Summability of the series defining `qHurwitzZeta s (x : ℂ) q` for $\lVert q \rVert < 1$ and
$0 < x$ at every $s \in \mathbb{C}$. -/
theorem summable_qHurwitzZeta_term (s : ℂ) {x : ℝ} (hx : 0 < x) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * q ^ n / ((n : ℂ) + (x : ℂ)) ^ s) :=
  (summable_norm_qHurwitzZeta_term s hx hq).of_norm

/-- Entire complex differentiability of $s \mapsto \zeta(s, x : q)$ on $\mathbb{C}$ for $0 < x$
and $\lVert q \rVert < 1$. -/
theorem differentiable_qHurwitzZeta {x : ℝ} (hx : 0 < x) {q : ℂ} (hq : ‖q‖ < 1) :
    Differentiable ℂ (fun s : ℂ ↦ qHurwitzZeta s (x : ℂ) q) := by
  intro s₀
  let u : ℕ → ℝ := fun n ↦
    (max 1 (x ^ (-(s₀.re + 1))) + ((n : ℝ) + x) ^ Nat.ceil (max (1 - s₀.re) 0)) * ‖q‖ ^ n
  have hu : Summable u := by
    simp_rw [u, add_mul]
    exact ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _).add
      (summable_add_pow_mul_norm_pow hq x _)
  have hf : ∀ n : ℕ, DifferentiableOn ℂ
      (fun w : ℂ ↦ (-1 : ℂ) ^ n * q ^ n / ((n : ℂ) + (x : ℂ)) ^ w) (Metric.ball s₀ 1) := by
    intro n
    have hnx : (n : ℂ) + (x : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < (n : ℝ) + x := by positivity
      exact_mod_cast hpos.ne'
    refine Differentiable.differentiableOn fun w ↦ ?_
    exact (differentiableAt_const _).div (differentiableAt_id.const_cpow (.inl hnx))
      (cpow_ne_zero_iff.mpr (.inl hnx))
  have hdiff : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ n / ((n : ℂ) + (x : ℂ)) ^ w)
      (Metric.ball s₀ 1) :=
    Complex.differentiableOn_tsum_of_summable_norm hu hf Metric.isOpen_ball
      fun n w hw ↦ norm_qHurwitzZeta_term_le hw hx q n
  have hball := (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self zero_lt_one))).const_mul (2 : ℂ)
  exact hball.congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ (qHurwitzZeta_def w (x : ℂ) q).symm)

/-- Entire analyticity of $s \mapsto \zeta(s, x : q)$ on $\mathbb{C}$ for $0 < x$ and
$\lVert q \rVert < 1$. -/
theorem analyticOnNhd_qHurwitzZeta {x : ℝ} (hx : 0 < x) {q : ℂ} (hq : ‖q‖ < 1) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ qHurwitzZeta s (x : ℂ) q) Set.univ :=
  (differentiable_qHurwitzZeta hx hq).differentiableOn.analyticOnNhd isOpen_univ

/-- Negative-integer interpolation of the repaired $q$-Hurwitz zeta function:
for $\lVert q \rVert < 1$, $x \in \mathbb{C}$, and $m \in \mathbb{N}$,
$$\zeta(-m, x : q) = \frac{G_{m+1, q}(x)}{m + 1}.$$ -/
theorem qHurwitzZeta_neg_natCast {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) (m : ℕ) :
    qHurwitzZeta (-(m : ℂ)) x q = (qGenocchiPoly q (m + 1)).eval x / ((m + 1 : ℕ) : ℂ) := by
  rw [qHurwitzZeta_def]
  have hterm : (fun n : ℕ ↦ (-1 : ℂ) ^ n * q ^ n / ((n : ℂ) + x) ^ (-(m : ℂ))) =
      fun n : ℕ ↦ (-1 : ℂ) ^ n * q ^ n * ((n : ℂ) + x) ^ m := by
    ext n; rw [Complex.cpow_neg, div_inv_eq_mul, Complex.cpow_natCast]
  rw [hterm]
  exact eq_118_tsum_qGenocchiPoly hq x m

/-- Evaluation of `qHurwitzZeta` at $s = 0$: $\zeta(0, x : q) = G_{1, q}(x) = \frac{2}{1 + q}$. -/
@[simp, grind =] theorem qHurwitzZeta_zero {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    qHurwitzZeta 0 x q = 2 / (1 + q) := by
  simpa only [Nat.cast_zero, neg_zero, zero_add, qGenocchiPoly_one, Polynomial.eval_C,
    Nat.cast_one, div_one] using qHurwitzZeta_neg_natCast hq x 0

private lemma norm_one_add_q_mul_exp_neg_ge {q : ℂ} {t : ℝ} (ht : 0 ≤ t) :
    1 - ‖q‖ ≤ ‖1 + q * Complex.exp (-t : ℂ)‖ := by
  have hexp : ‖Complex.exp (-t : ℂ)‖ ≤ 1 := by
    rw [show (-t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl, Complex.norm_exp_ofReal]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hmul : ‖q * Complex.exp (-t : ℂ)‖ ≤ ‖q‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg q) hexp
  have hrev := norm_sub_norm_le (1 : ℂ) (-(q * Complex.exp (-t : ℂ)))
  rw [norm_one, norm_neg, sub_neg_eq_add] at hrev
  linarith

private lemma one_add_q_mul_exp_neg_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {t : ℝ} (ht : 0 ≤ t) :
    1 + q * Complex.exp (-t : ℂ) ≠ 0 := by
  intro h0
  have hge := norm_one_add_q_mul_exp_neg_ge (q := q) ht
  rw [h0, norm_zero] at hge
  linarith

/-- Mellin convergence of $t \mapsto -\mathcal{F}_q(x, -t)$ at $s - 1$ for $\mathrm{Re}(s) > 0$,
$0 < x$, and $\lVert q \rVert < 1$. -/
theorem mellinConvergent_neg_qGenocchiGenKernel_neg {s : ℂ} (hs : 0 < s.re) {x : ℝ}
    (hx : 0 < x) {q : ℂ} (hq : ‖q‖ < 1) :
    MellinConvergent (fun t : ℝ ↦ -qGenocchiGenKernel q (x : ℂ) (-t)) (s - 1) := by
  let f : ℝ → ℂ := fun t ↦ -qGenocchiGenKernel q (x : ℂ) (-t)
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hcont : ContinuousOn f (Ioi 0) := by
    intro t ht
    have hden : q * Complex.exp (-t : ℂ) + 1 ≠ 0 := by
      simpa only [add_comm] using one_add_q_mul_exp_neg_ne_zero hq (mem_Ioi.mp ht).le
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ -qGenocchiGenKernel q (x : ℂ) (-w)) (t : ℂ) :=
      ((differentiableAt_qGenocchiGenKernel q (x : ℂ) hden).comp (t : ℂ)
        differentiableAt_id.neg).neg
    exact (hd.continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
  have hbound : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ (2 / (1 - ‖q‖)) * t * Real.exp (-x * t) := fun t ht ↦ by
    have hden := norm_one_add_q_mul_exp_neg_ge (q := q) ht.le
    have hker : f t = (2 * (t : ℂ)) / (1 + q * Complex.exp (-t : ℂ)) *
        Complex.exp (-(x : ℂ) * (t : ℂ)) := by
      dsimp only [f]; rw [qGenocchiGenKernel_def]
      rw [show (x : ℂ) * (-t : ℂ) = -(x : ℂ) * (t : ℂ) by ring,
        add_comm (q * Complex.exp (-t : ℂ)) 1]
      ring
    rw [hker, norm_mul, norm_div, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht, show -(x : ℂ) * (t : ℂ) = ((-x * t : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
    calc
      2 * t / ‖1 + q * Complex.exp (-t : ℂ)‖ * Real.exp (-x * t)
        ≤ 2 * t / (1 - ‖q‖) * Real.exp (-x * t) := by gcongr
      _ = (2 / (1 - ‖q‖)) * t * Real.exp (-x * t) := by ring
  have hf_bot : f =O[𝓝[>] 0] (· ^ (-(-1 : ℝ))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 / (1 - ‖q‖), eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_)⟩
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hbd := hbound t ht_pos
    have hexp : Real.exp (-x * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hrpow : t ^ (-(-1 : ℝ)) = t := by simp
    rw [hrpow, Real.norm_of_nonneg ht_pos.le]
    calc
      ‖f t‖ ≤ (2 / (1 - ‖q‖)) * t * Real.exp (-x * t) := hbd
      _ ≤ (2 / (1 - ‖q‖)) * t * 1 :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg (div_nonneg zero_le_two h1q.le) ht_pos.le)
      _ = 2 / (1 - ‖q‖) * t := mul_one _
  have hf_top : f =O[atTop] fun t ↦ Real.exp (-(x / 2) * t) := by
    have hpow := (isLittleO_pow_exp_pos_mul_atTop (1 : ℕ) (half_pos hx)).isBigO
    obtain ⟨C, hC⟩ := hpow.bound
    rw [Asymptotics.isBigO_iff]
    refine ⟨(2 / (1 - ‖q‖)) * C, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), hC] with t ht hCt
    have hbd := hbound t ht
    have hr : Real.exp (-x * t) = Real.exp (-(x / 2) * t) * Real.exp (-(x / 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hCt' : t ≤ C * Real.exp (x / 2 * t) := by
      simpa only [pow_one, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (Real.exp_pos _).le]
        using hCt
    have hCt'' : t * Real.exp (-(x / 2) * t) ≤ C := by
      calc
        t * Real.exp (-(x / 2) * t) ≤ C * Real.exp (x / 2 * t) * Real.exp (-(x / 2) * t) :=
          mul_le_mul_of_nonneg_right hCt' (Real.exp_pos _).le
        _ = C * (Real.exp (x / 2 * t) * Real.exp (-(x / 2) * t)) := mul_assoc _ _ _
        _ = C := by rw [← Real.exp_add, show x / 2 * t + -(x / 2) * t = 0 by ring, Real.exp_zero,
          mul_one]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      ‖f t‖ ≤ (2 / (1 - ‖q‖)) * t * Real.exp (-x * t) := hbd
      _ = (2 / (1 - ‖q‖)) * (t * Real.exp (-(x / 2) * t)) * Real.exp (-(x / 2) * t) := by
        rw [hr]; ring
      _ ≤ (2 / (1 - ‖q‖)) * C * Real.exp (-(x / 2) * t) := by gcongr
  exact mellinConvergent_of_isBigO_rpow_exp (half_pos hx)
    (hcont.locallyIntegrableOn measurableSet_Ioi) hf_top hf_bot (by simpa [sub_re, one_re] using hs)

/-- `HasMellin` form of the Mellin transform representation for the repaired $q$-Hurwitz zeta
function: for $\mathrm{Re}(s) > 0$, $0 < x$, and $\lVert q \rVert < 1$,
$$\int_0^\infty t^{s - 2} (-\mathcal{F}_q(x, -t))\,dt = \Gamma(s)\,\zeta(s, x : q).$$ -/
theorem hasMellin_neg_qGenocchiGenKernel_neg {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x)
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasMellin (fun t : ℝ ↦ -qGenocchiGenKernel q (x : ℂ) (-t)) (s - 1)
      (Complex.Gamma s * qHurwitzZeta s (x : ℂ) q) := by
  refine ⟨mellinConvergent_neg_qGenocchiGenKernel_neg hs hx hq, ?_⟩
  let F : ℕ → ℝ → ℂ := fun n t ↦
    2 * (-1 : ℂ) ^ n * q ^ n * ((t : ℂ) ^ (s - 1) * (Real.exp (-(((n : ℝ) + x) * t)) : ℂ))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi (0 : ℝ))) := fun n ↦ by
    set r : ℝ := (n : ℝ) + x
    have hr : 0 < r := by positivity
    have hgam := Complex.GammaIntegral_convergent hs
    have hcomp : IntegrableOn (fun t : ℝ ↦ (Real.exp (-(r * t)) : ℂ) * (r * t : ℂ) ^ (s - 1))
        (Ioi 0) := by
      have h := (integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (u : ℂ) ^ (s - 1)) 0 hr).mpr (by simpa using hgam)
      simpa only [mul_zero] using h.congr_fun (fun t _ ↦ by push_cast; rfl) measurableSet_Ioi
    have hr0 : (r : ℂ) ^ (s - 1) ≠ 0 :=
      cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hr.ne'))
    have hscaled : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (Real.exp (-(r * t)) : ℂ))
        (Ioi 0) := by
      refine (hcomp.const_mul (((r : ℂ) ^ (s - 1))⁻¹)).congr ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
      dsimp only
      rw [mul_cpow_ofReal_nonneg hr.le (mem_Ioi.mp ht).le,
        mul_left_comm (Real.exp (-(r * t)) : ℂ), ← mul_assoc, inv_mul_cancel₀ hr0, one_mul,
        mul_comm]
    exact hscaled.const_mul (2 * (-1 : ℂ) ^ n * q ^ n)
  have hF_norm_eval : ∀ n : ℕ, ∫ t : ℝ in Ioi 0, ‖F n t‖ =
      2 * Real.Gamma s.re * (‖q‖ ^ n * (1 / ((n : ℝ) + x)) ^ s.re) := fun n ↦ by
    have hnx : 0 < (n : ℝ) + x := by positivity
    have hcongr : EqOn (fun t : ℝ ↦ ‖F n t‖)
        (fun t : ℝ ↦ (2 * ‖q‖ ^ n) * (t ^ (s.re - 1) * Real.exp (-(((n : ℝ) + x) * t))))
        (Ioi 0) := fun t ht ↦ by
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_mul, norm_ofNat, norm_pow, norm_neg, norm_one, one_pow,
        mul_one, norm_pow, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp ht),
        sub_re, one_re, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs hnx]
    ring
  have hF_norm_sum : Summable (fun n : ℕ ↦ ∫ t : ℝ in Ioi 0, ‖F n t‖) := by
    simp_rw [hF_norm_eval]
    refine Summable.mul_left _ ?_
    have hgeo : Summable (fun n : ℕ ↦ (1 / x) ^ s.re * ‖q‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeo
    rw [mul_comm (‖q‖ ^ n)]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
    exact Real.rpow_le_rpow (by positivity) (one_div_le_one_div_of_le hx (by linarith)) hs.le
  have hhas := hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  have hterm_int : ∀ n : ℕ, ∫ t : ℝ in Ioi 0, F n t =
      Complex.Gamma s * (2 * (-1 : ℂ) ^ n * q ^ n / ((n : ℂ) + (x : ℂ)) ^ s) := fun n ↦ by
    have hnx : 0 < (n : ℝ) + x := by positivity
    have hcast : (n : ℂ) + (x : ℂ) = (((n : ℝ) + x : ℝ) : ℂ) := by push_cast; rfl
    have hgam := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s) (r := (n : ℝ) + x) hs hnx
    rw [show (1 / ((n : ℝ) + x : ℝ) : ℂ) = (((n : ℝ) + x : ℝ) : ℂ)⁻¹ by rw [one_div],
      Complex.inv_cpow_ofReal_nonneg hnx.le, ← hcast] at hgam
    have hcongr : EqOn (F n)
        (fun t : ℝ ↦ (2 * (-1 : ℂ) ^ n * q ^ n) *
          ((t : ℂ) ^ (s - 1) * Complex.exp (-(((n : ℂ) + (x : ℂ)) * (t : ℂ))))) (Ioi 0) :=
      fun t _ ↦ by
        dsimp only [F]
        have hexp_eq : (Real.exp (-(((n : ℝ) + x) * t)) : ℂ) =
            Complex.exp (-(((n : ℂ) + (x : ℂ)) * (t : ℂ))) := by
          rw [show -(((n : ℂ) + (x : ℂ)) * (t : ℂ)) = ((-(((n : ℝ) + x) * t) : ℝ) : ℂ) by
            push_cast; ring, Complex.ofReal_exp]
        rw [hexp_eq]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hgam]
    ring
  have hsum_rhs : HasSum (fun n : ℕ ↦ ∫ t : ℝ in Ioi 0, F n t)
      (Complex.Gamma s * qHurwitzZeta s (x : ℂ) q) := by
    have hsumm := (summable_qHurwitzZeta_term s hx hq).hasSum
    have hmul := (hsumm.mul_left (2 : ℂ)).mul_left (Complex.Gamma s)
    rw [← qHurwitzZeta_def] at hmul
    exact hmul.congr_fun fun n ↦ by rw [hterm_int n]; ring
  have hint_eq : ∫ t : ℝ in Ioi 0, (∑' n : ℕ, F n t) =
      mellin (fun t : ℝ ↦ -qGenocchiGenKernel q (x : ℂ) (-t)) (s - 1) := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht_pos.ne'
    have hpow_t : (t : ℂ) ^ (s - 1 - 1) * (t : ℂ) = (t : ℂ) ^ (s - 1) := by
      have h1 : (t : ℂ) = (t : ℂ) ^ (1 : ℂ) := (Complex.cpow_one _).symm
      conv_lhs => rhs; rw [h1]
      rw [← Complex.cpow_add _ _ ht_ne, sub_add_cancel]
    have hexp_norm : ‖-q * Complex.exp (-t : ℂ)‖ < 1 := by
      rw [norm_mul, norm_neg, show (-t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_exp_ofReal]
      exact (mul_le_of_le_one_right (norm_nonneg q)
        (Real.exp_le_one_iff.mpr (by linarith))).trans_lt hq
    have hgeo := (hasSum_geometric_of_norm_lt_one hexp_norm).mul_left
      (2 * (t : ℂ) ^ (s - 1) * (Real.exp (-(x * t)) : ℂ))
    have hgeo_tsum := hgeo.tsum_eq
    have hF_eq : (fun n : ℕ ↦ F n t) = fun n : ℕ ↦
        2 * (t : ℂ) ^ (s - 1) * (Real.exp (-(x * t)) : ℂ) * (-q * Complex.exp (-t : ℂ)) ^ n := by
      ext n; dsimp only [F]
      have hexp_nt : Complex.exp ((n : ℂ) * (-t : ℂ)) = (Real.exp (-(n * t)) : ℂ) := by
        rw [show (n : ℂ) * (-t : ℂ) = ((-(n * t) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp]
      rw [mul_pow, neg_eq_neg_one_mul q, mul_pow, ← Complex.exp_nat_mul, hexp_nt,
        show (-(((n : ℝ) + x) * t)) = -(x * t) + -(n * t) by ring, Real.exp_add]
      push_cast; ring
    rw [hF_eq, hgeo_tsum, smul_eq_mul, qGenocchiGenKernel_def]
    have hden : q * Complex.exp (-t : ℂ) + 1 ≠ 0 := by
      simpa only [add_comm] using one_add_q_mul_exp_neg_ne_zero hq ht_pos.le
    have hden' : 1 - -q * Complex.exp (-t : ℂ) = q * Complex.exp (-t : ℂ) + 1 := by ring
    have hexp_xt : Complex.exp ((x : ℂ) * (-t : ℂ)) = (Real.exp (-(x * t)) : ℂ) := by
      rw [show (x : ℂ) * (-t : ℂ) = ((-(x * t) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    rw [hexp_xt, hden', ← hpow_t]
    field_simp [hden]
  exact ((hhas.unique hsum_rhs).symm.trans hint_eq).symm

/-- Repaired Mellin transform representation of the $q$-Hurwitz zeta function:
for $\mathrm{Re}(s) > 0$, $0 < x$, and $\lVert q \rVert < 1$,
$$\zeta(s, x : q) = \frac{1}{\Gamma(s)} \int_0^\infty t^{s - 2} (-\mathcal{F}_q(x, -t))\,dt.$$ -/
theorem eq_119_mellin_qHurwitzZeta {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x)
    {q : ℂ} (hq : ‖q‖ < 1) :
    (Complex.Gamma s)⁻¹ * mellin (fun t : ℝ ↦ -qGenocchiGenKernel q (x : ℂ) (-t)) (s - 1) =
      qHurwitzZeta s (x : ℂ) q := by
  have hm := (hasMellin_neg_qGenocchiGenKernel_neg hs hx hq).2
  rw [hm, ← mul_assoc, inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hs), one_mul]

end QHurwitzZeta

/-! ### 4. $q \to 1^-$ limits and classical zeta / Hurwitz zeta bridges -/

section LimitAndZetaBridges

open Complex intervalIntegral Set PaperLib.DirichletEta

/-- Odd-even paired series representation of `qHurwitzZeta` for $\lVert q \rVert < 1$ and $0 < x$:
$$\zeta(s, x : q) = 2 \sum_{k=0}^\infty \left(
  \frac{q^{2k}}{(2k + x)^s} - \frac{q^{2k+1}}{(2k + 1 + x)^s}\right).$$ -/
theorem qHurwitzZeta_eq_tsum_pair (s : ℂ) {x : ℝ} (hx : 0 < x) {q : ℂ} (hq : ‖q‖ < 1) :
    qHurwitzZeta s (x : ℂ) q =
      2 * ∑' k : ℕ,
        (q ^ (2 * k) / ((2 * k : ℂ) + (x : ℂ)) ^ s -
          q ^ (2 * k + 1) / ((2 * k + 1 : ℂ) + (x : ℂ)) ^ s) := by
  let f : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * q ^ n / ((n : ℂ) + (x : ℂ)) ^ s
  let p : ℕ → ℂ := fun k ↦
    q ^ (2 * k) / ((2 * k : ℂ) + (x : ℂ)) ^ s -
      q ^ (2 * k + 1) / ((2 * k + 1 : ℂ) + (x : ℂ)) ^ s
  have hf : Summable f := summable_qHurwitzZeta_term s hx hq
  have hp_eq : ∀ k : ℕ, f (2 * k) + f (2 * k + 1) = p k := fun k ↦ by
    dsimp only [f, p]
    simp only [pow_add, pow_one, pow_mul, neg_one_sq, one_pow, one_mul, mul_neg_one]
    push_cast; ring
  have hp : Summable p := by
    have hev : Summable (fun k : ℕ ↦ f (2 * k)) :=
      hf.comp_injective fun a b hab ↦ by omega
    have hod : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
      hf.comp_injective fun a b hab ↦ by omega
    exact (hev.add hod).congr hp_eq
  have hpart : ∀ K : ℕ, ∑ n ∈ Finset.range (2 * K), f n = ∑ k ∈ Finset.range K, p k := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
        add_assoc, hp_eq]
  have h1 : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range (2 * K), f n) atTop (𝓝 (∑' n : ℕ, f n)) :=
    hf.hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_mono (fun K ↦ Nat.le_mul_of_pos_left K two_pos) tendsto_id)
  have h2 : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, p k) atTop (𝓝 (∑' k : ℕ, p k)) :=
    hp.hasSum.tendsto_sum_nat
  rw [qHurwitzZeta_def]
  exact congr_arg (2 * ·) (tendsto_nhds_unique (h1.congr hpart) h2)

private lemma one_div_real_cpow_sub_add_one {y : ℝ} (hy : 0 < y) (s : ℂ) :
    1 / (y : ℂ) ^ s - 1 / ((y + 1 : ℝ) : ℂ) ^ s =
      s * ∫ t : ℝ in y..(y + 1), (1 / (t : ℂ) ^ (s + 1)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have h0 : (0 : ℝ) ∉ uIcc y (y + 1) := by
      rw [uIcc_of_le (by linarith)]
      intro hmem
      linarith [hmem.1]
    have hcongr : EqOn (fun t : ℝ ↦ 1 / (t : ℂ) ^ (s + 1))
        (fun t : ℝ ↦ (t : ℂ) ^ (-(s + 1))) (uIcc y (y + 1)) := fun t _ ↦ by
      change 1 / (t : ℂ) ^ (s + 1) = (t : ℂ) ^ (-(s + 1))
      rw [one_div, cpow_neg]
    rw [integral_congr hcongr]
    have hr : -(s + 1) ≠ -1 := fun h ↦ hs (by linear_combination -h)
    rw [integral_cpow (Or.inr ⟨hr, h0⟩)]
    have hexp : -(s + 1) + 1 = -s := by ring
    rw [hexp, cpow_neg, cpow_neg]
    simp only [one_div]
    field_simp [hs]
    ring

private lemma norm_one_div_real_cpow_sub_add_one_le {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : 0 < s.re) :
    ‖1 / (y : ℂ) ^ s - 1 / ((y + 1 : ℝ) : ℂ) ^ s‖ ≤ ‖s‖ * (1 / y ^ (s.re + 1)) := by
  rw [one_div_real_cpow_sub_add_one hy s, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
  have hle : ‖∫ t : ℝ in y..(y + 1), (1 / (t : ℂ) ^ (s + 1))‖ ≤
      (1 / y ^ (s.re + 1)) * |(y + 1) - y| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le (by linarith)] at ht
    have ht_pos : 0 < t := hy.trans ht.1
    rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, add_re, one_re]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hy _)
      (Real.rpow_le_rpow hy.le ht.1.le (by linarith))
  refine hle.trans_eq ?_
  rw [show (y + 1) - y = 1 by ring, abs_one, mul_one]

private lemma summable_alternating_cpow_pair {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ ↦
      1 / ((2 * k : ℂ) + (x : ℂ)) ^ s - 1 / ((2 * k + 1 : ℂ) + (x : ℂ)) ^ s) := by
  let p : ℕ → ℂ := fun k ↦
    1 / ((2 * k : ℂ) + (x : ℂ)) ^ s - 1 / ((2 * k + 1 : ℂ) + (x : ℂ)) ^ s
  have hbd : ∀ k : ℕ, ‖p k‖ ≤ ‖s‖ * (1 / ((2 * k : ℝ) + x) ^ (s.re + 1)) := fun k ↦ by
    have hy : 0 < (2 * k : ℝ) + x := by positivity
    have hle := norm_one_div_real_cpow_sub_add_one_le hy hs
    rw [show ((((2 * k : ℝ) + x : ℝ) : ℂ)) = (2 * (k : ℂ) + (x : ℂ)) by push_cast; ring,
      show (((((2 * k : ℝ) + x + 1 : ℝ) : ℂ))) = (2 * (k : ℂ) + 1 + (x : ℂ)) by push_cast; ring]
      at hle
    exact hle
  have hsum_tail : Summable (fun k : ℕ ↦ ‖s‖ * (1 / (k + 1 : ℝ) ^ (s.re + 1))) := by
    have h := (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < s.re + 1)).comp_injective
      Nat.succ_injective
    exact (h.congr fun k ↦ by simp).mul_left ‖s‖
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ ‖s‖ * (1 / (k + 1 : ℝ) ^ (s.re + 1)))
    hsum_tail fun k ↦ (hbd (k + 1)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by linarith))

/-- Convergence of partial sums of the alternating $x$-shifted Dirichlet series for
$\mathrm{Re}(s) > 0$ and $0 < x$. -/
theorem tendsto_sum_alternating_cpow {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / ((n : ℂ) + (x : ℂ)) ^ s)
      atTop
      (𝓝 (∑' k : ℕ,
        (1 / ((2 * k : ℂ) + (x : ℂ)) ^ s - 1 / ((2 * k + 1 : ℂ) + (x : ℂ)) ^ s))) := by
  let a : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n / ((n : ℂ) + (x : ℂ)) ^ s
  let p : ℕ → ℂ := fun k ↦
    1 / ((2 * k : ℂ) + (x : ℂ)) ^ s - 1 / ((2 * k + 1 : ℂ) + (x : ℂ)) ^ s
  have hp_eq : ∀ k : ℕ, a (2 * k) + a (2 * k + 1) = p k := fun k ↦ by
    dsimp only [a, p]
    simp only [pow_add, pow_one, pow_mul, neg_one_sq, one_pow, mul_neg_one]
    push_cast; ring
  have h2K : ∀ K : ℕ, ∑ n ∈ Finset.range (2 * K), a n = ∑ k ∈ Finset.range K, p k := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
        add_assoc, hp_eq]
  have hN : ∀ N : ℕ, ∑ n ∈ Finset.range N, a n =
      (∑ k ∈ Finset.range (N / 2), p k) + if N % 2 = 0 then 0 else a (2 * (N / 2)) := fun N ↦ by
    have hdiv : N = 2 * (N / 2) + N % 2 := (Nat.div_add_mod N 2).symm
    rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
    · conv_lhs => rw [hdiv, hmod, add_zero, h2K]
      simp [hmod]
    · conv_lhs => rw [hdiv, hmod, Finset.sum_range_succ, h2K]
      simp [hmod]
  have ha0 : Tendsto a atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ n : ℕ, ‖a n‖ = ((n : ℝ) + x) ^ (-s.re) := fun n ↦ by
      have hnx : 0 < (n : ℝ) + x := by positivity
      dsimp only [a]
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow,
        show (n : ℂ) + (x : ℂ) = (((n : ℝ) + x : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hnx, Real.rpow_neg hnx.le, one_div]
    rw [show (fun n : ℕ ↦ ‖a n‖) = fun n : ℕ ↦ ((n : ℝ) + x) ^ (-s.re) from funext hnorm]
    exact (tendsto_rpow_neg_atTop hs).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [show (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / ((n : ℂ) + (x : ℂ)) ^ s) =
      fun N ↦ (∑ k ∈ Finset.range (N / 2), p k) +
        if N % 2 = 0 then 0 else a (2 * (N / 2)) from funext hN]
  rw [← add_zero (∑' k : ℕ, p k)]
  refine Tendsto.add
    ((summable_alternating_cpow_pair hs hx).hasSum.tendsto_sum_nat.comp
      (Nat.tendsto_div_const_atTop two_ne_zero)) ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdiv : Tendsto (fun N : ℕ ↦ 2 * (N / 2)) atTop atTop :=
    (tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k two_pos) tendsto_id).comp
      (Nat.tendsto_div_const_atTop two_ne_zero)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    ((tendsto_zero_iff_norm_tendsto_zero.mp ha0).comp hdiv)
  split_ifs with hmod
  · rw [norm_zero]; exact norm_nonneg _
  · exact le_rfl

/-- Abel limit of `qHurwitzZeta s (x : ℂ) q` as real $q \to 1^-$ for $\mathrm{Re}(s) > 0$ and
$0 < x$:
$$\lim_{q \to 1^-} \zeta(s, x : q) = 2 \sum_{k=0}^\infty \left(
  \frac{1}{(2k + x)^s} - \frac{1}{(2k + 1 + x)^s}\right).$$ -/
theorem tendsto_qHurwitzZeta_nhdsWithin_lt {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun q : ℝ ↦ qHurwitzZeta s (x : ℂ) (q : ℂ)) (𝓝[<] 1)
      (𝓝 (2 * ∑' k : ℕ,
        (1 / ((2 * k : ℂ) + (x : ℂ)) ^ s - 1 / ((2 * k + 1 : ℂ) + (x : ℂ)) ^ s))) := by
  have hlim := ((Complex.tendsto_tsum_powerSeries_nhdsWithin_lt
    (tendsto_sum_alternating_cpow hs hx)).comp tendsto_map).const_mul 2
  refine hlim.congr fun q ↦ ?_
  dsimp only [Function.comp_apply]
  rw [qHurwitzZeta_def]
  congr 1
  exact tsum_congr fun n ↦ by ring

/-- Specialization at $x = 1$: for $\mathrm{Re}(s) > 0$,
$\lim_{q \to 1^-} \zeta(s, 1 : q) = 2 \sum_{k=0}^\infty ((2k+1)^{-s} - (2k+2)^{-s})$. -/
theorem tendsto_qHurwitzZeta_one_nhdsWithin_lt {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun q : ℝ ↦ qHurwitzZeta s 1 (q : ℂ)) (𝓝[<] 1)
      (𝓝 (2 * ∑' k : ℕ, dirichletEtaPairTerm s k)) := by
  have h := tendsto_qHurwitzZeta_nhdsWithin_lt hs one_pos
  have heq : (fun k : ℕ ↦ 1 / ((2 * k : ℂ) + 1) ^ s -
      1 / ((2 * k + 1 : ℂ) + 1) ^ s) = dirichletEtaPairTerm s := by
    ext k; rw [dirichletEtaPairTerm_def]
    rw [show (2 * (k : ℂ) + 1 + 1) = (2 * (k : ℂ) + 2) by ring]
  rw [ofReal_one] at h
  rw [heq] at h
  exact h

/-- Specialization at $x = 1$ for $s \neq 1$ with $\mathrm{Re}(s) > 0$:
$\lim_{q \to 1^-} \zeta(s, 1 : q) = 2(1 - 2^{1-s})\zeta(s)$. -/
theorem tendsto_qHurwitzZeta_one_nhdsWithin_lt_of_ne_one {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    Tendsto (fun q : ℝ ↦ qHurwitzZeta s 1 (q : ℂ)) (𝓝[<] 1)
      (𝓝 (2 * (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s)) := by
  have h := tendsto_qHurwitzZeta_one_nhdsWithin_lt hs
  rw [tsum_dirichletEtaPairTerm_eq_one_sub_two_cpow_mul_riemannZeta hs hs1, ← mul_assoc] at h
  exact h

/-- Specialization at $s = 1$, $x = 1$: $\lim_{q \to 1^-} \zeta(1, 1 : q) = 2 \ln 2$. -/
theorem tendsto_qHurwitzZeta_one_one_nhdsWithin_lt :
    Tendsto (fun q : ℝ ↦ qHurwitzZeta 1 1 (q : ℂ)) (𝓝[<] 1) (𝓝 (2 * (Real.log 2 : ℂ))) := by
  have h := tendsto_qHurwitzZeta_one_nhdsWithin_lt (s := 1) (by simp)
  rwa [tsum_dirichletEtaPairTerm_one] at h

private lemma tsum_alternating_cpow_pair_eq_hurwitzZeta_of_one_lt_re {s : ℂ} (hs : 1 < s.re)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    2 * ∑' k : ℕ, (1 / ((2 * k : ℂ) + (x : ℂ)) ^ s -
        1 / ((2 * k + 1 : ℂ) + (x : ℂ)) ^ s) =
      (2 : ℂ) ^ (1 - s) *
        (HurwitzZeta.hurwitzZeta (x / 2 : ℝ) s - HurwitzZeta.hurwitzZeta ((x + 1) / 2 : ℝ) s) := by
  have h1 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := x / 2)
    ⟨by linarith, by linarith⟩ hs
  have h2 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := (x + 1) / 2)
    ⟨by linarith, by linarith⟩ hs
  have hdiff := (h1.sub h2).mul_left ((2 : ℂ) ^ (1 - s))
  have h2_pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  have hterm : ∀ k : ℕ, (2 : ℂ) ^ (1 - s) *
      (1 / ((k : ℂ) + ((x / 2 : ℝ) : ℂ)) ^ s -
        1 / ((k : ℂ) + (((x + 1) / 2 : ℝ) : ℂ)) ^ s) =
      2 * (1 / ((2 * k : ℂ) + (x : ℂ)) ^ s - 1 / ((2 * k + 1 : ℂ) + (x : ℂ)) ^ s) := fun k ↦ by
    have hmul_c1 : (2 : ℂ) ^ s * ((k : ℂ) + ((x / 2 : ℝ) : ℂ)) ^ s =
        ((2 * k : ℂ) + (x : ℂ)) ^ s := by
      have hk1 : 0 ≤ (k : ℝ) + x / 2 := by positivity
      have heq := (Complex.mul_cpow_ofReal_nonneg zero_le_two hk1 s).symm
      simpa only [ofReal_ofNat, ofReal_add, ofReal_natCast, ofReal_div, mul_add,
        ← mul_assoc] using heq.trans (by congr 1; push_cast; ring)
    have hmul_c2 : (2 : ℂ) ^ s * ((k : ℂ) + (((x + 1) / 2 : ℝ) : ℂ)) ^ s =
        ((2 * k + 1 : ℂ) + (x : ℂ)) ^ s := by
      have hk2 : 0 ≤ (k : ℝ) + (x + 1) / 2 := by positivity
      have heq := (Complex.mul_cpow_ofReal_nonneg zero_le_two hk2 s).symm
      simpa only [ofReal_ofNat, ofReal_add, ofReal_natCast, ofReal_div, ofReal_one] using
        heq.trans (by congr 1; push_cast; ring)
    have h2s : (2 : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (.inl two_ne_zero)
    rw [h2_pow, mul_assoc, mul_sub, show (2 : ℂ) ^ (-s) = ((2 : ℂ) ^ s)⁻¹ from Complex.cpow_neg _ _]
    rw [← hmul_c1, ← hmul_c2]
    have hc1 : (2 * (k : ℂ) + (x : ℂ)) ≠ 0 := by
      rw [show (2 * (k : ℂ) + (x : ℂ)) = (((2 * (k : ℝ) + x : ℝ) : ℂ)) by push_cast; rfl]
      exact ofReal_ne_zero.mpr (by positivity)
    have hc2 : (2 * (k : ℂ) + 1 + (x : ℂ)) ≠ 0 := by
      rw [show (2 * (k : ℂ) + 1 + (x : ℂ)) = (((2 * (k : ℝ) + 1 + x : ℝ) : ℂ)) by push_cast; rfl]
      exact ofReal_ne_zero.mpr (by positivity)
    have ha : (2 : ℂ) ^ s * ((k : ℂ) + ((x / 2 : ℝ) : ℂ)) ^ s ≠ 0 := by
      rw [hmul_c1]; exact cpow_ne_zero_iff.mpr (.inl hc1)
    have hb : (2 : ℂ) ^ s * ((k : ℂ) + (((x + 1) / 2 : ℝ) : ℂ)) ^ s ≠ 0 := by
      rw [hmul_c2]; exact cpow_ne_zero_iff.mpr (.inl hc2)
    field_simp [h2s, ha, hb]
  have hsum2 := (summable_alternating_cpow_pair (by linarith) hx0).hasSum.mul_left 2
  exact hsum2.unique (hdiff.congr_fun fun k ↦ by
    simpa only [one_div] using (hterm k).symm)

private lemma differentiableOn_tsum_alternating_cpow_pair {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∑' k : ℕ,
        (1 / ((2 * k : ℂ) + (x : ℂ)) ^ s - 1 / ((2 * k + 1 : ℂ) + (x : ℂ)) ^ s))
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  change 0 < s₀.re at hs₀
  let σ₀ : ℝ := s₀.re / 2
  have hσ₀ : 0 < σ₀ := half_pos hs₀
  let U : Set ℂ := {w : ℂ | σ₀ < w.re ∧ ‖w‖ < ‖s₀‖ + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hs₀U : s₀ ∈ U := ⟨half_lt_self hs₀, lt_add_one ‖s₀‖⟩
  let u : ℕ → ℝ := fun k ↦ match k with
    | 0 => (‖s₀‖ + 1) * max 1 (x ^ (-(‖s₀‖ + 2)))
    | m + 1 => (‖s₀‖ + 1) * (1 / ((m + 1 : ℝ)) ^ (σ₀ + 1))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have h := (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < σ₀ + 1)).comp_injective
      Nat.succ_injective
    exact (h.congr fun m ↦ by simp).mul_left (‖s₀‖ + 1)
  have hf : ∀ k : ℕ, Differentiable ℂ
      (fun w : ℂ ↦ 1 / ((2 * k : ℂ) + (x : ℂ)) ^ w -
        1 / ((2 * k + 1 : ℂ) + (x : ℂ)) ^ w) := fun k w ↦ by
    have h1 : (2 * (k : ℂ) + (x : ℂ)) ≠ 0 := by
      rw [show (2 * (k : ℂ) + (x : ℂ)) = (((2 * (k : ℝ) + x : ℝ) : ℂ)) by push_cast; rfl]
      exact ofReal_ne_zero.mpr (by positivity)
    have h2 : (2 * (k : ℂ) + 1 + (x : ℂ)) ≠ 0 := by
      rw [show (2 * (k : ℂ) + 1 + (x : ℂ)) = (((2 * (k : ℝ) + 1 + x : ℝ) : ℂ)) by push_cast; rfl]
      exact ofReal_ne_zero.mpr (by positivity)
    exact ((differentiableAt_const 1).div (differentiableAt_id.const_cpow (.inl h1))
      (cpow_ne_zero_iff.mpr (.inl h1))).sub
      ((differentiableAt_const 1).div (differentiableAt_id.const_cpow (.inl h2))
      (cpow_ne_zero_iff.mpr (.inl h2)))
  have hdiffU : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∑' k : ℕ,
        (1 / ((2 * k : ℂ) + (x : ℂ)) ^ w - 1 / ((2 * k + 1 : ℂ) + (x : ℂ)) ^ w)) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu
      (fun k ↦ (hf k).differentiableOn) hU_open fun k w hw ↦ ?_
    have hw_re : 0 < w.re := hσ₀.trans hw.1
    have hy : 0 < (2 * k : ℝ) + x := by positivity
    have hcast : ‖1 / ((2 * k : ℂ) + (x : ℂ)) ^ w - 1 / ((2 * k + 1 : ℂ) + (x : ℂ)) ^ w‖ ≤
        ‖w‖ * (1 / ((2 * k : ℝ) + x) ^ (w.re + 1)) := by
      have hle := norm_one_div_real_cpow_sub_add_one_le hy hw_re
      rw [show ((((2 * k : ℝ) + x : ℝ) : ℂ)) = (2 * (k : ℂ) + (x : ℂ)) by push_cast; ring,
        show (((((2 * k : ℝ) + x + 1 : ℝ) : ℂ))) = (2 * (k : ℂ) + 1 + (x : ℂ)) by push_cast; ring]
        at hle
      exact hle
    refine hcast.trans ?_
    cases k with
    | zero =>
      dsimp only [u]
      rw [Nat.cast_zero, mul_zero, zero_add]
      refine mul_le_mul hw.2.le ?_ (by positivity) (by positivity)
      rw [one_div, ← Real.rpow_neg hx.le]
      rcases le_or_gt x 1 with hx1 | hx1
      · have hre_le : w.re + 1 ≤ ‖s₀‖ + 2 := by
          have := (Complex.re_le_norm w).trans hw.2.le
          linarith
        exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)).trans (le_max_right _ _)
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by linarith)).trans (le_max_left _ _)
    | succ m =>
      dsimp only [u]
      refine mul_le_mul hw.2.le ?_ (by positivity) (by positivity)
      have hge1 : (1 : ℝ) ≤ (2 * ((m + 1 : ℕ) : ℝ)) + x := by
        have : (2 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * (m + 1))
        linarith
      have hstep1 : 1 / ((2 * ((m + 1 : ℕ) : ℝ)) + x) ^ (w.re + 1) ≤
          1 / ((2 * ((m + 1 : ℕ) : ℝ)) + x) ^ (σ₀ + 1) :=
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [hw.1]))
      refine hstep1.trans ?_
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by linarith))
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀U)).differentiableWithinAt

/-- Hurwitz zeta bridge for $0 < x \le 1$ and $\mathrm{Re}(s) > 0$:
$$\lim_{q \to 1^-} \zeta(s, x : q) =
  2^{1 - s} \bigl(\zeta(s, x / 2) - \zeta(s, (x + 1) / 2)\bigr).$$ -/
theorem tendsto_qHurwitzZeta_nhdsWithin_lt_eq_hurwitzZeta {s : ℂ} (hs : 0 < s.re)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Tendsto (fun q : ℝ ↦ qHurwitzZeta s (x : ℂ) (q : ℂ)) (𝓝[<] 1)
      (𝓝 ((2 : ℂ) ^ (1 - s) *
        (HurwitzZeta.hurwitzZeta (x / 2 : ℝ) s -
          HurwitzZeta.hurwitzZeta ((x + 1) / 2 : ℝ) s))) := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hL : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ 2 * ∑' k : ℕ,
        (1 / ((2 * k : ℂ) + (x : ℂ)) ^ z - 1 / ((2 * k + 1 : ℂ) + (x : ℂ)) ^ z))
      {z : ℂ | 0 < z.re} :=
    ((differentiableOn_tsum_alternating_cpow_pair hx0).const_mul 2).analyticOnNhd hopen
  have hR_diff : Differentiable ℂ (fun z : ℂ ↦ (2 : ℂ) ^ (1 - z) *
      (HurwitzZeta.hurwitzZeta (x / 2 : ℝ) z - HurwitzZeta.hurwitzZeta ((x + 1) / 2 : ℝ) z)) := by
    have hpow : Differentiable ℂ (fun z : ℂ ↦ (2 : ℂ) ^ (1 - z)) := fun z ↦
      ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (.inl two_ne_zero)
    exact hpow.mul (HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta _ _)
  have hR : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ (2 : ℂ) ^ (1 - z) *
        (HurwitzZeta.hurwitzZeta (x / 2 : ℝ) z - HurwitzZeta.hurwitzZeta ((x + 1) / 2 : ℝ) z))
      {z : ℂ | 0 < z.re} :=
    hR_diff.differentiableOn.analyticOnNhd hopen
  have heq : (fun z : ℂ ↦ 2 * ∑' k : ℕ,
      (1 / ((2 * k : ℂ) + (x : ℂ)) ^ z - 1 / ((2 * k + 1 : ℂ) + (x : ℂ)) ^ z)) =ᶠ[𝓝 (2 : ℂ)]
      fun z : ℂ ↦ (2 : ℂ) ^ (1 - z) *
        (HurwitzZeta.hurwitzZeta (x / 2 : ℝ) z - HurwitzZeta.hurwitzZeta ((x + 1) / 2 : ℝ) z) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    exact tsum_alternating_cpow_pair_eq_hurwitzZeta_of_one_lt_re hz hx0 hx1
  have hid := hL.eqOn_of_preconnected_of_eventuallyEq hR
    (convex_halfSpace_re_gt 0).isPreconnected (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) heq hs
  dsimp only at hid
  rw [← hid]
  exact tendsto_qHurwitzZeta_nhdsWithin_lt hs hx0

end LimitAndZetaBridges

/-! ### 5. Concrete non-vacuity and benchmark witnesses -/

section Witnesses

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma norm_four_sub_one_padic_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num

/-- Concrete `ℚ_[3]` benchmark witness for the repaired $p$-adic distribution relation at
$p = 3$, $d = 3$, $q = 4$, $n = 1$, $x = 0$. -/
theorem distribution_witness_padic_three :
    ‖(4 : ℚ_[3]) - 1‖ < 1 ∧
      (3 : ℚ_[3]) ^ 1 * ∑ a ∈ Finset.range 3, (-1 : ℚ_[3]) ^ a * (4 : ℚ_[3]) ^ a *
          (qGenocchiPoly ((4 : ℚ_[3]) ^ 3) 2).eval ((0 + (a : ℚ_[3])) / (3 : ℚ_[3])) =
        -16 / 25 ∧
      (qGenocchiPoly (4 : ℚ_[3]) 2).eval 0 = -16 / 25 := by
  refine ⟨norm_four_sub_one_padic_three, ?_, ?_⟩
  · have h := (eq_108_qGenocchiPoly_distribution (p := 3) (by decide)
      norm_four_sub_one_padic_three (by decide : Odd 3) 0 1).symm
    simp only [Nat.cast_ofNat] at h
    rw [h, qGenocchiPoly_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  · rw [qGenocchiPoly_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    norm_num

/-- Concrete rational benchmark witness for the polynomial multiplication theorem at $d = 3$,
$q = 2$, $n = 2$, $x = 1$. -/
theorem thm_10_witness_rat :
    (qGenocchiPoly (2 : ℚ) 2).eval ((3 : ℚ) * 1) = 28 / 9 ∧
      (3 : ℚ) ^ (2 - 1) * ∑ a ∈ Finset.range 3,
          (-1 : ℚ) ^ a * (2 : ℚ) ^ a * (qGenocchiPoly ((2 : ℚ) ^ 3) 2).eval (1 + (a : ℚ) / 3) =
        28 / 9 := by
  have h10 := thm_10_qGenocchiPoly (F := ℚ) (q := 2) (by decide : Odd 3) (by norm_num)
    (by norm_num) 1 2
  have hev : (qGenocchiPoly (2 : ℚ) 2).eval ((3 : ℚ) * 1) = 28 / 9 := by
    rw [qGenocchiPoly_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  exact ⟨hev, h10.symm.trans hev⟩

/-- Concrete complex benchmark witnesses for `qHurwitzZeta` at $q = 1 / 2$, $x = 1$, $s = 0, -1$. -/
theorem qHurwitzZeta_witness_complex :
    qHurwitzZeta 0 1 (1 / 2 : ℂ) = 4 / 3 ∧
      qHurwitzZeta (-1) 1 (1 / 2 : ℂ) = 8 / 9 ∧
      qHurwitzZeta (-1) 1 (1 / 2 : ℂ) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h0 : qHurwitzZeta 0 1 (1 / 2 : ℂ) = 4 / 3 := by
    rw [qHurwitzZeta_zero hq]; norm_num
  have h1 : qHurwitzZeta (-1) 1 (1 / 2 : ℂ) = 8 / 9 := by
    have hi := qHurwitzZeta_neg_natCast hq 1 1
    simp only [Nat.cast_one] at hi
    rw [hi, qGenocchiPoly_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  exact ⟨h0, h1, by rw [h1]; norm_num⟩

end Witnesses

end Papers.arxiv_1210_0847

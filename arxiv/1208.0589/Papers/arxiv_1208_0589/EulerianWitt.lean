module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Serkan Araci and Mehmet Acikgoz,
"Dirichlet's type of twisted Eulerian polynomials in connection with twisted Eulerian-L-function",
arXiv:1208.0589v1, https://arxiv.org/abs/1208.0589v1 (Maejo Int. J. Sci. Technol. 2015, 9(02),
246-254, DOI: 10.14456/mijst.2015.18). Original paper copyright (c) 2012 Serkan Araci and Mehmet
Acikgoz, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import PaperLib.NumberTheory.Padics.DegenerateExp
public import PaperLib.NumberTheory.Padics.FermionicDistribution
public import Papers.arxiv_1208_0589.Defs
public import Papers.arxiv_1208_0589.ProfiniteIntegral

import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Classical and Twisted Eulerian Witt Identities and Multiplication Theorems

This module develops the classical Foata--Eulerian polynomials $\mathcal{A}_n(X)$, Kim's $p$-adic
Witt formula on $\mathbb{Z}_p$, and the $p$-adic Witt, generating, limit, and residue-distribution
identities for Dirichlet-type twisted Eulerian polynomials $\mathcal{A}_{n,\chi,\zeta}(x)$ on
$X_d = \varprojlim_n \mathbb{Z} / d p^n \mathbb{Z}$, culminating in the exact specialization at
$q = 1$ in terms of twisted Euler polynomials $E_{n,\zeta^d}(X)$ over both $p$-adic and general
characteristic-zero fields.

## Main declarations

* `Polynomial.foataEulerianPoly`, `Polynomial.foataEulerianPoly_umbral`,
  `Polynomial.foataEulerianPoly_eval_umbral`, `Polynomial.mk_eval_foataEulerianPoly_div_factorial`,
  `Polynomial.not_printed_foataEulerianPoly_egf`,
  `PadicInt.fermionicQIntegral_pow_eq_foataEulerianPoly`.
* `PadicInt.twistedCharMomentMap`, `PadicInt.mul_sq_fermionicProfQIntegral_twistedCharExp`,
  `PadicInt.mul_sq_fermionicProfQIntegral_twistedCharMomentMap`,
  `PadicInt.fermionicProfQIntegral_twistedCharMomentMap`,
  `PadicInt.fermionicProfQIntegral_dirichletCharMomentMap`,
  `PadicInt.not_fermionicProfQIntegral_dirichletCharMomentMap_printed`,
  `PadicInt.tendsto_sum_mul_pow_prime_twistedEulerian`,
  `PadicInt.not_fermionicProfQIntegral_twistedCharMomentMap_printed`.
* `PadicInt.fermionicProfQIntegral_twistedCharMomentMap_eq_sum`,
  `PadicInt.twistedEulerian_mul_distribution`,
  `PadicInt.not_twistedEulerian_mul_distribution_printed`,
  `PadicInt.twistedEulerian_neg_one_eq_sum_fermionicIntegral`,
  `PadicInt.fermionicIntegral_padicQPow_mul_add_pow`,
  `PadicInt.fermionicIntegral_padicQPow_mul_pow`,
  `PadicInt.twistedEulerian_neg_one_eq_sum_twistedEulerPoly_of_mem_primePowRoots`,
  `DirichletCharacter.twistedEulerian_neg_one_eq_sum_twistedEulerPoly`.

## Source correspondence

Serkan Araci and Mehmet Acikgoz (`arXiv:1208.0589v1`): Section 1 lines 71--88
(Equations (1)--(2)), lines 307--310 (Equation (8)), and
lines 323--326 (`PadicInt.fermionicProfQIntegral_dirichletCharMomentMap`,
`PadicInt.not_fermionicProfQIntegral_dirichletCharMomentMap_printed`), and Section 2
lines 366--609 (Equation (11), Theorem 2.2 / Equation (12), Corollary 2.5,
Theorem 2.6 / Equation (15), Equation (16), Equation (17), Corollary 2.7).
-/

public section
open Filter Topology
open scoped Polynomial PowerSeries

namespace Papers.arxiv_1208_0589

/-! ### 1. Classical Foata--Eulerian polynomials $\mathcal{A}_n(X)$, umbral recurrence, and EGF -/

namespace Polynomial

open _root_.Polynomial

section FoataSemiring
/-- The $n$-th Foata--Eulerian polynomial $\mathcal{A}_n(X) = \sum_{k=0}^n E(n, k) X^k \in R[X]$,
equal to $1$ at $n = 0$ and to `Polynomial.hirzebruchEulerianPoly R n` for $n \ge 1$. -/
noncomputable def foataEulerianPoly (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), C (n.eulerianNumber k : R) * X ^ k
/-- Definitional sum expansion of `Polynomial.foataEulerianPoly`. -/
theorem foataEulerianPoly_def (R : Type*) [Semiring R] (n : ℕ) :
    foataEulerianPoly R n = ∑ k ∈ Finset.range (n + 1), C (n.eulerianNumber k : R) * X ^ k := by
  rfl
@[simp, grind =] theorem foataEulerianPoly_zero (R : Type*) [Semiring R] :
    foataEulerianPoly R 0 = 1 := by
  rw [foataEulerianPoly_def, Finset.sum_range_one, Nat.eulerianNumber_zero_right, Nat.cast_one,
    map_one, pow_zero, mul_one]
/-- For $n \ge 1$, `foataEulerianPoly R n` coincides with `hirzebruchEulerianPoly R n`. -/
theorem foataEulerianPoly_of_pos {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    foataEulerianPoly R n = hirzebruchEulerianPoly R n := by
  rw [foataEulerianPoly_def, Finset.sum_range_succ, Nat.eulerianNumber_eq_zero_of_le hn le_rfl,
    Nat.cast_zero, map_zero, zero_mul, add_zero, hirzebruchEulerianPoly_def]
@[simp] theorem map_foataEulerianPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (n : ℕ) : (foataEulerianPoly R n).map f = foataEulerianPoly S n := by
  simp [foataEulerianPoly_def, Polynomial.map_sum]
@[simp, grind =] theorem eval_zero_foataEulerianPoly (R : Type*) [Semiring R] (n : ℕ) :
    (foataEulerianPoly R n).eval 0 = 1 := by
  rcases n with _ | n
  · simp
  · rw [foataEulerianPoly_of_pos (Nat.succ_pos n),
      eval_zero_hirzebruchEulerianPoly R (Nat.succ_pos n)]
end FoataSemiring

section FoataUmbralAndEGF
private def shiftPowSeries (k : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun r : ℕ ↦ ((r + 1 : ℕ) : ℤ) ^ k
private lemma one_sub_X_pow_mul_shiftPowSeries (k : ℕ) :
    (1 - PowerSeries.X) ^ (k + 1) * shiftPowSeries k = (foataEulerianPoly ℤ k : ℤ⟦X⟧) := by
  rcases k with _ | k
  · ext (_ | r) <;> simp [shiftPowSeries, sub_mul, PowerSeries.coeff_succ_X_mul]
  · have hX : PowerSeries.X * shiftPowSeries (k + 1) =
        PowerSeries.mk fun r : ℕ ↦ (r : ℤ) ^ (k + 1) := by
      ext (_ | r) <;> simp [shiftPowSeries, PowerSeries.coeff_succ_X_mul]
    have hmul : PowerSeries.X * ((1 - PowerSeries.X) ^ (k + 2) * shiftPowSeries (k + 1)) =
        PowerSeries.X * (foataEulerianPoly ℤ (k + 1) : ℤ⟦X⟧) := by
      rw [← mul_assoc, mul_comm PowerSeries.X, mul_assoc, hX,
        PowerSeries.one_sub_X_pow_mul_sum_pow ℤ (Nat.succ_pos k),
        foataEulerianPoly_of_pos (Nat.succ_pos k)]
    ext r; simpa only [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (r + 1)) hmul

private lemma foataEulerianPoly_umbral_int (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), C (n.choose k : ℤ) * foataEulerianPoly ℤ k * (X - 1) ^ (n - k)) -
        X * foataEulerianPoly ℤ n = if n = 0 then 1 - X else 0 := by
  rw [← Polynomial.coe_inj]
  have hmk : PowerSeries.mk (fun r : ℕ ↦ (r : ℤ) ^ n) = ∑ k ∈ Finset.range (n + 1),
      PowerSeries.C ((n.choose k : ℤ) * (-1 : ℤ) ^ (n - k)) * shiftPowSeries k := by
    ext r; simp only [shiftPowSeries, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_C_mul]
    calc (r : ℤ) ^ n = (((r + 1 : ℕ) : ℤ) + (-1 : ℤ)) ^ n := by push_cast; ring
      _ = ∑ k ∈ Finset.range (n + 1),
            ((n.choose k : ℤ) * (-1 : ℤ) ^ (n - k)) * ((r + 1 : ℕ) : ℤ) ^ k := by
          rw [add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum : (1 - PowerSeries.X) ^ (n + 1) * PowerSeries.mk (fun r : ℕ ↦ (r : ℤ) ^ n) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℤ) : ℤ⟦X⟧) * (foataEulerianPoly ℤ k : ℤ⟦X⟧) *
          (PowerSeries.X - 1) ^ (n - k) := by
    rw [hmk, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
    have hpow : (1 - PowerSeries.X : ℤ⟦X⟧) ^ (n + 1) =
        (1 - PowerSeries.X) ^ (n - k) * (1 - PowerSeries.X) ^ (k + 1) := by
      rw [← pow_add, show n - k + (k + 1) = n + 1 by omega]
    have hsign : PowerSeries.C ((-1 : ℤ) ^ (n - k)) * (1 - PowerSeries.X : ℤ⟦X⟧) ^ (n - k) =
        (PowerSeries.X - 1) ^ (n - k) := by
      rw [map_pow, map_neg, map_one, ← mul_pow]; congr 1; ring
    rw [hpow, map_mul, show (PowerSeries.C (n.choose k : ℤ) : ℤ⟦X⟧) = (n.choose k : ℤ⟦X⟧) by simp]
    calc ((1 - PowerSeries.X) ^ (n - k) * (1 - PowerSeries.X) ^ (k + 1)) *
          ((n.choose k : ℤ⟦X⟧) * PowerSeries.C ((-1 : ℤ) ^ (n - k)) * shiftPowSeries k)
        = (n.choose k : ℤ⟦X⟧) * ((1 - PowerSeries.X) ^ (k + 1) * shiftPowSeries k) *
            (PowerSeries.C ((-1 : ℤ) ^ (n - k)) * (1 - PowerSeries.X) ^ (n - k)) := by ring
      _ = (n.choose k : ℤ⟦X⟧) * (foataEulerianPoly ℤ k : ℤ⟦X⟧) * (PowerSeries.X - 1) ^ (n - k) := by
          rw [one_sub_X_pow_mul_shiftPowSeries, hsign]
  have hcoe : (((∑ k ∈ Finset.range (n + 1),
        C (n.choose k : ℤ) * foataEulerianPoly ℤ k * (X - 1) ^ (n - k)) -
          X * foataEulerianPoly ℤ n : ℤ[X]) : ℤ⟦X⟧) =
      (1 - PowerSeries.X) ^ (n + 1) * PowerSeries.mk (fun r : ℕ ↦ (r : ℤ) ^ n) -
        PowerSeries.X * (foataEulerianPoly ℤ n : ℤ⟦X⟧) := by
    rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_X, hsum]; congr 1
    have hcs : ∀ s : Finset ℕ, (((∑ k ∈ s,
          C (n.choose k : ℤ) * foataEulerianPoly ℤ k * (X - 1) ^ (n - k) : ℤ[X]) : ℤ⟦X⟧)) =
        ∑ k ∈ s, ((n.choose k : ℤ) : ℤ⟦X⟧) * (foataEulerianPoly ℤ k : ℤ⟦X⟧) *
          (PowerSeries.X - 1) ^ (n - k) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons k s hk ih =>
        rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coe_add, Polynomial.coe_mul,
          Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_X,
          Polynomial.coe_one, Polynomial.coe_C, ih]; simp
    exact hcs _
  rw [hcoe]; rcases n with _ | n
  · simp only [↓reduceIte, zero_add, pow_one, foataEulerianPoly_zero, Polynomial.coe_one, mul_one,
      Polynomial.coe_sub, Polynomial.coe_X]
    have h1 := one_sub_X_pow_mul_shiftPowSeries 0
    simp only [zero_add, pow_one, foataEulerianPoly_zero, Polynomial.coe_one, shiftPowSeries,
      pow_zero] at h1 ⊢; rw [h1]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Polynomial.coe_zero]
    have h1 := PowerSeries.one_sub_X_pow_mul_sum_pow ℤ (Nat.succ_pos n)
    rw [← foataEulerianPoly_of_pos (Nat.succ_pos n)] at h1; rw [h1, sub_self]

/-- Umbral recurrence for `Polynomial.foataEulerianPoly` over any commutative ring $R$. -/
theorem foataEulerianPoly_umbral (R : Type*) [CommRing R] (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), C (n.choose k : R) * foataEulerianPoly R k * (X - 1) ^ (n - k)) -
        X * foataEulerianPoly R n = if n = 0 then 1 - X else 0 := by
  have h := congrArg (Polynomial.map (Int.castRingHom R)) (foataEulerianPoly_umbral_int n)
  simpa only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_natCast, Polynomial.C_eq_natCast, Polynomial.map_X,
    Polynomial.map_one, map_foataEulerianPoly, eq_intCast, Int.cast_natCast,
    apply_ite (Polynomial.map (Int.castRingHom R)), Polynomial.map_zero] using h

/-- Pointwise evaluation form of `Polynomial.foataEulerianPoly_umbral` at $t \in R$. -/
theorem foataEulerianPoly_eval_umbral {R : Type*} [CommRing R] (t : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (foataEulerianPoly R k).eval t * (t - 1) ^ (n - k)) -
        t * (foataEulerianPoly R n).eval t = if n = 0 then 1 - t else 0 := by
  have h := congrArg (Polynomial.eval t) (foataEulerianPoly_umbral R n)
  simpa only [eval_sub, eval_finsetSum, eval_mul, eval_pow, eval_C, eval_X, eval_one,
    apply_ite (Polynomial.eval t), eval_zero] using h

/-- Cleared exponential generating series identity for `Polynomial.foataEulerianPoly`:
$\bigl(\sum_{n \ge 0} \frac{\mathcal{A}_n(x)}{n!} X^n\bigr) (\exp((x - 1) X) - x) = 1 - x$. -/
theorem mk_eval_foataEulerianPoly_div_factorial_mul {K : Type*} [Field K] [CharZero K] (x : K) :
    PowerSeries.mk (fun n ↦ (foataEulerianPoly K n).eval x / (n.factorial : K)) *
        (PowerSeries.rescale (x - 1) (PowerSeries.exp K) - PowerSeries.C x) =
      PowerSeries.C (1 - x) := by
  ext n; have hfn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  refine mul_left_cancel₀ hfn ?_
  rw [mul_sub, map_sub, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i
        (PowerSeries.mk fun m ↦ (foataEulerianPoly K m).eval x / (m.factorial : K)) *
          PowerSeries.coeff j (PowerSeries.rescale (x - 1) (PowerSeries.exp K))),
    mul_sub, Finset.mul_sum, mul_comm _ (PowerSeries.C x), PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk, mul_left_comm (n.factorial : K) x, mul_div_cancel₀ _ hfn,
    PowerSeries.coeff_C]
  have hsum : (∑ k ∈ Finset.range (n + 1), (n.factorial : K) *
        (PowerSeries.coeff k
          (PowerSeries.mk fun m ↦ (foataEulerianPoly K m).eval x / (m.factorial : K)) *
          PowerSeries.coeff (n - k) (PowerSeries.rescale (x - 1) (PowerSeries.exp K)))) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (foataEulerianPoly K k).eval x * (x - 1) ^ (n - k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hfac : (n.factorial : K) =
        (n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.mp hk)).symm
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, hfac]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))]
  rw [hsum, foataEulerianPoly_eval_umbral x n]; rcases n with _ | n <;> simp

/-- Exponential generating series of `Polynomial.foataEulerianPoly` when $x \ne 1$:
$\sum_{n \ge 0} \frac{\mathcal{A}_n(x)}{n!} X^n = (1 - x) (\exp((x - 1) X) - x)^{-1}$. -/
theorem mk_eval_foataEulerianPoly_div_factorial {K : Type*} [Field K] [CharZero K] {x : K}
    (hx : x ≠ 1) :
    PowerSeries.mk (fun n ↦ (foataEulerianPoly K n).eval x / (n.factorial : K)) =
      PowerSeries.C (1 - x) * (PowerSeries.rescale (x - 1) (PowerSeries.exp K) - PowerSeries.C x)⁻¹
      := by
  have hconst : PowerSeries.constantCoeff
      (PowerSeries.rescale (x - 1) (PowerSeries.exp K) - PowerSeries.C x) ≠ 0 := by
    rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp,
      PowerSeries.constantCoeff_C]
    exact sub_ne_zero.mpr hx.symm
  exact (PowerSeries.eq_mul_inv_iff_mul_eq hconst).mpr
    (mk_eval_foataEulerianPoly_div_factorial_mul x)

/-- Counterexample at $x = 0 \in \mathbb{Q}$ showing that the denominator $\exp((1 - x) X) - x$
yields $X^1$-coefficient $-1 \ne 1 = \mathcal{A}_1(0)$ and violates the $n = 1$ umbral relation. -/
theorem not_printed_foataEulerianPoly_egf :
    let x : ℚ := 0
    let g : ℚ⟦X⟧ := PowerSeries.C (1 - x) *
      (PowerSeries.rescale (1 - x) (PowerSeries.exp ℚ) - PowerSeries.C x)⁻¹
    PowerSeries.coeff 1 g = -1 ∧ (foataEulerianPoly ℚ 1).eval x = 1 ∧
      PowerSeries.coeff 1 g ≠ (foataEulerianPoly ℚ 1).eval x / (Nat.factorial 1 : ℚ) ∧
      ((1 : ℚ) * (foataEulerianPoly ℚ 0).eval x * (x - 1) ^ 1 +
          (1 : ℚ) * PowerSeries.coeff 1 g * (x - 1) ^ 0) - x * PowerSeries.coeff 1 g = -2 := by
  intro x g
  have hg : g = PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) := by
    have hsimp : g = (PowerSeries.exp ℚ)⁻¹ := by simp [g, x, PowerSeries.rescale_one]
    have hexp := PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) (-1) 1
    simp only [neg_add_cancel, PowerSeries.rescale_zero, RingHom.coe_comp, Function.comp_apply,
      PowerSeries.constantCoeff_exp, map_one, PowerSeries.rescale_one, RingHom.id_apply] at hexp
    rw [hsimp]; exact ((PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr hexp).symm
  have hc1 : PowerSeries.coeff 1 g = -1 := by
    rw [hg, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]; norm_num
  have hev : (foataEulerianPoly ℚ 1).eval x = 1 := eval_zero_foataEulerianPoly ℚ 1
  refine ⟨hc1, hev, by rw [hc1, hev]; norm_num, ?_⟩
  rw [hc1, eval_zero_foataEulerianPoly]; norm_num [x]
end FoataUmbralAndEGF

end Polynomial

/-! ### 2. Kim's Witt formula on $\mathbb{Z}_p$ and twisted Witt formulas on $X_d$ -/

namespace PadicInt

open _root_.PadicInt

section ClassicalPadicWitt
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Kim's $p$-adic Witt formula on $\mathbb{Z}_p$: for odd $p \ne 2$ and $\lVert q - 1 \rVert < 1$,
$I_{-q^{-1}}(x^n) = \frac{(-1)^n}{(1 + q)^n} \mathcal{A}_n(-q)$. -/
theorem fermionicQIntegral_pow_eq_foataEulerianPoly (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (n : ℕ) :
    fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq)
        ⟨fun x : ℤ_[p] ↦ (algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n,
          ((continuous_algebraMap ℚ_[p] K).comp isEmbedding_coe_ringHom.continuous).pow n⟩ =
      (-1 : K) ^ n / (1 + q) ^ n * (Polynomial.foataEulerianPoly K n).eval (-q) := by
  let P : ℕ → C(ℤ_[p], K) := fun k ↦
    ⟨fun x : ℤ_[p] ↦ (algebraMap ℚ_[p] K (x : ℚ_[p])) ^ k,
      ((continuous_algebraMap ℚ_[p] K).comp isEmbedding_coe_ringHom.continuous).pow k⟩
  let I : C(ℤ_[p], K) →L[K] K := fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq)
  have h1q : 1 + q ≠ 0 := by simpa only [zpow_one] using one_add_zpow_ne_zero hp2 hq 1
  have hM : ∀ m : ℕ, (-(1 + q)) ^ m * I (P m) = (Polynomial.foataEulerianPoly K m).eval (-q) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | m
      · have hP0 : P 0 = ContinuousMap.const ℤ_[p] 1 := by ext; simp [P]
        rw [pow_zero, one_mul, hP0, fermionicQIntegral_const, Polynomial.foataEulerianPoly_zero,
          Polynomial.eval_one]
      · set N := m + 1
        have hcomp : (P N).comp ⟨fun x : ℤ_[p] ↦ x + 1, by fun_prop⟩ =
            ∑ k ∈ Finset.range (N + 1), (N.choose k : K) • P k := by
          ext x
          rw [ContinuousMap.comp_apply, ContinuousMap.coe_sum, Finset.sum_apply]
          change (algebraMap ℚ_[p] K ((x + 1 : ℤ_[p]) : ℚ_[p])) ^ N =
            ∑ k ∈ Finset.range (N + 1), (N.choose k : K) * (algebraMap ℚ_[p] K (x : ℚ_[p])) ^ k
          rw [PadicInt.coe_add, PadicInt.coe_one, map_add, map_one, add_pow]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm]
        have hsh := fermionicQIntegral_inv_shift_qInt_two hp2 hq (P N)
        change I ((P N).comp ⟨fun x ↦ x + 1, by fun_prop⟩) + q • I (P N) =
          QAnalogue.qInt q 2 • P N 0 at hsh
        have hP0 : P N 0 = 0 := by
          change (algebraMap ℚ_[p] K ((0 : ℤ_[p]) : ℚ_[p])) ^ (m + 1) = 0
          rw [PadicInt.coe_zero, map_zero, zero_pow (Nat.succ_ne_zero m)]
        rw [hcomp, map_sum, hP0, smul_zero, smul_eq_mul] at hsh
        have hmul := congrArg ((-(1 + q)) ^ N * ·) hsh
        rw [mul_zero, mul_add, Finset.mul_sum, mul_left_comm _ q] at hmul
        have hsum : ∑ k ∈ Finset.range (N + 1), (-(1 + q)) ^ N * I ((N.choose k : K) • P k) =
            ∑ k ∈ Finset.range (N + 1),
              (N.choose k : K) * ((-(1 + q)) ^ k * I (P k)) * (-q - 1) ^ (N - k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hle : k ≤ N := Finset.mem_range_succ_iff.mp hk
          rw [map_smul, smul_eq_mul, show (-(1 + q)) ^ N = (-(1 + q)) ^ k * (-q - 1) ^ (N - k) by
            rw [show -q - 1 = -(1 + q) by ring, ← pow_add, Nat.add_sub_cancel' hle]]; ring
        rw [hsum, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
          pow_zero, mul_one] at hmul
        have humb := Polynomial.foataEulerianPoly_eval_umbral (-q) N
        rw [ite_eq_right (Nat.succ_ne_zero m), Finset.sum_range_succ, Nat.choose_self,
          Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at humb
        have hpref : (∑ k ∈ Finset.range N,
              (N.choose k : K) * ((-(1 + q)) ^ k * I (P k)) * (-q - 1) ^ (N - k)) =
            ∑ k ∈ Finset.range N, (N.choose k : K) *
              (Polynomial.foataEulerianPoly K k).eval (-q) * (-q - 1) ^ (N - k) :=
          Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]
        rw [hpref] at hmul; exact mul_left_cancel₀ h1q (by linear_combination hmul - humb)
  change I (P n) = _
  rw [← hM n, neg_eq_neg_one_mul (1 + q), mul_pow]; field_simp [pow_ne_zero n h1q]
  rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, mul_one]
end ClassicalPadicWitt

section TwistedProfWitt
private lemma profiniteModD_add_self {p d : ℕ} (x : ProfiniteLevel p d) :
    profiniteModD p d (x + (d : ProfiniteLevel p d)) = profiniteModD p d x := by
  rw [map_add, map_natCast, ZMod.natCast_self, add_zero]

private lemma factorial_mul_coeff_rescale_exp' {L : Type*} [Field L] [CharZero L] (c : L)
    (k : ℕ) : (k.factorial : L) * PowerSeries.coeff k (PowerSeries.rescale c (PowerSeries.exp L)) =
      c ^ k := by
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one,
    Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

private lemma twistedEulerian_recurrence {L : Type*} [Field L] [CharZero L] {d : ℕ} {q ζ : L}
    (χ : DirichletCharacter L d) (hden : ζ ^ d + q ^ d ≠ 0) (n : ℕ) :
    (ζ ^ d + q ^ d) * DirichletCharacter.twistedEulerian χ n ζ (-q) +
        ζ ^ d * ∑ k ∈ Finset.range n,
          (n.choose k : L) * DirichletCharacter.twistedEulerian χ k ζ (-q) *
            (-(d : L) * (1 + q)) ^ (n - k) =
      QAnalogue.qInt q 2 * ∑ l ∈ Finset.range d,
        (-1 : L) ^ l * q ^ (d - l + 1) * ζ ^ l * χ l * (-(l : L) * (1 + q)) ^ n := by
  have hc := congrArg (fun g ↦ (n.factorial : L) * PowerSeries.coeff n g)
    (DirichletCharacter.twistedEulerianGenSeries_mul_denom χ hden)
  rw [mul_add, map_add, mul_add (n.factorial : L), mul_comm _ (PowerSeries.C (q ^ d)),
    PowerSeries.coeff_C_mul,
    ← mul_assoc (DirichletCharacter.twistedEulerianGenSeries q ζ χ) (PowerSeries.C (ζ ^ d)),
    mul_comm (DirichletCharacter.twistedEulerianGenSeries q ζ χ) (PowerSeries.C (ζ ^ d)),
    mul_assoc, PowerSeries.coeff_C_mul, mul_left_comm (n.factorial : L) (ζ ^ d),
    mul_left_comm (n.factorial : L) (q ^ d),
    ← DirichletCharacter.twistedEulerian_neg_eq_factorial_mul_coeff, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum] at hc
  have hlhs : (∑ k ∈ Finset.range (n + 1), (n.factorial : L) *
        (PowerSeries.coeff k (DirichletCharacter.twistedEulerianGenSeries q ζ χ) *
          PowerSeries.coeff (n - k) (PowerSeries.rescale (-(d : L) * (1 + q)) (PowerSeries.exp L))))
      = ∑ k ∈ Finset.range (n + 1),
        (n.choose k : L) * DirichletCharacter.twistedEulerian χ k ζ (-q) *
          (-(d : L) * (1 + q)) ^ (n - k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hfac : (n.factorial : L) =
        (n.choose k : L) * (k.factorial : L) * ((n - k).factorial : L) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.mp hk)).symm
    rw [hfac, show (n.choose k : L) * (k.factorial : L) * ((n - k).factorial : L) * _ =
      (n.choose k : L) * ((k.factorial : L) * PowerSeries.coeff k _) *
        (((n - k).factorial : L) * PowerSeries.coeff (n - k) _) by ring,
      ← DirichletCharacter.twistedEulerian_neg_eq_factorial_mul_coeff,
      factorial_mul_coeff_rescale_exp']
  have hrhs : (n.factorial : L) * PowerSeries.coeff n (PowerSeries.C (QAnalogue.qInt q 2) *
        ∑ l ∈ Finset.range d, PowerSeries.C ((-1 : L) ^ l * q ^ (d - l + 1) * ζ ^ l * χ l) *
          PowerSeries.rescale (-(l : L) * (1 + q)) (PowerSeries.exp L)) =
      QAnalogue.qInt q 2 * ∑ l ∈ Finset.range d,
        (-1 : L) ^ l * q ^ (d - l + 1) * ζ ^ l * χ l * (-(l : L) * (1 + q)) ^ n := by
    rw [PowerSeries.coeff_C_mul, map_sum, mul_left_comm (n.factorial : L), Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ by
      rw [PowerSeries.coeff_C_mul, mul_left_comm (n.factorial : L),
        factorial_mul_coeff_rescale_exp'])
  rw [hlhs, hrhs, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    pow_zero, mul_one] at hc
  linear_combination hc

variable {p d : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Continuous twisted character-moment integrand $x \mapsto \zeta^{\sigma(x)} \chi(x) \sigma(x)^n$
on `ProfiniteLevel p d`. -/
noncomputable def twistedCharMomentMap (χ : DirichletCharacter K d) {ζ : K}
    (hζ : ζ ∈ primePowRoots p K) (n : ℕ) : C(ProfiniteLevel p d, K) :=
  ⟨fun x ↦ padicQPow p ζ (norm_sub_one_lt_one_of_mem_primePowRoots hζ) (profiniteSigma p d x) *
      χ (profiniteModD p d x) * (algebraMap ℚ_[p] K (profiniteSigma p d x : ℚ_[p])) ^ n,
    (((padicQPow p ζ _).continuous.comp (continuous_profiniteSigma p d)).mul
      ((continuous_of_discreteTopology (f := χ)).comp (continuous_profiniteModD p d))).mul
      (((continuous_algebraMap ℚ_[p] K).comp
        (isEmbedding_coe_ringHom.continuous.comp (continuous_profiniteSigma p d))).pow n)⟩
@[simp, grind =] theorem twistedCharMomentMap_apply (χ : DirichletCharacter K d) {ζ : K}
    (hζ : ζ ∈ primePowRoots p K) (n : ℕ) (x : ProfiniteLevel p d) :
    twistedCharMomentMap χ hζ n x =
      padicQPow p ζ (norm_sub_one_lt_one_of_mem_primePowRoots hζ) (profiniteSigma p d x) *
        χ (profiniteModD p d x) * (algebraMap ℚ_[p] K (profiniteSigma p d x : ℚ_[p])) ^ n := by
  rfl
/-- Evaluation of `twistedCharMomentMap` at a natural number `k : ProfiniteLevel p d`. -/
@[grind =] theorem twistedCharMomentMap_natCast (χ : DirichletCharacter K d) {ζ : K}
    (hζ : ζ ∈ primePowRoots p K) (n k : ℕ) :
    twistedCharMomentMap χ hζ n (k : ProfiniteLevel p d) = ζ ^ k * χ k * (k : K) ^ n := by simp

private lemma padicQPow_profiniteSigma_add_natCast {ζ : K} (hζ : ζ ∈ primePowRoots p K)
    (x : ProfiniteLevel p d) (m : ℕ) :
    padicQPow p ζ (norm_sub_one_lt_one_of_mem_primePowRoots hζ)
        (profiniteSigma p d (x + (m : ProfiniteLevel p d))) =
      ζ ^ m * padicQPow p ζ (norm_sub_one_lt_one_of_mem_primePowRoots hζ)
        (profiniteSigma p d x) := by
  rw [map_add, map_natCast, padicQPow_add, padicQPow_natCast, mul_comm]

/-- Continuous twisted exponential integrand $x \mapsto \zeta^{\sigma(x)} \chi(x)
\exp(-\sigma(x)(1 + q)t)$ on `ProfiniteLevel p d` for $\lVert t \rVert < r_p$. -/
noncomputable def twistedCharExpMap (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (χ : DirichletCharacter K d) {ζ : K} (hζ : ζ ∈ primePowRoots p K) {t : K}
    (ht : ‖t‖ < Padic.expRadius p) : C(ProfiniteLevel p d, K) :=
  have h1q : ‖1 + q‖ = 1 := by simpa only [zpow_one] using norm_one_add_zpow_eq_one hp2 hq 1
  have hrad : max 1 (max ‖(0 : K)‖ ‖(0 : K)‖) * ‖-(1 + q) * t‖ < Padic.expRadius p := by
    rw [norm_zero, max_self, max_eq_left zero_le_one, one_mul, norm_mul, norm_neg, h1q, one_mul]
    exact ht
  have hcexp : Continuous (fun y : ℤ_[p] ↦
      Padic.exp (-(algebraMap ℚ_[p] K (y : ℚ_[p])) * (1 + q) * t)) := by
    simpa only [zero_add, Padic.degenerateExp_zero_left,
      show ∀ y : ℤ_[p], algebraMap ℚ_[p] K (y : ℚ_[p]) * (-(1 + q) * t) =
        -(algebraMap ℚ_[p] K (y : ℚ_[p])) * (1 + q) * t by intro _; ring] using
      Padic.continuous_degenerateExp_add (p := p) hrad
  ⟨fun x ↦ padicQPow p ζ (norm_sub_one_lt_one_of_mem_primePowRoots hζ) (profiniteSigma p d x) *
      χ (profiniteModD p d x) *
      Padic.exp (-(algebraMap ℚ_[p] K (profiniteSigma p d x : ℚ_[p])) * (1 + q) * t),
    (((padicQPow p ζ _).continuous.comp (continuous_profiniteSigma p d)).mul
      ((continuous_of_discreteTopology (f := χ)).comp (continuous_profiniteModD p d))).mul
      (hcexp.comp (continuous_profiniteSigma p d))⟩
@[simp, grind =] theorem twistedCharExpMap_apply (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (χ : DirichletCharacter K d) {ζ : K} (hζ : ζ ∈ primePowRoots p K) {t : K}
    (ht : ‖t‖ < Padic.expRadius p) (x : ProfiniteLevel p d) :
    twistedCharExpMap hp2 hq χ hζ ht x =
      padicQPow p ζ (norm_sub_one_lt_one_of_mem_primePowRoots hζ) (profiniteSigma p d x) *
        χ (profiniteModD p d x) *
        Padic.exp (-(algebraMap ℚ_[p] K (profiniteSigma p d x : ℚ_[p])) * (1 + q) * t) := by
  rfl

/-- Nonvanishing of $\zeta^d \exp(-d(1 + q)t) + q^d$ for odd $p \ne 2$, $\lVert q - 1 \rVert < 1$,
$\zeta \in \mathcal{T}_p$, and $\lVert t \rVert < r_p$. -/
theorem pow_mul_padicExp_add_pow_ne_zero (hp2 : p ≠ 2) {q ζ t : K} (hq : ‖q - 1‖ < 1)
    (hζ : ζ ∈ primePowRoots p K) (ht : ‖t‖ < Padic.expRadius p) (d : ℕ) :
    ζ ^ d * Padic.exp (-(d : K) * (1 + q) * t) + q ^ d ≠ 0 := by
  set w : K := -(d : K) * (1 + q) * t
  have h1q : ‖1 + q‖ = 1 := by simpa only [zpow_one] using norm_one_add_zpow_eq_one hp2 hq 1
  have hw : ‖w‖ < Padic.expRadius p := by
    rw [show ‖w‖ = ‖(d : K)‖ * ‖1 + q‖ * ‖t‖ by simp [w, norm_mul], h1q, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg t) (IsUltrametricDist.norm_natCast_le_one K d)
      ).trans_lt ht
  have hsub : ‖(ζ ^ d * Padic.exp w + q ^ d) - (ζ ^ d + q ^ d)‖ < ‖ζ ^ d + q ^ d‖ := by
    rw [show (ζ ^ d * Padic.exp w + q ^ d) - (ζ ^ d + q ^ d) = ζ ^ d * (Padic.exp w - 1) by ring,
      norm_mul, norm_pow, norm_eq_one_of_mem_primePowRoots hζ, one_pow, one_mul,
      Padic.norm_exp_sub_one_eq hw, norm_pow_add_pow_eq_one_of_mem_primePowRoots hp2 hq hζ d]
    exact hw.trans Padic.expRadius_lt_one
  refine norm_ne_zero_iff.mp ?_
  rw [show ζ ^ d * Padic.exp w + q ^ d =
      (ζ ^ d + q ^ d) + ((ζ ^ d * Padic.exp w + q ^ d) - (ζ ^ d + q ^ d)) by abel,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hsub.ne', max_eq_left hsub.le,
    norm_pow_add_pow_eq_one_of_mem_primePowRoots hp2 hq hζ d]
  exact one_ne_zero

/-- Repaired $p$-adic generating integral identity on `ProfiniteLevel p d` for
`twistedCharExpMap` when $\lVert t \rVert < r_p$. -/
theorem mul_sq_fermionicProfQIntegral_twistedCharExp (hp2 : p ≠ 2) (hd : Odd d)
    (hcop : Nat.Coprime d p) {q : K} (hq : ‖q - 1‖ < 1) (χ : DirichletCharacter K d) {ζ : K}
    (hζ : ζ ∈ primePowRoots p K) {t : K} (ht : ‖t‖ < Padic.expRadius p) :
    q ^ 2 * fermionicProfQIntegral p hp2 hd hcop q⁻¹ (norm_inv_sub_one_lt_one hq)
        (twistedCharExpMap hp2 hq χ hζ ht) =
      QAnalogue.qInt q 2 * ∑ l ∈ Finset.range d, (-1 : K) ^ l * q ^ (d - l + 1) * ζ ^ l * χ l *
        (Padic.exp (-(l : K) * (1 + q) * t) /
          (ζ ^ d * Padic.exp (-(d : K) * (1 + q) * t) + q ^ d)) := by
  let F := twistedCharExpMap hp2 hq χ hζ ht
  have h1q : ‖1 + q‖ = 1 := by simpa only [zpow_one] using norm_one_add_zpow_eq_one hp2 hq 1
  have hnorm_y : ∀ y : ℤ_[p],
      ‖-(algebraMap ℚ_[p] K (y : ℚ_[p])) * (1 + q) * t‖ < Padic.expRadius p := fun y ↦ by
    rw [norm_mul, norm_mul, norm_neg, h1q, mul_one, norm_algebraMap']
    exact (mul_le_of_le_one_left (norm_nonneg t) y.norm_le_one).trans_lt ht
  have hcomp : F.comp ⟨fun x ↦ x + (d : ℕ), by fun_prop⟩ =
      (ζ ^ d * Padic.exp (-(d : K) * (1 + q) * t)) • F := by
    ext x
    simp only [F, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
      smul_eq_mul, twistedCharExpMap_apply, padicQPow_profiniteSigma_add_natCast hζ x d,
      profiniteModD_add_self]
    rw [map_add, map_natCast, PadicInt.coe_add, PadicInt.coe_natCast, map_add, map_natCast,
      show -(algebraMap ℚ_[p] K (profiniteSigma p d x : ℚ_[p]) + (d : K)) * (1 + q) * t =
        (-(d : K) * (1 + q) * t) +
          (-(algebraMap ℚ_[p] K (profiniteSigma p d x : ℚ_[p])) * (1 + q) * t) by ring,
      Padic.exp_add (by simpa [PadicInt.coe_natCast] using hnorm_y d)
        (hnorm_y (profiniteSigma p d x))]; ring
  have hsh := fermionicProfQIntegral_inv_odd_shift_add hp2 hd hcop hq F
  rw [hcomp, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← add_mul] at hsh
  have hden := pow_mul_padicExp_add_pow_ne_zero hp2 hq hζ ht d
  rw [show QAnalogue.qInt q 2 * ∑ l ∈ Finset.range d, (-1 : K) ^ l * q ^ (d - l + 1) * ζ ^ l *
        χ l * (Padic.exp (-(l : K) * (1 + q) * t) /
          (ζ ^ d * Padic.exp (-(d : K) * (1 + q) * t) + q ^ d)) =
      (QAnalogue.qInt q 2 * ∑ l ∈ Finset.range d, (-1 : K) ^ l * q ^ (d - l + 1) * ζ ^ l * χ l *
        Padic.exp (-(l : K) * (1 + q) * t)) /
          (ζ ^ d * Padic.exp (-(d : K) * (1 + q) * t) + q ^ d) by
      rw [mul_div_assoc, Finset.sum_div]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [mul_div_assoc])]
  refine (eq_div_iff hden).mpr ?_
  have hmul := congrArg (q ^ 2 * ·) hsh
  rw [show q ^ 2 * ((ζ ^ d * Padic.exp (-(d : K) * (1 + q) * t) + q ^ d) *
        fermionicProfQIntegral p hp2 hd hcop q⁻¹ (norm_inv_sub_one_lt_one hq) F) =
      q ^ 2 * fermionicProfQIntegral p hp2 hd hcop q⁻¹ (norm_inv_sub_one_lt_one hq) F *
        (ζ ^ d * Padic.exp (-(d : K) * (1 + q) * t) + q ^ d) by ring] at hmul
  rw [hmul, mul_left_comm (q ^ 2), Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun l hl ↦ ?_)
  have hlt : l < d := Finset.mem_range.mp hl
  simp only [F, smul_eq_mul, twistedCharExpMap_apply, map_natCast, padicQPow_natCast,
    PadicInt.coe_natCast]
  rw [show q ^ 2 * ((-1 : K) ^ l * (q ^ (d - 1 - l) *
        (ζ ^ l * χ l * Padic.exp (-(l : K) * (1 + q) * t)))) =
      (-1 : K) ^ l * (q ^ 2 * q ^ (d - 1 - l)) * ζ ^ l * χ l *
        Padic.exp (-(l : K) * (1 + q) * t) by ring,
    ← pow_add, show 2 + (d - 1 - l) = d - l + 1 by omega]

variable [CharZero K]

/-- Repaired Witt formula (multiplied by $q^2$) on `ProfiniteLevel p d`:
$q^2 I_{-q^{-1}}(\zeta^{\sigma(x)} \chi(x) \sigma(x)^n) = \frac{(-1)^n}{(1 + q)^n}
\mathcal{A}_{n,\chi,\zeta}(-q)$. -/
theorem mul_sq_fermionicProfQIntegral_twistedCharMomentMap (hp2 : p ≠ 2) (hd : Odd d)
    (hcop : Nat.Coprime d p) {q : K} (hq : ‖q - 1‖ < 1) (χ : DirichletCharacter K d) {ζ : K}
    (hζ : ζ ∈ primePowRoots p K) (n : ℕ) :
    q ^ 2 * fermionicProfQIntegral p hp2 hd hcop q⁻¹ (norm_inv_sub_one_lt_one hq)
        (twistedCharMomentMap χ hζ n) =
      (-1 : K) ^ n / (1 + q) ^ n * DirichletCharacter.twistedEulerian χ n ζ (-q) := by
  let I : C(ProfiniteLevel p d, K) →L[K] K :=
    fermionicProfQIntegral p hp2 hd hcop q⁻¹ (norm_inv_sub_one_lt_one hq)
  have h1q : 1 + q ≠ 0 := by simpa only [zpow_one] using one_add_zpow_ne_zero hp2 hq 1
  have hden : ζ ^ d + q ^ d ≠ 0 := pow_add_pow_ne_zero_of_mem_primePowRoots hp2 hq hζ d
  have hM : ∀ m : ℕ, q ^ 2 * (-(1 + q)) ^ m * I (twistedCharMomentMap χ hζ m) =
      DirichletCharacter.twistedEulerian χ m ζ (-q) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hcomp : (twistedCharMomentMap χ hζ m).comp ⟨fun x ↦ x + (d : ℕ), by fun_prop⟩ =
          ζ ^ d • ∑ k ∈ Finset.range (m + 1),
            ((m.choose k : K) * (d : K) ^ (m - k)) • twistedCharMomentMap χ hζ k := by
        ext x
        rw [ContinuousMap.comp_apply, ContinuousMap.smul_apply, ContinuousMap.coe_sum,
          Finset.sum_apply]
        change twistedCharMomentMap χ hζ m (x + (d : ProfiniteLevel p d)) =
          ζ ^ d * ∑ k ∈ Finset.range (m + 1),
            ((m.choose k : K) * (d : K) ^ (m - k)) * twistedCharMomentMap χ hζ k x
        rw [twistedCharMomentMap_apply, padicQPow_profiniteSigma_add_natCast hζ x d,
          profiniteModD_add_self, map_add, map_natCast, PadicInt.coe_add, PadicInt.coe_natCast,
          (algebraMap ℚ_[p] K).map_add, map_natCast (algebraMap ℚ_[p] K), add_pow, Finset.mul_sum,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [twistedCharMomentMap_apply]; ring
      have hsh := fermionicProfQIntegral_inv_odd_shift_add hp2 hd hcop hq
        (twistedCharMomentMap χ hζ m)
      change I ((twistedCharMomentMap χ hζ m).comp ⟨fun x ↦ x + (d : ℕ), by fun_prop⟩) +
        q ^ d • I (twistedCharMomentMap χ hζ m) = QAnalogue.qInt q 2 • ∑ l ∈ Finset.range d,
          (-1 : K) ^ l • q ^ (d - 1 - l) • twistedCharMomentMap χ hζ m l at hsh
      rw [hcomp, map_smul, map_sum, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hsh
      have hmul := congrArg (q ^ 2 * (-(1 + q)) ^ m * ·) hsh
      have hlhs : q ^ 2 * (-(1 + q)) ^ m * (ζ ^ d * (∑ k ∈ Finset.range (m + 1),
            I (((m.choose k : K) * (d : K) ^ (m - k)) • twistedCharMomentMap χ hζ k)) +
          q ^ d * I (twistedCharMomentMap χ hζ m)) =
          (ζ ^ d + q ^ d) * (q ^ 2 * (-(1 + q)) ^ m * I (twistedCharMomentMap χ hζ m)) +
            ζ ^ d * ∑ k ∈ Finset.range m, (m.choose k : K) *
              (q ^ 2 * (-(1 + q)) ^ k * I (twistedCharMomentMap χ hζ k)) *
                (-(d : K) * (1 + q)) ^ (m - k) := by
        rw [mul_add, mul_left_comm _ (ζ ^ d), Finset.mul_sum]
        have hsum : (∑ k ∈ Finset.range (m + 1), q ^ 2 * (-(1 + q)) ^ m *
              I (((m.choose k : K) * (d : K) ^ (m - k)) • twistedCharMomentMap χ hζ k)) =
            ∑ k ∈ Finset.range (m + 1), (m.choose k : K) *
              (q ^ 2 * (-(1 + q)) ^ k * I (twistedCharMomentMap χ hζ k)) *
                (-(d : K) * (1 + q)) ^ (m - k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hle : k ≤ m := Finset.mem_range_succ_iff.mp hk
          rw [map_smul, smul_eq_mul, show (-(1 + q)) ^ m =
            (-(1 + q)) ^ k * (-(1 + q)) ^ (m - k) by rw [← pow_add, Nat.add_sub_cancel' hle],
            show (-(d : K) * (1 + q)) ^ (m - k) = (d : K) ^ (m - k) * (-(1 + q)) ^ (m - k) by
              rw [← mul_pow]; congr 1; ring]; ring
        rw [hsum, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
          pow_zero, mul_one]; ring
      have hrhs : q ^ 2 * (-(1 + q)) ^ m * (QAnalogue.qInt q 2 * ∑ l ∈ Finset.range d,
            (-1 : K) ^ l • q ^ (d - 1 - l) • twistedCharMomentMap χ hζ m l) =
          QAnalogue.qInt q 2 * ∑ l ∈ Finset.range d,
            (-1 : K) ^ l * q ^ (d - l + 1) * ζ ^ l * χ l * (-(l : K) * (1 + q)) ^ m := by
        rw [mul_left_comm _ (QAnalogue.qInt q 2), Finset.mul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun l hl ↦ ?_)
        have hlt : l < d := Finset.mem_range.mp hl
        rw [smul_eq_mul, smul_eq_mul, twistedCharMomentMap_natCast,
          show q ^ 2 * (-(1 + q)) ^ m * ((-1 : K) ^ l * (q ^ (d - 1 - l) *
              (ζ ^ l * χ l * (l : K) ^ m))) =
            (-1 : K) ^ l * (q ^ 2 * q ^ (d - 1 - l)) * ζ ^ l * χ l *
              ((-(1 + q)) ^ m * (l : K) ^ m) by ring,
          ← pow_add, show 2 + (d - 1 - l) = d - l + 1 by omega, ← mul_pow]; congr 1; ring
      rw [hlhs, hrhs] at hmul
      have hrec := twistedEulerian_recurrence χ hden m
      have hpref : (∑ k ∈ Finset.range m, (m.choose k : K) *
            (q ^ 2 * (-(1 + q)) ^ k * I (twistedCharMomentMap χ hζ k)) *
              (-(d : K) * (1 + q)) ^ (m - k)) =
          ∑ k ∈ Finset.range m,
            (m.choose k : K) * DirichletCharacter.twistedEulerian χ k ζ (-q) *
              (-(d : K) * (1 + q)) ^ (m - k) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]
      rw [hpref] at hmul; exact mul_left_cancel₀ hden (by linear_combination hmul - hrec)
  change q ^ 2 * I (twistedCharMomentMap χ hζ n) = _
  rw [← hM n, neg_eq_neg_one_mul (1 + q), mul_pow]; field_simp [pow_ne_zero n h1q]
  rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Repaired Witt formula on `ProfiniteLevel p d`:
$I_{-q^{-1}}(\zeta^{\sigma(x)} \chi(x) \sigma(x)^n) = \frac{(-1)^n}{q^2 (1 + q)^n}
\mathcal{A}_{n,\chi,\zeta}(-q)$. -/
theorem fermionicProfQIntegral_twistedCharMomentMap (hp2 : p ≠ 2) (hd : Odd d)
    (hcop : Nat.Coprime d p) {q : K} (hq : ‖q - 1‖ < 1) (χ : DirichletCharacter K d) {ζ : K}
    (hζ : ζ ∈ primePowRoots p K) (n : ℕ) :
    fermionicProfQIntegral p hp2 hd hcop q⁻¹ (norm_inv_sub_one_lt_one hq)
        (twistedCharMomentMap χ hζ n) =
      (-1 : K) ^ n / (q ^ 2 * (1 + q) ^ n) * DirichletCharacter.twistedEulerian χ n ζ (-q) := by
  have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one hq
  have h1q : 1 + q ≠ 0 := by simpa only [zpow_one] using one_add_zpow_ne_zero hp2 hq 1
  have h := mul_sq_fermionicProfQIntegral_twistedCharMomentMap hp2 hd hcop hq χ hζ n
  exact mul_left_cancel₀ (pow_ne_zero 2 hq0)
    (by rw [h]; field_simp [pow_ne_zero 2 hq0, pow_ne_zero n h1q])

/-- Untwisted specialization ($\zeta = 1$) of `fermionicProfQIntegral_twistedCharMomentMap` in
terms of `DirichletCharacter.dirichletEulerian`. -/
theorem fermionicProfQIntegral_dirichletCharMomentMap (hp2 : p ≠ 2) (hd : Odd d)
    (hcop : Nat.Coprime d p) {q : K} (hq : ‖q - 1‖ < 1) (χ : DirichletCharacter K d) (n : ℕ) :
    fermionicProfQIntegral p hp2 hd hcop q⁻¹ (norm_inv_sub_one_lt_one hq)
        (twistedCharMomentMap χ (one_mem_primePowRoots p K) n) =
      (-1 : K) ^ n / (q ^ 2 * (1 + q) ^ n) * DirichletCharacter.dirichletEulerian χ n (-q) := by
  rw [DirichletCharacter.dirichletEulerian_def]
  exact fermionicProfQIntegral_twistedCharMomentMap hp2 hd hcop hq χ (one_mem_primePowRoots p K) n

/-- Repaired $p$-adic limit formula for partial alternating twisted character power sums up to
$d p^k$. -/
theorem tendsto_sum_mul_pow_prime_twistedEulerian (hp2 : p ≠ 2) (hd : Odd d)
    (hcop : Nat.Coprime d p) {q : K} (hq : ‖q - 1‖ < 1) (χ : DirichletCharacter K d) {ζ : K}
    (hζ : ζ ∈ primePowRoots p K) (n : ℕ) :
    Tendsto (fun k : ℕ ↦
        ∑ x ∈ Finset.range (d * p ^ k), (-1 : K) ^ x * ζ ^ x * χ x * (x : K) ^ n / q ^ x)
      atTop (𝓝 (2 * (-1 : K) ^ n / (q * (1 + q) ^ (n + 1)) *
        DirichletCharacter.twistedEulerian χ n ζ (-q))) := by
  have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one hq
  have h1q : 1 + q ≠ 0 := by simpa only [zpow_one] using one_add_zpow_ne_zero hp2 hq 1
  have hq' : ‖q⁻¹ - 1‖ < 1 := norm_inv_sub_one_lt_one hq
  have h1q' : 1 + q⁻¹ ≠ 0 := by simpa only [zpow_one] using one_add_zpow_ne_zero hp2 hq' 1
  have hpow : Tendsto (fun k : ℕ ↦ (q⁻¹) ^ (d * p ^ k)) atTop (𝓝 1) := by
    simpa only [pow_mul] using tendsto_pow_pow_prime (p := p)
      (by simpa only [zpow_natCast] using norm_zpow_sub_one_lt_one hq' d)
  have hfactor : Tendsto (fun k : ℕ ↦ (1 + (q⁻¹) ^ (d * p ^ k)) / (1 + q⁻¹))
      atTop (𝓝 ((2 : K) / (1 + q⁻¹))) := by
    simpa only [one_add_one_eq_two, Pi.div_def] using
      ((tendsto_const_nhds (x := (1 : K))).add hpow).div (tendsto_const_nhds (x := 1 + q⁻¹)) h1q'
  have hlim : Tendsto (fun k : ℕ ↦
        ∑ x ∈ Finset.range (d * p ^ k), (-1 : K) ^ x * ζ ^ x * χ x * (x : K) ^ n / q ^ x)
      atTop (𝓝 ((2 : K) / (1 + q⁻¹) *
        fermionicProfQIntegral p hp2 hd hcop q⁻¹ hq' (twistedCharMomentMap χ hζ n))) :=
    (hfactor.mul (tendsto_fermionicProfQSum hp2 hd hcop hq'
      (twistedCharMomentMap χ hζ n))).congr fun k ↦ by
        have hk0 : 1 + (q⁻¹) ^ (d * p ^ k) ≠ 0 := by
          simpa only [zpow_natCast] using one_add_zpow_ne_zero hp2 hq' ((d * p ^ k : ℕ) : ℤ)
        rw [fermionicProfQSum_def, smul_eq_mul, ← mul_assoc, div_mul_div_cancel₀ h1q',
          div_self hk0, one_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [smul_eq_mul, twistedCharMomentMap_natCast, neg_eq_neg_one_mul, mul_pow, inv_pow,
          div_eq_mul_inv]; ring
  have hval : (2 : K) / (1 + q⁻¹) *
        fermionicProfQIntegral p hp2 hd hcop q⁻¹ hq' (twistedCharMomentMap χ hζ n) =
      2 * (-1 : K) ^ n / (q * (1 + q) ^ (n + 1)) *
        DirichletCharacter.twistedEulerian χ n ζ (-q) := by
    rw [fermionicProfQIntegral_twistedCharMomentMap hp2 hd hcop hq χ hζ n, pow_succ (1 + q) n,
      sq q, inv_eq_one_div]
    field_simp [hq0, h1q, pow_ne_zero n h1q]
    linear_combination DirichletCharacter.twistedEulerian χ n ζ (-q) * mul_inv_cancel₀ h1q
  rwa [hval] at hlim
end TwistedProfWitt

/-! ### 3. Non-degenerate counterexamples to printed Witt formulas in $\mathbb{C}_5$ -/

section WittCounterexample
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def intApprox {K : Type*} [NormedField K] (x : K) (m : ℤ) : Prop := ‖x - (m : K)‖ < 1
private lemma intApprox_intCast {K : Type*} [NormedField K] (m : ℤ) : intApprox (m : K) m := by
  simp [intApprox]
private lemma norm_le_one_of_intApprox {K : Type*} [NormedField K] [IsUltrametricDist K] {x : K}
    {m : ℤ} (h : intApprox x m) : ‖x‖ ≤ 1 := by
  rw [show x = (x - (m : K)) + (m : K) by abel]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le h.le (IsUltrametricDist.norm_intCast_le_one K m))
private lemma intApprox_add {K : Type*} [NormedField K] [IsUltrametricDist K] {x y : K} {m n : ℤ}
    (hx : intApprox x m) (hy : intApprox y n) : intApprox (x + y) (m + n) := by
  rw [intApprox, Int.cast_add, show x + y - ((m : K) + (n : K)) = (x - m) + (y - n) by abel]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
private lemma intApprox_neg {K : Type*} [NormedField K] {x : K} {m : ℤ} (hx : intApprox x m) :
    intApprox (-x) (-m) := by
  simpa only [intApprox, Int.cast_neg, show -x - -(m : K) = -(x - m) by abel, norm_neg] using hx
private lemma intApprox_mul {K : Type*} [NormedField K] [IsUltrametricDist K] {x y : K} {m n : ℤ}
    (hx : intApprox x m) (hy : intApprox y n) : intApprox (x * y) (m * n) := by
  rw [intApprox, Int.cast_mul,
    show x * y - (m : K) * (n : K) = (x - m) * y + (m : K) * (y - n) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_intApprox hy)
      ).trans_lt hx
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one K m)).trans_lt hy
private lemma intApprox_pow {K : Type*} [NormedField K] [IsUltrametricDist K] {x : K} {m : ℤ}
    (hx : intApprox x m) (k : ℕ) : intApprox (x ^ k) (m ^ k) := by
  induction k with
  | zero => simpa using intApprox_intCast (K := K) 1
  | succ k ih => rw [pow_succ, pow_succ]; exact intApprox_mul ih hx

private lemma twistedEulerian_modThree_ne_zero {ζ : ℂ_[5]} (hζ : ζ ∈ primePowRoots 5 ℂ_[5]) :
    let χ₃ := DirichletCharacter.quadraticCharModThree ℂ_[5]
    let q : ℂ_[5] := 6
    DirichletCharacter.twistedEulerian χ₃ 0 ζ (-q) ≠ 0 ∧
      DirichletCharacter.twistedEulerian χ₃ 2 ζ (-q) ≠ 0 := by
  intro χ₃ q
  have hq : ‖q - 1‖ < 1 := by
    rw [show q - 1 = ((5 : ℕ) : ℂ_[5]) by norm_num [q],
      TauCeti.norm_natCast_eq_norm_padic (p := 5), Padic.norm_p]; norm_num
  have hden := pow_add_pow_ne_zero_of_mem_primePowRoots (p := 5) (by decide) hq hζ 3
  have ha_q : intApprox q 1 := by simpa [intApprox] using hq
  have ha_ζ : intApprox ζ 1 := by
    simpa [intApprox] using norm_sub_one_lt_one_of_mem_primePowRoots hζ
  have ha_den : intApprox (ζ ^ 3 + q ^ 3) 2 := by
    simpa using intApprox_add (intApprox_pow ha_ζ 3) (intApprox_pow ha_q 3)
  have hnorm_den : ‖ζ ^ 3 + q ^ 3‖ = 1 :=
    norm_pow_add_pow_eq_one_of_mem_primePowRoots (p := 5) (by decide) hq hζ 3
  have hcancel : ∀ {x : ℂ_[5]} {m : ℤ}, intApprox ((ζ ^ 3 + q ^ 3) * x) (2 * m) →
      intApprox x m := fun {x m} hm ↦ by
    have hsub := intApprox_add hm (intApprox_neg (intApprox_mul ha_den (intApprox_intCast m)))
    rw [add_neg_cancel, intApprox, Int.cast_zero, sub_zero,
      show (ζ ^ 3 + q ^ 3) * x + -((ζ ^ 3 + q ^ 3) * (m : ℂ_[5])) =
        (ζ ^ 3 + q ^ 3) * (x - (m : ℂ_[5])) by ring,
      norm_mul, hnorm_den, one_mul] at hsub
    exact hsub
  have hrhs : ∀ n : ℕ, intApprox (QAnalogue.qInt q 2 * ∑ l ∈ Finset.range 3,
        (-1 : ℂ_[5]) ^ l * q ^ (3 - l + 1) * ζ ^ l * χ₃ l * (-(l : ℂ_[5]) * (1 + q)) ^ n)
      (-2 * ((-2 : ℤ) ^ n + (-4 : ℤ) ^ n)) := fun n ↦ by
    have hq2 : QAnalogue.qInt q 2 = 1 + q := by simp [QAnalogue.qInt_def, Finset.sum_range_succ]
    have hχ0 : χ₃ (0 : ℕ) = 0 := by simp [χ₃]
    have hχ1 : χ₃ (1 : ℕ) = 1 := by simp [χ₃, show (1 : ZMod 3) ≠ 0 by decide]
    have hχ2 : χ₃ (2 : ℕ) = -1 := by
      simp [χ₃, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]
    rw [hq2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hχ0, hχ1, hχ2]
    simp only [mul_zero, zero_mul, mul_one, zero_add]
    have h1q : intApprox (1 + q) 2 := by simpa using intApprox_add (intApprox_intCast 1) ha_q
    have ht1 : intApprox
        ((-1 : ℂ_[5]) ^ 1 * q ^ (3 - 1 + 1) * ζ ^ 1 * (-((1 : ℕ) : ℂ_[5]) * (1 + q)) ^ n)
        (-((-2 : ℤ) ^ n)) := by
      simpa using intApprox_mul (intApprox_mul (intApprox_mul (intApprox_intCast (-1))
        (intApprox_pow ha_q 3)) ha_ζ) (intApprox_pow (intApprox_neg h1q) n)
    have ht2 : intApprox
        ((-1 : ℂ_[5]) ^ 2 * q ^ (3 - 2 + 1) * ζ ^ 2 * (-1) * (-((2 : ℕ) : ℂ_[5]) * (1 + q)) ^ n)
        (-((-4 : ℤ) ^ n)) := by
      simpa using intApprox_mul (intApprox_mul (intApprox_mul (intApprox_mul (intApprox_intCast 1)
        (intApprox_pow ha_q 2)) (intApprox_pow ha_ζ 2)) (intApprox_intCast (-1)))
        (intApprox_pow (intApprox_mul (intApprox_intCast (-2)) h1q) n)
    simpa [mul_add] using intApprox_mul h1q (intApprox_add ht1 ht2)
  have ha_w : intApprox (-(3 : ℂ_[5]) * (1 + q)) (-6) := by
    simpa using intApprox_mul (intApprox_intCast (-3)) (intApprox_add (intApprox_intCast 1) ha_q)
  have hA0 : intApprox (DirichletCharacter.twistedEulerian χ₃ 0 ζ (-q)) (-2) := by
    have h0 := twistedEulerian_recurrence χ₃ hden 0
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at h0
    have hr0 := hrhs 0; rw [← h0] at hr0; exact hcancel (by simpa using hr0)
  have hA1 : intApprox (DirichletCharacter.twistedEulerian χ₃ 1 ζ (-q)) 0 := by
    have h1 := twistedEulerian_recurrence χ₃ hden 1
    rw [Finset.sum_range_one] at h1
    have hr1 := hrhs 1; rw [← h1] at hr1
    have hsub := intApprox_add hr1
      (intApprox_neg (intApprox_mul (intApprox_pow ha_ζ 3) (intApprox_mul hA0 ha_w)))
    have hsub' :
        intApprox ((ζ ^ 3 + q ^ 3) * DirichletCharacter.twistedEulerian χ₃ 1 ζ (-q)) (2 * 0) := by
      convert hsub using 1
      · simp only [Nat.choose_zero_right, Nat.sub_zero, pow_one, Nat.cast_one, Nat.cast_ofNat]; ring
      · norm_num
    exact hcancel hsub'
  have hA2 : intApprox (DirichletCharacter.twistedEulerian χ₃ 2 ζ (-q)) 16 := by
    have h2 := twistedEulerian_recurrence χ₃ hden 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
    have hr2 := hrhs 2; rw [← h2] at hr2
    have ht0 : intApprox ((Nat.choose 2 0 : ℂ_[5]) *
        DirichletCharacter.twistedEulerian χ₃ 0 ζ (-q) *
        (-(3 : ℂ_[5]) * (1 + q)) ^ (2 - 0)) (-72) := by
      simpa using intApprox_mul (intApprox_mul (intApprox_intCast 1) hA0) (intApprox_pow ha_w 2)
    have ht1 : intApprox ((Nat.choose 2 1 : ℂ_[5]) *
        DirichletCharacter.twistedEulerian χ₃ 1 ζ (-q) *
        (-(3 : ℂ_[5]) * (1 + q)) ^ (2 - 1)) 0 := by
      simpa using intApprox_mul (intApprox_mul (intApprox_intCast 2) hA1) ha_w
    have hsub := intApprox_add hr2
      (intApprox_neg (intApprox_mul (intApprox_pow ha_ζ 3) (intApprox_add ht0 ht1)))
    have hsub' :
        intApprox ((ζ ^ 3 + q ^ 3) * DirichletCharacter.twistedEulerian χ₃ 2 ζ (-q)) (2 * 16) := by
      convert hsub using 1
      · simp only [Nat.sub_zero, Nat.cast_ofNat]; ring
      · norm_num
    exact hcancel hsub'
  have hnorm2 : ‖(2 : ℂ_[5])‖ = 1 := norm_two_eq_one_of_ne_two (p := 5) (by decide)
  have hne : ∀ {x : ℂ_[5]} {m : ℤ}, intApprox x m → ‖(m : ℂ_[5])‖ = 1 → x ≠ 0 := by
    rintro x m hx hm rfl; rw [intApprox, zero_sub, norm_neg, hm] at hx; exact lt_irrefl 1 hx
  exact ⟨hne hA0 (by simpa [norm_neg] using hnorm2),
    hne hA2 (by rw [show ((16 : ℤ) : ℂ_[5]) = (2 : ℂ_[5]) ^ 4 by norm_num, norm_pow, hnorm2,
      one_pow])⟩

/-- Non-degenerate counterexample in $\mathbb{C}_5$ ($p = 5$, $d = 3$, primitive $\chi_3$,
nontrivial $5$-th root of unity $\zeta \ne 1$, $q = 6$) refuting the Witt formula without $q^2$
at both $n = 2$ and $n = 0$. -/
theorem not_fermionicProfQIntegral_twistedCharMomentMap_printed :
    let χ₃ := DirichletCharacter.quadraticCharModThree ℂ_[5]
    let q : ℂ_[5] := 6
    χ₃.conductor = 3 ∧ χ₃.IsPrimitive ∧
      ∃ (ζ : ℂ_[5]) (hζ : ζ ∈ primePowRoots 5 ℂ_[5]) (hq : ‖q - 1‖ < 1),
        ζ ^ 5 = 1 ∧ ζ ≠ 1 ∧
        fermionicProfQIntegral 5 (by decide) (d := 3) (by decide) (by decide)
            q⁻¹ (norm_inv_sub_one_lt_one hq) (twistedCharMomentMap χ₃ hζ 2) ≠
          (-1 : ℂ_[5]) ^ 2 / (1 + q) ^ 2 * DirichletCharacter.twistedEulerian χ₃ 2 ζ (-q) ∧
        fermionicProfQIntegral 5 (by decide) (d := 3) (by decide) (by decide)
            q⁻¹ (norm_inv_sub_one_lt_one hq) (twistedCharMomentMap χ₃ hζ 0) ≠
          (-1 : ℂ_[5]) ^ 0 / (1 + q) ^ 0 * DirichletCharacter.twistedEulerian χ₃ 0 ζ (-q) := by
  intro χ₃ q
  have h2 : (2 : ℂ_[5]) ≠ 0 := by norm_num
  refine ⟨DirichletCharacter.conductor_quadraticCharModThree ℂ_[5] h2,
    DirichletCharacter.isPrimitive_quadraticCharModThree ℂ_[5] h2, ?_⟩
  obtain ⟨ζ, hζ, hζ5, hζ1⟩ := exists_mem_primePowRoots_padicComplex_ne_one 5
  have hq : ‖q - 1‖ < 1 := by
    rw [show q - 1 = ((5 : ℕ) : ℂ_[5]) by norm_num [q],
      TauCeti.norm_natCast_eq_norm_padic (p := 5), Padic.norm_p]; norm_num
  obtain ⟨h0_ne, h2_ne⟩ := twistedEulerian_modThree_ne_zero hζ
  refine ⟨ζ, hζ, hq, hζ5, hζ1, ?_, ?_⟩
  · rw [fermionicProfQIntegral_twistedCharMomentMap (p := 5) (by decide) (by decide) (by decide)
      hq χ₃ hζ 2]
    exact fun heq ↦ h2_ne (mul_left_cancel₀ (by norm_num [q] :
      (-1 : ℂ_[5]) ^ 2 / (q ^ 2 * (1 + q) ^ 2) - (-1 : ℂ_[5]) ^ 2 / (1 + q) ^ 2 ≠ 0)
      (by linear_combination heq))
  · rw [fermionicProfQIntegral_twistedCharMomentMap (p := 5) (by decide) (by decide) (by decide)
      hq χ₃ hζ 0]
    exact fun heq ↦ h0_ne (mul_left_cancel₀ (by norm_num [q] :
      (-1 : ℂ_[5]) ^ 0 / (q ^ 2 * (1 + q) ^ 0) - (-1 : ℂ_[5]) ^ 0 / (1 + q) ^ 0 ≠ 0)
      (by linear_combination heq))

/-- Non-degenerate untwisted ($\zeta = 1$) counterexample in $\mathbb{C}_5$ ($p = 5$, $d = 3$,
primitive $\chi_3$, $q = 6$) refuting the untwisted Witt formula without $q^2$ at both $n = 2$
and $n = 0$. -/
theorem not_fermionicProfQIntegral_dirichletCharMomentMap_printed :
    let χ₃ := DirichletCharacter.quadraticCharModThree ℂ_[5]
    let q : ℂ_[5] := 6
    χ₃.conductor = 3 ∧ χ₃.IsPrimitive ∧
      ∃ hq : ‖q - 1‖ < 1,
        fermionicProfQIntegral 5 (by decide) (d := 3) (by decide) (by decide)
            q⁻¹ (norm_inv_sub_one_lt_one hq)
            (twistedCharMomentMap χ₃ (one_mem_primePowRoots 5 ℂ_[5]) 2) ≠
          (-1 : ℂ_[5]) ^ 2 / (1 + q) ^ 2 * DirichletCharacter.dirichletEulerian χ₃ 2 (-q) ∧
        fermionicProfQIntegral 5 (by decide) (d := 3) (by decide) (by decide)
            q⁻¹ (norm_inv_sub_one_lt_one hq)
            (twistedCharMomentMap χ₃ (one_mem_primePowRoots 5 ℂ_[5]) 0) ≠
          (-1 : ℂ_[5]) ^ 0 / (1 + q) ^ 0 * DirichletCharacter.dirichletEulerian χ₃ 0 (-q) := by
  intro χ₃ q
  have h2 : (2 : ℂ_[5]) ≠ 0 := by norm_num
  have hq : ‖q - 1‖ < 1 := by
    rw [show q - 1 = ((5 : ℕ) : ℂ_[5]) by norm_num [q],
      TauCeti.norm_natCast_eq_norm_padic (p := 5), Padic.norm_p]; norm_num
  obtain ⟨h0_ne, h2_ne⟩ := twistedEulerian_modThree_ne_zero (one_mem_primePowRoots 5 ℂ_[5])
  rw [← DirichletCharacter.dirichletEulerian_def] at h0_ne h2_ne
  refine ⟨DirichletCharacter.conductor_quadraticCharModThree ℂ_[5] h2,
    DirichletCharacter.isPrimitive_quadraticCharModThree ℂ_[5] h2, hq, ?_, ?_⟩
  · rw [fermionicProfQIntegral_dirichletCharMomentMap (p := 5) (by decide) (by decide) (by decide)
      hq χ₃ 2]
    exact fun heq ↦ h2_ne (mul_left_cancel₀ (by norm_num [q] :
      (-1 : ℂ_[5]) ^ 2 / (q ^ 2 * (1 + q) ^ 2) - (-1 : ℂ_[5]) ^ 2 / (1 + q) ^ 2 ≠ 0)
      (by linear_combination heq))
  · rw [fermionicProfQIntegral_dirichletCharMomentMap (p := 5) (by decide) (by decide) (by decide)
      hq χ₃ 0]
    exact fun heq ↦ h0_ne (mul_left_cancel₀ (by norm_num [q] :
      (-1 : ℂ_[5]) ^ 0 / (q ^ 2 * (1 + q) ^ 0) - (-1 : ℂ_[5]) ^ 0 / (1 + q) ^ 0 ≠ 0)
      (by linear_combination heq))
end WittCounterexample

/-! ### 4. Multiplication / distribution theorem, specialization at $q = 1$, and twisted Euler -/

section MultiplicationAndTwistedEuler
variable {p d : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Continuity of $x \mapsto (a / d + x)^n (\zeta^d)^x$ on $\mathbb{Z}_p$. -/
theorem continuous_sliceTwistPow (d : ℕ) {ζ : K} (hζ : ζ ∈ primePowRoots p K) (a n : ℕ) :
    Continuous (fun x : ℤ_[p] ↦ ((a : K) / (d : K) + algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n *
      padicQPow p (ζ ^ d)
        (norm_sub_one_lt_one_of_mem_primePowRoots (pow_mem_primePowRoots hζ d)) x) :=
  ((continuous_const.add ((continuous_algebraMap ℚ_[p] K).comp
    isEmbedding_coe_ringHom.continuous)).pow n).mul (padicQPow p (ζ ^ d) _).continuous

/-- Exact residue-slice distribution decomposition of
`fermionicProfQIntegral ... (twistedCharMomentMap χ hζ n)` into $d$ integrals on $\mathbb{Z}_p$. -/
theorem fermionicProfQIntegral_twistedCharMomentMap_eq_sum (hp2 : p ≠ 2) (hd : Odd d)
    (hcop : Nat.Coprime d p) {q : K} (hq : ‖q - 1‖ < 1) (χ : DirichletCharacter K d) {ζ : K}
    (hζ : ζ ∈ primePowRoots p K) (n : ℕ) :
    fermionicProfQIntegral p hp2 hd hcop q⁻¹ (norm_inv_sub_one_lt_one hq)
        (twistedCharMomentMap χ hζ n) =
      (d : K) ^ n / QAnalogue.qInt (-q⁻¹) d * ∑ a ∈ Finset.range d,
        (-1 : K) ^ a * χ a * ζ ^ a * q⁻¹ ^ a *
          fermionicQIntegral p hp2 (q ^ d)⁻¹
            (norm_inv_sub_one_lt_one
              (by simpa only [zpow_natCast] using norm_zpow_sub_one_lt_one hq d))
            ⟨fun x : ℤ_[p] ↦ ((a : K) / (d : K) + algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n *
                padicQPow p (ζ ^ d)
                  (norm_sub_one_lt_one_of_mem_primePowRoots (pow_mem_primePowRoots hζ d)) x,
              continuous_sliceTwistPow d hζ a n⟩ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  rw [fermionicProfQIntegral_inv_eq_sum_slice hp2 hd hcop hq (twistedCharMomentMap χ hζ n),
    smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let ga : C(ℤ_[p], K) :=
    ⟨fun x : ℤ_[p] ↦ ((a : K) / (d : K) + algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n *
        padicQPow p (ζ ^ d)
          (norm_sub_one_lt_one_of_mem_primePowRoots (pow_mem_primePowRoots hζ d)) x,
      continuous_sliceTwistPow d hζ a n⟩
  have hslice : (twistedCharMomentMap χ hζ n).comp (profiniteSlice hcop a) =
      ((d : K) ^ n * χ a * ζ ^ a) • ga := by
    ext x
    simp only [ga, ContinuousMap.comp_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk,
      smul_eq_mul, twistedCharMomentMap_apply, profiniteModD_profiniteSlice,
      profiniteSigma_profiniteSlice, padicQPow_add, padicQPow_natCast, PadicInt.coe_add,
      PadicInt.coe_mul, PadicInt.coe_natCast, map_add, map_mul, map_natCast]
    have hzd : padicQPow p ζ (norm_sub_one_lt_one_of_mem_primePowRoots hζ) ((d : ℤ_[p]) * x) =
        padicQPow p (ζ ^ d)
          (norm_sub_one_lt_one_of_mem_primePowRoots (pow_mem_primePowRoots hζ d)) x := by
      have hzpow := padicQPow_zpow_left (p := p) (K := K)
        (norm_sub_one_lt_one_of_mem_primePowRoots hζ) (d : ℤ)
        (hm := by simpa only [zpow_natCast] using
          norm_sub_one_lt_one_of_mem_primePowRoots (pow_mem_primePowRoots hζ d)) x
      simpa only [zpow_natCast, Int.cast_natCast] using hzpow.symm
    have hdx : (a : K) + (d : K) * algebraMap ℚ_[p] K (x : ℚ_[p]) =
        (d : K) * ((a : K) / (d : K) + algebraMap ℚ_[p] K (x : ℚ_[p])) := by field_simp [hd0]
    rw [hzd, hdx, mul_pow]; ring
  rw [hslice, map_smul, smul_eq_mul, smul_eq_mul, neg_eq_neg_one_mul q⁻¹, mul_pow, div_eq_mul_inv]
  ring

variable [CharZero K]

/-- Repaired multiplication / distribution formula for `DirichletCharacter.twistedEulerian` via
$p$-adic fermionic $q$-integrals on $\mathbb{Z}_p$. -/
theorem twistedEulerian_mul_distribution (hp2 : p ≠ 2) (hd : Odd d) (hcop : Nat.Coprime d p)
    {q : K} (hq : ‖q - 1‖ < 1) (χ : DirichletCharacter K d) {ζ : K}
    (hζ : ζ ∈ primePowRoots p K) (n : ℕ) :
    (-1 : K) ^ n / (q ^ 2 * (1 + q) ^ n) * DirichletCharacter.twistedEulerian χ n ζ (-q) =
      (d : K) ^ n / QAnalogue.qInt (-q⁻¹) d * ∑ a ∈ Finset.range d,
        (-1 : K) ^ a * χ a * ζ ^ a * q⁻¹ ^ a *
          fermionicQIntegral p hp2 (q ^ d)⁻¹
            (norm_inv_sub_one_lt_one
              (by simpa only [zpow_natCast] using norm_zpow_sub_one_lt_one hq d))
            ⟨fun x : ℤ_[p] ↦ ((a : K) / (d : K) + algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n *
                padicQPow p (ζ ^ d)
                  (norm_sub_one_lt_one_of_mem_primePowRoots (pow_mem_primePowRoots hζ d)) x,
              continuous_sliceTwistPow d hζ a n⟩ :=
  (fermionicProfQIntegral_twistedCharMomentMap hp2 hd hcop hq χ hζ n).symm.trans
    (fermionicProfQIntegral_twistedCharMomentMap_eq_sum hp2 hd hcop hq χ hζ n)

section MultiplicationCounterexample
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Counterexample in $\mathbb{C}_5$ ($p = 5$, $d = 3$, primitive $\chi_3$, $\zeta \ne 1$, $q = 6$,
$n = 2$) refuting the multiplication formula without $q^2$. -/
theorem not_twistedEulerian_mul_distribution_printed :
    let χ₃ := DirichletCharacter.quadraticCharModThree ℂ_[5]
    let q : ℂ_[5] := 6
    χ₃.conductor = 3 ∧ χ₃.IsPrimitive ∧
      ∃ (ζ : ℂ_[5]) (hζ : ζ ∈ primePowRoots 5 ℂ_[5]) (hq : ‖q - 1‖ < 1),
        ζ ^ 5 = 1 ∧ ζ ≠ 1 ∧
        (-1 : ℂ_[5]) ^ 2 / (1 + q) ^ 2 * DirichletCharacter.twistedEulerian χ₃ 2 ζ (-q) ≠
          ((3 : ℕ) : ℂ_[5]) ^ 2 / QAnalogue.qInt (-q⁻¹) 3 * ∑ a ∈ Finset.range 3,
            (-1 : ℂ_[5]) ^ a * χ₃ a * ζ ^ a * q⁻¹ ^ a *
              fermionicQIntegral 5 (by decide) (q ^ (3 : ℕ))⁻¹
                (norm_inv_sub_one_lt_one
                  (by simpa only [zpow_natCast] using norm_zpow_sub_one_lt_one hq (3 : ℕ)))
                ⟨fun x : ℤ_[5] ↦
                    ((a : ℂ_[5]) / ((3 : ℕ) : ℂ_[5]) + algebraMap ℚ_[5] ℂ_[5] (x : ℚ_[5])) ^ 2 *
                      padicQPow 5 (ζ ^ 3)
                        (norm_sub_one_lt_one_of_mem_primePowRoots (pow_mem_primePowRoots hζ 3)) x,
                  continuous_sliceTwistPow 3 hζ a 2⟩ := by
  intro χ₃ q
  obtain ⟨hc, hp3, ζ, hζ, hq, hζ5, hζ1, h2, _⟩ :=
    not_fermionicProfQIntegral_twistedCharMomentMap_printed
  refine ⟨hc, hp3, ζ, hζ, hq, hζ5, hζ1, ?_⟩
  have hsum := fermionicProfQIntegral_twistedCharMomentMap_eq_sum (p := 5) (d := 3) (by decide)
    (by decide) (by decide) hq χ₃ hζ 2
  exact fun heq ↦ h2 (hsum.trans heq.symm)
end MultiplicationCounterexample

/-- Specialization at $q = 1$ expressing $\mathcal{A}_{n,\chi,\zeta}(-1)$ in terms of $p$-adic
fermionic integrals `PadicInt.fermionicIntegral` on $\mathbb{Z}_p$. -/
theorem twistedEulerian_neg_one_eq_sum_fermionicIntegral (hp2 : p ≠ 2) (hd : Odd d)
    (hcop : Nat.Coprime d p) (χ : DirichletCharacter K d) {ζ : K}
    (hζ : ζ ∈ primePowRoots p K) (n : ℕ) :
    (-1 : K) ^ n / (2 : K) ^ n * DirichletCharacter.twistedEulerian χ n ζ (-1) =
      (d : K) ^ n * ∑ a ∈ Finset.range d, (-1 : K) ^ a * χ a * ζ ^ a *
        fermionicIntegral p hp2 (K := K)
          ⟨fun x : ℤ_[p] ↦ ((a : K) / (d : K) + algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n *
              padicQPow p (ζ ^ d)
                (norm_sub_one_lt_one_of_mem_primePowRoots (pow_mem_primePowRoots hζ d)) x,
            continuous_sliceTwistPow d hζ a n⟩ := by
  have h1 : ‖(1 : K) - 1‖ < 1 := by simp
  have hdist := twistedEulerian_mul_distribution hp2 hd hcop h1 χ hζ n
  have hqInt : QAnalogue.qInt (-(1 : K)⁻¹) d = 1 := by
    rw [inv_one]; have h := QAnalogue.one_sub_mul_qInt (-1 : K) d
    rw [sub_neg_eq_add, hd.neg_one_pow, sub_neg_eq_add, one_add_one_eq_two] at h
    exact mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0) (by rw [h, mul_one])
  rw [one_pow, one_mul, one_add_one_eq_two, hqInt, div_one] at hdist; rw [hdist]
  refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [inv_one, one_pow, mul_one, fermionicIntegral_def]
  have hcongr : ∀ (u₁ u₂ : K) (hu₁ : ‖u₁ - 1‖ < 1) (hu₂ : ‖u₂ - 1‖ < 1) (g : C(ℤ_[p], K)),
      u₁ = u₂ → fermionicQIntegral p hp2 u₁ hu₁ g = fermionicQIntegral p hp2 u₂ hu₂ g := by
    rintro _ _ _ _ _ rfl; rfl
  exact congrArg _ (hcongr _ _ _ _ _ (by simp))

/-- Witt formula for `Polynomial.twistedEulerPoly` on $\mathbb{Z}_p$:
$\int_{\mathbb{Z}_p} \zeta^y (x + y)^n \, d\mu_{-1}(y) = E_{n,\zeta}(x)$ for $\zeta \in
\mathcal{T}_p$. -/
theorem fermionicIntegral_padicQPow_mul_add_pow (hp2 : p ≠ 2) {ζ : K}
    (hζ : ζ ∈ primePowRoots p K) (x : K) (n : ℕ) :
    fermionicIntegral p hp2 (K := K)
        ⟨fun y : ℤ_[p] ↦ padicQPow p ζ (norm_sub_one_lt_one_of_mem_primePowRoots hζ) y *
            (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n,
          (padicQPow p ζ _).continuous.mul ((continuous_const.add
            ((continuous_algebraMap ℚ_[p] K).comp isEmbedding_coe_ringHom.continuous)).pow n)⟩ =
      (Polynomial.twistedEulerPoly ζ n).eval x := by
  let G : ℕ → C(ℤ_[p], K) := fun k ↦
    ⟨fun y : ℤ_[p] ↦ padicQPow p ζ (norm_sub_one_lt_one_of_mem_primePowRoots hζ) y *
        (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ k,
      (padicQPow p ζ _).continuous.mul ((continuous_const.add
        ((continuous_algebraMap ℚ_[p] K).comp isEmbedding_coe_ringHom.continuous)).pow k)⟩
  have hζ1 : ζ + 1 ≠ 0 := add_one_ne_zero_of_mem_primePowRoots hp2 hζ
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    change fermionicIntegral p hp2 (K := K) (G n) = _
    have hcomp : (G n).comp ⟨fun y : ℤ_[p] ↦ y + 1, by fun_prop⟩ =
        ζ • G n + ∑ k ∈ Finset.range n, (ζ * (n.choose k : K)) • G k := by
      ext y
      rw [ContinuousMap.comp_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.coe_sum, Finset.sum_apply]
      change padicQPow p ζ _ (y + 1) * (x + algebraMap ℚ_[p] K ((y + 1 : ℤ_[p]) : ℚ_[p])) ^ n =
        ζ * (padicQPow p ζ _ y * (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n) +
          ∑ k ∈ Finset.range n, (ζ * (n.choose k : K)) *
            (padicQPow p ζ _ y * (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ k)
      rw [padicQPow_add, padicQPow_one_right, PadicInt.coe_add, PadicInt.coe_one, map_add, map_one,
        show x + (algebraMap ℚ_[p] K (y : ℚ_[p]) + 1) = (x + algebraMap ℚ_[p] K (y : ℚ_[p])) + 1 by
          ring,
        add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_pow, mul_one, mul_add,
        Finset.mul_sum, add_comm]
      refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [one_pow, mul_one]; ring
    have hsh := fermionicIntegral_shift_add hp2 (K := K) (G n)
    have hG0 : G n 0 = x ^ n := by
      change padicQPow p ζ _ 0 * (x + algebraMap ℚ_[p] K ((0 : ℤ_[p]) : ℚ_[p])) ^ n = x ^ n
      simp
    rw [hcomp, map_add, map_smul, map_sum, hG0, smul_eq_mul, smul_eq_mul] at hsh
    have hlhs : ζ * fermionicIntegral p hp2 (K := K) (G n) +
          (∑ k ∈ Finset.range n,
            fermionicIntegral p hp2 (K := K) ((ζ * (n.choose k : K)) • G k)) +
          fermionicIntegral p hp2 (K := K) (G n) =
        (ζ + 1) * fermionicIntegral p hp2 (K := K) (G n) +
          ζ * ∑ k ∈ Finset.range n, (n.choose k : K) * (Polynomial.twistedEulerPoly ζ k).eval x :=
      by
      have hsum : (∑ k ∈ Finset.range n,
            fermionicIntegral p hp2 (K := K) ((ζ * (n.choose k : K)) • G k)) =
          ζ * ∑ k ∈ Finset.range n, (n.choose k : K) * (Polynomial.twistedEulerPoly ζ k).eval x :=
        by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [map_smul, smul_eq_mul, ih k (Finset.mem_range.mp hk), mul_assoc]
      rw [hsum]; ring
    rw [hlhs] at hsh
    exact mul_left_cancel₀ hζ1
      (by linear_combination hsh - Polynomial.twistedEulerPoly_recurrence hζ1 n x)

/-- Moment specialization of `fermionicIntegral_padicQPow_mul_add_pow` at $x = 0$:
$\int_{\mathbb{Z}_p} \zeta^y y^n \, d\mu_{-1}(y) = E_{n,\zeta}$. -/
theorem fermionicIntegral_padicQPow_mul_pow (hp2 : p ≠ 2) {ζ : K}
    (hζ : ζ ∈ primePowRoots p K) (n : ℕ) :
    fermionicIntegral p hp2 (K := K)
        ⟨fun y : ℤ_[p] ↦ padicQPow p ζ (norm_sub_one_lt_one_of_mem_primePowRoots hζ) y *
            (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n,
          (padicQPow p ζ _).continuous.mul
            (((continuous_algebraMap ℚ_[p] K).comp isEmbedding_coe_ringHom.continuous).pow n)⟩ =
      Polynomial.twistedEulerNumber ζ n := by
  have h := fermionicIntegral_padicQPow_mul_add_pow hp2 hζ (0 : K) n
  rw [Polynomial.eval_zero_twistedEulerPoly] at h
  refine (congrArg (fermionicIntegral p hp2 (K := K)) (ContinuousMap.ext fun y ↦ ?_)).trans h
  change padicQPow p ζ _ y * (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n =
    padicQPow p ζ _ y * (0 + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n
  rw [zero_add]

/-- $p$-adic connection between $\mathcal{A}_{n,\chi,\zeta}(-1)$ and `Polynomial.twistedEulerPoly`
for $\zeta \in \mathcal{T}_p$. -/
theorem twistedEulerian_neg_one_eq_sum_twistedEulerPoly_of_mem_primePowRoots (hp2 : p ≠ 2)
    (hd : Odd d) (hcop : Nat.Coprime d p) (χ : DirichletCharacter K d) {ζ : K}
    (hζ : ζ ∈ primePowRoots p K) (n : ℕ) :
    DirichletCharacter.twistedEulerian χ n ζ (-1) = (-2 * (d : K)) ^ n * ∑ a ∈ Finset.range d,
      (-1 : K) ^ a * χ a * ζ ^ a *
        (Polynomial.twistedEulerPoly (ζ ^ d) n).eval ((a : K) / (d : K)) := by
  have h16 := twistedEulerian_neg_one_eq_sum_fermionicIntegral hp2 hd hcop χ hζ n
  have hsum : (∑ a ∈ Finset.range d, (-1 : K) ^ a * χ a * ζ ^ a *
        fermionicIntegral p hp2 (K := K)
          ⟨fun x : ℤ_[p] ↦ ((a : K) / (d : K) + algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n *
              padicQPow p (ζ ^ d)
                (norm_sub_one_lt_one_of_mem_primePowRoots (pow_mem_primePowRoots hζ d)) x,
            continuous_sliceTwistPow d hζ a n⟩) =
      ∑ a ∈ Finset.range d, (-1 : K) ^ a * χ a * ζ ^ a *
        (Polynomial.twistedEulerPoly (ζ ^ d) n).eval ((a : K) / (d : K)) := by
    refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
    refine (congrArg (fermionicIntegral p hp2 (K := K)) (ContinuousMap.ext fun x ↦ ?_)).trans
      (fermionicIntegral_padicQPow_mul_add_pow hp2 (pow_mem_primePowRoots hζ d)
        ((a : K) / (d : K)) n)
    exact mul_comm _ _
  rw [hsum] at h16
  have hmul := congrArg ((-2 : K) ^ n * ·) h16
  rw [← mul_assoc, show (-2 : K) ^ n * ((-1 : K) ^ n / (2 : K) ^ n) = 1 by
      rw [neg_eq_neg_one_mul (2 : K), mul_pow]
      field_simp [pow_ne_zero n (two_ne_zero : (2 : K) ≠ 0)]
      rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow],
    one_mul, ← mul_assoc, ← mul_pow] at hmul
  exact hmul
end MultiplicationAndTwistedEuler

end PadicInt

namespace DirichletCharacter

open _root_.DirichletCharacter

private lemma rescale_C_eq {R : Type*} [CommSemiring R] (c a : R) :
    PowerSeries.rescale c (PowerSeries.C a) = PowerSeries.C a := by
  ext (_ | _) <;> simp [PowerSeries.coeff_rescale]

/-- Polymorphic algebraic identity expressing $\mathcal{A}_{n,\chi,\zeta}(-1)$ in terms of
`Polynomial.twistedEulerPoly` over any characteristic-zero field $K$ when $\zeta^d + 1 \ne 0$. -/
theorem twistedEulerian_neg_one_eq_sum_twistedEulerPoly {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : _root_.Odd d) (χ : DirichletCharacter K d) {ζ : K} (hζd : ζ ^ d + 1 ≠ 0)
    (n : ℕ) :
    twistedEulerian χ n ζ (-1) = (-2 * (d : K)) ^ n * ∑ a ∈ Finset.range d,
      (-1 : K) ^ a * χ a * ζ ^ a *
        (Polynomial.twistedEulerPoly (ζ ^ d) n).eval ((a : K) / (d : K)) := by
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  set c : K := -2 * (d : K)
  let D : K⟦X⟧ := PowerSeries.C (ζ ^ d) * PowerSeries.exp K + 1
  have hD0 : PowerSeries.constantCoeff D ≠ 0 := by simpa [D] using hζd
  have hD0' : PowerSeries.constantCoeff (PowerSeries.rescale c D) ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff]
  have hinv : PowerSeries.rescale c D⁻¹ = (PowerSeries.rescale c D)⁻¹ :=
    (PowerSeries.eq_inv_iff_mul_eq_one hD0').mpr
      (by rw [← map_mul, PowerSeries.inv_mul_cancel D hD0, map_one])
  have hser : twistedEulerianGenSeries (1 : K) ζ χ =
      ∑ a ∈ Finset.range d, PowerSeries.C ((-1 : K) ^ a * χ a * ζ ^ a) *
        PowerSeries.rescale c (PowerSeries.mk fun m ↦
          (Polynomial.twistedEulerPoly (ζ ^ d) m).eval ((a : K) / (d : K)) / (m.factorial : K)) :=
    by
    rw [twistedEulerianGenSeries_def, QAnalogue.qInt_one_left, Nat.cast_ofNat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Polynomial.mk_eval_twistedEulerPoly_div_factorial, Polynomial.twistedEulerNumberSeries_def,
      (PowerSeries.rescale c).map_mul, (PowerSeries.rescale c).map_mul, rescale_C_eq, hinv,
      PowerSeries.rescale_rescale]
    simp only [D, c, one_pow, mul_one, one_add_one_eq_two, map_add, map_mul, map_one,
      rescale_C_eq, show (a : K) / (d : K) * (-2 * (d : K)) = -(a : K) * 2 by field_simp [hd0],
      show -(d : K) * 2 = -2 * (d : K) by ring]
    ring
  rw [twistedEulerian_neg_eq_factorial_mul_coeff, hser, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
end DirichletCharacter

end Papers.arxiv_1208_0589

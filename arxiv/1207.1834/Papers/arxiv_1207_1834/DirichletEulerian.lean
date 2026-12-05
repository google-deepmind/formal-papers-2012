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

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_1207_1834.Eulerian
public import Papers.arxiv_1207_1834.EulerianLFunction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Algebraic Dirichlet-Type Eulerian Evaluations, Formal EGF, and Complex Bridges

This module develops the algebraic theory of Dirichlet-type Eulerian evaluations
$\mathcal{A}_{n,\chi}(-q)$ over an arbitrary field $K$, their trivial-character ($d = 1$)
specialization to classical Frobenius–Eulerian polynomials $\mathcal{A}_n(-q)$, their formal
exponential generating function identities in $K\llbracket X \rrbracket$, and their bridges to
iterated derivatives of complex generating functions and negative-integer values of Eulerian
$L$-functions in `EulerianLFunction`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1207_1834.eulerianEval`,
  `Papers.arxiv_1207_1834.printedEulerianEval`,
  `Papers.arxiv_1207_1834.eulerianEval_def`,
  `Papers.arxiv_1207_1834.printedEulerianEval_def`,
  `Papers.arxiv_1207_1834.printedEulerianEval_eq_sq_mul`: algebraic Witt-consistent and
  printed ($q^2$-scaled) Dirichlet-type Eulerian evaluations and their scaling relation.
* `Papers.arxiv_1207_1834.eulerianEval_one_eq_eval_frobeniusEulerian`: specialization of
  `eulerianEval` at modulus $d = 1$ and $\chi = 1$ to `(frobeniusEulerian K n).eval (-q)`.
* `Papers.arxiv_1207_1834.mk_eulerianEval_div_factorial`,
  `Papers.arxiv_1207_1834.mk_printedEulerianEval_div_factorial`: formal exponential generating
  function identities over any characteristic-zero field $K$ when $1 + q^d \neq 0$.
* `Papers.arxiv_1207_1834.iteratedDeriv_eulerianGenFun_zero_eq_eulerianEval`,
  `Papers.arxiv_1207_1834.iteratedDeriv_printedEulerianGenFun_zero_eq_printedEulerianEval`,
  `Papers.arxiv_1207_1834.iteratedDeriv_eulerianGenFun_zero_eq_of_one_lt_norm`,
  `Papers.arxiv_1207_1834.iteratedDeriv_printedEulerianGenFun_zero_eq_of_one_lt_norm`: complex
  generating-function derivative bridges whenever $1 + q^d \neq 0$ and for $1 < \|q\|$.
* `Papers.arxiv_1207_1834.eulerianL_neg_nat_eq_eulerianEval`,
  `Papers.arxiv_1207_1834.printedEulerianL_neg_nat_eq_printedEulerianEval`,
  `Papers.arxiv_1207_1834.eulerianL_neg_nat_eulerianEval`,
  `Papers.arxiv_1207_1834.printedEulerianL_neg_nat_printedEulerianEval`: negative-integer
  interpolation of `eulerianL` and `printedEulerianL` in terms of algebraic evaluations for odd
  $d$, $1 < \|q\|$, and $0 < n \lor 1 < d$.

## Source correspondence

* `main.tex` (`arXiv:1207.1834v1`):
  - Section 2, Definition 1 / Eq. (13) (`main.tex:507–525`): `eulerianEval`,
    `printedEulerianEval`, `mk_eulerianEval_div_factorial`,
    `mk_printedEulerianEval_div_factorial`,
    `iteratedDeriv_eulerianGenFun_zero_eq_eulerianEval`,
    `iteratedDeriv_printedEulerianGenFun_zero_eq_printedEulerianEval` (both the printed
    $q^{d - l + 1}$ weight and the $p$-adic-consistent $q^{d - 1 - l}$ weight are formalized and
    linked by `printedEulerianEval_eq_sq_mul`).
  - Section 3, Theorem 3.1 (`main.tex:737–751`): `eulerianL_neg_nat_eq_eulerianEval`,
    `printedEulerianL_neg_nat_eq_printedEulerianEval`, `eulerianL_neg_nat_eulerianEval`,
    `printedEulerianL_neg_nat_printedEulerianEval`.
-/

public section

namespace Papers.arxiv_1207_1834

open Filter
open scoped PowerSeries Topology

/-! ### 1. Algebraic Dirichlet-type Eulerian evaluations -/

section AlgebraicEval

variable {K : Type*} [Field K] {d : ℕ}

/-- Algebraic Witt-consistent Dirichlet-type Eulerian evaluation
$\mathcal{A}_{n,\chi}(-q) \in K$ attached to $\chi : (\mathbb{Z}/d\mathbb{Z}) \to K$ and
$q \in K$. -/
noncomputable def eulerianEval (χ : DirichletCharacter K d) (q : K) (n : ℕ) : K :=
  (1 + q) ^ (n + 1) / (1 + q ^ d) *
    ∑ l ∈ Finset.range d, (-1 : K) ^ l * q ^ (d - 1 - l) * χ l *
      ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (-(l : K)) ^ (n - k) *
        ((d : K) / (1 + q ^ d)) ^ k * (frobeniusEulerian K k).eval (-q ^ d)

/-- Algebraic printed ($q^2$-scaled) Dirichlet-type Eulerian evaluation
$\mathcal{A}_{n,\chi}^{\mathrm{pr}}(-q) \in K$, carrying $q^{d - l + 1}$ in place of
$q^{d - 1 - l}$. -/
noncomputable def printedEulerianEval (χ : DirichletCharacter K d) (q : K) (n : ℕ) : K :=
  (1 + q) ^ (n + 1) / (1 + q ^ d) *
    ∑ l ∈ Finset.range d, (-1 : K) ^ l * q ^ (d - l + 1) * χ l *
      ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (-(l : K)) ^ (n - k) *
        ((d : K) / (1 + q ^ d)) ^ k * (frobeniusEulerian K k).eval (-q ^ d)

/-- Definitional unfolding of `eulerianEval`. -/
theorem eulerianEval_def (χ : DirichletCharacter K d) (q : K) (n : ℕ) :
    eulerianEval χ q n = (1 + q) ^ (n + 1) / (1 + q ^ d) *
      ∑ l ∈ Finset.range d, (-1 : K) ^ l * q ^ (d - 1 - l) * χ l *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (-(l : K)) ^ (n - k) *
          ((d : K) / (1 + q ^ d)) ^ k * (frobeniusEulerian K k).eval (-q ^ d) := by
  unfold eulerianEval; rfl

/-- Definitional unfolding of `printedEulerianEval`. -/
theorem printedEulerianEval_def (χ : DirichletCharacter K d) (q : K) (n : ℕ) :
    printedEulerianEval χ q n = (1 + q) ^ (n + 1) / (1 + q ^ d) *
      ∑ l ∈ Finset.range d, (-1 : K) ^ l * q ^ (d - l + 1) * χ l *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (-(l : K)) ^ (n - k) *
          ((d : K) / (1 + q ^ d)) ^ k * (frobeniusEulerian K k).eval (-q ^ d) := by
  unfold printedEulerianEval; rfl

/-- For every modulus $d$ (including $d = 0$), `printedEulerianEval` equals $q^2$ times
`eulerianEval`. -/
theorem printedEulerianEval_eq_sq_mul (χ : DirichletCharacter K d) (q : K) (n : ℕ) :
    printedEulerianEval χ q n = q ^ 2 * eulerianEval χ q n := by
  rw [printedEulerianEval_def, eulerianEval_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [show d - l + 1 = 2 + (d - 1 - l) by have := Finset.mem_range.mp hl; omega, pow_add]; ring

/-- Trivial-character specialization: at modulus $d = 1$ and $\chi = 1$, `eulerianEval` recovers
$\mathcal{A}_n(-q)$ whenever $1 + q \neq 0$. -/
theorem eulerianEval_one_eq_eval_frobeniusEulerian {q : K} (hq : 1 + q ≠ 0) (n : ℕ) :
    eulerianEval (1 : DirichletCharacter K 1) q n =
      (frobeniusEulerian K n).eval (-q) := by
  rw [eulerianEval_def, Finset.sum_range_one]
  have h10 : (1 : DirichletCharacter K 1) (0 : ℕ) = 1 := by
    rw [Nat.cast_zero, Subsingleton.elim (0 : ZMod 1) 1, map_one]
  rw [h10, pow_one, pow_zero, pow_zero, one_mul, one_mul, one_mul, Finset.sum_range_succ,
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Nat.cast_zero, neg_zero, zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)),
        mul_zero, zero_mul, zero_mul],
    zero_add, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, one_mul, one_div,
    inv_pow, pow_succ', ← mul_assoc]
  have hq_pow : (1 + q) ^ n ≠ 0 := pow_ne_zero n hq; field_simp [hq, hq_pow]

end AlgebraicEval

/-! ### 2. Formal exponential generating functions -/

section FormalEGF

variable {K : Type*} [Field K] [CharZero K] {d : ℕ}

omit [CharZero K] in
private lemma rescale_C_eq (c a : K) :
    PowerSeries.rescale c (PowerSeries.C a) = PowerSeries.C a := by ext n; cases n <;> simp

omit [CharZero K] in
private lemma rescale_inv_eq {a : K} {f : K⟦X⟧} (hf : PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.rescale a f⁻¹ = (PowerSeries.rescale a f)⁻¹ := by
  have hconst : PowerSeries.constantCoeff (PowerSeries.rescale a f) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hf
  rw [← one_mul (PowerSeries.rescale a f)⁻¹, PowerSeries.eq_mul_inv_iff_mul_eq hconst,
    mul_comm, ← map_mul, PowerSeries.mul_inv_cancel f hf, map_one]

/-- **Formal exponential generating function identity** for `eulerianEval` over any
characteristic-zero field $K$ when $1 + q^d \neq 0$. -/
theorem mk_eulerianEval_div_factorial (χ : DirichletCharacter K d) {q : K} (hqd : 1 + q ^ d ≠ 0) :
    PowerSeries.mk (fun n ↦ eulerianEval χ q n / (n.factorial : K)) =
      PowerSeries.C (QAnalogue.qInt q 2) * ∑ l ∈ Finset.range d,
        PowerSeries.C ((-1 : K) ^ l * q ^ (d - 1 - l) * χ l) *
          PowerSeries.rescale (-(l : K) * (1 + q)) (PowerSeries.exp K) *
          (PowerSeries.rescale (-(d : K) * (1 + q)) (PowerSeries.exp K) +
            PowerSeries.C (q ^ d))⁻¹ := by
  set c : K := (d : K) * (1 + q) / (1 + q ^ d)
  set D : K⟦X⟧ := PowerSeries.rescale (-q ^ d - 1) (PowerSeries.exp K) - PowerSeries.C (-q ^ d)
  have h1x : 1 - (-q ^ d) ≠ 0 := by rwa [sub_neg_eq_add]
  have hD0 : PowerSeries.constantCoeff D ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.coeff_rescale,
      pow_zero, one_mul, PowerSeries.coeff_exp, Nat.factorial_zero, Nat.cast_one, div_one,
      map_one, PowerSeries.coeff_C, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact h1x
  have hresD : PowerSeries.rescale c D =
      PowerSeries.rescale (-(d : K) * (1 + q)) (PowerSeries.exp K) + PowerSeries.C (q ^ d) := by
    simp only [D, map_sub, PowerSeries.rescale_rescale, rescale_C_eq]
    rw [show (-q ^ d - 1) * c = -(d : K) * (1 + q) by
        dsimp only [c]; rw [show -q ^ d - 1 = -(1 + q ^ d) by ring, neg_mul,
          mul_div_cancel₀ _ hqd]; ring, map_neg, sub_neg_eq_add]
  have hinv_eq :
      (PowerSeries.rescale (-(d : K) * (1 + q)) (PowerSeries.exp K) + PowerSeries.C (q ^ d))⁻¹ =
        PowerSeries.C (1 + q ^ d)⁻¹ *
          PowerSeries.rescale c (frobeniusEulerianEGF (-q ^ d)) := by
    rw [frobeniusEulerianEGF_eq_mul_inv h1x, map_mul, rescale_C_eq, sub_neg_eq_add,
      rescale_inv_eq hD0, hresD, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hqd, map_one, one_mul]
  ext n
  have hlhs_rw : eulerianEval χ q n / (n.factorial : K) =
      (1 + q) * ∑ l ∈ Finset.range d, ((n.factorial : K)⁻¹ * ((1 + q) ^ n / (1 + q ^ d)) *
        ((-1 : K) ^ l * q ^ (d - 1 - l) * χ l) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (-(l : K)) ^ (n - k) *
          ((d : K) / (1 + q ^ d)) ^ k * (frobeniusEulerian K k).eval (-q ^ d)) := by
    rw [eulerianEval_def, div_eq_mul_inv _ (n.factorial : K), mul_comm _ (n.factorial : K)⁻¹,
      ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [pow_succ']; ring
  rw [PowerSeries.coeff_mk, QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one,
    PowerSeries.coeff_C_mul, map_sum, hlhs_rw]
  refine congrArg ((1 + q) * ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
  set E₁ : K⟦X⟧ := PowerSeries.rescale (-(l : K) * (1 + q)) (PowerSeries.exp K)
  set E₂ : K⟦X⟧ := PowerSeries.rescale c (frobeniusEulerianEGF (-q ^ d))
  have hcommC : PowerSeries.C ((-1 : K) ^ l * q ^ (d - 1 - l) * χ l) * E₁ *
      (PowerSeries.C (1 + q ^ d)⁻¹ * E₂) =
      PowerSeries.C (((-1 : K) ^ l * q ^ (d - 1 - l) * χ l) * (1 + q ^ d)⁻¹) * (E₂ * E₁) := by
    rw [show PowerSeries.C ((-1 : K) ^ l * q ^ (d - 1 - l) * χ l) * E₁ *
          (PowerSeries.C (1 + q ^ d)⁻¹ * E₂) =
        (PowerSeries.C ((-1 : K) ^ l * q ^ (d - 1 - l) * χ l) *
          PowerSeries.C (1 + q ^ d)⁻¹) * (E₂ * E₁) by ring, ← map_mul]
  rw [hinv_eq, hcommC, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k i ↦ PowerSeries.coeff k E₂ * PowerSeries.coeff i E₁)]
  have hinner : ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k E₂ * PowerSeries.coeff (n - k) E₁ =
      (n.factorial : K)⁻¹ * (1 + q) ^ n * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (-(l : K)) ^ (n - k) * ((d : K) / (1 + q ^ d)) ^ k *
          (frobeniusEulerian K k).eval (-q ^ d) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [E₁, E₂]
    rw [PowerSeries.coeff_rescale, coeff_frobeniusEulerianEGF, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, one_div, map_inv₀, map_inv₀, map_natCast, map_natCast]
    have hchoose : (n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K) =
        (n.factorial : K) := mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hfac : (k.factorial : K)⁻¹ * ((n - k).factorial : K)⁻¹ =
        (n.factorial : K)⁻¹ * (n.choose k : K) := by
      have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hnk_ne : ((n - k).factorial : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
      have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      apply mul_right_cancel₀ (mul_ne_zero hk_ne hnk_ne)
      calc (k.factorial : K)⁻¹ * ((n - k).factorial : K)⁻¹ *
            ((k.factorial : K) * ((n - k).factorial : K))
          = 1 := by rw [← mul_inv, inv_mul_cancel₀ (mul_ne_zero hk_ne hnk_ne)]
        _ = (n.factorial : K)⁻¹ * (n.factorial : K) := (inv_mul_cancel₀ hn_ne).symm
        _ = (n.factorial : K)⁻¹ * (n.choose k : K) *
            ((k.factorial : K) * ((n - k).factorial : K)) := by rw [← hchoose]; ring
    have hpow : c ^ k * (-(l : K) * (1 + q)) ^ (n - k) =
        (1 + q) ^ n * (-(l : K)) ^ (n - k) * ((d : K) / (1 + q ^ d)) ^ k := by
      dsimp only [c]
      rw [show (d : K) * (1 + q) / (1 + q ^ d) = ((d : K) / (1 + q ^ d)) * (1 + q) by ring,
        mul_pow, mul_pow, show (1 + q) ^ n = (1 + q) ^ k * (1 + q) ^ (n - k) by
        rw [← pow_add, Nat.add_sub_of_le hkn]]; ring
    rw [show (c ^ k * ((k.factorial : K)⁻¹ * (frobeniusEulerian K k).eval (-q ^ d))) *
          ((-(l : K) * (1 + q)) ^ (n - k) * ((n - k).factorial : K)⁻¹) =
        ((k.factorial : K)⁻¹ * ((n - k).factorial : K)⁻¹) *
          (c ^ k * (-(l : K) * (1 + q)) ^ (n - k)) *
          (frobeniusEulerian K k).eval (-q ^ d) by ring, hfac, hpow]; ring
  rw [hinner, div_eq_mul_inv]; ring

/-- **Formal exponential generating function identity** for `printedEulerianEval` over any
characteristic-zero field $K$ when $1 + q^d \neq 0$. -/
theorem mk_printedEulerianEval_div_factorial (χ : DirichletCharacter K d) {q : K}
    (hqd : 1 + q ^ d ≠ 0) :
    PowerSeries.mk (fun n ↦ printedEulerianEval χ q n / (n.factorial : K)) =
      PowerSeries.C (QAnalogue.qInt q 2) * ∑ l ∈ Finset.range d,
        PowerSeries.C ((-1 : K) ^ l * q ^ (d - l + 1) * χ l) *
          PowerSeries.rescale (-(l : K) * (1 + q)) (PowerSeries.exp K) *
          (PowerSeries.rescale (-(d : K) * (1 + q)) (PowerSeries.exp K) +
            PowerSeries.C (q ^ d))⁻¹ := by
  have hmk : PowerSeries.mk (fun n ↦ printedEulerianEval χ q n / (n.factorial : K)) =
      PowerSeries.C (q ^ 2) *
        PowerSeries.mk (fun n ↦ eulerianEval χ q n / (n.factorial : K)) := by
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      printedEulerianEval_eq_sq_mul, mul_div_assoc]
  rw [hmk, mk_eulerianEval_div_factorial χ hqd, ← mul_assoc,
    mul_comm (PowerSeries.C (q ^ 2)) (PowerSeries.C (QAnalogue.qInt q 2)), mul_assoc,
    Finset.mul_sum]
  refine congrArg (PowerSeries.C (QAnalogue.qInt q 2) * ·) (Finset.sum_congr rfl fun l hl ↦ ?_)
  rw [show d - l + 1 = 2 + (d - 1 - l) by have := Finset.mem_range.mp hl; omega,
    pow_add, ← mul_assoc, ← mul_assoc, ← map_mul,
    show q ^ 2 * ((-1 : K) ^ l * q ^ (d - 1 - l) * χ l) =
      (-1 : K) ^ l * (q ^ 2 * q ^ (d - 1 - l)) * χ l by ring]

end FormalEGF

/-! ### 3. Complex generating-function derivative and $L$-function bridges -/

section ComplexBridge

private lemma iteratedDeriv_cexp_const_mul (c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ ↦ Complex.exp (c * t)) 0 = c ^ k := by
  have hexp : ∀ m : ℕ, iteratedDeriv m Complex.exp = Complex.exp := fun m ↦ by
    induction m with
    | zero => exact iteratedDeriv_zero
    | succ m ih => rw [iteratedDeriv_succ, ih, Complex.deriv_exp]
  rw [congrFun (iteratedDeriv_comp_const_mul (Complex.contDiff_exp (n := k)) c) 0, hexp k,
    mul_zero, Complex.exp_zero, mul_one]

private lemma iteratedDeriv_quotient_frobeniusEulerian {d : ℕ} {q : ℂ} (hqd : 1 + q ^ d ≠ 0)
    (k : ℕ) :
    iteratedDeriv k (fun t : ℂ ↦ (1 + q ^ d) / (Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d))
        0 =
      ((d : ℂ) * (1 + q) / (1 + q ^ d)) ^ k *
        (frobeniusEulerian ℂ k).eval (-q ^ d) := by
  set α : ℂ := (d : ℂ) * (1 + q) / (1 + q ^ d)
  set K_fn : ℂ → ℂ := fun t ↦ (1 + q ^ d) / (Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d)
  rcases eq_or_ne α 0 with hα0 | hα
  · have hdq0 : (d : ℂ) * (1 + q) = 0 := (div_eq_zero_iff.mp hα0).resolve_right hqd
    have hconst : K_fn = fun _ ↦ (1 : ℂ) := by
      ext t; dsimp only [K_fn]
      rw [show -(d : ℂ) * (1 + q) * t = -((d : ℂ) * (1 + q)) * t by ring, hdq0, neg_zero,
        zero_mul, Complex.exp_zero, div_self hqd]
    rw [hconst, hα0]; cases k <;> simp [iteratedDeriv_const]
  · let b : ℕ → ℂ := fun m ↦ α⁻¹ ^ m * iteratedDeriv m K_fn 0
    have hden0 : Complex.exp (-(d : ℂ) * (1 + q) * (0 : ℂ)) + q ^ d ≠ 0 := by
      simpa only [mul_zero, Complex.exp_zero] using hqd
    have hK_cd : ∀ m : ℕ, ContDiffAt ℂ m K_fn 0 := fun m ↦ contDiffAt_const.div
      (((Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt.add
        contDiffAt_const).of_le le_top) hden0
    have hev : (fun t : ℂ ↦ K_fn t * (q ^ d + Complex.exp (-(d : ℂ) * (1 + q) * t))) =ᶠ[𝓝 0]
        (fun _ ↦ 1 + q ^ d) := by
      filter_upwards [(((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).add
        continuous_const).continuousAt).eventually_ne hden0] with t ht
      rw [add_comm (q ^ d)]; exact div_mul_cancel₀ _ ht
    have hrec : ∀ m ≤ k,
        (∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * (-q ^ d - 1) ^ (m - j) * b j) -
          (-q ^ d) * b m = if m = 0 then 1 - (-q ^ d) else 0 := fun m _ ↦ by
      have hf_cd :
          ContDiffAt ℂ m (fun t : ℂ ↦ q ^ d + Complex.exp (-(d : ℂ) * (1 + q) * t)) 0 :=
        (contDiffAt_const.add
          (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt).of_le le_top
      have h2 := iteratedDeriv_fun_mul (hK_cd m) hf_cd
      rw [Filter.EventuallyEq.iteratedDeriv_eq m hev, Finset.sum_range_succ,
        show (m.choose m : ℂ) * iteratedDeriv m K_fn 0 *
          iteratedDeriv (m - m) (fun t ↦ q ^ d + Complex.exp (-(d : ℂ) * (1 + q) * t)) 0 =
          (1 + q ^ d) * iteratedDeriv m K_fn 0 by simp; ring] at h2
      have hinit : ∑ j ∈ Finset.range m, (m.choose j : ℂ) * iteratedDeriv j K_fn 0 *
            iteratedDeriv (m - j) (fun t ↦ q ^ d + Complex.exp (-(d : ℂ) * (1 + q) * t)) 0 =
          ∑ j ∈ Finset.range m,
            (m.choose j : ℂ) * (-(d : ℂ) * (1 + q)) ^ (m - j) * iteratedDeriv j K_fn 0 :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [iteratedDeriv_const_add (Nat.sub_pos_of_lt (Finset.mem_range.mp hj)),
            iteratedDeriv_cexp_const_mul (-(d : ℂ) * (1 + q)) (m - j)]; ring
      rw [hinit] at h2
      have h2' : (∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℂ) * (-(d : ℂ) * (1 + q)) ^ (m - j) * iteratedDeriv j K_fn 0) +
          q ^ d * iteratedDeriv m K_fn 0 = iteratedDeriv m (fun _ : ℂ ↦ 1 + q ^ d) 0 := by
        rw [Finset.sum_range_succ]; simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self,
          pow_zero, mul_one, one_mul]; linear_combination -h2
      have hscaled := congrArg (α⁻¹ ^ m * ·) h2'
      rw [mul_add, Finset.mul_sum] at hscaled
      have hsum_eq : ∑ j ∈ Finset.range (m + 1), α⁻¹ ^ m * ((m.choose j : ℂ) *
            (-(d : ℂ) * (1 + q)) ^ (m - j) * iteratedDeriv j K_fn 0) =
          ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * (-q ^ d - 1) ^ (m - j) * b j :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hα1 : α⁻¹ * (-(d : ℂ) * (1 + q)) = -q ^ d - 1 := by
            have hnum : (d : ℂ) * (1 + q) ≠ 0 := fun h0 ↦ hα (by simp only [α, h0, zero_div])
            dsimp only [α]
            rw [inv_div, show -(d : ℂ) * (1 + q) = -((d : ℂ) * (1 + q)) by ring, mul_neg,
              div_mul_cancel₀ _ hnum]; ring
          have hpow : α⁻¹ ^ m * (-(d : ℂ) * (1 + q)) ^ (m - j) =
              (-q ^ d - 1) ^ (m - j) * α⁻¹ ^ j := by
            rw [show α⁻¹ ^ m = α⁻¹ ^ (m - j) * α⁻¹ ^ j by rw [← pow_add, Nat.sub_add_cancel hjm],
              mul_right_comm, ← mul_pow, hα1]
          dsimp only [b]
          rw [show α⁻¹ ^ m * ((m.choose j : ℂ) * (-(d : ℂ) * (1 + q)) ^ (m - j) *
                iteratedDeriv j K_fn 0) =
              (m.choose j : ℂ) * (α⁻¹ ^ m * (-(d : ℂ) * (1 + q)) ^ (m - j)) *
                iteratedDeriv j K_fn 0 by ring, hpow]; ring
      have hrhs_eq : α⁻¹ ^ m * iteratedDeriv m (fun _ : ℂ ↦ 1 + q ^ d) 0 =
          if m = 0 then 1 - (-q ^ d) else 0 := by
        cases m <;> simp [sub_neg_eq_add, iteratedDeriv_const]
      rw [hsum_eq, hrhs_eq] at hscaled; dsimp only [b]; linear_combination hscaled
    have hreg : IsLeftRegular (1 - (-q ^ d)) := by
      rw [sub_neg_eq_add]; exact (isUnit_iff_ne_zero.mpr hqd).isRegular.left
    have hbk := eq_eval_frobeniusEulerian_of_recurrence hreg hrec k (le_refl k)
    dsimp only [b] at hbk
    rw [← hbk, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hα, one_pow, one_mul]

/-- **Complex generating-function derivative bridge** (Witt-consistent form): whenever
$1 + q^d \neq 0$, `iteratedDeriv n (eulerianGenFun χ q) 0 = eulerianEval χ q n`. -/
theorem iteratedDeriv_eulerianGenFun_zero_eq_eulerianEval {d : ℕ} (χ : DirichletCharacter ℂ d)
    {q : ℂ} (hqd : 1 + q ^ d ≠ 0) (n : ℕ) :
    iteratedDeriv n (eulerianGenFun χ q) 0 = eulerianEval χ q n := by
  set K_fn : ℂ → ℂ := fun t ↦ (1 + q ^ d) / (Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d)
  have hden0 : Complex.exp (-(d : ℂ) * (1 + q) * (0 : ℂ)) + q ^ d ≠ 0 := by
    simpa only [mul_zero, Complex.exp_zero] using hqd
  have hK_cd : ContDiffAt ℂ n K_fn 0 := contDiffAt_const.div
    (((Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt.add
      contDiffAt_const).of_le le_top) hden0
  have hfun : eulerianGenFun χ q = fun t ↦ ((1 + q) / (1 + q ^ d)) *
      ∑ l ∈ Finset.range d, ((-1 : ℂ) ^ l * q ^ (d - 1 - l) * χ l) *
        (K_fn t * Complex.exp ((-(l : ℂ) * (1 + q)) * t)) := by
    ext t; rw [eulerianGenFun_def, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by dsimp only [K_fn]; field_simp [hqd]
  have hsum_deriv : ∀ s : Finset ℕ,
      (ContDiffAt ℂ n (fun t ↦ ∑ l ∈ s, ((-1 : ℂ) ^ l * q ^ (d - 1 - l) * χ l) *
          (K_fn t * Complex.exp ((-(l : ℂ) * (1 + q)) * t))) 0) ∧
      iteratedDeriv n (fun t ↦ ∑ l ∈ s, ((-1 : ℂ) ^ l * q ^ (d - 1 - l) * χ l) *
          (K_fn t * Complex.exp ((-(l : ℂ) * (1 + q)) * t))) 0 =
        ∑ l ∈ s, ((-1 : ℂ) ^ l * q ^ (d - 1 - l) * χ l) *
          iteratedDeriv n (fun t ↦ K_fn t * Complex.exp ((-(l : ℂ) * (1 + q)) * t)) 0 := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => refine ⟨by simpa using contDiffAt_const, by cases n <;> simp⟩
    | insert l s hl ih =>
      have hterm_cd : ContDiffAt ℂ n (fun t ↦ ((-1 : ℂ) ^ l * q ^ (d - 1 - l) * χ l) *
          (K_fn t * Complex.exp ((-(l : ℂ) * (1 + q)) * t))) 0 := contDiffAt_const.mul
        (hK_cd.mul ((Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt.of_le
          le_top))
      simp_rw [Finset.sum_insert hl]; refine ⟨hterm_cd.add ih.1, ?_⟩
      rw [iteratedDeriv_fun_add hterm_cd ih.1, iteratedDeriv_const_mul_field, ih.2]
  have hrhs_rw : eulerianEval χ q n = ((1 + q) / (1 + q ^ d)) *
      ∑ l ∈ Finset.range d, ((-1 : ℂ) ^ l * q ^ (d - 1 - l) * χ l) *
        ((1 + q) ^ n * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-(l : ℂ)) ^ (n - k) *
          ((d : ℂ) / (1 + q ^ d)) ^ k * (frobeniusEulerian ℂ k).eval (-q ^ d)) := by
    rw [eulerianEval_def, show (1 + q) ^ (n + 1) / (1 + q ^ d) =
        ((1 + q) / (1 + q ^ d)) * (1 + q) ^ n by rw [pow_succ']; ring, mul_assoc, Finset.mul_sum]
    exact congrArg (((1 + q) / (1 + q ^ d)) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hfun, iteratedDeriv_const_mul_field, (hsum_deriv (Finset.range d)).2, hrhs_rw]
  refine congrArg (((1 + q) / (1 + q ^ d)) * ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
  refine congrArg (((-1 : ℂ) ^ l * q ^ (d - 1 - l) * χ l) * ·) ?_
  have hexp_cd : ContDiffAt ℂ n (fun t : ℂ ↦ Complex.exp ((-(l : ℂ) * (1 + q)) * t)) 0 :=
    (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt.of_le le_top
  rw [iteratedDeriv_fun_mul hK_cd hexp_cd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [iteratedDeriv_quotient_frobeniusEulerian hqd k, iteratedDeriv_cexp_const_mul, mul_pow,
    show (d : ℂ) * (1 + q) / (1 + q ^ d) = ((d : ℂ) / (1 + q ^ d)) * (1 + q) by ring, mul_pow,
    show (1 + q : ℂ) ^ n = (1 + q) ^ k * (1 + q) ^ (n - k) by
      rw [← pow_add, Nat.add_sub_of_le hkn]]
  ring

/-- **Complex generating-function derivative bridge** (printed form): whenever $1 + q^d \neq 0$,
`iteratedDeriv n (printedEulerianGenFun χ q) 0 = printedEulerianEval χ q n`. -/
theorem iteratedDeriv_printedEulerianGenFun_zero_eq_printedEulerianEval {d : ℕ}
    (χ : DirichletCharacter ℂ d) {q : ℂ} (hqd : 1 + q ^ d ≠ 0) (n : ℕ) :
    iteratedDeriv n (printedEulerianGenFun χ q) 0 = printedEulerianEval χ q n := by
  rw [show printedEulerianGenFun χ q = fun t ↦ q ^ 2 * eulerianGenFun χ q t from
      funext (printedEulerianGenFun_eq_sq_mul χ q),
    iteratedDeriv_const_mul_field, iteratedDeriv_eulerianGenFun_zero_eq_eulerianEval χ hqd n,
    printedEulerianEval_eq_sq_mul]

private lemma one_add_pow_ne_zero_of_one_lt_norm {q : ℂ} (hq : 1 < ‖q‖) (d : ℕ) :
    1 + q ^ d ≠ 0 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · norm_num
  · intro h
    have hnorm : ‖q‖ ^ d = 1 := by
      rw [← norm_pow, show q ^ d = -1 by linear_combination h, norm_neg, norm_one]
    exact (one_lt_pow₀ hq hd0).ne' hnorm

/-- Specialization of `iteratedDeriv_eulerianGenFun_zero_eq_eulerianEval` to $\|q\| > 1$. -/
theorem iteratedDeriv_eulerianGenFun_zero_eq_of_one_lt_norm {d : ℕ} (χ : DirichletCharacter ℂ d)
    {q : ℂ} (hq : 1 < ‖q‖) (n : ℕ) :
    iteratedDeriv n (eulerianGenFun χ q) 0 = eulerianEval χ q n :=
  iteratedDeriv_eulerianGenFun_zero_eq_eulerianEval χ (one_add_pow_ne_zero_of_one_lt_norm hq d) n

/-- Specialization of `iteratedDeriv_printedEulerianGenFun_zero_eq_printedEulerianEval` to
$\|q\| > 1$. -/
theorem iteratedDeriv_printedEulerianGenFun_zero_eq_of_one_lt_norm {d : ℕ}
    (χ : DirichletCharacter ℂ d) {q : ℂ} (hq : 1 < ‖q‖) (n : ℕ) :
    iteratedDeriv n (printedEulerianGenFun χ q) 0 = printedEulerianEval χ q n :=
  iteratedDeriv_printedEulerianGenFun_zero_eq_printedEulerianEval χ
    (one_add_pow_ne_zero_of_one_lt_norm hq d) n

/-- Negative-integer interpolation $L_E(-n \mid \chi) = (-1)^n \mathcal{A}_{n,\chi}(-q)$ for odd
$d$, $\|q\| > 1$, and $0 < n \lor 1 < d$. -/
theorem eulerianL_neg_nat_eq_eulerianEval {d : ℕ} (χ : DirichletCharacter ℂ d) (hd : Odd d)
    {q : ℂ} (hq : 1 < ‖q‖) {n : ℕ} (hn : 0 < n ∨ 1 < d) :
    eulerianL χ q (-(n : ℂ)) = (-1 : ℂ) ^ n * eulerianEval χ q n := by
  rw [eulerianL_neg_nat_eq_neg_one_pow χ hd hq hn,
    iteratedDeriv_eulerianGenFun_zero_eq_of_one_lt_norm χ hq n]

/-- Negative-integer interpolation $L_E^{\mathrm{pr}}(-n \mid \chi) =
(-1)^n \mathcal{A}_{n,\chi}^{\mathrm{pr}}(-q)$ for odd $d$, $\|q\| > 1$, and
$0 < n \lor 1 < d$. -/
theorem printedEulerianL_neg_nat_eq_printedEulerianEval {d : ℕ} (χ : DirichletCharacter ℂ d)
    (hd : Odd d) {q : ℂ} (hq : 1 < ‖q‖) {n : ℕ} (hn : 0 < n ∨ 1 < d) :
    printedEulerianL χ q (-(n : ℂ)) = (-1 : ℂ) ^ n * printedEulerianEval χ q n := by
  rw [printedEulerianL_neg_nat_eq_neg_one_pow χ hd hq hn,
    iteratedDeriv_printedEulerianGenFun_zero_eq_of_one_lt_norm χ hq n]

/-- Parity-form negative-integer interpolation for `eulerianL` in terms of `eulerianEval`. -/
theorem eulerianL_neg_nat_eulerianEval {d : ℕ} (χ : DirichletCharacter ℂ d) (hd : Odd d)
    {q : ℂ} (hq : 1 < ‖q‖) {n : ℕ} (hn : 0 < n ∨ 1 < d) :
    eulerianL χ q (-(n : ℂ)) = if Odd n then -eulerianEval χ q n else eulerianEval χ q n := by
  rw [eulerianL_neg_nat χ hd hq hn, iteratedDeriv_eulerianGenFun_zero_eq_of_one_lt_norm χ hq]

/-- Parity-form negative-integer interpolation for `printedEulerianL` in terms of
`printedEulerianEval`. -/
theorem printedEulerianL_neg_nat_printedEulerianEval {d : ℕ} (χ : DirichletCharacter ℂ d)
    (hd : Odd d) {q : ℂ} (hq : 1 < ‖q‖) {n : ℕ} (hn : 0 < n ∨ 1 < d) :
    printedEulerianL χ q (-(n : ℂ)) =
      if Odd n then -printedEulerianEval χ q n else printedEulerianEval χ q n := by
  rw [printedEulerianL_neg_nat χ hd hq hn,
    iteratedDeriv_printedEulerianGenFun_zero_eq_of_one_lt_norm χ hq]

end ComplexBridge

end Papers.arxiv_1207_1834

end

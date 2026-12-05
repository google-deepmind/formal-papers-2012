module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Jolany, M. R. Darafsheh, R. Eizadi
   Alikelaye, "Generalizations of Poly-Bernoulli numbers and polynomials", arXiv:1212.3989,
   https://arxiv.org/abs/1212.3989. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.NegativeOrder
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import TauCeti.Algebra.Group.ForwardDiff

/-!
# Preliminaries on Generalized Poly-Bernoulli and Euler Polynomials

This module formalizes the polynomial and combinatorial foundations from Section 1 of
Hassan Jolany, M. R. Darafsheh, and R. Eizadi Alikelaye,
*Generalizations of poly-Bernoulli numbers and polynomials* (`arXiv:1212.3989`):

* integer-order poly-Bernoulli polynomials `polyBernoulliPoly` ($B_n^{(k)}(X) \in \mathbb{Q}[X]$)
  and real functions `polyBernoulliFun` ($B_n^{(k)}(t) \in \mathbb{R}$), together with Kaneko's
  positive- and negative-index Stirling formulas and the alternating-sum formula for Stirling
  numbers of the second kind;
* Luo--Qi--Debnath generalized Euler polynomials `genEulerPoly` ($E_n(X, a, b, c) \in
  \mathbb{R}[X]$) and `genEulerFun` ($E_n(x, a, b, c) \in \mathbb{R}$), difference equations at
  $a = 1, b = c$, and convergent exponential generating series;
* three-parameter generalized poly-Bernoulli polynomials `genPolyBernoulliPoly` /
  `genPolyBernoulliFun` ($B_n^{(k)}(x, a, b, c)$), two-parameter polynomials
  `genPolyBernoulliPoly2` / `genPolyBernoulliFun2` ($B_n^{(k)}(x, a, b)$), and generalized
  poly-Bernoulli numbers `genPolyBernoulliNum` ($B_n^{(k)}(a, b)$).

## Main declarations

- `Papers.arxiv_1212_3989.polyBernoulliPoly`, `Papers.arxiv_1212_3989.polyBernoulliFun`:
  integer-order poly-Bernoulli polynomials $B_n^{(k)}(t)$.
- `Papers.arxiv_1212_3989.prop1_stirlingSecond_eq`,
  `Papers.arxiv_1212_3989.prop1_polyBernoulli_nonneg`,
  `Papers.arxiv_1212_3989.prop1_polyBernoulli_neg`: Kaneko's formulas and Stirling alternating
  sum.
- `Papers.arxiv_1212_3989.genEulerSeries`, `Papers.arxiv_1212_3989.genEulerPoly`,
  `Papers.arxiv_1212_3989.genEulerFun`,
  `Papers.arxiv_1212_3989.genEulerFun_one_same_add_one_add`,
  `Papers.arxiv_1212_3989.hasSum_genEulerFun`: Luo--Qi--Debnath generalized Euler polynomials,
  difference relations, and convergent generating series.
- `Papers.arxiv_1212_3989.genPolyBernoulliSeries`,
  `Papers.arxiv_1212_3989.genPolyBernoulliPoly`, `Papers.arxiv_1212_3989.genPolyBernoulliFun`,
  `Papers.arxiv_1212_3989.genPolyBernoulliPoly2`,
  `Papers.arxiv_1212_3989.genPolyBernoulliFun2`,
  `Papers.arxiv_1212_3989.genPolyBernoulliNum`: generalized poly-Bernoulli numbers and
  polynomials.

## Source correspondence

- `main.tex` (`arXiv:1212.3989`), Section 1:
  - Equations (1)--(3): `genEulerFun_one_exp_exp_add_one`,
    `genEulerFun_one_exp_exp_add_one_add`, `genEulerFun_one_same_add_one_add`,
    `hasSum_genEulerFun`.
  - Definition 1: `polyBernoulliPoly`, `polyBernoulliFun`.
  - Proposition 1, Equations (5)--(7): `prop1_polyBernoulli_nonneg`, `prop1_polyBernoulli_neg`,
    `prop1_stirlingSecond_eq`.
  - Definition 2: `genPolyBernoulliNum`, `genPolyBernoulliPoly2`,
    `genPolyBernoulliFun2`, `genPolyBernoulliPoly`, `genPolyBernoulliFun`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1212_3989

open Finset Nat PowerSeries
open scoped Polynomial Real Topology fwdDiff

/-! ### Integer-Order Poly-Bernoulli Polynomials and Kaneko's Formulas -/

section PolyBernoulli

/-- The integer-order poly-Bernoulli polynomial
$B_n^{(k)}(X) = \sum_{m=0}^n \binom{n}{m} B_m^{(k)} X^{n-m} \in \mathbb{Q}[X]$ for
$k \in \mathbb{Z}$
and $n \in \mathbb{N}$. -/
noncomputable def polyBernoulliPoly (k : ℤ) (n : ℕ) : ℚ[X] :=
  ∑ m ∈ range (n + 1),
    Polynomial.monomial (n - m) ((n.choose m : ℚ) * Bernoulli.intPolyBernoulli k m)

/-- Definitional unfolding of `polyBernoulliPoly`. -/
theorem polyBernoulliPoly_def (k : ℤ) (n : ℕ) :
    polyBernoulliPoly k n =
      ∑ m ∈ range (n + 1),
        Polynomial.monomial (n - m) ((n.choose m : ℚ) * Bernoulli.intPolyBernoulli k m) :=
  rfl

/-- For every $k \in \mathbb{Z}$, $B_0^{(k)}(X) = 1$. -/
@[simp, grind =]
theorem polyBernoulliPoly_zero_right (k : ℤ) : polyBernoulliPoly k 0 = 1 := by
  simp [polyBernoulliPoly]

/-- At order $k = 0$, $B_n^{(0)}(X) = (X + 1)^n$. -/
@[simp, grind =]
theorem polyBernoulliPoly_zero_left (n : ℕ) :
    polyBernoulliPoly 0 n = (Polynomial.X + 1) ^ n := by
  rw [polyBernoulliPoly_def, add_comm Polynomial.X 1, add_pow]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Bernoulli.intPolyBernoulli_zero_left, mul_one, one_pow, one_mul,
    ← Polynomial.C_eq_natCast, mul_comm _ (Polynomial.C _), Polynomial.C_mul_X_pow_eq_monomial]

/-- Evaluating $B_n^{(k)}(X)$ at $0 \in \mathbb{Q}$ yields $B_n^{(k)}$. -/
@[simp, grind =]
theorem eval_polyBernoulliPoly_zero (k : ℤ) (n : ℕ) :
    (polyBernoulliPoly k n).eval 0 = Bernoulli.intPolyBernoulli k n := by
  rw [polyBernoulliPoly_def, Polynomial.eval_finsetSum, sum_range_succ,
    sum_eq_zero fun m hm ↦ by
      simp [Polynomial.eval_monomial, Nat.sub_ne_zero_of_lt (mem_range.mp hm)]]
  simp

/-- Over any commutative $\mathbb{Q}$-algebra $R$, evaluating $B_n^{(k)}(X)$ at $z \in R$ yields
$\sum_{m=0}^n \binom{n}{m} B_m^{(k)} z^{n-m}$. -/
@[simp, grind =]
theorem aeval_polyBernoulliPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℤ) (n : ℕ) (z : R) :
    Polynomial.aeval z (polyBernoulliPoly k n) =
      ∑ m ∈ range (n + 1),
        (n.choose m : R) * algebraMap ℚ R (Bernoulli.intPolyBernoulli k m) * z ^ (n - m) := by
  simp [polyBernoulliPoly_def, mul_assoc]

/-- At nonnegative integer order $k \in \mathbb{N}$, `polyBernoulliPoly (k : ℤ) n` coincides with
`Polynomial.polyBernoulli k n`. -/
@[simp, grind =]
theorem polyBernoulliPoly_natCast (k n : ℕ) :
    polyBernoulliPoly (k : ℤ) n = Polynomial.polyBernoulli k n := by
  rw [polyBernoulliPoly_def, Polynomial.polyBernoulli_def]
  exact sum_congr rfl fun m _ ↦ by rw [Bernoulli.intPolyBernoulli_natCast]

/-- At order $k = 1$, `polyBernoulliPoly 1 n` equals `(Polynomial.bernoulli n).comp (X + 1)`. -/
theorem polyBernoulliPoly_one_left (n : ℕ) :
    polyBernoulliPoly 1 n = (Polynomial.bernoulli n).comp (Polynomial.X + 1) := by
  simpa using (polyBernoulliPoly_natCast 1 n).trans (Polynomial.polyBernoulli_one_left n)

/-- Real evaluation $B_n^{(k)}(t)$ of the integer-order poly-Bernoulli polynomial at
$t \in \mathbb{R}$. -/
noncomputable def polyBernoulliFun (k : ℤ) (n : ℕ) (t : ℝ) : ℝ :=
  Polynomial.aeval t (polyBernoulliPoly k n)

/-- Definitional unfolding of `polyBernoulliFun`. -/
theorem polyBernoulliFun_def (k : ℤ) (n : ℕ) (t : ℝ) :
    polyBernoulliFun k n t = Polynomial.aeval t (polyBernoulliPoly k n) :=
  rfl

/-- Expansion of `polyBernoulliFun k n t` as a binomial sum. -/
theorem polyBernoulliFun_eq_sum (k : ℤ) (n : ℕ) (t : ℝ) :
    polyBernoulliFun k n t =
      ∑ m ∈ range (n + 1),
        (n.choose m : ℝ) * (Bernoulli.intPolyBernoulli k m : ℝ) * t ^ (n - m) := by
  simp [polyBernoulliFun_def]

/-- For every $k \in \mathbb{Z}$ and $t \in \mathbb{R}$, $B_0^{(k)}(t) = 1$. -/
@[simp, grind =]
theorem polyBernoulliFun_zero_right (k : ℤ) (t : ℝ) : polyBernoulliFun k 0 t = 1 := by
  simp [polyBernoulliFun_def]

/-- Evaluating $B_n^{(k)}(t)$ at $t = 0$ yields $B_n^{(k)}$. -/
@[simp, grind =]
theorem polyBernoulliFun_zero_point (k : ℤ) (n : ℕ) :
    polyBernoulliFun k n 0 = (Bernoulli.intPolyBernoulli k n : ℝ) := by
  rw [polyBernoulliFun_def, ← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map,
    eval_polyBernoulliPoly_zero]
  rfl

/-- At order $k = 0$, $B_n^{(0)}(t) = (t + 1)^n$. -/
@[simp, grind =]
theorem polyBernoulliFun_zero_left (n : ℕ) (t : ℝ) :
    polyBernoulliFun 0 n t = (t + 1) ^ n := by
  simp [polyBernoulliFun_def]

/-- At order $k = 1$, $B_n^{(1)}(t) = B_n(t + 1)$. -/
theorem polyBernoulliFun_one_left (n : ℕ) (t : ℝ) :
    polyBernoulliFun 1 n t = bernoulliFun n (t + 1) := by
  rw [polyBernoulliFun_def, polyBernoulliPoly_one_left, Polynomial.aeval_comp]
  simp [bernoulliFun_eq_aeval]

/-- Alternating binomial sum formula for Stirling numbers of the second kind:
$\genfrac\{\}{0pt}{}{n}{m} = \frac{(-1)^m}{m!} \sum_{l=0}^m (-1)^l \binom{m}{l} l^n$. -/
theorem prop1_stirlingSecond_eq (n m : ℕ) :
    (Nat.stirlingSecond n m : ℚ) =
      ((-1 : ℚ) ^ m / (m.factorial : ℚ)) *
        ∑ l ∈ range (m + 1), (-1 : ℚ) ^ l * (m.choose l : ℚ) * (l : ℚ) ^ n := by
  have h1 : Δ_[1]^[m] (fun t : ℚ ↦ t ^ n) 0 =
      (m.factorial : ℚ) * (Nat.stirlingSecond n m : ℚ) := by
    simpa using (TauCeti.fwdDiff_iter_pow_apply_zero (R := ℚ) m n)
  have h2 := TauCeti.neg_one_pow_mul_fwdDiff_iter_eq_alternating_sum
    (R := ℚ) m (fun t : ℚ ↦ t ^ n) 1 0
  simp only [zero_add, nsmul_eq_mul, mul_one] at h2
  have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hsq : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (Nat.stirlingSecond n m : ℚ)
      = ((-1 : ℚ) ^ m / (m.factorial : ℚ)) *
          ((-1 : ℚ) ^ m * ((m.factorial : ℚ) * (Nat.stirlingSecond n m : ℚ))) := by
        rw [div_mul_eq_mul_div, ← mul_assoc ((-1 : ℚ) ^ m), hsq, one_mul,
          mul_div_cancel_left₀ _ hm]
    _ = ((-1 : ℚ) ^ m / (m.factorial : ℚ)) *
          ∑ l ∈ range (m + 1), (-1 : ℚ) ^ l * (m.choose l : ℚ) * (l : ℚ) ^ n := by
        rw [← h1, h2]

/-- Kaneko's positive-index formula for poly-Bernoulli numbers ($k \in \mathbb{N}$):
$B_n^{(k)} = (-1)^n \sum_{m=1}^{n+1} \frac{(-1)^{m-1} (m - 1)!
\genfrac\{\}{0pt}{}{n}{m-1}}{m^k}$. -/
theorem prop1_polyBernoulli_nonneg (k n : ℕ) :
    Bernoulli.intPolyBernoulli (k : ℤ) n =
      (-1 : ℚ) ^ n * ∑ m ∈ Finset.Icc 1 (n + 1),
        (-1 : ℚ) ^ (m - 1) * ((m - 1).factorial : ℚ) *
          (Nat.stirlingSecond n (m - 1) : ℚ) / (m : ℚ) ^ k := by
  rw [Bernoulli.intPolyBernoulli_natCast, Bernoulli.polyBernoulli_def, Finset.mul_sum]
  refine Finset.sum_nbij' (· + 1) (· - 1)
    (fun m hm ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos m, Nat.succ_le_succ (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hm))⟩)
    (fun m hm ↦ Finset.mem_range.mpr (by
      rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
      omega))
    (fun m _ ↦ Nat.add_sub_cancel m 1)
    (fun m hm ↦ Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1)
    fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hsign : (-1 : ℚ) ^ (n - m) = (-1 : ℚ) ^ n * (-1 : ℚ) ^ m := by
    have h1 : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℚ) ^ (n - m)
        = (-1 : ℚ) ^ (n - m) * ((-1 : ℚ) ^ m * (-1 : ℚ) ^ m) := by rw [h1, mul_one]
      _ = ((-1 : ℚ) ^ (n - m) * (-1 : ℚ) ^ m) * (-1 : ℚ) ^ m := by ring
      _ = (-1 : ℚ) ^ (n - m + m) * (-1 : ℚ) ^ m := by rw [← pow_add]
      _ = (-1 : ℚ) ^ n * (-1 : ℚ) ^ m := by rw [Nat.sub_add_cancel hmn]
  rw [hsign]
  ring

/-- Kaneko's negative-index symmetric Stirling formula for poly-Bernoulli numbers
($k \in \mathbb{N}$):
$B_n^{(-k)} = \sum_{j=0}^{\min(n, k)} (j!)^2 \genfrac\{\}{0pt}{}{n+1}{j+1}
\genfrac\{\}{0pt}{}{k+1}{j+1}$. -/
theorem prop1_polyBernoulli_neg (k n : ℕ) :
    Bernoulli.intPolyBernoulli (-(k : ℤ)) n =
      ∑ j ∈ range (min n k + 1),
        ((j.factorial : ℚ) ^ 2) * (Nat.stirlingSecond (n + 1) (j + 1) : ℚ) *
          (Nat.stirlingSecond (k + 1) (j + 1) : ℚ) :=
  Bernoulli.intPolyBernoulli_neg_natCast k n

end PolyBernoulli

/-! ### Luo--Qi--Debnath Generalized Euler Polynomials -/

section GenEuler

private lemma map_rescale {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : R) (g : PowerSeries R) :
    PowerSeries.map f (PowerSeries.rescale a g) =
      PowerSeries.rescale (f a) (PowerSeries.map f g) := by
  ext n
  simp [PowerSeries.coeff_map, PowerSeries.coeff_rescale]

/-- The power series $\exp(\alpha T) + 1 \in (\mathbb{R}[X])\llbracket T \rrbracket$ is a unit
for every $\alpha \in \mathbb{R}[X]$. -/
theorem isUnit_rescale_exp_add_one (α : ℝ[X]) :
    IsUnit (PowerSeries.rescale α (PowerSeries.exp ℝ[X]) + 1) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_one,
    ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp, one_add_one_eq_two]
  refine ⟨⟨(2 : ℝ[X]), Polynomial.C (1 / 2 : ℝ), ?_, ?_⟩, rfl⟩
  · rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num
  · rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num

/-- Formal exponential generating power series
$\frac{2 e^{(X \ln c - \ln a) T}}{e^{(\ln b - \ln a) T} + 1} \in
(\mathbb{R}[X])\llbracket T \rrbracket$
of the Luo--Qi--Debnath generalized Euler polynomials $E_n(X, a, b, c)$. -/
noncomputable def genEulerSeries (a b c : ℝ) : PowerSeries (ℝ[X]) :=
  PowerSeries.C 2 *
    PowerSeries.rescale (Polynomial.C (Real.log c) * Polynomial.X - Polynomial.C (Real.log a))
      (PowerSeries.exp ℝ[X]) *
    ((isUnit_rescale_exp_add_one (Polynomial.C (Real.log b - Real.log a))).unit⁻¹).val

/-- Definitional unfolding of `genEulerSeries`. -/
theorem genEulerSeries_def (a b c : ℝ) :
    genEulerSeries a b c =
      PowerSeries.C 2 *
        PowerSeries.rescale (Polynomial.C (Real.log c) * Polynomial.X - Polynomial.C (Real.log a))
          (PowerSeries.exp ℝ[X]) *
        ((isUnit_rescale_exp_add_one (Polynomial.C (Real.log b - Real.log a))).unit⁻¹).val :=
  rfl

/-- Generating functional equation for `genEulerSeries`:
$(\exp((\ln b - \ln a) T) + 1) \cdot \mathcal{E}(X, a, b, c; T) = 2 \exp((X \ln c - \ln a) T)$. -/
theorem exp_add_one_mul_genEulerSeries (a b c : ℝ) :
    (PowerSeries.rescale (Polynomial.C (Real.log b - Real.log a)) (PowerSeries.exp ℝ[X]) + 1) *
        genEulerSeries a b c =
      PowerSeries.C 2 *
        PowerSeries.rescale (Polynomial.C (Real.log c) * Polynomial.X - Polynomial.C (Real.log a))
          (PowerSeries.exp ℝ[X]) := by
  rw [genEulerSeries_def, mul_comm (PowerSeries.C 2 * _), ← mul_assoc,
    (isUnit_rescale_exp_add_one _).mul_val_inv, one_mul]

/-- The Luo--Qi--Debnath generalized Euler polynomial $E_n(X, a, b, c) \in \mathbb{R}[X]$. -/
noncomputable def genEulerPoly (n : ℕ) (a b c : ℝ) : ℝ[X] :=
  (n.factorial : ℝ) • PowerSeries.coeff n (genEulerSeries a b c)

/-- Definitional unfolding of `genEulerPoly`. -/
theorem genEulerPoly_def (n : ℕ) (a b c : ℝ) :
    genEulerPoly n a b c = (n.factorial : ℝ) • PowerSeries.coeff n (genEulerSeries a b c) :=
  rfl

/-- For all $a, b, c \in \mathbb{R}$, $E_0(X, a, b, c) = 1$. -/
@[simp, grind =]
theorem genEulerPoly_zero_right (a b c : ℝ) : genEulerPoly 0 a b c = 1 := by
  have hres : ∀ p : ℝ[X],
      PowerSeries.constantCoeff (PowerSeries.rescale p (PowerSeries.exp ℝ[X])) = 1 := fun p ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]
  have h0 := congrArg PowerSeries.constantCoeff (exp_add_one_mul_genEulerSeries a b c)
  simp only [map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_one] at h0
  rw [hres, hres, mul_one] at h0
  norm_num at h0
  rw [genEulerPoly_def, Nat.factorial_zero, Nat.cast_one, one_smul,
    PowerSeries.coeff_zero_eq_constantCoeff, h0]

/-- Real evaluation $E_n(x, a, b, c)$ of the Luo--Qi--Debnath generalized Euler polynomial. -/
noncomputable def genEulerFun (n : ℕ) (x a b c : ℝ) : ℝ :=
  (genEulerPoly n a b c).eval x

/-- Definitional unfolding of `genEulerFun`. -/
theorem genEulerFun_def (n : ℕ) (x a b c : ℝ) :
    genEulerFun n x a b c = (genEulerPoly n a b c).eval x :=
  rfl

/-- For all $x, a, b, c \in \mathbb{R}$, $E_0(x, a, b, c) = 1$. -/
@[simp, grind =]
theorem genEulerFun_zero_right (x a b c : ℝ) : genEulerFun 0 x a b c = 1 := by
  simp [genEulerFun_def]

/-- Bridge between `genEulerPoly n 1 (Real.exp 1) (Real.exp 1)` and classical
`Polynomial.euler n`. -/
theorem genEulerPoly_one_exp_exp (n : ℕ) :
    genEulerPoly n 1 (Real.exp 1) (Real.exp 1) = (Polynomial.euler n).map (algebraMap ℚ ℝ) := by
  let f : ℚ[X] →+* ℝ[X] := Polynomial.mapRingHom (algebraMap ℚ ℝ)
  have hser : genEulerSeries 1 (Real.exp 1) (Real.exp 1) =
      PowerSeries.map f (PowerSeries.eulerPoly (Polynomial.X : ℚ[X])) := by
    have hu : IsUnit (PowerSeries.exp ℝ[X] + 1) := by
      simpa using isUnit_rescale_exp_add_one 1
    apply hu.mul_right_injective
    have h1 := exp_add_one_mul_genEulerSeries 1 (Real.exp 1) (Real.exp 1)
    have h2 := congrArg (PowerSeries.map f)
      (PowerSeries.exp_add_one_mul_eulerPoly (Polynomial.X : ℚ[X]))
    simp only [Real.log_one, Real.log_exp, sub_zero, Polynomial.C_0, Polynomial.C_1, one_mul,
      PowerSeries.rescale_one, RingHom.id_apply] at h1
    simp only [map_mul, map_add, PowerSeries.map_exp, map_one, map_ofNat,
      map_rescale] at h2
    have hax : f (Polynomial.X : ℚ[X]) = Polynomial.X := by
      simp [f]
    rw [hax] at h2
    exact h1.trans h2.symm
  rw [genEulerPoly_def, hser, PowerSeries.coeff_map, PowerSeries.coeff_eulerPoly,
    Algebra.smul_def, Algebra.smul_def]
  have haeval : Polynomial.aeval (Polynomial.X : ℚ[X]) (Polynomial.euler n) =
      Polynomial.euler n := Polynomial.aeval_X_left_apply (Polynomial.euler n)
  have halg : ∀ q : ℚ, f (algebraMap ℚ ℚ[X] q) = Polynomial.C (q : ℝ) := fun q ↦
    DFunLike.congr_fun
      (Subsingleton.elim (f.comp (algebraMap ℚ ℚ[X])) (Polynomial.C.comp (Rat.castHom ℝ))) q
  have hC : ∀ r : ℝ, algebraMap ℝ ℝ[X] r = Polynomial.C r := fun _ ↦ rfl
  rw [haeval, map_mul, halg, hC]
  have hf_eq : f (Polynomial.euler n) = (Polynomial.euler n).map (algebraMap ℚ ℝ) := rfl
  rw [hf_eq]
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul : (n.factorial : ℝ) * (((n.factorial : ℚ)⁻¹ : ℚ) : ℝ) = 1 := by
    push_cast; field_simp
  rw [← mul_assoc, ← Polynomial.C_mul, hmul, map_one, one_mul]

/-- At $(a, b, c) = (1, e, e)$, `genEulerFun n x 1 (Real.exp 1) (Real.exp 1)` coincides with
`eulerFun n x`. -/
@[simp, grind =]
theorem genEulerFun_one_exp_exp (n : ℕ) (x : ℝ) :
    genEulerFun n x 1 (Real.exp 1) (Real.exp 1) = eulerFun n x := by
  rw [genEulerFun_def, genEulerPoly_one_exp_exp, Polynomial.eval_map_algebraMap, eulerFun_def]

/-- Equation (1): $E_k(x + 1) = \sum_{j=0}^k \binom{k}{j} E_j(x)$ at $a = 1, b = c = e$. -/
theorem genEulerFun_one_exp_exp_add_one (k : ℕ) (x : ℝ) :
    genEulerFun k (x + 1) 1 (Real.exp 1) (Real.exp 1) =
      ∑ j ∈ range (k + 1),
        (k.choose j : ℝ) * genEulerFun j x 1 (Real.exp 1) (Real.exp 1) := by
  simp only [genEulerFun_one_exp_exp]
  simpa using eulerFun_add k x 1

/-- Equation (2): $E_k(x + 1) + E_k(x) = 2 x^k$ at $a = 1, b = c = e$. -/
theorem genEulerFun_one_exp_exp_add_one_add (k : ℕ) (x : ℝ) :
    genEulerFun k (x + 1) 1 (Real.exp 1) (Real.exp 1) +
        genEulerFun k x 1 (Real.exp 1) (Real.exp 1) =
      2 * x ^ k := by
  simp only [genEulerFun_one_exp_exp]
  exact eulerFun_add_one_add k x

/-- Equation (3): for $a = 1$ and $b = c > 0$,
$E_k(x + 1, 1, b, b) + E_k(x, 1, b, b) = 2 x^k (\ln b)^k$. -/
theorem genEulerFun_one_same_add_one_add (k : ℕ) (x b : ℝ) :
    genEulerFun k (x + 1) 1 b b + genEulerFun k x 1 b b = 2 * x ^ k * (Real.log b) ^ k := by
  let evx : ℝ[X] →+* ℝ := Polynomial.evalRingHom x
  let evx1 : ℝ[X] →+* ℝ := Polynomial.evalRingHom (x + 1)
  have hadd : PowerSeries.map evx1 (genEulerSeries 1 b b) +
      PowerSeries.map evx (genEulerSeries 1 b b) =
      PowerSeries.C 2 * PowerSeries.rescale (x * Real.log b) (PowerSeries.exp ℝ) := by
    have hu : IsUnit (PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ) + 1) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_one,
        ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp, one_add_one_eq_two]
      exact (by norm_num : IsUnit (2 : ℝ))
    apply hu.mul_right_injective
    have h1 := congrArg (PowerSeries.map evx1) (exp_add_one_mul_genEulerSeries 1 b b)
    have h2 := congrArg (PowerSeries.map evx) (exp_add_one_mul_genEulerSeries 1 b b)
    simp only [map_mul, map_add, map_one, map_ofNat, map_rescale, Real.log_one, sub_zero] at h1 h2
    have hevx1_b : evx1 (Polynomial.C (Real.log b)) = Real.log b := Polynomial.eval_C
    have hevx_b : evx (Polynomial.C (Real.log b)) = Real.log b := Polynomial.eval_C
    have hevx1_x : evx1 (Polynomial.C (Real.log b) * Polynomial.X - Polynomial.C 0) =
        (x + 1) * Real.log b := by
      simp only [evx1, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, sub_zero]
      ring
    have hevx_x : evx (Polynomial.C (Real.log b) * Polynomial.X - Polynomial.C 0) =
        x * Real.log b := by
      simp only [evx, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, sub_zero]
      ring
    rw [hevx1_b, hevx1_x] at h1
    rw [hevx_b, hevx_x] at h2
    have hexp : PowerSeries.rescale ((x + 1) * Real.log b) (PowerSeries.exp ℝ) =
        PowerSeries.rescale (x * Real.log b) (PowerSeries.exp ℝ) *
          PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ) := by
      rw [add_mul, one_mul, ← PowerSeries.exp_mul_exp_eq_exp_add]
    have hmap1 : PowerSeries.map evx1 (PowerSeries.exp ℝ[X]) = PowerSeries.exp ℝ := by
      ext m; simp [PowerSeries.coeff_exp]
    have hmap2 : PowerSeries.map evx (PowerSeries.exp ℝ[X]) = PowerSeries.exp ℝ := by
      ext m; simp [PowerSeries.coeff_exp]
    rw [hmap1] at h1
    rw [hmap2] at h2
    have hC2 : (2 : PowerSeries ℝ) = PowerSeries.C 2 := rfl
    dsimp only
    rw [mul_add, h1, h2, hexp, hC2]
    ring
  have hk := congrArg (PowerSeries.coeff k) hadd
  rw [map_add, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one,
    Rat.smul_one_eq_cast] at hk
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [genEulerFun_def, genEulerFun_def, genEulerPoly_def, Polynomial.eval_smul,
    Polynomial.eval_smul, smul_eq_mul, smul_eq_mul, ← mul_add]
  have hk' : ((genEulerSeries 1 b b).coeff k).eval (x + 1) +
      ((genEulerSeries 1 b b).coeff k).eval x =
      2 * ((x * Real.log b) ^ k * (((1 : ℚ) / (k.factorial : ℚ) : ℚ) : ℝ)) := by
    simpa [evx, evx1] using hk
  rw [hk', mul_pow]
  push_cast
  field_simp [hfk]

/-- Convergent exponential generating series of the Luo--Qi--Debnath generalized Euler polynomials:
$\sum_{k=0}^\infty E_k(x, a, b, c) \frac{t^k}{k!} = \frac{2 c^{x t}}{b^t + a^t}$ for $a, b, c > 0$
(with $\lvert t \rvert < \frac{\pi}{\lvert \ln b - \ln a \rvert}$ when $a \ne b$). -/
theorem hasSum_genEulerFun (x : ℝ) {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : a ≠ b → |t| < Real.pi / |Real.log b - Real.log a|) :
    HasSum (fun k : ℕ ↦ genEulerFun k x a b c * t ^ k / (k.factorial : ℝ))
      (2 * c ^ (x * t) / (b ^ t + a ^ t)) := by
  have hpow : 2 * c ^ (x * t) / (b ^ t + a ^ t) =
      2 / (Real.exp ((Real.log b - Real.log a) * t) + 1) *
        Real.exp ((x * Real.log c - Real.log a) * t) := by
    rw [Real.rpow_def_of_pos hc, Real.rpow_def_of_pos hb, Real.rpow_def_of_pos ha,
      sub_mul, Real.exp_sub, sub_mul, Real.exp_sub]
    have hae : Real.exp (Real.log a * t) ≠ 0 := Real.exp_ne_zero _
    have hbe : Real.exp (Real.log b * t) ≠ 0 := Real.exp_ne_zero _
    field_simp [hae, hbe]
  rw [hpow]
  by_cases hab : a = b
  · subst hab
    have hser : PowerSeries.map (Polynomial.evalRingHom x) (genEulerSeries a a c) =
        PowerSeries.rescale (x * Real.log c - Real.log a) (PowerSeries.exp ℝ) := by
      have h1 := congrArg (PowerSeries.map (Polynomial.evalRingHom x))
        (exp_add_one_mul_genEulerSeries a a c)
      simp only [sub_self, Polynomial.C_0, PowerSeries.rescale_zero, RingHom.comp_apply,
        map_mul, map_one, map_ofNat, PowerSeries.constantCoeff_exp,
        map_rescale, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, one_add_one_eq_two] at h1
      have hmap : PowerSeries.map (Polynomial.evalRingHom x) (PowerSeries.exp ℝ[X]) =
          PowerSeries.exp ℝ := by
        ext m; simp [PowerSeries.coeff_exp]
      rw [hmap, mul_comm (Real.log c) x] at h1
      have h2ne : (2 : PowerSeries ℝ) ≠ 0 := by
        intro h
        have hc0 := congrArg PowerSeries.constantCoeff h
        change (2 : ℝ) = 0 at hc0
        norm_num at hc0
      exact mul_left_cancel₀ h2ne (by simpa using h1)
    have hexp_base : HasSum (fun k : ℕ ↦ ((x * Real.log c - Real.log a) * t) ^ k /
        (k.factorial : ℝ)) (Real.exp ((x * Real.log c - Real.log a) * t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    have hexp : HasSum (fun k : ℕ ↦ genEulerFun k x a a c * t ^ k / (k.factorial : ℝ))
        (Real.exp ((x * Real.log c - Real.log a) * t)) := by
      refine hexp_base.congr_fun fun k ↦ ?_
      rw [genEulerFun_def, genEulerPoly_def, Polynomial.eval_smul, smul_eq_mul]
      have hk := congrArg (PowerSeries.coeff k) hser
      rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
        Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast] at hk
      have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk' : ((genEulerSeries a a c).coeff k).eval x =
          (x * Real.log c - Real.log a) ^ k * (((1 : ℚ) / (k.factorial : ℚ) : ℚ) : ℝ) := by
        simpa using hk
      rw [hk', mul_pow]
      push_cast
      field_simp [hfk]
    simpa [sub_self, zero_mul, Real.exp_zero, one_add_one_eq_two, div_self, one_mul] using hexp
  · have hlog_ne : Real.log b - Real.log a ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hab (Real.log_injOn_pos ha hb h.symm)
    have hz : |(Real.log b - Real.log a) * t| < Real.pi := by
      rw [abs_mul, ← lt_div_iff₀' (abs_pos.mpr hlog_ne)]
      exact ht hab
    let u : ℝ := (x * Real.log c - Real.log a) / (Real.log b - Real.log a)
    have hu_mul : u * ((Real.log b - Real.log a) * t) = (x * Real.log c - Real.log a) * t := by
      dsimp only [u]; field_simp [hlog_ne]
    have hEu := hasSum_eulerFun_mul_pow_div_factorial u hz
    rw [hu_mul] at hEu
    refine hEu.congr_fun fun k ↦ ?_
    have hser : PowerSeries.map (Polynomial.evalRingHom x) (genEulerSeries a b c) =
        PowerSeries.rescale (Real.log b - Real.log a) (PowerSeries.eulerPoly u) := by
      have hu_unit : IsUnit
          (PowerSeries.rescale (Real.log b - Real.log a) (PowerSeries.exp ℝ) + 1) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_one,
          ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
          PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp,
          one_add_one_eq_two]
        exact (by norm_num : IsUnit (2 : ℝ))
      apply hu_unit.mul_right_injective
      have h1 := congrArg (PowerSeries.map (Polynomial.evalRingHom x))
        (exp_add_one_mul_genEulerSeries a b c)
      have h2 := congrArg (PowerSeries.rescale (Real.log b - Real.log a))
        (PowerSeries.exp_add_one_mul_eulerPoly u)
      simp only [map_mul, map_add, map_one, map_ofNat, map_rescale,
        Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at h1
      have hmap : PowerSeries.map (Polynomial.evalRingHom x) (PowerSeries.exp ℝ[X]) =
          PowerSeries.exp ℝ := by
        ext m; simp [PowerSeries.coeff_exp]
      rw [hmap, mul_comm (Real.log c) x] at h1
      simp only [map_mul, map_add, map_one, map_ofNat,
        PowerSeries.rescale_rescale, mul_comm u] at h2
      have hmul_u : (Real.log b - Real.log a) * u = x * Real.log c - Real.log a := by
        dsimp only [u]; field_simp [hlog_ne]
      rw [hmul_u] at h2
      exact h1.trans h2.symm
    have hk := congrArg (PowerSeries.coeff k) hser
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_eulerPoly,
      Algebra.smul_def, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, ← eulerFun_def] at hk
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [genEulerFun_def, genEulerPoly_def, Polynomial.eval_smul, smul_eq_mul]
    have hk' : ((genEulerSeries a b c).coeff k).eval x =
        (Real.log b - Real.log a) ^ k *
          (((k.factorial : ℚ)⁻¹ : ℚ) : ℝ) * eulerFun k u := by
      simpa [mul_assoc] using hk
    rw [hk', mul_pow]
    push_cast
    field_simp [hfk]

end GenEuler

/-! ### Generalized Poly-Bernoulli Numbers and Polynomials (Definition 2) -/

section GenPolyBernoulli

/-- Formal exponential generating power series
$\exp((X \ln c - \ln b) T) \cdot \mathcal{B}^{(k)}((\ln a + \ln b) T) \in
(\mathbb{R}[X])\llbracket T \rrbracket$ of the three-parameter generalized poly-Bernoulli
polynomials $B_n^{(k)}(X, a, b, c)$. -/
noncomputable def genPolyBernoulliSeries (k : ℤ) (a b c : ℝ) : PowerSeries (ℝ[X]) :=
  PowerSeries.rescale (Polynomial.C (Real.log c) * Polynomial.X - Polynomial.C (Real.log b))
    (PowerSeries.exp ℝ[X]) *
    PowerSeries.rescale (Polynomial.C (Real.log a + Real.log b))
      ((PowerSeries.intPolyBernoulliSeries k).map (algebraMap ℚ ℝ[X]))

/-- Definitional unfolding of `genPolyBernoulliSeries`. -/
theorem genPolyBernoulliSeries_def (k : ℤ) (a b c : ℝ) :
    genPolyBernoulliSeries k a b c =
      PowerSeries.rescale (Polynomial.C (Real.log c) * Polynomial.X - Polynomial.C (Real.log b))
        (PowerSeries.exp ℝ[X]) *
        PowerSeries.rescale (Polynomial.C (Real.log a + Real.log b))
          ((PowerSeries.intPolyBernoulliSeries k).map (algebraMap ℚ ℝ[X])) :=
  rfl

/-- Three-parameter generalized poly-Bernoulli polynomial $B_n^{(k)}(X, a, b, c) \in \mathbb{R}[X]$
(Definition 2). -/
noncomputable def genPolyBernoulliPoly (k : ℤ) (n : ℕ) (a b c : ℝ) : ℝ[X] :=
  (n.factorial : ℝ) • PowerSeries.coeff n (genPolyBernoulliSeries k a b c)

/-- Definitional unfolding of `genPolyBernoulliPoly`. -/
theorem genPolyBernoulliPoly_def (k : ℤ) (n : ℕ) (a b c : ℝ) :
    genPolyBernoulliPoly k n a b c =
      (n.factorial : ℝ) • PowerSeries.coeff n (genPolyBernoulliSeries k a b c) :=
  rfl

/-- Explicit binomial polynomial expansion of `genPolyBernoulliPoly k n a b c`. -/
theorem genPolyBernoulliPoly_eq_sum (k : ℤ) (n : ℕ) (a b c : ℝ) :
    genPolyBernoulliPoly k n a b c =
      ∑ m ∈ range (n + 1),
        Polynomial.C ((n.choose m : ℝ) * (Bernoulli.intPolyBernoulli k m : ℝ) *
          (Real.log a + Real.log b) ^ m) *
          (Polynomial.C (Real.log c) * Polynomial.X - Polynomial.C (Real.log b)) ^ (n - m) := by
  rw [genPolyBernoulliPoly_def, genPolyBernoulliSeries_def, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum,
    ← Finset.sum_range_reflect]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  simp only [Nat.succ_sub_one, Nat.sub_sub_self hmn]
  have halg : ∀ q : ℚ, algebraMap ℚ ℝ[X] q = Polynomial.C (q : ℝ) := fun q ↦
    DFunLike.congr_fun
      (Subsingleton.elim (algebraMap ℚ ℝ[X]) (Polynomial.C.comp (Rat.castHom ℝ))) q
  have hC : ∀ r : ℝ, algebraMap ℝ ℝ[X] r = Polynomial.C r := fun _ ↦ rfl
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_rescale,
    PowerSeries.coeff_map, PowerSeries.coeff_intPolyBernoulliSeries, halg, halg,
    Algebra.smul_def, hC, ← Polynomial.C_pow]
  have hch : (n.factorial : ℝ) / ((n - m).factorial : ℝ) / (m.factorial : ℝ) =
      (n.choose m : ℝ) := by
    have hnat : n.choose m * m.factorial * (n - m).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hmn
    have hq : ((n.choose m : ℕ) : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast hnat
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnm0 : ((n - m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
    field_simp [hm0, hnm0]
    linarith
  have hrat1 : (((1 / ((n - m).factorial : ℚ) : ℚ) : ℝ)) = 1 / ((n - m).factorial : ℝ) := by
    push_cast; rfl
  have hrat2 : (((Bernoulli.intPolyBernoulli k m / (m.factorial : ℚ) : ℚ) : ℝ)) =
      (Bernoulli.intPolyBernoulli k m : ℝ) / (m.factorial : ℝ) := by
    push_cast; rfl
  rw [hrat1, hrat2]
  set P : ℝ[X] := Polynomial.C (Real.log c) * Polynomial.X - Polynomial.C (Real.log b)
  calc Polynomial.C (n.factorial : ℝ) *
        (P ^ (n - m) * Polynomial.C (1 / ((n - m).factorial : ℝ)) *
          (Polynomial.C ((Real.log a + Real.log b) ^ m) *
            Polynomial.C ((Bernoulli.intPolyBernoulli k m : ℝ) / (m.factorial : ℝ))))
      = Polynomial.C ((n.factorial : ℝ) * (1 / ((n - m).factorial : ℝ)) *
          ((Real.log a + Real.log b) ^ m *
            ((Bernoulli.intPolyBernoulli k m : ℝ) / (m.factorial : ℝ)))) * P ^ (n - m) := by
        simp only [Polynomial.C_mul]; ring
    _ = Polynomial.C ((n.choose m : ℝ) * (Bernoulli.intPolyBernoulli k m : ℝ) *
          (Real.log a + Real.log b) ^ m) * P ^ (n - m) := by
        congr 1; rw [← hch]; simp only [div_eq_mul_inv]; ring

/-- For all $k \in \mathbb{Z}$ and $a, b, c \in \mathbb{R}$, $B_0^{(k)}(X, a, b, c) = 1$. -/
@[simp, grind =]
theorem genPolyBernoulliPoly_zero_right (k : ℤ) (a b c : ℝ) :
    genPolyBernoulliPoly k 0 a b c = 1 := by
  simp [genPolyBernoulliPoly_eq_sum]

/-- At order $k = 0$, $B_n^{(0)}(X, a, b, c) = (X \ln c + \ln a)^n$. -/
@[simp, grind =]
theorem genPolyBernoulliPoly_zero_left (n : ℕ) (a b c : ℝ) :
    genPolyBernoulliPoly 0 n a b c =
      (Polynomial.C (Real.log c) * Polynomial.X + Polynomial.C (Real.log a)) ^ n := by
  rw [genPolyBernoulliPoly_eq_sum]
  have hadd : Polynomial.C (Real.log c) * Polynomial.X + Polynomial.C (Real.log a) =
      Polynomial.C (Real.log a + Real.log b) +
        (Polynomial.C (Real.log c) * Polynomial.X - Polynomial.C (Real.log b)) := by
    rw [Polynomial.C_add]; ring
  rw [hadd, add_pow]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Bernoulli.intPolyBernoulli_zero_left, Rat.cast_one, mul_one, ← Polynomial.C_pow,
    ← Polynomial.C_eq_natCast, mul_assoc, mul_comm _ (Polynomial.C (n.choose m : ℝ)),
    ← mul_assoc, ← Polynomial.C_mul, mul_comm (n.choose m : ℝ)]

/-- Degree bound: $\deg B_n^{(k)}(X, a, b, c) \le n$. -/
theorem natDegree_genPolyBernoulliPoly_le (k : ℤ) (n : ℕ) (a b c : ℝ) :
    (genPolyBernoulliPoly k n a b c).natDegree ≤ n := by
  rw [genPolyBernoulliPoly_eq_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_pow_le).trans ?_)
  have h1 : (Polynomial.C (Real.log c) * Polynomial.X - Polynomial.C (Real.log b)).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  calc (n - m) * (Polynomial.C (Real.log c) * Polynomial.X - Polynomial.C (Real.log b)).natDegree
      ≤ (n - m) * 1 := Nat.mul_le_mul_left _ h1
    _ = n - m := mul_one _
    _ ≤ n := Nat.sub_le n m

/-- Real evaluation $B_n^{(k)}(x, a, b, c)$ of the three-parameter generalized poly-Bernoulli
polynomial (Definition 2). -/
noncomputable def genPolyBernoulliFun (k : ℤ) (n : ℕ) (x a b c : ℝ) : ℝ :=
  (genPolyBernoulliPoly k n a b c).eval x

/-- Definitional unfolding of `genPolyBernoulliFun`. -/
theorem genPolyBernoulliFun_def (k : ℤ) (n : ℕ) (x a b c : ℝ) :
    genPolyBernoulliFun k n x a b c = (genPolyBernoulliPoly k n a b c).eval x :=
  rfl

/-- Explicit binomial sum evaluation of `genPolyBernoulliFun k n x a b c`. -/
theorem genPolyBernoulliFun_eq_sum (k : ℤ) (n : ℕ) (x a b c : ℝ) :
    genPolyBernoulliFun k n x a b c =
      ∑ m ∈ range (n + 1),
        (n.choose m : ℝ) * (Bernoulli.intPolyBernoulli k m : ℝ) *
          (Real.log a + Real.log b) ^ m * (x * Real.log c - Real.log b) ^ (n - m) := by
  rw [genPolyBernoulliFun_def, genPolyBernoulliPoly_eq_sum, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun m _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X]
  ring

/-- For all $k \in \mathbb{Z}$ and $x, a, b, c \in \mathbb{R}$, $B_0^{(k)}(x, a, b, c) = 1$. -/
@[simp, grind =]
theorem genPolyBernoulliFun_zero_right (k : ℤ) (x a b c : ℝ) :
    genPolyBernoulliFun k 0 x a b c = 1 := by
  simp [genPolyBernoulliFun_def]

/-- At order $k = 0$, $B_n^{(0)}(x, a, b, c) = (x \ln c + \ln a)^n$. -/
@[simp, grind =]
theorem genPolyBernoulliFun_zero_left (n : ℕ) (x a b c : ℝ) :
    genPolyBernoulliFun 0 n x a b c = (x * Real.log c + Real.log a) ^ n := by
  rw [genPolyBernoulliFun_def, genPolyBernoulliPoly_zero_left]
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

/-- Bridge between `genPolyBernoulliPoly 1 n 1 (Real.exp 1) (Real.exp 1)` and classical
`Polynomial.bernoulli n`. -/
theorem genPolyBernoulliPoly_one_one_exp_exp (n : ℕ) :
    genPolyBernoulliPoly 1 n 1 (Real.exp 1) (Real.exp 1) =
      (Polynomial.bernoulli n).map (algebraMap ℚ ℝ) := by
  have hcomp : Polynomial.bernoulli n = (polyBernoulliPoly 1 n).comp (Polynomial.X - 1) := by
    rw [polyBernoulliPoly_one_left, Polynomial.comp_assoc, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.one_comp, sub_add_cancel, Polynomial.comp_X]
  rw [hcomp, polyBernoulliPoly_def, Polynomial.sum_comp, Polynomial.map_sum,
    genPolyBernoulliPoly_eq_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.monomial_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
  simp only [Real.log_one, Real.log_exp, zero_add, one_pow, mul_one, Polynomial.C_1, one_mul]
  push_cast
  rfl

/-- At $(k, a, b, c) = (1, 1, e, e)$, `genPolyBernoulliFun 1 n x 1 (Real.exp 1) (Real.exp 1)`
coincides with the classical Bernoulli polynomial `bernoulliFun n x`. -/
@[simp, grind =]
theorem genPolyBernoulliFun_one_one_exp_exp (n : ℕ) (x : ℝ) :
    genPolyBernoulliFun 1 n x 1 (Real.exp 1) (Real.exp 1) = bernoulliFun n x := by
  rw [genPolyBernoulliFun_def, genPolyBernoulliPoly_one_one_exp_exp,
    Polynomial.eval_map_algebraMap, bernoulliFun_eq_aeval]

/-- Two-parameter generalized poly-Bernoulli polynomial
$B_n^{(k)}(X, a, b) = B_n^{(k)}(X, a, b, e)$ (Definition 2). -/
noncomputable def genPolyBernoulliPoly2 (k : ℤ) (n : ℕ) (a b : ℝ) : ℝ[X] :=
  genPolyBernoulliPoly k n a b (Real.exp 1)

/-- Definitional unfolding of `genPolyBernoulliPoly2`. -/
theorem genPolyBernoulliPoly2_def (k : ℤ) (n : ℕ) (a b : ℝ) :
    genPolyBernoulliPoly2 k n a b = genPolyBernoulliPoly k n a b (Real.exp 1) :=
  rfl

/-- Real evaluation $B_n^{(k)}(x, a, b)$ of the two-parameter generalized poly-Bernoulli
polynomial (Definition 2). -/
noncomputable def genPolyBernoulliFun2 (k : ℤ) (n : ℕ) (x a b : ℝ) : ℝ :=
  genPolyBernoulliFun k n x a b (Real.exp 1)

/-- Definitional unfolding of `genPolyBernoulliFun2`. -/
theorem genPolyBernoulliFun2_def (k : ℤ) (n : ℕ) (x a b : ℝ) :
    genPolyBernoulliFun2 k n x a b = genPolyBernoulliFun k n x a b (Real.exp 1) :=
  rfl

/-- Explicit binomial sum evaluation of `genPolyBernoulliFun2 k n x a b`. -/
theorem genPolyBernoulliFun2_eq_sum (k : ℤ) (n : ℕ) (x a b : ℝ) :
    genPolyBernoulliFun2 k n x a b =
      ∑ m ∈ range (n + 1),
        (n.choose m : ℝ) * (Bernoulli.intPolyBernoulli k m : ℝ) *
          (Real.log a + Real.log b) ^ m * (x - Real.log b) ^ (n - m) := by
  rw [genPolyBernoulliFun2_def, genPolyBernoulliFun_eq_sum]
  simp [Real.log_exp]

/-- Generalized poly-Bernoulli number $B_n^{(k)}(a, b)$ (Definition 2). -/
noncomputable def genPolyBernoulliNum (k : ℤ) (n : ℕ) (a b : ℝ) : ℝ :=
  genPolyBernoulliFun k n 0 a b (Real.exp 1)

/-- Definitional unfolding of `genPolyBernoulliNum`. -/
theorem genPolyBernoulliNum_def (k : ℤ) (n : ℕ) (a b : ℝ) :
    genPolyBernoulliNum k n a b = genPolyBernoulliFun k n 0 a b (Real.exp 1) :=
  rfl

/-- Explicit binomial sum evaluation of `genPolyBernoulliNum k n a b`. -/
theorem genPolyBernoulliNum_eq_sum (k : ℤ) (n : ℕ) (a b : ℝ) :
    genPolyBernoulliNum k n a b =
      ∑ m ∈ range (n + 1),
        (n.choose m : ℝ) * (Bernoulli.intPolyBernoulli k m : ℝ) *
          (Real.log a + Real.log b) ^ m * (-Real.log b) ^ (n - m) := by
  rw [genPolyBernoulliNum_def, genPolyBernoulliFun_eq_sum]
  simp

/-- For all $k \in \mathbb{Z}$ and $a, b \in \mathbb{R}$, $B_0^{(k)}(a, b) = 1$. -/
@[simp, grind =]
theorem genPolyBernoulliNum_zero_right (k : ℤ) (a b : ℝ) :
    genPolyBernoulliNum k 0 a b = 1 := by
  simp [genPolyBernoulliNum_def]

/-- At order $k = 0$, $B_n^{(0)}(a, b) = (\ln a)^n$. -/
@[simp, grind =]
theorem genPolyBernoulliNum_zero_left (n : ℕ) (a b : ℝ) :
    genPolyBernoulliNum 0 n a b = (Real.log a) ^ n := by
  simp [genPolyBernoulliNum_def]

/-- At $x = 0$, $B_n^{(k)}(0, a, b, c)$ equals $B_n^{(k)}(a, b)$ for any $c \in \mathbb{R}$. -/
@[simp, grind =]
theorem genPolyBernoulliFun_zero_point (k : ℤ) (n : ℕ) (a b c : ℝ) :
    genPolyBernoulliFun k n 0 a b c = genPolyBernoulliNum k n a b := by
  simp [genPolyBernoulliFun_eq_sum, genPolyBernoulliNum_eq_sum]

/-- At $c = 1$, $B_n^{(k)}(x, a, b, 1)$ equals $B_n^{(k)}(a, b)$ for any $x \in \mathbb{R}$. -/
@[simp, grind =]
theorem genPolyBernoulliFun_one_third (k : ℤ) (n : ℕ) (x a b : ℝ) :
    genPolyBernoulliFun k n x a b 1 = genPolyBernoulliNum k n a b := by
  simp [genPolyBernoulliFun_eq_sum, genPolyBernoulliNum_eq_sum]

end GenPolyBernoulli


end Papers.arxiv_1212_3989

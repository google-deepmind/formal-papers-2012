module

/- Source paper attribution (adapted work):
Mehmet Acikgoz and Serkan Araci, "A new approach to modified q-Bernstein polynomials
for functions of two variables with their generating and interpolation functions",
arXiv:1205.4192 (2012-05-18), https://arxiv.org/abs/1205.4192v1 (also published in
Turkish Journal of Analysis and Number Theory, 2013, Vol. 1, No. 1, 36-42,
DOI: 10.12691/tjant-1-1-8). Original paper copyright (c) 2012 the authors, licensed
under Creative Commons Attribution 3.0 Unported (CC BY 3.0):
https://creativecommons.org/licenses/by/3.0/ (legalcode:
https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
(see CC BY 3.0 Sections 5-6). Modifications: AI-generated Lean 4 formalization adapted
from the source preprint; no endorsement by the authors or licensor is implied. -/

public import PaperLib.NumberTheory.BernoulliPolynomial.QGenocchi

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Modified $q$-Bernstein Polynomials for Functions of Two Variables: Core Definitions

This module sets up the foundational objects, generating functions, $q$-bracket identities, and
limit bridges for the modified $q$-Bernstein polynomials of two variables on $D = [0, 1]$:

1. **Classical two-variable Bernstein polynomials and operators**:
   `classicalBernstein2D`, `classicalBernstein2DMap`, and `classicalBernstein2DOp` on
   $C([0, 1] \times [0, 1], \mathbb{R})$, factorizations via Mathlib's `bernsteinPolynomial` and
   `bernstein`, partition of unity, degree-1 examples, basis count, and univariate/bivariate
   exponential generating functions.
2. **$q$-bracket identities and limits**:
   positivity on $(0, 1)$ and $[0, 1]$, complementary reflection $[1 - x]_q = 1 - q^{1 - x} [x]_q$,
   sum-product identity $[x]_q + [1 - x]_q = 1 + (1 - q)[x]_q [1 - x]_q$, lower bound
   $1 \le [x]_q + [1 - x]_q$ for $0 < q < 1$ and $x \in [0, 1]$, limit $[x]_q \to x$ as $q \to 1$,
   and the complex $-q$-bracket `qBracketNeg`.
3. **Modified $q$-Bernstein polynomials and operators**:
   1D `modQBernstein`, 2D `modQBernstein2D`, $\mathbb{Z}$-extended `modQBernstein2DInt`, continuous
   maps `modQBernstein2DMap`, linear operators `modQBernstein2DOp`, nonnegativity on $[0, 1]^2$,
   and classical specializations at $q = 1$.
4. **Exponential generating functions and coefficient uniqueness**:
   `modQGenFun`, `modQGenFunBivar`, and complex `modQGenFunC`, convergent series expansions,
   bivariate coefficient uniqueness `modQBernstein2D_eq_of_hasSum_bivar` recovering the closed-form
   piecewise formula `modQBernstein2D_formula`, $q \to 1$ limits, and concrete positivity witness
   `modQBernstein2D_pos_witness`.

## Main declarations

- `classicalBernstein2D`, `classicalBernstein2D_eq_prod`,
  `classicalBernstein2D_eq_mul_bernsteinPolynomial`, `classicalBernstein2D_nonneg`,
  `classicalBernstein2DMap`, `classicalBernstein2DMap_eq_mul_bernstein`,
  `sum_classicalBernstein2D`, `sum_classicalBernstein2D_fin`, `classicalBernstein2DOp`,
  `classicalBernstein2DOp_one`
- `classicalBernstein2D_zero_zero_one_zero`, `classicalBernstein2D_zero_zero_zero_one`,
  `classicalBernstein2D_zero_zero_one_one`, `classicalBernstein2D_zero_one_one_one`,
  `classicalBernstein2D_one_zero_one_one`, `classicalBernstein2D_one_one_one_one`,
  `classicalBernstein2D_basis_count`, `card_classicalBernstein2D_index`
- `classicalGenFun`, `classicalGenFunBivar`, `hasSum_classicalBernstein2D_bivar`,
  `hasSum_classicalBernstein2D`, `tsum_classicalBernstein2D`, `hasSum_classicalBernstein2D_shifted`,
  `tsum_classicalBernstein2D_shifted`
- `qBracket_eq_one_sub_pow_div`, `qBracket_pos_of_mem_Ioo`, `qBracket_one_sub_pos`,
  `qBracket_one_sub_eq_one_sub_mul`, `qBracket_add_qBracket_one_sub`,
  `one_le_qBracket_add_qBracket_one_sub`, `tendsto_qBracket_one`, `tendsto_qBracket_nhds_one`,
  `qBracketNeg`
- `modQBernstein`, `modQBernstein_eq_prod`, `modQBernstein_of_lt`, `modQBernstein_one_left`,
  `modQBernstein_nonneg`
- `modQBernstein2D`, `modQBernstein2D_eq_mul`, `modQBernstein2D_eq_prod`,
  `modQBernstein2D_of_lt_left`, `modQBernstein2D_of_lt_right`, `modQBernstein2D_one_left`,
  `modQBernstein2D_nonneg`, `modQBernstein2DInt`, `modQBernstein2DMap`, `modQBernstein2DOp`,
  `modQBernstein2DOp_one_left`
- `modQGenFun`, `modQGenFunBivar`, `modQGenFunC`, `hasSum_modQBernstein2D_bivar`,
  `hasSum_modQBernstein2D_bivar_shifted`, `hasSum_modQBernstein2D`, `tsum_modQBernstein2D`,
  `hasSum_modQBernstein2D_shifted`, `tsum_modQBernstein2D_shifted`,
  `modQBernstein2D_eq_of_hasSum_bivar`, `modQBernstein2D_formula`, `tendsto_modQGenFun_one`,
  `tendsto_modQBernstein2D_one`, `modQBernstein2D_pos_witness`

## Source correspondence

- `main.tex` (`arXiv:1205.4192v1`):
  - Section 1 (lines 137–241): Eqs. (1)–(5), degree-1 examples, basis count, and Eq. (55)
  - Section 1 (lines 243–248): $q$-bracket and $-q$-bracket definitions and $q \to 1$ limit
  - Section 2 (lines 253–322, 380–409, 610): Eq. (56), Eq. (900), Definition 1 / Eq. (901),
    Theorem 1 / Eq. (59), Eq. (160), and $[1 - x]_q = 1 - q^{1 - x} [x]_q$

## Formalization Notes

In Eq. (3), the source writes $B_{k,n}(x, y) B_{j,m}(x, y)$ for the product of univariate
Bernstein polynomials $B_{k,n}(x) B_{j,m}(y)$. In Eq. (900)–(901), comparing coefficients
individually for all $(n, m)$ uses the bivariate generating variables $(t_1, t_2)$ as formalized
in `modQBernstein2D_eq_of_hasSum_bivar`.
-/

@[expose] public section

namespace Papers.arxiv_1205_4192

open Filter
open scoped Topology unitInterval

/-! ### Helper for exponential generating series of Bernstein-type weights -/

private lemma hasSum_bernstein1D_series_shifted (a b : ℝ) (k : ℕ) (t : ℝ) :
    HasSum
      (fun r : ℕ ↦
        ((r + k).choose k : ℝ) * a ^ k * b ^ r * (t ^ (r + k) / ((r + k).factorial : ℝ)))
      ((t * a) ^ k * Real.exp (t * b) / (k.factorial : ℝ)) := by
  have hexp : HasSum (fun r : ℕ ↦ (t * b) ^ r / (r.factorial : ℝ)) (Real.exp (t * b)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (t * b)
  have hmul :
      HasSum (fun r : ℕ ↦ ((t * a) ^ k / (k.factorial : ℝ)) * ((t * b) ^ r / (r.factorial : ℝ)))
        (((t * a) ^ k / (k.factorial : ℝ)) * Real.exp (t * b)) :=
    hexp.mul_left _
  rw [← div_mul_eq_mul_div]
  refine hmul.congr_fun fun r ↦ ?_
  have hfac : ((r + k).choose k : ℝ) * (k.factorial : ℝ) * (r.factorial : ℝ) =
      ((r + k).factorial : ℝ) := by
    have hnat : (r + k).choose k * k.factorial * r.factorial = (r + k).factorial := by
      rw [mul_assoc, mul_comm k.factorial r.factorial, ← mul_assoc]
      exact Nat.add_choose_mul_factorial_mul_factorial r k
    exact_mod_cast hnat
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hr0 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hrk0 : ((r + k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + k))
  field_simp
  rw [← hfac, mul_pow, mul_pow, pow_add t r k]
  ring

private lemma hasSum_bernstein1D_series (a b : ℝ) (k : ℕ) (t : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (if k ≤ n then (n.choose k : ℝ) * a ^ k * b ^ (n - k) else 0) *
          (t ^ n / (n.factorial : ℝ)))
      ((t * a) ^ k * Real.exp (t * b) / (k.factorial : ℝ)) := by
  rw [← hasSum_nat_add_iff' k]
  have hzero :
      ∑ x ∈ Finset.range k,
        (if k ≤ x then (x.choose k : ℝ) * a ^ k * b ^ (x - k) else 0) *
          (t ^ x / (x.factorial : ℝ)) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by simp [Nat.not_le_of_lt (Finset.mem_range.mp hx)]
  rw [hzero, sub_zero]
  refine (hasSum_bernstein1D_series_shifted a b k t).congr_fun fun r ↦ ?_
  simp [Nat.le_add_left k r]

private lemma summable_norm_bernstein1D_series (a b : ℝ) (k : ℕ) (t : ℝ) :
    Summable fun n : ℕ ↦
      ‖(if k ≤ n then (n.choose k : ℝ) * a ^ k * b ^ (n - k) else 0) *
        (t ^ n / (n.factorial : ℝ))‖ := by
  refine (hasSum_bernstein1D_series |a| |b| k |t|).summable.congr fun n ↦ ?_
  by_cases h : k ≤ n
  · simp only [h, ↓reduceIte, norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Nat.abs_cast]
  · simp [h]

private lemma hasSum_bernstein2D_series (a₁ b₁ a₂ b₂ : ℝ) (k j : ℕ) (t₁ t₂ : ℝ) :
    HasSum
      (fun p : ℕ × ℕ ↦
        (if k ≤ p.1 ∧ j ≤ p.2 then
          (p.1.choose k : ℝ) * (p.2.choose j : ℝ) *
            a₁ ^ k * a₂ ^ j * b₁ ^ (p.1 - k) * b₂ ^ (p.2 - j) else 0) *
          (t₁ ^ p.1 / (p.1.factorial : ℝ)) * (t₂ ^ p.2 / (p.2.factorial : ℝ)))
      ((t₁ * a₁) ^ k * (t₂ * a₂) ^ j * Real.exp (t₁ * b₁ + t₂ * b₂) /
        ((k.factorial : ℝ) * (j.factorial : ℝ))) := by
  have h := (hasSum_bernstein1D_series a₁ b₁ k t₁).mul (hasSum_bernstein1D_series a₂ b₂ j t₂)
    (summable_mul_of_summable_norm (summable_norm_bernstein1D_series a₁ b₁ k t₁)
      (summable_norm_bernstein1D_series a₂ b₂ j t₂))
  refine (h.congr_fun fun p ↦ ?_).trans_eq ?_
  · by_cases hk : k ≤ p.1 <;> by_cases hj : j ≤ p.2
    · simp only [hk, hj, and_self, ↓reduceIte]; ring
    all_goals simp [hk, hj]
  · rw [Real.exp_add, div_mul_div_comm]; congr 1; ring

private lemma hasSum_bernstein2D_series_shifted (a₁ b₁ a₂ b₂ : ℝ) (k j : ℕ) (t₁ t₂ : ℝ) :
    HasSum
      (fun p : ℕ × ℕ ↦
        ((p.1 + k).choose k : ℝ) * ((p.2 + j).choose j : ℝ) *
          a₁ ^ k * a₂ ^ j * b₁ ^ p.1 * b₂ ^ p.2 *
          (t₁ ^ (p.1 + k) / ((p.1 + k).factorial : ℝ)) *
          (t₂ ^ (p.2 + j) / ((p.2 + j).factorial : ℝ)))
      ((t₁ * a₁) ^ k * (t₂ * a₂) ^ j * Real.exp (t₁ * b₁ + t₂ * b₂) /
        ((k.factorial : ℝ) * (j.factorial : ℝ))) := by
  have hn1 : Summable fun r : ℕ ↦
      ‖((r + k).choose k : ℝ) * a₁ ^ k * b₁ ^ r * (t₁ ^ (r + k) / ((r + k).factorial : ℝ))‖ :=
    (hasSum_bernstein1D_series_shifted |a₁| |b₁| k |t₁|).summable.congr fun r ↦ by
      simp only [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Nat.abs_cast]
  have hn2 : Summable fun s : ℕ ↦
      ‖((s + j).choose j : ℝ) * a₂ ^ j * b₂ ^ s * (t₂ ^ (s + j) / ((s + j).factorial : ℝ))‖ :=
    (hasSum_bernstein1D_series_shifted |a₂| |b₂| j |t₂|).summable.congr fun s ↦ by
      simp only [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Nat.abs_cast]
  have h := (hasSum_bernstein1D_series_shifted a₁ b₁ k t₁).mul
    (hasSum_bernstein1D_series_shifted a₂ b₂ j t₂) (summable_mul_of_summable_norm hn1 hn2)
  refine (h.congr_fun fun p ↦ ?_).trans_eq ?_
  · ring
  · rw [Real.exp_add, div_mul_div_comm]; congr 1; ring

private lemma eq_of_hasSum_div_factorial {a b : ℕ → ℝ} {f : ℝ → ℝ}
    (ha : ∀ t : ℝ, HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℝ))) (f t))
    (hb : ∀ t : ℝ, HasSum (fun n : ℕ ↦ b n * (t ^ n / (n.factorial : ℝ))) (f t))
    (n : ℕ) : a n = b n := by
  have hps₁ : HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦ a k / (k.factorial : ℝ)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
    exact (ha t).congr_fun fun k ↦ by ring
  have hps₂ : HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦ b k / (k.factorial : ℝ)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
    exact (hb t).congr_fun fun k ↦ by ring
  have heq := FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    (hps₁.eq_formalMultilinearSeries hps₂)
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (div_left_inj₀ hn0).mp (congrFun heq n)

private lemma summable_slice_of_bivar {c : ℕ → ℕ → ℝ} {F : ℝ → ℝ → ℝ}
    (hc : ∀ t₁ t₂ : ℝ,
      HasSum (fun p : ℕ × ℕ ↦
        c p.1 p.2 * (t₁ ^ p.1 / (p.1.factorial : ℝ)) * (t₂ ^ p.2 / (p.2.factorial : ℝ)))
        (F t₁ t₂)) (n : ℕ) (t₂ : ℝ) :
    Summable fun m : ℕ ↦ c n m * (t₂ ^ m / (m.factorial : ℝ)) := by
  have hf := (hc 1 t₂).summable.prod_factor n
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  refine (hf.mul_right (n.factorial : ℝ)).congr fun m ↦ ?_
  simp only [one_pow, one_div]
  field_simp

private lemma eq_of_hasSum_bivar {c₁ c₂ : ℕ → ℕ → ℝ} {F : ℝ → ℝ → ℝ}
    (hc₁ : ∀ t₁ t₂ : ℝ,
      HasSum (fun p : ℕ × ℕ ↦
        c₁ p.1 p.2 * (t₁ ^ p.1 / (p.1.factorial : ℝ)) * (t₂ ^ p.2 / (p.2.factorial : ℝ)))
        (F t₁ t₂))
    (hc₂ : ∀ t₁ t₂ : ℝ,
      HasSum (fun p : ℕ × ℕ ↦
        c₂ p.1 p.2 * (t₁ ^ p.1 / (p.1.factorial : ℝ)) * (t₂ ^ p.2 / (p.2.factorial : ℝ)))
        (F t₁ t₂)) :
    ∀ n m : ℕ, c₁ n m = c₂ n m := by
  let A₁ : ℕ → ℝ → ℝ := fun n t₂ ↦ ∑' m : ℕ, c₁ n m * (t₂ ^ m / (m.factorial : ℝ))
  let A₂ : ℕ → ℝ → ℝ := fun n t₂ ↦ ∑' m : ℕ, c₂ n m * (t₂ ^ m / (m.factorial : ℝ))
  have hA : ∀ t₂ : ℝ, ∀ n : ℕ, A₁ n t₂ = A₂ n t₂ := fun t₂ ↦
    eq_of_hasSum_div_factorial
      (fun t₁ ↦ (hc₁ t₁ t₂).prod_fiberwise fun n ↦
        ((summable_slice_of_bivar hc₁ n t₂).hasSum.mul_right
          (t₁ ^ n / (n.factorial : ℝ))).congr_fun fun m ↦ by ring)
      (fun t₁ ↦ (hc₂ t₁ t₂).prod_fiberwise fun n ↦
        ((summable_slice_of_bivar hc₂ n t₂).hasSum.mul_right
          (t₁ ^ n / (n.factorial : ℝ))).congr_fun fun m ↦ by ring)
  intro n
  exact eq_of_hasSum_div_factorial
    (fun t₂ ↦ (summable_slice_of_bivar hc₁ n t₂).hasSum)
    (fun t₂ ↦ by
      have heq := hA t₂ n
      dsimp only [A₁] at heq
      rw [heq]
      exact (summable_slice_of_bivar hc₂ n t₂).hasSum)

/-! ### 1. Classical two-variable Bernstein polynomials and operators -/

section ClassicalBernstein2D

/-- Classical two-variable Bernstein basis polynomial $B_{k,j;n,m}(x, y)$ of degree $n + m$,
vanishing when $k > n$ or $j > m$. -/
noncomputable def classicalBernstein2D (k j n m : ℕ) (x y : ℝ) : ℝ :=
  if k ≤ n ∧ j ≤ m then
    (n.choose k : ℝ) * (m.choose j : ℝ) *
      x ^ k * y ^ j * (1 - x) ^ (n - k) * (1 - y) ^ (m - j)
  else 0

/-- Definitional unfolding of `classicalBernstein2D`. -/
theorem classicalBernstein2D_def (k j n m : ℕ) (x y : ℝ) :
    classicalBernstein2D k j n m x y =
      if k ≤ n ∧ j ≤ m then
        (n.choose k : ℝ) * (m.choose j : ℝ) *
          x ^ k * y ^ j * (1 - x) ^ (n - k) * (1 - y) ^ (m - j)
      else 0 := rfl

/-- Unguarded product form of `classicalBernstein2D`, valid for all indices $k, j, n, m \in
\mathbb{N}$. -/
theorem classicalBernstein2D_eq_prod (k j n m : ℕ) (x y : ℝ) :
    classicalBernstein2D k j n m x y =
      (n.choose k : ℝ) * (m.choose j : ℝ) *
        x ^ k * y ^ j * (1 - x) ^ (n - k) * (1 - y) ^ (m - j) := by
  rw [classicalBernstein2D_def]
  split_ifs with h
  · rfl
  · rw [not_and_or, not_le, not_le] at h
    rcases h with hkn | hjm
    · simp [Nat.choose_eq_zero_of_lt hkn]
    · simp [Nat.choose_eq_zero_of_lt hjm]

/-- Factorization of `classicalBernstein2D` into univariate `bernsteinPolynomial` evaluations. -/
theorem classicalBernstein2D_eq_mul_bernsteinPolynomial (k j n m : ℕ) (x y : ℝ) :
    classicalBernstein2D k j n m x y =
      (bernsteinPolynomial ℝ n k).eval x * (bernsteinPolynomial ℝ m j).eval y := by
  rw [classicalBernstein2D_eq_prod]
  simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  ring

/-- Nonnegativity of `classicalBernstein2D` on $[0, 1] \times [0, 1]$. -/
theorem classicalBernstein2D_nonneg (k j n m : ℕ) {x y : ℝ}
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) :
    0 ≤ classicalBernstein2D k j n m x y := by
  rw [classicalBernstein2D_eq_prod]
  have hx0 := hx.1; have hx1 := sub_nonneg.mpr hx.2
  have hy0 := hy.1; have hy1 := sub_nonneg.mpr hy.2
  positivity

/-- The classical two-variable Bernstein polynomial $B_{k,j;n,m}$ bundled as a continuous function
on $I \times I$. -/
noncomputable def classicalBernstein2DMap (k j n m : ℕ) :
    C(unitInterval × unitInterval, ℝ) where
  toFun p := classicalBernstein2D k j n m p.1 p.2
  continuous_toFun := by simp_rw [classicalBernstein2D_eq_prod]; fun_prop

/-- Pointwise evaluation of `classicalBernstein2DMap`. -/
@[simp, grind =]
theorem classicalBernstein2DMap_apply (k j n m : ℕ) (p : unitInterval × unitInterval) :
    classicalBernstein2DMap k j n m p = classicalBernstein2D k j n m p.1 p.2 := rfl

/-- Tensor-product decomposition of `classicalBernstein2DMap` in terms of Mathlib's `bernstein`. -/
theorem classicalBernstein2DMap_eq_mul_bernstein (k j n m : ℕ) :
    classicalBernstein2DMap k j n m =
      (bernstein n k).comp ContinuousMap.fst * (bernstein m j).comp ContinuousMap.snd := by
  ext p
  simp only [classicalBernstein2DMap_apply, classicalBernstein2D_eq_prod, ContinuousMap.mul_apply,
    ContinuousMap.comp_apply, ContinuousMap.fst_apply, ContinuousMap.snd_apply, bernstein_apply]
  ring

/-- Partition of unity $\sum_{k=0}^n \sum_{j=0}^m B_{k,j;n,m}(x, y) = 1$ for all $x, y \in
\mathbb{R}$. -/
theorem sum_classicalBernstein2D (n m : ℕ) (x y : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
      classicalBernstein2D k j n m x y = 1 := by
  simp_rw [classicalBernstein2D_eq_mul_bernsteinPolynomial, ← Finset.sum_mul_sum]
  have hn : ∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x = 1 := by
    simpa using congr_arg (Polynomial.evalRingHom x) (bernsteinPolynomial.sum ℝ n)
  have hm : ∑ j ∈ Finset.range (m + 1), (bernsteinPolynomial ℝ m j).eval y = 1 := by
    simpa using congr_arg (Polynomial.evalRingHom y) (bernsteinPolynomial.sum ℝ m)
  rw [hn, hm, mul_one]

/-- Partition of unity on $I \times I$ indexed by `Fin (n + 1) × Fin (m + 1)`. -/
theorem sum_classicalBernstein2D_fin (n m : ℕ) (p : unitInterval × unitInterval) :
    ∑ k : Fin (n + 1), ∑ j : Fin (m + 1),
      classicalBernstein2D k j n m p.1 p.2 = 1 := by
  have h :
      ∑ k : Fin (n + 1), ∑ j : Fin (m + 1), classicalBernstein2D k j n m p.1 p.2 =
        ∑ k : Fin (n + 1), ∑ j : Fin (m + 1), bernstein n k p.1 * bernstein m j p.2 := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hm := DFunLike.congr_fun (classicalBernstein2DMap_eq_mul_bernstein k j n m) p
    simpa only [classicalBernstein2DMap_apply, ContinuousMap.mul_apply, ContinuousMap.comp_apply,
      ContinuousMap.fst_apply, ContinuousMap.snd_apply] using hm
  rw [h, ← Finset.sum_mul_sum, bernstein.probability, bernstein.probability, mul_one]

/-- The classical two-variable Bernstein linear operator $\mathbf{B}_{n,m}$ on
$C([0, 1] \times [0, 1], \mathbb{R})$ for $n, m > 0$. -/
noncomputable def classicalBernstein2DOp (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    C(unitInterval × unitInterval, ℝ) →ₗ[ℝ] C(unitInterval × unitInterval, ℝ) where
  toFun f :=
    ∑ k : Fin (n + 1), ∑ j : Fin (m + 1),
      f (⟨(k : ℝ) / n, div_nonneg (Nat.cast_nonneg k) (Nat.cast_pos.mpr hn).le,
            (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr k.is_le)⟩,
         ⟨(j : ℝ) / m, div_nonneg (Nat.cast_nonneg j) (Nat.cast_pos.mpr hm).le,
            (div_le_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_le.mpr j.is_le)⟩) •
        classicalBernstein2DMap k j n m
  map_add' f g := by ext p; simp [Finset.sum_add_distrib, add_smul]
  map_smul' c f := by ext p; simp [Finset.smul_sum, smul_smul]

/-- Definitional unfolding of `classicalBernstein2DOp`. -/
theorem classicalBernstein2DOp_def (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (f : C(unitInterval × unitInterval, ℝ)) :
    classicalBernstein2DOp n m hn hm f =
      ∑ k : Fin (n + 1), ∑ j : Fin (m + 1),
        f (bernstein.z k, bernstein.z j) • classicalBernstein2DMap k j n m := rfl

/-- Pointwise evaluation of `classicalBernstein2DOp`. -/
@[simp, grind =]
theorem classicalBernstein2DOp_apply (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    classicalBernstein2DOp n m hn hm f p =
      ∑ k : Fin (n + 1), ∑ j : Fin (m + 1),
        f (bernstein.z k, bernstein.z j) * classicalBernstein2D k j n m p.1 p.2 := by
  simp [classicalBernstein2DOp_def]

/-- The classical two-variable Bernstein operator preserves the constant function $1$. -/
theorem classicalBernstein2DOp_one (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    classicalBernstein2DOp n m hn hm 1 = 1 := by
  ext p; simp [sum_classicalBernstein2D_fin]

/-- Degree-1 example $B_{0,0;1,0}(x, y) = 1 - x$. -/
theorem classicalBernstein2D_zero_zero_one_zero (x y : ℝ) :
    classicalBernstein2D 0 0 1 0 x y = 1 - x := by simp [classicalBernstein2D_def]

/-- Degree-1 example $B_{0,0;0,1}(x, y) = 1 - y$. -/
theorem classicalBernstein2D_zero_zero_zero_one (x y : ℝ) :
    classicalBernstein2D 0 0 0 1 x y = 1 - y := by simp [classicalBernstein2D_def]

/-- Degree-1 example $B_{0,0;1,1}(x, y) = (1 - x)(1 - y)$. -/
theorem classicalBernstein2D_zero_zero_one_one (x y : ℝ) :
    classicalBernstein2D 0 0 1 1 x y = (1 - x) * (1 - y) := by simp [classicalBernstein2D_def]

/-- Degree-1 example $B_{0,1;1,1}(x, y) = y(1 - x)$. -/
theorem classicalBernstein2D_zero_one_one_one (x y : ℝ) :
    classicalBernstein2D 0 1 1 1 x y = y * (1 - x) := by simp [classicalBernstein2D_def]

/-- Degree-1 example $B_{1,0;1,1}(x, y) = x(1 - y)$. -/
theorem classicalBernstein2D_one_zero_one_one (x y : ℝ) :
    classicalBernstein2D 1 0 1 1 x y = x * (1 - y) := by simp [classicalBernstein2D_def]

/-- Degree-1 example $B_{1,1;1,1}(x, y) = xy$. -/
theorem classicalBernstein2D_one_one_one_one (x y : ℝ) :
    classicalBernstein2D 1 1 1 1 x y = x * y := by simp [classicalBernstein2D_def]

/-- Algebraic expansion of the basis count $(n + 1)(m + 1) = nm + n + m + 1$. -/
theorem classicalBernstein2D_basis_count (n m : ℕ) :
    (n + 1) * (m + 1) = n * m + n + m + 1 := by ring

/-- Cardinality of the two-variable Bernstein basis index set `Fin (n + 1) × Fin (m + 1)`. -/
theorem card_classicalBernstein2D_index (n m : ℕ) :
    Fintype.card (Fin (n + 1) × Fin (m + 1)) = n * m + n + m + 1 := by
  simp [classicalBernstein2D_basis_count]

/-- Classical exponential generating function
$F_{k,j}(t; x, y) = \frac{(tx)^k (ty)^j e^{t(2 - (x + y))}}{k! j!}$. -/
noncomputable def classicalGenFun (k j : ℕ) (t x y : ℝ) : ℝ :=
  (t * x) ^ k * (t * y) ^ j * Real.exp (t * (2 - (x + y))) /
    ((k.factorial : ℝ) * (j.factorial : ℝ))

/-- Definitional unfolding of `classicalGenFun`. -/
theorem classicalGenFun_def (k j : ℕ) (t x y : ℝ) :
    classicalGenFun k j t x y =
      (t * x) ^ k * (t * y) ^ j * Real.exp (t * (2 - (x + y))) /
        ((k.factorial : ℝ) * (j.factorial : ℝ)) := rfl

/-- Bivariate classical exponential generating function
$F_{k,j}(t_1, t_2; x, y) = \frac{(t_1 x)^k (t_2 y)^j e^{t_1 (1 - x) + t_2 (1 - y)}}{k! j!}$. -/
noncomputable def classicalGenFunBivar (k j : ℕ) (t₁ t₂ x y : ℝ) : ℝ :=
  (t₁ * x) ^ k * (t₂ * y) ^ j * Real.exp (t₁ * (1 - x) + t₂ * (1 - y)) /
    ((k.factorial : ℝ) * (j.factorial : ℝ))

/-- Definitional unfolding of `classicalGenFunBivar`. -/
theorem classicalGenFunBivar_def (k j : ℕ) (t₁ t₂ x y : ℝ) :
    classicalGenFunBivar k j t₁ t₂ x y =
      (t₁ * x) ^ k * (t₂ * y) ^ j * Real.exp (t₁ * (1 - x) + t₂ * (1 - y)) /
        ((k.factorial : ℝ) * (j.factorial : ℝ)) := rfl

/-- Diagonal specialization of `classicalGenFunBivar` to `classicalGenFun`. -/
theorem classicalGenFunBivar_diag (k j : ℕ) (t x y : ℝ) :
    classicalGenFunBivar k j t t x y = classicalGenFun k j t x y := by
  rw [classicalGenFunBivar_def, classicalGenFun_def]; congr 2; ring_nf

/-- Bivariate `HasSum` expansion of `classicalGenFunBivar` over $\mathbb{N} \times \mathbb{N}$. -/
theorem hasSum_classicalBernstein2D_bivar (k j : ℕ) (t₁ t₂ x y : ℝ) :
    HasSum
      (fun p : ℕ × ℕ ↦
        classicalBernstein2D k j p.1 p.2 x y *
          (t₁ ^ p.1 / (p.1.factorial : ℝ)) * (t₂ ^ p.2 / (p.2.factorial : ℝ)))
      (classicalGenFunBivar k j t₁ t₂ x y) := by
  simpa only [classicalBernstein2D_def, classicalGenFunBivar_def] using
    hasSum_bernstein2D_series x (1 - x) y (1 - y) k j t₁ t₂

/-- Univariate `HasSum` expansion of `classicalGenFun` over $\mathbb{N} \times \mathbb{N}$. -/
theorem hasSum_classicalBernstein2D (k j : ℕ) (t x y : ℝ) :
    HasSum
      (fun p : ℕ × ℕ ↦
        classicalBernstein2D k j p.1 p.2 x y *
          (t ^ p.1 / (p.1.factorial : ℝ)) * (t ^ p.2 / (p.2.factorial : ℝ)))
      (classicalGenFun k j t x y) := by
  simpa only [classicalGenFunBivar_diag] using hasSum_classicalBernstein2D_bivar k j t t x y

/-- Iterated `tsum` expansion of `classicalGenFun` over $\mathbb{N} \times \mathbb{N}$. -/
theorem tsum_classicalBernstein2D (k j : ℕ) (t x y : ℝ) :
    classicalGenFun k j t x y =
      ∑' n : ℕ, ∑' m : ℕ,
        classicalBernstein2D k j n m x y *
          (t ^ n / (n.factorial : ℝ)) * (t ^ m / (m.factorial : ℝ)) := by
  have h := hasSum_classicalBernstein2D k j t x y
  rw [← h.tsum_eq, h.summable.tsum_prod]

/-- Shifted `HasSum` expansion of `classicalGenFun` over indices $n \ge k, m \ge j$. -/
theorem hasSum_classicalBernstein2D_shifted (k j : ℕ) (t x y : ℝ) :
    HasSum
      (fun p : ℕ × ℕ ↦
        classicalBernstein2D k j (p.1 + k) (p.2 + j) x y *
          (t ^ (p.1 + k) / ((p.1 + k).factorial : ℝ)) *
          (t ^ (p.2 + j) / ((p.2 + j).factorial : ℝ)))
      (classicalGenFun k j t x y) := by
  simpa only [classicalBernstein2D_def, Nat.le_add_left, and_self, ↓reduceIte, Nat.add_sub_cancel,
    ← classicalGenFunBivar_diag, classicalGenFunBivar_def] using
    hasSum_bernstein2D_series_shifted x (1 - x) y (1 - y) k j t t

/-- Shifted iterated `tsum` expansion of `classicalGenFun` over indices $n \ge k, m \ge j$. -/
theorem tsum_classicalBernstein2D_shifted (k j : ℕ) (t x y : ℝ) :
    classicalGenFun k j t x y =
      ∑' r : ℕ, ∑' s : ℕ,
        classicalBernstein2D k j (r + k) (s + j) x y *
          (t ^ (r + k) / ((r + k).factorial : ℝ)) *
          (t ^ (s + j) / ((s + j).factorial : ℝ)) := by
  have h := hasSum_classicalBernstein2D_shifted k j t x y
  rw [← h.tsum_eq, h.summable.tsum_prod]

end ClassicalBernstein2D

/-! ### 2. Real and complex $q$-bracket identities and limits -/

section QBracketIdentities

/-- Rational formula $[x]_q = (1 - q^x) / (1 - q)$ for `Real.qBracket` when $q \neq 1$. -/
theorem qBracket_eq_one_sub_pow_div {q : ℝ} (hq : q ≠ 1) (x : ℝ) :
    Real.qBracket q x = (1 - q ^ x) / (1 - q) := by
  simp only [Real.qBracket_def, hq, ↓reduceIte]

/-- Positivity $[x]_q > 0$ for $0 < q < 1$ and $x > 0$. -/
theorem qBracket_pos_of_mem_Ioo {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    0 < Real.qBracket q x := by
  rw [qBracket_eq_one_sub_pow_div hq1.ne]
  exact div_pos (sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 hx)) (sub_pos.mpr hq1)

/-- Positivity $[1 - x]_q > 0$ for $0 < q < 1$ and $x < 1$. -/
theorem qBracket_one_sub_pos {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : x < 1) :
    0 < Real.qBracket q (1 - x) :=
  qBracket_pos_of_mem_Ioo hq0 hq1 (sub_pos.mpr hx)

/-- Complementary $q$-bracket identity $[1 - x]_q = 1 - q^{1 - x} [x]_q$ for $q > 0$. -/
theorem qBracket_one_sub_eq_one_sub_mul {q : ℝ} (hq : 0 < q) (x : ℝ) :
    Real.qBracket q (1 - x) = 1 - q ^ (1 - x) * Real.qBracket q x := by
  have h := Real.qBracket_add hq (1 - x) x
  rw [sub_add_cancel, Real.qBracket_one] at h
  linarith

/-- Sum-product identity $[x]_q + [1 - x]_q = 1 + (1 - q) [x]_q [1 - x]_q$ for $q > 0$. -/
theorem qBracket_add_qBracket_one_sub {q : ℝ} (hq : 0 < q) (x : ℝ) :
    Real.qBracket q x + Real.qBracket q (1 - x) =
      1 + (1 - q) * Real.qBracket q x * Real.qBracket q (1 - x) := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    rw [qBracket_eq_one_sub_pow_div hq1, qBracket_eq_one_sub_pow_div hq1]
    have hpow : q ^ x * q ^ (1 - x) = q := by
      rw [← Real.rpow_add hq, add_sub_cancel, Real.rpow_one]
    field_simp; nlinarith [hpow]

/-- Lower bound $1 \le [x]_q + [1 - x]_q$ for $0 < q < 1$ and $x \in [0, 1]$. -/
theorem one_le_qBracket_add_qBracket_one_sub {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : x ∈ unitInterval) :
    1 ≤ Real.qBracket q x + Real.qBracket q (1 - x) := by
  rw [qBracket_add_qBracket_one_sub hq0 x]
  have h1 := Real.qBracket_nonneg hq0 hx.1
  have h2 := Real.qBracket_nonneg hq0 (sub_nonneg.mpr hx.2)
  have hq : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
  nlinarith [mul_nonneg (mul_nonneg hq h1) h2]

/-- Full neighborhood limit $\lim_{q \to 1} [x]_q = x$ on $\mathcal{N}(1)$. -/
theorem tendsto_qBracket_nhds_one (x : ℝ) :
    Tendsto (fun q ↦ Real.qBracket q x) (𝓝 1) (𝓝 x) := by
  have hd : HasDerivAt (fun q : ℝ ↦ q ^ x) x 1 := by
    simpa using Real.hasDerivAt_rpow_const (Or.inl one_ne_zero : (1 : ℝ) ≠ 0 ∨ 1 ≤ x)
  have hcont : ContinuousAt (Function.update (slope (fun q : ℝ ↦ q ^ x) 1) 1 x) 1 :=
    continuousAt_update_same.mpr hd.tendsto_slope
  have heq : Function.update (slope (fun q : ℝ ↦ q ^ x) 1) 1 x = fun q ↦ Real.qBracket q x := by
    ext q
    by_cases hq1 : q = 1
    · subst hq1; simp
    · rw [Function.update_of_ne hq1, slope_def_field, Real.one_rpow,
        qBracket_eq_one_sub_pow_div hq1]
      have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
      have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
      field_simp; ring
  rw [heq] at hcont; simpa using hcont.tendsto

/-- Punctured limit $\lim_{q \to 1} [x]_q = x$ on $\mathcal{N}_{\neq}(1)$. -/
theorem tendsto_qBracket_one (x : ℝ) :
    Tendsto (fun q ↦ Real.qBracket q x) (𝓝[≠] 1) (𝓝 x) :=
  (tendsto_qBracket_nhds_one x).mono_left nhdsWithin_le_nhds

/-- Complex alternating $-q$-bracket $[x]_{-q} = \frac{1 - (-q)^x}{1 + q}$. -/
noncomputable def qBracketNeg (q x : ℂ) : ℂ := (1 - (-q) ^ x) / (1 + q)

/-- Definitional unfolding of `qBracketNeg`. -/
theorem qBracketNeg_def (q x : ℂ) : qBracketNeg q x = (1 - (-q) ^ x) / (1 + q) := rfl

end QBracketIdentities

/-! ### 3. Modified $q$-Bernstein polynomials (1D, 2D, $\mathbb{Z}$-extended) and operators -/

section ModifiedQBernstein

/-- One-dimensional modified $q$-Bernstein polynomial
$B_{k,n}(x; q) = \binom{n}{k} [x]_q^k [1 - x]_q^{n - k}$ for $k \le n$ and $0$ otherwise. -/
noncomputable def modQBernstein (k n : ℕ) (q x : ℝ) : ℝ :=
  if k ≤ n then
    (n.choose k : ℝ) * (Real.qBracket q x) ^ k * (Real.qBracket q (1 - x)) ^ (n - k)
  else 0

/-- Definitional unfolding of `modQBernstein`. -/
theorem modQBernstein_def (k n : ℕ) (q x : ℝ) :
    modQBernstein k n q x =
      if k ≤ n then
        (n.choose k : ℝ) * (Real.qBracket q x) ^ k * (Real.qBracket q (1 - x)) ^ (n - k)
      else 0 := rfl

/-- Unguarded product form of `modQBernstein` valid for all $k, n \in \mathbb{N}$. -/
theorem modQBernstein_eq_prod (k n : ℕ) (q x : ℝ) :
    modQBernstein k n q x =
      (n.choose k : ℝ) * (Real.qBracket q x) ^ k * (Real.qBracket q (1 - x)) ^ (n - k) := by
  rw [modQBernstein_def]
  split_ifs with h
  · rfl
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp h)]

/-- Vanishing of `modQBernstein` for $n < k$. -/
theorem modQBernstein_of_lt {k n : ℕ} (h : n < k) (q x : ℝ) :
    modQBernstein k n q x = 0 := by simp [modQBernstein_def, not_le.mpr h]

/-- Specialization of `modQBernstein` at $q = 1$ to `bernsteinPolynomial`. -/
theorem modQBernstein_one_left (k n : ℕ) (x : ℝ) :
    modQBernstein k n 1 x = (bernsteinPolynomial ℝ n k).eval x := by
  rw [modQBernstein_eq_prod, Real.qBracket_one_left, Real.qBracket_one_left]
  simp [bernsteinPolynomial]

/-- Nonnegativity of `modQBernstein` for $q > 0$ and $x \in [0, 1]$. -/
theorem modQBernstein_nonneg (k n : ℕ) {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : x ∈ unitInterval) :
    0 ≤ modQBernstein k n q x := by
  rw [modQBernstein_eq_prod]
  have hx1 := Real.qBracket_nonneg hq hx.1
  have hx2 := Real.qBracket_nonneg hq (sub_nonneg.mpr hx.2)
  positivity

/-- Two-dimensional modified $q$-Bernstein polynomial $B_{k,j;n,m}(x, y; q)$ of degree $n + m$,
vanishing when $n < k$ or $m < j$. -/
noncomputable def modQBernstein2D (k j n m : ℕ) (q x y : ℝ) : ℝ :=
  if k ≤ n ∧ j ≤ m then
    (n.choose k : ℝ) * (m.choose j : ℝ) *
      (Real.qBracket q x) ^ k * (Real.qBracket q y) ^ j *
      (Real.qBracket q (1 - x)) ^ (n - k) * (Real.qBracket q (1 - y)) ^ (m - j)
  else 0

/-- Definitional unfolding of `modQBernstein2D`. -/
theorem modQBernstein2D_def (k j n m : ℕ) (q x y : ℝ) :
    modQBernstein2D k j n m q x y =
      if k ≤ n ∧ j ≤ m then
        (n.choose k : ℝ) * (m.choose j : ℝ) *
          (Real.qBracket q x) ^ k * (Real.qBracket q y) ^ j *
          (Real.qBracket q (1 - x)) ^ (n - k) * (Real.qBracket q (1 - y)) ^ (m - j)
      else 0 := rfl

/-- Tensor-product factorization $B_{k,j;n,m}(x, y; q) = B_{k,n}(x; q) B_{j,m}(y; q)$. -/
theorem modQBernstein2D_eq_mul (k j n m : ℕ) (q x y : ℝ) :
    modQBernstein2D k j n m q x y = modQBernstein k n q x * modQBernstein j m q y := by
  rw [modQBernstein2D_def, modQBernstein_def, modQBernstein_def]
  by_cases hk : k ≤ n
  · by_cases hj : j ≤ m
    · simp only [hk, hj, and_self, ↓reduceIte]; ring
    · simp [hk, hj]
  · simp [hk]

/-- Unguarded product form of `modQBernstein2D` valid for all $k, j, n, m \in \mathbb{N}$. -/
theorem modQBernstein2D_eq_prod (k j n m : ℕ) (q x y : ℝ) :
    modQBernstein2D k j n m q x y =
      (n.choose k : ℝ) * (m.choose j : ℝ) *
        (Real.qBracket q x) ^ k * (Real.qBracket q y) ^ j *
        (Real.qBracket q (1 - x)) ^ (n - k) * (Real.qBracket q (1 - y)) ^ (m - j) := by
  rw [modQBernstein2D_eq_mul, modQBernstein_eq_prod, modQBernstein_eq_prod]; ring

/-- Vanishing of `modQBernstein2D` when $n < k$. -/
theorem modQBernstein2D_of_lt_left {k j n m : ℕ} (h : n < k) (q x y : ℝ) :
    modQBernstein2D k j n m q x y = 0 := by simp [modQBernstein2D_def, not_le.mpr h]

/-- Vanishing of `modQBernstein2D` when $m < j$. -/
theorem modQBernstein2D_of_lt_right {k j n m : ℕ} (h : m < j) (q x y : ℝ) :
    modQBernstein2D k j n m q x y = 0 := by simp [modQBernstein2D_def, not_le.mpr h]

/-- Specialization of `modQBernstein2D` at $q = 1$ to `classicalBernstein2D`. -/
theorem modQBernstein2D_one_left (k j n m : ℕ) (x y : ℝ) :
    modQBernstein2D k j n m 1 x y = classicalBernstein2D k j n m x y := by
  simp [modQBernstein2D_def, classicalBernstein2D_def]

/-- Nonnegativity of `modQBernstein2D` for $q > 0$ and $(x, y) \in [0, 1]^2$. -/
theorem modQBernstein2D_nonneg (k j n m : ℕ) {q : ℝ} (hq : 0 < q)
    {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) :
    0 ≤ modQBernstein2D k j n m q x y := by
  rw [modQBernstein2D_eq_mul]
  exact mul_nonneg (modQBernstein_nonneg k n hq hx) (modQBernstein_nonneg j m hq hy)

/-- Integer-indexed extension of `modQBernstein2D`, vanishing when $k < 0$ or $j < 0$. -/
noncomputable def modQBernstein2DInt (k j : ℤ) (n m : ℕ) (q x y : ℝ) : ℝ :=
  if 0 ≤ k ∧ 0 ≤ j then modQBernstein2D k.toNat j.toNat n m q x y else 0

/-- Definitional unfolding of `modQBernstein2DInt`. -/
theorem modQBernstein2DInt_def (k j : ℤ) (n m : ℕ) (q x y : ℝ) :
    modQBernstein2DInt k j n m q x y =
      if 0 ≤ k ∧ 0 ≤ j then modQBernstein2D k.toNat j.toNat n m q x y else 0 := rfl

/-- On natural-number indices, `modQBernstein2DInt` agrees with `modQBernstein2D`. -/
@[simp, grind =]
theorem modQBernstein2DInt_natCast (k j n m : ℕ) (q x y : ℝ) :
    modQBernstein2DInt (k : ℤ) (j : ℤ) n m q x y = modQBernstein2D k j n m q x y := by
  simp [modQBernstein2DInt_def]

/-- Vanishing of `modQBernstein2DInt` when the first integer index is negative. -/
@[simp, grind =]
theorem modQBernstein2DInt_of_neg_left {k : ℤ} (hk : k < 0) (j : ℤ) (n m : ℕ) (q x y : ℝ) :
    modQBernstein2DInt k j n m q x y = 0 := by simp [modQBernstein2DInt_def, not_le.mpr hk]

/-- Vanishing of `modQBernstein2DInt` when the second integer index is negative. -/
@[simp, grind =]
theorem modQBernstein2DInt_of_neg_right (k : ℤ) {j : ℤ} (hj : j < 0) (n m : ℕ) (q x y : ℝ) :
    modQBernstein2DInt k j n m q x y = 0 := by simp [modQBernstein2DInt_def, not_le.mpr hj]

/-- The two-variable modified $q$-Bernstein polynomial $B_{k,j;n,m}(\cdot, \cdot; q)$ bundled
as a continuous function on $I \times I$ for $q > 0$. -/
noncomputable def modQBernstein2DMap (k j n m : ℕ) {q : ℝ} (hq : 0 < q) :
    C(unitInterval × unitInterval, ℝ) where
  toFun p := modQBernstein2D k j n m q p.1 p.2
  continuous_toFun := by
    simp_rw [modQBernstein2D_eq_prod]
    have hq_cont := Real.continuous_qBracket hq
    have hx : Continuous fun p : unitInterval × unitInterval ↦ Real.qBracket q p.1 :=
      hq_cont.comp (continuous_subtype_val.comp continuous_fst)
    have hy : Continuous fun p : unitInterval × unitInterval ↦ Real.qBracket q p.2 :=
      hq_cont.comp (continuous_subtype_val.comp continuous_snd)
    have h1x : Continuous fun p : unitInterval × unitInterval ↦ Real.qBracket q (1 - (p.1 : ℝ)) :=
      hq_cont.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
    have h1y : Continuous fun p : unitInterval × unitInterval ↦ Real.qBracket q (1 - (p.2 : ℝ)) :=
      hq_cont.comp (continuous_const.sub (continuous_subtype_val.comp continuous_snd))
    exact (((((continuous_const.mul (hx.pow k)).mul (hy.pow j)).mul
      (h1x.pow (n - k))).mul (h1y.pow (m - j))))

/-- Pointwise evaluation of `modQBernstein2DMap`. -/
@[simp, grind =]
theorem modQBernstein2DMap_apply (k j n m : ℕ) {q : ℝ} (hq : 0 < q)
    (p : unitInterval × unitInterval) :
    modQBernstein2DMap k j n m hq p = modQBernstein2D k j n m q p.1 p.2 := rfl

/-- Specialization of `modQBernstein2DMap` at $q = 1$ to `classicalBernstein2DMap`. -/
theorem modQBernstein2DMap_one_left (k j n m : ℕ) :
    modQBernstein2DMap k j n m one_pos = classicalBernstein2DMap k j n m := by
  ext p; simp [modQBernstein2D_one_left]

/-- The two-variable modified $q$-Bernstein linear operator $\mathbf{B}_{n,m}(\cdot; \cdot,
\cdot, q)$ on $C([0, 1] \times [0, 1], \mathbb{R})$ for $n, m > 0$ and $q > 0$. -/
noncomputable def modQBernstein2DOp (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    {q : ℝ} (hq : 0 < q) :
    C(unitInterval × unitInterval, ℝ) →ₗ[ℝ] C(unitInterval × unitInterval, ℝ) where
  toFun f :=
    ∑ k : Fin (n + 1), ∑ j : Fin (m + 1),
      f (⟨(k : ℝ) / n, div_nonneg (Nat.cast_nonneg k) (Nat.cast_pos.mpr hn).le,
            (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr k.is_le)⟩,
         ⟨(j : ℝ) / m, div_nonneg (Nat.cast_nonneg j) (Nat.cast_pos.mpr hm).le,
            (div_le_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_le.mpr j.is_le)⟩) •
        modQBernstein2DMap k j n m hq
  map_add' f g := by ext p; simp [Finset.sum_add_distrib, add_smul]
  map_smul' c f := by ext p; simp [Finset.smul_sum, smul_smul]

/-- Definitional unfolding of `modQBernstein2DOp`. -/
theorem modQBernstein2DOp_def (n m : ℕ) (hn : 0 < n) (hm : 0 < m) {q : ℝ} (hq : 0 < q)
    (f : C(unitInterval × unitInterval, ℝ)) :
    modQBernstein2DOp n m hn hm hq f =
      ∑ k : Fin (n + 1), ∑ j : Fin (m + 1),
        f (bernstein.z k, bernstein.z j) • modQBernstein2DMap k j n m hq := rfl

/-- Pointwise evaluation of `modQBernstein2DOp`. -/
@[simp, grind =]
theorem modQBernstein2DOp_apply (n m : ℕ) (hn : 0 < n) (hm : 0 < m) {q : ℝ} (hq : 0 < q)
    (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    modQBernstein2DOp n m hn hm hq f p =
      ∑ k : Fin (n + 1), ∑ j : Fin (m + 1),
        f (bernstein.z k, bernstein.z j) * modQBernstein2D k j n m q p.1 p.2 := by
  simp [modQBernstein2DOp_def]

/-- Specialization of `modQBernstein2DOp` at $q = 1$ to `classicalBernstein2DOp`. -/
theorem modQBernstein2DOp_one_left (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    modQBernstein2DOp n m hn hm one_pos = classicalBernstein2DOp n m hn hm := by
  ext f p; simp [modQBernstein2D_one_left]

end ModifiedQBernstein

/-! ### 4. Generating functions, coefficient uniqueness, formula recovery, limits, and witness -/

section GeneratingFunction

/-- Real generating function
$F_{k,j}(t, q; x, y) = \frac{(t [x]_q)^k (t [y]_q)^j}{k! j!} e^{t ([1 - x]_q + [1 - y]_q)}$. -/
noncomputable def modQGenFun (k j : ℕ) (t q x y : ℝ) : ℝ :=
  (t * Real.qBracket q x) ^ k * (t * Real.qBracket q y) ^ j *
    Real.exp (t * (Real.qBracket q (1 - x) + Real.qBracket q (1 - y))) /
    ((k.factorial : ℝ) * (j.factorial : ℝ))

/-- Definitional unfolding of `modQGenFun`. -/
theorem modQGenFun_def (k j : ℕ) (t q x y : ℝ) :
    modQGenFun k j t q x y =
      (t * Real.qBracket q x) ^ k * (t * Real.qBracket q y) ^ j *
        Real.exp (t * (Real.qBracket q (1 - x) + Real.qBracket q (1 - y))) /
        ((k.factorial : ℝ) * (j.factorial : ℝ)) := rfl

/-- Bivariate modified $q$-Bernstein generating function
$F_{k,j}(t_1, t_2, q; x, y) = \frac{(t_1 [x]_q)^k (t_2 [y]_q)^j}{k! j!}
e^{t_1 [1 - x]_q + t_2 [1 - y]_q}$. -/
noncomputable def modQGenFunBivar (k j : ℕ) (t₁ t₂ q x y : ℝ) : ℝ :=
  (t₁ * Real.qBracket q x) ^ k * (t₂ * Real.qBracket q y) ^ j *
    Real.exp (t₁ * Real.qBracket q (1 - x) + t₂ * Real.qBracket q (1 - y)) /
    ((k.factorial : ℝ) * (j.factorial : ℝ))

/-- Definitional unfolding of `modQGenFunBivar`. -/
theorem modQGenFunBivar_def (k j : ℕ) (t₁ t₂ q x y : ℝ) :
    modQGenFunBivar k j t₁ t₂ q x y =
      (t₁ * Real.qBracket q x) ^ k * (t₂ * Real.qBracket q y) ^ j *
        Real.exp (t₁ * Real.qBracket q (1 - x) + t₂ * Real.qBracket q (1 - y)) /
        ((k.factorial : ℝ) * (j.factorial : ℝ)) := rfl

/-- Diagonal specialization of `modQGenFunBivar` to `modQGenFun`. -/
theorem modQGenFunBivar_diag (k j : ℕ) (t q x y : ℝ) :
    modQGenFunBivar k j t t q x y = modQGenFun k j t q x y := by
  rw [modQGenFunBivar_def, modQGenFun_def]; congr 2; ring_nf

/-- Complex-time generating function
$F_{k,j}(t, q; x, y) = \frac{(t [x]_q)^k (t [y]_q)^j}{k! j!}
e^{t ([1 - x]_q + [1 - y]_q)}$ for $t \in \mathbb{C}$. -/
noncomputable def modQGenFunC (k j : ℕ) (t : ℂ) (q x y : ℝ) : ℂ :=
  (t * (Real.qBracket q x : ℂ)) ^ k * (t * (Real.qBracket q y : ℂ)) ^ j *
    Complex.exp (t * ((Real.qBracket q (1 - x) : ℂ) + (Real.qBracket q (1 - y) : ℂ))) /
    ((k.factorial : ℂ) * (j.factorial : ℂ))

/-- Definitional unfolding of `modQGenFunC`. -/
theorem modQGenFunC_def (k j : ℕ) (t : ℂ) (q x y : ℝ) :
    modQGenFunC k j t q x y =
      (t * (Real.qBracket q x : ℂ)) ^ k * (t * (Real.qBracket q y : ℂ)) ^ j *
        Complex.exp (t * ((Real.qBracket q (1 - x) : ℂ) + (Real.qBracket q (1 - y) : ℂ))) /
        ((k.factorial : ℂ) * (j.factorial : ℂ)) := rfl

/-- On real parameters $t \in \mathbb{R}$, `modQGenFunC` coincides with `modQGenFun`. -/
theorem modQGenFunC_ofReal (k j : ℕ) (t q x y : ℝ) :
    modQGenFunC k j (t : ℂ) q x y = (modQGenFun k j t q x y : ℂ) := by
  rw [modQGenFunC_def, modQGenFun_def]; push_cast; rfl

/-- Specialization of `modQGenFun` at $q = 1$ to `classicalGenFun`. -/
theorem modQGenFun_one_left (k j : ℕ) (t x y : ℝ) :
    modQGenFun k j t 1 x y = classicalGenFun k j t x y := by
  rw [modQGenFun_def, classicalGenFun_def]
  simp only [Real.qBracket_one_left]
  congr 2; ring_nf

/-- Specialization of `modQGenFunBivar` at $q = 1$ to `classicalGenFunBivar`. -/
theorem modQGenFunBivar_one_left (k j : ℕ) (t₁ t₂ x y : ℝ) :
    modQGenFunBivar k j t₁ t₂ 1 x y = classicalGenFunBivar k j t₁ t₂ x y := by
  rw [modQGenFunBivar_def, classicalGenFunBivar_def]; simp

/-- Bivariate `HasSum` expansion of `modQGenFunBivar` over $\mathbb{N} \times \mathbb{N}$. -/
theorem hasSum_modQBernstein2D_bivar (k j : ℕ) (t₁ t₂ q x y : ℝ) :
    HasSum
      (fun p : ℕ × ℕ ↦
        modQBernstein2D k j p.1 p.2 q x y *
          (t₁ ^ p.1 / (p.1.factorial : ℝ)) * (t₂ ^ p.2 / (p.2.factorial : ℝ)))
      (modQGenFunBivar k j t₁ t₂ q x y) := by
  simpa only [modQBernstein2D_def, modQGenFunBivar_def] using
    hasSum_bernstein2D_series (Real.qBracket q x) (Real.qBracket q (1 - x))
      (Real.qBracket q y) (Real.qBracket q (1 - y)) k j t₁ t₂

/-- Shifted bivariate `HasSum` expansion of `modQGenFunBivar` over indices $n \ge k, m \ge j$. -/
theorem hasSum_modQBernstein2D_bivar_shifted (k j : ℕ) (t₁ t₂ q x y : ℝ) :
    HasSum
      (fun p : ℕ × ℕ ↦
        modQBernstein2D k j (p.1 + k) (p.2 + j) q x y *
          (t₁ ^ (p.1 + k) / ((p.1 + k).factorial : ℝ)) *
          (t₂ ^ (p.2 + j) / ((p.2 + j).factorial : ℝ)))
      (modQGenFunBivar k j t₁ t₂ q x y) := by
  simpa only [modQBernstein2D_def, Nat.le_add_left, and_self, ↓reduceIte, Nat.add_sub_cancel,
    modQGenFunBivar_def] using
    hasSum_bernstein2D_series_shifted (Real.qBracket q x) (Real.qBracket q (1 - x))
      (Real.qBracket q y) (Real.qBracket q (1 - y)) k j t₁ t₂

/-- Univariate `HasSum` expansion of `modQGenFun` over $\mathbb{N} \times \mathbb{N}$. -/
theorem hasSum_modQBernstein2D (k j : ℕ) (t q x y : ℝ) :
    HasSum
      (fun p : ℕ × ℕ ↦
        modQBernstein2D k j p.1 p.2 q x y *
          (t ^ p.1 / (p.1.factorial : ℝ)) * (t ^ p.2 / (p.2.factorial : ℝ)))
      (modQGenFun k j t q x y) := by
  simpa only [modQGenFunBivar_diag] using hasSum_modQBernstein2D_bivar k j t t q x y

/-- Iterated `tsum` expansion of `modQGenFun` over $\mathbb{N} \times \mathbb{N}$. -/
theorem tsum_modQBernstein2D (k j : ℕ) (t q x y : ℝ) :
    modQGenFun k j t q x y =
      ∑' n : ℕ, ∑' m : ℕ,
        modQBernstein2D k j n m q x y *
          (t ^ n / (n.factorial : ℝ)) * (t ^ m / (m.factorial : ℝ)) := by
  have h := hasSum_modQBernstein2D k j t q x y
  rw [← h.tsum_eq, h.summable.tsum_prod]

/-- Shifted `HasSum` expansion of `modQGenFun` over indices $n \ge k, m \ge j$. -/
theorem hasSum_modQBernstein2D_shifted (k j : ℕ) (t q x y : ℝ) :
    HasSum
      (fun p : ℕ × ℕ ↦
        modQBernstein2D k j (p.1 + k) (p.2 + j) q x y *
          (t ^ (p.1 + k) / ((p.1 + k).factorial : ℝ)) *
          (t ^ (p.2 + j) / ((p.2 + j).factorial : ℝ)))
      (modQGenFun k j t q x y) := by
  simpa only [modQGenFunBivar_diag] using hasSum_modQBernstein2D_bivar_shifted k j t t q x y

/-- Shifted iterated `tsum` expansion of `modQGenFun` over indices $n \ge k, m \ge j$. -/
theorem tsum_modQBernstein2D_shifted (k j : ℕ) (t q x y : ℝ) :
    modQGenFun k j t q x y =
      ∑' r : ℕ, ∑' s : ℕ,
        modQBernstein2D k j (r + k) (s + j) q x y *
          (t ^ (r + k) / ((r + k).factorial : ℝ)) *
          (t ^ (s + j) / ((s + j).factorial : ℝ)) := by
  have h := hasSum_modQBernstein2D_shifted k j t q x y
  rw [← h.tsum_eq, h.summable.tsum_prod]

/-- Uniqueness of bivariate exponential generating coefficients for `modQGenFunBivar`. -/
theorem modQBernstein2D_eq_of_hasSum_bivar (k j : ℕ) (q x y : ℝ) {c : ℕ → ℕ → ℝ}
    (hc : ∀ t₁ t₂ : ℝ,
      HasSum
        (fun p : ℕ × ℕ ↦
          c p.1 p.2 * (t₁ ^ p.1 / (p.1.factorial : ℝ)) * (t₂ ^ p.2 / (p.2.factorial : ℝ)))
        (modQGenFunBivar k j t₁ t₂ q x y))
    (n m : ℕ) :
    c n m = modQBernstein2D k j n m q x y :=
  @eq_of_hasSum_bivar c (fun a b ↦ modQBernstein2D k j a b q x y)
    (fun t₁ t₂ ↦ modQGenFunBivar k j t₁ t₂ q x y) hc
    (fun t₁ t₂ ↦ hasSum_modQBernstein2D_bivar k j t₁ t₂ q x y) n m

/-- Closed-form piecewise formula for `modQBernstein2D` recovered by bivariate generating-series
coefficient comparison. -/
theorem modQBernstein2D_formula (k j n m : ℕ) (q x y : ℝ) :
    modQBernstein2D k j n m q x y =
      if k ≤ n ∧ j ≤ m then
        (n.choose k : ℝ) * (m.choose j : ℝ) *
          (Real.qBracket q x) ^ k * (Real.qBracket q y) ^ j *
          (Real.qBracket q (1 - x)) ^ (n - k) * (Real.qBracket q (1 - y)) ^ (m - j)
      else 0 := by
  let c : ℕ → ℕ → ℝ := fun a b ↦
    if k ≤ a ∧ j ≤ b then
      (a.choose k : ℝ) * (b.choose j : ℝ) *
        (Real.qBracket q x) ^ k * (Real.qBracket q y) ^ j *
        (Real.qBracket q (1 - x)) ^ (a - k) * (Real.qBracket q (1 - y)) ^ (b - j)
    else 0
  have hc : ∀ t₁ t₂ : ℝ,
      HasSum
        (fun p : ℕ × ℕ ↦
          c p.1 p.2 * (t₁ ^ p.1 / (p.1.factorial : ℝ)) * (t₂ ^ p.2 / (p.2.factorial : ℝ)))
        (modQGenFunBivar k j t₁ t₂ q x y) := fun t₁ t₂ ↦ by
    simpa only [c, modQGenFunBivar_def] using
      hasSum_bernstein2D_series (Real.qBracket q x) (Real.qBracket q (1 - x))
        (Real.qBracket q y) (Real.qBracket q (1 - y)) k j t₁ t₂
  exact (modQBernstein2D_eq_of_hasSum_bivar k j q x y hc n m).symm

/-- Punctured limit $\lim_{q \to 1} F_{k,j}(t, q; x, y) = F_{k,j}(t; x, y)$ on
$\mathcal{N}_{\neq}(1)$. -/
theorem tendsto_modQGenFun_one (k j : ℕ) (t x y : ℝ) :
    Tendsto (fun q ↦ modQGenFun k j t q x y) (𝓝[≠] 1) (𝓝 (classicalGenFun k j t x y)) := by
  simp_rw [modQGenFun_def, classicalGenFun_def]
  have hlim : (t * x) ^ k * (t * y) ^ j * Real.exp (t * ((1 - x) + (1 - y))) /
      ((k.factorial : ℝ) * (j.factorial : ℝ)) =
      (t * x) ^ k * (t * y) ^ j * Real.exp (t * (2 - (x + y))) /
        ((k.factorial : ℝ) * (j.factorial : ℝ)) := by congr 2; ring_nf
  rw [← hlim]
  exact (((((tendsto_const_nhds.mul (tendsto_qBracket_one x)).pow k).mul
    ((tendsto_const_nhds.mul (tendsto_qBracket_one y)).pow j)).mul
      (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul ((tendsto_qBracket_one (1 - x)).add
          (tendsto_qBracket_one (1 - y))))))).div_const _

/-- Punctured limit $\lim_{q \to 1} B_{k,j;n,m}(x, y; q) = B_{k,j;n,m}(x, y)$ on
$\mathcal{N}_{\neq}(1)$. -/
theorem tendsto_modQBernstein2D_one (k j n m : ℕ) (x y : ℝ) :
    Tendsto (fun q ↦ modQBernstein2D k j n m q x y) (𝓝[≠] 1)
      (𝓝 (classicalBernstein2D k j n m x y)) := by
  simp_rw [modQBernstein2D_eq_prod, classicalBernstein2D_eq_prod]
  exact ((((tendsto_const_nhds.mul ((tendsto_qBracket_one x).pow k)).mul
    ((tendsto_qBracket_one y).pow j)).mul
      ((tendsto_qBracket_one (1 - x)).pow (n - k))).mul
        ((tendsto_qBracket_one (1 - y)).pow (m - j)))

/-- Non-vacuity positivity witness: $B_{1,1;2,2}(1/2, 1/3; 1/2) > 0$. -/
theorem modQBernstein2D_pos_witness :
    0 < modQBernstein2D 1 1 2 2 (1 / 2) (1 / 2) (1 / 3) := by
  rw [modQBernstein2D_eq_prod]
  have h1 := qBracket_pos_of_mem_Ioo (q := 1 / 2) (x := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  have h2 := qBracket_pos_of_mem_Ioo (q := 1 / 2) (x := 1 / 3) (by norm_num) (by norm_num)
    (by norm_num)
  have h3 := qBracket_one_sub_pos (q := 1 / 2) (x := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  have h4 := qBracket_one_sub_pos (q := 1 / 2) (x := 1 / 3) (by norm_num) (by norm_num)
    (by norm_num)
  have hc1 : (0 : ℝ) < (Nat.choose 2 1 : ℝ) := by norm_num
  positivity

end GeneratingFunction

end Papers.arxiv_1205_4192

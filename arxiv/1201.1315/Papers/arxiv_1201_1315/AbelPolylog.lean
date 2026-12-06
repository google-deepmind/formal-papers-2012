module

/- Source paper attribution (adapted work):
   Adapted from: Serkan Araci, Mehmet Acikgoz, Kyoung-Ho Park, and Hassan Jolany,
   "A unification of the multiple twisted Euler and Genocchi numbers and polynomials
   associated with p-adic q-integral on Z_p at q=-1", arXiv:1201.1315 (v1),
   https://arxiv.org/abs/1201.1315 (Bull. Malays. Math. Sci. Soc. 37(2) (2014) 543-554).
   Copyright (c) 2012 the authors, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
   (Sections 5-6, Disclaimer of Warranties and Limitation on Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Abel-Regularized Polylogarithm Continuation on the Closed Unit Disk

This module develops the order-$K$ Abel-regularized partial sum `abelPolylogPart`
providing the analytic continuation of $\mathrm{Li}_s(z) = \sum_{m=0}^\infty z^{m+1} (m+1)^{-s}$
from $\mathrm{Re}(s) > 1$ to the half-plane $\mathrm{Re}(s) > 1 - K$ for every complex
parameter $z$ with $\lVert z \rVert \le 1$ and $z \ne 1$.

## Main declarations

- `abelPolylogPart`: order-$K$ iterated forward-difference Abel regularization.
- `abelPolylogPart_def`: explicit definitional equation for `abelPolylogPart`.
- `summable_abelPolylogPart_tail`: absolute convergence of the tail series on
  $\mathrm{Re}(s) > 1 - K$ whenever $\lVert z \rVert \le 1$.
- `differentiableOn_abelPolylogPart`: holomorphy of `s ↦ abelPolylogPart z s K` on
  $\{s : \mathbb{C} \mid 1 - K < \mathrm{Re}(s)\}$.
- `abelPolylogPart_eq_tsum_of_one_lt_re`: agreement with the Dirichlet series on
  $\mathrm{Re}(s) > 1$.
- `abelPolylogPart_eq_abelPolylogPart`: order-$K$ independence on overlapping
  half-planes.

## Source correspondence (`main.tex`, `arXiv:1201.1315v1`)

- Section 3 (`lines 1244–1285`): unit-disk boundary regularization supporting the analytic
  continuation of the multiple twisted Ozden zeta function $\zeta_{\beta, w}^{(h)}(s : k, a, b)$.

## Formalization notes

None.
-/

public section

open Complex Finset MeasureTheory Set
open scoped fwdDiff Interval NNReal Topology

namespace Papers.arxiv_1201_1315

section AbelPolylogPart

/-- Order-$K$ Abel-regularized polylogarithm partial sum, convergent for $\mathrm{Re}(s) > 1 - K$
whenever $\lVert z \rVert \le 1$ and $z \ne 1$. -/
@[expose] noncomputable def abelPolylogPart (z s : ℂ) (K : ℕ) : ℂ :=
  (∑ j ∈ range K, (z / (1 - z)) ^ (j + 1) * Δ_[1]^[j] (fun r : ℂ ↦ (r + 1) ^ (-s)) 0) +
    (z / (1 - z)) ^ K *
      ∑' m : ℕ, z ^ (m + 1) * Δ_[1]^[K] (fun r : ℂ ↦ (r + 1) ^ (-s)) (m : ℂ)

/-- Explicit definitional formula for `abelPolylogPart`. -/
theorem abelPolylogPart_def (z s : ℂ) (K : ℕ) :
    abelPolylogPart z s K =
      (∑ j ∈ range K, (z / (1 - z)) ^ (j + 1) * Δ_[1]^[j] (fun r : ℂ ↦ (r + 1) ^ (-s)) 0) +
        (z / (1 - z)) ^ K *
          ∑' m : ℕ, z ^ (m + 1) * Δ_[1]^[K] (fun r : ℂ ↦ (r + 1) ^ (-s)) (m : ℂ) := rfl

private lemma hasDerivAt_add_const_cpow_neg (a : ℝ) (c : ℂ) {u : ℝ} (hu : 0 < a + u + 1) :
    HasDerivAt (fun v : ℝ ↦ ((a + v + 1 : ℝ) : ℂ) ^ (-c))
      ((-c) * ((a + u + 1 : ℝ) : ℂ) ^ (-(c + 1))) u := by
  have hc1 : HasDerivAt (fun w : ℂ ↦ w ^ (-c)) ((-c) * ((a + u + 1 : ℝ) : ℂ) ^ (-c - 1))
      ((a + u + 1 : ℝ) : ℂ) :=
    (hasStrictDerivAt_cpow_const (mem_slitPlane_iff.mpr (Or.inl (by simpa using hu)))).hasDerivAt
  have hc2 : HasDerivAt (fun v : ℝ ↦ ((a + v + 1 : ℝ) : ℂ)) (1 : ℂ) u := by
    simpa using (((hasDerivAt_id u).const_add a).add_const (1 : ℝ)).ofReal_comp
  simpa only [Function.comp_def, mul_one, show -c - 1 = -(c + 1) by ring] using hc1.comp u hc2

private lemma real_add_one_cpow_neg_sub_eq_integral (c : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ((x + 1 + 1 : ℝ) : ℂ) ^ (-c) - ((x + 1 : ℝ) : ℂ) ^ (-c) =
      ∫ u in (0 : ℝ)..1, (-c) * ((x + u + 1 : ℝ) : ℂ) ^ (-(c + 1)) := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun v : ℝ ↦ ((x + v + 1 : ℝ) : ℂ) ^ (-c))
      ((-c) * ((x + u + 1 : ℝ) : ℂ) ^ (-(c + 1))) u := fun u hu ↦
    hasDerivAt_add_const_cpow_neg x c (by rw [Set.uIcc_of_le zero_le_one] at hu; linarith [hu.1])
  have hcont : ContinuousOn (fun u : ℝ ↦ (-c) * ((x + u + 1 : ℝ) : ℂ) ^ (-(c + 1)))
      (Set.uIcc (0 : ℝ) 1) := ContinuousOn.const_smul (fun u hu ↦
    (hasDerivAt_add_const_cpow_neg x (c + 1)
      (by rw [Set.uIcc_of_le zero_le_one] at hu; linarith [hu.1])).continuousAt.continuousWithinAt)
    (-c)
  simpa only [add_zero] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm

private lemma fwdDiff_iter_real_add_one_cpow_neg_succ (k : ℕ) (c : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    Δ_[1]^[k + 1] (fun r : ℝ ↦ ((r + 1 : ℝ) : ℂ) ^ (-c)) x = ∫ u in (0 : ℝ)..1,
      (-c) * Δ_[1]^[k] (fun r : ℝ ↦ ((r + 1 : ℝ) : ℂ) ^ (-(c + 1))) (x + u) := by
  rw [show Δ_[1]^[k + 1] (fun r : ℝ ↦ ((r + 1 : ℝ) : ℂ) ^ (-c)) x =
      Δ_[1]^[k] (fun r : ℝ ↦ ((r + 1 : ℝ) : ℂ) ^ (-c)) (x + 1) -
        Δ_[1]^[k] (fun r : ℝ ↦ ((r + 1 : ℝ) : ℂ) ^ (-c)) x from by
      rw [Function.iterate_succ_apply']; rfl,
    fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, ← sum_sub_distrib]
  have hsum : ∑ j ∈ range (k + 1),
      ((((-1 : ℤ) ^ (k - j) * ↑(k.choose j)) • ((x + 1 + j • (1 : ℝ) + 1 : ℝ) : ℂ) ^ (-c)) -
       (((-1 : ℤ) ^ (k - j) * ↑(k.choose j)) • ((x + j • (1 : ℝ) + 1 : ℝ) : ℂ) ^ (-c))) =
      ∑ j ∈ range (k + 1), ∫ u in (0 : ℝ)..1, ((-1 : ℤ) ^ (k - j) * ↑(k.choose j)) •
        ((-c) * ((x + u + j • (1 : ℝ) + 1 : ℝ) : ℂ) ^ (-(c + 1))) := by
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    rw [← mul_sub, intervalIntegral.integral_const_mul,
      show ((x + 1 + (j : ℝ) + 1 : ℝ) : ℂ) ^ (-c) - ((x + (j : ℝ) + 1 : ℝ) : ℂ) ^ (-c) =
          ((x + (j : ℝ) + 1 + 1 : ℝ) : ℂ) ^ (-c) - ((x + (j : ℝ) + 1 : ℝ) : ℂ) ^ (-c) by
        ring_nf,
      real_add_one_cpow_neg_sub_eq_integral c (by positivity)]
    congr 1; exact intervalIntegral.integral_congr fun u _ ↦ by ring_nf
  have hint_fn : ∀ j ∈ range (k + 1), IntervalIntegrable (fun u : ℝ ↦
      ((-1 : ℤ) ^ (k - j) * ↑(k.choose j)) •
        ((-c) * ((x + u + j • (1 : ℝ) + 1 : ℝ) : ℂ) ^ (-(c + 1))))
      MeasureTheory.volume 0 1 := fun j _ ↦ ContinuousOn.intervalIntegrable <|
    ContinuousOn.const_smul (ContinuousOn.const_smul (fun u hu ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hpos : 0 < (x + j) + u + 1 := by linarith [hu.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      simpa only [nsmul_eq_mul, mul_one, add_assoc, add_left_comm] using
        (hasDerivAt_add_const_cpow_neg (x + j) (c + 1) hpos).continuousAt.continuousWithinAt)
      (-c)) _
  rw [hsum, ← intervalIntegral.integral_finsetSum hint_fn]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_; rw [fwdDiff_iter_eq_sum_shift, mul_sum]
  exact sum_congr rfl fun j _ ↦ by simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]; ring

private lemma fwdDiff_iter_real_add_one_cpow_neg_bound {k : ℕ} {c : ℂ} (hc : 0 ≤ c.re + k)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖Δ_[1]^[k] (fun r : ℝ ↦ ((r + 1 : ℝ) : ℂ) ^ (-c)) x‖ ≤
      (∏ i ∈ range k, (‖c‖ + (i : ℝ))) * ((x + 1) ^ (-(c.re + k))) := by
  induction k generalizing c x with
  | zero =>
    rw [Function.iterate_zero, id_eq, range_zero, Finset.prod_empty, one_mul, Nat.cast_zero,
      add_zero, norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
  | succ k ih =>
    rw [fwdDiff_iter_real_add_one_cpow_neg_succ k c hx]
    have hc1 : 0 ≤ (c + 1).re + k := by
      simp only [add_re, one_re, Nat.cast_add, Nat.cast_one] at hc ⊢; linarith
    have hbound : ∀ u ∈ Ι (0 : ℝ) 1,
        ‖(-c) * Δ_[1]^[k] (fun r : ℝ ↦ ((r + 1 : ℝ) : ℂ) ^ (-(c + 1))) (x + u)‖ ≤
          (∏ i ∈ range (k + 1), (‖c‖ + (i : ℝ))) *
            ((x + 1) ^ (-(c.re + ((k + 1 : ℕ) : ℝ)))) := fun u hu ↦ by
      rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at hu
      have hprod_le : ∏ i ∈ range k, (‖c + 1‖ + (i : ℝ)) ≤
          ∏ i ∈ range k, (‖c‖ + ((i + 1 : ℕ) : ℝ)) :=
        prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ _ ↦ by
          have htri : ‖c + 1‖ ≤ ‖c‖ + 1 := by simpa using norm_add_le c 1
          push_cast; linarith
      have hrpow_le : (x + u + 1) ^ (-((c + 1).re + (k : ℝ))) ≤
          (x + 1) ^ (-(c.re + ((k + 1 : ℕ) : ℝ))) := by
        rw [show -((c + 1).re + (k : ℝ)) = -(c.re + ((k + 1 : ℕ) : ℝ)) by
          simp only [add_re, one_re, Nat.cast_add, Nat.cast_one]; ring]
        exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hu.1]) (by linarith)
      calc ‖(-c) * Δ_[1]^[k] (fun r : ℝ ↦ ((r + 1 : ℝ) : ℂ) ^ (-(c + 1))) (x + u)‖
          = ‖c‖ * ‖Δ_[1]^[k] (fun r : ℝ ↦ ((r + 1 : ℝ) : ℂ) ^ (-(c + 1))) (x + u)‖ := by
              rw [norm_mul, norm_neg]
        _ ≤ ‖c‖ * ((∏ i ∈ range k, (‖c‖ + ((i + 1 : ℕ) : ℝ))) *
              ((x + 1) ^ (-(c.re + ((k + 1 : ℕ) : ℝ))))) :=
            mul_le_mul_of_nonneg_left ((ih hc1 (by linarith [hu.1])).trans
              (mul_le_mul hprod_le hrpow_le (Real.rpow_nonneg (by linarith [hu.1]) _)
                (prod_nonneg fun _ _ ↦ by positivity))) (norm_nonneg c)
        _ = _ := by
          have hpeq : ‖c‖ * ∏ i ∈ range k, (‖c‖ + ((i + 1 : ℕ) : ℝ)) =
              ∏ i ∈ range (k + 1), (‖c‖ + (i : ℝ)) := by
            rw [prod_range_succ']; simp only [Nat.cast_zero, add_zero, mul_comm]
          rw [← mul_assoc, hpeq]
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma norm_fwdDiff_iter_add_one_cpow_neg_le {s : ℂ} {k : ℕ} (hk : 0 ≤ s.re + k)
    (m : ℕ) :
    ‖Δ_[1]^[k] (fun r : ℂ ↦ (r + 1) ^ (-s)) (m : ℂ)‖ ≤
      (∏ i ∈ range k, (‖s‖ + (i : ℝ))) * ((m + 1 : ℝ) ^ (-(s.re + k))) := by
  have heq : Δ_[1]^[k] (fun r : ℂ ↦ (r + 1) ^ (-s)) (m : ℂ) =
      Δ_[1]^[k] (fun r : ℝ ↦ ((r + 1 : ℝ) : ℂ) ^ (-s)) (m : ℝ) := by
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
    exact sum_congr rfl fun _ _ ↦ by congr 1; simp only [nsmul_eq_mul, mul_one]; push_cast; rfl
  rw [heq]; simpa using fwdDiff_iter_real_add_one_cpow_neg_bound hk (Nat.cast_nonneg m)

private lemma differentiable_fwdDiff_iter_add_one_cpow_neg (k m : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ Δ_[1]^[k] (fun r : ℂ ↦ (r + 1) ^ (-s)) (m : ℂ)) := by
  have hfn : (fun s : ℂ ↦ Δ_[1]^[k] (fun r : ℂ ↦ (r + 1) ^ (-s)) (m : ℂ)) =
      fun s : ℂ ↦ ∑ j ∈ range (k + 1),
        (((-1 : ℤ) ^ (k - j) * ↑(k.choose j)) : ℂ) * ((m + j + 1 : ℕ) : ℂ) ^ (-s) := by
    ext s; rw [fwdDiff_iter_eq_sum_shift]
    exact sum_congr rfl fun _ _ ↦ by
      simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]; push_cast; ring_nf
  rw [hfn]; exact Differentiable.fun_sum fun _ _ ↦ ((differentiable_id.neg).const_cpow
    (.inl (Nat.cast_ne_zero.mpr (by omega)))).const_mul _

/-- Summability of the order-$K$ Abel-regularized polylogarithm remainder series on
$\mathrm{Re}(s) > 1 - K$ whenever $\lVert z \rVert \le 1$. -/
theorem summable_abelPolylogPart_tail {z s : ℂ} (hz : ‖z‖ ≤ 1) {K : ℕ}
    (hs : 1 - (K : ℝ) < s.re) :
    Summable (fun m : ℕ ↦ z ^ (m + 1) * Δ_[1]^[K] (fun r : ℂ ↦ (r + 1) ^ (-s)) (m : ℂ)) := by
  have hdom : Summable (fun m : ℕ ↦
      (∏ i ∈ range K, (‖s‖ + (i : ℝ))) * ((m + 1 : ℝ) ^ (-(s.re + K)))) := by
    have hr := Real.summable_nat_rpow.mpr (by linarith : -(s.re + K) < -1)
    rw [← summable_nat_add_iff (k := 1)] at hr
    exact (hr.congr fun m ↦ by push_cast; rfl).mul_left _
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  calc ‖z ^ (m + 1) * Δ_[1]^[K] (fun r : ℂ ↦ (r + 1) ^ (-s)) (m : ℂ)‖
      = ‖z‖ ^ (m + 1) * ‖Δ_[1]^[K] (fun r : ℂ ↦ (r + 1) ^ (-s)) (m : ℂ)‖ := by
          rw [norm_mul, norm_pow]
    _ ≤ 1 * ‖Δ_[1]^[K] (fun r : ℂ ↦ (r + 1) ^ (-s)) (m : ℂ)‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg z) hz) (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact norm_fwdDiff_iter_add_one_cpow_neg_le (by linarith) m

/-- Complex differentiability of `s ↦ abelPolylogPart z s K` on $\{1 - K < \mathrm{Re}(s)\}$. -/
theorem differentiableOn_abelPolylogPart {z : ℂ} (hz : ‖z‖ ≤ 1) (K : ℕ) :
    DifferentiableOn ℂ (fun s : ℂ ↦ abelPolylogPart z s K) {s : ℂ | 1 - (K : ℝ) < s.re} := by
  have hd_sum : Differentiable ℂ (fun s : ℂ ↦
      ∑ j ∈ range K, (z / (1 - z)) ^ (j + 1) * Δ_[1]^[j] (fun r : ℂ ↦ (r + 1) ^ (-s)) 0) :=
    Differentiable.fun_sum fun j _ ↦ by
      simpa using (differentiable_fwdDiff_iter_add_one_cpow_neg j 0).const_mul _
  have hd_tail : DifferentiableOn ℂ (fun s : ℂ ↦
      ∑' m : ℕ, z ^ (m + 1) * Δ_[1]^[K] (fun r : ℂ ↦ (r + 1) ^ (-s)) (m : ℂ))
      {s : ℂ | 1 - (K : ℝ) < s.re} := fun s₀ hs₀ ↦ by
    change 1 - (K : ℝ) < s₀.re at hs₀
    let σ : ℝ := (s₀.re + (1 - (K : ℝ))) / 2
    let R : ℝ := ‖s₀‖ + 1
    let U : Set ℂ := {s : ℂ | σ < s.re ∧ ‖s‖ < R}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
    have hs₀_U : s₀ ∈ U := ⟨by dsimp [σ]; linarith, by dsimp [R]; linarith⟩
    have hu_sum : Summable (fun m : ℕ ↦
        (∏ i ∈ range K, (R + (i : ℝ))) * ((m + 1 : ℝ) ^ (-(σ + K)))) := by
      have hr := Real.summable_nat_rpow.mpr (by dsimp [σ]; linarith : -(σ + K) < -1)
      rw [← summable_nat_add_iff (k := 1)] at hr
      exact (hr.congr fun m ↦ by push_cast; rfl).mul_left _
    have hd_U := differentiableOn_tsum_of_summable_norm hu_sum
      (fun m ↦ ((differentiable_fwdDiff_iter_add_one_cpow_neg K m).const_mul _).differentiableOn)
      hU_open fun m w hw ↦ by
        have hw1 : σ < w.re := hw.1
        have hw2 : ‖w‖ < R := hw.2
        have hwk : 0 ≤ w.re + K := by dsimp [σ] at hw1; linarith
        calc ‖z ^ (m + 1) * Δ_[1]^[K] (fun r : ℂ ↦ (r + 1) ^ (-w)) (m : ℂ)‖
            = ‖z‖ ^ (m + 1) * ‖Δ_[1]^[K] (fun r : ℂ ↦ (r + 1) ^ (-w)) (m : ℂ)‖ := by
                rw [norm_mul, norm_pow]
          _ ≤ 1 * ((∏ i ∈ range K, (‖w‖ + (i : ℝ))) * ((m + 1 : ℝ) ^ (-(w.re + K)))) :=
              mul_le_mul (pow_le_one₀ (norm_nonneg z) hz)
                (norm_fwdDiff_iter_add_one_cpow_neg_le hwk m) (norm_nonneg _) zero_le_one
          _ ≤ (∏ i ∈ range K, (R + (i : ℝ))) * ((m + 1 : ℝ) ^ (-(σ + K))) := by
              rw [one_mul]; dsimp only [σ] at hw1 ⊢
              exact mul_le_mul
                (prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ _ ↦ by linarith)
                (Real.rpow_le_rpow_of_exponent_le
                  (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)) (by linarith))
                (by positivity) (prod_nonneg fun _ _ ↦ by positivity)
    exact (hd_U.differentiableAt (hU_open.mem_nhds hs₀_U)).differentiableWithinAt
  exact hd_sum.differentiableOn.add (hd_tail.const_mul _)

private lemma abel_summation_step {z : ℂ} (hz1 : z ≠ 1) {g : ℕ → ℂ}
    (hg : Summable (fun m : ℕ ↦ z ^ (m + 1) * g m))
    (hg1 : Summable (fun m : ℕ ↦ z ^ (m + 1) * g (m + 1))) :
    ∑' m : ℕ, z ^ (m + 1) * g m =
      (z / (1 - z)) * g 0 + (z / (1 - z)) * ∑' m : ℕ, z ^ (m + 1) * (g (m + 1) - g m) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hshift : z * ∑' m : ℕ, z ^ (m + 1) * g (m + 1) =
      (∑' m : ℕ, z ^ (m + 1) * g m) - z * g 0 := by
    have heq := hg.tsum_eq_zero_add
    have hmul : ∑' m : ℕ, z ^ (m + 1 + 1) * g (m + 1) =
        z * ∑' m : ℕ, z ^ (m + 1) * g (m + 1) := by
      rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by rw [pow_succ']; ring
    rw [pow_one, hmul] at heq; linear_combination -heq
  have htsum : (∑' m : ℕ, z ^ (m + 1) * (g (m + 1) - g m)) =
      (∑' m : ℕ, z ^ (m + 1) * g (m + 1)) - ∑' m : ℕ, z ^ (m + 1) * g m := by
    rw [← hg1.tsum_sub hg]; exact tsum_congr fun m ↦ mul_sub _ _ _
  calc ∑' m : ℕ, z ^ (m + 1) * g m
      = (1 - z)⁻¹ * ((1 - z) * ∑' m : ℕ, z ^ (m + 1) * g m) := by rw [inv_mul_cancel_left₀ h1z]
    _ = (1 - z)⁻¹ * (z * g 0 + z * ((∑' m : ℕ, z ^ (m + 1) * g (m + 1)) -
          ∑' m : ℕ, z ^ (m + 1) * g m)) := by congr 1; linear_combination -hshift
    _ = _ := by rw [htsum, div_eq_mul_inv]; ring

/-- On $\mathrm{Re}(s) > 1$, `abelPolylogPart z s K` agrees with $\sum z^{m+1} (m+1)^{-s}$. -/
theorem abelPolylogPart_eq_tsum_of_one_lt_re {z s : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (hs : 1 < s.re) (K : ℕ) :
    abelPolylogPart z s K = ∑' m : ℕ, z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-s) := by
  induction K with
  | zero => simp [abelPolylogPart_def]
  | succ K ih =>
    rw [← ih, abelPolylogPart_def, abelPolylogPart_def, sum_range_succ]
    have hsum := summable_abelPolylogPart_tail hz (K := K)
      (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
    have hsum1 : Summable (fun m : ℕ ↦
        z ^ (m + 1) * Δ_[1]^[K] (fun r : ℂ ↦ (r + 1) ^ (-s)) ((m + 1 : ℕ) : ℂ)) := by
      rcases eq_or_ne z 0 with rfl | hz0
      · simp
      · have hzmul : Summable (fun m : ℕ ↦ z * (z ^ (m + 1) *
            Δ_[1]^[K] (fun r : ℂ ↦ (r + 1) ^ (-s)) ((m + 1 : ℕ) : ℂ))) :=
          ((summable_nat_add_iff (k := 1) (f := fun m : ℕ ↦
            z ^ (m + 1) * Δ_[1]^[K] (fun r : ℂ ↦ (r + 1) ^ (-s)) (m : ℂ))).mpr hsum).congr
            fun m ↦ by rw [pow_succ']; ring
        simpa [inv_mul_cancel_left₀ hz0] using hzmul.mul_left z⁻¹
    have hdiff : ∀ m : ℕ, Δ_[1]^[K + 1] (fun r : ℂ ↦ (r + 1) ^ (-s)) (m : ℂ) =
        Δ_[1]^[K] (fun r : ℂ ↦ (r + 1) ^ (-s)) ((m + 1 : ℕ) : ℂ) -
          Δ_[1]^[K] (fun r : ℂ ↦ (r + 1) ^ (-s)) (m : ℂ) := fun m ↦ by
      rw [Function.iterate_succ_apply']
      change Δ_[1]^[K] (fun r : ℂ ↦ (r + 1) ^ (-s)) ((m : ℂ) + 1) -
          Δ_[1]^[K] (fun r : ℂ ↦ (r + 1) ^ (-s)) (m : ℂ) = _
      rw [← Nat.cast_one, ← Nat.cast_add]
    have hstep := abel_summation_step hz1 hsum hsum1; simp only [Nat.cast_zero] at hstep
    simp_rw [hdiff]; rw [hstep, pow_succ]; ring

/-- Independence of `abelPolylogPart z s K` from the regularization order $K$. -/
theorem abelPolylogPart_eq_abelPolylogPart {z s : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    {K₁ K₂ : ℕ} (h₁ : 1 - (K₁ : ℝ) < s.re) (h₂ : 1 - (K₂ : ℝ) < s.re) :
    abelPolylogPart z s K₁ = abelPolylogPart z s K₂ := by
  let K := min K₁ K₂
  have hsK : 1 - (K : ℝ) < s.re := by
    rcases le_total K₁ K₂ with h | h <;> [simpa [K, h] using h₁; simpa [K, h] using h₂]
  let U : Set ℂ := {w : ℂ | 1 - (K : ℝ) < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_re
  have hU_sub₁ : U ⊆ {w : ℂ | 1 - (K₁ : ℝ) < w.re} := fun w hw ↦ by
    change 1 - (K : ℝ) < w.re at hw; change 1 - (K₁ : ℝ) < w.re
    linarith [(Nat.cast_le.mpr (min_le_left K₁ K₂) : (K : ℝ) ≤ K₁)]
  have hU_sub₂ : U ⊆ {w : ℂ | 1 - (K₂ : ℝ) < w.re} := fun w hw ↦ by
    change 1 - (K : ℝ) < w.re at hw; change 1 - (K₂ : ℝ) < w.re
    linarith [(Nat.cast_le.mpr (min_le_right K₁ K₂) : (K : ℝ) ≤ K₂)]
  have hev : (fun w : ℂ ↦ abelPolylogPart z w K₁) =ᶠ[𝓝 (2 : ℂ)]
      fun w : ℂ ↦ abelPolylogPart z w K₂ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by change 1 < (2 : ℂ).re; norm_num)] with w hw
    rw [abelPolylogPart_eq_tsum_of_one_lt_re hz hz1 hw K₁,
      abelPolylogPart_eq_tsum_of_one_lt_re hz hz1 hw K₂]
  exact ((differentiableOn_abelPolylogPart hz K₁).mono hU_sub₁ |>.analyticOnNhd hU_open
    |>.eqOn_of_preconnected_of_eventuallyEq
      ((differentiableOn_abelPolylogPart hz K₂).mono hU_sub₂ |>.analyticOnNhd hU_open)
      (convex_halfSpace_gt Complex.reCLM.isLinear _).isPreconnected
      (by change 1 - (K : ℝ) < (2 : ℂ).re; norm_num; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
      hev) hsK

end AbelPolylogPart

end Papers.arxiv_1201_1315

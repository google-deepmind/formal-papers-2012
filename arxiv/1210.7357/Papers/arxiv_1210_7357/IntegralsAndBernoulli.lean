module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Crowley, "A Finite Reflection
   Formula For A Polynomial Approximation To The Riemann Zeta Function", arXiv:1210.7357,
   https://arxiv.org/abs/1210.7357. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1210_7357.Defs
public import Papers.arxiv_1210_7357.MellinAndZeta
public import Mathlib.NumberTheory.Bernoulli

import PaperLib.NumberTheory.SiegelShidlovsky.ExponentialIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.BernoulliPolynomials

/-!
# Integrals, Negative-Integer Values, and Bernoulli Expansions for `arXiv:1210.7357`

This module proves:
- The integral representation of the principal-value logarithmic integral $\mathrm{Li}(x)$
  for $x > 1$ (Equation (5)).
- The closed-form integral $\int_{-1}^0 \zeta_w(N; s)\,ds$ (Equation (6)).
- The general formula and explicit polynomial table for $\zeta_w(N; 1 - n)$ for
  $n = 2, \ldots, 12$.
- The complex exponential integral $\mathrm{Ei}_1(t)$: agreement with $E_1$ on $(0, \infty)$,
  holomorphic derivative on the slit plane, the critical-strip integral
  $\int_0^1 \zeta_w(N; c + is)\,dc$, and the vanishing of the $\mathrm{Ei}_1$ term as
  $s \to \infty$ (Equations (7)–(9)).
- The binomial and polygamma formulas for $\zeta_w(N; 1 - n)$ and $\chi(N; n)$, together with
  the sign repair and counterexample for line 3 of Equation (21).
- Nonvanishing of $\zeta_w(N; n)$ for $N \ge 1, n \ge 2$, the exact Bernoulli expansion of
  $\chi(N; 2n)\zeta_w(N; 2n)$, and the index-shift counterexample for Equation (22).

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_1210_7357

open Complex Filter Finset MeasureTheory Set
open scoped Topology

/-! ### Logarithmic integral representation and integral on `[-1, 0]` -/

private lemma integrableOn_exp_sub_one_div_Ioc {u : ℝ} :
    IntegrableOn (fun y : ℝ ↦ (Real.exp y - 1) / y) (Ioc 0 u) := by
  refine (integrableOn_const (C := Real.exp u) (hs := measure_Ioc_lt_top.ne)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hy0 : 0 < y := hy.1
  have hge0 : 0 ≤ Real.exp y - 1 := sub_nonneg.mpr (Real.one_le_exp hy0.le)
  have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  have h2 : Real.exp y - 1 ≤ y * Real.exp y := by
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos y).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have h3 : Real.exp y - 1 ≤ y * Real.exp u :=
    h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy.2) hy0.le)
  rw [Real.norm_of_nonneg (div_nonneg hge0 hy0.le), div_le_iff₀ hy0]
  linarith

private lemma expIntegralSeries_eq_integral {u : ℝ} (hu : 0 < u) :
    Real.expIntegralSeries u = ∫ y in (0 : ℝ)..u, (Real.exp y - 1) / y := by
  have hint : IntervalIntegrable (fun y : ℝ ↦ (Real.exp y - 1) / y) volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mpr integrableOn_exp_sub_one_div_Ioc
  have hIcc : IntegrableOn (fun y : ℝ ↦ (Real.exp y - 1) / y) (uIcc 0 u) volume := by
    rw [uIcc_of_le hu.le]
    exact integrableOn_exp_sub_one_div_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm
  have hlim1 : Tendsto (fun δ : ℝ ↦ ∫ y in δ..u, (Real.exp y - 1) / y) (𝓝[>] 0)
      (𝓝 (∫ y in (0 : ℝ)..u, (Real.exp y - 1) / y)) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval_left hIcc
    have hsub : Ioo 0 u ⊆ uIcc 0 u := by rw [uIcc_of_le hu.le]; exact Ioo_subset_Icc_self
    exact ((hcont 0 left_mem_uIcc).mono_left (nhdsWithin_mono 0 hsub)).mono_left
      (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hu))
  have hlim2 : Tendsto (fun δ : ℝ ↦ ∫ y in δ..u, (Real.exp y - 1) / y) (𝓝[>] 0)
      (𝓝 (Real.expIntegralSeries u)) := by
    have hcont : Tendsto (fun δ : ℝ ↦ Real.expIntegralSeries u - Real.expIntegralSeries δ)
        (𝓝[>] 0) (𝓝 (Real.expIntegralSeries u - Real.expIntegralSeries 0)) :=
      (tendsto_const_nhds.sub
        (Real.differentiable_expIntegralSeries.continuous.continuousAt.tendsto)).mono_left
        nhdsWithin_le_nhds
    rw [Real.expIntegralSeries_zero, sub_zero] at hcont
    refine hcont.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hu] with δ hδ
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ ?_) ?_
    · rw [uIcc_of_le hδ.2.le] at hy
      have hy0 : y ≠ 0 := (hδ.1.trans_le hy.1).ne'
      have hd := (Real.differentiable_expIntegralSeries y).hasDerivAt
      refine hd.congr_deriv ?_
      exact eq_div_of_mul_eq hy0 (by linarith [Real.mul_deriv_expIntegralSeries y])
    · exact hint.mono_set (by
        rw [uIcc_of_le hδ.2.le, uIcc_of_le hu.le]
        exact Icc_subset_Icc hδ.1.le le_rfl)
  exact tendsto_nhds_unique hlim2 hlim1

/-- Integral representation of the Cauchy principal-value logarithmic integral for $x > 1$:
$\mathrm{Li}(x) = \int_0^{\ln x} \frac{e^y - 1}{y}\,dy + \ln(\ln x) + \gamma$. -/
theorem pvLogIntegral_eq_integral_exp_sub_one_div {x : ℝ} (hx : 1 < x) :
    Real.pvLogIntegral x =
      (∫ y in (0 : ℝ)..Real.log x, (Real.exp y - 1) / y) +
        Real.log (Real.log x) + Real.eulerMascheroniConstant := by
  rw [Real.pvLogIntegral_eq_series hx, expIntegralSeries_eq_integral (Real.log_pos hx)]
  ring

private lemma intervalIntegrable_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  convert IntervalIntegrable.sum s hf using 1
  ext x
  exact (Finset.sum_apply x s f).symm

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b :=
      intervalIntegrable_sum_fun s hfs
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi hsum, ih hfs]

private lemma integral_natCast_cpow_neg_Icc {n : ℕ} (hn : 2 ≤ n) :
    ∫ s in (-1 : ℝ)..0, (n : ℂ) ^ (-(s : ℂ)) =
      ((n : ℂ) - 1) / (Real.log (n : ℝ) : ℂ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let L : ℂ := (Real.log (n : ℝ) : ℂ)
  have hL_ne : L ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_pos.ne'
  have h_eq : ∀ s : ℝ, (n : ℂ) ^ (-(s : ℂ)) = Complex.exp (-(s : ℂ) * L) := fun s ↦ by
    rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hn_pos.le, show (Real.log (n : ℝ) : ℂ) = L from rfl]
    ring_nf
  simp_rw [h_eq]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ -Complex.exp (-(s : ℂ) * L) / L)
    (f' := fun s : ℝ ↦ Complex.exp (-(s : ℂ) * L))
    (a := (-1 : ℝ)) (b := 0)
    (fun s _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) * L) (-L) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
        simpa using (h1.neg.mul_const L)
      have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * L))
          (Complex.exp (-(s : ℂ) * L) * (-L)) s :=
        (Complex.hasDerivAt_exp _).comp s hlin
      refine (hexp.neg.div_const L).congr_deriv ?_
      field_simp [hL_ne])
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [hftc]
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
    Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_mul]
  have hexpL : Complex.exp L = (n : ℂ) := by
    rw [show L = (Real.log (n : ℝ) : ℂ) from rfl, ← Complex.ofReal_exp, Real.exp_log hn_pos,
      Complex.ofReal_natCast]
  rw [hexpL]
  ring

private lemma integral_rem_neg_one_zero {N : ℕ} (hN : 1 ≤ N) :
    ∫ s in (-1 : ℝ)..0,
      (N : ℂ) / (((s : ℂ) - 1) * ((N : ℂ) + 1) ^ (s : ℂ)) =
      (N : ℂ) / ((N : ℂ) + 1) *
        ((Real.pvLogIntegral ((N : ℝ) + 1) : ℂ) -
          (Real.pvLogIntegral (((N : ℝ) + 1) ^ 2) : ℂ)) := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN1_gt : (1 : ℝ) < (N : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hL_pos : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos hN1_gt
  let L : ℝ := Real.log ((N : ℝ) + 1)
  have h_real : ∫ s in (-1 : ℝ)..0,
      (N : ℝ) / ((s - 1) * ((N : ℝ) + 1) ^ s) =
      (N : ℝ) / ((N : ℝ) + 1) *
        (Real.pvLogIntegral ((N : ℝ) + 1) - Real.pvLogIntegral (((N : ℝ) + 1) ^ 2)) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ (N : ℝ) / ((N : ℝ) + 1) * Real.cauchyExpIntegral ((1 - s) * L))
      (f' := fun s : ℝ ↦ (N : ℝ) / ((s - 1) * ((N : ℝ) + 1) ^ s))
      (a := (-1 : ℝ)) (b := 0)
      (fun s hs ↦ by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hs
        have h1s_pos : 0 < 1 - s := by linarith [hs.2]
        have hu_pos : 0 < (1 - s) * L := mul_pos h1s_pos hL_pos
        have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * L) (-L) s := by
          have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := (hasDerivAt_id s).const_sub 1
          simpa using h1.mul_const L
        have hcomp := (Real.hasDerivAt_cauchyExpIntegral hu_pos.ne').comp s hlin
        refine (hcomp.const_mul ((N : ℝ) / ((N : ℝ) + 1))).congr_deriv ?_
        have hexp_eq : Real.exp ((1 - s) * L) = ((N : ℝ) + 1) * (((N : ℝ) + 1) ^ s)⁻¹ := by
          rw [sub_mul, one_mul, Real.exp_sub, Real.exp_log hN1_pos,
            Real.rpow_def_of_pos hN1_pos, mul_comm s L, div_eq_mul_inv]
        rw [hexp_eq]
        have hN1_ne : (N : ℝ) + 1 ≠ 0 := hN1_pos.ne'
        have hpow_ne : ((N : ℝ) + 1) ^ s ≠ 0 := (Real.rpow_pos_of_pos hN1_pos s).ne'
        have hs1_ne : s - 1 ≠ 0 := by linarith [hs.2]
        have hL_ne : L ≠ 0 := hL_pos.ne'
        field_simp [hN1_ne, hpow_ne, hs1_ne, hL_ne]
        ring)
      (by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
        refine continuousOn_const.div ?_ (fun s hs ↦ ?_)
        · exact (continuousOn_id.sub continuousOn_const).mul
            (continuousOn_const.rpow continuousOn_id (fun _ _ ↦ Or.inl hN1_pos.ne'))
        · exact mul_ne_zero (by linarith [hs.2]) (Real.rpow_pos_of_pos hN1_pos s).ne')
    rw [hftc]
    have h0 : Real.cauchyExpIntegral ((1 - 0) * L) = Real.pvLogIntegral ((N : ℝ) + 1) := by
      rw [sub_zero, one_mul, Real.pvLogIntegral_eq_cauchyExpIntegral_log]
    have hm1 : Real.cauchyExpIntegral ((1 - (-1)) * L) =
        Real.pvLogIntegral (((N : ℝ) + 1) ^ 2) := by
      rw [Real.pvLogIntegral_eq_cauchyExpIntegral_log, Real.log_pow]
      congr 1; push_cast; ring
    rw [h0, hm1, mul_sub]
  have hcast : ∀ s : ℝ,
      (N : ℂ) / (((s : ℂ) - 1) * ((N : ℂ) + 1) ^ (s : ℂ)) =
        (((N : ℝ) / ((s - 1) * ((N : ℝ) + 1) ^ s) : ℝ) : ℂ) := fun s ↦ by
    have hpow : ((N : ℂ) + 1) ^ (s : ℂ) = ((((N : ℝ) + 1) ^ s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.ofReal_cpow hN1_pos.le]
    rw [hpow]
    push_cast
    rfl
  simp_rw [hcast, intervalIntegral.integral_ofReal, h_real]
  push_cast
  rfl

/-- Closed-form evaluation of the integral of $\zeta_w(N; s)$ over $[-1, 0]$ for $N \ge 1$. -/
theorem integral_zetaW_neg_one_zero {N : ℕ} (hN : 1 ≤ N) :
    ∫ s in (-1 : ℝ)..0, zetaW N (s : ℂ) =
      1 + (N : ℂ) / ((N : ℂ) + 1) *
        ((Real.pvLogIntegral ((N : ℝ) + 1) : ℂ) -
          (Real.pvLogIntegral (((N : ℝ) + 1) ^ 2) : ℂ)) +
      ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) / (Real.log ((n : ℝ) + 1) : ℂ) := by
  have hcongr : EqOn (fun s : ℝ ↦ zetaW N (s : ℂ))
      (fun s : ℝ ↦ (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(s : ℂ))) +
        (N : ℂ) / (((s : ℂ) - 1) * ((N : ℂ) + 1) ^ (s : ℂ))) (uIcc (-1 : ℝ) 0) := by
    intro s hs
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hs
    have hs1 : (s : ℂ) ≠ 1 := by
      intro h
      have hre : s = 1 := by simpa using congrArg Complex.re h
      linarith [hs.2]
    exact zetaW_eq_partial_sum_add N hs1
  rw [intervalIntegral.integral_congr hcongr]
  have hint_each : ∀ n ∈ Finset.Icc 1 N,
      IntervalIntegrable (fun s : ℝ ↦ (n : ℂ) ^ (-(s : ℂ))) volume (-1) 0 := by
    intro n hn
    have hn_re : 0 < ((n : ℂ)).re := by
      have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [Complex.natCast_re]; positivity
    exact ContinuousOn.intervalIntegrable fun s _ ↦
      (continuousAt_const.cpow (Complex.continuous_ofReal.continuousAt.neg)
        (Or.inl hn_re)).continuousWithinAt
  have hint_sum : IntervalIntegrable
      (fun s : ℝ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(s : ℂ))) volume (-1) 0 :=
    intervalIntegrable_sum_fun (Finset.Icc 1 N) hint_each
  have hint_rem : IntervalIntegrable
      (fun s : ℝ ↦ (N : ℂ) / (((s : ℂ) - 1) * ((N : ℂ) + 1) ^ (s : ℂ))) volume (-1) 0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    have hN1_ne : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have hN1_re : 0 < ((N : ℂ) + 1).re := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
    refine continuousOn_const.div ?_ (fun s hs ↦ ?_)
    · refine (Complex.continuous_ofReal.continuousOn.sub continuousOn_const).mul ?_
      intro s _
      exact (continuousAt_const.cpow Complex.continuous_ofReal.continuousAt
        (Or.inl hN1_re)).continuousWithinAt
    · have hs1 : (s : ℂ) - 1 ≠ 0 := by
        intro h
        have hre : s - 1 = 0 := by simpa using congrArg Complex.re h
        linarith [hs.2]
      exact mul_ne_zero hs1
        (by rw [Complex.cpow_def_of_ne_zero hN1_ne]; exact Complex.exp_ne_zero _)
  rw [intervalIntegral.integral_add hint_sum hint_rem, integral_rem_neg_one_zero hN,
    intervalIntegral_sum (Finset.Icc 1 N) hint_each]
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have h1 : ∫ s in (-1 : ℝ)..0, ((1 : ℕ) : ℂ) ^ (-(s : ℂ)) = 1 := by
    simp [intervalIntegral.integral_const]
  rw [h1]
  have h2 : ∑ n ∈ Finset.Icc 2 N, ∫ s in (-1 : ℝ)..0, (n : ℂ) ^ (-(s : ℂ)) =
      ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) / (Real.log ((n : ℝ) + 1) : ℂ) := by
    have hcongr2 : ∑ n ∈ Finset.Icc 2 N, ∫ s in (-1 : ℝ)..0, (n : ℂ) ^ (-(s : ℂ)) =
        ∑ n ∈ Finset.Icc 2 N, ((n : ℂ) - 1) / (Real.log (n : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun n hn ↦ integral_natCast_cpow_neg_Icc (Finset.mem_Icc.mp hn).1
    rw [hcongr2]
    refine Finset.sum_bij (fun n _ ↦ n - 1)
      (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
      (fun n₁ hn₁ n₂ hn₂ h ↦ by simp only [Finset.mem_Icc] at hn₁ hn₂; omega)
      (fun m hm ↦ ⟨m + 1, by simp only [Finset.mem_Icc] at hm ⊢; omega, by omega⟩)
      (fun n hn ↦ ?_)
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hcast1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hcast2 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hcast1, hcast2]
  rw [h2]
  ring

/-! ### Negative-integer values $\zeta_w(N; 1 - n)$ and explicit polynomial table -/

/-- General closed form for $\zeta_w(N; 1 - n)$ for every integer $n \ge 2$. -/
theorem zetaW_one_sub_nat (N : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    zetaW N (1 - (n : ℂ)) =
      (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (n - 1)) -
        (N : ℂ) / (n : ℂ) * ((N : ℂ) + 1) ^ (n - 1) := by
  have hne : (1 - (n : ℂ)) ≠ 1 := by
    intro h
    have : (n : ℂ) = 0 := by linear_combination -h
    exact (Nat.cast_ne_zero.mpr (by omega)) this
  rw [zetaW_eq_partial_sum_add N hne]
  have hsub : -((1 : ℂ) - (n : ℂ)) = ((n - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  have h1sub : (1 : ℂ) - (n : ℂ) = -((n - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  have hsum : ∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-(1 - (n : ℂ))) =
      ∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (n - 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsub, Complex.cpow_natCast]
  rw [hsum, h1sub, Complex.cpow_neg, Complex.cpow_natCast]
  have hdenom : (-((n - 1 : ℕ) : ℂ) - 1) = -(n : ℂ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  rw [hdenom, div_eq_mul_inv, mul_inv, inv_inv, inv_neg]
  ring

private lemma sum_Icc_succ {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 (N + 1), f k = (∑ k ∈ Finset.Icc 1 N, f k) + f (N + 1) := by
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- Explicit value $\zeta_w(N; -1) = 0$ ($n = 2$). -/
theorem zetaW_one_sub_two (N : ℕ) : zetaW N (1 - (2 : ℂ)) = 0 := by
  have h : (1 : ℂ) - (2 : ℂ) = -1 := by norm_num
  rw [h, zetaW_neg_one]

/-- Explicit polynomial $\zeta_w(N; -2) = -\frac{1}{6} N - \frac{1}{6} N^2$ ($n = 3$). -/
theorem zetaW_one_sub_three (N : ℕ) :
    zetaW N (1 - (3 : ℂ)) = -(1 / 6 : ℂ) * (N : ℂ) - (1 / 6 : ℂ) * (N : ℂ) ^ 2 := by
  rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, zetaW_one_sub_nat N (by omega)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ]; push_cast at ih ⊢; linear_combination ih

/-- Explicit polynomial $\zeta_w(N; -3) = -\frac{1}{4}N - \frac{1}{2}N^2 - \frac{1}{4}N^3$
($n = 4$). -/
theorem zetaW_one_sub_four (N : ℕ) :
    zetaW N (1 - (4 : ℂ)) =
      -(1 / 4 : ℂ) * (N : ℂ) - (1 / 2 : ℂ) * (N : ℂ) ^ 2 - (1 / 4 : ℂ) * (N : ℂ) ^ 3 := by
  rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, zetaW_one_sub_nat N (by omega)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ]; push_cast at ih ⊢; linear_combination ih

/-- Explicit polynomial for $\zeta_w(N; -4)$ ($n = 5$). -/
theorem zetaW_one_sub_five (N : ℕ) :
    zetaW N (1 - (5 : ℂ)) =
      -(7 / 30 : ℂ) * (N : ℂ) - (4 / 5 : ℂ) * (N : ℂ) ^ 2 -
        (13 / 15 : ℂ) * (N : ℂ) ^ 3 - (3 / 10 : ℂ) * (N : ℂ) ^ 4 := by
  rw [show (5 : ℂ) = ((5 : ℕ) : ℂ) by norm_num, zetaW_one_sub_nat N (by omega)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ]; push_cast at ih ⊢; linear_combination ih

/-- Explicit polynomial for $\zeta_w(N; -5)$ ($n = 6$). -/
theorem zetaW_one_sub_six (N : ℕ) :
    zetaW N (1 - (6 : ℂ)) =
      -(1 / 6 : ℂ) * (N : ℂ) - (11 / 12 : ℂ) * (N : ℂ) ^ 2 -
        (5 / 3 : ℂ) * (N : ℂ) ^ 3 - (5 / 4 : ℂ) * (N : ℂ) ^ 4 -
        (1 / 3 : ℂ) * (N : ℂ) ^ 5 := by
  rw [show (6 : ℂ) = ((6 : ℕ) : ℂ) by norm_num, zetaW_one_sub_nat N (by omega)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ]; push_cast at ih ⊢; linear_combination ih

/-- Explicit polynomial for $\zeta_w(N; -6)$ ($n = 7$). -/
theorem zetaW_one_sub_seven (N : ℕ) :
    zetaW N (1 - (7 : ℂ)) =
      -(5 / 42 : ℂ) * (N : ℂ) - (6 / 7 : ℂ) * (N : ℂ) ^ 2 -
        (97 / 42 : ℂ) * (N : ℂ) ^ 3 - (20 / 7 : ℂ) * (N : ℂ) ^ 4 -
        (23 / 14 : ℂ) * (N : ℂ) ^ 5 - (5 / 14 : ℂ) * (N : ℂ) ^ 6 := by
  rw [show (7 : ℂ) = ((7 : ℕ) : ℂ) by norm_num, zetaW_one_sub_nat N (by omega)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ]; push_cast at ih ⊢; linear_combination ih

/-- Explicit polynomial for $\zeta_w(N; -7)$ ($n = 8$). -/
theorem zetaW_one_sub_eight (N : ℕ) :
    zetaW N (1 - (8 : ℂ)) =
      -(1 / 8 : ℂ) * (N : ℂ) - (19 / 24 : ℂ) * (N : ℂ) ^ 2 -
        (21 / 8 : ℂ) * (N : ℂ) ^ 3 - (14 / 3 : ℂ) * (N : ℂ) ^ 4 -
        (35 / 8 : ℂ) * (N : ℂ) ^ 5 - (49 / 24 : ℂ) * (N : ℂ) ^ 6 -
        (3 / 8 : ℂ) * (N : ℂ) ^ 7 := by
  rw [show (8 : ℂ) = ((8 : ℕ) : ℂ) by norm_num, zetaW_one_sub_nat N (by omega)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ]; push_cast at ih ⊢; linear_combination ih

/-- Explicit polynomial for $\zeta_w(N; -8)$ ($n = 9$). -/
theorem zetaW_one_sub_nine (N : ℕ) :
    zetaW N (1 - (9 : ℂ)) =
      -(13 / 90 : ℂ) * (N : ℂ) - (8 / 9 : ℂ) * (N : ℂ) ^ 2 -
        (26 / 9 : ℂ) * (N : ℂ) ^ 3 - (56 / 9 : ℂ) * (N : ℂ) ^ 4 -
        (371 / 45 : ℂ) * (N : ℂ) ^ 5 - (56 / 9 : ℂ) * (N : ℂ) ^ 6 -
        (22 / 9 : ℂ) * (N : ℂ) ^ 7 - (7 / 18 : ℂ) * (N : ℂ) ^ 8 := by
  rw [show (9 : ℂ) = ((9 : ℕ) : ℂ) by norm_num, zetaW_one_sub_nat N (by omega)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ]; push_cast at ih ⊢; linear_combination ih

/-- Explicit polynomial for $\zeta_w(N; -9)$ ($n = 10$). -/
theorem zetaW_one_sub_ten (N : ℕ) :
    zetaW N (1 - (10 : ℂ)) =
      -(1 / 10 : ℂ) * (N : ℂ) - (21 / 20 : ℂ) * (N : ℂ) ^ 2 -
        (18 / 5 : ℂ) * (N : ℂ) ^ 3 - (79 / 10 : ℂ) * (N : ℂ) ^ 4 -
        (63 / 5 : ℂ) * (N : ℂ) ^ 5 - (133 / 10 : ℂ) * (N : ℂ) ^ 6 -
        (42 / 5 : ℂ) * (N : ℂ) ^ 7 - (57 / 20 : ℂ) * (N : ℂ) ^ 8 -
        (2 / 5 : ℂ) * (N : ℂ) ^ 9 := by
  rw [show (10 : ℂ) = ((10 : ℕ) : ℂ) by norm_num, zetaW_one_sub_nat N (by omega)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ]; push_cast at ih ⊢; linear_combination ih

/-- Explicit polynomial for $\zeta_w(N; -10)$ ($n = 11$). -/
theorem zetaW_one_sub_eleven (N : ℕ) :
    zetaW N (1 - (11 : ℂ)) =
      -(1 / 66 : ℂ) * (N : ℂ) - (10 / 11 : ℂ) * (N : ℂ) ^ 2 -
        (101 / 22 : ℂ) * (N : ℂ) ^ 3 - (120 / 11 : ℂ) * (N : ℂ) ^ 4 -
        (199 / 11 : ℂ) * (N : ℂ) ^ 5 - (252 / 11 : ℂ) * (N : ℂ) ^ 6 -
        (221 / 11 : ℂ) * (N : ℂ) ^ 7 - (120 / 11 : ℂ) * (N : ℂ) ^ 8 -
        (215 / 66 : ℂ) * (N : ℂ) ^ 9 - (9 / 22 : ℂ) * (N : ℂ) ^ 10 := by
  rw [show (11 : ℂ) = ((11 : ℕ) : ℂ) by norm_num, zetaW_one_sub_nat N (by omega)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ]; push_cast at ih ⊢; linear_combination ih

/-- Explicit polynomial for $\zeta_w(N; -11)$ ($n = 12$). -/
theorem zetaW_one_sub_twelve (N : ℕ) :
    zetaW N (1 - (12 : ℂ)) =
      -(1 / 12 : ℂ) * (N : ℂ) - (1 / 2 : ℂ) * (N : ℂ) ^ 2 -
        (55 / 12 : ℂ) * (N : ℂ) ^ 3 - (121 / 8 : ℂ) * (N : ℂ) ^ 4 -
        (55 / 2 : ℂ) * (N : ℂ) ^ 5 - (110 / 3 : ℂ) * (N : ℂ) ^ 6 -
        (77 / 2 : ℂ) * (N : ℂ) ^ 7 - (231 / 8 : ℂ) * (N : ℂ) ^ 8 -
        (55 / 4 : ℂ) * (N : ℂ) ^ 9 - (11 / 3 : ℂ) * (N : ℂ) ^ 10 -
        (5 / 12 : ℂ) * (N : ℂ) ^ 11 := by
  rw [show (12 : ℂ) = ((12 : ℕ) : ℂ) by norm_num, zetaW_one_sub_nat N (by omega)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ]; push_cast at ih ⊢; linear_combination ih

/-! ### Complex exponential integral $\mathrm{Ei}_1$ and critical-strip integral -/

private lemma integral_ofReal_pow_zero_one (n : ℕ) :
    ∫ y in (0 : ℝ)..1, (y : ℂ) ^ n = 1 / ((n + 1 : ℕ) : ℂ) := by
  have hcast : ∀ y : ℝ, (y : ℂ) ^ n = ((y ^ n : ℝ) : ℂ) := fun y ↦ by push_cast; rfl
  simp_rw [hcast, intervalIntegral.integral_ofReal]
  rw [integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
  push_cast
  rfl

private lemma double_integral_exp_eq_neg_series (t : ℂ) :
    t * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Complex.exp (-t * (x : ℂ) * (y : ℂ))) =
      -SiegelShidlovsky.complexExpIntegralSeries (-t) := by
  have hinner : ∀ x ∈ Ioc (0 : ℝ) 1,
      ∫ y in (0 : ℝ)..1, Complex.exp (-t * (x : ℂ) * (y : ℂ)) =
        ∑' n : ℕ, (-t) ^ n * (x : ℂ) ^ n / ((n + 1).factorial : ℂ) := by
    intro x hx
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hexp : ∀ y : ℝ, Complex.exp (-t * (x : ℂ) * (y : ℂ)) =
        ∑' n : ℕ, (-t * (x : ℂ) * (y : ℂ)) ^ n / (n.factorial : ℂ) := fun y ↦ by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    simp_rw [hexp]
    have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm
      (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (F := fun (n : ℕ) (y : ℝ) ↦ (-t * (x : ℂ) * (y : ℂ)) ^ n / (n.factorial : ℂ))
      (fun n ↦ Continuous.integrableOn_Ioc (by fun_prop))
      (by
        refine Summable.of_nonneg_of_le
          (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (Real.summable_pow_div_factorial ‖t‖)
        have hbound : ∀ y ∈ Ioc (0 : ℝ) 1,
            ‖(-t * (x : ℂ) * (y : ℂ)) ^ n / (n.factorial : ℂ)‖ ≤
              ‖t‖ ^ n / (n.factorial : ℝ) := by
          intro y hy
          rw [norm_div, norm_pow, norm_mul, norm_mul, norm_neg, Complex.norm_real,
            Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg hx.1.le,
            Real.norm_of_nonneg hy.1.le]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hxy : ‖t‖ * x * y ≤ ‖t‖ := by
            have h1 : ‖t‖ * x ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left hx.2 (norm_nonneg t)
            have h2 : ‖t‖ * x * y ≤ ‖t‖ * 1 * 1 :=
              mul_le_mul h1 hy.2 hy.1.le (by positivity)
            linarith
          exact pow_le_pow_left₀
            (mul_nonneg (mul_nonneg (norm_nonneg t) hx.1.le) hy.1.le) hxy n
        calc ∫ y in Ioc (0 : ℝ) 1, ‖(-t * (x : ℂ) * (y : ℂ)) ^ n / (n.factorial : ℂ)‖
            ≤ ∫ _ in Ioc (0 : ℝ) 1, ‖t‖ ^ n / (n.factorial : ℝ) :=
              setIntegral_mono_on
                (Continuous.integrableOn_Ioc (by fun_prop))
                (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                measurableSet_Ioc hbound
          _ = ‖t‖ ^ n / (n.factorial : ℝ) := by
              rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
                ENNReal.ofReal_one, ENNReal.toReal_one, one_smul])
    rw [← htsum]
    refine tsum_congr fun n ↦ ?_
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hfac : ∀ y : ℝ, (-t * (x : ℂ) * (y : ℂ)) ^ n / (n.factorial : ℂ) =
        ((-t) ^ n * (x : ℂ) ^ n / (n.factorial : ℂ)) * (y : ℂ) ^ n := fun y ↦ by
      rw [mul_pow, mul_pow]; ring
    simp_rw [hfac, intervalIntegral.integral_const_mul, integral_ofReal_pow_zero_one]
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [Nat.factorial_succ]
    push_cast
    field_simp [hfac_ne, h1_ne]
  rw [intervalIntegral.integral_of_le zero_le_one]
  rw [setIntegral_congr_fun measurableSet_Ioc hinner]
  have htsum2 := MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (F := fun (n : ℕ) (x : ℝ) ↦ (-t) ^ n * (x : ℂ) ^ n / ((n + 1).factorial : ℂ))
    (fun n ↦ Continuous.integrableOn_Ioc (by fun_prop))
    (by
      refine Summable.of_nonneg_of_le
        (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (Real.summable_pow_div_factorial ‖t‖)
      have hbound : ∀ x ∈ Ioc (0 : ℝ) 1,
          ‖(-t) ^ n * (x : ℂ) ^ n / ((n + 1).factorial : ℂ)‖ ≤
            ‖t‖ ^ n / (n.factorial : ℝ) := by
        intro x hx
        rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_real,
          Complex.norm_natCast, Real.norm_of_nonneg hx.1.le]
        have hfac_le : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_succ n)
        have hxpow : x ^ n ≤ 1 := pow_le_one₀ hx.1.le hx.2
        calc ‖t‖ ^ n * x ^ n / ((n + 1).factorial : ℝ)
            ≤ ‖t‖ ^ n * 1 / (n.factorial : ℝ) := by
              exact div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hxpow (by positivity))
                (by positivity) hfac_le
          _ = ‖t‖ ^ n / (n.factorial : ℝ) := by rw [mul_one]
      calc ∫ x in Ioc (0 : ℝ) 1, ‖(-t) ^ n * (x : ℂ) ^ n / ((n + 1).factorial : ℂ)‖
          ≤ ∫ _ in Ioc (0 : ℝ) 1, ‖t‖ ^ n / (n.factorial : ℝ) :=
            setIntegral_mono_on
              (Continuous.integrableOn_Ioc (by fun_prop))
              (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc hbound
        _ = ‖t‖ ^ n / (n.factorial : ℝ) := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
              ENNReal.ofReal_one, ENNReal.toReal_one, one_smul])
  rw [← htsum2, ← tsum_mul_left, SiegelShidlovsky.complexExpIntegralSeries_apply, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hfac : ∀ x : ℝ, (-t) ^ n * (x : ℂ) ^ n / ((n + 1).factorial : ℂ) =
      ((-t) ^ n / ((n + 1).factorial : ℂ)) * (x : ℂ) ^ n := fun x ↦ by ring
  simp_rw [hfac, intervalIntegral.integral_const_mul, integral_ofReal_pow_zero_one]
  rw [pow_succ']
  ring

private lemma expIntegralEi1_eq_neg_series (t : ℂ) :
    expIntegralEi1 t =
      -SiegelShidlovsky.complexExpIntegralSeries (-t) -
        (Real.eulerMascheroniConstant : ℂ) - Complex.log t := by
  rw [expIntegralEi1_apply, double_integral_exp_eq_neg_series]

/-- On the positive real axis, the complex exponential integral $\mathrm{Ei}_1$ coincides with
the real exponential integral $E_1$. -/
theorem expIntegralEi1_ofReal_eq_expIntegralE1 {x : ℝ} (hx : 0 < x) :
    expIntegralEi1 (x : ℂ) = (Real.expIntegralE1 x : ℂ) := by
  rw [expIntegralEi1_eq_neg_series, Real.expIntegralE1_eq_series hx,
    ← Complex.ofReal_neg, SiegelShidlovsky.complexExpIntegralSeries_ofReal,
    ← Complex.ofReal_log hx.le]
  push_cast
  ring

/-- Complex derivative of $\mathrm{Ei}_1$ on the slit plane:
$\mathrm{Ei}_1'(t) = -e^{-t} / t$. -/
theorem hasDerivAt_expIntegralEi1 {t : ℂ} (ht : t ∈ Complex.slitPlane) :
    HasDerivAt expIntegralEi1 (-Complex.exp (-t) / t) t := by
  have ht0 : t ≠ 0 := Complex.slitPlane_ne_zero ht
  have hser : HasDerivAt (fun w : ℂ ↦ -SiegelShidlovsky.complexExpIntegralSeries (-w))
      (deriv SiegelShidlovsky.complexExpIntegralSeries (-t)) t := by
    have h1 := (SiegelShidlovsky.differentiable_complexExpIntegralSeries (-t)).hasDerivAt
    have h2 := (h1.comp t (hasDerivAt_neg t)).neg
    exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hd_val : deriv SiegelShidlovsky.complexExpIntegralSeries (-t) =
      (1 - Complex.exp (-t)) / t := by
    have hmul := SiegelShidlovsky.mul_deriv_complexExpIntegralSeries (-t)
    apply eq_div_of_mul_eq ht0
    linear_combination -hmul
  have hlog := Complex.hasDerivAt_log ht
  have hcomb := ((hser.sub_const (Real.eulerMascheroniConstant : ℂ)).sub hlog)
  refine (hcomb.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ expIntegralEi1_eq_neg_series w)).congr_deriv ?_
  rw [hd_val]
  field_simp [ht0]
  ring

private lemma integral_rem_critical_strip {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ≠ 0) :
    ∫ c in (0 : ℝ)..1,
      (N : ℂ) / (((c : ℂ) + (s : ℂ) * Complex.I - 1) *
        ((N : ℂ) + 1) ^ ((c : ℂ) + (s : ℂ) * Complex.I)) =
      (N : ℂ) / ((N : ℂ) + 1) *
        (expIntegralEi1 ((s : ℂ) * Complex.I * (Real.log ((N : ℝ) + 1) : ℂ) -
            (Real.log ((N : ℝ) + 1) : ℂ)) -
          expIntegralEi1 ((s : ℂ) * Complex.I * (Real.log ((N : ℝ) + 1) : ℂ))) := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN1_gt : (1 : ℝ) < (N : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hL_pos : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos hN1_gt
  let L : ℂ := (Real.log ((N : ℝ) + 1) : ℂ)
  have hN1_ne : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hL_ne : L ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun c : ℝ ↦
      -((N : ℂ) / ((N : ℂ) + 1)) *
        expIntegralEi1 (((c : ℂ) - 1 + (s : ℂ) * Complex.I) * L))
    (f' := fun c : ℝ ↦
      (N : ℂ) / (((c : ℂ) + (s : ℂ) * Complex.I - 1) *
        ((N : ℂ) + 1) ^ ((c : ℂ) + (s : ℂ) * Complex.I)))
    (a := (0 : ℝ)) (b := 1)
    (fun c _ ↦ by
      let t : ℂ := ((c : ℂ) - 1 + (s : ℂ) * Complex.I) * L
      have ht_im : t.im = s * Real.log ((N : ℝ) + 1) := by
        simp [t, L, Complex.mul_im]
      have ht_slit : t ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [ht_im]; exact mul_ne_zero hs hL_pos.ne'))
      have hlin : HasDerivAt (fun x : ℝ ↦ ((x : ℂ) - 1 + (s : ℂ) * Complex.I) * L) L c := by
        have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 c := Complex.ofRealCLM.hasDerivAt
        have h2 := ((h1.sub_const 1).add_const ((s : ℂ) * Complex.I)).mul_const L
        simpa using h2
      have hcomp := (hasDerivAt_expIntegralEi1 ht_slit).comp c hlin
      refine (hcomp.const_mul (-((N : ℂ) / ((N : ℂ) + 1)))).congr_deriv ?_
      have hexp_eq : Complex.exp (-t) =
          ((N : ℂ) + 1) * (((N : ℂ) + 1) ^ ((c : ℂ) + (s : ℂ) * Complex.I))⁻¹ := by
        have hlog_eq : Complex.log ((N : ℂ) + 1) = L := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
            ← Complex.ofReal_log hN1_pos.le]
        rw [Complex.cpow_def_of_ne_zero hN1_ne, hlog_eq, ← Complex.exp_neg]
        have hexpL : Complex.exp L = (N : ℂ) + 1 := by
          rw [show L = (Real.log ((N : ℝ) + 1) : ℂ) from rfl, ← Complex.ofReal_exp,
            Real.exp_log hN1_pos]
          push_cast; rfl
        rw [← hexpL, ← Complex.exp_add]
        congr 1; simp only [t]; ring
      rw [hexp_eq]
      have hden_ne : (c : ℂ) + (s : ℂ) * Complex.I - 1 ≠ 0 := by
        intro h
        have him : s = 0 := by simpa using congrArg Complex.im h
        exact hs him
      have hpow_ne : ((N : ℂ) + 1) ^ ((c : ℂ) + (s : ℂ) * Complex.I) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hN1_ne]; exact Complex.exp_ne_zero _
      have ht_eq : t = ((c : ℂ) + (s : ℂ) * Complex.I - 1) * L := by simp only [t]; ring
      rw [ht_eq]
      field_simp [hN1_ne, hL_ne, hden_ne, hpow_ne])
    (by
      apply ContinuousOn.intervalIntegrable
      have hN1_re : 0 < ((N : ℂ) + 1).re := by
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
      refine continuousOn_const.div ?_ (fun c _ ↦ ?_)
      · refine ((Complex.continuous_ofReal.continuousOn.add continuousOn_const).sub
          continuousOn_const).mul ?_
        intro c _
        exact (continuousAt_const.cpow
          (Complex.continuous_ofReal.continuousAt.add continuousAt_const)
          (Or.inl hN1_re)).continuousWithinAt
      · have hden_ne : (c : ℂ) + (s : ℂ) * Complex.I - 1 ≠ 0 := by
          intro h
          have him : s = 0 := by simpa using congrArg Complex.im h
          exact hs him
        exact mul_ne_zero hden_ne
          (by rw [Complex.cpow_def_of_ne_zero hN1_ne]; exact Complex.exp_ne_zero _))
  rw [hftc]
  simp only [Complex.ofReal_one, sub_self, zero_add, Complex.ofReal_zero, zero_sub]
  have harg : (-1 + (s : ℂ) * Complex.I) * L = (s : ℂ) * Complex.I * L - L := by ring
  rw [harg]
  ring

private lemma integral_natCast_cpow_critical_strip {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    ∫ c in (0 : ℝ)..1, (n : ℂ) ^ (-((c : ℂ) + (s : ℂ) * Complex.I)) =
      ((n : ℂ) - 1) * (n : ℂ) ^ (-((s : ℂ) * Complex.I)) /
        ((n : ℂ) * (Real.log (n : ℝ) : ℂ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let L : ℂ := (Real.log (n : ℝ) : ℂ)
  have hL_ne : L ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_pos.ne'
  have h_eq : ∀ c : ℝ,
      (n : ℂ) ^ (-((c : ℂ) + (s : ℂ) * Complex.I)) =
        (n : ℂ) ^ (-((s : ℂ) * Complex.I)) * Complex.exp (-(c : ℂ) * L) := fun c ↦ by
    rw [neg_add, Complex.cpow_add _ _ hn_ne, mul_comm]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hn_pos.le, show (Real.log (n : ℝ) : ℂ) = L from rfl]
    ring_nf
  simp_rw [h_eq, intervalIntegral.integral_const_mul]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun c : ℝ ↦ -Complex.exp (-(c : ℂ) * L) / L)
    (f' := fun c : ℝ ↦ Complex.exp (-(c : ℂ) * L))
    (a := (0 : ℝ)) (b := 1)
    (fun c _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ -(x : ℂ) * L) (-L) c := by
        have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 c := Complex.ofRealCLM.hasDerivAt
        simpa using h1.neg.mul_const L
      refine (((Complex.hasDerivAt_exp _).comp c hlin).neg.div_const L).congr_deriv ?_
      field_simp [hL_ne])
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [hftc]
  simp only [Complex.ofReal_one, neg_mul, one_mul, Complex.ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero]
  have hexp_negL : Complex.exp (-L) = (n : ℂ)⁻¹ := by
    rw [Complex.exp_neg, show L = (Real.log (n : ℝ) : ℂ) from rfl, ← Complex.ofReal_exp,
      Real.exp_log hn_pos, Complex.ofReal_natCast]
  rw [hexp_negL, show (Real.log (n : ℝ) : ℂ) = L from rfl]
  field_simp [hn_ne, hL_ne]
  ring

/-- Critical-strip integral of $\zeta_w(N; c + i s)$ for $N \ge 1$ and $s \ne 0$. -/
theorem integral_zetaW_critical_strip {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ≠ 0) :
    ∫ c in (0 : ℝ)..1, zetaW N ((c : ℂ) + (s : ℂ) * Complex.I) =
      1 + (N : ℂ) / ((N : ℂ) + 1) *
        (expIntegralEi1 ((s : ℂ) * Complex.I * (Real.log ((N : ℝ) + 1) : ℂ) -
            (Real.log ((N : ℝ) + 1) : ℂ)) -
          expIntegralEi1 ((s : ℂ) * Complex.I * (Real.log ((N : ℝ) + 1) : ℂ))) +
      ∑ n ∈ Finset.Icc 1 (N - 1),
        (n : ℂ) * ((n : ℂ) + 1) ^ (-((s : ℂ) * Complex.I)) /
          (((n : ℂ) + 1) * (Real.log ((n : ℝ) + 1) : ℂ)) := by
  have hcongr : EqOn (fun c : ℝ ↦ zetaW N ((c : ℂ) + (s : ℂ) * Complex.I))
      (fun c : ℝ ↦
        (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((c : ℂ) + (s : ℂ) * Complex.I))) +
          (N : ℂ) / (((c : ℂ) + (s : ℂ) * Complex.I - 1) *
            ((N : ℂ) + 1) ^ ((c : ℂ) + (s : ℂ) * Complex.I)))
      (uIcc (0 : ℝ) 1) := by
    intro c _
    have hne1 : (c : ℂ) + (s : ℂ) * Complex.I ≠ 1 := by
      intro h
      have him : s = 0 := by simpa using congrArg Complex.im h
      exact hs him
    exact zetaW_eq_partial_sum_add N hne1
  rw [intervalIntegral.integral_congr hcongr]
  have hint_each : ∀ n ∈ Finset.Icc 1 N,
      IntervalIntegrable (fun c : ℝ ↦ (n : ℂ) ^ (-((c : ℂ) + (s : ℂ) * Complex.I)))
        volume 0 1 := by
    intro n hn
    have hn_re : 0 < ((n : ℂ)).re := by
      have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [Complex.natCast_re]; positivity
    exact ContinuousOn.intervalIntegrable fun c _ ↦
      (continuousAt_const.cpow
        ((Complex.continuous_ofReal.continuousAt.add continuousAt_const).neg)
        (Or.inl hn_re)).continuousWithinAt
  have hint_sum : IntervalIntegrable
      (fun c : ℝ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((c : ℂ) + (s : ℂ) * Complex.I)))
      volume 0 1 :=
    intervalIntegrable_sum_fun (Finset.Icc 1 N) hint_each
  have hint_rem : IntervalIntegrable
      (fun c : ℝ ↦ (N : ℂ) / (((c : ℂ) + (s : ℂ) * Complex.I - 1) *
        ((N : ℂ) + 1) ^ ((c : ℂ) + (s : ℂ) * Complex.I))) volume 0 1 := by
    have hN1_ne : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have hN1_re : 0 < ((N : ℂ) + 1).re := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
    apply ContinuousOn.intervalIntegrable
    refine continuousOn_const.div ?_ (fun c _ ↦ ?_)
    · refine ((Complex.continuous_ofReal.continuousOn.add continuousOn_const).sub
        continuousOn_const).mul ?_
      intro c _
      exact (continuousAt_const.cpow
        (Complex.continuous_ofReal.continuousAt.add continuousAt_const)
        (Or.inl hN1_re)).continuousWithinAt
    · have hden_ne : (c : ℂ) + (s : ℂ) * Complex.I - 1 ≠ 0 := by
        intro h
        have him : s = 0 := by simpa using congrArg Complex.im h
        exact hs him
      exact mul_ne_zero hden_ne
        (by rw [Complex.cpow_def_of_ne_zero hN1_ne]; exact Complex.exp_ne_zero _)
  rw [intervalIntegral.integral_add hint_sum hint_rem,
    integral_rem_critical_strip hN hs, intervalIntegral_sum (Finset.Icc 1 N) hint_each]
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have h1 : ∫ c in (0 : ℝ)..1, ((1 : ℕ) : ℂ) ^ (-((c : ℂ) + (s : ℂ) * Complex.I)) = 1 := by
    simp [intervalIntegral.integral_const]
  rw [h1]
  have h2 : ∑ n ∈ Finset.Icc 2 N,
      ∫ c in (0 : ℝ)..1, (n : ℂ) ^ (-((c : ℂ) + (s : ℂ) * Complex.I)) =
      ∑ n ∈ Finset.Icc 1 (N - 1),
        (n : ℂ) * ((n : ℂ) + 1) ^ (-((s : ℂ) * Complex.I)) /
          (((n : ℂ) + 1) * (Real.log ((n : ℝ) + 1) : ℂ)) := by
    have hcongr2 : ∑ n ∈ Finset.Icc 2 N,
        ∫ c in (0 : ℝ)..1, (n : ℂ) ^ (-((c : ℂ) + (s : ℂ) * Complex.I)) =
        ∑ n ∈ Finset.Icc 2 N,
          ((n : ℂ) - 1) * (n : ℂ) ^ (-((s : ℂ) * Complex.I)) /
            ((n : ℂ) * (Real.log (n : ℝ) : ℂ)) :=
      Finset.sum_congr rfl fun n hn ↦
        integral_natCast_cpow_critical_strip (Finset.mem_Icc.mp hn).1 s
    rw [hcongr2]
    refine Finset.sum_bij (fun n _ ↦ n - 1)
      (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
      (fun n₁ hn₁ n₂ hn₂ h ↦ by simp only [Finset.mem_Icc] at hn₁ hn₂; omega)
      (fun m hm ↦ ⟨m + 1, by simp only [Finset.mem_Icc] at hm ⊢; omega, by omega⟩)
      (fun n hn ↦ ?_)
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hcast1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hcast2 : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
      rw [hcast1]; ring
    have hcast3 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hcast2, hcast1, hcast3]
  rw [h2]
  ring

/-- Vanishing of the exponential-integral contribution in the critical-strip integral as
$s \to +\infty$. -/
theorem tendsto_expIntegralEi1_diff_critical_strip {N : ℕ} (hN : 1 ≤ N) :
    Filter.Tendsto
      (fun s : ℝ ↦ (N : ℂ) / ((N : ℂ) + 1) *
        (expIntegralEi1 ((s : ℂ) * Complex.I * (Real.log ((N : ℝ) + 1) : ℂ) -
            (Real.log ((N : ℝ) + 1) : ℂ)) -
          expIntegralEi1 ((s : ℂ) * Complex.I * (Real.log ((N : ℝ) + 1) : ℂ))))
      Filter.atTop (nhds 0) := by
  have hlim : Tendsto (fun s : ℝ ↦ (N : ℝ) / s) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (N : ℝ))).mul tendsto_inv_atTop_zero
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [← integral_rem_critical_strip hN hs.ne']
  have hbound : ∀ c ∈ uIoc (0 : ℝ) 1,
      ‖(N : ℂ) / (((c : ℂ) + (s : ℂ) * Complex.I - 1) *
        ((N : ℂ) + 1) ^ ((c : ℂ) + (s : ℂ) * Complex.I))‖ ≤ (N : ℝ) / s := by
    intro c hc
    rw [uIoc_of_le zero_le_one] at hc
    rw [norm_div, norm_mul, Complex.norm_natCast]
    have h1 : s ≤ ‖(c : ℂ) + (s : ℂ) * Complex.I - 1‖ := by
      calc s = |((c : ℂ) + (s : ℂ) * Complex.I - 1).im| := by
            simp [abs_of_pos hs]
        _ ≤ ‖(c : ℂ) + (s : ℂ) * Complex.I - 1‖ := Complex.abs_im_le_norm _
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN1_ge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have h2 : (1 : ℝ) ≤ ‖((N : ℂ) + 1) ^ ((c : ℂ) + (s : ℂ) * Complex.I)‖ := by
      have hcast : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hN1_pos]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      exact Real.one_le_rpow hN1_ge1 hc.1.le
    have hprod : s ≤ ‖(c : ℂ) + (s : ℂ) * Complex.I - 1‖ *
        ‖((N : ℂ) + 1) ^ ((c : ℂ) + (s : ℂ) * Complex.I)‖ := by
      calc s = s * 1 := (mul_one s).symm
        _ ≤ ‖(c : ℂ) + (s : ℂ) * Complex.I - 1‖ *
              ‖((N : ℂ) + 1) ^ ((c : ℂ) + (s : ℂ) * Complex.I)‖ :=
            mul_le_mul h1 h2 zero_le_one (by linarith)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) hs hprod
  calc ‖∫ c in (0 : ℝ)..1,
        (N : ℂ) / (((c : ℂ) + (s : ℂ) * Complex.I - 1) *
          ((N : ℂ) + 1) ^ ((c : ℂ) + (s : ℂ) * Complex.I))‖
      ≤ ((N : ℝ) / s) * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (N : ℝ) / s := by norm_num

/-! ### Binomial and polygamma formulas for $\zeta_w(N; 1 - n)$ and $\chi(N; n)$ -/

private lemma sawtoothTerm_one_sub_nat (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    sawtoothTerm m (1 - (n : ℂ)) =
      (m : ℂ) * ((m : ℂ) + 1) ^ (n - 1) - (m : ℂ) ^ n + (1 - (n : ℂ)) * (m : ℂ) ^ (n - 1) := by
  rw [sawtoothTerm_apply]
  have h1 : -((1 : ℂ) - (n : ℂ)) = ((n - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  have h2 : (1 : ℂ) - (1 - (n : ℂ)) = (n : ℂ) := by ring
  rw [h1, h2, Complex.cpow_natCast, Complex.cpow_natCast, Complex.cpow_natCast]

private lemma sawtoothTerm_one_sub_nat_eq_binom (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    sawtoothTerm m (1 - (n : ℂ)) =
      ∑ k ∈ Finset.Icc 1 (n - 2), (m : ℂ) ^ k * ((n - 1).choose (k - 1) : ℂ) := by
  rw [sawtoothTerm_one_sub_nat m hn, add_pow]
  have hlen : n - 1 + 1 = (n - 2) + 2 := by omega
  rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ]
  have htop1 : n - 2 + 1 = n - 1 := by omega
  rw [htop1, Nat.choose_self, Nat.cast_one, one_pow, mul_one, mul_one]
  have hchoose2 : (n - 1).choose (n - 2) = n - 1 := by
    rw [← Nat.choose_symm (show n - 2 ≤ n - 1 by omega)]
    have : n - 1 - (n - 2) = 1 := by omega
    rw [this, Nat.choose_one_right]
  have hcast_n1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hchoose2, one_pow, mul_one, hcast_n1]
  have hpow_n : (m : ℂ) * (m : ℂ) ^ (n - 1) = (m : ℂ) ^ n := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  have hpow_n1 : (m : ℂ) * ((m : ℂ) ^ (n - 2) * ((n : ℂ) - 1)) =
      ((n : ℂ) - 1) * (m : ℂ) ^ (n - 1) := by
    have : (m : ℂ) * (m : ℂ) ^ (n - 2) = (m : ℂ) ^ (n - 1) := by
      rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
    linear_combination ((n : ℂ) - 1) * this
  rw [mul_add, mul_add, hpow_n, hpow_n1]
  have hcancel : (m : ℂ) * (∑ x ∈ Finset.range (n - 2),
        (m : ℂ) ^ x * 1 ^ (n - 1 - x) * ((n - 1).choose x : ℂ)) +
      ((n : ℂ) - 1) * (m : ℂ) ^ (n - 1) + (m : ℂ) ^ n - (m : ℂ) ^ n +
      (1 - (n : ℂ)) * (m : ℂ) ^ (n - 1) =
      ∑ x ∈ Finset.range (n - 2), (m : ℂ) ^ (x + 1) * ((n - 1).choose x : ℂ) := by
    rw [Finset.mul_sum]
    have hsum_eq : ∑ x ∈ Finset.range (n - 2),
        (m : ℂ) * ((m : ℂ) ^ x * 1 ^ (n - 1 - x) * ((n - 1).choose x : ℂ)) =
        ∑ x ∈ Finset.range (n - 2), (m : ℂ) ^ (x + 1) * ((n - 1).choose x : ℂ) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [one_pow, mul_one, ← mul_assoc, ← pow_succ']
    rw [hsum_eq]
    ring
  rw [hcancel]
  refine Finset.sum_bij (fun x _ ↦ x + 1)
    (fun x hx ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hx ⊢; omega)
    (fun x₁ _ x₂ _ h ↦ by omega)
    (fun k hk ↦
      ⟨k - 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega,
        by simp only [Finset.mem_Icc] at hk; omega⟩)
    (fun x _ ↦ by simp)

/-- Binomial-sum representation of $\zeta_w(N; 1 - n)$ for $n \ge 2$. -/
theorem zetaW_one_sub_nat_eq_binom_sum (N : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    zetaW N (1 - (n : ℂ)) =
      ∑ m ∈ Finset.Icc 1 N,
        -(∑ k ∈ Finset.Icc 1 (n - 2),
          ((m : ℂ) ^ k / (n : ℂ)) * ((n - 1).choose (k - 1) : ℂ)) := by
  rw [zetaW_apply, sawtoothSum_apply]
  have h1 : ((1 : ℂ) - (n : ℂ) - 1)⁻¹ = -((n : ℂ)⁻¹) := by
    rw [show (1 : ℂ) - (n : ℂ) - 1 = -(n : ℂ) by ring, inv_neg]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sawtoothTerm_one_sub_nat_eq_binom m hn, neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [div_eq_mul_inv]
  ring

/-- Binomial-polygamma representation of $\chi(N; n)$ for integer $n \ge 2$. -/
theorem chiW_nat_eq_binom_polygamma (N : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    chiW N (n : ℂ) =
      (∑ m ∈ Finset.Icc 1 N,
          -(∑ k ∈ Finset.Icc 1 (n - 2),
            ((m : ℂ) ^ k / (n : ℂ)) * ((n - 1).choose (k - 1) : ℂ))) /
        ((N : ℂ) / (((n : ℂ) - 1) * (N + 1 : ℂ) ^ (n : ℂ)) -
          Complex.cos (Real.pi * (n : ℂ)) * Complex.polygamma (n - 1) (N + 1 : ℂ) /
            Complex.Gamma (n : ℂ) +
          riemannZeta (n : ℂ)) := by
  rw [chiW_apply, zetaW_one_sub_nat_eq_binom_sum N hn, zetaW_nat_eq_polygamma N hn]

/-- Repaired expanded-sum representation of $\zeta_w(N; 1 - n)$ for $n \ge 2$, removing the
spurious leading minus sign. -/
theorem zetaW_one_sub_nat_eq_repaired_sum (N : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    zetaW N (1 - (n : ℂ)) =
      ∑ m ∈ Finset.Icc 1 N,
        (1 / (n : ℂ)) *
          (((n : ℂ) - 1) * (m : ℂ) ^ (n - 1) + (m : ℂ) ^ n -
            ((m : ℂ) + 1) ^ (n - 1) * (m : ℂ)) := by
  rw [zetaW_apply, sawtoothSum_apply]
  have h1 : ((1 : ℂ) - (n : ℂ) - 1)⁻¹ = -((n : ℂ)⁻¹) := by
    rw [show (1 : ℂ) - (n : ℂ) - 1 = -(n : ℂ) by ring, inv_neg]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sawtoothTerm_one_sub_nat m hn, one_div]
  ring

/-- Repaired expanded-sum / polygamma representation of $\chi(N; n)$ for integer $n \ge 2$
(Equation (21), line 3, without the spurious leading minus sign in the numerator). -/
theorem chiW_nat_eq_repaired_sum_polygamma (N : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    chiW N (n : ℂ) =
      (∑ m ∈ Finset.Icc 1 N,
          (1 / (n : ℂ)) *
            (((n : ℂ) - 1) * (m : ℂ) ^ (n - 1) + (m : ℂ) ^ n -
              ((m : ℂ) + 1) ^ (n - 1) * (m : ℂ))) /
        ((N : ℂ) / (((n : ℂ) - 1) * (N + 1 : ℂ) ^ (n : ℂ)) -
          Complex.cos (Real.pi * (n : ℂ)) * Complex.polygamma (n - 1) (N + 1 : ℂ) /
            Complex.Gamma (n : ℂ) +
          riemannZeta (n : ℂ)) := by
  rw [chiW_apply, zetaW_one_sub_nat_eq_repaired_sum N hn, zetaW_nat_eq_polygamma N hn]

/-- Counterexample showing that negating the expanded numerator sum disagrees with
$\zeta_w(N; 1 - n)$ at $N = 1, n = 3$. -/
theorem eq21_line3_sign_counterexample :
    zetaW 1 (1 - (3 : ℂ)) ≠
      -(∑ m ∈ Finset.Icc (1 : ℕ) 1,
        (1 / (3 : ℂ)) *
          (((3 : ℂ) - 1) * (m : ℂ) ^ (3 - 1) + (m : ℂ) ^ 3 -
            ((m : ℂ) + 1) ^ (3 - 1) * (m : ℂ))) := by
  rw [zetaW_one_sub_three]
  norm_num

/-! ### Nonvanishing of $\zeta_w(N; n)$ and Bernoulli-number expansion -/

/-- For $N \ge 1$ and integer $n \ge 2$, $\zeta_w(N; n) \ne 0$. -/
theorem zetaW_nat_ne_zero {N : ℕ} (hN : 1 ≤ N) {n : ℕ} (hn : 2 ≤ n) :
    zetaW N (n : ℂ) ≠ 0 := by
  have hne1 : (n : ℂ) ≠ 1 := by exact_mod_cast (show n ≠ 1 by omega)
  rw [zetaW_eq_partial_sum_add N hne1]
  intro hzero
  have hre := congrArg Complex.re hzero
  simp only [Complex.add_re, Complex.re_sum, Complex.zero_re] at hre
  have hterm_re : ∀ k ∈ Finset.Icc 1 N, ((k : ℂ) ^ (-(n : ℂ))).re = ((k : ℝ) ^ n)⁻¹ := by
    intro k _
    rw [Complex.cpow_neg, Complex.cpow_natCast]
    have : ((k : ℂ) ^ n)⁻¹ = ((((k : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  have hrem_re : ((N : ℂ) / (((n : ℂ) - 1) * ((N : ℂ) + 1) ^ (n : ℂ))).re =
      (N : ℝ) / (((n : ℝ) - 1) * ((N : ℝ) + 1) ^ n) := by
    rw [Complex.cpow_natCast]
    have : (N : ℂ) / (((n : ℂ) - 1) * ((N : ℂ) + 1) ^ n) =
        (((N : ℝ) / (((n : ℝ) - 1) * ((N : ℝ) + 1) ^ n) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [Finset.sum_congr rfl hterm_re, hrem_re] at hre
  have hsum_ge1 : (1 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ n)⁻¹ := by
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    calc (1 : ℝ) = (((1 : ℕ) : ℝ) ^ n)⁻¹ := by simp
      _ ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ n)⁻¹ :=
        Finset.single_le_sum (f := fun k : ℕ ↦ ((k : ℝ) ^ n)⁻¹) (fun k _ ↦ by positivity) h1mem
  have hrem_nonneg : 0 ≤ (N : ℝ) / (((n : ℝ) - 1) * ((N : ℝ) + 1) ^ n) := by
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    positivity
  linarith

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (show Odd 3 from ⟨1, rfl⟩) (by decide)
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (show Odd 5 from ⟨2, rfl⟩) (by decide)
  have h1 : (Polynomial.bernoulli 5).eval 1 = 0 := by
    rw [Polynomial.bernoulli_eval_one, bernoulli'_eq_bernoulli 5, hb5, mul_zero]
  rw [Polynomial.bernoulli_def, ← Polynomial.coe_evalRingHom, map_sum] at h1
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h1
  have hc3 : Nat.choose 5 3 = 10 := by decide
  norm_num [hb3, hb5, hc3, bernoulli_zero, bernoulli_one, bernoulli_two] at h1
  linarith

private lemma sum_Icc_pow_eq_bernoulli_sub (N p : ℕ) (hp : 1 ≤ p) :
    ((p + 1 : ℚ) * ∑ k ∈ Finset.Icc 1 N, (k : ℚ) ^ p) =
      (Polynomial.bernoulli p.succ).eval ((N : ℚ) + 1) - bernoulli p.succ := by
  have h := Polynomial.sum_range_pow_eq_bernoulli_sub (N + 1) p
  have hrange : ∑ k ∈ Finset.range (N + 1), (k : ℚ) ^ p =
      ∑ k ∈ Finset.Icc 1 N, (k : ℚ) ^ p := by
    rw [Finset.range_eq_Ico]
    have hsplit : Finset.Ico 0 (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
  rw [hrange, Nat.cast_add, Nat.cast_one] at h
  exact h

private lemma zetaW_one_sub_even_eq_bernoulli_poly (N : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    zetaW N (1 - (2 * n : ℂ)) =
      (1 / (2 * (n : ℂ))) *
        ((((Polynomial.bernoulli (2 * n)).eval ((N : ℚ) + 1) - bernoulli (2 * n) -
            ((N : ℚ) + 1) ^ (2 * n) + ((N : ℚ) + 1) ^ (2 * n - 1)) : ℚ) : ℂ) := by
  rw [show (2 * n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; rfl,
    zetaW_one_sub_nat N (by omega)]
  have hsum := sum_Icc_pow_eq_bernoulli_sub N (2 * n - 1) (by omega)
  have hsucc : (2 * n - 1).succ = 2 * n := by omega
  have hcast_n : ((2 * n - 1 : ℕ) : ℚ) + 1 = 2 * (n : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
  rw [hsucc, hcast_n] at hsum
  have hsum_c : (2 * (n : ℂ)) * (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (2 * n - 1)) =
      (((Polynomial.bernoulli (2 * n)).eval ((N : ℚ) + 1) : ℚ) : ℂ) -
        (bernoulli (2 * n) : ℂ) := by
    have := congrArg (fun q : ℚ ↦ (q : ℂ)) hsum
    push_cast at this
    exact this
  have h2n_ne : (2 * (n : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hpow_diff : ((N : ℂ) + 1) ^ (2 * n) = ((N : ℂ) + 1) * ((N : ℂ) + 1) ^ (2 * n - 1) := by
    rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega]
  have hstep : (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (2 * n - 1)) =
      ((((Polynomial.bernoulli (2 * n)).eval ((N : ℚ) + 1) : ℚ) : ℂ) -
        (bernoulli (2 * n) : ℂ)) / (2 * (n : ℂ)) := by
    apply eq_div_of_mul_eq h2n_ne
    rw [mul_comm, hsum_c]
  push_cast
  rw [hstep, hpow_diff]
  field_simp [h2n_ne]
  ring

/-- Exact Bernoulli-number expansion of $\chi(N; 2n)\zeta_w(N; 2n)$ in powers of $N + 1$
for $N \ge 1$ and $n \ge 2$. -/
theorem chiW_mul_zetaW_even_eq_bernoulli (N : ℕ) (hN : 1 ≤ N) {n : ℕ} (hn : 2 ≤ n) :
    chiW N (2 * n : ℂ) * zetaW N (2 * n : ℂ) =
      (bernoulli (2 * n - 2) : ℂ) * ((N : ℂ) + 1) ^ 2 * ((2 * (n : ℂ) - 1) / 2) +
        ∑ j ∈ Finset.Icc 3 (2 * n - 1),
          ((bernoulli (2 * n - j) : ℂ) * ((2 * n).choose j : ℂ) / (2 * (n : ℂ))) *
            ((N : ℂ) + 1) ^ j +
        (1 / (2 * (n : ℂ))) * ((N : ℂ) + 1) ^ (2 * n - 1) := by
  have hne : zetaW N (2 * n : ℂ) ≠ 0 := by
    rw [show (2 * n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; rfl]
    exact zetaW_nat_ne_zero hN (by omega)
  rw [chiW_apply, div_mul_cancel₀ _ hne, zetaW_one_sub_even_eq_bernoulli_poly N hn]
  rw [Polynomial.bernoulli_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
  have hrange : Finset.range (2 * n + 1) =
      insert 0 (insert 1 (insert 2 (insert (2 * n) (Finset.Icc 3 (2 * n - 1))))) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange]
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega)]
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega)]
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega)]
  rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hb_odd : bernoulli (2 * n - 1) = 0 :=
    bernoulli_eq_zero_of_odd ⟨n - 1, by omega⟩ (by omega)
  have hchoose2 : ((2 * n).choose 2 : ℚ) = (2 * (n : ℚ)) * (2 * (n : ℚ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hmul : 2 * ((2 * n) * (2 * n - 1) / 2) = (2 * n) * (2 * n - 1) := by
      have : 2 ∣ 2 * n := dvd_mul_right 2 n
      exact Nat.mul_div_cancel' (dvd_mul_of_dvd_left this _)
    have hq : (2 : ℚ) * (((2 * n) * (2 * n - 1) / 2 : ℕ) : ℚ) =
        ((2 * n : ℕ) : ℚ) * ((2 * n - 1 : ℕ) : ℚ) := by
      exact_mod_cast hmul
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] at hq
    linarith
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
    hb_odd, zero_mul, zero_add, Nat.sub_self, bernoulli_zero, Nat.choose_self, one_mul]
  rw [hchoose2]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  have hsum_eq : ∑ j ∈ Finset.Icc 3 (2 * n - 1),
      ((bernoulli (2 * n - j) : ℂ) * ((2 * n).choose j : ℂ) / (2 * (n : ℂ))) *
        ((N : ℂ) + 1) ^ j =
      (1 / (2 * (n : ℂ))) * ∑ j ∈ Finset.Icc 3 (2 * n - 1),
        (bernoulli (2 * n - j) : ℂ) * ((2 * n).choose j : ℂ) * ((N : ℂ) + 1) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum_eq]
  field_simp [hn_ne]
  ring

/-- Counterexample showing the index shift in the published Bernoulli-number formula:
for all $N \ge 1$, at $n = 1$ we have $\chi(N; 2)\zeta_w(N; 2) = 0 \ne B_2 (N + 1)^2 \cdot
\frac{3}{2}$, and at $n = 2$ we have $\chi(N; 4)\zeta_w(N; 4) = B_2 \frac{3}{2} (N + 1)^2 -
\frac{1}{4}(N + 1)^3$ whose $(N + 1)^2$-coefficient $\frac{1}{4}$ differs from
$B_4 \frac{5}{2} = -\frac{1}{12}$. -/
theorem eq22_bernoulli_index_counterexample :
    (∀ N : ℕ, 1 ≤ N →
      chiW N (2 : ℂ) * zetaW N (2 : ℂ) = 0 ∧
      chiW N (2 : ℂ) * zetaW N (2 : ℂ) ≠
        (bernoulli 2 : ℂ) * ((N : ℂ) + 1) ^ 2 * ((2 * (1 : ℂ) + 1) / 2)) ∧
    ((∀ N : ℕ, 1 ≤ N →
      chiW N (4 : ℂ) * zetaW N (4 : ℂ) =
        ((bernoulli 2 : ℂ) * ((2 * (2 : ℂ) - 1) / 2)) * ((N : ℂ) + 1) ^ 2 -
          (1 / 4 : ℂ) * ((N : ℂ) + 1) ^ 3) ∧
      (bernoulli 2 : ℂ) * ((2 * (2 : ℂ) - 1) / 2) ≠
        (bernoulli 4 : ℂ) * ((2 * (2 : ℂ) + 1) / 2)) := by
  refine ⟨fun N hN ↦ ?_, fun N hN ↦ ?_, ?_⟩
  · have hne : zetaW N (2 : ℂ) ≠ 0 := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num]
      exact zetaW_nat_ne_zero hN le_rfl
    have hval : chiW N (2 : ℂ) * zetaW N (2 : ℂ) = 0 := by
      rw [chiW_apply, div_mul_cancel₀ _ hne, zetaW_one_sub_two]
    refine ⟨hval, ?_⟩
    rw [hval, bernoulli_two]
    have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    intro h
    have hsq : ((N : ℂ) + 1) ^ 2 = 0 := by linear_combination -(4 : ℂ) * h
    exact hN1 (sq_eq_zero_iff.mp hsq)
  · have hne : zetaW N (4 : ℂ) ≠ 0 := by
      rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num]
      exact zetaW_nat_ne_zero hN (by omega)
    rw [chiW_apply, div_mul_cancel₀ _ hne, zetaW_one_sub_four, bernoulli_two]
    push_cast
    ring
  · rw [bernoulli_two, bernoulli_four_eq]
    norm_num

end Papers.arxiv_1210_7357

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

public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import PaperLib.NumberTheory.BernoulliPolynomial.NegativeOrder
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.BernoulliPolynomials

/-!
# Analytic Exponential Generating Kernel for Integer-Order Poly-Bernoulli Numbers

This module constructs the holomorphic exponential generating kernel
$F_k(z) = \sum_{n=0}^{\infty} B_n^{(k)} \frac{z^n}{n!}$ on the open disc
$\{z \in \mathbb{C} : \|z\| < 2\pi\}$ for every integer order $k \in \mathbb{Z}$, and establishes
its differentiability, convergent complex and real Taylor expansions, reality on $(-2\pi, 2\pi)$,
and step differential equation
$\frac{d}{dz}\bigl((1 - e^{-z}) F_{k+1}(z)\bigr) = e^{-z} F_k(z)$.

## Main declarations

- `Papers.arxiv_1212_3989.polyBernoulliAnalyticKernel`: holomorphic generating kernel $F_k(z)$.
- `Papers.arxiv_1212_3989.polyBernoulliAnalyticKernel_zero`,
  `Papers.arxiv_1212_3989.polyBernoulliAnalyticKernel_one`,
  `Papers.arxiv_1212_3989.polyBernoulliAnalyticKernel_zero_point`: special values at $k = 0$,
  $k = 1$, and $z = 0$.
- `Papers.arxiv_1212_3989.differentiableOn_polyBernoulliAnalyticKernel`,
  `Papers.arxiv_1212_3989.hasSum_polyBernoulliAnalyticKernel`,
  `Papers.arxiv_1212_3989.summable_norm_polyBernoulliAnalyticKernel`: holomorphicity and
  absolute/norm convergence on $\{z \in \mathbb{C} : \|z\| < 2\pi\}$.
- `Papers.arxiv_1212_3989.polyBernoulliAnalyticKernel_ofReal_im`,
  `Papers.arxiv_1212_3989.ofReal_re_polyBernoulliAnalyticKernel`,
  `Papers.arxiv_1212_3989.hasSum_re_polyBernoulliAnalyticKernel`: real-line reduction on
  $(-2\pi, 2\pi)$.
- `Papers.arxiv_1212_3989.hasDerivAt_one_sub_exp_neg_mul_polyBernoulliAnalyticKernel`:
  complex differential recurrence connecting $F_{k+1}$ and $F_k$.

## Source correspondence

- `main.tex` (`arXiv:1212.3989`), Section 1, Equation `(*)`:
  analytic continuation and convergent power series of $\sum_{n=0}^{\infty} B_n^{(k)} z^n / n!$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1212_3989

open Complex Finset Nat PowerSeries
open scoped NNReal Real Topology

private lemma map_rescale_kernel {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : R) (g : PowerSeries R) :
    PowerSeries.map f (PowerSeries.rescale a g) =
      PowerSeries.rescale (f a) (PowerSeries.map f g) := by
  ext n
  simp [PowerSeries.coeff_map, PowerSeries.coeff_rescale]

private lemma mul_dslope_zero (f : ℂ → ℂ) (hf0 : f 0 = 0) (z : ℂ) :
    z * dslope f 0 z = f z := by
  by_cases hz : z = 0
  · subst hz; simp [hf0]
  · rw [dslope_of_ne _ hz, slope_def_field, sub_zero, hf0, sub_zero, mul_div_cancel₀ _ hz]

private lemma iteratedDeriv_complex_exp (n : ℕ) :
    iteratedDeriv n Complex.exp = Complex.exp := by
  rw [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]

private lemma iteratedDeriv_complex_exp_neg_zero (n : ℕ) :
    iteratedDeriv n (fun u : ℂ ↦ Complex.exp (-u)) 0 = (-1 : ℂ) ^ n := by
  have hexp_neg : (fun u : ℂ ↦ Complex.exp (-u)) = fun u : ℂ ↦ Complex.exp (-1 * u) := by
    ext u; simp
  rw [hexp_neg]
  have h := congrFun (iteratedDeriv_comp_const_mul Complex.contDiff_exp (-1) (n := n)) 0
  rw [iteratedDeriv_complex_exp] at h
  simpa using h

private lemma iteratedDeriv_one_sub_exp_neg_zero (n : ℕ) :
    iteratedDeriv n (fun u : ℂ ↦ 1 - Complex.exp (-u)) 0 =
      if n = 0 then 0 else -((-1 : ℂ) ^ n) := by
  cases n with
  | zero => simp
  | succ n =>
    have hderiv_const : (deriv fun _ : ℂ ↦ (1 : ℂ)) = 0 := by ext; simp
    have h1 : iteratedDeriv (n + 1) (fun _ : ℂ ↦ (1 : ℂ)) 0 = 0 := by
      rw [iteratedDeriv_succ', hderiv_const]
      simp
    have h2 : iteratedDeriv (n + 1) (fun u : ℂ ↦ Complex.exp (-u)) 0 =
        (-1 : ℂ) ^ (n + 1) :=
      iteratedDeriv_complex_exp_neg_zero (n + 1)
    have hs := iteratedDeriv_sub (x := (0 : ℂ)) (n := n + 1)
      (contDiffAt_const (c := (1 : ℂ)))
      (Complex.contDiff_exp.comp contDiff_id.neg).contDiffAt
    have hs' : iteratedDeriv (n + 1) (fun u : ℂ ↦ 1 - Complex.exp (-u)) 0 =
        iteratedDeriv (n + 1) (fun _ : ℂ ↦ (1 : ℂ)) 0 -
          iteratedDeriv (n + 1) (fun u : ℂ ↦ Complex.exp (-u)) 0 := hs
    rw [hs', h1, h2, zero_sub]
    simp

private lemma cauchyPowerSeries_closedBall_apply {f : ℂ → ℂ} {R : ℝ} (hR0 : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R)) (k : ℕ) (w : ℂ) :
    cauchyPowerSeries f 0 R k (fun _ ↦ w) =
      iteratedDeriv k f 0 * w ^ k / (k.factorial : ℂ) := by
  have hRnn : (0 : ℝ≥0) < ⟨R, hR0.le⟩ := by exact_mod_cast hR0
  have hfac := (hf.hasFPowerSeriesOnBall hRnn).factorial_smul 1 k
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at hfac
  have hone : cauchyPowerSeries f 0 R k (fun _ ↦ (1 : ℂ)) =
      iteratedDeriv k f 0 / (k.factorial : ℂ) := by
    have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [nsmul_eq_mul] at hfac
    rwa [eq_div_iff hfk, mul_comm]
  have hw : cauchyPowerSeries f 0 R k (fun _ ↦ w) =
      w ^ k * cauchyPowerSeries f 0 R k (fun _ ↦ (1 : ℂ)) := by
    have hfun : (fun _ : Fin k ↦ w) = fun _ : Fin k ↦ w • (1 : ℂ) := by ext; simp
    conv_lhs => rw [hfun]
    rw [(cauchyPowerSeries f 0 R k).map_smul_univ]; simp
  rw [hw, hone]; ring

private lemma hasSum_iteratedDeriv_div_factorial_of_ball {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n f 0 / (n.factorial : ℂ)) * z ^ n) (f z) := by
  let R' : ℝ := (‖z‖ + R) / 2
  have hR0 : 0 < R' := by dsimp only [R']; linarith [norm_nonneg z]
  have hR : R' < R := by dsimp only [R']; linarith
  have hzR : ‖z‖ < R' := by dsimp only [R']; linarith
  have hd : DifferentiableOn ℂ f (Metric.closedBall 0 R') := by
    refine hf.mono fun w hw ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hw hR
  let Rnn : ℝ≥0 := ⟨R', hR0.le⟩
  have hRnn : (0 : ℝ≥0) < Rnn := by exact_mod_cast hR0
  have hmem : z ∈ Metric.eball (0 : ℂ) Rnn := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]; exact_mod_cast hzR
  have hsum := (hd.hasFPowerSeriesOnBall hRnn).hasSum hmem
  rw [zero_add] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hc := cauchyPowerSeries_closedBall_apply hR0 hd n z
  change iteratedDeriv n f 0 / (n.factorial : ℂ) * z ^ n =
    cauchyPowerSeries f 0 R' n (fun _ ↦ z)
  rw [hc]
  ring

private lemma summable_norm_iteratedDeriv_div_factorial_of_ball {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) {z : ℂ} (hz : ‖z‖ < R) :
    Summable (fun n : ℕ ↦ ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ * ‖z‖ ^ n) := by
  let r : ℝ := (‖z‖ + R) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith [norm_nonneg z]
  have hrR : r < R := by dsimp only [r]; linarith
  have hzr : ‖z‖ < r := by dsimp only [r]; linarith
  have hnorm_r : ‖(r : ℂ)‖ < R := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hr0.le] using hrR
  have hsum := hasSum_iteratedDeriv_div_factorial_of_ball hf hnorm_r
  obtain ⟨C, hC⟩ := hsum.summable.tendsto_atTop_zero.norm.bddAbove_range
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC ⟨0, rfl⟩)
  have hgeom : Summable (fun n : ℕ ↦ C * (‖z‖ / r) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hr0.le)
      ((div_lt_one hr0).mpr hzr)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
  have hn_le : ‖(iteratedDeriv n f 0 / (n.factorial : ℂ)) * (r : ℂ) ^ n‖ ≤ C :=
    hC ⟨n, rfl⟩
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] at hn_le
  calc ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ * ‖z‖ ^ n
      = (‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ * r ^ n) * (‖z‖ / r) ^ n := by
        rw [div_pow ‖z‖ r n, ← mul_div_assoc, mul_right_comm _ (r ^ n),
          mul_div_cancel_right₀ _ (pow_ne_zero n hr0.ne')]
    _ ≤ C * (‖z‖ / r) ^ n := mul_le_mul_of_nonneg_right hn_le (by positivity)

private def sigmaAntidiagonalEquivProd : (n : ℕ) × Finset.antidiagonal n ≃ ℕ × ℕ where
  toFun p := p.2.1
  invFun q := ⟨q.1 + q.2, ⟨q, Finset.mem_antidiagonal.mpr rfl⟩⟩
  left_inv p := by
    rcases p with ⟨n, ⟨q, hq⟩⟩
    rw [Finset.mem_antidiagonal] at hq
    subst hq
    rfl
  right_inv _ := rfl

private lemma summable_norm_powerSeries_mul {f g : PowerSeries ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hf : Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n f‖ * r ^ n))
    (hg : Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n g‖ * r ^ n)) :
    Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n (f * g)‖ * r ^ n) := by
  have hprod : Summable (fun q : ℕ × ℕ ↦
      (‖PowerSeries.coeff q.1 f‖ * r ^ q.1) * (‖PowerSeries.coeff q.2 g‖ * r ^ q.2)) :=
    Summable.mul_of_nonneg hf hg (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hcomp := (sigmaAntidiagonalEquivProd.summable_iff).mpr hprod
  have hsig : Summable (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n,
      (‖PowerSeries.coeff p.1 f‖ * r ^ p.1) * (‖PowerSeries.coeff p.2 g‖ * r ^ p.2)) := by
    refine hcomp.sigma.congr fun n ↦ ?_
    rw [tsum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach (Finset.antidiagonal n) fun p ↦
      (‖PowerSeries.coeff p.1 f‖ * r ^ p.1) * (‖PowerSeries.coeff p.2 g‖ * r ^ p.2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsig
  rw [PowerSeries.coeff_mul]
  calc ‖∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ * r ^ n
      ≤ (∑ p ∈ Finset.antidiagonal n,
          ‖PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖) * r ^ n :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr n)
    _ = ∑ p ∈ Finset.antidiagonal n,
          ‖PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ * r ^ n :=
        Finset.sum_mul _ _ _
    _ = ∑ p ∈ Finset.antidiagonal n,
          (‖PowerSeries.coeff p.1 f‖ * r ^ p.1) * (‖PowerSeries.coeff p.2 g‖ * r ^ p.2) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [norm_mul, ← (Finset.mem_antidiagonal.mp hp), pow_add]
        ring

private lemma hasSum_powerSeries_mul {f g : PowerSeries ℂ} {z S T : ℂ}
    (hf_norm : Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n f‖ * ‖z‖ ^ n))
    (hg_norm : Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n g‖ * ‖z‖ ^ n))
    (hf : HasSum (fun n : ℕ ↦ PowerSeries.coeff n f * z ^ n) S)
    (hg : HasSum (fun n : ℕ ↦ PowerSeries.coeff n g * z ^ n) T) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (f * g) * z ^ n) (S * T) := by
  have hprod_norm : Summable (fun q : ℕ × ℕ ↦
      ‖(PowerSeries.coeff q.1 f * z ^ q.1) * (PowerSeries.coeff q.2 g * z ^ q.2)‖) := by
    refine (Summable.mul_of_nonneg hf_norm hg_norm
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).congr fun q ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  have hmul : HasSum (fun q : ℕ × ℕ ↦
      (PowerSeries.coeff q.1 f * z ^ q.1) * (PowerSeries.coeff q.2 g * z ^ q.2)) (S * T) :=
    hf.mul hg hprod_norm.of_norm
  have hcomp := (sigmaAntidiagonalEquivProd.hasSum_iff).mpr hmul
  have hsig := hcomp.sigma fun n ↦
    hasSum_fintype (fun c : Finset.antidiagonal n ↦
      (PowerSeries.coeff c.1.1 f * z ^ c.1.1) * (PowerSeries.coeff c.1.2 g * z ^ c.1.2))
  refine hsig.congr_fun fun n ↦ ?_
  rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.antidiagonal n) fun p ↦
    (PowerSeries.coeff p.1 f * z ^ p.1) * (PowerSeries.coeff p.2 g * z ^ p.2),
    PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← (Finset.mem_antidiagonal.mp hp), pow_add]
  ring

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {R : Type*} [CommRing R]
    {u : PowerSeries R} (hu : PowerSeries.constantCoeff u = 0) :
    ∀ (d n : ℕ), n < d → PowerSeries.coeff n (u ^ d) = 0
  | 0, _, hnd => by omega
  | d + 1, n, hnd => by
    rw [_root_.pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases eq_or_ne p.2 0 with hp2 | hp2
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hu, mul_zero]
    · have hp1 : p.1 < d := by have := Finset.mem_antidiagonal.mp hp; omega
      rw [coeff_pow_eq_zero_of_constantCoeff_zero hu d p.1 hp1, zero_mul]

private lemma derivative_one_sub_exp_neg_mul_intPolyBernoulliSeries (k : ℤ) :
    d⁄dX ((1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) *
        PowerSeries.intPolyBernoulliSeries (k + 1)) =
      PowerSeries.evalNegHom (PowerSeries.exp ℚ) * PowerSeries.intPolyBernoulliSeries k := by
  let U : PowerSeries ℚ := 1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)
  have hu0 : PowerSeries.constantCoeff U = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_one, PowerSeries.evalNegHom,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp, sub_self]
  have hU_ne : U ≠ 0 := by
    intro h
    have h1 := congrArg (PowerSeries.coeff 1) h
    rw [map_sub, PowerSeries.coeff_one, PowerSeries.evalNegHom, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp] at h1
    norm_num at h1
  have hderivU : d⁄dX U = PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
    ext n
    rw [PowerSeries.coeff_derivative, map_sub, PowerSeries.coeff_one,
      PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, PowerSeries.coeff_exp, Nat.factorial_succ, pow_succ,
      Nat.cast_mul, Nat.cast_add_one, ite_eq_right (Nat.succ_ne_zero n), zero_sub]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn1, hfn]
  apply mul_left_cancel₀ hU_ne
  rw [← PowerSeries.subst_one_sub_exp_neg_polylogSeries (k + 1),
    mul_left_comm U (PowerSeries.evalNegHom (PowerSeries.exp ℚ)),
    ← PowerSeries.subst_one_sub_exp_neg_polylogSeries k]
  ext n
  let S : PowerSeries ℚ → PowerSeries ℚ := fun f ↦
    ∑ m ∈ Finset.range (n + 2), PowerSeries.C (PowerSeries.coeff m f) * U ^ m
  have hS : ∀ f (j : ℕ), j ≤ n + 1 →
      PowerSeries.coeff j (PowerSeries.subst U f) = PowerSeries.coeff j (S f) := by
    intro f j hj
    rw [PowerSeries.coeff_subst' PowerSeries.hasSubst_one_sub_exp_neg f j]
    have hsupp : Function.support
        (fun d : ℕ ↦ PowerSeries.coeff d f • PowerSeries.coeff j (U ^ d)) ⊆
        Finset.range (n + 2) := by
      intro d hd
      rw [Function.mem_support, smul_eq_mul] at hd
      by_contra hnot
      rw [Finset.mem_coe, Finset.mem_range] at hnot
      exact hd (by rw [coeff_pow_eq_zero_of_constantCoeff_zero hu0 d j (by omega), mul_zero])
    rw [finsum_eq_sum_of_support_subset _ hsupp, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, smul_eq_mul]
  have hderiv_eq :
      PowerSeries.coeff n (d⁄dX (PowerSeries.subst U (PowerSeries.polylogSeries (k + 1)))) =
        PowerSeries.coeff n (d⁄dX (S (PowerSeries.polylogSeries (k + 1)))) := by
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      hS (PowerSeries.polylogSeries (k + 1)) (n + 1) le_rfl]
  have hmul_S : U * d⁄dX (S (PowerSeries.polylogSeries (k + 1))) =
      PowerSeries.evalNegHom (PowerSeries.exp ℚ) * S (PowerSeries.polylogSeries k) := by
    dsimp only [S]
    rw [map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_pow,
      smul_eq_mul, mul_zero, add_zero, hderivU]
    cases m with
    | zero => simp
    | succ m =>
      have hcoeff : ((m + 1 : ℕ) : ℚ) *
          PowerSeries.coeff (m + 1) (PowerSeries.polylogSeries (k + 1)) =
          PowerSeries.coeff (m + 1) (PowerSeries.polylogSeries k) := by
        rw [PowerSeries.coeff_polylogSeries_succ, PowerSeries.coeff_polylogSeries_succ,
          zpow_add_one₀ (by positivity)]
        have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
        have hmp : ((m : ℚ) + 1) ^ k ≠ 0 := zpow_ne_zero k hm1
        push_cast
        field_simp [hm1, hmp]
      rw [Nat.add_sub_cancel, ← map_natCast PowerSeries.C (m + 1)]
      calc U * (PowerSeries.C (PowerSeries.coeff (m + 1) (PowerSeries.polylogSeries (k + 1))) *
            (PowerSeries.C ((m + 1 : ℕ) : ℚ) * U ^ m * PowerSeries.evalNegHom (PowerSeries.exp ℚ)))
          = PowerSeries.evalNegHom (PowerSeries.exp ℚ) *
              (PowerSeries.C (((m + 1 : ℕ) : ℚ) *
                PowerSeries.coeff (m + 1) (PowerSeries.polylogSeries (k + 1))) *
                (U ^ m * U)) := by
            rw [map_mul]; ring
        _ = PowerSeries.evalNegHom (PowerSeries.exp ℚ) *
              (PowerSeries.C (PowerSeries.coeff (m + 1) (PowerSeries.polylogSeries k)) *
                U ^ (m + 1)) := by
            rw [hcoeff, ← _root_.pow_succ]
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have h1 : (∑ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 U *
        PowerSeries.coeff p.2 (d⁄dX (PowerSeries.subst U (PowerSeries.polylogSeries (k + 1))))) =
      ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 U *
          PowerSeries.coeff p.2 (d⁄dX (S (PowerSeries.polylogSeries (k + 1)))) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≤ n := (Finset.mem_antidiagonal.mp hp) ▸ Nat.le_add_left p.2 p.1
    rcases eq_or_ne p.2 n with rfl | hlt
    · rw [hderiv_eq]
    · have hp2' : p.2 + 1 ≤ n + 1 := by omega
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
        hS _ (p.2 + 1) hp2']
  have h2 : (∑ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 (PowerSeries.evalNegHom (PowerSeries.exp ℚ)) *
        PowerSeries.coeff p.2 (PowerSeries.subst U (PowerSeries.polylogSeries k))) =
      ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 (PowerSeries.evalNegHom (PowerSeries.exp ℚ)) *
          PowerSeries.coeff p.2 (S (PowerSeries.polylogSeries k)) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≤ n + 1 := by have := Finset.mem_antidiagonal.mp hp; omega
    rw [hS _ p.2 hp2]
  rw [h1, h2, ← PowerSeries.coeff_mul, ← PowerSeries.coeff_mul, hmul_S]

private noncomputable def polyBernoulliSeriesC (k : ℤ) : PowerSeries ℂ :=
  (PowerSeries.intPolyBernoulliSeries k).map (algebraMap ℚ ℂ)

private noncomputable def polyBernoulliQSeriesC (k : ℤ) : PowerSeries ℂ :=
  (1 - PowerSeries.evalNegHom (PowerSeries.exp ℂ)) * polyBernoulliSeriesC k

private lemma coeff_polyBernoulliSeriesC (k : ℤ) (n : ℕ) :
    PowerSeries.coeff n (polyBernoulliSeriesC k) =
      (Bernoulli.intPolyBernoulli k n : ℂ) / (n.factorial : ℂ) := by
  simp [polyBernoulliSeriesC]

private lemma coeff_polyBernoulliQSeriesC_zero (k : ℤ) :
    PowerSeries.coeff 0 (polyBernoulliQSeriesC k) = 0 := by
  rw [polyBernoulliQSeriesC, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub,
    PowerSeries.constantCoeff_one, PowerSeries.evalNegHom,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp, sub_self, zero_mul]

private lemma coeff_polyBernoulliQSeriesC_succ (k : ℤ) (n : ℕ) :
    ((n : ℂ) + 1) * PowerSeries.coeff (n + 1) (polyBernoulliQSeriesC (k + 1)) =
      PowerSeries.coeff n
        (PowerSeries.evalNegHom (PowerSeries.exp ℂ) * polyBernoulliSeriesC k) := by
  have hq := congrArg (PowerSeries.map (algebraMap ℚ ℂ))
    (derivative_one_sub_exp_neg_mul_intPolyBernoulliSeries k)
  have hn := congrArg (PowerSeries.coeff n) hq
  rw [PowerSeries.coeff_map, PowerSeries.coeff_derivative, map_mul, map_add, map_natCast,
    map_one] at hn
  have h1 : (algebraMap ℚ ℂ) (PowerSeries.coeff (n + 1)
      ((1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) *
        PowerSeries.intPolyBernoulliSeries (k + 1))) *
      ((n : ℂ) + 1) =
      ((n : ℂ) + 1) * PowerSeries.coeff (n + 1) (polyBernoulliQSeriesC (k + 1)) := by
    rw [polyBernoulliQSeriesC, ← PowerSeries.coeff_map, map_mul, map_sub, map_one,
      PowerSeries.evalNegHom, PowerSeries.evalNegHom, map_rescale_kernel, PowerSeries.map_exp,
      map_neg, map_one, mul_comm]
    rfl
  have h2 : PowerSeries.coeff n ((PowerSeries.evalNegHom (PowerSeries.exp ℚ) *
      PowerSeries.intPolyBernoulliSeries k).map (algebraMap ℚ ℂ)) =
      PowerSeries.coeff n (PowerSeries.evalNegHom (PowerSeries.exp ℂ) *
        polyBernoulliSeriesC k) := by
    rw [map_mul, PowerSeries.evalNegHom, PowerSeries.evalNegHom, map_rescale_kernel,
      PowerSeries.map_exp, map_neg, map_one]
    rfl
  rw [← h1, hn, h2]

private noncomputable def polyBernoulliNegKernel : ℕ → ℂ → ℂ
  | 0 => Complex.exp
  | r + 1 => fun z ↦ Complex.exp z *
      deriv (fun u ↦ (1 - Complex.exp (-u)) * polyBernoulliNegKernel r u) z

private noncomputable def polyBernoulliPosAntideriv (m : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, PowerSeries.coeff n (polyBernoulliQSeriesC ((m + 2 : ℕ) : ℤ)) * z ^ n

private noncomputable def polyBernoulliPosKernel : ℕ → ℂ → ℂ
  | 0 => Bernoulli.bernoulliGenKernel 1
  | m + 1 => fun z ↦
      dslope (polyBernoulliPosAntideriv m) 0 z /
        dslope (fun u ↦ 1 - Complex.exp (-u)) 0 z

/-- The holomorphic exponential generating kernel
$F_k(z) = \sum_{n=0}^\infty B_n^{(k)} \frac{z^n}{n!}$ on $\{z \in \mathbb{C} : \|z\| < 2\pi\}$,
agreeing with $\frac{\mathrm{Li}_k(1 - e^{-x})}{1 - e^{-x}}$ for real $x \in (-2\pi, 2\pi) \setminus
\{0\}$. -/
noncomputable def polyBernoulliAnalyticKernel : ℤ → ℂ → ℂ
  | .ofNat 0 => Complex.exp
  | .ofNat (m + 1) => polyBernoulliPosKernel m
  | .negSucc r => polyBernoulliNegKernel (r + 1)

private lemma polyBernoulliAnalyticKernel_zero_aux (z : ℂ) :
    polyBernoulliAnalyticKernel 0 z = Complex.exp z :=
  rfl

private lemma polyBernoulliAnalyticKernel_one_aux (z : ℂ) :
    polyBernoulliAnalyticKernel 1 z = Bernoulli.bernoulliGenKernel 1 z :=
  rfl

/-- Definitional unfolding of `polyBernoulliAnalyticKernel` at order $k = 0$. -/
@[simp, grind =]
theorem polyBernoulliAnalyticKernel_zero (z : ℂ) :
    polyBernoulliAnalyticKernel 0 z = Complex.exp z :=
  polyBernoulliAnalyticKernel_zero_aux z

/-- Definitional unfolding of `polyBernoulliAnalyticKernel` at order $k = 1$. -/
theorem polyBernoulliAnalyticKernel_one (z : ℂ) :
    polyBernoulliAnalyticKernel 1 z = Bernoulli.bernoulliGenKernel 1 z :=
  polyBernoulliAnalyticKernel_one_aux z

private lemma polyBernoulliAnalyticKernel_neg_natCast (r : ℕ) :
    polyBernoulliAnalyticKernel (-(r : ℤ)) = polyBernoulliNegKernel r := by
  cases r with
  | zero =>
    change polyBernoulliAnalyticKernel (Int.ofNat 0) = polyBernoulliNegKernel 0
    rfl
  | succ r => rfl

private lemma polyBernoulliAnalyticKernel_natCast_succ (m : ℕ) :
    polyBernoulliAnalyticKernel ((m + 1 : ℕ) : ℤ) = polyBernoulliPosKernel m :=
  rfl

private lemma dslope_one_sub_exp_neg_ne_zero {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    dslope (fun u ↦ 1 - Complex.exp (-u)) 0 z ≠ 0 := by
  by_cases hz0 : z = 0
  · subst hz0
    have hd : HasDerivAt (fun u : ℂ ↦ 1 - Complex.exp (-u)) 1 0 := by
      have h := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub ((hasDerivAt_neg (0 : ℂ)).cexp)
      exact h.congr_deriv (by norm_num)
    rw [dslope_same, hd.deriv]
    exact one_ne_zero
  · rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, neg_zero, Complex.exp_zero, sub_self,
      sub_zero]
    have hne : Complex.exp (-z) - 1 ≠ 0 :=
      Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi (neg_ne_zero.mpr hz0) (by simpa using hz)
    exact div_ne_zero (fun h ↦ hne (by linear_combination -h)) hz0

private lemma polyBernoulliNegKernel_spec (r : ℕ) :
    DifferentiableOn ℂ (polyBernoulliNegKernel r) (Metric.ball 0 (2 * Real.pi)) ∧
      (∀ {z : ℂ}, ‖z‖ < 2 * Real.pi →
        HasSum (fun n : ℕ ↦ PowerSeries.coeff n (polyBernoulliSeriesC (-(r : ℤ))) * z ^ n)
          (polyBernoulliNegKernel r z)) ∧
      (∀ {z : ℂ}, ‖z‖ < 2 * Real.pi →
        Summable (fun n : ℕ ↦
          ‖PowerSeries.coeff n (polyBernoulliSeriesC (-(r : ℤ)))‖ * ‖z‖ ^ n)) := by
  induction r with
  | zero =>
    refine ⟨Complex.differentiable_exp.differentiableOn, ?_, ?_⟩
    · intro z _
      have hexp : HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.expSeries_div_hasSum_exp z
      refine hexp.congr_fun fun n ↦ ?_
      have h0 : (-(0 : ℕ) : ℤ) = 0 := rfl
      rw [coeff_polyBernoulliSeriesC, h0, Bernoulli.intPolyBernoulli_zero_left]
      push_cast
      ring
    · intro z hz
      have h := summable_norm_iteratedDeriv_div_factorial_of_ball
        Complex.differentiable_exp.differentiableOn hz
      refine h.congr fun n ↦ ?_
      have h0 : (-(0 : ℕ) : ℤ) = 0 := rfl
      rw [coeff_polyBernoulliSeriesC, h0, Bernoulli.intPolyBernoulli_zero_left,
        iteratedDeriv_complex_exp, Complex.exp_zero]
      push_cast
      rfl
  | succ r ih =>
    rcases ih with ⟨hdiff_r, hsum_r, hnorm_r⟩
    let g : ℂ → ℂ := fun u ↦ (1 - Complex.exp (-u)) * polyBernoulliNegKernel r u
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * Real.pi)) := by
      refine DifferentiableOn.mul ?_ hdiff_r
      exact (differentiableOn_const 1).sub (Complex.differentiable_exp.comp_differentiableOn
        differentiableOn_id.neg)
    have hdiff_succ : DifferentiableOn ℂ (polyBernoulliNegKernel (r + 1))
        (Metric.ball 0 (2 * Real.pi)) := by
      have hg' : DifferentiableOn ℂ (deriv g) (Metric.ball 0 (2 * Real.pi)) :=
        (hg_diff.analyticOnNhd Metric.isOpen_ball).deriv.differentiableOn
      exact Complex.differentiable_exp.differentiableOn.mul hg'
    have hseries_eq : ∀ n : ℕ,
        iteratedDeriv n (polyBernoulliNegKernel (r + 1)) 0 / (n.factorial : ℂ) =
          PowerSeries.coeff n (polyBernoulliSeriesC (-((r + 1 : ℕ) : ℤ))) := by
      intro n
      have hprod_g : ∀ {z : ℂ}, ‖z‖ < 2 * Real.pi →
          HasSum (fun m : ℕ ↦ PowerSeries.coeff m (polyBernoulliQSeriesC (-(r : ℤ))) * z ^ m)
            (g z) := by
        intro z hz
        have h1z : HasSum (fun m : ℕ ↦
            PowerSeries.coeff m (1 - PowerSeries.evalNegHom (PowerSeries.exp ℂ)) * z ^ m)
            (1 - Complex.exp (-z)) := by
          have hexp : HasSum (fun m : ℕ ↦ (-z) ^ m / (m.factorial : ℂ)) (Complex.exp (-z)) := by
            rw [Complex.exp_eq_exp_ℂ]
            exact NormedSpace.expSeries_div_hasSum_exp (-z)
          have hone : HasSum (fun m : ℕ ↦ if m = 0 then (1 : ℂ) else 0) 1 :=
            hasSum_ite_eq 0 (1 : ℂ)
          refine (hone.sub hexp).congr_fun fun m ↦ ?_
          rw [map_sub, PowerSeries.coeff_one, PowerSeries.evalNegHom, PowerSeries.coeff_rescale,
            PowerSeries.coeff_exp]
          cases m with
          | zero => simp
          | succ m =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub, Algebra.algebraMap_eq_smul_one,
              Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
            ring
        have h1z_norm : Summable (fun m : ℕ ↦
            ‖PowerSeries.coeff m (1 - PowerSeries.evalNegHom (PowerSeries.exp ℂ))‖ * ‖z‖ ^ m) := by
          have h := summable_norm_iteratedDeriv_div_factorial_of_ball
            ((differentiableOn_const (1 : ℂ)).sub
              (Complex.differentiable_exp.comp_differentiableOn differentiableOn_id.neg)) hz
          refine h.congr fun m ↦ ?_
          rw [map_sub, PowerSeries.coeff_one, PowerSeries.evalNegHom, PowerSeries.coeff_rescale,
            PowerSeries.coeff_exp]
          cases m with
          | zero => simp
          | succ m =>
            have hid : iteratedDeriv (m + 1) (fun u : ℂ ↦ 1 - Complex.exp (-u)) 0 =
                -((-1 : ℂ) ^ (m + 1)) := by
              simpa using iteratedDeriv_one_sub_exp_neg_zero (m + 1)
            change ‖iteratedDeriv (m + 1) (fun u : ℂ ↦ 1 - Complex.exp (-u)) 0 /
                ((m + 1).factorial : ℂ)‖ * ‖z‖ ^ (m + 1) =
              ‖(if m + 1 = 0 then (1 : ℂ) else 0) -
                (-1 : ℂ) ^ (m + 1) * (algebraMap ℚ ℂ) (1 / ((m + 1).factorial : ℚ))‖ *
                ‖z‖ ^ (m + 1)
            rw [hid]
            simp [norm_pow]
        exact hasSum_powerSeries_mul h1z_norm (hnorm_r hz) h1z (hsum_r hz)
      have hg_taylor : ∀ m : ℕ, iteratedDeriv m g 0 / (m.factorial : ℂ) =
          PowerSeries.coeff m (polyBernoulliQSeriesC (-(r : ℤ))) := by
        intro m
        let R' : ℝ := Real.pi
        have hR0 : 0 < R' := Real.pi_pos
        have hd : DifferentiableOn ℂ g (Metric.closedBall 0 R') := by
          refine hg_diff.mono fun w hw ↦ ?_
          rw [Metric.mem_closedBall, dist_zero_right] at hw
          rw [Metric.mem_ball, dist_zero_right]
          exact lt_of_le_of_lt hw (by dsimp only [R']; linarith [Real.pi_pos])
        have hRnn : (0 : ℝ≥0) < ⟨R', hR0.le⟩ := by exact_mod_cast hR0
        have hfps := hd.hasFPowerSeriesOnBall hRnn
        have hfps2 : HasFPowerSeriesOnBall g
            (FormalMultilinearSeries.ofScalars ℂ
              fun j ↦ PowerSeries.coeff j (polyBernoulliQSeriesC (-(r : ℤ))))
            0 (ENNReal.ofReal R') := by
          refine ⟨?_, ENNReal.ofReal_pos.mpr hR0, fun {y} hy ↦ ?_⟩
          · refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
            rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR0] at hs
            have hs_lt : ‖(s : ℂ)‖ < 2 * Real.pi := by
              rw [Complex.norm_real, Real.norm_of_nonneg s.coe_nonneg]
              linarith [Real.pi_pos]
            have hnorm := (hprod_g hs_lt).summable.tendsto_atTop_zero.norm
            rw [norm_zero] at hnorm
            refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) (hnorm.congr fun j ↦ ?_)
            rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg s.coe_nonneg]
          · rw [zero_add]
            have hy_lt : ‖y‖ < 2 * Real.pi := by
              rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
                ENNReal.ofReal_lt_ofReal_iff hR0] at hy
              linarith
            exact (hprod_g hy_lt).congr_fun fun j ↦ by
              rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
                FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
              ring
        have heq_p := hfps.hasFPowerSeriesAt.eq_formalMultilinearSeries hfps2.hasFPowerSeriesAt
        have h1 := cauchyPowerSeries_closedBall_apply hR0 hd m 1
        have h2 := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p m (fun _ ↦ (1 : ℂ))) heq_p
        change cauchyPowerSeries g 0 R' m (fun _ ↦ (1 : ℂ)) =
          (FormalMultilinearSeries.ofScalars ℂ
            fun j ↦ PowerSeries.coeff j (polyBernoulliQSeriesC (-(r : ℤ)))) m (fun _ ↦ (1 : ℂ))
          at h2
        rw [h1, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, mul_one, smul_eq_mul,
          mul_one] at h2
        exact h2
      have hexp_cd : ContDiffAt ℂ (n : WithTop ℕ∞) Complex.exp 0 :=
        Complex.contDiff_exp.contDiffAt
      have hg'_cd : ContDiffAt ℂ (n : WithTop ℕ∞) (deriv g) 0 :=
        ((hg_diff.analyticOnNhd Metric.isOpen_ball).deriv 0
          (Metric.mem_ball_self (by positivity))).contDiffAt.of_le le_top
      change iteratedDeriv n (Complex.exp * deriv g) 0 / (n.factorial : ℂ) =
        PowerSeries.coeff n (polyBernoulliSeriesC (-((r + 1 : ℕ) : ℤ)))
      rw [iteratedDeriv_mul hexp_cd hg'_cd, Finset.sum_div]
      have hneg_eq : -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) := by omega
      have hq := congrArg (PowerSeries.map (algebraMap ℚ ℂ))
        (derivative_one_sub_exp_neg_mul_intPolyBernoulliSeries (-((r + 1 : ℕ) : ℤ)))
      rw [hneg_eq] at hq
      have hexp_pos_c : (PowerSeries.evalNegHom (PowerSeries.exp ℚ)).map (algebraMap ℚ ℂ) =
          PowerSeries.evalNegHom (PowerSeries.exp ℂ) := by
        rw [PowerSeries.evalNegHom, PowerSeries.evalNegHom, map_rescale_kernel, PowerSeries.map_exp,
          map_neg, map_one]
      have hderiv_c : ((1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) *
          PowerSeries.intPolyBernoulliSeries (-(r : ℤ))).map (algebraMap ℚ ℂ) =
          polyBernoulliQSeriesC (-(r : ℤ)) := by
        rw [polyBernoulliQSeriesC, map_mul, map_sub, map_one, hexp_pos_c]
        rfl
      have hser_c : (PowerSeries.intPolyBernoulliSeries (-((r + 1 : ℕ) : ℤ))).map
          (algebraMap ℚ ℂ) = polyBernoulliSeriesC (-((r + 1 : ℕ) : ℤ)) := rfl
      have hprod_exp : PowerSeries.coeff n (PowerSeries.exp ℂ *
          d⁄dX (polyBernoulliQSeriesC (-(r : ℤ)))) =
          PowerSeries.coeff n (polyBernoulliSeriesC (-((r + 1 : ℕ) : ℤ))) := by
        have hcancel : PowerSeries.exp ℂ * PowerSeries.evalNegHom (PowerSeries.exp ℂ) = 1 := by
          have h := congrArg (PowerSeries.map (algebraMap ℚ ℂ))
            (PowerSeries.exp_mul_exp_neg_eq_one (A := ℚ))
          rw [map_mul, map_one, PowerSeries.map_exp, hexp_pos_c] at h
          exact h
        have h1 : PowerSeries.coeff n (PowerSeries.exp ℂ *
            d⁄dX (polyBernoulliQSeriesC (-(r : ℤ)))) =
            PowerSeries.coeff n (PowerSeries.exp ℂ *
              (PowerSeries.evalNegHom (PowerSeries.exp ℂ) *
                polyBernoulliSeriesC (-((r + 1 : ℕ) : ℤ)))) := by
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hq' := congrArg (PowerSeries.coeff p.2) hq
          rw [PowerSeries.coeff_map, PowerSeries.coeff_derivative, Nat.cast_add_one] at hq'
          have h1' : PowerSeries.coeff p.2 (d⁄dX (polyBernoulliQSeriesC (-(r : ℤ)))) =
              (algebraMap ℚ ℂ) (PowerSeries.coeff (p.2 + 1)
                ((1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) *
                  PowerSeries.intPolyBernoulliSeries (-(r : ℤ))) *
                ((p.2 : ℚ) + 1)) := by
            rw [PowerSeries.coeff_derivative, ← hderiv_c, PowerSeries.coeff_map]
            push_cast
            rfl
          have hneg_r : -((r : ℤ) + 1) = -((r + 1 : ℕ) : ℤ) := by omega
          rw [h1', hq', map_mul, hexp_pos_c, hneg_r, hser_c]
        rw [h1, ← mul_assoc, hcancel, one_mul]
      rw [← hprod_exp, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [iteratedDeriv_complex_exp, Complex.exp_zero, PowerSeries.coeff_exp,
        PowerSeries.coeff_derivative, ← iteratedDeriv_succ' (f := g) (n := n - i),
        ← hg_taylor (n - i + 1), Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast,
        Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      dsimp only
      have hch : ((n.choose i : ℕ) : ℂ) * 1 * iteratedDeriv (n - i + 1) g 0 / (n.factorial : ℂ) =
          (1 / (i.factorial : ℂ)) * (iteratedDeriv (n - i + 1) g 0 /
            ((n - i + 1).factorial : ℂ) * (((n - i : ℕ) : ℂ) + 1)) := by
        have hnat : n.choose i * i.factorial * (n - i).factorial = n.factorial :=
          Nat.choose_mul_factorial_mul_factorial hin
        have hc : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
            (n.factorial : ℂ) := by exact_mod_cast hnat
        have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
        have hni0 : ((n - i).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
        have hni1 : (((n - i : ℕ) : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero (n - i)
        have hch0 : ((n.choose i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hin)
        rw [Nat.factorial_succ (n - i), Nat.cast_mul, Nat.cast_add_one, ← hc]
        field_simp [hi0, hni0, hni1, hch0]
      exact hch
    refine ⟨hdiff_succ, ?_, ?_⟩
    · intro z hz
      exact (hasSum_iteratedDeriv_div_factorial_of_ball hdiff_succ hz).congr_fun fun n ↦
        by rw [hseries_eq n]
    · intro z hz
      exact (summable_norm_iteratedDeriv_div_factorial_of_ball hdiff_succ hz).congr fun n ↦
        by rw [hseries_eq n]

private lemma polyBernoulliPosKernel_spec (m : ℕ) :
    DifferentiableOn ℂ (polyBernoulliPosKernel m) (Metric.ball 0 (2 * Real.pi)) ∧
      (∀ {z : ℂ}, ‖z‖ < 2 * Real.pi →
        HasSum (fun n : ℕ ↦ PowerSeries.coeff n (polyBernoulliSeriesC ((m + 1 : ℕ) : ℤ)) * z ^ n)
          (polyBernoulliPosKernel m z)) ∧
      (∀ {z : ℂ}, ‖z‖ < 2 * Real.pi →
        Summable (fun n : ℕ ↦
          ‖PowerSeries.coeff n (polyBernoulliSeriesC ((m + 1 : ℕ) : ℤ))‖ * ‖z‖ ^ n)) := by
  induction m with
  | zero =>
    have hdiff0 : DifferentiableOn ℂ (polyBernoulliPosKernel 0) (Metric.ball 0 (2 * Real.pi)) :=
      (Bernoulli.differentiableOn_bernoulliGenKernel 1).mono fun z hz ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using hz
    refine ⟨hdiff0, ?_, ?_⟩
    · intro z hz
      exact (Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial 1 hz).congr_fun fun n ↦ by
        have h1_eq : ((0 + 1 : ℕ) : ℤ) = 1 := rfl
        have haeval1 : Polynomial.aeval (1 : ℂ) (Polynomial.bernoulli n) = (bernoulli' n : ℂ) := by
          rw [← map_one (algebraMap ℚ ℂ), Polynomial.aeval_algebraMap_apply]
          change algebraMap ℚ ℂ (Polynomial.eval 1 (Polynomial.bernoulli n)) = (bernoulli' n : ℂ)
          rw [Polynomial.bernoulli_eval_one]
          simp
        rw [coeff_polyBernoulliSeriesC, h1_eq, Bernoulli.intPolyBernoulli_one_left, haeval1]
        ring
    · intro z hz
      exact (Bernoulli.summable_norm_aeval_bernoulli_mul_pow_div_factorial 1 hz).congr fun n ↦ by
        have h1_eq : ((0 + 1 : ℕ) : ℤ) = 1 := rfl
        have haeval1 : Polynomial.aeval (1 : ℂ) (Polynomial.bernoulli n) = (bernoulli' n : ℂ) := by
          rw [← map_one (algebraMap ℚ ℂ), Polynomial.aeval_algebraMap_apply]
          change algebraMap ℚ ℂ (Polynomial.eval 1 (Polynomial.bernoulli n)) = (bernoulli' n : ℂ)
          rw [Polynomial.bernoulli_eval_one]
          simp
        rw [coeff_polyBernoulliSeriesC, h1_eq, Bernoulli.intPolyBernoulli_one_left, haeval1]
        simp [norm_pow]
        ring
  | succ m ih =>
    rcases ih with ⟨_, hsum_m, hnorm_m⟩
    let k : ℤ := ((m + 1 : ℕ) : ℤ)
    have hk1 : ((m + 1 + 1 : ℕ) : ℤ) = k + 1 := by omega
    have hprod_norm : ∀ {z : ℂ}, ‖z‖ < 2 * Real.pi →
        Summable (fun n : ℕ ↦
          ‖PowerSeries.coeff n (PowerSeries.evalNegHom (PowerSeries.exp ℂ) *
            polyBernoulliSeriesC k)‖ * ‖z‖ ^ n) := by
      intro z hz
      have hexp_norm : Summable (fun n : ℕ ↦
          ‖PowerSeries.coeff n (PowerSeries.evalNegHom (PowerSeries.exp ℂ))‖ * ‖z‖ ^ n) := by
        have h := summable_norm_iteratedDeriv_div_factorial_of_ball
          (Complex.differentiable_exp.comp_differentiableOn differentiableOn_id.neg) hz
        refine h.congr fun n ↦ ?_
        have hid : iteratedDeriv n (Complex.exp ∘ (-id : ℂ → ℂ)) 0 = (-1 : ℂ) ^ n :=
          iteratedDeriv_complex_exp_neg_zero n
        rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, hid]
        simp [norm_pow]
      exact summable_norm_powerSeries_mul (norm_nonneg z) hexp_norm (hnorm_m hz)
    have hprod_sum : ∀ {z : ℂ}, ‖z‖ < 2 * Real.pi →
        HasSum (fun n : ℕ ↦
          PowerSeries.coeff n (PowerSeries.evalNegHom (PowerSeries.exp ℂ) *
            polyBernoulliSeriesC k) * z ^ n)
          (Complex.exp (-z) * polyBernoulliPosKernel m z) := by
      intro z hz
      have hexp_norm : Summable (fun n : ℕ ↦
          ‖PowerSeries.coeff n (PowerSeries.evalNegHom (PowerSeries.exp ℂ))‖ * ‖z‖ ^ n) := by
        have h := summable_norm_iteratedDeriv_div_factorial_of_ball
          (Complex.differentiable_exp.comp_differentiableOn differentiableOn_id.neg) hz
        refine h.congr fun n ↦ ?_
        have hid : iteratedDeriv n (Complex.exp ∘ (-id : ℂ → ℂ)) 0 = (-1 : ℂ) ^ n :=
          iteratedDeriv_complex_exp_neg_zero n
        rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, hid]
        simp [norm_pow]
      have hexp_sum : HasSum (fun n : ℕ ↦
          PowerSeries.coeff n (PowerSeries.evalNegHom (PowerSeries.exp ℂ)) * z ^ n)
          (Complex.exp (-z)) := by
        have h : HasSum (fun n : ℕ ↦ (-z) ^ n / (n.factorial : ℂ)) (Complex.exp (-z)) := by
          rw [Complex.exp_eq_exp_ℂ]
          exact NormedSpace.expSeries_div_hasSum_exp (-z)
        refine h.congr_fun fun n ↦ ?_
        rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
          Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
          Rat.cast_natCast]
        ring
      exact hasSum_powerSeries_mul hexp_norm (hnorm_m hz) hexp_sum (hsum_m hz)
    let pQ : FormalMultilinearSeries ℂ ℂ ℂ :=
      FormalMultilinearSeries.ofScalars ℂ
        fun n ↦ PowerSeries.coeff n (polyBernoulliQSeriesC (k + 1))
    have hfps : HasFPowerSeriesOnBall (polyBernoulliPosAntideriv m) pQ 0
        (ENNReal.ofReal (2 * Real.pi)) := by
      have hrad : ENNReal.ofReal (2 * Real.pi) ≤ pQ.radius := by
        refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
        have hr_lt : (r : ℝ) < 2 * Real.pi := by
          rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hr
          exact hr
        have hr_c : ‖((r : ℝ) : ℂ)‖ < 2 * Real.pi := by
          simpa [Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg] using hr_lt
        have hlim := (hprod_norm hr_c).tendsto_atTop_zero
        obtain ⟨C, hC⟩ := hlim.bddAbove_range
        have hC0 : 0 ≤ C := le_trans (by positivity) (hC ⟨0, rfl⟩)
        have hbdd : Filter.Tendsto (fun n : ℕ ↦ ‖pQ n‖ * (r : ℝ) ^ n) Filter.atTop (𝓝 0) := by
          have hle : ∀ n : ℕ, ‖pQ (n + 1)‖ * (r : ℝ) ^ (n + 1) ≤
              (C * (r : ℝ)) / ((n : ℝ) + 1) := by
            intro n
            rw [FormalMultilinearSeries.ofScalars_norm]
            have hcn := coeff_polyBernoulliQSeriesC_succ k n
            have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
            have hcoeff_eq : PowerSeries.coeff (n + 1) (polyBernoulliQSeriesC (k + 1)) =
                PowerSeries.coeff n (PowerSeries.evalNegHom (PowerSeries.exp ℂ) *
                  polyBernoulliSeriesC k) / ((n : ℂ) + 1) := by
              rw [eq_div_iff hn1, mul_comm]
              exact hcn
            have hn1_pos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
            rw [hcoeff_eq, norm_div, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg hn1_pos]
            have hn_le : ‖PowerSeries.coeff n (PowerSeries.evalNegHom (PowerSeries.exp ℂ) *
                polyBernoulliSeriesC k)‖ * ‖((r : ℝ) : ℂ)‖ ^ n ≤ C := hC ⟨n, rfl⟩
            rw [Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg] at hn_le
            calc ‖PowerSeries.coeff n (PowerSeries.evalNegHom (PowerSeries.exp ℂ) *
                    polyBernoulliSeriesC k)‖ / ((n : ℝ) + 1) * (r : ℝ) ^ (n + 1)
                = (‖PowerSeries.coeff n (PowerSeries.evalNegHom (PowerSeries.exp ℂ) *
                    polyBernoulliSeriesC k)‖ * (r : ℝ) ^ n * (r : ℝ)) / ((n : ℝ) + 1) := by ring
              _ ≤ (C * (r : ℝ)) / ((n : ℝ) + 1) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn_le r.coe_nonneg)
                  hn1_pos
          rw [← Filter.tendsto_add_atTop_iff_nat 1]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            (fun n ↦ by positivity) hle
        exact FormalMultilinearSeries.le_radius_of_tendsto pQ hbdd
      refine ⟨hrad, ENNReal.ofReal_pos.mpr (by positivity), fun {y} hy ↦ ?_⟩
      rw [zero_add]
      have hy_lt : ‖y‖ < 2 * Real.pi := by
        rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
          ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hy
      have hy_mem : y ∈ Metric.eball (0 : ℂ) pQ.radius := Metric.eball_subset_eball hrad hy
      have hsum := pQ.hasSum hy_mem
      have hsum_eq : pQ.sum y = polyBernoulliPosAntideriv m y := by
        rw [FormalMultilinearSeries.sum]
        refine tsum_congr fun n ↦ ?_
        dsimp only [pQ]
        rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
          FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, hk1]
        ring
      rw [hsum_eq] at hsum
      exact hsum
    have hG_diff : DifferentiableOn ℂ (polyBernoulliPosAntideriv m)
        (Metric.ball 0 (2 * Real.pi)) := by
      refine hfps.differentiableOn.mono fun w hw ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      exact hw
    have hD_diff : DifferentiableOn ℂ (dslope (fun u ↦ 1 - Complex.exp (-u)) 0)
        (Metric.ball 0 (2 * Real.pi)) := by
      have h1 : DifferentiableOn ℂ (fun u : ℂ ↦ 1 - Complex.exp (-u)) Set.univ :=
        ((differentiableOn_const 1).sub
          (Complex.differentiable_exp.comp_differentiableOn differentiableOn_id.neg))
      exact ((Complex.differentiableOn_dslope Filter.univ_mem).mpr h1).mono
        (Set.subset_univ _)
    have hN_diff : DifferentiableOn ℂ (dslope (polyBernoulliPosAntideriv m) 0)
        (Metric.ball 0 (2 * Real.pi)) :=
      (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (by positivity)))).mpr hG_diff
    have hdiff_succ : DifferentiableOn ℂ (polyBernoulliPosKernel (m + 1))
        (Metric.ball 0 (2 * Real.pi)) :=
      fun z hz ↦ (hN_diff z hz).div (hD_diff z hz)
        (dslope_one_sub_exp_neg_ne_zero (by simpa [Metric.mem_ball, dist_zero_right] using hz))
    have hG_eq : ∀ {z : ℂ}, ‖z‖ < 2 * Real.pi →
        (1 - Complex.exp (-z)) * polyBernoulliPosKernel (m + 1) z =
          polyBernoulliPosAntideriv m z := by
      intro z hz
      have hG0 : polyBernoulliPosAntideriv m 0 = 0 := by
        dsimp only [polyBernoulliPosAntideriv]
        have h0 : PowerSeries.coeff 0 (polyBernoulliQSeriesC ((m : ℤ) + 2)) = 0 :=
          coeff_polyBernoulliQSeriesC_zero ((m : ℤ) + 2)
        have hterm : ∀ n : ℕ,
            PowerSeries.coeff n (polyBernoulliQSeriesC ((m : ℤ) + 2)) * (0 : ℂ) ^ n = 0 :=
          fun n ↦ by
            cases n with
            | zero => rw [pow_zero, mul_one]; exact h0
            | succ n => simp
        simp [hterm]
      have hD0 : (1 - Complex.exp (-(0 : ℂ))) = 0 := by simp
      have hdz : dslope (fun u ↦ 1 - Complex.exp (-u)) 0 z ≠ 0 :=
        dslope_one_sub_exp_neg_ne_zero hz
      calc (1 - Complex.exp (-z)) * polyBernoulliPosKernel (m + 1) z
          = (z * dslope (fun u ↦ 1 - Complex.exp (-u)) 0 z) *
              (dslope (polyBernoulliPosAntideriv m) 0 z /
                dslope (fun u ↦ 1 - Complex.exp (-u)) 0 z) := by
            rw [mul_dslope_zero (fun u ↦ 1 - Complex.exp (-u)) hD0 z]; rfl
        _ = z * dslope (polyBernoulliPosAntideriv m) 0 z := by
            rw [mul_assoc, mul_div_cancel₀ _ hdz]
        _ = polyBernoulliPosAntideriv m z :=
            mul_dslope_zero (polyBernoulliPosAntideriv m) hG0 z
    have hseries_eq : ∀ n : ℕ,
        iteratedDeriv n (polyBernoulliPosKernel (m + 1)) 0 / (n.factorial : ℂ) =
          PowerSeries.coeff n (polyBernoulliSeriesC (k + 1)) := by
      intro n
      have hball : Metric.ball (0 : ℂ) (2 * Real.pi) ∈ 𝓝 (0 : ℂ) :=
        Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))
      have hev : (fun z : ℂ ↦ (1 - Complex.exp (-z)) * polyBernoulliPosKernel (m + 1) z) =ᶠ[𝓝 0]
          polyBernoulliPosAntideriv m :=
        Filter.eventually_of_mem hball fun z hz ↦ hG_eq (by simpa [dist_zero_right] using hz)
      have hG_taylor : iteratedDeriv n (polyBernoulliPosAntideriv m) 0 / (n.factorial : ℂ) =
          PowerSeries.coeff n (polyBernoulliQSeriesC (k + 1)) := by
        have hfac := hfps.factorial_smul 1 n
        rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at hfac
        dsimp only [pQ] at hfac
        rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
          nsmul_eq_mul] at hfac
        have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        rw [← hfac, mul_div_cancel_left₀ _ hfn]
      let T : PowerSeries ℂ := PowerSeries.mk fun j ↦
        iteratedDeriv j (polyBernoulliPosKernel (m + 1)) 0 / (j.factorial : ℂ)
      have hQT : polyBernoulliQSeriesC (k + 1) =
          (1 - PowerSeries.evalNegHom (PowerSeries.exp ℂ)) * T := by
        ext j
        have hG_j : iteratedDeriv j (polyBernoulliPosAntideriv m) 0 / (j.factorial : ℂ) =
            PowerSeries.coeff j (polyBernoulliQSeriesC (k + 1)) := by
          have hfac := hfps.factorial_smul 1 j
          rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one,
            one_smul] at hfac
          dsimp only [pQ] at hfac
          rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
            nsmul_eq_mul] at hfac
          have hfj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          rw [← hfac, mul_div_cancel_left₀ _ hfj]
        have hcd1 : ContDiffAt ℂ (j : WithTop ℕ∞) (fun u : ℂ ↦ 1 - Complex.exp (-u)) 0 :=
          ((contDiffAt_const (c := (1 : ℂ))).sub
            (Complex.contDiff_exp.comp contDiff_id.neg).contDiffAt)
        have hcd2 : ContDiffAt ℂ (j : WithTop ℕ∞) (polyBernoulliPosKernel (m + 1)) 0 :=
          ((hdiff_succ.analyticOnNhd Metric.isOpen_ball) 0
            (Metric.mem_ball_self (by positivity))).contDiffAt.of_le le_top
        have hmul := iteratedDeriv_mul hcd1 hcd2
        rw [Pi.mul_def] at hmul
        have hevj' := (hev.iteratedDeriv_eq j)
        rw [hmul] at hevj'
        rw [← hG_j, ← hevj', Finset.sum_div, PowerSeries.coeff_mul,
          Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one, PowerSeries.evalNegHom,
          PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
          iteratedDeriv_one_sub_exp_neg_zero i]
        cases i with
        | zero => simp
        | succ i =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub, Algebra.algebraMap_eq_smul_one,
            Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
          have hnat : j.choose (i + 1) * (i + 1).factorial * (j - (i + 1)).factorial =
              j.factorial :=
            Nat.choose_mul_factorial_mul_factorial hij
          have hc : ((j.choose (i + 1) : ℕ) : ℂ) *
              ((i + 1).factorial : ℂ) * ((j - (i + 1)).factorial : ℂ) = (j.factorial : ℂ) := by
            exact_mod_cast hnat
          have hi0 : ((i + 1).factorial : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + 1))
          have hji0 : ((j - (i + 1)).factorial : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - (i + 1)))
          have hch0 : ((j.choose (i + 1) : ℕ) : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hij)
          rw [← hc]
          field_simp [hi0, hji0, hch0]
      have hU_ne : (1 - PowerSeries.evalNegHom (PowerSeries.exp ℂ)) ≠ 0 := by
        intro h
        have h1 := congrArg (PowerSeries.coeff 1) h
        rw [map_sub, PowerSeries.coeff_one, PowerSeries.evalNegHom,
          PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at h1
        norm_num at h1
      have hT_eq : T = polyBernoulliSeriesC (k + 1) :=
        mul_left_cancel₀ hU_ne (hQT.symm.trans rfl)
      have hnT := congrArg (PowerSeries.coeff n) hT_eq
      simpa [T] using hnT
    refine ⟨hdiff_succ, ?_, ?_⟩
    · intro z hz
      exact (hasSum_iteratedDeriv_div_factorial_of_ball hdiff_succ hz).congr_fun fun n ↦
        by rw [hseries_eq n, hk1]
    · intro z hz
      exact (summable_norm_iteratedDeriv_div_factorial_of_ball hdiff_succ hz).congr fun n ↦
        by rw [hseries_eq n, hk1]

private lemma polyBernoulliAnalyticKernel_spec (k : ℤ) :
    DifferentiableOn ℂ (polyBernoulliAnalyticKernel k) (Metric.ball 0 (2 * Real.pi)) ∧
      (∀ {z : ℂ}, ‖z‖ < 2 * Real.pi →
        HasSum (fun n : ℕ ↦ (Bernoulli.intPolyBernoulli k n : ℂ) * z ^ n / (n.factorial : ℂ))
          (polyBernoulliAnalyticKernel k z)) ∧
      (∀ {z : ℂ}, ‖z‖ < 2 * Real.pi →
        Summable (fun n : ℕ ↦
          ‖(Bernoulli.intPolyBernoulli k n : ℂ) * z ^ n / (n.factorial : ℂ)‖)) := by
  have hconv : ∀ k : ℤ,
      (∀ {z : ℂ}, ‖z‖ < 2 * Real.pi →
        HasSum (fun n : ℕ ↦ PowerSeries.coeff n (polyBernoulliSeriesC k) * z ^ n)
          (polyBernoulliAnalyticKernel k z)) →
      (∀ {z : ℂ}, ‖z‖ < 2 * Real.pi →
        Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n (polyBernoulliSeriesC k)‖ * ‖z‖ ^ n)) →
      (∀ {z : ℂ}, ‖z‖ < 2 * Real.pi →
        HasSum (fun n : ℕ ↦ (Bernoulli.intPolyBernoulli k n : ℂ) * z ^ n / (n.factorial : ℂ))
          (polyBernoulliAnalyticKernel k z)) ∧
      (∀ {z : ℂ}, ‖z‖ < 2 * Real.pi →
        Summable (fun n : ℕ ↦
          ‖(Bernoulli.intPolyBernoulli k n : ℂ) * z ^ n / (n.factorial : ℂ)‖)) := by
    intro k hs hn
    refine ⟨fun hz ↦ (hs hz).congr_fun fun n ↦ ?_, fun hz ↦ (hn hz).congr fun n ↦ ?_⟩
    · rw [coeff_polyBernoulliSeriesC]; ring
    · rw [coeff_polyBernoulliSeriesC]
      simp [norm_pow]
      ring
  cases k with
  | ofNat m =>
    cases m with
    | zero =>
      have h0 := polyBernoulliNegKernel_spec 0
      have h0' := polyBernoulliAnalyticKernel_neg_natCast 0
      have h0_eq : (-(0 : ℕ) : ℤ) = (Int.ofNat 0 : ℤ) := rfl
      rw [h0_eq] at h0 h0'
      rw [← h0'] at h0
      exact ⟨h0.1, hconv 0 h0.2.1 h0.2.2⟩
    | succ m =>
      have hm := polyBernoulliPosKernel_spec m
      rw [← polyBernoulliAnalyticKernel_natCast_succ m] at hm
      exact ⟨hm.1, hconv ((m + 1 : ℕ) : ℤ) hm.2.1 hm.2.2⟩
  | negSucc r =>
    have hr := polyBernoulliNegKernel_spec (r + 1)
    have hneg : Int.negSucc r = -((r + 1 : ℕ) : ℤ) := rfl
    rw [← polyBernoulliAnalyticKernel_neg_natCast (r + 1), ← hneg] at hr
    exact ⟨hr.1, hconv (Int.negSucc r) hr.2.1 hr.2.2⟩

/-- For every integer order $k \in \mathbb{Z}$, `polyBernoulliAnalyticKernel k` is holomorphic on
the open disc $\{z \in \mathbb{C} : \|z\| < 2\pi\}$. -/
theorem differentiableOn_polyBernoulliAnalyticKernel (k : ℤ) :
    DifferentiableOn ℂ (polyBernoulliAnalyticKernel k) (Metric.ball 0 (2 * Real.pi)) :=
  (polyBernoulliAnalyticKernel_spec k).1

/-- For every integer order $k \in \mathbb{Z}$ and $z \in \mathbb{C}$ with $\|z\| < 2\pi$,
$\sum_{n=0}^{\infty} B_n^{(k)} \frac{z^n}{n!} = F_k(z)$. -/
theorem hasSum_polyBernoulliAnalyticKernel (k : ℤ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (Bernoulli.intPolyBernoulli k n : ℂ) * z ^ n / (n.factorial : ℂ))
      (polyBernoulliAnalyticKernel k z) :=
  (polyBernoulliAnalyticKernel_spec k).2.1 hz

/-- For every integer order $k \in \mathbb{Z}$ and $z \in \mathbb{C}$ with $\|z\| < 2\pi$,
the generating series $\sum_{n=0}^{\infty} \left\|B_n^{(k)} \frac{z^n}{n!}\right\|$ converges. -/
theorem summable_norm_polyBernoulliAnalyticKernel (k : ℤ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    Summable (fun n : ℕ ↦ ‖(Bernoulli.intPolyBernoulli k n : ℂ) * z ^ n / (n.factorial : ℂ)‖) :=
  (polyBernoulliAnalyticKernel_spec k).2.2 hz

/-- Evaluating `polyBernoulliAnalyticKernel k` at $0 \in \mathbb{C}$ yields $1$. -/
@[simp, grind =]
theorem polyBernoulliAnalyticKernel_zero_point (k : ℤ) :
    polyBernoulliAnalyticKernel k 0 = 1 := by
  have hs := hasSum_polyBernoulliAnalyticKernel k (z := 0) (by simpa using Real.two_pi_pos)
  have h1 : HasSum (fun n : ℕ ↦
      (Bernoulli.intPolyBernoulli k n : ℂ) * (0 : ℂ) ^ n / (n.factorial : ℂ)) 1 := by
    refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ ?_
    cases n with
    | zero => simp
    | succ n => simp
  exact hs.unique h1

/-- For every real $x \in (-2\pi, 2\pi)$, `polyBernoulliAnalyticKernel k (x : ℂ)` has zero
imaginary part. -/
@[simp]
theorem polyBernoulliAnalyticKernel_ofReal_im (k : ℤ) {x : ℝ} (hx : |x| < 2 * Real.pi) :
    (polyBernoulliAnalyticKernel k (x : ℂ)).im = 0 := by
  have hx_ball : ‖(x : ℂ)‖ < 2 * Real.pi := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hs := Complex.imCLM.hasSum (hasSum_polyBernoulliAnalyticKernel k hx_ball)
  have h0 : HasSum (fun n : ℕ ↦
      Complex.imCLM ((Bernoulli.intPolyBernoulli k n : ℂ) * (x : ℂ) ^ n / (n.factorial : ℂ)))
      0 := by
    refine hasSum_zero.congr_fun fun n ↦ ?_
    change ((Bernoulli.intPolyBernoulli k n : ℂ) * (x : ℂ) ^ n / (n.factorial : ℂ)).im = 0
    have hreal : (Bernoulli.intPolyBernoulli k n : ℂ) * (x : ℂ) ^ n / (n.factorial : ℂ) =
        (((Bernoulli.intPolyBernoulli k n : ℝ) * x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hreal, Complex.ofReal_im]
  exact hs.unique h0

/-- For every real $x \in (-2\pi, 2\pi)$, `((polyBernoulliAnalyticKernel k (x : ℂ)).re : ℂ)`
equals `polyBernoulliAnalyticKernel k (x : ℂ)`. -/
theorem ofReal_re_polyBernoulliAnalyticKernel (k : ℤ) {x : ℝ} (hx : |x| < 2 * Real.pi) :
    ((polyBernoulliAnalyticKernel k (x : ℂ)).re : ℂ) = polyBernoulliAnalyticKernel k (x : ℂ) :=
  Complex.ext rfl (by simp [polyBernoulliAnalyticKernel_ofReal_im k hx])

/-- For every real $x \in (-2\pi, 2\pi)$, the real exponential generating series of $B_n^{(k)}$
converges to `(polyBernoulliAnalyticKernel k (x : ℂ)).re`. -/
theorem hasSum_re_polyBernoulliAnalyticKernel (k : ℤ) {x : ℝ} (hx : |x| < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (Bernoulli.intPolyBernoulli k n : ℝ) * x ^ n / (n.factorial : ℝ))
      (polyBernoulliAnalyticKernel k (x : ℂ)).re := by
  have hx_ball : ‖(x : ℂ)‖ < 2 * Real.pi := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hs := Complex.reCLM.hasSum (hasSum_polyBernoulliAnalyticKernel k hx_ball)
  refine hs.congr_fun fun n ↦ ?_
  have hreal : (Bernoulli.intPolyBernoulli k n : ℂ) * (x : ℂ) ^ n / (n.factorial : ℂ) =
      (((Bernoulli.intPolyBernoulli k n : ℝ) * x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  change (Bernoulli.intPolyBernoulli k n : ℝ) * x ^ n / (n.factorial : ℝ) =
    Complex.reCLM ((Bernoulli.intPolyBernoulli k n : ℂ) * (x : ℂ) ^ n / (n.factorial : ℂ))
  rw [hreal]
  exact (Complex.ofReal_re _).symm

/-- Complex differential recurrence for `polyBernoulliAnalyticKernel`:
for all $k \in \mathbb{Z}$ and $\|z\| < 2\pi$,
$\frac{d}{dz}\bigl((1 - e^{-z}) F_{k+1}(z)\bigr) = e^{-z} F_k(z)$. -/
theorem hasDerivAt_one_sub_exp_neg_mul_polyBernoulliAnalyticKernel
    (k : ℤ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    HasDerivAt (fun u ↦ (1 - Complex.exp (-u)) * polyBernoulliAnalyticKernel (k + 1) u)
      (Complex.exp (-z) * polyBernoulliAnalyticKernel k z) z := by
  have hk1 := (polyBernoulliAnalyticKernel_spec (k + 1)).1
  have hprod_diff : DifferentiableOn ℂ
      (fun u ↦ (1 - Complex.exp (-u)) * polyBernoulliAnalyticKernel (k + 1) u)
      (Metric.ball 0 (2 * Real.pi)) :=
    ((differentiableOn_const 1).sub
      (Complex.differentiable_exp.comp_differentiableOn differentiableOn_id.neg)).mul hk1
  have hda : DifferentiableAt ℂ
      (fun u ↦ (1 - Complex.exp (-u)) * polyBernoulliAnalyticKernel (k + 1) u) z :=
    hprod_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa [dist_zero_right] using hz))
  refine hda.hasDerivAt.congr_deriv ?_
  have hderiv_diff : DifferentiableOn ℂ
      (deriv (fun u ↦ (1 - Complex.exp (-u)) * polyBernoulliAnalyticKernel (k + 1) u))
      (Metric.ball 0 (2 * Real.pi)) :=
    (hprod_diff.analyticOnNhd Metric.isOpen_ball).deriv.differentiableOn
  have hsum_deriv := hasSum_iteratedDeriv_div_factorial_of_ball hderiv_diff hz
  have hexp_norm : Summable (fun n : ℕ ↦
      ‖PowerSeries.coeff n (PowerSeries.evalNegHom (PowerSeries.exp ℂ))‖ * ‖z‖ ^ n) := by
    have h := summable_norm_iteratedDeriv_div_factorial_of_ball
      (Complex.differentiable_exp.comp_differentiableOn differentiableOn_id.neg) hz
    refine h.congr fun n ↦ ?_
    have hid : iteratedDeriv n (Complex.exp ∘ (-id : ℂ → ℂ)) 0 = (-1 : ℂ) ^ n :=
      iteratedDeriv_complex_exp_neg_zero n
    rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, hid]
    simp [norm_pow]
  have hexp_sum : HasSum (fun n : ℕ ↦
      PowerSeries.coeff n (PowerSeries.evalNegHom (PowerSeries.exp ℂ)) * z ^ n)
      (Complex.exp (-z)) := by
    have h : HasSum (fun n : ℕ ↦ (-z) ^ n / (n.factorial : ℂ)) (Complex.exp (-z)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (-z)
    refine h.congr_fun fun n ↦ ?_
    rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast]
    ring
  have hk_norm : Summable (fun n : ℕ ↦
      ‖PowerSeries.coeff n (polyBernoulliSeriesC k)‖ * ‖z‖ ^ n) := by
    refine ((polyBernoulliAnalyticKernel_spec k).2.2 hz).congr fun n ↦ ?_
    rw [coeff_polyBernoulliSeriesC]
    simp [norm_pow]
    ring
  have hk_sum : HasSum (fun n : ℕ ↦ PowerSeries.coeff n (polyBernoulliSeriesC k) * z ^ n)
      (polyBernoulliAnalyticKernel k z) :=
    ((polyBernoulliAnalyticKernel_spec k).2.1 hz).congr_fun fun n ↦ by
      rw [coeff_polyBernoulliSeriesC]; ring
  have hprod_sum := hasSum_powerSeries_mul hexp_norm hk_norm hexp_sum hk_sum
  refine hsum_deriv.unique (hprod_sum.congr_fun fun n ↦ ?_)
  rw [← coeff_polyBernoulliQSeriesC_succ k n, polyBernoulliQSeriesC]
  have hcd1 : ContDiffAt ℂ ((n + 1 : ℕ) : WithTop ℕ∞) (fun u : ℂ ↦ 1 - Complex.exp (-u)) 0 :=
    ((contDiffAt_const (c := (1 : ℂ))).sub
      (Complex.contDiff_exp.comp contDiff_id.neg).contDiffAt)
  have hcd2 : ContDiffAt ℂ ((n + 1 : ℕ) : WithTop ℕ∞) (polyBernoulliAnalyticKernel (k + 1)) 0 :=
    ((hk1.analyticOnNhd Metric.isOpen_ball) 0
      (Metric.mem_ball_self (by positivity))).contDiffAt.of_le le_top
  have hmul := iteratedDeriv_mul hcd1 hcd2
  rw [Pi.mul_def] at hmul
  rw [← iteratedDeriv_succ', hmul, Finset.sum_div]
  have hsum_eq : (∑ x ∈ Finset.range (n + 1 + 1),
      ((n + 1).choose x : ℂ) * iteratedDeriv x (fun u : ℂ ↦ 1 - Complex.exp (-u)) 0 *
        iteratedDeriv (n + 1 - x) (polyBernoulliAnalyticKernel (k + 1)) 0 /
        ((n + 1).factorial : ℂ)) =
      ∑ x ∈ Finset.range (n + 1 + 1),
        PowerSeries.coeff x (1 - PowerSeries.evalNegHom (PowerSeries.exp ℂ)) *
          PowerSeries.coeff (n + 1 - x) (polyBernoulliSeriesC (k + 1)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_polyBernoulliSeriesC, map_sub, PowerSeries.coeff_one, PowerSeries.evalNegHom,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      iteratedDeriv_one_sub_exp_neg_zero i]
    have hfk_i : ∀ m : ℕ, iteratedDeriv m (polyBernoulliAnalyticKernel (k + 1)) 0 =
        (Bernoulli.intPolyBernoulli (k + 1) m : ℂ) := by
      intro m
      let R' : ℝ := Real.pi
      have hR0 : 0 < R' := Real.pi_pos
      have hd' : DifferentiableOn ℂ (polyBernoulliAnalyticKernel (k + 1))
          (Metric.closedBall 0 R') := by
        refine hk1.mono fun w hw ↦ ?_
        rw [Metric.mem_closedBall, dist_zero_right] at hw
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt hw (by dsimp only [R']; linarith [Real.pi_pos])
      have hRnn : (0 : ℝ≥0) < ⟨R', hR0.le⟩ := by exact_mod_cast hR0
      have hfps1 := hd'.hasFPowerSeriesOnBall hRnn
      have hfps2 : HasFPowerSeriesOnBall (polyBernoulliAnalyticKernel (k + 1))
          (FormalMultilinearSeries.ofScalars ℂ
            fun j ↦ (Bernoulli.intPolyBernoulli (k + 1) j : ℂ) / (j.factorial : ℂ))
          0 (ENNReal.ofReal R') := by
        refine ⟨?_, ENNReal.ofReal_pos.mpr hR0, fun {y} hy ↦ ?_⟩
        · refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
          rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR0] at hs
          have hs_lt : ‖(s : ℂ)‖ < 2 * Real.pi := by
            rw [Complex.norm_real, Real.norm_of_nonneg s.coe_nonneg]
            linarith [Real.pi_pos]
          have hnorm := ((polyBernoulliAnalyticKernel_spec (k + 1)).2.1
            hs_lt).summable.tendsto_atTop_zero.norm
          rw [norm_zero] at hnorm
          refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) (hnorm.congr fun j ↦ ?_)
          rw [FormalMultilinearSeries.ofScalars_norm, norm_div, norm_mul, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg s.coe_nonneg]
          simp
          ring
        · rw [zero_add]
          have hy_lt : ‖y‖ < 2 * Real.pi := by
            rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
              ENNReal.ofReal_lt_ofReal_iff hR0] at hy
            linarith
          exact ((polyBernoulliAnalyticKernel_spec (k + 1)).2.1 hy_lt).congr_fun fun j ↦ by
            rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
              FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
            ring
      have heq_p := hfps1.hasFPowerSeriesAt.eq_formalMultilinearSeries hfps2.hasFPowerSeriesAt
      have h1 := cauchyPowerSeries_closedBall_apply hR0 hd' m 1
      have h2 := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p m (fun _ ↦ (1 : ℂ))) heq_p
      change cauchyPowerSeries (polyBernoulliAnalyticKernel (k + 1)) 0 R' m (fun _ ↦ (1 : ℂ)) =
        (FormalMultilinearSeries.ofScalars ℂ
          fun j ↦ (Bernoulli.intPolyBernoulli (k + 1) j : ℂ) / (j.factorial : ℂ)) m
          (fun _ ↦ (1 : ℂ)) at h2
      rw [h1, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, mul_one, smul_eq_mul,
        mul_one] at h2
      have hfm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      exact (div_left_inj₀ hfm).mp h2
    rw [hfk_i]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub, Algebra.algebraMap_eq_smul_one,
        Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      have hnat : (n + 1).choose (i + 1) * (i + 1).factorial * (n + 1 - (i + 1)).factorial =
          (n + 1).factorial :=
        Nat.choose_mul_factorial_mul_factorial hij
      have hc : (((n + 1).choose (i + 1) : ℕ) : ℂ) *
          ((i + 1).factorial : ℂ) * ((n + 1 - (i + 1)).factorial : ℂ) =
          ((n + 1).factorial : ℂ) := by
        exact_mod_cast hnat
      have hi0 : ((i + 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + 1))
      have hji0 : ((n + 1 - (i + 1)).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1 - (i + 1)))
      have hch0 : (((n + 1).choose (i + 1) : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hij)
      rw [← hc]
      field_simp [hi0, hji0, hch0]
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn_succ : ∀ c : ℂ, c / (n.factorial : ℂ) =
      ((n : ℂ) + 1) * (c / ((n + 1).factorial : ℂ)) := fun c ↦ by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp [hn1, hfn]
  simp_rw [hn_succ]
  rw [← Finset.mul_sum, hsum_eq, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]


end Papers.arxiv_1212_3989

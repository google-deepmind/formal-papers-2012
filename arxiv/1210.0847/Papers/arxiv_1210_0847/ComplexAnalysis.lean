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

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_1210_0847.Preliminaries

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Complex Generating Function, Derivative Limits, and Contour Integrals for $q$-Genocchi Polynomials

Formalization of Section 3 (equations (115)–(117) and the two complex-analytic theorems) of
Serkan Araci, Mehmet Acikgoz, Hassan Jolany, and Yuan He, *"Identities involving $q$-Genocchi
numbers and polynomials"* (`arXiv:1210.0847`, compiled `main.tex`
before `\end{document}`): generating series on pole-free discs, term-by-term Taylor
differentiation, the $t \to 0$ derivative limit theorem, Cauchy's circle-integral formula on
$C(0, r)$, and an explicit $\varepsilon$-separated Hankel keyhole contour analysis.

## Main declarations & Source correspondence

- `main.tex`, ll. 645–650 (Eq. (115)): `eq_115_qGenocchiGenKernel_eq_tsum`,
  `eq_115_qGenocchiGenKernel_eq_tsum_of_norm_lt_radius`,
  `eq_115_qGenocchiGenKernel_eq_tsum_of_norm_log_add_lt_pi`,
  `eq_115_qGenocchiGenKernel_zero_left_eq_tsum`, `eq_115_genocchi_eq_tsum`,
  `qGenocchiGenKernel_hasFPowerSeriesOnBall`.
- `main.tex`, ll. 652–658 (Eq. (116)): `eq_116_iteratedDeriv_qGenocchiGenKernel`,
  `eq_116_iteratedDeriv_qGenocchiGenKernel_of_norm_lt_radius`,
  `eq_116_iteratedDeriv_qGenocchiGenKernel_of_norm_log_add_lt_pi`,
  `hasSum_iteratedDeriv_qGenocchiGenKernel_of_ball`,
  `hasSum_iteratedDeriv_term_qGenocchiGenKernel_of_ball`,
  `eq_116_iteratedDeriv_tsum_eq_tsum_iteratedDeriv`.
- `main.tex`, ll. 660–670 (Theorem 8 / Eq. (117)):
  `eq_117_tendsto_iteratedDeriv_qGenocchiGenKernel`, `eq_117_tendsto_iteratedDeriv_tsum`,
  `eq_117_tendsto_iteratedDeriv_qGenocchiNumber`, `eq_117_tendsto_iteratedDeriv_genocchi`.
- `main.tex`, ll. 672–686 (Theorem 9): `circleIntegral_qGenocchiGenKernel`,
  `circleIntegral_qGenocchiGenKernel_of_lt_radius`,
  `circleIntegral_qGenocchiGenKernel_of_lt_pi_sub_norm_log`, `circleIntegral_genocchi`,
  `circleIntegral_qGenocchiNumber`, `hankelRayIntegrand`, `hankelLoopIntegral`,
  `hankelTruncatedLoopIntegral`, `hankelClosedTruncatedLoopIntegral`, `hankel_contour_endpoints`,
  `integrableOn_hankelRayIntegrand_Ioi`, `tendsto_hankelTruncatedLoopIntegral`,
  `tendsto_hankelClosedTruncatedLoopIntegral`, `tendsto_hankelLoopIntegral_circleIntegral`,
  `eq_theorem_9_hankelLoopIntegral`, `eq_theorem_9_hankelLoopIntegral_genocchi`.

## Formalization Notes

- In `main.tex` (`arXiv:1210.0847`, ll. 678–686), the Hankel
  contour identity for $G_{n,q}(x)$ omits convergence and pole-avoidance conditions.
  Integrability along $(-\infty, -r]$ requires $\mathrm{Re}(x) > 0$ (at $q = 1$, $x = 0$, $n = 0$,
  $2/(e^{-u} + 1) \to 2$ is not integrable) and $q e^{-u} + 1 \neq 0$ for $u \ge 0$ (at $q = -2$,
  $t = -\ln 2$ is a pole), while the loop around $0$ must avoid nonzero zeros of $q e^t + 1$
  (ensured here by keeping $\overline{B}(0, r)$ pole-free).
-/

@[expose] public section

namespace Papers.arxiv_1210_0847

open Complex Filter MeasureTheory Metric Set PaperLib Topology
open scoped ENNReal NNReal Real

/-! ### 1. Complex generating identity and term-by-term differentiation -/

section GeneratingAndIteratedDeriv

private lemma mul_exp_add_one_ne_zero_of_lt_radius {q : ℂ} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0)
    {w : ℂ} (hw : ‖w‖ < frobeniusEulerGenRadius (-q⁻¹)) : q * Complex.exp w + 1 ≠ 0 := by
  have hne : -q⁻¹ ≠ 1 := fun h ↦ hq1 <| by
    have hm := congr_arg (q * ·) h
    rw [mul_neg, mul_inv_cancel₀ hq0, mul_one] at hm; linear_combination -hm
  intro heq
  apply exp_ne_of_norm_lt_frobeniusEulerGenRadius hne hw
  have hm := congr_arg (q⁻¹ * ·) heq
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul, mul_one, mul_zero] at hm
  exact add_eq_zero_iff_eq_neg.mp hm

private lemma exp_ne_neg_one_of_norm_lt_pi {z : ℂ} (hz : ‖z‖ < Real.pi) :
    Complex.exp z ≠ -1 := by
  intro heq
  rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have hz_eq : z = ((2 * k + 1 : ℤ) : ℂ) * Real.pi * Complex.I := by rw [hk]; push_cast; ring
  have hk_ge : (1 : ℝ) ≤ |(2 * k + 1 : ℝ)| := by
    exact_mod_cast Int.one_le_abs (by omega : (2 * k + 1 : ℤ) ≠ 0)
  have hnorm : ‖z‖ = |(2 * k + 1 : ℝ)| * Real.pi := by
    rw [hz_eq, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; push_cast; rfl
  linarith [le_mul_of_one_le_left Real.pi_pos.le hk_ge]

private lemma mul_exp_add_one_ne_zero_of_norm_lt_pi_sub_log {q : ℂ} (hq0 : q ≠ 0)
    {w : ℂ} (hw : ‖w‖ < Real.pi - ‖Complex.log q‖) : q * Complex.exp w + 1 ≠ 0 := by
  intro heq
  apply exp_ne_neg_one_of_norm_lt_pi ((norm_add_le (Complex.log q) w).trans_lt (by linarith))
  rw [Complex.exp_add, Complex.exp_log hq0]
  exact eq_neg_of_add_eq_zero_left heq

/-- Generating-function expansion on any open ball around `0` avoiding zeros of $q e^w + 1$. -/
theorem eq_115_qGenocchiGenKernel_eq_tsum (q x : ℂ) {r : ℝ}
    (hr : ∀ w ∈ Metric.ball (0 : ℂ) r, q * Complex.exp w + 1 ≠ 0) {t : ℂ} (ht : ‖t‖ < r) :
    qGenocchiGenKernel q x t =
      ∑' n : ℕ, (qGenocchiPoly q n).eval x * t ^ n / (n.factorial : ℂ) :=
  (tsum_eval_qGenocchiPoly_div_factorial_of_ball q x hr ht).symm

/-- Generating-function expansion on `‖t‖ < frobeniusEulerGenRadius (-q⁻¹)` for $q \neq 0$ and
$1 + q \neq 0$. -/
theorem eq_115_qGenocchiGenKernel_eq_tsum_of_norm_lt_radius {q : ℂ} (hq0 : q ≠ 0)
    (hq1 : 1 + q ≠ 0) (x : ℂ) {t : ℂ} (ht : ‖t‖ < frobeniusEulerGenRadius (-q⁻¹)) :
    qGenocchiGenKernel q x t =
      ∑' n : ℕ, (qGenocchiPoly q n).eval x * t ^ n / (n.factorial : ℂ) :=
  (hasSum_eval_qGenocchiPoly_div_factorial_of_norm_lt_radius hq0 hq1 x ht).tsum_eq.symm

/-- Generating-function expansion on `‖t‖ < Real.pi - ‖Complex.log q‖` for $q \neq 0$. -/
theorem eq_115_qGenocchiGenKernel_eq_tsum_of_norm_log_add_lt_pi {q : ℂ} (hq0 : q ≠ 0)
    (x : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi - ‖Complex.log q‖) :
    qGenocchiGenKernel q x t =
      ∑' n : ℕ, (qGenocchiPoly q n).eval x * t ^ n / (n.factorial : ℂ) :=
  (hasSum_eval_qGenocchiPoly_div_factorial_of_norm_log_add_lt_pi hq0 x ht).tsum_eq.symm

/-- Entire generating-function expansion at $q = 0$ for all $t \in \mathbb{C}$. -/
theorem eq_115_qGenocchiGenKernel_zero_left_eq_tsum (x t : ℂ) :
    qGenocchiGenKernel 0 x t =
      ∑' n : ℕ, (qGenocchiPoly (0 : ℂ) n).eval x * t ^ n / (n.factorial : ℂ) :=
  eq_115_qGenocchiGenKernel_eq_tsum 0 x (r := ‖t‖ + 1) (fun _ _ ↦ by simp) (by linarith)

/-- Classical generating-function expansion at $q = 1$ on `‖t‖ < Real.pi`. -/
theorem eq_115_genocchi_eq_tsum (x : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    qGenocchiGenKernel 1 x t =
      ∑' n : ℕ, ((Polynomial.genocchi n).map (algebraMap ℚ ℂ)).eval x * t ^ n /
        (n.factorial : ℂ) :=
  (hasSum_eval_genocchi_div_factorial x ht).tsum_eq.symm

/-- Power-series representation of `qGenocchiGenKernel q x` on any positive-radius open ball
around `0` avoiding zeros of $q e^w + 1$. -/
theorem qGenocchiGenKernel_hasFPowerSeriesOnBall (q x : ℂ) {r : ℝ} (hrpos : 0 < r)
    (hr : ∀ w ∈ Metric.ball (0 : ℂ) r, q * Complex.exp w + 1 ≠ 0) :
    HasFPowerSeriesOnBall (qGenocchiGenKernel q x)
      (FormalMultilinearSeries.ofScalars ℂ
        fun n ↦ (qGenocchiPoly q n).eval x / (n.factorial : ℂ))
      0 (ENNReal.ofReal r) := by
  let c : ℕ → ℂ := fun n ↦ (qGenocchiPoly q n).eval x / (n.factorial : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : ENNReal.ofReal r ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_
    have hr'_lt : (r' : ℝ) < r := by
      simpa only [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hrpos] using hr'
    have hr'_norm : ‖(r' : ℂ)‖ < r := by
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r'.coe_nonneg] using hr'_lt
    have hnorm :=
      (summable_norm_eval_qGenocchiPoly_div_factorial_of_ball q x hr hr'_norm).tendsto_atTop_zero
    refine p.le_radius_of_tendsto (l := 0) (hnorm.congr fun n ↦ ?_)
    dsimp only [p, c]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg r'.coe_nonneg, Complex.norm_natCast, norm_div,
      Complex.norm_natCast]; ring
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hrpos, fun {y} hy ↦ ?_⟩
  have hy_lt : ‖y‖ < r := by
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff hrpos] at hy
  rw [zero_add]
  refine (hasSum_eval_qGenocchiPoly_div_factorial_of_ball q x hr hy_lt).congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; ring

private noncomputable def qGenocchiKernelDerivSeries (q x : ℂ) :
    ℕ → FormalMultilinearSeries ℂ ℂ ℂ
  | 0 => FormalMultilinearSeries.ofScalars ℂ
      fun n ↦ (qGenocchiPoly q n).eval x / (n.factorial : ℂ)
  | k + 1 => (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).compFormalMultilinearSeries
      (qGenocchiKernelDerivSeries q x k).derivSeries

private lemma coeff_qGenocchiKernelDerivSeries (q x : ℂ) (k m : ℕ) :
    (qGenocchiKernelDerivSeries q x k).coeff m =
      (qGenocchiPoly q (m + k)).eval x / (m.factorial : ℂ) := by
  induction k generalizing m with
  | zero => rw [qGenocchiKernelDerivSeries, FormalMultilinearSeries.coeff_ofScalars, add_zero]
  | succ k ih =>
    rw [qGenocchiKernelDerivSeries]
    change (qGenocchiKernelDerivSeries q x k).derivSeries.coeff m 1 = _
    rw [FormalMultilinearSeries.derivSeries_coeff_one, ih (m + 1), nsmul_eq_mul,
      Nat.factorial_succ, Nat.cast_mul, show m + 1 + k = m + (k + 1) by omega]
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [hm1]

private lemma hasFPowerSeriesOnBall_iteratedDeriv_qGenocchiGenKernel (q x : ℂ) {r : ℝ}
    (hrpos : 0 < r) (hr : ∀ w ∈ Metric.ball (0 : ℂ) r, q * Complex.exp w + 1 ≠ 0) (k : ℕ) :
    HasFPowerSeriesOnBall (iteratedDeriv k (qGenocchiGenKernel q x))
      (qGenocchiKernelDerivSeries q x k) 0 (ENNReal.ofReal r) := by
  induction k with
  | zero =>
    rw [iteratedDeriv_zero, qGenocchiKernelDerivSeries]
    exact qGenocchiGenKernel_hasFPowerSeriesOnBall q x hrpos hr
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).comp_hasFPowerSeriesOnBall ih.fderiv

/-- Agreement of the $k$-th derivatives of the generating kernel and its exponential generating
series on any open ball around `0` avoiding zeros of $q e^w + 1$. -/
theorem eq_116_iteratedDeriv_qGenocchiGenKernel (q x : ℂ) {r : ℝ}
    (hr : ∀ w ∈ Metric.ball (0 : ℂ) r, q * Complex.exp w + 1 ≠ 0) {t : ℂ} (ht : ‖t‖ < r)
    (k : ℕ) :
    iteratedDeriv k (qGenocchiGenKernel q x) t =
      iteratedDeriv k
        (fun w : ℂ ↦ ∑' n : ℕ, (qGenocchiPoly q n).eval x * w ^ n / (n.factorial : ℂ)) t := by
  have hball : Metric.ball (0 : ℂ) r ∈ 𝓝 t :=
    Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  have hev : qGenocchiGenKernel q x =ᶠ[𝓝 t]
      fun w : ℂ ↦ ∑' n : ℕ, (qGenocchiPoly q n).eval x * w ^ n / (n.factorial : ℂ) :=
    Filter.eventually_of_mem hball fun w hw ↦ eq_115_qGenocchiGenKernel_eq_tsum q x hr
      (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  exact hev.iteratedDeriv_eq k

/-- Agreement of the $k$-th derivatives of the generating kernel and its exponential generating
series on `‖t‖ < frobeniusEulerGenRadius (-q⁻¹)` for $q \neq 0$ and $1 + q \neq 0$. -/
theorem eq_116_iteratedDeriv_qGenocchiGenKernel_of_norm_lt_radius {q : ℂ} (hq0 : q ≠ 0)
    (hq1 : 1 + q ≠ 0) (x : ℂ) {t : ℂ} (ht : ‖t‖ < frobeniusEulerGenRadius (-q⁻¹)) (k : ℕ) :
    iteratedDeriv k (qGenocchiGenKernel q x) t =
      iteratedDeriv k
        (fun w : ℂ ↦ ∑' n : ℕ, (qGenocchiPoly q n).eval x * w ^ n / (n.factorial : ℂ)) t :=
  eq_116_iteratedDeriv_qGenocchiGenKernel q x
    (fun _ hw ↦ mul_exp_add_one_ne_zero_of_lt_radius hq0 hq1
      (by simpa [Metric.mem_ball, dist_zero_right] using hw)) ht k

/-- Agreement of the $k$-th derivatives of the generating kernel and its exponential generating
series on `‖t‖ < Real.pi - ‖Complex.log q‖` for $q \neq 0$. -/
theorem eq_116_iteratedDeriv_qGenocchiGenKernel_of_norm_log_add_lt_pi {q : ℂ} (hq0 : q ≠ 0)
    (x : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi - ‖Complex.log q‖) (k : ℕ) :
    iteratedDeriv k (qGenocchiGenKernel q x) t =
      iteratedDeriv k
        (fun w : ℂ ↦ ∑' n : ℕ, (qGenocchiPoly q n).eval x * w ^ n / (n.factorial : ℂ)) t :=
  eq_116_iteratedDeriv_qGenocchiGenKernel q x
    (fun _ hw ↦ mul_exp_add_one_ne_zero_of_norm_lt_pi_sub_log hq0
      (by simpa [Metric.mem_ball, dist_zero_right] using hw)) ht k

/-- Shifted Taylor expansion of `iteratedDeriv k (qGenocchiGenKernel q x)` inside any open ball
around `0` avoiding zeros of $q e^w + 1$. -/
theorem hasSum_iteratedDeriv_qGenocchiGenKernel_of_ball (q x : ℂ) {r : ℝ}
    (hr : ∀ w ∈ Metric.ball (0 : ℂ) r, q * Complex.exp w + 1 ≠ 0) {t : ℂ} (ht : ‖t‖ < r)
    (k : ℕ) :
    HasSum (fun m : ℕ ↦ (qGenocchiPoly q (m + k)).eval x * t ^ m / (m.factorial : ℂ))
      (iteratedDeriv k (qGenocchiGenKernel q x) t) := by
  have hrpos : 0 < r := (norm_nonneg t).trans_lt ht
  have ht_eb : t ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r) := by
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hrpos]
  have hs := (hasFPowerSeriesOnBall_iteratedDeriv_qGenocchiGenKernel q x hrpos hr k).hasSum ht_eb
  rw [zero_add] at hs
  refine hs.congr_fun fun m ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, coeff_qGenocchiKernelDerivSeries,
    smul_eq_mul]; ring

private lemma iteratedDeriv_coeff_mul_pow_div_factorial (a : ℂ) (n k : ℕ) (t : ℂ) :
    iteratedDeriv k (fun w : ℂ ↦ a * w ^ n / (n.factorial : ℂ)) t =
      if k ≤ n then a * t ^ (n - k) / ((n - k).factorial : ℂ) else 0 := by
  rw [iteratedDeriv_div_const, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  split_ifs with hkn
  · have hmul : ((n - k).factorial : ℂ) * ((n.descFactorial k : ℕ) : ℂ) = (n.factorial : ℂ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial hkn
    have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfnk : ((n - k).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    field_simp [hfn, hfnk]; linear_combination (a * t ^ (n - k)) * hmul
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hkn)]; simp

/-- Term-by-term differentiation `HasSum` for the complex exponential generating series inside any
open ball around `0` avoiding zeros of $q e^w + 1$. -/
theorem hasSum_iteratedDeriv_term_qGenocchiGenKernel_of_ball (q x : ℂ) {r : ℝ}
    (hr : ∀ w ∈ Metric.ball (0 : ℂ) r, q * Complex.exp w + 1 ≠ 0) {t : ℂ} (ht : ‖t‖ < r)
    (k : ℕ) :
    HasSum (fun n : ℕ ↦ iteratedDeriv k
        (fun w : ℂ ↦ (qGenocchiPoly q n).eval x * w ^ n / (n.factorial : ℂ)) t)
      (iteratedDeriv k (qGenocchiGenKernel q x) t) := by
  refine (hasSum_nat_add_iff' k).mp ?_
  have hzero : (∑ n ∈ Finset.range k, iteratedDeriv k
      (fun w : ℂ ↦ (qGenocchiPoly q n).eval x * w ^ n / (n.factorial : ℂ)) t) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [iteratedDeriv_coeff_mul_pow_div_factorial,
        ite_eq_right (Nat.not_le_of_gt (Finset.mem_range.mp hn))]
  rw [hzero, sub_zero]
  refine (hasSum_iteratedDeriv_qGenocchiGenKernel_of_ball q x hr ht k).congr_fun fun m ↦ ?_
  rw [iteratedDeriv_coeff_mul_pow_div_factorial, ite_eq_left (Nat.le_add_left k m),
    Nat.add_sub_cancel]

/-- Term-by-term differentiation equality for the complex exponential generating series inside any
open ball around `0` avoiding zeros of $q e^w + 1$. -/
theorem eq_116_iteratedDeriv_tsum_eq_tsum_iteratedDeriv (q x : ℂ) {r : ℝ}
    (hr : ∀ w ∈ Metric.ball (0 : ℂ) r, q * Complex.exp w + 1 ≠ 0) {t : ℂ} (ht : ‖t‖ < r)
    (k : ℕ) :
    iteratedDeriv k
        (fun w : ℂ ↦ ∑' n : ℕ, (qGenocchiPoly q n).eval x * w ^ n / (n.factorial : ℂ)) t =
      ∑' n : ℕ,
        iteratedDeriv k (fun w : ℂ ↦ (qGenocchiPoly q n).eval x * w ^ n / (n.factorial : ℂ)) t :=
  (eq_116_iteratedDeriv_qGenocchiGenKernel q x hr ht k).symm.trans
    (hasSum_iteratedDeriv_term_qGenocchiGenKernel_of_ball q x hr ht k).tsum_eq.symm

end GeneratingAndIteratedDeriv

/-! ### 2. Derivative limit formula at the origin -/

section LimitAtZero

/-- Limit evaluation of the $k$-th derivative of `qGenocchiGenKernel q x` as $t \to 0$ whenever
$1 + q \neq 0$. -/
theorem eq_117_tendsto_iteratedDeriv_qGenocchiGenKernel {q : ℂ} (hq1 : 1 + q ≠ 0) (x : ℂ)
    (k : ℕ) :
    Tendsto (iteratedDeriv k (qGenocchiGenKernel q x)) (𝓝 0) (𝓝 ((qGenocchiPoly q k).eval x)) := by
  have hcont : ContinuousAt (iteratedDeriv k (qGenocchiGenKernel q x)) 0 := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℂ (Fin k) ℂ).symm.continuous.continuousAt.comp
      ((analyticAt_qGenocchiGenKernel hq1 x).contDiffAt.continuousAt_iteratedFDeriv le_top)
  rw [← iteratedDeriv_qGenocchiGenKernel_zero hq1 x k]; exact hcont.tendsto

/-- Limit evaluation of the $k$-th derivative of the exponential generating series as $t \to 0$
on any positive-radius open ball around `0` avoiding zeros of $q e^w + 1$. -/
theorem eq_117_tendsto_iteratedDeriv_tsum (q x : ℂ) {r : ℝ} (hrpos : 0 < r)
    (hr : ∀ w ∈ Metric.ball (0 : ℂ) r, q * Complex.exp w + 1 ≠ 0) (k : ℕ) :
    Tendsto (iteratedDeriv k
        fun w : ℂ ↦ ∑' n : ℕ, (qGenocchiPoly q n).eval x * w ^ n / (n.factorial : ℂ))
      (𝓝 0) (𝓝 ((qGenocchiPoly q k).eval x)) := by
  have hq1 : 1 + q ≠ 0 := by
    have h0 := hr 0 (Metric.mem_ball_self hrpos); simpa [add_comm] using h0
  refine (eq_117_tendsto_iteratedDeriv_qGenocchiGenKernel hq1 x k).congr' ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrpos] with t ht
  exact eq_116_iteratedDeriv_qGenocchiGenKernel q x hr
    (by simpa [Metric.mem_ball, dist_zero_right] using ht) k

/-- Specialization of the origin derivative limit at $x = 0$ for $q$-Genocchi numbers. -/
theorem eq_117_tendsto_iteratedDeriv_qGenocchiNumber {q : ℂ} (hq1 : 1 + q ≠ 0) (k : ℕ) :
    Tendsto (iteratedDeriv k (qGenocchiGenKernel q 0)) (𝓝 0) (𝓝 (qGenocchiNumber q k)) := by
  simpa only [eval_zero_qGenocchiPoly] using eq_117_tendsto_iteratedDeriv_qGenocchiGenKernel hq1 0 k

/-- Specialization of the origin derivative limit at $q = 1$ for classical Genocchi polynomials. -/
theorem eq_117_tendsto_iteratedDeriv_genocchi (x : ℂ) (k : ℕ) :
    Tendsto (iteratedDeriv k (qGenocchiGenKernel 1 x)) (𝓝 0)
      (𝓝 (Polynomial.aeval x (Polynomial.genocchi k))) := by
  simpa only [eval_qGenocchiPoly_one_left] using
    eq_117_tendsto_iteratedDeriv_qGenocchiGenKernel (q := (1 : ℂ)) (by norm_num) x k

end LimitAtZero

/-! ### 3. Cauchy circle integral formula -/

section CauchyCircleIntegral

/-- Cauchy circle-integral representation of $G_{n,q}(x)$ on any positively oriented circle
$C(0, r)$ whose closed disc avoids zeros of $q e^w + 1$. -/
theorem circleIntegral_qGenocchiGenKernel (q x : ℂ) {r : ℝ} (hrpos : 0 < r)
    (hr : ∀ w ∈ Metric.closedBall (0 : ℂ) r, q * Complex.exp w + 1 ≠ 0) (n : ℕ) :
    ((n.factorial : ℂ) / (2 * Real.pi * Complex.I)) *
        (∮ t in C(0, r), qGenocchiGenKernel q x t / t ^ (n + 1)) =
      (qGenocchiPoly q n).eval x := by
  have hq1 : 1 + q ≠ 0 := by
    have h0 := hr 0 (Metric.mem_closedBall_self hrpos.le); simpa [add_comm] using h0
  have hcif :=
    (differentiableOn_qGenocchiGenKernel q x hr).circleIntegral_one_div_sub_center_pow_smul hrpos n
  simp only [sub_zero, one_div, smul_eq_mul, ← div_eq_inv_mul] at hcif
  rw [hcif, iteratedDeriv_qGenocchiGenKernel_zero hq1 x n]
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [h2piI, hfac]

/-- Cauchy circle-integral representation on `0 < r < frobeniusEulerGenRadius (-q⁻¹)` for
$q \neq 0$ and $1 + q \neq 0$. -/
theorem circleIntegral_qGenocchiGenKernel_of_lt_radius {q : ℂ} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0)
    (x : ℂ) {r : ℝ} (hrpos : 0 < r) (hr : r < frobeniusEulerGenRadius (-q⁻¹)) (n : ℕ) :
    ((n.factorial : ℂ) / (2 * Real.pi * Complex.I)) *
        (∮ t in C(0, r), qGenocchiGenKernel q x t / t ^ (n + 1)) =
      (qGenocchiPoly q n).eval x :=
  circleIntegral_qGenocchiGenKernel q x hrpos
    (fun _ hw ↦ mul_exp_add_one_ne_zero_of_lt_radius hq0 hq1
      ((by simpa [Metric.mem_closedBall, dist_zero_right] using hw : _ ≤ r).trans_lt hr)) n

/-- Cauchy circle-integral representation on `0 < r < Real.pi - ‖Complex.log q‖` for $q \neq 0$. -/
theorem circleIntegral_qGenocchiGenKernel_of_lt_pi_sub_norm_log {q : ℂ} (hq0 : q ≠ 0) (x : ℂ)
    {r : ℝ} (hrpos : 0 < r) (hr : r < Real.pi - ‖Complex.log q‖) (n : ℕ) :
    ((n.factorial : ℂ) / (2 * Real.pi * Complex.I)) *
        (∮ t in C(0, r), qGenocchiGenKernel q x t / t ^ (n + 1)) =
      (qGenocchiPoly q n).eval x :=
  circleIntegral_qGenocchiGenKernel q x hrpos
    (fun _ hw ↦ mul_exp_add_one_ne_zero_of_norm_lt_pi_sub_log hq0
      ((by simpa [Metric.mem_closedBall, dist_zero_right] using hw : _ ≤ r).trans_lt hr)) n

/-- Classical Cauchy circle-integral representation at $q = 1$ for $0 < r < \pi$. -/
theorem circleIntegral_genocchi (x : ℂ) {r : ℝ} (hrpos : 0 < r) (hr : r < Real.pi) (n : ℕ) :
    ((n.factorial : ℂ) / (2 * Real.pi * Complex.I)) *
        (∮ t in C(0, r), qGenocchiGenKernel 1 x t / t ^ (n + 1)) =
      Polynomial.aeval x (Polynomial.genocchi n) := by
  simpa only [eval_qGenocchiPoly_one_left] using
    circleIntegral_qGenocchiGenKernel_of_lt_pi_sub_norm_log (q := (1 : ℂ)) one_ne_zero x hrpos
      (by simpa using hr) n

/-- Cauchy circle-integral representation of $q$-Genocchi numbers ($x = 0$). -/
theorem circleIntegral_qGenocchiNumber (q : ℂ) {r : ℝ} (hrpos : 0 < r)
    (hr : ∀ w ∈ Metric.closedBall (0 : ℂ) r, q * Complex.exp w + 1 ≠ 0) (n : ℕ) :
    ((n.factorial : ℂ) / (2 * Real.pi * Complex.I)) *
        (∮ t in C(0, r), qGenocchiGenKernel q 0 t / t ^ (n + 1)) =
      qGenocchiNumber q n := by
  simpa only [eval_zero_qGenocchiPoly] using circleIntegral_qGenocchiGenKernel q 0 hrpos hr n

end CauchyCircleIntegral

/-! ### 4. Hankel keyhole contour decomposition and convergence -/

/-- Integrand $\mathcal{F}_q(x, t) / t^{n+1}$ appearing in the contour integral representation of
$G_{n, q}(x)$. -/
noncomputable def hankelRayIntegrand (q x : ℂ) (n : ℕ) (t : ℂ) : ℂ :=
  qGenocchiGenKernel q x t / t ^ (n + 1)

/-- Definitional formula for `hankelRayIntegrand`. -/
theorem hankelRayIntegrand_def (q x : ℂ) (n : ℕ) (t : ℂ) :
    hankelRayIntegrand q x n t = qGenocchiGenKernel q x t / t ^ (n + 1) := rfl

/-- Line integral of `hankelRayIntegrand q x n` along the $\varepsilon$-separated Hankel keyhole
contour at circle radius $r$, traversing the lower ray $(-\infty - i\varepsilon, -\sqrt{r^2 -
\varepsilon^2} - i\varepsilon]$, the positively oriented arc of $C(0, r)$ from $-\pi +
\arcsin(\varepsilon / r)$ to $\pi - \arcsin(\varepsilon / r)$, and the upper ray
$[-\sqrt{r^2 - \varepsilon^2} + i\varepsilon, -\infty + i\varepsilon)$. -/
noncomputable def hankelLoopIntegral (q x : ℂ) (n : ℕ) (r ε : ℝ) : ℂ :=
  (∫ u in Ioi (Real.sqrt (r ^ 2 - ε ^ 2)), hankelRayIntegrand q x n (-u - ε * Complex.I)) +
    (∫ θ in (-Real.pi + Real.arcsin (ε / r))..(Real.pi - Real.arcsin (ε / r)),
      deriv (circleMap 0 r) θ * hankelRayIntegrand q x n (circleMap 0 r θ)) -
    (∫ u in Ioi (Real.sqrt (r ^ 2 - ε ^ 2)), hankelRayIntegrand q x n (-u + ε * Complex.I))

/-- Definitional formula for `hankelLoopIntegral`. -/
theorem hankelLoopIntegral_def (q x : ℂ) (n : ℕ) (r ε : ℝ) :
    hankelLoopIntegral q x n r ε =
      (∫ u in Ioi (Real.sqrt (r ^ 2 - ε ^ 2)), hankelRayIntegrand q x n (-u - ε * Complex.I)) +
        (∫ θ in (-Real.pi + Real.arcsin (ε / r))..(Real.pi - Real.arcsin (ε / r)),
          deriv (circleMap 0 r) θ * hankelRayIntegrand q x n (circleMap 0 r θ)) -
        (∫ u in Ioi (Real.sqrt (r ^ 2 - ε ^ 2)),
          hankelRayIntegrand q x n (-u + ε * Complex.I)) := rfl

/-- Finite truncation of `hankelLoopIntegral` at real cutoff `-R`. -/
noncomputable def hankelTruncatedLoopIntegral (q x : ℂ) (n : ℕ) (r ε R : ℝ) : ℂ :=
  (∫ u in Real.sqrt (r ^ 2 - ε ^ 2)..R, hankelRayIntegrand q x n (-u - ε * Complex.I)) +
    (∫ θ in (-Real.pi + Real.arcsin (ε / r))..(Real.pi - Real.arcsin (ε / r)),
      deriv (circleMap 0 r) θ * hankelRayIntegrand q x n (circleMap 0 r θ)) -
    (∫ u in Real.sqrt (r ^ 2 - ε ^ 2)..R, hankelRayIntegrand q x n (-u + ε * Complex.I))

/-- Definitional formula for `hankelTruncatedLoopIntegral`. -/
theorem hankelTruncatedLoopIntegral_def (q x : ℂ) (n : ℕ) (r ε R : ℝ) :
    hankelTruncatedLoopIntegral q x n r ε R =
      (∫ u in Real.sqrt (r ^ 2 - ε ^ 2)..R, hankelRayIntegrand q x n (-u - ε * Complex.I)) +
        (∫ θ in (-Real.pi + Real.arcsin (ε / r))..(Real.pi - Real.arcsin (ε / r)),
          deriv (circleMap 0 r) θ * hankelRayIntegrand q x n (circleMap 0 r θ)) -
        (∫ u in Real.sqrt (r ^ 2 - ε ^ 2)..R,
          hankelRayIntegrand q x n (-u + ε * Complex.I)) := rfl

/-- Closed finite truncation of `hankelLoopIntegral` at `-R`, adding the downward vertical segment
from `-R + ε * I` to `-R - ε * I`. -/
noncomputable def hankelClosedTruncatedLoopIntegral (q x : ℂ) (n : ℕ) (r ε R : ℝ) : ℂ :=
  hankelTruncatedLoopIntegral q x n r ε R -
    Complex.I * ∫ y in (-ε)..ε, hankelRayIntegrand q x n (-R + y * Complex.I)

/-- Definitional formula for `hankelClosedTruncatedLoopIntegral`. -/
theorem hankelClosedTruncatedLoopIntegral_def (q x : ℂ) (n : ℕ) (r ε R : ℝ) :
    hankelClosedTruncatedLoopIntegral q x n r ε R =
      hankelTruncatedLoopIntegral q x n r ε R -
        Complex.I * ∫ y in (-ε)..ε, hankelRayIntegrand q x n (-R + y * Complex.I) := rfl

/-- Endpoint matching of the positive circular arc of `hankelLoopIntegral` with the lower incoming
and upper outgoing horizontal rays for $0 \le \varepsilon \le r$. -/
theorem hankel_contour_endpoints {r ε : ℝ} (hrpos : 0 < r) (hε0 : 0 ≤ ε) (hεr : ε ≤ r) :
    circleMap 0 r (-Real.pi + Real.arcsin (ε / r)) =
        -(Real.sqrt (r ^ 2 - ε ^ 2) : ℂ) - ε * Complex.I ∧
      circleMap 0 r (Real.pi - Real.arcsin (ε / r)) =
        -(Real.sqrt (r ^ 2 - ε ^ 2) : ℂ) + ε * Complex.I := by
  set α : ℝ := Real.arcsin (ε / r)
  have hsin : Real.sin α = ε / r :=
    Real.sin_arcsin (by linarith [div_nonneg hε0 hrpos.le]) ((div_le_one hrpos).mpr hεr)
  have hcos : r * Real.cos α = Real.sqrt (r ^ 2 - ε ^ 2) := by
    calc r * Real.cos α = Real.sqrt (r ^ 2) * Real.sqrt (1 - (ε / r) ^ 2) := by
          rw [Real.sqrt_sq hrpos.le, Real.cos_arcsin]
      _ = Real.sqrt (r ^ 2 * (1 - (ε / r) ^ 2)) := (Real.sqrt_mul (sq_nonneg r) _).symm
      _ = Real.sqrt (r ^ 2 - ε ^ 2) := by congr 1; field_simp [hrpos.ne']
  have hsin_mul : r * Real.sin α = ε := by rw [hsin]; field_simp [hrpos.ne']
  have hcirc (c s : ℝ) : (r : ℂ) * ((c : ℂ) + (s : ℂ) * Complex.I) =
      ((r * c : ℝ) : ℂ) + ((r * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [circleMap, zero_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show -Real.pi + α = -(Real.pi - α) by ring, Real.cos_neg, Real.cos_pi_sub, Real.sin_neg,
      Real.sin_pi_sub, hcirc, mul_neg, mul_neg]
    simp [hcos, hsin_mul, sub_eq_add_neg]
  · rw [circleMap, zero_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_sub, Real.sin_pi_sub, hcirc, mul_neg]
    simp [hcos, hsin_mul]

/-- Uniform positive lower bound on `‖q * Complex.exp (-u + y * I) + 1‖` over `u ≥ 0` and small
`|y| ≤ ε₀` whenever `q * Complex.exp (-u) + 1 ≠ 0` on `[0, ∞)`. -/
theorem exists_pos_norm_q_mul_exp_add_one_ge_of_nonneg (q : ℂ)
    (hneg : ∀ u : ℝ, 0 ≤ u → q * Complex.exp (-u) + 1 ≠ 0) :
    ∃ ε₀ > 0, ∃ c₀ > 0, ∀ u : ℝ, 0 ≤ u → ∀ y : ℝ, |y| ≤ ε₀ →
      c₀ ≤ ‖q * Complex.exp (-(u : ℂ) + (y : ℂ) * Complex.I) + 1‖ := by
  let M : ℝ := if q = 0 then 0 else max 0 (Real.log (2 * ‖q‖))
  have hM0 : 0 ≤ M := by dsimp only [M]; split_ifs <;> [exact le_rfl; exact le_max_left _ _]
  have htail : ∀ u : ℝ, M ≤ u → ∀ y : ℝ,
      (1 / 2 : ℝ) ≤ ‖q * Complex.exp (-(u : ℂ) + (y : ℂ) * Complex.I) + 1‖ := fun u hu y ↦ by
    have hnorm_qexp : ‖q * Complex.exp (-(u : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_exp, show (-(u : ℂ) + (y : ℂ) * Complex.I).re = -u by simp]
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
        have hexp : Real.exp (-u) ≤ (2 * ‖q‖)⁻¹ := by
          rw [← Real.exp_log (by positivity : 0 < 2 * ‖q‖), ← Real.exp_neg]
          refine Real.exp_le_exp.mpr (by
            have : Real.log (2 * ‖q‖) ≤ M := by
              dsimp only [M]; rw [ite_eq_right hq0]; exact le_max_right _ _
            linarith)
        calc ‖q‖ * Real.exp (-u) ≤ ‖q‖ * (2 * ‖q‖)⁻¹ := by gcongr
          _ = 1 / 2 := by field_simp [hqpos.ne']
    linarith [show (1 : ℝ) ≤ ‖q * Complex.exp (-(u : ℂ) + (y : ℂ) * Complex.I) + 1‖ +
      ‖q * Complex.exp (-(u : ℂ) + (y : ℂ) * Complex.I)‖ by
      simpa using norm_sub_le (q * Complex.exp (-(u : ℂ) + (y : ℂ) * Complex.I) + 1)
        (q * Complex.exp (-(u : ℂ) + (y : ℂ) * Complex.I))]
  let g : ℝ → ℝ := fun u ↦ ‖q * Complex.exp (-(u : ℂ)) + 1‖
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hM0⟩
    ((by dsimp only [g]; fun_prop : Continuous g).continuousOn)
  have hm_pos : 0 < g u₀ := norm_pos_iff.mpr (hneg u₀ hu₀.1)
  let hdiff : ℝ → ℝ := fun y ↦ ‖q‖ * ‖Complex.exp ((y : ℂ) * Complex.I) - 1‖
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    ((by dsimp only [hdiff]; fun_prop : Continuous hdiff).continuousAt (x := 0))
    (g u₀ / 2) (half_pos hm_pos)
  refine ⟨δ / 2, half_pos hδ_pos, min (1 / 2) (g u₀ / 2),
    lt_min (by norm_num) (half_pos hm_pos), fun u hu y hy ↦ ?_⟩
  rcases le_or_gt M u with hMu | huM
  · exact (min_le_left _ _).trans (htail u hMu y)
  · have hyδ : hdiff y < g u₀ / 2 := by
      have hdy := hδ (by simpa [Real.dist_eq] using hy.trans_lt (half_lt_self hδ_pos) :
        dist y 0 < δ)
      rwa [Real.dist_eq, (by simp [hdiff] : hdiff 0 = 0), sub_zero,
        abs_of_nonneg (by dsimp only [hdiff]; positivity)] at hdy
    have hpert : ‖(q * Complex.exp (-(u : ℂ) + (y : ℂ) * Complex.I) + 1) -
        (q * Complex.exp (-(u : ℂ)) + 1)‖ ≤ hdiff y := by
      rw [show (q * Complex.exp (-(u : ℂ) + (y : ℂ) * Complex.I) + 1) -
            (q * Complex.exp (-(u : ℂ)) + 1) =
          q * Complex.exp (-(u : ℂ)) * (Complex.exp ((y : ℂ) * Complex.I) - 1) by
        rw [Complex.exp_add]; ring, norm_mul, norm_mul, Complex.norm_exp, Complex.neg_re,
        Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg q) (Real.exp_le_one_iff.mpr (by linarith)))
        (norm_nonneg _)
    have htri : g u ≤ ‖q * Complex.exp (-(u : ℂ) + (y : ℂ) * Complex.I) + 1‖ +
        ‖(q * Complex.exp (-(u : ℂ) + (y : ℂ) * Complex.I) + 1) -
          (q * Complex.exp (-(u : ℂ)) + 1)‖ := by
      have hna := norm_add_le (q * Complex.exp (-(u : ℂ) + (y : ℂ) * Complex.I) + 1)
        ((q * Complex.exp (-(u : ℂ)) + 1) - (q * Complex.exp (-(u : ℂ) + (y : ℂ) * Complex.I) + 1))
      rw [add_sub_cancel, norm_sub_rev] at hna; exact hna
    have hgu : g u₀ ≤ g u := hmin ⟨hu, huM.le⟩
    exact (min_le_right _ _).trans (by linarith)

private lemma norm_hankelRayIntegrand_le {q x : ℂ} {n : ℕ} {a c₀ ε₀ u y : ℝ}
    (ha : 0 < a) (hc₀ : 0 < c₀) (hau : a ≤ u) (hy : |y| ≤ ε₀)
    (hden : c₀ ≤ ‖q * Complex.exp (-(u : ℂ) + (y : ℂ) * Complex.I) + 1‖) :
    ‖hankelRayIntegrand q x n (-(u : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      ((2 / c₀) * Real.exp (|x.im| * ε₀) / a ^ n) * Real.exp (-x.re * u) := by
  let t : ℂ := -(u : ℂ) + (y : ℂ) * Complex.I
  have htnorm_ge : a ≤ ‖t‖ :=
    hau.trans (by simpa [t, abs_of_nonneg (ha.le.trans hau)] using Complex.abs_re_le_norm t)
  have htnz : ‖t‖ ≠ 0 := (ha.trans_le htnorm_ge).ne'
  have hnorm_ker : ‖hankelRayIntegrand q x n t‖ =
      2 / ‖q * Complex.exp t + 1‖ * ‖Complex.exp (x * t)‖ / ‖t‖ ^ n := by
    rw [hankelRayIntegrand_def, qGenocchiGenKernel_def, norm_div, norm_mul, norm_div, norm_mul,
      norm_pow, pow_succ, show (‖(2 : ℂ)‖ : ℝ) = 2 by norm_num]; field_simp [htnz]
  have hexp_bd : ‖Complex.exp (x * t)‖ ≤ Real.exp (|x.im| * ε₀) * Real.exp (-x.re * u) := by
    rw [Complex.norm_exp, show (x * t).re = -x.re * u - x.im * y by rw [Complex.mul_re]; simp [t],
      sub_eq_add_neg, add_comm, Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    calc -(x.im * y) ≤ |-(x.im * y)| := le_abs_self _
      _ = |x.im| * |y| := by rw [abs_neg, abs_mul]
      _ ≤ |x.im| * ε₀ := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  rw [hnorm_ker]
  have h1 : 2 / ‖q * Complex.exp t + 1‖ ≤ 2 / c₀ := div_le_div_of_nonneg_left (by norm_num) hc₀ hden
  have h2 := mul_le_mul h1 hexp_bd (norm_nonneg _) (by positivity)
  exact (div_le_div₀ (by positivity) h2 (pow_pos ha n)
    (pow_le_pow_left₀ ha.le htnorm_ge n)).trans_eq (by ring)

private lemma continuousAt_hankelRayIntegrand {q x : ℂ} {n : ℕ} {t : ℂ}
    (ht0 : t ≠ 0) (hq0 : q * Complex.exp t + 1 ≠ 0) :
    ContinuousAt (hankelRayIntegrand q x n) t := by
  have hdf : DifferentiableAt ℂ (fun w : ℂ ↦ qGenocchiGenKernel q x w / w ^ (n + 1)) t :=
    (differentiableAt_qGenocchiGenKernel q x hq0).div (differentiableAt_id.pow (n + 1))
      (pow_ne_zero _ ht0)
  simpa only [funext (hankelRayIntegrand_def q x n)] using hdf.continuousAt

private lemma continuousOn_hankelRayIntegrand_ray {q x : ℂ} {n : ℕ} {a c₀ y : ℝ}
    (ha : 0 < a) (hc₀ : 0 < c₀)
    (hden : ∀ u : ℝ, a ≤ u → c₀ ≤ ‖q * Complex.exp (-(u : ℂ) + (y : ℂ) * Complex.I) + 1‖) :
    ContinuousOn (fun u : ℝ ↦ hankelRayIntegrand q x n (-(u : ℂ) + (y : ℂ) * Complex.I))
      (Ici a) := fun u hu ↦ by
  have ht0 : -(u : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
    have hre := congr_arg Complex.re h0; simp at hre; linarith [ha.trans_le hu]
  have hpath : Continuous (fun w : ℝ ↦ -(w : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
  exact (ContinuousAt.comp (g := hankelRayIntegrand q x n)
    (f := fun w : ℝ ↦ -(w : ℂ) + (y : ℂ) * Complex.I)
    (continuousAt_hankelRayIntegrand ht0 (norm_pos_iff.mp (hc₀.trans_le (hden u hu))))
    hpath.continuousAt).continuousWithinAt

private lemma integrableOn_hankelRayIntegrand_ray_Ioi {q x : ℂ} (hx : 0 < x.re) (n : ℕ)
    {a b c₀ ε₀ y : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc₀ : 0 < c₀) (hy : |y| ≤ ε₀)
    (hden : ∀ u : ℝ, a ≤ u → ∀ v : ℝ, |v| ≤ ε₀ →
      c₀ ≤ ‖q * Complex.exp (-(u : ℂ) + (v : ℂ) * Complex.I) + 1‖) :
    IntegrableOn (fun u : ℝ ↦ hankelRayIntegrand q x n (-(u : ℂ) + (y : ℂ) * Complex.I))
      (Ioi b) := by
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ hankelRayIntegrand q x n (-(u : ℂ) + (y : ℂ) * Complex.I))
      (volume.restrict (Ioi b)) :=
    ((continuousOn_hankelRayIntegrand_ray ha hc₀ fun u hu ↦ hden u hu y hy).mono
      (fun _ hu ↦ hab.trans (le_of_lt hu))).aestronglyMeasurable measurableSet_Ioi
  have hbound_int : Integrable (fun u : ℝ ↦ ((2 / c₀) * Real.exp (|x.im| * ε₀) / a ^ n) *
      Real.exp (-x.re * u)) (volume.restrict (Ioi b)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) b).const_mul _
  refine hbound_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact norm_hankelRayIntegrand_le ha hc₀ (hab.trans (le_of_lt hu)) hy
    (hden u (hab.trans (le_of_lt hu)) y hy)

/-- Integrability of the negative-real-axis Hankel integrand `u ↦ F_q(x, -u) / (-u)^(n+1)` on
`Ioi r` whenever `0 < x.re`, `0 < r`, and `q * exp(-u) + 1 ≠ 0` for all `u ≥ 0`. -/
theorem integrableOn_hankelRayIntegrand_Ioi {q x : ℂ} (hx : 0 < x.re)
    (hneg : ∀ u : ℝ, 0 ≤ u → q * Complex.exp (-u) + 1 ≠ 0) {r : ℝ} (hrpos : 0 < r) (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ hankelRayIntegrand q x n (-u)) (Ioi r) := by
  obtain ⟨ε₀, hε₀, c₀, hc₀, hden⟩ := exists_pos_norm_q_mul_exp_add_one_ge_of_nonneg q hneg
  simpa using integrableOn_hankelRayIntegrand_ray_Ioi hx n hrpos le_rfl hc₀
    (abs_zero.le.trans hε₀.le) (fun u hu v hv ↦ hden u (hrpos.le.trans hu) v hv)

private lemma sqrt_sq_sub_sq_ge_half {r ε : ℝ} (hrpos : 0 < r) (hε0 : 0 ≤ ε) (hε : ε ≤ r / 2) :
    r / 2 ≤ Real.sqrt (r ^ 2 - ε ^ 2) := by
  rw [← Real.sqrt_sq (half_pos hrpos).le]; exact Real.sqrt_le_sqrt (by nlinarith)

private lemma sqrt_sq_sub_sq_le {r ε : ℝ} (hrpos : 0 < r) : Real.sqrt (r ^ 2 - ε ^ 2) ≤ r :=
  (Real.sqrt_le_sqrt (sub_le_self (r ^ 2) (sq_nonneg ε))).trans_eq (Real.sqrt_sq hrpos.le)

/-- For sufficiently small `ε > 0`, the truncated Hankel keyhole integral converges to
`hankelLoopIntegral q x n r ε` as the left cutoff `R → ∞`. -/
theorem tendsto_hankelTruncatedLoopIntegral {q x : ℂ} (hx : 0 < x.re)
    (hneg : ∀ u : ℝ, 0 ≤ u → q * Complex.exp (-u) + 1 ≠ 0) {r : ℝ} (hrpos : 0 < r) (n : ℕ) :
    ∃ ε₁ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₁ →
      Tendsto (hankelTruncatedLoopIntegral q x n r ε) atTop
        (𝓝 (hankelLoopIntegral q x n r ε)) := by
  obtain ⟨ε₀, hε₀, c₀, hc₀, hden⟩ := exists_pos_norm_q_mul_exp_add_one_ge_of_nonneg q hneg
  refine ⟨min ε₀ (r / 2), lt_min hε₀ (half_pos hrpos), fun {ε} hεpos hεle ↦ ?_⟩
  have hε0 : ε ≤ ε₀ := hεle.trans (min_le_left _ _)
  have hx₀ := sqrt_sq_sub_sq_ge_half hrpos hεpos.le (hεle.trans (min_le_right _ _))
  have hint_s : ∀ s : ℝ, |s| ≤ 1 → IntegrableOn
      (fun u : ℝ ↦ hankelRayIntegrand q x n (-u + (s * ε : ℝ) * Complex.I))
      (Ioi (Real.sqrt (r ^ 2 - ε ^ 2))) := fun s hs ↦
    integrableOn_hankelRayIntegrand_ray_Ioi hx n (half_pos hrpos) hx₀ hc₀
      (by rw [abs_mul, abs_of_pos hεpos]; exact (mul_le_of_le_one_left hεpos.le hs).trans hε0)
      (fun u hu v hv ↦ hden u ((half_pos hrpos).le.trans hu) v hv)
  exact ((intervalIntegral_tendsto_integral_Ioi _
      (by simpa [sub_eq_add_neg, neg_mul] using hint_s (-1) (by norm_num)) tendsto_id).add
    tendsto_const_nhds).sub (intervalIntegral_tendsto_integral_Ioi _
      (by simpa using hint_s 1 (by norm_num)) tendsto_id)

/-- For sufficiently small `ε > 0`, the closed truncated Hankel keyhole integral (including the
vertical segment at `-R`) converges to `hankelLoopIntegral q x n r ε` as `R → ∞`. -/
theorem tendsto_hankelClosedTruncatedLoopIntegral {q x : ℂ} (hx : 0 < x.re)
    (hneg : ∀ u : ℝ, 0 ≤ u → q * Complex.exp (-u) + 1 ≠ 0) {r : ℝ} (hrpos : 0 < r) (n : ℕ) :
    ∃ ε₁ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₁ →
      Tendsto (hankelClosedTruncatedLoopIntegral q x n r ε) atTop
        (𝓝 (hankelLoopIntegral q x n r ε)) := by
  obtain ⟨ε₀, hε₀, c₀, hc₀, hden⟩ := exists_pos_norm_q_mul_exp_add_one_ge_of_nonneg q hneg
  obtain ⟨ε₂, hε₂, htrunc⟩ := tendsto_hankelTruncatedLoopIntegral hx hneg hrpos n
  refine ⟨min ε₀ ε₂, lt_min hε₀ hε₂, fun {ε} hεpos hεle ↦ ?_⟩
  have hε0 : ε ≤ ε₀ := hεle.trans (min_le_left _ _)
  set C : ℝ := (2 / c₀) * Real.exp (|x.im| * ε₀) / r ^ n
  have hvert : Tendsto (fun R : ℝ ↦
      Complex.I * ∫ y in (-ε)..ε, hankelRayIntegrand q x n (-R + y * Complex.I)) atTop (𝓝 0) := by
    have hexp_t : Tendsto (fun R : ℝ ↦ C * (2 * ε) * Real.exp (-x.re * R)) atTop (𝓝 0) := by
      have ht := (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
        (neg_lt_zero.mpr hx) tendsto_id)).const_mul (C * (2 * ε))
      rw [mul_zero] at ht; exact ht.congr fun R ↦ by dsimp only [Function.comp_def, id_eq]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_t
    filter_upwards [eventually_ge_atTop r] with R hR
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbd : ∀ y ∈ Set.uIoc (-ε) ε,
        ‖hankelRayIntegrand q x n (-(R : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          C * Real.exp (-x.re * R) := fun y hy ↦ by
      have hy' := Set.uIoc_subset_uIcc hy; rw [uIcc_of_le (by linarith)] at hy'
      have hy_abs : |y| ≤ ε₀ := (abs_le.mpr ⟨hy'.1, hy'.2⟩).trans hε0
      exact norm_hankelRayIntegrand_le hrpos hc₀ hR hy_abs (hden R (hrpos.le.trans hR) y hy_abs)
    calc ‖∫ y in (-ε)..ε, hankelRayIntegrand q x n (-R + y * Complex.I)‖ ≤
          C * Real.exp (-x.re * R) * |ε - -ε| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = C * (2 * ε) * Real.exp (-x.re * R) := by
        rw [sub_neg_eq_add, ← two_mul, abs_of_pos (mul_pos zero_lt_two hεpos)]; ring
  simpa only [funext (hankelClosedTruncatedLoopIntegral_def q x n r ε), sub_zero] using
    (htrunc hεpos (hεle.trans (min_le_right _ _))).sub hvert

/-- As the slit separation `ε → 0⁺`, `hankelLoopIntegral q x n r ε` converges to the Cauchy circle
integral `∮ t in C(0, r), hankelRayIntegrand q x n t`. -/
theorem tendsto_hankelLoopIntegral_circleIntegral {q x : ℂ} (hx : 0 < x.re)
    (hneg : ∀ u : ℝ, 0 ≤ u → q * Complex.exp (-u) + 1 ≠ 0) {r : ℝ} (hrpos : 0 < r)
    (hr : ∀ w ∈ Metric.closedBall (0 : ℂ) r, q * Complex.exp w + 1 ≠ 0) (n : ℕ) :
    Tendsto (hankelLoopIntegral q x n r) (𝓝[>] 0)
      (𝓝 (∮ t in C(0, r), hankelRayIntegrand q x n t)) := by
  obtain ⟨ε₀, hε₀, c₀, hc₀, hden⟩ := exists_pos_norm_q_mul_exp_add_one_ge_of_nonneg q hneg
  let ε₁ : ℝ := min ε₀ (r / 2)
  have hev_mem : Ioo (0 : ℝ) ε₁ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (lt_min hε₀ (half_pos hrpos))
  let x₀ : ℝ → ℝ := fun ε ↦ Real.sqrt (r ^ 2 - ε ^ 2)
  have hx₀_ge : ∀ ε ∈ Ioo (0 : ℝ) ε₁, r / 2 ≤ x₀ ε := fun ε hε ↦
    sqrt_sq_sub_sq_ge_half hrpos hε.1.le (hε.2.le.trans (min_le_right _ _))
  have hx₀_tend : Tendsto x₀ (𝓝[>] (0 : ℝ)) (𝓝 r) :=
    (by simp [x₀, Real.sqrt_sq hrpos.le] : x₀ 0 = r) ▸
      ((by fun_prop : Continuous x₀).tendsto 0).mono_left nhdsWithin_le_nhds
  let F : ℝ → ℝ → ℝ → ℂ := fun s ε u ↦
    (Ioi (x₀ ε)).indicator (fun w ↦ hankelRayIntegrand q x n (-(w : ℂ) + (s * ε : ℂ) * Complex.I))
      u
  let Llim : ℂ := ∫ u in Ioi (r / 2), (Ioi r).indicator (fun w ↦ hankelRayIntegrand q x n (-w)) u
  have habs_bd : ∀ s ε, |s| ≤ 1 → ε ∈ Ioo (0 : ℝ) ε₁ → |s * ε| ≤ ε₀ := fun s ε hs hε ↦ by
    rw [abs_mul, abs_of_pos hε.1]
    exact (mul_le_of_le_one_left hε.1.le hs).trans (hε.2.le.trans (min_le_left _ _))
  have hF_tend : ∀ s : ℝ, |s| ≤ 1 → Tendsto (fun ε ↦ ∫ u in Ioi (r / 2), F s ε u)
      (𝓝[>] (0 : ℝ)) (𝓝 Llim) := fun s hs ↦ by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ ((2 / c₀) * Real.exp (|x.im| * ε₀) / (r / 2) ^ n) * Real.exp (-x.re * u))
      ?_ ?_ ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) (r / 2)).const_mul _) ?_
    · filter_upwards [hev_mem] with ε hε
      have hcont := continuousOn_hankelRayIntegrand_ray (q := q) (x := x) (n := n)
        (half_pos hrpos) hc₀ fun u hu ↦
          hden u ((half_pos hrpos).le.trans hu) (s * ε) (habs_bd s ε hs hε)
      have hmeas : AEStronglyMeasurable
          (fun w : ℝ ↦ hankelRayIntegrand q x n (-(w : ℂ) + ((s * ε : ℝ) : ℂ) * Complex.I))
          (volume.restrict (Ioi (r / 2))) :=
        (hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      exact (by simpa [F] using hmeas.indicator measurableSet_Ioi)
    · filter_upwards [hev_mem] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      dsimp only [F]; by_cases hux : u ∈ Ioi (x₀ ε)
      · rw [indicator_of_mem hux]
        simpa using norm_hankelRayIntegrand_le (half_pos hrpos) hc₀ (le_of_lt hu)
          (habs_bd s ε hs hε)
          (hden u ((half_pos hrpos).le.trans (le_of_lt hu)) (s * ε) (habs_bd s ε hs hε))
      · rw [indicator_of_notMem hux, norm_zero]; positivity
    · have hne : ∀ᵐ u ∂volume.restrict (Ioi (r / 2)), u ∈ Ioi (r / 2) ∧ u ≠ r :=
        (ae_restrict_mem measurableSet_Ioi).and
          (ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton r)))
      filter_upwards [hne] with u ⟨_, hur⟩
      rcases lt_or_gt_of_ne hur with hur_lt | hr_lt
      · rw [indicator_of_notMem (by simpa using hur_lt.le)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hx₀_tend (Ioi_mem_nhds hur_lt)] with ε hεu
        dsimp only [F]; rw [indicator_of_notMem (by simpa using hεu.le)]
      · rw [indicator_of_mem (hr_lt : u ∈ Ioi r)]
        have hu_pos : 0 < u := hrpos.trans hr_lt
        have hk := continuousAt_hankelRayIntegrand (q := q) (x := x) (n := n)
          (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hu_pos.ne')) (hneg u hu_pos.le)
        have hlim : Tendsto (fun ε : ℝ ↦
            hankelRayIntegrand q x n (-(u : ℂ) + ((s * ε : ℝ) : ℂ) * Complex.I))
            (𝓝[>] (0 : ℝ)) (𝓝 (hankelRayIntegrand q x n (-(u : ℂ)))) := by
          simpa only [Function.comp_def, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] using
            ((ContinuousAt.comp_of_eq (g := hankelRayIntegrand q x n)
              (f := fun ε : ℝ ↦ -(u : ℂ) + ((s * ε : ℝ) : ℂ) * Complex.I) hk
              ((by fun_prop : Continuous fun ε : ℝ ↦ -(u : ℂ) +
                ((s * ε : ℝ) : ℂ) * Complex.I).continuousAt (x := 0)) (by simp)).tendsto.mono_left
                (nhdsWithin_le_nhds (s := Ioi 0)))
        exact hlim.congr' (Eventually.of_forall fun ε ↦ by
          dsimp only [F]
          rw [indicator_of_mem ((sqrt_sq_sub_sq_le hrpos).trans_lt hr_lt : u ∈ Ioi (x₀ ε))]
          congr 2; push_cast; rfl)
  have hLU_tend : Tendsto (fun ε : ℝ ↦
      (∫ u in Ioi (x₀ ε), hankelRayIntegrand q x n (-u - ε * Complex.I)) -
        ∫ u in Ioi (x₀ ε), hankelRayIntegrand q x n (-u + ε * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hdiff := (hF_tend (-1) (by norm_num)).sub (hF_tend 1 (by norm_num))
    rw [sub_self] at hdiff
    refine hdiff.congr' (Filter.eventually_of_mem hev_mem fun ε hε ↦ ?_)
    have hsub : Ioi (x₀ ε) ⊆ Ioi (r / 2) := Ioi_subset_Ioi (hx₀_ge ε hε)
    have hs (s : ℝ) : ∫ u in Ioi (r / 2), F s ε u =
        ∫ u in Ioi (x₀ ε), hankelRayIntegrand q x n (-u + (s : ℂ) * ε * Complex.I) := by
      dsimp only [F]; rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr hsub]
    rw [hs (-1), hs 1]; simp [sub_eq_add_neg]
  let φ : ℝ → ℂ := fun θ ↦ deriv (circleMap 0 r) θ * hankelRayIntegrand q x n (circleMap 0 r θ)
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]; intro θ
    exact (by simp_rw [deriv_circleMap]; fun_prop : Continuous fun t : ℝ ↦
      deriv (circleMap 0 r) t).continuousAt.mul
      ((continuousAt_hankelRayIntegrand (circleMap_ne_center hrpos.ne')
        (hr _ (circleMap_mem_closedBall 0 hrpos.le θ))).comp
          (continuous_circleMap 0 r).continuousAt)
  let Φ : ℝ → ℂ := fun θ ↦ ∫ t in (0 : ℝ)..θ, φ t
  have hΦ_cont : Continuous Φ :=
    intervalIntegral.continuous_primitive (fun a b ↦ hφ_cont.intervalIntegrable a b) 0
  have hα_tend : Tendsto (fun ε : ℝ ↦ Real.arcsin (ε / r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ Real.arcsin (ε / r)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hA_tend : Tendsto (fun ε : ℝ ↦
      ∫ θ in (-Real.pi + Real.arcsin (ε / r))..(Real.pi - Real.arcsin (ε / r)), φ θ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∮ t in C(0, r), hankelRayIntegrand q x n t)) := by
    have h1 : Tendsto (fun ε : ℝ ↦
        Φ (Real.pi - Real.arcsin (ε / r)) - Φ (-Real.pi + Real.arcsin (ε / r)))
        (𝓝[>] (0 : ℝ)) (𝓝 (Φ (Real.pi - 0) - Φ (-Real.pi + 0))) :=
      (hΦ_cont.continuousAt.tendsto.comp ((tendsto_const_nhds (x := Real.pi)).sub hα_tend)).sub
        (hΦ_cont.continuousAt.tendsto.comp ((tendsto_const_nhds (x := -Real.pi)).add hα_tend))
    rw [sub_zero, add_zero] at h1
    have hsub (a b : ℝ) : ∫ θ in a..b, φ θ = Φ b - Φ a :=
      (intervalIntegral.integral_interval_sub_left (hφ_cont.intervalIntegrable 0 b)
        (hφ_cont.intervalIntegrable 0 a)).symm
    have hper : Function.Periodic φ (2 * Real.pi) := fun θ ↦ by
      dsimp only [φ]; rw [deriv_circleMap, deriv_circleMap, periodic_circleMap 0 r θ]
    have hp := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hp
    rw [← hsub (-Real.pi) Real.pi, show ∫ θ in (-Real.pi)..Real.pi, φ θ =
        ∮ t in C(0, r), hankelRayIntegrand q x n t from by
      simpa [φ, circleIntegral, smul_eq_mul] using hp] at h1
    simpa only [← hsub] using h1
  exact (by simpa only [zero_add] using hLU_tend.add hA_tend : Tendsto (fun ε : ℝ ↦
      ((∫ u in Ioi (x₀ ε), hankelRayIntegrand q x n (-u - ε * Complex.I)) -
        ∫ u in Ioi (x₀ ε), hankelRayIntegrand q x n (-u + ε * Complex.I)) +
      ∫ θ in (-Real.pi + Real.arcsin (ε / r))..(Real.pi - Real.arcsin (ε / r)), φ θ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∮ t in C(0, r), hankelRayIntegrand q x n t))).congr fun ε ↦ by
    dsimp only [hankelLoopIntegral, φ]; ring

/-- Hankel keyhole contour integral representation of $G_{n,q}(x)$ as $\varepsilon \to 0^+$
under $\mathrm{Re}(x) > 0$, negative-real-axis pole avoidance, and pole-free
$\overline{B}(0, r)$. -/
theorem eq_theorem_9_hankelLoopIntegral {q x : ℂ} (hx : 0 < x.re)
    (hneg : ∀ u : ℝ, 0 ≤ u → q * Complex.exp (-u) + 1 ≠ 0) {r : ℝ} (hrpos : 0 < r)
    (hr : ∀ w ∈ Metric.closedBall (0 : ℂ) r, q * Complex.exp w + 1 ≠ 0) (n : ℕ) :
    Tendsto (fun ε : ℝ ↦ ((n.factorial : ℂ) / (2 * Real.pi * Complex.I)) *
        hankelLoopIntegral q x n r ε) (𝓝[>] 0) (𝓝 ((qGenocchiPoly q n).eval x)) := by
  have ht := (tendsto_hankelLoopIntegral_circleIntegral hx hneg hrpos hr n).const_mul
    ((n.factorial : ℂ) / (2 * Real.pi * Complex.I))
  simpa only [hankelRayIntegrand_def, circleIntegral_qGenocchiGenKernel q x hrpos hr n] using ht

/-- Every nonnegative real parameter $q \ge 0$ avoids zeros of $q e^{-u} + 1$ along
$(-\infty, 0]$. -/
theorem real_nonneg_mul_exp_neg_add_one_ne_zero {q : ℝ} (hq : 0 ≤ q) (u : ℝ) :
    (q : ℂ) * Complex.exp (-u) + 1 ≠ 0 := fun h0 ↦ by
  have hre := congr_arg Complex.re h0
  rw [Complex.add_re, Complex.one_re, Complex.zero_re, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  nlinarith [Real.exp_pos (-u)]

/-- Classical Hankel keyhole contour integral representation at $q = 1$ for $\mathrm{Re}(x) > 0$
and $0 < r < \pi$. -/
theorem eq_theorem_9_hankelLoopIntegral_genocchi {x : ℂ} (hx : 0 < x.re) {r : ℝ} (hrpos : 0 < r)
    (hr : r < Real.pi) (n : ℕ) :
    Tendsto (fun ε : ℝ ↦ ((n.factorial : ℂ) / (2 * Real.pi * Complex.I)) *
        hankelLoopIntegral 1 x n r ε) (𝓝[>] 0)
      (𝓝 (Polynomial.aeval x (Polynomial.genocchi n))) := by
  have hr_ball : ∀ w ∈ Metric.closedBall (0 : ℂ) r, (1 : ℂ) * Complex.exp w + 1 ≠ 0 :=
    fun _ hw ↦ mul_exp_add_one_ne_zero_of_norm_lt_pi_sub_log one_ne_zero
      (by simpa [Metric.mem_closedBall, dist_zero_right] using
        ((by simpa [Metric.mem_closedBall, dist_zero_right] using hw : _ ≤ r).trans_lt hr))
  have hneg : ∀ u : ℝ, 0 ≤ u → (1 : ℂ) * Complex.exp (-u) + 1 ≠ 0 := fun u _ ↦ by
    simpa using real_nonneg_mul_exp_neg_add_one_ne_zero (zero_le_one' ℝ) u
  simpa only [eval_qGenocchiPoly_one_left] using
    eq_theorem_9_hankelLoopIntegral hx hneg hrpos hr_ball n

/-- Divergence of the negative-real-axis Hankel integrand at $q = 1$, $x = 0$, $n = 0$. -/
theorem not_integrableOn_hankelRayIntegrand_one_zero_zero (r : ℝ) :
    ¬ IntegrableOn (fun u : ℝ ↦ hankelRayIntegrand 1 0 0 (-u)) (Ioi r) := fun hint ↦ by
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (max r 0)) := by
    refine (hint.mono_set (Ioi_subset_Ioi (le_max_left r 0))).norm.mono'
        aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_c : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((le_max_right r 0).trans_lt hu).ne'
    have heq : hankelRayIntegrand 1 0 0 (-u) = 2 / (Complex.exp (-u) + 1) := by
      rw [hankelRayIntegrand_def, qGenocchiGenKernel_def]
      simp only [zero_add, pow_one, one_mul, zero_mul, Complex.exp_zero, mul_one]; field_simp [hu_c]
    rw [heq, norm_one, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num,
      show Complex.exp (-(u : ℂ)) + 1 = ((Real.exp (-u) + 1 : ℝ) : ℂ) by push_cast; simp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < Real.exp (-u) + 1),
      one_le_div (by positivity : 0 < Real.exp (-u) + 1)]
    linarith [Real.exp_le_one_iff.mpr (by linarith [(le_max_right r 0).trans_lt hu] : -u ≤ 0)]
  simp at hconst

/-! ### 5. Concrete non-vacuity witnesses -/

/-- Concrete witness for the origin derivative limit, Cauchy circle integral, and Hankel loop
limit at $q = 1$, $x = 1$, $r = 1$, $n = 2$. -/
theorem complex_circle_integral_witness :
    Tendsto (iteratedDeriv 2 (qGenocchiGenKernel 1 1)) (𝓝 0) (𝓝 1) ∧
      ((2 : ℕ).factorial : ℂ) / (2 * Real.pi * Complex.I) *
        (∮ t in C(0, 1), qGenocchiGenKernel 1 1 t / t ^ 3) = 1 ∧
      Tendsto (fun ε : ℝ ↦ ((2 : ℕ).factorial : ℂ) / (2 * Real.pi * Complex.I) *
          hankelLoopIntegral 1 1 2 1 ε) (𝓝[>] 0) (𝓝 1) := by
  have hg2 : Polynomial.aeval (1 : ℂ) (Polynomial.genocchi 2) = 1 := by
    rw [← eval_qGenocchiPoly_one_left, qGenocchiPoly_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  exact ⟨by simpa only [hg2] using eq_117_tendsto_iteratedDeriv_genocchi 1 2,
    by simpa only [hg2] using circleIntegral_genocchi 1 zero_lt_one hpi 2,
    by simpa only [hg2] using eq_theorem_9_hankelLoopIntegral_genocchi
        (by norm_num : 0 < (1 : ℂ).re) zero_lt_one hpi 2⟩

end Papers.arxiv_1210_0847

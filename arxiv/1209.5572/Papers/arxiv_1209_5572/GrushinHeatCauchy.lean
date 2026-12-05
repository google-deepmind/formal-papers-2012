module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmedou Yahya ould Mohameden, Mohamed Vall
   Ould Moustapha, "An intertwining operator for the harmonic oscillator and the Dirac operator
   with application to the heat and wave kernels", arXiv:1209.5572 (v1),
   https://arxiv.org/abs/1209.5572. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5572.GrushinHeat

import Papers.arxiv_1209_5572.Intertwining
import Papers.arxiv_1209_5572.OscillatorHeat
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Grushin Heat Cauchy Problem Solution (Corollary 4.5)

This module completes Corollary 4.5 (`main.tex:235-239`) of
Mohameden and Moustapha (`arXiv:1209.5572v1`) by defining the Grushin heat semigroup solution
`grushinHeatSol u₀ t p = ∫ q : ℝ × ℝ, grushinHeatKernelReal t p.1 p.2 q.1 q.2 * u₀ q` and
proving that it solves `IsHeatGrushinSol u₀ (grushinHeatSol u₀)` for every compactly supported
`C²` (in particular `C₀^∞`) initial datum `u₀ : ℝ × ℝ → ℝ`, under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:1209.5572v1`):
  - Corollary 4.5 (`main.tex:235-239`): `grushinHeatSol`, `corollary_4_5_heat_sol`,
    `corollary_4_5_heat_sol_tauCeti`, `corollary_4_5_heat_nonvacuous`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

namespace Papers.arxiv_1209_5572

/-! ### 1. Grushin Heat Semigroup Solution and Mehler `L¹` Bound -/

/-- The Grushin heat semigroup candidate solution from Corollary 4.5:
`grushinHeatSol u₀ t p = ∫ q : ℝ × ℝ, K̃(t, p.1, p.2, q.1, q.2) * u₀(q) dq`. -/
def grushinHeatSol (u₀ : ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ q : ℝ × ℝ, grushinHeatKernelReal t p.1 p.2 q.1 q.2 * u₀ q

/-- Defining equation for `grushinHeatSol`. -/
theorem grushinHeatSol_def (u₀ : ℝ × ℝ → ℝ) :
    grushinHeatSol u₀ = fun (t : ℝ) (p : ℝ × ℝ) ↦
      ∫ q : ℝ × ℝ, grushinHeatKernelReal t p.1 p.2 q.1 q.2 * u₀ q := by
  rfl

/-- Evaluation lemma for `grushinHeatSol`. -/
@[simp]
theorem grushinHeatSol_apply (u₀ : ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    grushinHeatSol u₀ t p = ∫ q : ℝ × ℝ, grushinHeatKernelReal t p.1 p.2 q.1 q.2 * u₀ q := by
  rfl

private lemma sinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -u < u)]

private lemma one_le_cosh (u : ℝ) : 1 ≤ Real.cosh u := by
  nlinarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_pos u]

private lemma mehlerHeatKernel_eq_gaussian {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x x' : ℝ) :
    mehlerHeatKernel a t x x' =
      (Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * a * t)) *
        Real.exp (-(a * Real.sinh (2 * a * t) / (2 * Real.cosh (2 * a * t))) * x ^ 2)) *
      Real.exp (-(a * Real.cosh (2 * a * t) / (2 * Real.sinh (2 * a * t))) *
        (x' - x / Real.cosh (2 * a * t)) ^ 2) := by
  rw [mehlerHeatKernel_def]
  set S := Real.sinh (2 * a * t); set C := Real.cosh (2 * a * t)
  have hS : 0 < S := sinh_pos_of_pos (by positivity)
  have hC : 0 < C := Real.cosh_pos _
  have hCS : C ^ 2 = S ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq (2 * a * t)]
  have hexp : -(a / 2) * (x ^ 2 + x' ^ 2) * (C / S) + a * x * x' / S =
      -(a * S / (2 * C)) * x ^ 2 + -(a * C / (2 * S)) * (x' - x / C) ^ 2 := by
    field_simp [hS.ne', hC.ne']; ring_nf; rw [hCS]; ring
  rw [hexp, Real.exp_add]; ring

/-- Spatial integrability of Mehler's heat kernel `x' ↦ K_a(t, x, x')` for `a > 0`, `t > 0`. -/
theorem integrable_mehlerHeatKernel {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    Integrable (fun x' : ℝ ↦ mehlerHeatKernel a t x x') volume := by
  have hS : 0 < Real.sinh (2 * a * t) := sinh_pos_of_pos (by positivity)
  have hC : 0 < Real.cosh (2 * a * t) := Real.cosh_pos _
  simp_rw [mehlerHeatKernel_eq_gaussian ha ht x]
  exact ((integrable_exp_neg_mul_sq (by positivity)).comp_sub_right
    (x / Real.cosh (2 * a * t))).const_mul _

/-- `L¹` contraction bound `∫ x', K_a(t, x, x') dx' ≤ 1` for Mehler's heat kernel (`a > 0`,
`t > 0`). -/
theorem integral_mehlerHeatKernel_le_one {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    (∫ x' : ℝ, mehlerHeatKernel a t x x') ≤ 1 := by
  set S := Real.sinh (2 * a * t); set C := Real.cosh (2 * a * t)
  have hS : 0 < S := sinh_pos_of_pos (by positivity)
  have hC : 1 ≤ C := one_le_cosh _; have hC_pos : 0 < C := by linarith
  let b := a * C / (2 * S)
  simp_rw [mehlerHeatKernel_eq_gaussian ha ht x]
  rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-b * u ^ 2))
    (x / C), integral_gaussian, mul_right_comm]
  have hpref : Real.sqrt (a / (2 * Real.pi)) / Real.sqrt S * Real.sqrt (Real.pi / b) =
      (Real.sqrt C)⁻¹ := by
    rw [← Real.sqrt_div (by positivity), ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
    congr 1; dsimp only [b]; field_simp [ha.ne', Real.pi_pos.ne', hS.ne', hC_pos.ne']
  rw [hpref]
  have h1 : (Real.sqrt C)⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr (Real.one_le_sqrt.mpr hC))
  have h2 : Real.exp (-(a * S / (2 * C)) * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg x))
  exact (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)

/-! ### 2. Parametric Differentiation of `grushinHeatSol` and Grushin Heat PDE (`t > 0`) -/

private lemma mul_cosh_le_one_add_mul_sinh (u : ℝ) : u * Real.cosh u ≤ (1 + u) * Real.sinh u := by
  have hmul : 0 ≤ Real.exp (-u) * (Real.exp (2 * u) - (2 * u + 1)) :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.add_one_le_exp (2 * u)))
  have hid : 2 * ((1 + u) * Real.sinh u - u * Real.cosh u) =
      Real.exp (-u) * (Real.exp (2 * u) - (2 * u + 1)) := by
    rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, show Real.exp (2 * u) =
      Real.exp u * Real.exp u by rw [← Real.exp_add]; congr 1; ring]
    field_simp [(Real.exp_pos u).ne']; ring
  linarith

private lemma abs_coth_mul_le {a s t : ℝ} (ha : a ≠ 0) (ht : 0 < t) (hs : t / 2 ≤ s) :
    0 ≤ |a| * Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s) ∧
      |a| * Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s) ≤ (t⁻¹ + 1) * (1 + |a|) := by
  have ha_pos := abs_pos.mpr ha; have hs_pos : 0 < s := by linarith
  have hS : 0 < Real.sinh (2 * |a| * s) := sinh_pos_of_pos (by positivity)
  refine ⟨div_nonneg (mul_nonneg ha_pos.le (Real.cosh_pos _).le) hS.le, ?_⟩
  have h1 : |a| * Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s) ≤ (2 * s)⁻¹ + |a| := by
    rw [div_le_iff₀ hS]
    exact le_of_mul_le_mul_left ((by ring : (2 * s) * (|a| * Real.cosh (2 * |a| * s)) =
        (2 * |a| * s) * Real.cosh (2 * |a| * s)) ▸ (mul_cosh_le_one_add_mul_sinh _).trans_eq
      (by field_simp [show (2 * s : ℝ) ≠ 0 by positivity])) (by positivity : 0 < 2 * s)
  have h2 : (2 * s)⁻¹ ≤ t⁻¹ := (inv_le_inv₀ (by positivity) ht).mpr (by linarith)
  nlinarith [abs_nonneg a, inv_pos.mpr ht]

private lemma abs_div_sinh_le {a s t : ℝ} (ha : a ≠ 0) (ht : 0 < t) (hs : t / 2 ≤ s) :
    |a| / Real.sinh (2 * |a| * s) ≤ t⁻¹ := by
  have ha_pos := abs_pos.mpr ha; have hs_pos : 0 < s := by linarith
  have h1 := div_le_div_of_nonneg_left ha_pos.le (by positivity : 0 < 2 * |a| * s)
    (Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ 2 * |a| * s))
  rw [show |a| / (2 * |a| * s) = (2 * s)⁻¹ by field_simp [ha_pos.ne']] at h1
  exact h1.trans ((inv_le_inv₀ (by positivity) ht).mpr (by linarith))

private lemma integrable_one_add_abs_pow_mul_exp {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun a : ℝ ↦ (1 + |a|) ^ k * Real.exp (-c * |a|)) volume := by
  let d := c / 2; have hd : 0 < d := by positivity
  have hexp : Integrable (fun a : ℝ ↦ Real.exp (-d * |a|)) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨(integrableOn_exp_mul_Iic hd 0).congr_fun
        (fun a ha ↦ by rw [abs_of_nonpos ha, mul_neg, neg_mul, neg_neg]) measurableSet_Iic,
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).congr_fun
        (fun a ha ↦ by rw [abs_of_pos ha]) measurableSet_Ioi⟩
  refine (hexp.const_mul ((Nat.factorial k : ℝ) / d ^ k * Real.exp d)).mono'
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : (1 + |a|) ^ k ≤ ((Nat.factorial k : ℝ) / d ^ k) * Real.exp (d * (1 + |a|)) := by
    have hm := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
      (Real.pow_div_factorial_le_exp (x := d * (1 + |a|)) (by positivity) k)
    rw [mul_pow] at hm; rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hd k)]; linarith
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq (by
    rw [mul_assoc, show Real.exp (d * (1 + |a|)) * Real.exp (-c * |a|) = Real.exp d *
      Real.exp (-d * |a|) by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [d]; ring]; ring)

private lemma grushin_integral_abs_le {c : ℝ} (hc : 0 < c) (k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    {g : ℝ → ℝ} (hb : ∀ a : ℝ, |g a| ≤ C * (1 + |a|) ^ k * Real.exp (-c * |a|)) :
    |(2 * Real.pi)⁻¹ * ∫ a : ℝ, g a| ≤
      (2 * Real.pi)⁻¹ * (C * ∫ a : ℝ, (1 + |a|) ^ k * Real.exp (-c * |a|)) := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hg : Integrable g volume
  · refine abs_integral_le_integral_abs.trans ?_; rw [← integral_const_mul]
    exact integral_mono hg.abs ((integrable_one_add_abs_pow_mul_exp hc k).const_mul C) fun a ↦ by
      simpa only [mul_assoc] using hb a
  · rw [integral_undef hg, abs_zero]; exact mul_nonneg hC (integral_nonneg fun _ ↦ by positivity)

private lemma grushin_cos_integral_le {c : ℝ} (hc : 0 < c) (k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    {θ : ℝ} {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hb : ∀ a ≠ 0, |f a| ≤ C * (1 + |a|) ^ k * Real.exp (-c * |a|)) :
    |(2 * Real.pi)⁻¹ * ∫ a : ℝ, Real.cos (θ * a) * f a| ≤
      (2 * Real.pi)⁻¹ * (C * ∫ a : ℝ, (1 + |a|) ^ k * Real.exp (-c * |a|)) :=
  grushin_integral_abs_le hc k C hC fun a ↦ by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans ?_
    rw [one_mul]
    by_cases ha : a = 0
    · subst ha; rw [hf0, abs_zero]; positivity
    · exact hb a ha

private lemma abs_dx_factor_bound {a t x z x' R r : ℝ} (ha : a ≠ 0) (ht : 0 < t)
    (hR : 0 ≤ R) (hz : z ∈ Icc (x - r) (x + r)) (hx' : |x'| ≤ R) :
    |-|a| * (Real.cosh (2 * |a| * t) / Real.sinh (2 * |a| * t)) * z +
        |a| * x' / Real.sinh (2 * |a| * t)| ≤
      ((t⁻¹ + 1) * (|x| + r) + t⁻¹ * R) * (1 + |a|) := by
  have hz_abs : |z| ≤ |x| + r :=
    abs_le.mpr ⟨by linarith [hz.1, neg_le_abs x], by linarith [hz.2, le_abs_self x]⟩
  obtain ⟨hc0, hc1⟩ := abs_coth_mul_le ha ht (by linarith : t / 2 ≤ t)
  have hS : 0 < Real.sinh (2 * |a| * t) := sinh_pos_of_pos (mul_pos (by positivity) ht)
  have h1 : |-|a| * (Real.cosh (2 * |a| * t) / Real.sinh (2 * |a| * t)) * z| ≤
      ((t⁻¹ + 1) * (|x| + r)) * (1 + |a|) := by
    rw [show -|a| * (Real.cosh (2 * |a| * t) / Real.sinh (2 * |a| * t)) * z =
        -(|a| * Real.cosh (2 * |a| * t) / Real.sinh (2 * |a| * t)) * z by ring,
      abs_mul, abs_neg, abs_of_nonneg hc0]
    exact (mul_le_mul hc1 hz_abs (abs_nonneg z) (by positivity)).trans_eq (by ring)
  have h2 : |(|a| * x' / Real.sinh (2 * |a| * t))| ≤ (t⁻¹ * R) * (1 + |a|) := by
    rw [mul_div_right_comm, abs_mul, abs_of_nonneg (div_nonneg (abs_nonneg _) hS.le)]
    exact (mul_le_mul (abs_div_sinh_le ha ht (by linarith : t / 2 ≤ t)) hx' (abs_nonneg _)
      (by positivity)).trans (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg a]))
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma deriv_t_grushinKernel_bound {t : ℝ} (ht : 0 < t) (x : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, ∀ s ∈ Icc (t / 2) (3 * t / 2), ∀ y x' y' : ℝ, |x'| ≤ R →
      |((2 * Real.pi)⁻¹ * ∫ a : ℝ, Real.cos ((y - y') * a) *
        deriv (fun u ↦ mehlerHeatKernel |a| u x x') s)| ≤ M := by
  let C₀ := Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) + 2
  let C₁ := C₀ * (t⁻¹ + 1 + (x ^ 2 + R ^ 2) * t⁻¹ ^ 2 + 2 * t⁻¹ * (t⁻¹ + 1) * (|x| * R))
  refine ⟨_, fun s hs y x' y' hx' ↦ grushin_cos_integral_le (by positivity : 0 < t / 2) 2 C₁
    (by positivity)
    (by
      rw [abs_zero, show (fun u ↦ mehlerHeatKernel 0 u x x') = fun _ ↦ 0 from
        funext fun _ ↦ by simp [mehlerHeatKernel_def], deriv_const'])
    fun a ha ↦ ?_⟩
  have hs_pos : 0 < s := by linarith [hs.1]
  rw [(mehlerHeatKernel_hasDerivAt_t (abs_pos.mpr ha) hs_pos x x').deriv, abs_mul,
    abs_of_nonneg (mehlerHeatKernel_abs_nonneg a s x x')]
  obtain ⟨hc0, hc1⟩ := abs_coth_mul_le ha ht hs.1
  have hS : 0 < Real.sinh (2 * |a| * s) := sinh_pos_of_pos (mul_pos (by positivity) hs_pos)
  have h1 : |-|a| * Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s)| ≤ (t⁻¹ + 1) * (1 + |a|) := by
    rw [neg_mul, neg_div, abs_neg, abs_of_nonneg hc0]; exact hc1
  have h2 : |(|a| ^ 2 * (x ^ 2 + x' ^ 2) / Real.sinh (2 * |a| * s) ^ 2)| ≤
      (x ^ 2 + R ^ 2) * t⁻¹ ^ 2 * (1 + |a|) := by
    rw [abs_of_nonneg (by positivity), show |a| ^ 2 * (x ^ 2 + x' ^ 2) /
        Real.sinh (2 * |a| * s) ^ 2 = (x ^ 2 + x' ^ 2) * (|a| / Real.sinh (2 * |a| * s)) ^ 2
        by ring]
    exact (mul_le_mul (by nlinarith [sq_abs x', abs_nonneg x'] : x ^ 2 + x' ^ 2 ≤ x ^ 2 + R ^ 2)
      (pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hS.le) (abs_div_sinh_le ha ht hs.1) 2)
      (by positivity) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg a]))
  have h3 : |2 * |a| ^ 2 * x * x' * Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s) ^ 2| ≤
      2 * t⁻¹ * (t⁻¹ + 1) * (|x| * R) * (1 + |a|) := by
    rw [show 2 * |a| ^ 2 * x * x' * Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s) ^ 2 = 2 *
        (|a| / Real.sinh (2 * |a| * s)) * (|a| * Real.cosh (2 * |a| * s) /
        Real.sinh (2 * |a| * s)) * (x * x') by ring, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg zero_le_two, abs_of_nonneg (div_nonneg (abs_nonneg _) hS.le),
      abs_of_nonneg hc0]
    exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
      (abs_div_sinh_le ha ht hs.1) zero_le_two) hc1 (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left hx' (abs_nonneg x)) (by positivity) (by positivity)).trans_eq
      (by ring)
  have hbr : |-|a| * Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s) +
      |a| ^ 2 * (x ^ 2 + x' ^ 2) / Real.sinh (2 * |a| * s) ^ 2 -
      2 * |a| ^ 2 * x * x' * Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s) ^ 2| ≤
      (t⁻¹ + 1 + (x ^ 2 + R ^ 2) * t⁻¹ ^ 2 + 2 * t⁻¹ * (t⁻¹ + 1) * (|x| * R)) * (1 + |a|) :=
    ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_eq
      (by ring)
  exact (mul_le_mul (mehlerHeatKernel_abs_le_of_half_le ht hs.1 a x x') hbr
    (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [C₁, C₀]; ring)

private lemma deriv_x_grushinKernel_bound {t : ℝ} (ht : 0 < t) (x : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, ∀ z ∈ Icc (x - 2) (x + 2), ∀ y x' y' : ℝ, |x'| ≤ R →
      |((2 * Real.pi)⁻¹ * ∫ a : ℝ, Real.cos ((y - y') * a) *
        deriv (fun w ↦ mehlerHeatKernel |a| t w x') z)| ≤ M := by
  let C₀ := Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) + 2
  let C₁ := C₀ * ((t⁻¹ + 1) * (|x| + 2) + t⁻¹ * R)
  refine ⟨_, fun z hz y x' y' hx' ↦ grushin_cos_integral_le (by positivity : 0 < t / 2) 2 C₁
    (by positivity)
    (by
      rw [abs_zero, show (fun w ↦ mehlerHeatKernel 0 t w x') = fun _ ↦ 0 from
        funext fun _ ↦ by simp [mehlerHeatKernel_def], deriv_const'])
    fun a ha ↦ ?_⟩
  rw [(mehlerHeatKernel_hasDerivAt_x (abs_pos.mpr ha) ht z x').deriv, abs_mul,
    abs_of_nonneg (mehlerHeatKernel_abs_nonneg a t z x')]
  exact (mul_le_mul (mehlerHeatKernel_abs_le ht a z x') (abs_dx_factor_bound ha ht hR hz hx')
    (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [C₁, C₀]; ring)

private lemma deriv_deriv_x_grushinKernel_bound {t : ℝ} (ht : 0 < t) (x : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, ∀ z ∈ Icc (x - 1) (x + 1), ∀ y x' y' : ℝ, |x'| ≤ R →
      |((2 * Real.pi)⁻¹ * ∫ a : ℝ, Real.cos ((y - y') * a) *
        deriv (deriv fun w ↦ mehlerHeatKernel |a| t w x') z)| ≤ M := by
  let C₀ := Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) + 2
  let C₁ := C₀ * (((t⁻¹ + 1) * (|x| + 1) + t⁻¹ * R) ^ 2 + (t⁻¹ + 1))
  refine ⟨_, fun z hz y x' y' hx' ↦ grushin_cos_integral_le (by positivity : 0 < t / 2) 3 C₁
    (by positivity)
    (by
      rw [abs_zero, show (fun w ↦ mehlerHeatKernel 0 t w x') = fun _ ↦ 0 from
        funext fun _ ↦ by simp [mehlerHeatKernel_def]]
      simp only [deriv_const'])
    fun a ha ↦ ?_⟩
  rw [(mehlerHeatKernel_hasDerivAt_deriv_x (abs_pos.mpr ha) ht z x').deriv, abs_mul,
    abs_of_nonneg (mehlerHeatKernel_abs_nonneg a t z x')]
  obtain ⟨hc0, hc1⟩ := abs_coth_mul_le ha ht (by linarith : t / 2 ≤ t)
  have hsq : |(-|a| * (Real.cosh (2 * |a| * t) / Real.sinh (2 * |a| * t)) * z +
      |a| * x' / Real.sinh (2 * |a| * t)) ^ 2| ≤
      ((t⁻¹ + 1) * (|x| + 1) + t⁻¹ * R) ^ 2 * (1 + |a|) ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_dx_factor_bound ha ht hR hz hx') 2
  have hc2 : |(|a| * (Real.cosh (2 * |a| * t) / Real.sinh (2 * |a| * t)))| ≤
      (t⁻¹ + 1) * (1 + |a|) ^ 2 := by
    rw [← mul_div_assoc, abs_of_nonneg hc0]
    exact hc1.trans (mul_le_mul_of_nonneg_left
      (by nlinarith [abs_nonneg a] : 1 + |a| ≤ (1 + |a|) ^ 2) (by positivity))
  have hbr : |(-|a| * (Real.cosh (2 * |a| * t) / Real.sinh (2 * |a| * t)) * z +
        |a| * x' / Real.sinh (2 * |a| * t)) ^ 2 -
      |a| * (Real.cosh (2 * |a| * t) / Real.sinh (2 * |a| * t))| ≤
      (((t⁻¹ + 1) * (|x| + 1) + t⁻¹ * R) ^ 2 + (t⁻¹ + 1)) * (1 + |a|) ^ 2 :=
    (abs_sub _ _).trans ((add_le_add hsq hc2).trans_eq (by ring))
  exact (mul_le_mul (mehlerHeatKernel_abs_le ht a z x') hbr
    (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [C₁, C₀]; ring)

private lemma deriv_y_grushinKernel_bound {t : ℝ} (ht : 0 < t) :
    ∃ M : ℝ, ∀ x w x' y' : ℝ,
      |((2 * Real.pi)⁻¹ * ∫ a : ℝ, (-a * Real.sin ((w - y') * a)) *
        mehlerHeatKernel |a| t x x')| ≤ M := by
  let C₀ := Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) + 2
  refine ⟨_, fun x w x' y' ↦ grushin_integral_abs_le (by positivity : 0 < t / 2) 2 C₀
    (by positivity) fun a ↦ ?_⟩
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (mehlerHeatKernel_abs_nonneg a t x x')]
  have h1 : |a| * |Real.sin ((w - y') * a)| ≤ 1 + |a| :=
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (by linarith)
  exact (mul_le_mul h1 (mehlerHeatKernel_abs_le ht a x x') (mehlerHeatKernel_abs_nonneg _ _ _ _)
    (by positivity)).trans_eq (by dsimp only [C₀]; ring)

private lemma deriv_deriv_y_grushinKernel_bound {t : ℝ} (ht : 0 < t) :
    ∃ M : ℝ, ∀ x w x' y' : ℝ,
      |((2 * Real.pi)⁻¹ * ∫ a : ℝ, (-a ^ 2 * Real.cos ((w - y') * a)) *
        mehlerHeatKernel |a| t x x')| ≤ M := by
  let C₀ := Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) + 2
  refine ⟨_, fun x w x' y' ↦ grushin_integral_abs_le (by positivity : 0 < t / 2) 3 C₀
    (by positivity) fun a ↦ ?_⟩
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg a),
    abs_of_nonneg (mehlerHeatKernel_abs_nonneg a t x x')]
  have h1 : a ^ 2 * |Real.cos ((w - y') * a)| ≤ (1 + |a|) ^ 2 :=
    (mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)).trans
      (by rw [← sq_abs]; nlinarith [abs_nonneg a])
  exact (mul_le_mul h1 (mehlerHeatKernel_abs_le ht a x x') (mehlerHeatKernel_abs_nonneg _ _ _ _)
    (by positivity)).trans_eq (by dsimp only [C₀]; ring)

private lemma aestronglyMeasurable_deriv_of_aestronglyMeasurable
    {F : ℝ → ℝ × ℝ → ℝ} {F' : ℝ × ℝ → ℝ} {s₀ : ℝ}
    (hF : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) volume)
    (hdiff : ∀ q : ℝ × ℝ, HasDerivAt (fun s ↦ F s q) (F' q) s₀) :
    AEStronglyMeasurable F' volume := by
  have hF0 : AEStronglyMeasurable (F s₀) volume := hF.self_of_nhds
  have htend_inv : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ ((n + k : ℝ) + 1)⁻¹) atTop (𝓝 0) := fun k ↦
    (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat (k + 1))).congr fun n ↦ by
      dsimp only [Function.comp_def]; push_cast; ring_nf
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((by simpa using tendsto_const_nhds.add (htend_inv 0) :
      Tendsto (fun n : ℕ ↦ s₀ + ((n : ℝ) + 1)⁻¹) atTop (𝓝 s₀)).eventually hF)
  let G : ℕ → ℝ × ℝ → ℝ :=
    fun n q ↦ ((n + N : ℝ) + 1) * (F (s₀ + ((n + N : ℝ) + 1)⁻¹) q - F s₀ q)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ by
    simpa only [G, Pi.sub_apply, Nat.cast_add] using
      ((hN (n + N) (Nat.le_add_left N n)).sub hF0).const_mul ((n + N : ℝ) + 1))
    (Eventually.of_forall fun q ↦ ?_)
  have hinv : Tendsto (fun n : ℕ ↦ ((n + N : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend_inv N,
      Eventually.of_forall fun n ↦ show (0 : ℝ) < ((n + N : ℝ) + 1)⁻¹ by positivity⟩
  refine ((hdiff q).tendsto_slope_zero_right.comp hinv).congr fun n ↦ ?_
  dsimp only [Function.comp_def, slope_def_field, G]; rw [smul_eq_mul, inv_inv]

private lemma hasDerivAt_integral_param_bound
    {F F' : ℝ → ℝ × ℝ → ℝ} {s₀ r M₀ M₁ : ℝ} (hr : 0 < r)
    {u₀ : ℝ × ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_supp : HasCompactSupport u₀)
    (hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) volume)
    (hF_bound : ∀ q ∈ tsupport u₀, |F s₀ q| ≤ M₀)
    (hF'_bound : ∀ s ∈ Icc (s₀ - r) (s₀ + r), ∀ q ∈ tsupport u₀, |F' s q| ≤ M₁)
    (hdiff : ∀ s ∈ Icc (s₀ - r) (s₀ + r), ∀ q : ℝ × ℝ, HasDerivAt (fun z ↦ F z q) (F' s q) s) :
    HasDerivAt (fun z ↦ ∫ q : ℝ × ℝ, F z q * u₀ q) (∫ q : ℝ × ℝ, F' s₀ q * u₀ q) s₀ ∧
      Integrable (fun q : ℝ × ℝ ↦ F' s₀ q * u₀ q) volume := by
  let K := tsupport u₀; have hK_comp : IsCompact K := hu₀_supp.isCompact
  obtain ⟨Mu, hMu⟩ := hK_comp.exists_bound_of_continuousOn hu₀_cont.continuousOn
  let I := Icc (s₀ - r) (s₀ + r)
  have hI : I ∈ 𝓝 s₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hs₀ : s₀ ∈ I := ⟨by linarith, by linarith⟩
  have hpt : ∀ (G : ℝ × ℝ → ℝ) (M : ℝ), (∀ q ∈ K, |G q| ≤ M) → ∀ q : ℝ × ℝ,
      ‖G q * u₀ q‖ ≤ K.indicator (fun _ ↦ max M 0 * max Mu 0) q := fun G M hG q ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hq : q ∈ K
    · simp only [indicator_of_mem hq]
      exact mul_le_mul ((hG q hq).trans (le_max_left _ _))
        ((hMu q hq).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
    · simp [hq, image_eq_zero_of_notMem_tsupport hq]
  have hF_int : Integrable (fun q ↦ F s₀ q * u₀ q) volume :=
    ((integrableOn_const hK_comp.measure_lt_top.ne).integrable_indicator
      hK_comp.measurableSet).mono' (hF_meas.self_of_nhds.mul hu₀_cont.aestronglyMeasurable)
      (Eventually.of_forall (hpt (F s₀) M₀ hF_bound))
  have hF'_m : AEStronglyMeasurable (fun q ↦ F' s₀ q * u₀ q) volume :=
    (aestronglyMeasurable_deriv_of_aestronglyMeasurable hF_meas fun q ↦ hdiff s₀ hs₀ q).mul
      hu₀_cont.aestronglyMeasurable
  have h_bound : ∀ᵐ q ∂volume, ∀ s ∈ I,
      ‖F' s q * u₀ q‖ ≤ K.indicator (fun _ ↦ max M₁ 0 * max Mu 0) q :=
    Eventually.of_forall fun q s hs ↦ hpt (F' s) M₁ (hF'_bound s hs) q
  have hdom_int : Integrable (K.indicator (fun _ ↦ max M₁ 0 * max Mu 0)) volume :=
    (integrableOn_const hK_comp.measure_lt_top.ne).integrable_indicator hK_comp.measurableSet
  exact ⟨(hasDerivAt_integral_of_dominated_loc_of_deriv_le hI
      (hF_meas.mono fun s hs ↦ hs.mul hu₀_cont.aestronglyMeasurable) hF_int hF'_m h_bound
      hdom_int (Eventually.of_forall fun q s hs ↦ (hdiff s hs q).mul_const (u₀ q))).2,
    hdom_int.mono' hF'_m (h_bound.mono fun q hq ↦ hq s₀ hs₀)⟩

private lemma grushinHeatKernelReal_aestronglyMeasurable_q {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    AEStronglyMeasurable (fun q : ℝ × ℝ ↦ grushinHeatKernelReal s x y q.1 q.2) volume :=
  (continuousOn_univ.mp <| grushinHeatKernelReal_continuousOn.comp (s := univ)
    (f := fun q : ℝ × ℝ ↦ (s, x, y, q.1, q.2)) (by fun_prop) (fun _ _ ↦ ⟨hs, trivial⟩)
    ).aestronglyMeasurable

private lemma grushinHeatSol_deriv_and_pde {u₀ : ℝ × ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_supp : HasCompactSupport u₀) {t : ℝ} (ht : 0 < t) (p : ℝ × ℝ) :
    (DifferentiableAt ℝ (fun s ↦ grushinHeatSol u₀ s p) t ∧
      DifferentiableAt ℝ (fun x ↦ grushinHeatSol u₀ t (x, p.2)) p.1 ∧
      DifferentiableAt ℝ (deriv fun x ↦ grushinHeatSol u₀ t (x, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun y ↦ grushinHeatSol u₀ t (p.1, y)) p.2 ∧
      DifferentiableAt ℝ (deriv fun y ↦ grushinHeatSol u₀ t (p.1, y)) p.2) ∧
    (∀ w ∈ Ioo (p.1 - 1) (p.1 + 1),
      DifferentiableAt ℝ (fun x ↦ grushinHeatSol u₀ t (x, p.2)) w) ∧
    (∀ w : ℝ, DifferentiableAt ℝ (fun y ↦ grushinHeatSol u₀ t (p.1, y)) w) ∧
    deriv (fun s ↦ grushinHeatSol u₀ s p) t = grushinOp (grushinHeatSol u₀ t) p := by
  rcases p with ⟨x, y⟩
  obtain ⟨R₀, hR₀⟩ := hu₀_supp.isBounded.subset_closedBall 0
  let R := max R₀ 1; have hR_pos : 0 < R := by positivity
  have hqR : ∀ q ∈ tsupport u₀, |q.1| ≤ R := fun q hq ↦ by
    have hmem := (hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))) hq
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact (le_max_left |q.1| |q.2|).trans hmem
  obtain ⟨Mt, hMt⟩ := deriv_t_grushinKernel_bound ht x hR_pos.le
  have hdt : HasDerivAt (fun s ↦ grushinHeatSol u₀ s (x, y))
      (∫ q : ℝ × ℝ, deriv (fun s ↦ grushinHeatKernelReal s x y q.1 q.2) t * u₀ q) t := by
    simp_rw [grushinHeatSol_apply]
    exact (hasDerivAt_integral_param_bound
      (F := fun s q ↦ grushinHeatKernelReal s x y q.1 q.2)
      (F' := fun s q ↦ deriv (fun u ↦ grushinHeatKernelReal u x y q.1 q.2) s)
      (r := t / 2) (by positivity) hu₀_cont hu₀_supp
      (Eventually.mono (Icc_mem_nhds (by linarith) (by linarith) : Icc (t / 2) (3 * t / 2) ∈ 𝓝 t)
        fun s hs ↦ grushinHeatKernelReal_aestronglyMeasurable_q (by linarith [hs.1]) x y)
      (fun q _ ↦ grushinHeatKernelReal_le_bound ht x y q.1 q.2)
      (fun s hs q hq ↦ by
        have hs' : s ∈ Icc (t / 2) (3 * t / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [(grushinHeatKernelReal_hasDerivAt_t (by linarith [hs'.1]) x y q.1 q.2).deriv]
        exact hMt s hs' y q.1 q.2 (hqR q hq))
      (fun s hs q ↦ (grushinHeatKernelReal_hasDerivAt_t
        (by linarith [hs.1]) x y q.1 q.2).differentiableAt.hasDerivAt)).1
  obtain ⟨Mx, hMx⟩ := deriv_x_grushinKernel_bound ht x hR_pos.le
  have hdx : ∀ z ∈ Icc (x - 1) (x + 1),
      HasDerivAt (fun w ↦ grushinHeatSol u₀ t (w, y))
        (∫ q : ℝ × ℝ, deriv (fun w ↦ grushinHeatKernelReal t w y q.1 q.2) z * u₀ q) z := by
    intro z hz; simp_rw [grushinHeatSol_apply]
    exact (hasDerivAt_integral_param_bound (r := 1) zero_lt_one hu₀_cont hu₀_supp
      (Eventually.of_forall fun w ↦ grushinHeatKernelReal_aestronglyMeasurable_q ht w y)
      (fun q _ ↦ grushinHeatKernelReal_le_bound ht z y q.1 q.2)
      (fun w hw q hq ↦ by
        rw [(grushinHeatKernelReal_hasDerivAt_x ht w y q.1 q.2).deriv]
        exact hMx w ⟨by linarith [hz.1, hw.1], by linarith [hz.2, hw.2]⟩ y q.1 q.2 (hqR q hq))
      (fun w _ q ↦
        (grushinHeatKernelReal_hasDerivAt_x ht w y q.1 q.2).differentiableAt.hasDerivAt)).1
  obtain ⟨Mxx, hMxx⟩ := deriv_deriv_x_grushinKernel_bound ht x hR_pos.le
  obtain ⟨hdxx', hint_xx⟩ := hasDerivAt_integral_param_bound (r := 1) zero_lt_one hu₀_cont hu₀_supp
    (Eventually.of_forall fun z ↦ aestronglyMeasurable_deriv_of_aestronglyMeasurable
      (Eventually.of_forall fun w ↦ grushinHeatKernelReal_aestronglyMeasurable_q ht w y)
      (fun q ↦ (grushinHeatKernelReal_hasDerivAt_x ht z y q.1 q.2).differentiableAt.hasDerivAt))
    (fun q hq ↦ by
      rw [(grushinHeatKernelReal_hasDerivAt_x ht x y q.1 q.2).deriv]
      exact hMx x ⟨by linarith, by linarith⟩ y q.1 q.2 (hqR q hq))
    (fun z hz q hq ↦ by
      rw [(grushinHeatKernelReal_hasDerivAt_deriv_x ht z y q.1 q.2).deriv]
      exact hMxx z hz y q.1 q.2 (hqR q hq))
    (fun z _ q ↦
      (grushinHeatKernelReal_hasDerivAt_deriv_x ht z y q.1 q.2).differentiableAt.hasDerivAt)
  have hdxx : HasDerivAt (deriv fun w ↦ grushinHeatSol u₀ t (w, y))
      (∫ q : ℝ × ℝ, deriv (deriv fun w ↦ grushinHeatKernelReal t w y q.1 q.2) x * u₀ q) x :=
    hdxx'.congr_of_eventuallyEq (Eventually.mono
      (Icc_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1))
      fun z hz ↦ (hdx z hz).deriv)
  obtain ⟨My, hMy⟩ := deriv_y_grushinKernel_bound ht
  have hdy : ∀ z : ℝ, HasDerivAt (fun w ↦ grushinHeatSol u₀ t (x, w))
      (∫ q : ℝ × ℝ, deriv (fun w ↦ grushinHeatKernelReal t x w q.1 q.2) z * u₀ q) z := by
    intro z; simp_rw [grushinHeatSol_apply]
    exact (hasDerivAt_integral_param_bound (r := 1) zero_lt_one hu₀_cont hu₀_supp
      (Eventually.of_forall fun w ↦ grushinHeatKernelReal_aestronglyMeasurable_q ht x w)
      (fun q _ ↦ grushinHeatKernelReal_le_bound ht x z q.1 q.2)
      (fun w _ q _ ↦ by
        rw [(grushinHeatKernelReal_hasDerivAt_y ht x w q.1 q.2).deriv]; exact hMy ..)
      (fun w _ q ↦
        (grushinHeatKernelReal_hasDerivAt_y ht x w q.1 q.2).differentiableAt.hasDerivAt)).1
  obtain ⟨Myy, hMyy⟩ := deriv_deriv_y_grushinKernel_bound ht
  obtain ⟨hdyy', hint_yy⟩ := hasDerivAt_integral_param_bound (r := 1) zero_lt_one hu₀_cont hu₀_supp
    (Eventually.of_forall fun z ↦ aestronglyMeasurable_deriv_of_aestronglyMeasurable
      (Eventually.of_forall fun w ↦ grushinHeatKernelReal_aestronglyMeasurable_q ht x w)
      (fun q ↦ (grushinHeatKernelReal_hasDerivAt_y ht x z q.1 q.2).differentiableAt.hasDerivAt))
    (fun q _ ↦ by rw [(grushinHeatKernelReal_hasDerivAt_y ht x y q.1 q.2).deriv]; exact hMy ..)
    (fun z _ q _ ↦ by
      rw [(grushinHeatKernelReal_hasDerivAt_deriv_y ht x z q.1 q.2).deriv]; exact hMyy ..)
    (fun z _ q ↦
      (grushinHeatKernelReal_hasDerivAt_deriv_y ht x z q.1 q.2).differentiableAt.hasDerivAt)
  have hdyy : HasDerivAt (deriv fun w ↦ grushinHeatSol u₀ t (x, w))
      (∫ q : ℝ × ℝ, deriv (deriv fun w ↦ grushinHeatKernelReal t x w q.1 q.2) y * u₀ q) y := by
    rwa [show (fun z ↦ ∫ q : ℝ × ℝ, deriv (fun w ↦ grushinHeatKernelReal t x w q.1 q.2) z * u₀ q)
      = deriv fun w ↦ grushinHeatSol u₀ t (x, w) from funext fun z ↦ (hdy z).deriv.symm] at hdyy'
  refine ⟨⟨hdt.differentiableAt, (hdx x ⟨by linarith, by linarith⟩).differentiableAt,
      hdxx.differentiableAt, (hdy y).differentiableAt, hdyy.differentiableAt⟩,
    fun w hw ↦ (hdx w ⟨hw.1.le, hw.2.le⟩).differentiableAt,
    fun w ↦ (hdy w).differentiableAt, ?_⟩
  rw [hdt.deriv, grushinOp_apply, hdxx.deriv, hdyy.deriv, ← integral_const_mul,
    ← integral_add hint_xx (hint_yy.const_mul (x ^ 2))]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  dsimp only; rw [grushinHeatKernelReal_pde ht x y q.1 q.2, grushinOp_apply]; ring

/-- Pointwise Grushin heat PDE and regularity for `grushinHeatSol u₀` at `t > 0`, for every
continuous compactly supported `u₀ : ℝ × ℝ → ℝ`. -/
theorem grushinHeatSol_pde {u₀ : ℝ × ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_supp : HasCompactSupport u₀) {t : ℝ} (ht : 0 < t) (p : ℝ × ℝ) :
    deriv (fun s ↦ grushinHeatSol u₀ s p) t = grushinOp (grushinHeatSol u₀ t) p :=
  (grushinHeatSol_deriv_and_pde hu₀_cont hu₀_supp ht p).2.2.2

/-! ### 3. Fourier Decay, Fubini Decomposition, and Initial Limit (`t → 0⁺`) -/

private lemma norm_exp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma notMem_tsupport_of_notMem_Icc_snd {u₀ : ℝ × ℝ → ℝ} {R : ℝ}
    (hR : tsupport u₀ ⊆ Metric.closedBall 0 R) {x' y' : ℝ} (hy' : y' ∉ Icc (-R) R) :
    (x', y') ∉ tsupport u₀ := fun hmem ↦ by
  have hball := hR hmem; rw [Metric.mem_closedBall, dist_zero_right] at hball
  exact hy' (abs_le.mp ((le_max_right |x'| |y'|).trans hball))

private lemma fourier_slice_decay {u₀ : ℝ × ℝ → ℝ} (hu₀_cd : ContDiff ℝ 2 u₀)
    (hu₀_supp : HasCompactSupport u₀) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ tsupport u₀ ⊆ Metric.closedBall 0 R ∧
      ∀ x' a : ℝ, ‖fourierPaper (fun y' ↦ (u₀ (x', y') : ℂ)) a‖ ≤ C / (1 + a ^ 2) := by
  obtain ⟨R₀, hR₀⟩ := hu₀_supp.isBounded.subset_closedBall 0
  let R := max R₀ 1; have hR_pos : 0 < R := by positivity
  have hR : tsupport u₀ ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let dy1 : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ u₀ q (0, 1)
  let dy2 : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ dy1 q (0, 1)
  have hdy1_cd : ContDiff ℝ 1 dy1 :=
    (hu₀_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hdy2_cont : Continuous dy2 :=
    (hdy1_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hvan : ∀ q ∉ tsupport u₀, u₀ q = 0 ∧ dy1 q = 0 ∧ dy2 q = 0 := fun q hq ↦ by
    have hu_ev : u₀ =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp hq
    have hdy1_ev : dy1 =ᶠ[𝓝 q] 0 := by
      filter_upwards [hu_ev.eventuallyEq_nhds] with p hp; dsimp only [dy1]; rw [hp.fderiv_eq]; simp
    exact ⟨hu_ev.eq_of_nhds, hdy1_ev.eq_of_nhds,
      by dsimp only [dy2]; rw [hdy1_ev.fderiv_eq]; simp⟩
  obtain ⟨M₀, hM₀⟩ := hu₀_supp.isCompact.exists_bound_of_continuousOn hu₀_cd.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hu₀_supp.isCompact.exists_bound_of_continuousOn hdy2_cont.continuousOn
  let M₀' := max M₀ 0; let M₂' := max M₂ 0
  refine ⟨(Real.sqrt (2 * Real.pi))⁻¹ * (2 * R * (M₀' + M₂')), R, by positivity, hR_pos, hR,
    fun x' a ↦ ?_⟩
  let e : ℝ → ℂ := fun y' ↦ Complex.exp (-(Complex.I * (y' : ℂ) * (a : ℂ)))
  let e' : ℝ → ℂ := fun y' ↦ -(Complex.I * (a : ℂ)) * e y'
  have hbound_int : ∀ (f : ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M → (∀ q ∈ tsupport u₀, |f q| ≤ M) →
      (∀ q ∉ tsupport u₀, f q = 0) → ‖∫ y' : ℝ, e y' * (f (x', y') : ℂ)‖ ≤ 2 * R * M := by
    intro f M hM hfb hfv
    have hint_ind : ∫ y' : ℝ, (Icc (-R) R).indicator (fun _ ↦ M) y' = 2 * R * M := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith)]; ring
    refine (norm_integral_le_integral_norm _).trans (hint_ind ▸ integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
      (Eventually.of_forall fun y' ↦ ?_))
    dsimp only [e]
    rw [norm_mul, show -(Complex.I * (y' : ℂ) * (a : ℂ)) = Complex.I * ((-y' * a : ℝ) : ℂ) by
        push_cast; ring, norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hy' : y' ∈ Icc (-R) R
    · simp only [indicator_of_mem hy']
      by_cases hm : (x', y') ∈ tsupport u₀
      · exact hfb _ hm
      · rw [hfv _ hm, abs_zero]; exact hM
    · simp only [indicator_of_notMem hy', hfv _ (notMem_tsupport_of_notMem_Icc_snd hR hy'),
        abs_zero, le_refl]
  have hderiv_e : ∀ y' : ℝ, HasDerivAt e (e' y') y' := fun y' ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ -(Complex.I * (a : ℂ)) * (y : ℂ))
        (-(Complex.I * (a : ℂ))) y' := by
      simpa using (hasDerivAt_id y').ofReal_comp.const_mul (-(Complex.I * (a : ℂ)))
    refine ((by ext y; dsimp only [e]; congr 1; ring :
      (fun y : ℝ ↦ Complex.exp (-(Complex.I * (a : ℂ)) * (y : ℂ))) = e) ▸ h1.cexp).congr_deriv ?_
    dsimp only [e', e]; rw [mul_comm]; congr 2; ring
  have hc_e : Continuous e := by dsimp only [e]; fun_prop
  have hibp : ∀ (f df : ℝ × ℝ → ℝ), Differentiable ℝ f → (∀ q, df q = fderiv ℝ f q (0, 1)) →
      Continuous f → Continuous df → (∀ q ∉ tsupport u₀, f q = 0) → (∀ q ∉ tsupport u₀, df q = 0) →
      (∫ y' : ℝ, e y' * (df (x', y') : ℂ)) =
        (Complex.I * (a : ℂ)) * ∫ y' : ℝ, e y' * (f (x', y') : ℂ) := by
    intro f df hfd hdf hfc hdfc hfv hdfv
    have hsc : ∀ {g : ℝ × ℝ → ℝ}, Continuous g → (∀ q ∉ tsupport u₀, g q = 0) →
        Continuous (fun y' ↦ (g (x', y') : ℂ)) ∧ HasCompactSupport (fun y' ↦ (g (x', y') : ℂ)) :=
      fun hgc hgv ↦
        ⟨Complex.continuous_ofReal.comp (hgc.comp (continuous_const.prodMk continuous_id)),
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
          fun y' hy' ↦ by_contra fun hnot ↦ hy' (by
            simp [hgv _ (notMem_tsupport_of_notMem_Icc_snd hR hnot)])⟩
    have hderiv_f : ∀ y' : ℝ, HasDerivAt (fun y ↦ (f (x', y) : ℂ)) (df (x', y') : ℂ) y' :=
      fun y' ↦ by
        rw [hdf]
        have hd : HasDerivAt (fun y ↦ f (x', y)) (fderiv ℝ f (x', y') (0, 1)) y' := by
          simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.inr_apply] using ((hfd (x', y')).hasFDerivAt.comp y'
              (hasFDerivAt_prodMk_right (𝕜 := ℝ) x' y')).hasDerivAt
        exact hd.ofReal_comp
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable (fun y' _ ↦ hderiv_e y')
      (fun y' _ ↦ hderiv_f y')
      ((hc_e.mul (hsc hdfc hdfv).1).integrable_of_hasCompactSupport (hsc hdfc hdfv).2.mul_left)
      (((continuous_const.mul hc_e).mul (hsc hfc hfv).1).integrable_of_hasCompactSupport
        (hsc hfc hfv).2.mul_left)
      ((hc_e.mul (hsc hfc hfv).1).integrable_of_hasCompactSupport (hsc hfc hfv).2.mul_left)
    rw [h, show (fun y' : ℝ ↦ e' y' * (f (x', y') : ℂ)) =
        fun y' ↦ -(Complex.I * (a : ℂ)) * (e y' * (f (x', y') : ℂ)) from
      funext fun _ ↦ by dsimp only [e']; ring, integral_const_mul]; ring
  have hibp1 := hibp u₀ dy1 (hu₀_cd.differentiable (by norm_num)) (fun _ ↦ rfl) hu₀_cd.continuous
    hdy1_cd.continuous (fun q hq ↦ (hvan q hq).1) (fun q hq ↦ (hvan q hq).2.1)
  have hibp2 : (∫ y' : ℝ, e y' * (dy2 (x', y') : ℂ)) =
      -((a ^ 2 : ℝ) : ℂ) * ∫ y' : ℝ, e y' * (u₀ (x', y') : ℂ) := by
    rw [hibp dy1 dy2 (hdy1_cd.differentiable one_ne_zero) (fun _ ↦ rfl) hdy1_cd.continuous
      hdy2_cont (fun q hq ↦ (hvan q hq).2.1) (fun q hq ↦ (hvan q hq).2.2), hibp1]
    calc (Complex.I * (a : ℂ)) * ((Complex.I * (a : ℂ)) * ∫ y' : ℝ, e y' * (u₀ (x', y') : ℂ))
        = (Complex.I ^ 2 * (a : ℂ) ^ 2) * ∫ y' : ℝ, e y' * (u₀ (x', y') : ℂ) := by ring
      _ = -((a ^ 2 : ℝ) : ℂ) * ∫ y' : ℝ, e y' * (u₀ (x', y') : ℂ) := by
          rw [Complex.I_sq]; push_cast; ring
  have h0_b : ‖∫ y' : ℝ, e y' * (u₀ (x', y') : ℂ)‖ ≤ 2 * R * M₀' :=
    hbound_int u₀ M₀' (le_max_right _ _) (fun q hq ↦ (hM₀ q hq).trans (le_max_left _ _))
      (fun q hq ↦ (hvan q hq).1)
  have h2_b : a ^ 2 * ‖∫ y' : ℝ, e y' * (u₀ (x', y') : ℂ)‖ ≤ 2 * R * M₂' := by
    calc a ^ 2 * ‖∫ y' : ℝ, e y' * (u₀ (x', y') : ℂ)‖
        = ‖-((a ^ 2 : ℝ) : ℂ) * ∫ y' : ℝ, e y' * (u₀ (x', y') : ℂ)‖ := by
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sq_nonneg a)]
      _ = ‖∫ y' : ℝ, e y' * (dy2 (x', y') : ℂ)‖ := by rw [hibp2]
      _ ≤ 2 * R * M₂' := hbound_int dy2 M₂' (le_max_right _ _)
          (fun q hq ↦ (hM₂ q hq).trans (le_max_left _ _)) (fun q hq ↦ (hvan q hq).2.2)
  rw [fourierPaper_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), le_div_iff₀ (by positivity : 0 < 1 + a ^ 2)]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * ‖∫ y' : ℝ, e y' * (u₀ (x', y') : ℂ)‖ * (1 + a ^ 2)
      = (Real.sqrt (2 * Real.pi))⁻¹ * ((1 + a ^ 2) * ‖∫ y' : ℝ, e y' * (u₀ (x', y') : ℂ)‖) := by
          ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * R * (M₀' + M₂')) :=
          mul_le_mul_of_nonneg_left (by nlinarith [h0_b, h2_b]) (by positivity)

private lemma measurable_mehlerHeatKernel_abs_prod (t x : ℝ) :
    Measurable fun z : (ℝ × ℝ) × ℝ ↦ mehlerHeatKernel |z.2| t x z.1.1 := by
  simp_rw [mehlerHeatKernel_def]
  have m_a : Measurable fun z : (ℝ × ℝ) × ℝ ↦ |z.2| :=
    (continuous_abs.comp continuous_snd).measurable
  have m_x' : Measurable fun z : (ℝ × ℝ) × ℝ ↦ z.1.1 :=
    (continuous_fst.comp continuous_fst).measurable
  have mS := Real.continuous_sinh.measurable.comp
    ((measurable_const (a := (2 : ℝ))).mul m_a |>.mul_const t)
  have mC := Real.continuous_cosh.measurable.comp
    ((measurable_const (a := (2 : ℝ))).mul m_a |>.mul_const t)
  exact ((Real.continuous_sqrt.measurable.comp (m_a.div_const _)).div
    (Real.continuous_sqrt.measurable.comp mS)).mul (Real.continuous_exp.measurable.comp
      ((((m_a.div_const 2).neg.mul (measurable_const.add (m_x'.pow_const 2))).mul
        (mC.div mS)).add (((m_a.mul_const x).mul m_x').div mS)))

private lemma continuous_fourierPaper_slice {u₀ : ℝ × ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_supp : HasCompactSupport u₀) {R : ℝ} (hR : tsupport u₀ ⊆ Metric.closedBall 0 R) (a : ℝ) :
    Continuous (fun x' : ℝ ↦ fourierPaper (fun y' ↦ (u₀ (x', y') : ℂ)) a) := by
  obtain ⟨M, hM⟩ := hu₀_supp.isCompact.exists_bound_of_continuousOn hu₀_cont.continuousOn
  simp_rw [fourierPaper_apply]
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun x₀ ↦
    tendsto_integral_filter_of_dominated_convergence ((Icc (-R) R).indicator (fun _ ↦ max M 0))
      (Eventually.of_forall fun x' ↦ ((Continuous.measurable (by fun_prop)).mul
        (Complex.continuous_ofReal.comp (hu₀_cont.comp
          (continuous_const.prodMk continuous_id))).measurable).aestronglyMeasurable)
      (Eventually.of_forall fun x' ↦ Eventually.of_forall fun y' ↦ ?_)
      ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
      (Eventually.of_forall fun y' ↦ ContinuousAt.mul tendsto_const_nhds
        (Complex.continuous_ofReal.continuousAt.comp
          (hu₀_cont.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)))))
  rw [norm_mul, show -(Complex.I * (y' : ℂ) * (a : ℂ)) = Complex.I * ((-y' * a : ℝ) : ℂ) by
      push_cast; ring, norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hy' : y' ∈ Icc (-R) R
  · simp only [indicator_of_mem hy']
    by_cases hmem : (x', y') ∈ tsupport u₀
    · exact (hM _ hmem).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hmem, abs_zero]; exact le_max_right _ _
  · simp only [indicator_of_notMem hy',
      image_eq_zero_of_notMem_tsupport (notMem_tsupport_of_notMem_Icc_snd hR hy'),
      abs_zero, le_refl]

private lemma grushinHeatSol_fubini {u₀ : ℝ × ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_supp : HasCompactSupport u₀) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    let H : ℝ → ℂ := fun a ↦ Complex.exp (Complex.I * (a : ℂ) * (y : ℂ)) *
      ∫ x' : ℝ, (mehlerHeatKernel |a| t x x' : ℂ) * fourierPaper (fun y' ↦ (u₀ (x', y') : ℂ)) a
    AEStronglyMeasurable H volume ∧
    (grushinHeatSol u₀ t (x, y) : ℂ) = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ a : ℝ, H a := by
  intro H
  let F : (ℝ × ℝ) × ℝ → ℂ := fun z ↦
    ((2 * Real.pi)⁻¹ : ℂ) * Complex.exp (Complex.I * (((y - z.1.2) * z.2 : ℝ) : ℂ)) *
      (mehlerHeatKernel |z.2| t x z.1.1 : ℂ) * (u₀ z.1 : ℂ)
  let Ct := Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) + 2
  have hmF : Measurable F :=
    ((Continuous.measurable (by fun_prop)).mul
      (Complex.continuous_ofReal.measurable.comp (measurable_mehlerHeatKernel_abs_prod t x))).mul
      (Complex.continuous_ofReal.comp (hu₀_cont.comp continuous_fst)).measurable
  have hF_int : Integrable F (volume.prod volume) := by
    have hu_int : Integrable (fun q : ℝ × ℝ ↦ |u₀ q|) volume :=
      hu₀_cont.abs.integrable_of_hasCompactSupport (hu₀_supp.comp_left abs_zero)
    have ha_int : Integrable (fun a : ℝ ↦ (1 + |a|) * Real.exp (-(t / 2) * |a|)) volume := by
      simpa [pow_one] using integrable_one_add_abs_pow_mul_exp (by positivity : 0 < t / 2) 1
    refine ((hu_int.mul_prod ha_int).const_mul ((2 * Real.pi)⁻¹ * Ct)).mono'
      hmF.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, norm_exp_I_mul_ofReal, mul_one, norm_inv, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le,
      abs_of_nonneg (mehlerHeatKernel_abs_nonneg _ _ _ _)]
    have hK := mehlerHeatKernel_abs_le ht z.2 x z.1.1
    calc (2 * Real.pi)⁻¹ * mehlerHeatKernel |z.2| t x z.1.1 * |u₀ z.1|
        ≤ (2 * Real.pi)⁻¹ * (Ct * (1 + |z.2|) * Real.exp (-(t / 2) * |z.2|)) * |u₀ z.1| := by
            gcongr
      _ = (2 * Real.pi)⁻¹ * Ct * (|u₀ z.1| * ((1 + |z.2|) * Real.exp (-(t / 2) * |z.2|))) := by
            ring
  have h2pi_sqrt : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) =
      ((2 * Real.pi)⁻¹ : ℂ) := by
    norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hRHS_a : ∀ a : ℝ, (∫ q : ℝ × ℝ, F (q, a)) = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * H a := by
    intro a; by_cases ha : a = 0
    · subst ha; simp [F, H, mehlerHeatKernel_def]
    have hFa_int : Integrable (fun q : ℝ × ℝ ↦ F (q, a)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (((Continuous.const_mul (Complex.continuous_exp.comp (by fun_prop)) _).mul
        (Complex.continuous_ofReal.comp ((mehlerHeatKernel_continuous_xy (abs_pos.mpr ha) ht).comp
          (continuous_const.prodMk continuous_fst)))).mul
        (Complex.continuous_ofReal.comp hu₀_cont)).integrable_of_hasCompactSupport
        ((hu₀_supp.comp_left Complex.ofReal_zero).mul_left)
    rw [Measure.volume_eq_prod, integral_prod (fun q : ℝ × ℝ ↦ F (q, a)) hFa_int]
    have hinner : ∀ x' : ℝ, (∫ y' : ℝ, F ((x', y'), a)) =
        ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * Complex.exp (Complex.I * (a : ℂ) * (y : ℂ)) *
          ((mehlerHeatKernel |a| t x x' : ℂ) * fourierPaper (fun y' ↦ (u₀ (x', y') : ℂ)) a) := by
      intro x'; rw [fourierPaper_apply]
      have hpt : (fun y' : ℝ ↦ F ((x', y'), a)) = fun y' : ℝ ↦
          (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * Complex.exp (Complex.I * (a : ℂ) * (y : ℂ)) *
            (mehlerHeatKernel |a| t x x' : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)) *
          (Complex.exp (-(Complex.I * (y' : ℂ) * (a : ℂ))) * (u₀ (x', y') : ℂ)) := by
        ext y'; dsimp only [F]
        have hexp : Complex.exp (Complex.I * (((y - y') * a : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (a : ℂ) * (y : ℂ)) *
              Complex.exp (-(Complex.I * (y' : ℂ) * (a : ℂ))) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp, ← h2pi_sqrt]; ring
      rw [hpt, integral_const_mul]; ring
    simp_rw [hinner, integral_const_mul, H]; ring
  have hHm : AEStronglyMeasurable H volume := by
    have heq : H = fun a : ℝ ↦ ((Real.sqrt (2 * Real.pi)) : ℂ) * ∫ q : ℝ × ℝ, F (q, a) := by
      ext a; rw [hRHS_a a, ← mul_assoc]
      have hsq : (Real.sqrt (2 * Real.pi) : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne'
      rw [hsq, one_mul]
    rw [heq]; exact (hF_int.integral_prod_right.const_mul _).aestronglyMeasurable
  refine ⟨hHm, ?_⟩
  have hLHS : (grushinHeatSol u₀ t (x, y) : ℂ) = ∫ q : ℝ × ℝ, ∫ a : ℝ, F (q, a) := by
    rw [grushinHeatSol_apply]; dsimp only
    trans (∫ q : ℝ × ℝ, ((grushinHeatKernelReal t x y q.1 q.2 * u₀ q : ℝ) : ℂ))
    · exact (integral_ofReal (𝕜 := ℂ)).symm
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    have hre : (grushinHeatKernelReal t x y q.1 q.2 : ℂ) = grushinHeatKernel t x y q.1 q.2 :=
      Complex.ext (grushinHeatKernelReal_def t x y q.1 q.2)
        (grushinHeatKernel_im_eq_zero t x y q.1 q.2 ht).symm
    dsimp only; rw [Complex.ofReal_mul, hre, grushinHeatKernel_def]
    dsimp only [F]; rw [integral_mul_const]; simp_rw [mul_assoc]; rw [integral_const_mul]; ring
  rw [hLHS, integral_integral_swap hF_int]; simp_rw [hRHS_a, integral_const_mul]

private lemma grushinHeatSol_tendsto_init {u₀ : ℝ × ℝ → ℝ} (hu₀_cd : ContDiff ℝ 2 u₀)
    (hu₀_supp : HasCompactSupport u₀) (p : ℝ × ℝ) :
    Tendsto (fun t ↦ grushinHeatSol u₀ t p) (𝓝[>] 0) (𝓝 (u₀ p)) := by
  rcases p with ⟨x, y⟩
  obtain ⟨C, R, hC, _, hR, hdecay⟩ := fourier_slice_decay hu₀_cd hu₀_supp
  let H : ℝ → ℝ → ℂ := fun t a ↦ Complex.exp (Complex.I * (a : ℂ) * (y : ℂ)) *
    ∫ x' : ℝ, (mehlerHeatKernel |a| t x x' : ℂ) * fourierPaper (fun y' ↦ (u₀ (x', y') : ℂ)) a
  let H₀ : ℝ → ℂ := fun a ↦ Complex.exp (Complex.I * (a : ℂ) * (y : ℂ)) *
    fourierPaper (fun y' ↦ (u₀ (x, y') : ℂ)) a
  have h_dom_int : Integrable (fun a : ℝ ↦ C / (1 + a ^ 2)) volume := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul C
  have h_bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ a ∂volume, ‖H t a‖ ≤ C / (1 + a ^ 2) := by
    refine Eventually.mono self_mem_nhdsWithin fun t ht ↦ Eventually.of_forall fun a ↦ ?_
    dsimp only [H]
    rw [norm_mul, show Complex.I * (a : ℂ) * (y : ℂ) = Complex.I * ((a * y : ℝ) : ℂ) by
        push_cast; ring, norm_exp_I_mul_ofReal, one_mul]
    by_cases ha : a = 0
    · subst ha
      have hz : ∀ x' : ℝ, mehlerHeatKernel |0| t x x' = 0 := fun x' ↦ by
        simp [mehlerHeatKernel_def]
      simp_rw [hz, Complex.ofReal_zero, zero_mul, integral_zero, norm_zero]
      exact div_nonneg hC (by positivity)
    have ha_pos := abs_pos.mpr ha; have hK_int := integrable_mehlerHeatKernel ha_pos ht x
    have hpt_b : ∀ x' : ℝ, ‖(mehlerHeatKernel |a| t x x' : ℂ) *
        fourierPaper (fun y' ↦ (u₀ (x', y') : ℂ)) a‖ ≤
        mehlerHeatKernel |a| t x x' * (C / (1 + a ^ 2)) := fun x' ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mehlerHeatKernel_abs_nonneg _ _ _ _)]
      exact mul_le_mul_of_nonneg_left (hdecay x' a) (mehlerHeatKernel_abs_nonneg _ _ _ _)
    have hpt_int : Integrable (fun x' : ℝ ↦ (mehlerHeatKernel |a| t x x' : ℂ) *
        fourierPaper (fun y' ↦ (u₀ (x', y') : ℂ)) a) volume :=
      (hK_int.mul_const (C / (1 + a ^ 2))).mono'
        ((Complex.continuous_ofReal.comp ((mehlerHeatKernel_continuous_xy ha_pos ht).comp
          (continuous_const.prodMk continuous_id))).mul
          (continuous_fourierPaper_slice hu₀_cd.continuous hu₀_supp hR a)).aestronglyMeasurable
        (Eventually.of_forall hpt_b)
    refine ((norm_integral_le_integral_norm _).trans (integral_mono hpt_int.norm
      (hK_int.mul_const (C / (1 + a ^ 2))) hpt_b)).trans ?_
    rw [integral_mul_const]
    exact mul_le_of_le_one_left (div_nonneg hC (by positivity))
      (integral_mehlerHeatKernel_le_one ha_pos ht x)
  have h_ae_lim : ∀ᵐ a ∂volume, Tendsto (fun t ↦ H t a) (𝓝[>] 0) (𝓝 (H₀ a)) := by
    refine ((by rw [ae_iff]; simp : ∀ᵐ a ∂volume, a ≠ (0 : ℝ)).mono fun a ha ↦ ?_)
    have ha_pos := abs_pos.mpr ha
    let φ : ℝ → ℂ := fun x' ↦ fourierPaper (fun y' ↦ (u₀ (x', y') : ℂ)) a
    have hφ_cont : Continuous φ := continuous_fourierPaper_slice hu₀_cd.continuous hu₀_supp hR a
    have hφ_supp : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        fun x' hx' ↦ by_contra fun hnot ↦ hx' (by
          have hz : ∀ y' : ℝ, (u₀ (x', y') : ℂ) = 0 := fun y' ↦ by
            have hnm : (x', y') ∉ tsupport u₀ := fun hmem ↦ by
              have hball := hR hmem; rw [Metric.mem_closedBall, dist_zero_right] at hball
              exact hnot (abs_le.mp ((le_max_left |x'| |y'|).trans hball))
            simp [image_eq_zero_of_notMem_tsupport hnm]
          simp [φ, fourierPaper_apply, hz])
    let φ_re : ℝ → ℝ := fun x' ↦ (φ x').re; let φ_im : ℝ → ℝ := fun x' ↦ (φ x').im
    have hre_lim := ((isHeatOscSol_iff |a| φ_re _).mp (theorem_4_2_repaired_exists ha_pos
      (Complex.continuous_re.comp hφ_cont) (hφ_supp.comp_left Complex.zero_re))).2.2 x
    have him_lim := ((isHeatOscSol_iff |a| φ_im _).mp (theorem_4_2_repaired_exists ha_pos
      (Complex.continuous_im.comp hφ_cont) (hφ_supp.comp_left Complex.zero_im))).2.2 x
    have h_inner_eq : ∀ {t : ℝ}, 0 < t →
        (∫ x' : ℝ, (mehlerHeatKernel |a| t x x' : ℂ) * φ x') =
          (mehlerHeatSol |a| φ_re t x : ℂ) + Complex.I * (mehlerHeatSol |a| φ_im t x : ℂ) := by
      intro t ht
      have hint_c : Integrable (fun x' : ℝ ↦ (mehlerHeatKernel |a| t x x' : ℂ) * φ x') volume :=
        ((Complex.continuous_ofReal.comp ((mehlerHeatKernel_continuous_xy ha_pos ht).comp
          (continuous_const.prodMk continuous_id))).mul hφ_cont).integrable_of_hasCompactSupport
          hφ_supp.mul_left
      refine Complex.ext ?_ ?_
      · change Complex.reCLM (∫ x' : ℝ, _) = _
        rw [← Complex.reCLM.integral_comp_comm hint_c, Complex.add_re, Complex.ofReal_re,
          Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero, mehlerHeatSol_apply]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [φ_re])
      · change Complex.imCLM (∫ x' : ℝ, _) = _
        rw [← Complex.imCLM.integral_comp_comm hint_c, Complex.add_im, Complex.ofReal_im,
          Complex.I_mul_im, Complex.ofReal_re, zero_add, mehlerHeatSol_apply]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [φ_im])
    have hcomb : Tendsto (fun t : ℝ ↦ (mehlerHeatSol |a| φ_re t x : ℂ) +
          Complex.I * (mehlerHeatSol |a| φ_im t x : ℂ)) (𝓝[>] 0) (𝓝 (φ x)) := by
      have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hre_lim).add
        ((tendsto_const_nhds (x := Complex.I)).mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp him_lim))
      rwa [show (φ_re x : ℂ) + Complex.I * (φ_im x : ℂ) = φ x by
        simp [φ_re, φ_im, mul_comm Complex.I]] at h
    exact tendsto_const_nhds.mul
      (hcomb.congr' (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (h_inner_eq ht).symm))
  have h_c_lim : Tendsto (fun t ↦ (grushinHeatSol u₀ t (x, y) : ℂ)) (𝓝[>] 0)
      (𝓝 (fourierInvPaper (fourierPaper (fun y' ↦ (u₀ (x, y') : ℂ))) y)) := by
    rw [fourierInvPaper_apply]
    exact (tendsto_const_nhds.mul (tendsto_integral_filter_of_dominated_convergence
      (fun a ↦ C / (1 + a ^ 2)) (Eventually.mono self_mem_nhdsWithin fun t ht ↦
        (grushinHeatSol_fubini hu₀_cd.continuous hu₀_supp ht x y).1)
      h_bound h_dom_int h_ae_lim)).congr'
      (Eventually.mono self_mem_nhdsWithin fun t ht ↦
        (grushinHeatSol_fubini hu₀_cd.continuous hu₀_supp ht x y).2.symm)
  let fx : ℝ → ℂ := fun y' ↦ (u₀ (x, y') : ℂ)
  have hfx_cont : Continuous fx :=
    Complex.continuous_ofReal.comp (hu₀_cd.continuous.comp (continuous_const.prodMk continuous_id))
  have hfx_int : Integrable fx volume := hfx_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      fun y' hy' ↦ by_contra fun hnot ↦ hy' (by
        simp [fx, image_eq_zero_of_notMem_tsupport (notMem_tsupport_of_notMem_Icc_snd hR hnot)]))
  have hFfx_cont : Continuous (fourierPaper fx) := by
    rw [fourierPaper_def]
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun a₀ ↦
      tendsto_integral_filter_of_dominated_convergence (fun y' ↦ ‖fx y'‖)
        (Eventually.of_forall fun a ↦ ((Continuous.measurable (by fun_prop)).mul
          hfx_cont.measurable).aestronglyMeasurable)
        (Eventually.of_forall fun a ↦ Eventually.of_forall fun y' ↦ by
          rw [norm_mul, show -(Complex.I * (y' : ℂ) * (a : ℂ)) = Complex.I * ((-y' * a : ℝ) : ℂ) by
            push_cast; ring, norm_exp_I_mul_ofReal, one_mul])
        hfx_int.norm
          (Eventually.of_forall fun _ ↦ ContinuousAt.mul (by fun_prop) tendsto_const_nhds))
  have hinv := congrFun (fourierInvPaper_fourierPaper_eq hfx_cont hfx_int
    (h_dom_int.mono' hFfx_cont.aestronglyMeasurable (Eventually.of_forall fun a ↦ hdecay x a))) y
  change fourierInvPaper (fourierPaper fx) y = (u₀ (x, y) : ℂ) at hinv
  rw [hinv] at h_c_lim
  exact (Complex.continuous_re.continuousAt.tendsto.comp h_c_lim).congr fun _ ↦ rfl

/-! ### 4. Corollary 4.5 Cauchy Problem Theorems and Non-Vacuity -/

private lemma differentiableAt_fderiv_comp_euclid1 {f : ℝ → ℝ} {x : ℝ}
    (hf1 : ∀ᶠ w in 𝓝 x, DifferentiableAt ℝ f w) (hf2 : DifferentiableAt ℝ (deriv f) x) :
    DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (euclid1Equiv z))
      (euclid1Equiv.symm x) ∧
    DifferentiableAt ℝ (fderiv ℝ fun z : EuclideanSpace ℝ (Fin 1) ↦ f (euclid1Equiv z))
      (euclid1Equiv.symm x) := by
  let e : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    euclid1Equiv.toLinearIsometry.toContinuousLinearMap
  have hex : e (euclid1Equiv.symm x) = x := euclid1Equiv.apply_symm_apply x
  have hf_nhds : ∀ᶠ z in 𝓝 (euclid1Equiv.symm x), DifferentiableAt ℝ f (euclid1Equiv z) := by
    have h1 : ∀ᶠ y in 𝓝 (e (euclid1Equiv.symm x)), DifferentiableAt ℝ f y := by rwa [hex]
    exact e.continuous.continuousAt.tendsto.eventually h1
  have hf_x : DifferentiableAt ℝ f (e (euclid1Equiv.symm x)) := by
    rw [hex]; exact hf1.self_of_nhds
  refine ⟨hf_x.comp (euclid1Equiv.symm x) e.differentiableAt, ?_⟩
  have hfderiv_eq : (fderiv ℝ fun z : EuclideanSpace ℝ (Fin 1) ↦ f (euclid1Equiv z)) =ᶠ[
      𝓝 (euclid1Equiv.symm x)] fun z ↦ deriv f (e z) • e := by
    filter_upwards [hf_nhds] with z hz
    exact (hz.hasDerivAt.comp_hasFDerivAt z e.hasFDerivAt).fderiv
  have hf2' : DifferentiableAt ℝ (deriv f) (e (euclid1Equiv.symm x)) := by rwa [hex]
  exact ((hf2'.comp (euclid1Equiv.symm x) e.differentiableAt).smul_const
    e).congr_of_eventuallyEq hfderiv_eq

/-- **Corollary 4.5 (Grushin Heat Cauchy Problem)**: For every `u₀ ∈ C₀²(ℝ²)` (covering all
`u₀ ∈ C₀^∞(ℝ²)`), the Grushin heat semigroup integral `grushinHeatSol u₀` solves the Grushin
heat Cauchy problem `IsHeatGrushinSol u₀ (grushinHeatSol u₀)`. -/
theorem corollary_4_5_heat_sol {u₀ : ℝ × ℝ → ℝ} (hu₀_cd : ContDiff ℝ 2 u₀)
    (hu₀_supp : HasCompactSupport u₀) :
    IsHeatGrushinSol u₀ (grushinHeatSol u₀) :=
  (isHeatGrushinSol_iff u₀ (grushinHeatSol u₀)).mpr
    ⟨fun _ ht p ↦ (grushinHeatSol_deriv_and_pde hu₀_cd.continuous hu₀_supp ht p).1,
     fun _ ht p ↦ (grushinHeatSol_deriv_and_pde hu₀_cd.continuous hu₀_supp ht p).2.2.2,
     fun p ↦ grushinHeatSol_tendsto_init hu₀_cd hu₀_supp p⟩

/-- Canonical `TauCeti.PDE.grushinLaplacian 1` form of Corollary 4.5, exposing
`IsHeatGrushinSol`, differentiability and second differentiability along the `EuclideanSpace ℝ
(Fin 1)` slices, the Grushin heat PDE, and the `t → 0⁺` limit. -/
theorem corollary_4_5_heat_sol_tauCeti {u₀ : ℝ × ℝ → ℝ} (hu₀_cd : ContDiff ℝ 2 u₀)
    (hu₀_supp : HasCompactSupport u₀) :
    IsHeatGrushinSol u₀ (grushinHeatSol u₀) ∧
    (∀ t > 0, ∀ x y : ℝ,
      DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦
        grushinHeatSol u₀ t (euclid1Equiv z, y)) (euclid1Equiv.symm x) ∧
      DifferentiableAt ℝ (fderiv ℝ fun z : EuclideanSpace ℝ (Fin 1) ↦
        grushinHeatSol u₀ t (euclid1Equiv z, y)) (euclid1Equiv.symm x) ∧
      DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦
        grushinHeatSol u₀ t (x, euclid1Equiv z)) (euclid1Equiv.symm y) ∧
      DifferentiableAt ℝ (fderiv ℝ fun z : EuclideanSpace ℝ (Fin 1) ↦
        grushinHeatSol u₀ t (x, euclid1Equiv z)) (euclid1Equiv.symm y) ∧
      deriv (fun s ↦ grushinHeatSol u₀ s (x, y)) t =
        PaperLib.PDE.grushinLaplacian 1
          (fun z ↦ grushinHeatSol u₀ t (euclid1Equiv z.1, euclid1Equiv z.2))
          (euclid1Equiv.symm x, euclid1Equiv.symm y)) ∧
    (∀ p : ℝ × ℝ, Tendsto (fun t ↦ grushinHeatSol u₀ t p) (𝓝[>] 0) (𝓝 (u₀ p))) := by
  have hsol := corollary_4_5_heat_sol hu₀_cd hu₀_supp
  obtain ⟨_, hpde, hinit⟩ := (isHeatGrushinSol_iff u₀ (grushinHeatSol u₀)).mp hsol
  refine ⟨hsol, fun t ht x y ↦ ?_, hinit⟩
  obtain ⟨h5, hx_on, hy_on, _⟩ := grushinHeatSol_deriv_and_pde hu₀_cd.continuous hu₀_supp ht (x, y)
  have hx_e := differentiableAt_fderiv_comp_euclid1
    (Eventually.mono (Ioo_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1)) hx_on)
    h5.2.2.1
  have hy_e := differentiableAt_fderiv_comp_euclid1 (Eventually.of_forall hy_on) h5.2.2.2.2
  refine ⟨hx_e.1, hx_e.2, hy_e.1, hy_e.2, ?_⟩
  rw [hpde t ht (x, y), grushinOp_eq_tauCeti_grushinLaplacian]

/-- Non-vacuity witness for Corollary 4.5 via a smooth compactly supported bump function on
`ℝ × ℝ`. -/
theorem corollary_4_5_heat_nonvacuous :
    ∃ u₀ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧ u₀ (0, 0) ≠ 0 ∧
      IsHeatGrushinSol u₀ (grushinHeatSol u₀) := by
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_,
    corollary_4_5_heat_sol b.contDiff b.hasCompactSupport⟩
  change b 0 ≠ 0
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
  exact one_ne_zero

end Papers.arxiv_1209_5572

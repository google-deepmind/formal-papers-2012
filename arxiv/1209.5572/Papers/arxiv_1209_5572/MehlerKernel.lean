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

public import Papers.arxiv_1209_5572.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Mehler's Heat Kernel Properties, Remark 4.3, and Regularity API

This module establishes the foundational analytical and algebraic properties of Mehler's heat
kernel `mehlerHeatKernel` (`(1.3)`) for `arXiv:1209.5572v1`:

1. Positivity, spatial symmetry, and Gaussian prefactor upper bound.
2. **Remark 4.3 (`main.tex:219-221`)**: algebraic equivalence between `(1.3)` and the repaired
   exponential formula from `(4.4)` / `(4.8)`, plus canonical bridge to `Real.mehlerKernel`.
3. Explicit partial derivatives in `t` and `x` (`HasDerivAt`) and direct verification of the
   harmonic oscillator heat equation `∂_t K_a = (∂_x² - a²x²) K_a`.
4. Joint continuity and compact-support parametric integral differentiation helpers used in
   Theorem 4.2.

## Source correspondence

* `main.tex` (`arXiv:1209.5572v1`):
  - `(1.3)`: `mehlerHeatKernel_pos`, `mehlerHeatKernel_symm`, `mehlerHeatKernel_le_prefactor`,
    `mehlerHeatKernel_eq_paperLib_mehlerKernel`, `mehlerHeatKernel_pde`.
  - Remark 4.3 (`main.tex:219-221`): `mehlerHeatKernel_eq_repaired_44`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_1209_5572

/-! ### 1. Hyperbolic Helpers and Mehler Heat Kernel Identities -/

private lemma sinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  rw [Real.sinh_eq]
  have h : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma one_le_cosh (u : ℝ) : 1 ≤ Real.cosh u := by
  nlinarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_pos u]

private lemma hasDerivAt_sinh (u : ℝ) : HasDerivAt Real.sinh (Real.cosh u) u := by
  have heq : Real.sinh = fun x ↦ (Real.exp x - Real.exp (-x)) / 2 := funext Real.sinh_eq
  rw [heq, Real.cosh_eq]
  have h1 := Real.hasDerivAt_exp u
  have h2 := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
  exact ((h1.sub h2).div_const 2).congr_deriv (by ring)

private lemma hasDerivAt_cosh (u : ℝ) : HasDerivAt Real.cosh (Real.sinh u) u := by
  have heq : Real.cosh = fun x ↦ (Real.exp x + Real.exp (-x)) / 2 := funext Real.cosh_eq
  rw [heq, Real.sinh_eq]
  have h1 := Real.hasDerivAt_exp u
  have h2 := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
  exact ((h1.add h2).div_const 2).congr_deriv (by ring)

/-- Positivity of Mehler's heat kernel `(1.3)` for `a > 0` and `t > 0`. -/
theorem mehlerHeatKernel_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x x' : ℝ) :
    0 < mehlerHeatKernel a t x x' := by
  rw [mehlerHeatKernel_def]
  have hs : 0 < Real.sinh (2 * a * t) := sinh_pos_of_pos (by positivity)
  have hpref : 0 < Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * a * t)) :=
    div_pos (Real.sqrt_pos.mpr (div_pos ha (by positivity))) (Real.sqrt_pos.mpr hs)
  exact mul_pos hpref (Real.exp_pos _)

/-- Spatial symmetry of Mehler's heat kernel `(1.3)`. -/
theorem mehlerHeatKernel_symm (a t x x' : ℝ) :
    mehlerHeatKernel a t x x' = mehlerHeatKernel a t x' x := by
  rw [mehlerHeatKernel_def, mehlerHeatKernel_def]
  congr 2
  ring

/-- Upper bound on `mehlerHeatKernel` by its time-dependent prefactor for `a > 0`, `t > 0`. -/
theorem mehlerHeatKernel_le_prefactor {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x x' : ℝ) :
    mehlerHeatKernel a t x x' ≤
      Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * a * t)) := by
  rw [mehlerHeatKernel_def]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  have hs : 0 < Real.sinh (2 * a * t) := sinh_pos_of_pos (by positivity)
  have hc : 1 ≤ Real.cosh (2 * a * t) := one_le_cosh _
  have hsq : 2 * x * x' ≤ x ^ 2 + x' ^ 2 := by nlinarith [sq_nonneg (x - x')]
  have h1 : 2 * x * x' ≤ (x ^ 2 + x' ^ 2) * Real.cosh (2 * a * t) := by
    nlinarith [sq_nonneg x, sq_nonneg x']
  have hnum : 0 ≤ a * ((x ^ 2 + x' ^ 2) * Real.cosh (2 * a * t) - 2 * x * x') :=
    mul_nonneg ha.le (sub_nonneg.mpr h1)
  have hexp : -(a / 2) * (x ^ 2 + x' ^ 2) * (Real.cosh (2 * a * t) / Real.sinh (2 * a * t)) +
      a * x * x' / Real.sinh (2 * a * t) =
      -(a * ((x ^ 2 + x' ^ 2) * Real.cosh (2 * a * t) - 2 * x * x')) /
        (2 * Real.sinh (2 * a * t)) := by
    field_simp [hs.ne']
    ring
  rw [hexp]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) (by positivity)

/-- **Remark 4.3**: Algebraic equivalence between Mehler's formula `(1.3)` and the repaired
exponential heat-kernel formula derived from `(4.8)` (correcting the missing `-a` in `(4.4)`). -/
theorem mehlerHeatKernel_eq_repaired_44 {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x x' : ℝ) :
    mehlerHeatKernel a t x x' =
      Real.sqrt (a / Real.pi) * (Real.exp (2 * a * t) - Real.exp (-2 * a * t)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(a * (Real.exp (a * t) * x - Real.exp (-a * t) * x') ^ 2 /
          (Real.exp (2 * a * t) - Real.exp (-2 * a * t))) + a / 2 * (x ^ 2 - x' ^ 2)) := by
  rw [mehlerHeatKernel_def]
  have hs : 0 < Real.sinh (2 * a * t) := sinh_pos_of_pos (by positivity)
  have hd_eq : Real.exp (2 * a * t) - Real.exp (-2 * a * t) = 2 * Real.sinh (2 * a * t) := by
    rw [Real.sinh_eq]
    ring_nf
  have hd_pos : 0 < Real.exp (2 * a * t) - Real.exp (-2 * a * t) := by
    rw [hd_eq]; positivity
  have hpref : Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * a * t)) =
      Real.sqrt (a / Real.pi) *
        (Real.exp (2 * a * t) - Real.exp (-2 * a * t)) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hd_pos.le, ← Real.sqrt_eq_rpow, hd_eq, Real.sqrt_mul zero_le_two,
      Real.sqrt_div ha.le, Real.sqrt_div ha.le, Real.sqrt_mul zero_le_two]
    have h1 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have h2 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h3 : Real.sqrt (Real.sinh (2 * a * t)) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    field_simp [h1, h2, h3]
  have hexp_2a : Real.exp (2 * a * t) = Real.exp (a * t) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp_n2a : Real.exp (-2 * a * t) = (Real.exp (a * t) ^ 2)⁻¹ := by
    rw [show -2 * a * t = -(2 * a * t) by ring, Real.exp_neg, hexp_2a]
  have hexp_na : Real.exp (-a * t) = (Real.exp (a * t))⁻¹ := by
    rw [show -a * t = -(a * t) by ring, Real.exp_neg]
  have hexp : -(a / 2) * (x ^ 2 + x' ^ 2) * (Real.cosh (2 * a * t) / Real.sinh (2 * a * t)) +
      a * x * x' / Real.sinh (2 * a * t) =
      -(a * (Real.exp (a * t) * x - Real.exp (-a * t) * x') ^ 2 /
        (Real.exp (2 * a * t) - Real.exp (-2 * a * t))) + a / 2 * (x ^ 2 - x' ^ 2) := by
    rw [Real.cosh_eq, Real.sinh_eq, show -(2 * a * t) = -2 * a * t by ring, hexp_2a, hexp_n2a,
      hexp_na]
    have he : Real.exp (a * t) ≠ 0 := (Real.exp_pos _).ne'
    have h1 : 1 < Real.exp (a * t) := Real.one_lt_exp_iff.mpr (mul_pos ha ht)
    have h4 : 1 < Real.exp (a * t) ^ 4 := one_lt_pow₀ h1 (by norm_num)
    have hden4 : -1 + Real.exp (a * t) ^ 4 ≠ 0 := by linarith
    have hden2 : Real.exp (a * t) ^ 2 - (Real.exp (a * t) ^ 2)⁻¹ ≠ 0 := by
      have h2 : 1 < Real.exp (a * t) ^ 2 := one_lt_pow₀ h1 (by norm_num)
      have hi : (Real.exp (a * t) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
      linarith
    field_simp [he, hden4, hden2]
    ring
  rw [hpref, hexp]

/-- Canonical bridge from `mehlerHeatKernel` to `PaperLib`'s `Real.mehlerKernel`. -/
theorem mehlerHeatKernel_eq_paperLib_mehlerKernel {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (x x' : ℝ) :
    mehlerHeatKernel a t x x' =
      Real.sqrt a * Real.exp (-a * t) *
        Real.mehlerKernel (Real.exp (-2 * a * t)) (Real.sqrt a * x) (Real.sqrt a * x') := by
  rw [mehlerHeatKernel_def, Real.mehlerKernel_def]
  have hs : 0 < Real.sinh (2 * a * t) := sinh_pos_of_pos (by positivity)
  have hexp_2a : Real.exp (-2 * a * t) = Real.exp (-a * t) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp_pos : Real.exp (2 * a * t) = (Real.exp (-a * t) ^ 2)⁻¹ := by
    rw [show 2 * a * t = -(-2 * a * t) by ring, Real.exp_neg, hexp_2a]
  have h1w : 1 - Real.exp (-2 * a * t) ^ 2 =
      2 * Real.exp (-2 * a * t) * Real.sinh (2 * a * t) := by
    rw [Real.sinh_eq, show -(2 * a * t) = -2 * a * t by ring, hexp_pos, hexp_2a]
    have he : Real.exp (-a * t) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [he]
  have hpref : Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * a * t)) =
      Real.sqrt a * Real.exp (-a * t) *
        (1 / Real.sqrt (Real.pi * (1 - Real.exp (-2 * a * t) ^ 2))) := by
    rw [h1w, show Real.pi * (2 * Real.exp (-2 * a * t) * Real.sinh (2 * a * t)) =
        (2 * Real.pi) * Real.exp (-2 * a * t) * Real.sinh (2 * a * t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hexp_2a,
      Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_div ha.le]
    have h1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : Real.sqrt (Real.sinh (2 * a * t)) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have h3 : Real.exp (-a * t) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [h1, h2, h3]
  have hexp : -(a / 2) * (x ^ 2 + x' ^ 2) * (Real.cosh (2 * a * t) / Real.sinh (2 * a * t)) +
      a * x * x' / Real.sinh (2 * a * t) =
      -(((1 + Real.exp (-2 * a * t) ^ 2) * ((Real.sqrt a * x) ^ 2 + (Real.sqrt a * x') ^ 2) -
        4 * Real.exp (-2 * a * t) * (Real.sqrt a * x) * (Real.sqrt a * x')) /
          (2 * (1 - Real.exp (-2 * a * t) ^ 2))) := by
    have hmul : 4 * Real.exp (-2 * a * t) * (Real.sqrt a * x) * (Real.sqrt a * x') =
        4 * Real.exp (-2 * a * t) * Real.sqrt a ^ 2 * (x * x') := by ring
    rw [hmul, mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.cosh_eq, Real.sinh_eq,
      show -(2 * a * t) = -2 * a * t by ring, hexp_pos, hexp_2a]
    have he : Real.exp (-a * t) ≠ 0 := (Real.exp_pos _).ne'
    have hlt1 : Real.exp (-a * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith [mul_pos ha ht])
    have hpos : 0 < Real.exp (-a * t) := Real.exp_pos _
    have h4 : Real.exp (-a * t) ^ 4 < 1 := pow_lt_one₀ hpos.le hlt1 (by norm_num)
    have h4_ne : 1 - Real.exp (-(a * t)) ^ 4 ≠ 0 := by simpa [neg_mul] using (sub_pos.mpr h4).ne'
    have hs_ne : (Real.exp (-(a * t)) ^ 2)⁻¹ - Real.exp (-(a * t)) ^ 2 ≠ 0 := by
      rw [show -(a * t) = -a * t by ring, ← hexp_pos, ← hexp_2a]
      exact sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by linarith [mul_pos ha ht])).ne'
    field_simp [he, h4_ne, hs_ne]
    ring
  rw [hpref, hexp, mul_assoc]

/-! ### 2. Derivatives, PDE, Continuity, and Parametric Integral Helpers -/

/-- Time derivative of Mehler's heat kernel `K_a(t, x, x')` for `a > 0` and `t > 0`. -/
theorem mehlerHeatKernel_hasDerivAt_t {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x x' : ℝ) :
    HasDerivAt (fun s ↦ mehlerHeatKernel a s x x')
      (mehlerHeatKernel a t x x' *
        (-a * Real.cosh (2 * a * t) / Real.sinh (2 * a * t) +
          a ^ 2 * (x ^ 2 + x' ^ 2) / Real.sinh (2 * a * t) ^ 2 -
          2 * a ^ 2 * x * x' * Real.cosh (2 * a * t) / Real.sinh (2 * a * t) ^ 2)) t := by
  have heq : (fun s ↦ mehlerHeatKernel a s x x') = fun s ↦
      Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * a * s)) *
        Real.exp (-(a / 2) * (x ^ 2 + x' ^ 2) * (Real.cosh (2 * a * s) / Real.sinh (2 * a * s)) +
          a * x * x' / Real.sinh (2 * a * s)) := funext fun s ↦ mehlerHeatKernel_def a s x x'
  rw [heq, mehlerHeatKernel_def]
  have hs : 0 < Real.sinh (2 * a * t) := sinh_pos_of_pos (by positivity)
  have hs_ne : Real.sinh (2 * a * t) ≠ 0 := hs.ne'
  have h2a : HasDerivAt (fun s ↦ 2 * a * s) (2 * a) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * a)
  have hS : HasDerivAt (fun s ↦ Real.sinh (2 * a * s)) (2 * a * Real.cosh (2 * a * t)) t :=
    ((hasDerivAt_sinh (2 * a * t)).comp t h2a).congr_deriv (by ring)
  have hC : HasDerivAt (fun s ↦ Real.cosh (2 * a * s)) (2 * a * Real.sinh (2 * a * t)) t :=
    ((hasDerivAt_cosh (2 * a * t)).comp t h2a).congr_deriv (by ring)
  have hsqrtS : HasDerivAt (fun s ↦ Real.sqrt (Real.sinh (2 * a * s)))
      (a * Real.cosh (2 * a * t) / Real.sqrt (Real.sinh (2 * a * t))) t := by
    refine (hS.sqrt hs_ne).congr_deriv ?_
    have hr : Real.sqrt (Real.sinh (2 * a * t)) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    field_simp [hr]
  have hpref : HasDerivAt
      (fun s ↦ Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * a * s)))
      (-(Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * a * t))) *
        (a * Real.cosh (2 * a * t) / Real.sinh (2 * a * t))) t := by
    have hr : Real.sqrt (Real.sinh (2 * a * t)) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have hinv : HasDerivAt (fun s ↦ (Real.sqrt (Real.sinh (2 * a * s)))⁻¹)
        (-(a * Real.cosh (2 * a * t) / Real.sqrt (Real.sinh (2 * a * t))) /
          Real.sqrt (Real.sinh (2 * a * t)) ^ 2) t := hsqrtS.inv hr
    have hfun : (fun s ↦ Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * a * s))) =
        fun s ↦ Real.sqrt (a / (2 * Real.pi)) * (Real.sqrt (Real.sinh (2 * a * s)))⁻¹ :=
      funext fun s ↦ div_eq_mul_inv _ _
    rw [hfun]
    refine (hinv.const_mul (Real.sqrt (a / (2 * Real.pi)))).congr_deriv ?_
    rw [Real.sq_sqrt hs.le]
    field_simp [hr, hs_ne]
  have hcoth : HasDerivAt (fun s ↦ Real.cosh (2 * a * s) / Real.sinh (2 * a * s))
      (-(2 * a) / Real.sinh (2 * a * t) ^ 2) t := by
    refine (hC.div hS hs_ne).congr_deriv ?_
    field_simp [hs_ne]
    rw [Real.cosh_sq]
    ring
  have hcsch : HasDerivAt (fun s ↦ a * x * x' / Real.sinh (2 * a * s))
      (-(2 * a ^ 2 * x * x' * Real.cosh (2 * a * t)) / Real.sinh (2 * a * t) ^ 2) t := by
    refine ((hasDerivAt_const t (a * x * x')).div hS hs_ne).congr_deriv ?_
    field_simp [hs_ne]
    ring
  have hexp_arg : HasDerivAt
      (fun s ↦ -(a / 2) * (x ^ 2 + x' ^ 2) * (Real.cosh (2 * a * s) / Real.sinh (2 * a * s)) +
        a * x * x' / Real.sinh (2 * a * s))
      (a ^ 2 * (x ^ 2 + x' ^ 2) / Real.sinh (2 * a * t) ^ 2 -
        2 * a ^ 2 * x * x' * Real.cosh (2 * a * t) / Real.sinh (2 * a * t) ^ 2) t := by
    refine ((hcoth.const_mul (-(a / 2) * (x ^ 2 + x' ^ 2))).add hcsch).congr_deriv ?_
    field_simp [hs_ne]
    ring
  refine (hpref.mul hexp_arg.exp).congr_deriv ?_
  ring

/-- First spatial derivative of Mehler's heat kernel `K_a(t, x, x')` for `a > 0` and `t > 0`. -/
theorem mehlerHeatKernel_hasDerivAt_x {a t : ℝ} (_ha : 0 < a) (_ht : 0 < t) (x x' : ℝ) :
    HasDerivAt (fun y ↦ mehlerHeatKernel a t y x')
      (mehlerHeatKernel a t x x' *
        (-a * (Real.cosh (2 * a * t) / Real.sinh (2 * a * t)) * x +
          a * x' / Real.sinh (2 * a * t))) x := by
  have heq : (fun y ↦ mehlerHeatKernel a t y x') = fun y ↦
      Real.sqrt (a / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * a * t)) *
        Real.exp (-(a / 2) * (y ^ 2 + x' ^ 2) * (Real.cosh (2 * a * t) / Real.sinh (2 * a * t)) +
          a * y * x' / Real.sinh (2 * a * t)) := funext fun y ↦ mehlerHeatKernel_def a t y x'
  rw [heq, mehlerHeatKernel_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 + x' ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (x' ^ 2)
  have h2 : HasDerivAt (fun y : ℝ ↦ a * y * x' / Real.sinh (2 * a * t))
      (a * x' / Real.sinh (2 * a * t)) x := by
    have hid := ((hasDerivAt_id x).const_mul a).mul_const x'
    exact (hid.div_const (Real.sinh (2 * a * t))).congr_deriv (by simp)
  have harg : HasDerivAt
      (fun y : ℝ ↦ -(a / 2) * (y ^ 2 + x' ^ 2) * (Real.cosh (2 * a * t) / Real.sinh (2 * a * t)) +
        a * y * x' / Real.sinh (2 * a * t))
      (-a * (Real.cosh (2 * a * t) / Real.sinh (2 * a * t)) * x +
        a * x' / Real.sinh (2 * a * t)) x := by
    refine (((h1.const_mul (-(a / 2))).mul_const _).add h2).congr_deriv ?_
    ring
  exact (harg.exp.const_mul _).congr_deriv (by ring)

/-- Second spatial derivative of Mehler's heat kernel `K_a(t, x, x')` for `a > 0`, `t > 0`. -/
theorem mehlerHeatKernel_hasDerivAt_deriv_x {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (x x' : ℝ) :
    HasDerivAt (deriv fun y ↦ mehlerHeatKernel a t y x')
      (mehlerHeatKernel a t x x' *
        ((-a * (Real.cosh (2 * a * t) / Real.sinh (2 * a * t)) * x +
            a * x' / Real.sinh (2 * a * t)) ^ 2 -
          a * (Real.cosh (2 * a * t) / Real.sinh (2 * a * t)))) x := by
  have heq : (deriv fun y ↦ mehlerHeatKernel a t y x') = fun y ↦
      mehlerHeatKernel a t y x' *
        (-a * (Real.cosh (2 * a * t) / Real.sinh (2 * a * t)) * y +
          a * x' / Real.sinh (2 * a * t)) :=
    funext fun y ↦ (mehlerHeatKernel_hasDerivAt_x ha ht y x').deriv
  rw [heq]
  have hK := mehlerHeatKernel_hasDerivAt_x ha ht x x'
  have hL : HasDerivAt
      (fun y : ℝ ↦ -a * (Real.cosh (2 * a * t) / Real.sinh (2 * a * t)) * y +
        a * x' / Real.sinh (2 * a * t))
      (-a * (Real.cosh (2 * a * t) / Real.sinh (2 * a * t))) x := by
    simpa using ((hasDerivAt_id x).const_mul
      (-a * (Real.cosh (2 * a * t) / Real.sinh (2 * a * t)))).add_const
      (a * x' / Real.sinh (2 * a * t))
  refine (hK.mul hL).congr_deriv ?_
  ring

/-- Direct calculus verification that Mehler's heat kernel `(1.3)` satisfies the harmonic
oscillator heat equation `∂_t K_a = (∂_x² - a²x²) K_a` for all `a > 0`, `t > 0`, `x, x' ∈ ℝ`. -/
theorem mehlerHeatKernel_pde {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x x' : ℝ) :
    deriv (fun s ↦ mehlerHeatKernel a s x x') t =
      harmonicOscOpReal a (fun y ↦ mehlerHeatKernel a t y x') x := by
  rw [(mehlerHeatKernel_hasDerivAt_t ha ht x x').deriv, harmonicOscOpReal_apply,
    (mehlerHeatKernel_hasDerivAt_deriv_x ha ht x x').deriv]
  have hs : 0 < Real.sinh (2 * a * t) := sinh_pos_of_pos (by positivity)
  have hs_ne : Real.sinh (2 * a * t) ≠ 0 := hs.ne'
  field_simp [hs_ne]
  ring_nf
  rw [Real.cosh_sq (a * t * 2)]
  have hs_ne' : Real.sinh (a * t * 2) ≠ 0 := by convert hs_ne using 2; ring
  field_simp [hs_ne']
  ring

/-- Joint continuity of `(s, x') ↦ mehlerHeatKernel a s x x'` on `[t/2, 3t/2] × ℝ`. -/
theorem mehlerHeatKernel_continuousOn_t_x' {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ mehlerHeatKernel a p.1 x p.2)
      (Icc (t / 2) (3 * t / 2) ×ˢ univ) := by
  have hS : Continuous (fun p : ℝ × ℝ ↦ Real.sinh (2 * a * p.1)) :=
    Real.continuous_sinh.comp (by fun_prop)
  have hC : Continuous (fun p : ℝ × ℝ ↦ Real.cosh (2 * a * p.1)) :=
    Real.continuous_cosh.comp (by fun_prop)
  have hS_ne : ∀ p ∈ Icc (t / 2) (3 * t / 2) ×ˢ (univ : Set ℝ),
      Real.sinh (2 * a * p.1) ≠ 0 := fun p hp ↦
    (sinh_pos_of_pos (mul_pos (by positivity) (by linarith [hp.1.1]))).ne'
  simp only [mehlerHeatKernel_def]
  refine (ContinuousOn.div continuousOn_const (Real.continuous_sqrt.comp hS).continuousOn
    fun p hp ↦ (Real.sqrt_pos.mpr (sinh_pos_of_pos
      (mul_pos (by positivity) (by linarith [hp.1.1])))).ne').mul ?_
  refine Real.continuous_exp.comp_continuousOn (ContinuousOn.add ?_ ?_)
  · exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ -(a / 2) * (x ^ 2 + p.2 ^ 2)).continuousOn.mul
      (ContinuousOn.div hC.continuousOn hS.continuousOn hS_ne)
  · exact ContinuousOn.div (by fun_prop) hS.continuousOn hS_ne

/-- Joint continuity of `(x, x') ↦ mehlerHeatKernel a t x x'` for `a > 0`, `t > 0`. -/
theorem mehlerHeatKernel_continuous_xy {a t : ℝ} (_ha : 0 < a) (_ht : 0 < t) :
    Continuous (fun p : ℝ × ℝ ↦ mehlerHeatKernel a t p.1 p.2) := by
  simp only [mehlerHeatKernel_def]; fun_prop

/-- Joint continuity of `(x, x') ↦ ∂_x mehlerHeatKernel a t x x'` for `a > 0`, `t > 0`. -/
theorem mehlerHeatKernel_deriv_x_continuous {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun z ↦ mehlerHeatKernel a t z p.2) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun z ↦ mehlerHeatKernel a t z p.2) p.1) =
      fun p : ℝ × ℝ ↦ mehlerHeatKernel a t p.1 p.2 *
        (-a * (Real.cosh (2 * a * t) / Real.sinh (2 * a * t)) * p.1 +
          a * p.2 / Real.sinh (2 * a * t)) :=
    funext fun p ↦ (mehlerHeatKernel_hasDerivAt_x ha ht p.1 p.2).deriv
  rw [heq]; exact (mehlerHeatKernel_continuous_xy ha ht).mul (by fun_prop)

/-- Joint continuity of `(x, x') ↦ ∂_x² mehlerHeatKernel a t x x'` for `a > 0`, `t > 0`. -/
theorem mehlerHeatKernel_deriv_deriv_x_continuous {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (deriv fun z ↦ mehlerHeatKernel a t z p.2) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (deriv fun z ↦ mehlerHeatKernel a t z p.2) p.1) =
      fun p : ℝ × ℝ ↦ mehlerHeatKernel a t p.1 p.2 *
        ((-a * (Real.cosh (2 * a * t) / Real.sinh (2 * a * t)) * p.1 +
            a * p.2 / Real.sinh (2 * a * t)) ^ 2 -
          a * (Real.cosh (2 * a * t) / Real.sinh (2 * a * t))) :=
    funext fun p ↦ (mehlerHeatKernel_hasDerivAt_deriv_x ha ht p.1 p.2).deriv
  rw [heq]; exact (mehlerHeatKernel_continuous_xy ha ht).mul (by fun_prop)

/-- Parametric differentiation under an integral against a continuous compactly supported
function `u₀ : ℝ → ℝ`. -/
theorem hasDerivAt_integral_compactSupport
    {F F' : ℝ → ℝ → ℝ} {s₀ r : ℝ} (hr : 0 < r) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_supp : HasCompactSupport u₀)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (Icc (s₀ - r) (s₀ + r) ×ˢ tsupport u₀))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2)
      (Icc (s₀ - r) (s₀ + r) ×ˢ tsupport u₀))
    (hdiff : ∀ s ∈ Icc (s₀ - r) (s₀ + r), ∀ x' : ℝ,
      HasDerivAt (fun z ↦ F z x') (F' s x') s) :
    HasDerivAt (fun z ↦ ∫ x' : ℝ, F z x' * u₀ x')
      (∫ x' : ℝ, F' s₀ x' * u₀ x') s₀ := by
  let K := tsupport u₀
  let I := Icc (s₀ - r) (s₀ + r)
  have hK_comp : IsCompact K := hu₀_supp.isCompact
  have hK_meas : MeasurableSet K := hK_comp.measurableSet
  have hind (G : ℝ → ℝ → ℝ) (s : ℝ) :
      K.indicator (fun x' ↦ G s x' * u₀ x') = fun x' ↦ G s x' * u₀ x' := by
    ext x'
    by_cases hx : x' ∈ K
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  have hslice (G : ℝ → ℝ → ℝ) (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (I ×ˢ K))
      (s : ℝ) (hs : s ∈ I) : ContinuousOn (fun x' ↦ G s x' * u₀ x') K :=
    (hG.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x' hx' ↦ ⟨hs, hx'⟩).mul hu₀_cont.continuousOn
  have hs_nhds : I ∈ 𝓝 s₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hs₀ : s₀ ∈ I := ⟨by linarith, by linarith⟩
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (fun x' ↦ F s x' * u₀ x') volume := by
    refine Eventually.mono hs_nhds fun s hs ↦ ?_
    rw [← hind F s, aestronglyMeasurable_indicator_iff hK_meas]
    exact (hslice F hF_cont s hs).aestronglyMeasurable hK_meas
  have hF_int : Integrable (fun x' ↦ F s₀ x' * u₀ x') volume := by
    rw [← hind F s₀]
    exact ((hslice F hF_cont s₀ hs₀).integrableOn_compact hK_comp).integrable_indicator hK_meas
  have hF'_meas : AEStronglyMeasurable (fun x' ↦ F' s₀ x' * u₀ x') volume := by
    rw [← hind F' s₀, aestronglyMeasurable_indicator_iff hK_meas]
    exact (hslice F' hF'_cont s₀ hs₀).aestronglyMeasurable hK_meas
  have hIK : IsCompact (I ×ˢ K) := isCompact_Icc.prod hK_comp
  obtain ⟨M, hM⟩ := hIK.exists_bound_of_continuousOn
    (hF'_cont.mul (hu₀_cont.comp continuous_snd).continuousOn)
  let bound : ℝ → ℝ := K.indicator (fun _ ↦ max M 0)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const hK_comp.measure_lt_top.ne).integrable_indicator hK_meas
  have hbound : ∀ᵐ x' ∂volume, ∀ s ∈ I, ‖F' s x' * u₀ x'‖ ≤ bound x' := by
    refine Eventually.of_forall fun x' s hs ↦ ?_
    by_cases hx : x' ∈ K
    · simp only [bound, indicator_of_mem hx]
      exact (hM (s, x') ⟨hs, hx⟩).trans (le_max_left _ _)
    · simp [bound, hx, image_eq_zero_of_notMem_tsupport hx]
  have hdiff_ev : ∀ᵐ x' ∂volume, ∀ s ∈ I,
      HasDerivAt (fun z ↦ F z x' * u₀ x') (F' s x' * u₀ x') s :=
    Eventually.of_forall fun x' s hs ↦ (hdiff s hs x').mul_const (u₀ x')
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int hF'_meas
    hbound hbound_int hdiff_ev).2

/-- Continuity of a parametric integral against a continuous compactly supported function
`u₀ : ℝ → ℝ`. -/
theorem continuous_integral_compactSupport
    {G : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_supp : HasCompactSupport u₀)
    (hG_cont : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2)) :
    Continuous (fun x ↦ ∫ x' : ℝ, G x x' * u₀ x') := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let K := tsupport u₀
  have hK_comp : IsCompact K := hu₀_supp.isCompact
  have hK_meas : MeasurableSet K := hK_comp.measurableSet
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := x₀ - 1) (b := x₀ + 1)).prod
    hK_comp).exists_bound_of_continuousOn
    ((hG_cont.mul (hu₀_cont.comp continuous_snd)).continuousOn)
  let bound : ℝ → ℝ := K.indicator (fun _ ↦ max M 0)
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
    ((integrableOn_const hK_comp.measure_lt_top.ne).integrable_indicator hK_meas) ?_
  · refine Eventually.of_forall fun x ↦ ?_
    exact ((hG_cont.comp (continuous_const.prodMk continuous_id)).mul hu₀_cont).aestronglyMeasurable
  · refine Eventually.mono (Icc_mem_nhds (a := x₀ - 1) (b := x₀ + 1)
        (by linarith) (by linarith)) fun x hx ↦
      Eventually.of_forall fun x' ↦ ?_
    by_cases hx' : x' ∈ K
    · simp only [bound, indicator_of_mem hx']
      exact (hM (x, x') ⟨hx, hx'⟩).trans (le_max_left _ _)
    · simp [bound, hx', image_eq_zero_of_notMem_tsupport hx']
  · exact Eventually.of_forall fun x' ↦
      ((hG_cont.comp (continuous_id.prodMk continuous_const)).mul_const
        (u₀ x')).continuousAt

end Papers.arxiv_1209_5572

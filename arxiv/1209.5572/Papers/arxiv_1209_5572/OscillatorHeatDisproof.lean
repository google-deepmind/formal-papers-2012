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

public import Papers.arxiv_1209_5572.MehlerKernel

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Ground-State Wave Intertwining and Case 1 Disproof of Literal `(4.4)`

This module formalizes two targeted results from Section 4 of Mohameden and Moustapha
(`arXiv:1209.5572v1`) for the one-dimensional harmonic oscillator `Lᵃ = ∂ₓ² - a²x²` under
standard Lean axioms:

1. The ground-state wave-intertwining verification `(4.2)` for the standing mode
   `v(t, x) = (sin(t √a) / √a) exp(-a x² / 2)` (`intertwiningT_wave_groundState`).
2. The Case 1 counterexample (`theorem_4_2_literal_disproof`) showing that the misprinted literal
   `(4.4)` kernel `literalHeatKernel44` in Theorem 4.2 (missing the minus sign in `-a(...)`) does
   not satisfy the harmonic oscillator heat equation `(HLᵃ)` even for `a = 1` and smooth
   compactly supported nonnegative initial data `u₀ ∈ C₀^∞(ℝ)`.

## Main declarations

* `Papers.arxiv_1209_5572.intertwiningT_wave_groundState`: verification of the standing-mode
  wave equation `∂_t² v = Lᵃ v`, initial conditions, closed-form intertwined image `T v`, and
  transport equation `∂_t² V = ∂_X V`.
* `Papers.arxiv_1209_5572.theorem_4_2_literal_disproof`: disproof of the literal `(4.4)`
  formula `literalHeatKernel44` as a solution kernel to `(HLᵃ)`.

## Source correspondence

* `main.tex` (`arXiv:1209.5572v1`):
  - `(4.2)`: `intertwiningT_wave_groundState`.
  - Theorem 4.2, literal `(4.4)`: `theorem_4_2_literal_disproof`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

namespace Papers.arxiv_1209_5572

/-! ### 1. Ground-State Wave-Intertwining Verification `(4.2)` -/

/-- Ground-state wave-intertwining sanity theorem `(4.2)`: for `a > 0` and `|σ| = 1`, the
harmonic oscillator standing mode `v(t, x) = (sin(t √a) / √a) exp(-a x² / 2)` solves
`∂_t² v = Lᵃ v` with `v(0, x) = 0`, `∂_t v(0, x) = exp(-a x² / 2)`, and its intertwined image
`V(t, X) = T(v(t, ·))(X)` has the closed form `(sin(t √a) / √a / √(2a)) exp(-a X)` solving
`∂_t² V = ∂_X V`. -/
theorem intertwiningT_wave_groundState {a σ : ℝ} (ha : 0 < a) (hσ : |σ| = 1) :
    let v : ℝ → ℝ → ℝ := fun t x ↦ (Real.sin (t * Real.sqrt a) / Real.sqrt a) *
      Real.exp (-a * x ^ 2 / 2)
    let V : ℝ → ℝ → ℂ := fun t X ↦ intertwiningT a σ (fun x ↦ (v t x : ℂ)) X
    (∀ t x : ℝ, deriv (deriv fun s ↦ v s x) t = harmonicOscOpReal a (fun y ↦ v t y) x) ∧
    (∀ x : ℝ, v 0 x = 0) ∧
    (∀ x : ℝ, deriv (fun s ↦ v s x) 0 = Real.exp (-a * x ^ 2 / 2)) ∧
    (∀ t X : ℝ,
      V t X = ((Real.sin (t * Real.sqrt a) / Real.sqrt a / Real.sqrt (2 * a) *
        Real.exp (-a * X) : ℝ) : ℂ)) ∧
    (∀ t X : ℝ, deriv (deriv fun s ↦ V s X) t = diracOp (fun Y ↦ V t Y) X) := by
  intro v V
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsa2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hv_t : ∀ t x : ℝ, HasDerivAt (fun s ↦ v s x)
      (Real.cos (t * Real.sqrt a) * Real.exp (-a * x ^ 2 / 2)) t := fun t x ↦ by
    have h1 : HasDerivAt (fun s ↦ s * Real.sqrt a) (Real.sqrt a) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.sqrt a)
    exact ((((Real.hasDerivAt_sin (t * Real.sqrt a)).comp t h1).div_const
      (Real.sqrt a)).mul_const (Real.exp (-a * x ^ 2 / 2))).congr_deriv
      (by field_simp [hsa.ne'])
  have hv_tt : ∀ t x : ℝ, HasDerivAt (deriv fun s ↦ v s x) (-a * v t x) t := fun t x ↦ by
    rw [show (deriv fun s ↦ v s x) = fun s ↦
        Real.cos (s * Real.sqrt a) * Real.exp (-a * x ^ 2 / 2) from
      funext fun s ↦ (hv_t s x).deriv]
    have h1 : HasDerivAt (fun s ↦ s * Real.sqrt a) (Real.sqrt a) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.sqrt a)
    refine (((Real.hasDerivAt_cos (t * Real.sqrt a)).comp t h1).mul_const _).congr_deriv ?_
    dsimp only [v]; field_simp [hsa.ne']; rw [hsa2]; ring
  have hexp_x : ∀ y : ℝ, HasDerivAt (fun z ↦ Real.exp (-a * z ^ 2 / 2))
      (-a * y * Real.exp (-a * y ^ 2 / 2)) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ -a * z ^ 2 / 2) (-a * y) y := by
      simpa using (((hasDerivAt_pow 2 y).const_mul (-a)).div_const 2).congr_deriv (by ring)
    exact h1.exp.congr_deriv (by ring)
  have hexp_xx : ∀ x : ℝ, HasDerivAt (deriv fun z ↦ Real.exp (-a * z ^ 2 / 2))
      ((a ^ 2 * x ^ 2 - a) * Real.exp (-a * x ^ 2 / 2)) x := fun x ↦ by
    rw [show (deriv fun z ↦ Real.exp (-a * z ^ 2 / 2)) = fun z ↦
        -a * z * Real.exp (-a * z ^ 2 / 2) from funext fun z ↦ (hexp_x z).deriv]
    exact (((hasDerivAt_id x).const_mul (-a)).mul (hexp_x x)).congr_deriv (by simp; ring)
  have hV_eq : ∀ t X : ℝ,
      V t X = ((Real.sin (t * Real.sqrt a) / Real.sqrt a / Real.sqrt (2 * a) *
        Real.exp (-a * X) : ℝ) : ℂ) := fun t X ↦ by
    dsimp only [V, v]
    rw [intertwiningT_apply, fourierPaper_apply]
    have hrew : (fun x : ℝ ↦
        Complex.exp (-(Complex.I * (x : ℂ) * ((σ * Real.exp (-2 * a * X) : ℝ) : ℂ))) *
          (Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) *
            (((Real.sin (t * Real.sqrt a) / Real.sqrt a *
              Real.exp (-a * x ^ 2 / 2) : ℝ) : ℂ)))) =
        fun x : ℝ ↦ ((Real.sin (t * Real.sqrt a) / Real.sqrt a : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (-(σ * Real.exp (-2 * a * X) : ℝ) : ℂ) * (x : ℂ)) *
            Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) := by
      funext x
      have hexp : Complex.exp (-(a * x ^ 2 / 2 : ℝ) : ℂ) *
          ((Real.exp (-a * x ^ 2 / 2) : ℝ) : ℂ) = Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      have hcm : ∀ A B C D : ℂ, A * (B * (C * D)) = C * (A * (B * D)) := fun _ _ _ _ ↦ by ring
      rw [Complex.ofReal_mul (Real.sin (t * Real.sqrt a) / Real.sqrt a), hcm, hexp]
      congr 3; push_cast; ring
    rw [hrew, integral_const_mul, fourierIntegral_gaussian (b := (a : ℂ)) (by simpa using ha)]
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
    have hpi_a : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (div_pos Real.pi_pos ha).le, ← Real.sqrt_eq_rpow]
    have hpref : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / a) =
        (Real.sqrt (2 * a))⁻¹ := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
      have h1 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have h2 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [h1, h2, hsa.ne']
    have hexp_cancel :
        Complex.exp ((Real.exp (-4 * a * X) / (4 * a) - a * X : ℝ) : ℂ) *
          Complex.exp (-(-(σ * Real.exp (-2 * a * X) : ℝ) : ℂ) ^ 2 / (4 * (a : ℂ))) =
        ((Real.exp (-a * X) : ℝ) : ℂ) := by
      have hsq : Real.exp (-2 * a * X) ^ 2 = Real.exp (-4 * a * X) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hreal : Real.exp (-4 * a * X) / (4 * a) - a * X +
          -(σ * Real.exp (-2 * a * X)) ^ 2 / (4 * a) = -a * X := by
        rw [mul_pow, hσ2, one_mul, hsq]; ring
      rw [← Complex.exp_add, Complex.ofReal_exp, ← hreal]
      congr 1; push_cast; ring
    rw [hpi_a]
    calc
      Complex.exp ((Real.exp (-4 * a * X) / (4 * a) - a * X : ℝ) : ℂ) *
          (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
            (((Real.sin (t * Real.sqrt a) / Real.sqrt a : ℝ) : ℂ) *
              (((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
                Complex.exp (-(-(σ * Real.exp (-2 * a * X) : ℝ) : ℂ) ^ 2 / (4 * (a : ℂ))))))
          = ((Real.sin (t * Real.sqrt a) / Real.sqrt a : ℝ) : ℂ) *
              (((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
              (Complex.exp ((Real.exp (-4 * a * X) / (4 * a) - a * X : ℝ) : ℂ) *
                Complex.exp
                  (-(-(σ * Real.exp (-2 * a * X) : ℝ) : ℂ) ^ 2 / (4 * (a : ℂ)))) := by
            push_cast; ring
      _ = ((Real.sin (t * Real.sqrt a) / Real.sqrt a / Real.sqrt (2 * a) *
            Real.exp (-a * X) : ℝ) : ℂ) := by rw [hpref, hexp_cancel]; push_cast; ring
  refine ⟨?_, ?_, ?_, hV_eq, ?_⟩
  · intro t x
    rw [(hv_tt t x).deriv, harmonicOscOpReal_apply,
      show (deriv fun y ↦ v t y) = fun y ↦ (Real.sin (t * Real.sqrt a) / Real.sqrt a) *
        deriv (fun z ↦ Real.exp (-a * z ^ 2 / 2)) y from
      funext fun y ↦ by rw [((hexp_x y).const_mul _).deriv, (hexp_x y).deriv],
      ((hexp_xx x).const_mul _).deriv]
    dsimp only [v]; ring
  · intro x; dsimp only [v]; simp
  · intro x; rw [(hv_t 0 x).deriv]; simp
  · intro t X
    have hV_t : ∀ s : ℝ, HasDerivAt (fun r ↦ V r X)
        ((Real.cos (s * Real.sqrt a) / Real.sqrt (2 * a) * Real.exp (-a * X) : ℝ) : ℂ) s := by
      intro s
      rw [show (fun r ↦ V r X) = fun r ↦ ((Real.sin (r * Real.sqrt a) / Real.sqrt a /
        Real.sqrt (2 * a) * Real.exp (-a * X) : ℝ) : ℂ) from funext fun r ↦ hV_eq r X]
      have h1 : HasDerivAt (fun r ↦ r * Real.sqrt a) (Real.sqrt a) s := by
        simpa using (hasDerivAt_id s).mul_const (Real.sqrt a)
      exact (((((Real.hasDerivAt_sin (s * Real.sqrt a)).comp s h1).div_const
        (Real.sqrt a)).div_const (Real.sqrt (2 * a))).mul_const
        (Real.exp (-a * X)) |>.congr_deriv (by field_simp [hsa.ne'])).ofReal_comp
    have hV_tt : HasDerivAt (deriv fun s ↦ V s X)
        (((-a * (Real.sin (t * Real.sqrt a) / Real.sqrt a / Real.sqrt (2 * a) *
          Real.exp (-a * X)) : ℝ) : ℂ)) t := by
      rw [show (deriv fun s ↦ V s X) = fun s ↦
          ((Real.cos (s * Real.sqrt a) / Real.sqrt (2 * a) * Real.exp (-a * X) : ℝ) : ℂ) from
        funext fun s ↦ (hV_t s).deriv]
      have h1 : HasDerivAt (fun s ↦ s * Real.sqrt a) (Real.sqrt a) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.sqrt a)
      exact (((((Real.hasDerivAt_cos (t * Real.sqrt a)).comp t h1).div_const
        (Real.sqrt (2 * a))).mul_const (Real.exp (-a * X))).congr_deriv
        (by field_simp [hsa.ne']; rw [hsa2]; ring)).ofReal_comp
    have hV_X : HasDerivAt (fun Y ↦ V t Y)
        (((-a * (Real.sin (t * Real.sqrt a) / Real.sqrt a / Real.sqrt (2 * a) *
          Real.exp (-a * X)) : ℝ) : ℂ)) X := by
      rw [show (fun Y ↦ V t Y) = fun Y ↦ ((Real.sin (t * Real.sqrt a) / Real.sqrt a /
        Real.sqrt (2 * a) * Real.exp (-a * Y) : ℝ) : ℂ) from funext fun Y ↦ hV_eq t Y]
      have h1 : HasDerivAt (fun Y : ℝ ↦ -a * Y) (-a) X := by
        simpa using (hasDerivAt_id X).const_mul (-a)
      exact ((h1.exp.const_mul _).congr_deriv (by ring)).ofReal_comp
    rw [hV_tt.deriv, diracOp_apply, hV_X.deriv]

/-! ### 2. Case 1 Disproof of the Misprinted Literal `(4.4)` Formula in Theorem 4.2 -/

private lemma hasDerivAt_literal44_t {s x' : ℝ} (hs : 0 < s) :
    let D := fun t : ℝ ↦ Real.exp (2 * t) - Real.exp (-2 * t)
    HasDerivAt (fun t ↦ literalHeatKernel44 1 t 0 x')
      (literalHeatKernel44 1 s 0 x' *
        (-(Real.exp (2 * s) + Real.exp (-2 * s)) / D s -
          4 * Real.exp (4 * s) * x' ^ 2 / (Real.exp (4 * s) - 1) ^ 2)) s := by
  intro D
  have hD_pos : ∀ {t : ℝ}, 0 < t → 0 < D t := fun {t} ht ↦ by
    dsimp only [D]
    linarith [Real.exp_lt_exp.mpr (by linarith : -2 * t < 2 * t)]
  have h4_pos : ∀ {t : ℝ}, 0 < t → 0 < Real.exp (4 * t) - 1 := fun {t} ht ↦ by
    linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < 4 * t)]
  have hrew : ∀ {t : ℝ}, 0 < t → literalHeatKernel44 1 t 0 x' =
      Real.sqrt (2 / Real.pi) * (Real.sqrt (D t))⁻¹ *
        Real.exp (((Real.exp (4 * t) - 1)⁻¹ - 1 / 2) * x' ^ 2) := by
    intro t ht
    rw [literalHeatKernel44_def]
    simp only [one_mul, mul_one, mul_zero, zero_sub, neg_mul, zero_pow two_ne_zero]
    rw [show -(2 * t) = -2 * t by ring, Real.rpow_neg (hD_pos ht).le, ← Real.sqrt_eq_rpow]
    congr 2
    have h1 : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (2 * t) = (Real.exp (-2 * t))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have h2a : Real.exp (-2 * t) ^ 2 = Real.exp (-4 * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (4 * t) = (Real.exp (-2 * t) ^ 2)⁻¹ := by
      rw [h2a, ← Real.exp_neg]; congr 1; ring
    have h4 : Real.exp (-2 * t) ≠ 0 := (Real.exp_pos _).ne'
    have h5 : D t ≠ 0 := (hD_pos ht).ne'
    have h6 : Real.exp (4 * t) - 1 ≠ 0 := (h4_pos ht).ne'
    have h7 : (Real.exp (-2 * t))⁻¹ - Real.exp (-2 * t) ≠ 0 := by
      rw [← h2]; exact h5
    have h8 : (Real.exp (-2 * t) ^ 2)⁻¹ - 1 ≠ 0 := by
      rw [← h3]; exact h6
    rw [show (-(Real.exp (-t) * x')) ^ 2 = (Real.exp (-t) * Real.exp (-t)) * x' ^ 2 by ring, h1]
    change Real.exp (-2 * t) * x' ^ 2 / D t + 1 / 2 * -(x' ^ 2) =
      ((Real.exp (4 * t) - 1)⁻¹ - 1 / 2) * x' ^ 2
    dsimp only [D]
    rw [h2, h3]
    field_simp [h4, h7, h8]
    ring
  have hD_deriv : HasDerivAt D (2 * (Real.exp (2 * s) + Real.exp (-2 * s))) s := by
    have ht2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
      simpa using (hasDerivAt_id s).const_mul 2
    have htn2 : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) s := by
      simpa using (hasDerivAt_id s).const_mul (-2)
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (2 * Real.exp (2 * s)) s :=
      ((Real.hasDerivAt_exp (2 * s)).comp s ht2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * s)) s :=
      ((Real.hasDerivAt_exp (-2 * s)).comp s htn2).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hsqrtD : HasDerivAt (fun t ↦ (Real.sqrt (D t))⁻¹)
      (-((Real.exp (2 * s) + Real.exp (-2 * s)) / (Real.sqrt (D s) * D s))) s := by
    have hs1 : HasDerivAt (fun t ↦ Real.sqrt (D t))
        ((Real.exp (2 * s) + Real.exp (-2 * s)) / Real.sqrt (D s)) s := by
      refine (hD_deriv.sqrt (hD_pos hs).ne').congr_deriv ?_
      have hr : Real.sqrt (D s) ≠ 0 := (Real.sqrt_pos.mpr (hD_pos hs)).ne'
      field_simp [hr]
    have hr : Real.sqrt (D s) ≠ 0 := (Real.sqrt_pos.mpr (hD_pos hs)).ne'
    refine (hs1.inv hr).congr_deriv ?_
    rw [Real.sq_sqrt (hD_pos hs).le]
    field_simp [hr, (hD_pos hs).ne']
  have hexp_deriv : HasDerivAt
      (fun t ↦ Real.exp (((Real.exp (4 * t) - 1)⁻¹ - 1 / 2) * x' ^ 2))
      (Real.exp (((Real.exp (4 * s) - 1)⁻¹ - 1 / 2) * x' ^ 2) *
        (-(4 * Real.exp (4 * s) * x' ^ 2 / (Real.exp (4 * s) - 1) ^ 2))) s := by
    have ht4 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 s := by
      simpa using (hasDerivAt_id s).const_mul 4
    have h4 : HasDerivAt (fun t : ℝ ↦ Real.exp (4 * t) - 1) (4 * Real.exp (4 * s)) s :=
      (((Real.hasDerivAt_exp (4 * s)).comp s ht4).sub_const 1).congr_deriv (by ring)
    have hinv : HasDerivAt (fun t : ℝ ↦ (Real.exp (4 * t) - 1)⁻¹ - 1 / 2)
        (-(4 * Real.exp (4 * s)) / (Real.exp (4 * s) - 1) ^ 2) s :=
      (h4.inv (h4_pos hs).ne').sub_const (1 / 2 : ℝ)
    have harg : HasDerivAt (fun t : ℝ ↦ ((Real.exp (4 * t) - 1)⁻¹ - 1 / 2) * x' ^ 2)
        (-(4 * Real.exp (4 * s)) / (Real.exp (4 * s) - 1) ^ 2 * x' ^ 2) s :=
      hinv.mul_const (x' ^ 2)
    exact harg.exp.congr_deriv (by ring)
  have hprod := (hsqrtD.const_mul (Real.sqrt (2 / Real.pi))).mul hexp_deriv
  refine (hprod.congr_of_eventuallyEq
    (Eventually.mono (isOpen_Ioi.mem_nhds hs) fun t ht ↦ hrew ht)).congr_deriv ?_
  rw [hrew hs]
  have hr : Real.sqrt (D s) ≠ 0 := (Real.sqrt_pos.mpr (hD_pos hs)).ne'
  have hd : D s ≠ 0 := (hD_pos hs).ne'
  field_simp [hr, hd]
  ring

private lemma hasDerivAt_literal44_x {y x' : ℝ} :
    let d := Real.exp 2 - Real.exp (-2)
    let g₁ := fun z : ℝ ↦ 2 * Real.exp 1 * (Real.exp 1 * z - Real.exp (-1) * x') / d + z
    HasDerivAt (fun z ↦ literalHeatKernel44 1 1 z x')
      (literalHeatKernel44 1 1 y x' * g₁ y) y := by
  intro d g₁
  let c := Real.sqrt (2 / Real.pi) * d ^ (-(1 / 2 : ℝ))
  have heq : (fun z ↦ literalHeatKernel44 1 1 z x') = fun z ↦
      c * Real.exp ((Real.exp 1 * z - Real.exp (-1) * x') ^ 2 / d +
        1 / 2 * (z ^ 2 - x' ^ 2)) := by
    ext z; simp [literalHeatKernel44_def, c, d]
  have hl : HasDerivAt (fun z : ℝ ↦ Real.exp 1 * z - Real.exp (-1) * x') (Real.exp 1) y := by
    simpa using ((hasDerivAt_id y).const_mul (Real.exp 1)).sub_const (Real.exp (-1) * x')
  have hq1 : HasDerivAt (fun z : ℝ ↦ (Real.exp 1 * z - Real.exp (-1) * x') ^ 2 / d)
      (2 * (Real.exp 1 * y - Real.exp (-1) * x') * Real.exp 1 / d) y := by
    simpa using ((hl.pow 2).div_const d)
  have hq2 : HasDerivAt (fun z : ℝ ↦ 1 / 2 * (z ^ 2 - x' ^ 2)) y y := by
    simpa using (((hasDerivAt_pow 2 y).sub_const (x' ^ 2)).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)
  have harg : HasDerivAt
      (fun z : ℝ ↦ (Real.exp 1 * z - Real.exp (-1) * x') ^ 2 / d + 1 / 2 * (z ^ 2 - x' ^ 2))
      (2 * (Real.exp 1 * y - Real.exp (-1) * x') * Real.exp 1 / d + y) y := hq1.add hq2
  have hk := harg.exp.const_mul c
  rw [← heq] at hk
  refine hk.congr_deriv ?_
  rw [← mul_assoc, ← congrFun heq y]
  dsimp only [g₁]
  ring

private lemma hasDerivAt_deriv_literal44_x {y x' : ℝ} :
    let d := Real.exp 2 - Real.exp (-2)
    let g₁ := fun z : ℝ ↦ 2 * Real.exp 1 * (Real.exp 1 * z - Real.exp (-1) * x') / d + z
    let g₂ := 2 * Real.exp 2 / d + 1
    HasDerivAt (deriv fun z ↦ literalHeatKernel44 1 1 z x')
      (literalHeatKernel44 1 1 y x' * (g₁ y ^ 2 + g₂)) y := by
  intro d g₁ g₂
  have heq : (deriv fun z ↦ literalHeatKernel44 1 1 z x') =
      fun z ↦ literalHeatKernel44 1 1 z x' * g₁ z :=
    funext fun z ↦ (@hasDerivAt_literal44_x z x').deriv
  rw [heq]
  have hg1 : HasDerivAt g₁ g₂ y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ Real.exp 1 * z - Real.exp (-1) * x') (Real.exp 1) y := by
      simpa using ((hasDerivAt_id y).const_mul (Real.exp 1)).sub_const (Real.exp (-1) * x')
    have h2 : HasDerivAt g₁ (2 * Real.exp 1 * Real.exp 1 / d + 1) y :=
      ((h1.const_mul (2 * Real.exp 1)).div_const d).add (hasDerivAt_id y)
    refine h2.congr_deriv ?_
    have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; ring_nf
    dsimp only [g₂]; rw [mul_assoc 2, hexp2]
  exact (@hasDerivAt_literal44_x y x' |>.mul hg1).congr_deriv (by ring)

/-- **Case 1 Disproof of Literal `(4.4)` in Theorem 4.2**: The literal misprinted kernel
`literalHeatKernel44` in `(4.4)` fails to solve the harmonic oscillator heat equation `(HLᵃ)`
even for `a = 1` and smooth compactly supported nonnegative initial data `u₀ ∈ C₀^∞(ℝ)`. -/
theorem theorem_4_2_literal_disproof :
    ¬ (∀ (a : ℝ), 0 < a → ∀ u₀ : ℝ → ℝ, ContDiff ℝ ∞ u₀ → HasCompactSupport u₀ →
      IsHeatOscSol a u₀ (fun t x ↦ ∫ x' : ℝ, literalHeatKernel44 a t x x' * u₀ x')) := by
  intro h
  let u₀B : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let u₀ : ℝ → ℝ := u₀B
  have hu₀_cont : Continuous u₀ := u₀B.continuous
  have hu₀_cd : ContDiff ℝ ∞ u₀ := u₀B.contDiff
  have hu₀_supp : HasCompactSupport u₀ := u₀B.hasCompactSupport
  have hsol := h 1 one_pos u₀ hu₀_cd hu₀_supp
  have hpde := (isHeatOscSol_iff 1 u₀ _).mp hsol |>.2.1 1 one_pos 0
  let D : ℝ → ℝ := fun t ↦ Real.exp (2 * t) - Real.exp (-2 * t)
  have hD_pos : ∀ {t : ℝ}, 0 < t → 0 < D t := fun {t} ht ↦ by
    dsimp only [D]; linarith [Real.exp_lt_exp.mpr (by linarith : -2 * t < 2 * t)]
  have h4_pos : ∀ {t : ℝ}, 0 < t → 0 < Real.exp (4 * t) - 1 := fun {t} ht ↦ by
    linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < 4 * t)]
  let Ft' : ℝ → ℝ → ℝ := fun t x' ↦ literalHeatKernel44 1 t 0 x' *
    (-(Real.exp (2 * t) + Real.exp (-2 * t)) / D t -
      4 * Real.exp (4 * t) * x' ^ 2 / (Real.exp (4 * t) - 1) ^ 2)
  have hD_cont : Continuous fun p : ℝ × ℝ ↦ D p.1 := by dsimp only [D]; fun_prop
  have hF_t_cont : ContinuousOn (fun p : ℝ × ℝ ↦ literalHeatKernel44 1 p.1 0 p.2)
      (Icc (1 / 2) (3 / 2) ×ˢ tsupport u₀) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ 1 * Real.sqrt (2 / Real.pi) *
        (D p.1) ^ (-(1 / 2 : ℝ)) * Real.exp ((Real.exp (1 * p.1) * 0 -
          Real.exp (-1 * p.1) * p.2) ^ 2 / D p.1 + 1 / 2 * (0 ^ 2 - p.2 ^ 2)))
        (Icc (1 / 2) (3 / 2) ×ˢ tsupport u₀) := by
      refine (continuousOn_const.mul (hD_cont.continuousOn.rpow_const fun p hp ↦
        Or.inl (hD_pos (by linarith [hp.1.1])).ne')).mul
          (Real.continuous_exp.comp_continuousOn ?_)
      refine ContinuousOn.add ?_ (by fun_prop)
      exact ContinuousOn.div (by fun_prop) hD_cont.continuousOn fun p hp ↦
        (hD_pos (by linarith [hp.1.1])).ne'
    simpa [literalHeatKernel44_def, D] using hcont
  have hFt'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ft' p.1 p.2)
      (Icc (1 / 2) (3 / 2) ×ˢ tsupport u₀) := by
    refine hF_t_cont.mul (ContinuousOn.sub ?_ ?_)
    · exact ContinuousOn.div (by fun_prop) hD_cont.continuousOn fun p hp ↦
        (hD_pos (by linarith [hp.1.1])).ne'
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦
        pow_ne_zero 2 (h4_pos (by linarith [hp.1.1])).ne'
  have hderiv_t : HasDerivAt (fun s ↦ ∫ x' : ℝ, literalHeatKernel44 1 s 0 x' * u₀ x')
      (∫ x' : ℝ, Ft' 1 x' * u₀ x') 1 := by
    refine hasDerivAt_integral_compactSupport (r := 1 / 2) (by norm_num) hu₀_cont hu₀_supp
      (by convert hF_t_cont using 2; norm_num)
      (by convert hFt'_cont using 2; norm_num)
      fun s hs x' ↦ hasDerivAt_literal44_t (by linarith [hs.1])
  let d := Real.exp 2 - Real.exp (-2)
  let g₁ : ℝ → ℝ → ℝ := fun z x' ↦
    2 * Real.exp 1 * (Real.exp 1 * z - Real.exp (-1) * x') / d + z
  let g₂ : ℝ := 2 * Real.exp 2 / d + 1
  let Fx' : ℝ → ℝ → ℝ := fun z x' ↦ literalHeatKernel44 1 1 z x' * g₁ z x'
  let Fxx' : ℝ → ℝ → ℝ := fun z x' ↦ literalHeatKernel44 1 1 z x' * (g₁ z x' ^ 2 + g₂)
  have hK11_cont : Continuous (fun p : ℝ × ℝ ↦ literalHeatKernel44 1 1 p.1 p.2) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ 1 * Real.sqrt (2 / Real.pi) *
        d ^ (-(1 / 2 : ℝ)) * Real.exp ((Real.exp (1 * 1) * p.1 -
          Real.exp (-1 * 1) * p.2) ^ 2 / d + 1 / 2 * (p.1 ^ 2 - p.2 ^ 2))) := by fun_prop
    simpa [literalHeatKernel44_def, d] using hcont
  have hFx'_cont : Continuous (fun p : ℝ × ℝ ↦ Fx' p.1 p.2) := by
    dsimp only [Fx', g₁]; exact hK11_cont.mul (by fun_prop)
  have hFxx'_cont : Continuous (fun p : ℝ × ℝ ↦ Fxx' p.1 p.2) := by
    dsimp only [Fxx', g₁, g₂]; exact hK11_cont.mul (by fun_prop)
  have hderiv_y : ∀ y : ℝ, HasDerivAt
      (fun z ↦ ∫ x' : ℝ, literalHeatKernel44 1 1 z x' * u₀ x')
      (∫ x' : ℝ, Fx' y x' * u₀ x') y := fun y ↦
    hasDerivAt_integral_compactSupport one_pos hu₀_cont hu₀_supp
      hK11_cont.continuousOn hFx'_cont.continuousOn fun s _ x' ↦ hasDerivAt_literal44_x
  have hderiv_yy : HasDerivAt
      (deriv fun z ↦ ∫ x' : ℝ, literalHeatKernel44 1 1 z x' * u₀ x')
      (∫ x' : ℝ, Fxx' 0 x' * u₀ x') 0 := by
    have heq : (deriv fun z ↦ ∫ x' : ℝ, literalHeatKernel44 1 1 z x' * u₀ x') =
        fun z ↦ ∫ x' : ℝ, Fx' z x' * u₀ x' := funext fun z ↦ (hderiv_y z).deriv
    rw [heq]
    refine hasDerivAt_integral_compactSupport one_pos hu₀_cont hu₀_supp
      hFx'_cont.continuousOn hFxx'_cont.continuousOn fun s _ x' ↦ ?_
    have hdx := @hasDerivAt_deriv_literal44_x s x'
    have hfun : (deriv fun z ↦ literalHeatKernel44 1 1 z x') = fun z ↦ Fx' z x' :=
      funext fun z ↦ (@hasDerivAt_literal44_x z x').deriv
    rw [hfun] at hdx
    exact hdx
  have hK0_pos : ∀ x' : ℝ, 0 < literalHeatKernel44 1 1 0 x' := fun x' ↦ by
    rw [literalHeatKernel44_def, one_mul, one_mul]
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos))
      (Real.rpow_pos_of_pos (by simp) _)) (Real.exp_pos _)
  have hu₀_zero : u₀ 0 = 1 := u₀B.one_of_mem_closedBall (by simp [u₀B])
  have hfac_neg : ∀ x' : ℝ, -(Real.exp (2 * 1) + Real.exp (-2 * 1)) / D 1 -
      4 * Real.exp (4 * 1) * x' ^ 2 / (Real.exp (4 * 1) - 1) ^ 2 < 0 := fun x' ↦ by
    rw [neg_div]
    have h1 : 0 < (Real.exp (2 * 1) + Real.exp (-2 * 1)) / D 1 :=
      div_pos (by positivity) (hD_pos one_pos)
    have h2 : 0 ≤ 4 * Real.exp (4 * 1) * x' ^ 2 / (Real.exp (4 * 1) - 1) ^ 2 := by positivity
    linarith
  have hLHS_neg : deriv (fun s ↦ ∫ x' : ℝ, literalHeatKernel44 1 s 0 x' * u₀ x') 1 < 0 := by
    rw [hderiv_t.deriv]
    have hcont : Continuous (fun x' ↦ -(Ft' 1 x' * u₀ x')) := by
      have hc1 : Continuous (fun x' ↦ literalHeatKernel44 1 1 0 x') :=
        hK11_cont.comp (continuous_const.prodMk continuous_id)
      have hc2 : Continuous (fun x' ↦ Ft' 1 x') := hc1.mul (by fun_prop)
      exact (hc2.mul hu₀_cont).neg
    have hpos_int : 0 < ∫ x' : ℝ, -(Ft' 1 x' * u₀ x') := by
      refine integral_pos_of_integrable_nonneg_ne_zero hcont ?_ ?_ (x := 0) ?_
      · exact hcont.integrable_of_hasCompactSupport ((hu₀_supp.mul_left).neg)
      · intro x'
        exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hK0_pos x').le (hfac_neg x').le) u₀B.nonneg)
      · dsimp only [Ft']
        rw [hu₀_zero, mul_one]
        exact ne_of_gt (neg_pos.mpr (mul_neg_of_pos_of_neg (hK0_pos 0) (hfac_neg 0)))
    rw [integral_neg] at hpos_int
    linarith
  have hRHS_pos : 0 < harmonicOscOpReal 1
      (fun y ↦ ∫ x' : ℝ, literalHeatKernel44 1 1 y x' * u₀ x') 0 := by
    rw [harmonicOscOpReal_apply, one_pow, zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero,
      hderiv_yy.deriv]
    have hcont : Continuous (fun x' ↦ Fxx' 0 x' * u₀ x') :=
      (hFxx'_cont.comp (continuous_const.prodMk continuous_id)).mul hu₀_cont
    have hg2 : 0 < g₂ := by
      dsimp only [g₂, d]
      exact add_pos (div_pos (by positivity) (by simp)) one_pos
    refine integral_pos_of_integrable_nonneg_ne_zero hcont
      (hcont.integrable_of_hasCompactSupport hu₀_supp.mul_left) ?_ (x := 0) ?_
    · intro x'
      exact mul_nonneg (mul_nonneg (hK0_pos x').le (by positivity)) u₀B.nonneg
    · dsimp only [Fxx']
      rw [hu₀_zero, mul_one]
      exact (mul_pos (hK0_pos 0) (by positivity)).ne'
  linarith

end Papers.arxiv_1209_5572

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Crowley, "Two New Zeta Constants:
   Fractal String, Continued Fraction, and Hypergeometric Aspects of the Riemann Zeta Function",
   arXiv:1207.1126v1, https://arxiv.org/abs/1207.1126v1. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
public import Papers.arxiv_1207_1126.HypergeometricFoundations

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Analytic Continuation of Generalized Hypergeometric Polylogarithms and Zeta Series

This module formalizes Section 3.1 and the first half of Section 3.2 of Stephen Crowley's preprint
*Two New Zeta Constants: Fractal String, Continued Fraction, and Hypergeometric Aspects of the
Riemann Zeta Function* (`arXiv:1207.1126v1`).

## Main declarations

- **Gauss's `₂F₁` connection formula and summation (Section 3.1)**:
  `Papers.arxiv_1207_1126.ordinaryHypergeometric_connection_gamma_one_sub`,
  `Papers.arxiv_1207_1126.generalized_two_one_one_div_Gamma_complex`,
  `Papers.arxiv_1207_1126.generalized_two_one_one_div_Gamma_real`,
  `Papers.arxiv_1207_1126.not_summable_zetaHG_one_real`.
- **Bühring–Srivastava recurrence for `_{n+1}F_n` (Section 3.1)**:
  `Papers.arxiv_1207_1126.bsLowerVec`, `Papers.arxiv_1207_1126.bsLowerVec_def`,
  `Papers.arxiv_1207_1126.generalized_buhringSrivastava_recurrence`,
  `Papers.arxiv_1207_1126.generalized_buhringSrivastava_recurrence_complex`,
  `Papers.arxiv_1207_1126.buhringSrivastava_eq1142_literal_ne`.
- **Contiguous functions of `Li_n^F(t)` (Section 3.2)**:
  `Papers.arxiv_1207_1126.shift_upper_pos_eq_polylogHG`,
  `Papers.arxiv_1207_1126.shift_lower_neg_eq_polylogHG`,
  `Papers.arxiv_1207_1126.shift_upper_pos_eq_shift_lower_neg`,
  `Papers.arxiv_1207_1126.shift_upper_neg_eq_id`,
  `Papers.arxiv_1207_1126.generalized_zero_one_three_eq_besselI`,
  `Papers.arxiv_1207_1126.generalized_one_one_three_eq_exp`,
  `Papers.arxiv_1207_1126.generalized_shiftLast_one_eq_sum_polylog`,
  `Papers.arxiv_1207_1126.liFPlusOne_eq1206_literal_ne`.
- **Shift-operator continuation for `Li_n^F(t)` and `ζ^F(n)` (Section 3.2)**:
  `Papers.arxiv_1207_1126.hasSum_factorial_div_add_add_two`,
  `Papers.arxiv_1207_1126.hasSum_factorial_div_add_add_two_complex`,
  `Papers.arxiv_1207_1126.buhringSrivastava_prefactor_constOne_constTwo`,
  `Papers.arxiv_1207_1126.buhringSrivastava_pochhammer_constOne_constTwo`,
  `Papers.arxiv_1207_1126.hasSum_generalized_constOne_constTwo_continuation`,
  `Papers.arxiv_1207_1126.hasSum_polylogHG_continuation`,
  `Papers.arxiv_1207_1126.hasSum_riemannZeta_continuation`,
  `Papers.arxiv_1207_1126.hasSum_riemannZeta_re_continuation`.

## Source correspondence

- `TwoNewZetaConstants.tex`:
  - Section 3.1, Eqs (80)–(81): Gauss's `₂F₁` connection formula near `z = 1`, complex and real
    Gauss summation, and divergence of `ζ^F(1) = ₂F₁(1, 1; 2; 1)`.
  - Section 3.1, Eq (82): real and full complex Bühring–Srivastava recurrences for
    `_{n+1}F_n`.
  - Section 3.2: contiguous shift identities on the unit disk and closed forms for `Li_n^{F+1}(t)`.
  - Section 3.2, Eqs (89) and (93): continuation series for `Li_n^F(t)` and
    `ζ^F(n)` over oblong denominators `(m + 1)(m + 2)`.

## Formalization notes

- In Section 3.1, Eq (82), the preprint prints `(b_{n - 1} - a_{n - 1})_m` instead of
  `(b_{n - 1} - a_{n + 1})_m`; we formalize the repaired real and complex recurrences
  (`generalized_buhringSrivastava_recurrence`, `generalized_buhringSrivastava_recurrence_complex`)
  and witness the literal typo at `n = 2`, `a = ![1, 2, 1/2]`, `b = ![2, 2]`, `t = 0` in
  `buhringSrivastava_eq1142_literal_ne`.
- In Section 3.2, Eq (86), the piecewise closed form for
  `_{n+1}F_n(\vec{1}_{n+1}; \vec{2}^+_n; t)` has an index shift (`n = 0, 1, ≥ 2` vs
  `₀F₁`, `₁F₁`, `_{n+1}F_n` for `n ≥ 1`) and omits the `2 / t`
  factor (and `2 / t^2` for `₁F₁(1; 3; t)`). We formalize the repaired exact identities for `₀F₁`,
  `₁F₁`, and `_{n+1}F_n` (`n ≥ 1`), and witness the literal discrepancies for `₁F₁(1; 3; 1)`,
  `₂F₁(1, 1; 3; 1)`, and `₃F₂(1, 1, 1; 2, 3; 1/2)` in `liFPlusOne_eq1206_literal_ne`.
-/

@[expose] public section

namespace Papers.arxiv_1207_1126

open Finset Filter Polynomial Set
open scoped Nat Real Topology

/-! ### 1. Pochhammer and Gamma Helpers -/
section Helpers

private lemma ascPochhammer_eval_one' {R : Type*} [CommSemiring R] (k : ℕ) :
    (ascPochhammer R k).eval (1 : R) = (k ! : R) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring

private lemma ascPochhammer_eval_two' {R : Type*} [CommSemiring R] (k : ℕ) :
    (ascPochhammer R k).eval (2 : R) = ((k + 1)! : R) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]; push_cast; ring

private lemma ascPochhammer_eval_three' {R : Type*} [CommSemiring R] (k : ℕ) :
    (ascPochhammer R k).eval (3 : R) * 2 = ((k + 2)! : R) := by
  induction k with
  | zero => simp [Nat.factorial]
  | succ k ih =>
    rw [ascPochhammer_succ_eval, mul_right_comm, ih, Nat.factorial_succ (k + 2)]; push_cast; ring

private lemma ascPochhammer_eval_natCast_add_one {R : Type*} [CommSemiring R] (m k : ℕ) :
    (ascPochhammer R k).eval ((m + 1 : ℕ) : R) * (m ! : R) = ((m + k)! : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, mul_right_comm, ih, show m + (k + 1) = (m + k) + 1 by omega,
      Nat.factorial_succ]; push_cast; ring

private lemma ascPochhammer_eval_pos_real {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma real_Gamma_add_nat_eq_pochhammer_mul {x : ℝ} (hx : ∀ j : ℕ, x + j ≠ 0) (n : ℕ) :
    Real.Gamma (x + n) = (ascPochhammer ℝ n).eval x * Real.Gamma x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (hx n), ih, ascPochhammer_succ_eval]; ring

private lemma real_Gamma_sub_nat_mul_pochhammer {s : ℝ} (hs : ∀ k : ℤ, s ≠ k) (n : ℕ) :
    Real.Gamma (s - n) * ((ascPochhammer ℝ n).eval (1 - s)) = (-1 : ℝ) ^ n * Real.Gamma s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsn : s - (n + 1 : ℕ) ≠ 0 := fun h ↦ hs (n + 1 : ℕ) (by push_cast at h ⊢; linarith)
    have hstep : Real.Gamma (s - (n : ℕ)) = (s - (n + 1 : ℕ)) * Real.Gamma (s - (n + 1 : ℕ)) := by
      have h := Real.Gamma_add_one hsn
      rwa [show s - (n + 1 : ℕ) + 1 = s - (n : ℕ) by push_cast; ring] at h
    rw [ascPochhammer_succ_eval, show 1 - s + (n : ℝ) = -(s - (n + 1 : ℕ)) by push_cast; ring]
    calc Real.Gamma (s - (n + 1 : ℕ)) * ((ascPochhammer ℝ n).eval (1 - s) * -(s - (n + 1 : ℕ)))
        = -(Real.Gamma (s - (n : ℕ)) * (ascPochhammer ℝ n).eval (1 - s)) := by rw [hstep]; ring
      _ = (-1 : ℝ) ^ (n + 1) * Real.Gamma s := by rw [ih, pow_succ]; ring

private lemma tsum_real_ordinaryHypergeometric_one_sub {a b c x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric a b c (1 - x) =
      ∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n * (1 - x) ^ n := by
  have h1x : ‖1 - x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx.2)]; linarith [hx.1]
  exact (hasSum_ordinaryHypergeometric a b c h1x).tsum_eq.symm

end Helpers

/-! ### 2. Gauss's `₂F₁` Connection Formula Near `z = 1` and Gauss Summation -/
section GaussConnectionAndSummation

/-- **Gauss's `₂F₁` Gamma-series connection formula near `z = 1`** (Section 3.1):
for real `z ∈ (0, 1)`, non-pole parameters `a₁, a₂, b₁` with `b₁ + n ≠ 0` and non-integer balance
`s₁ = b₁ - a₁ - a₂ ∉ ℤ` (avoiding poles of `Γ(a₁)`, `Γ(a₂)`),
```
(Γ(a₁) Γ(a₂) / Γ(b₁)) * ₂F₁(a₁, a₂; b₁; z) =
  ∑' n, ((-1)^n (1 - z)^n / n!) * (Γ(a₁ + n) Γ(a₂ + n) Γ(s₁ - n) / (Γ(a₁ + s₁) Γ(a₂ + s₁))) +
  (1 - z)^s₁ * ∑' n, ((-1)^n (1 - z)^n / n!) *
    (Γ(a₁ + s₁ + n) Γ(a₂ + s₁ + n) Γ(-s₁ - n) / (Γ(a₁ + s₁) Γ(a₂ + s₁))).
``` -/
theorem ordinaryHypergeometric_connection_gamma_one_sub {a₁ a₂ b₁ z : ℝ}
    (ha₁ : ∀ n : ℕ, a₁ + n ≠ 0) (ha₂ : ∀ n : ℕ, a₂ + n ≠ 0)
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0)
    (hs₁ : ∀ k : ℤ, b₁ - a₁ - a₂ ≠ k)
    (ha₁s : ∀ n : ℕ, (b₁ - a₂) + n ≠ 0) (ha₂s : ∀ n : ℕ, (b₁ - a₁) + n ≠ 0)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    let s₁ := b₁ - a₁ - a₂
    (Real.Gamma a₁ * Real.Gamma a₂ / Real.Gamma b₁) * ordinaryHypergeometric a₁ a₂ b₁ z =
      (∑' n : ℕ,
        ((-1 : ℝ) ^ n * (1 - z) ^ n / (n ! : ℝ)) *
          (Real.Gamma (a₁ + n) * Real.Gamma (a₂ + n) * Real.Gamma (s₁ - n) /
            (Real.Gamma (a₁ + s₁) * Real.Gamma (a₂ + s₁)))) +
      (1 - z) ^ s₁ * ∑' n : ℕ,
        ((-1 : ℝ) ^ n * (1 - z) ^ n / (n ! : ℝ)) *
          (Real.Gamma (a₁ + s₁ + n) * Real.Gamma (a₂ + s₁ + n) * Real.Gamma (-s₁ - n) /
            (Real.Gamma (a₁ + s₁) * Real.Gamma (a₂ + s₁))) := by
  intro s₁
  have hconn := Real.ordinaryHypergeometric_connection_one_sub hb₁ hs₁ hz
  have hGb₁ : Real.Gamma b₁ ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ hb₁ m (by linarith)
  have hGa₁ : Real.Gamma a₁ ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ ha₁ m (by linarith)
  have hGa₂ : Real.Gamma a₂ ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ ha₂ m (by linarith)
  have hGa₁s : Real.Gamma (b₁ - a₂) ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ ha₁s m (by linarith)
  have hGa₂s : Real.Gamma (b₁ - a₁) ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ ha₂s m (by linarith)
  have hneg_s₁ : ∀ k : ℤ, -s₁ ≠ k := fun k hk ↦ hs₁ (-k) (by push_cast; linarith)
  have h1ms : ∀ n : ℕ, (1 - s₁) + n ≠ 0 := fun n hn ↦
    hs₁ ((n + 1 : ℕ) : ℤ) (by push_cast; linarith)
  have h1ps : ∀ n : ℕ, (1 + s₁) + n ≠ 0 := fun n hn ↦
    hs₁ (-((n + 1 : ℕ) : ℤ)) (by push_cast; linarith)
  have ha₁s_eq : a₁ + s₁ = b₁ - a₂ := by dsimp [s₁]; ring
  have ha₂s_eq : a₂ + s₁ = b₁ - a₁ := by dsimp [s₁]; ring
  have hc1_eq : a₁ + a₂ - b₁ + 1 = 1 - s₁ := by dsimp [s₁]; ring
  have hc2_eq : b₁ - a₁ - a₂ + 1 = 1 + s₁ := by dsimp [s₁]; ring
  have hneg_s₁_eq : a₁ + a₂ - b₁ = -s₁ := by dsimp [s₁]; ring
  rw [hconn, mul_add]
  congr 1
  · rw [tsum_real_ordinaryHypergeometric_one_sub hz, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hpoch1 : (ascPochhammer ℝ n).eval (1 - s₁) ≠ 0 := by
      induction n with
      | zero => simp
      | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_ne_zero ih (h1ms k)
    have hG1 := real_Gamma_add_nat_eq_pochhammer_mul ha₁ n
    have hG2 := real_Gamma_add_nat_eq_pochhammer_mul ha₂ n
    have hGs := real_Gamma_sub_nat_mul_pochhammer hs₁ n
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp only [ordinaryHypergeometricCoefficient, hc1_eq, ha₁s_eq, ha₂s_eq]
    rw [hG1, hG2]
    have hGs' : Real.Gamma (s₁ - n) =
        (-1 : ℝ) ^ n * Real.Gamma s₁ / (ascPochhammer ℝ n).eval (1 - s₁) :=
      eq_div_of_mul_eq hpoch1 hGs
    have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hGs']
    change (Real.Gamma a₁ * Real.Gamma a₂ / Real.Gamma b₁ *
        (Real.Gamma b₁ * Real.Gamma s₁ / (Real.Gamma (b₁ - a₁) * Real.Gamma (b₁ - a₂)))) *
        ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a₁ * (ascPochhammer ℝ n).eval a₂ *
          ((ascPochhammer ℝ n).eval (1 - s₁))⁻¹ * (1 - z) ^ n) = _
    field_simp [hGb₁, hGa₁s, hGa₂s, hpoch1, hnf]; rw [hsq, mul_one]
  · rw [tsum_real_ordinaryHypergeometric_one_sub hz]
    have hlhs :
        (Real.Gamma a₁ * Real.Gamma a₂ / Real.Gamma b₁) *
          ((1 - z) ^ (b₁ - a₁ - a₂) *
            (Real.Gamma b₁ * Real.Gamma (a₁ + a₂ - b₁) / (Real.Gamma a₁ * Real.Gamma a₂)) *
            ∑' n : ℕ, ordinaryHypergeometricCoefficient (b₁ - a₁) (b₁ - a₂)
              (b₁ - a₁ - a₂ + 1) n * (1 - z) ^ n) =
        (1 - z) ^ s₁ * ∑' n : ℕ,
          ((Real.Gamma a₁ * Real.Gamma a₂ / Real.Gamma b₁) *
            (Real.Gamma b₁ * Real.Gamma (a₁ + a₂ - b₁) / (Real.Gamma a₁ * Real.Gamma a₂))) *
          (ordinaryHypergeometricCoefficient (b₁ - a₁) (b₁ - a₂)
            (b₁ - a₁ - a₂ + 1) n * (1 - z) ^ n) := by
      rw [show b₁ - a₁ - a₂ = s₁ from rfl, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr fun _ ↦ by ring
    rw [hlhs]; congr 1; refine tsum_congr fun n ↦ ?_
    have hpoch2 : (ascPochhammer ℝ n).eval (1 + s₁) ≠ 0 := by
      induction n with
      | zero => simp
      | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_ne_zero ih (h1ps k)
    have hG1 := real_Gamma_add_nat_eq_pochhammer_mul ha₁s n
    have hG2 := real_Gamma_add_nat_eq_pochhammer_mul ha₂s n
    have hGs := real_Gamma_sub_nat_mul_pochhammer hneg_s₁ n
    rw [sub_neg_eq_add] at hGs
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp only [ordinaryHypergeometricCoefficient, hc2_eq, hneg_s₁_eq, ha₁s_eq, ha₂s_eq]
    rw [hG1, hG2]
    have hGs' : Real.Gamma (-s₁ - n) =
        (-1 : ℝ) ^ n * Real.Gamma (-s₁) / (ascPochhammer ℝ n).eval (1 + s₁) :=
      eq_div_of_mul_eq hpoch2 hGs
    have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hGs']; field_simp [hGb₁, hGa₁, hGa₂, hGa₁s, hGa₂s, hpoch2, hnf]; rw [hsq, mul_one]

/-- **Complex Gauss summation formula** (Section 3.1, Eq (81)):
for `0 < (b₁ - a₁ - a₂).re` and `∀ k : ℕ, b₁ + k ≠ 0`,
`₂F₁(a₁, a₂; b₁; 1) / Γ(b₁) = Γ(b₁ - a₁ - a₂) / (Γ(b₁ - a₁) * Γ(b₁ - a₂))`. -/
theorem generalized_two_one_one_div_Gamma_complex {a₁ a₂ b₁ : ℂ}
    (hb₁ : ∀ k : ℕ, b₁ + k ≠ 0) (hs : 0 < (b₁ - a₁ - a₂).re) :
    Hypergeometric.generalized ![a₁, a₂] ![b₁] 1 / Complex.Gamma b₁ =
      Complex.Gamma (b₁ - a₁ - a₂) / (Complex.Gamma (b₁ - a₁) * Complex.Gamma (b₁ - a₂)) := by
  have hGb₁ : Complex.Gamma b₁ ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ hb₁ m (by rw [hm]; ring)
  have hsum : Hypergeometric.generalized ![a₁, a₂] ![b₁] 1 =
      ∑' k : ℕ, ordinaryHypergeometricCoefficient a₁ a₂ b₁ k := by
    rw [Hypergeometric.generalized_def]
    refine tsum_congr fun k ↦ ?_
    rw [Hypergeometric.generalizedCoeff_two_one_eq_ordinaryHypergeometricCoefficient,
      one_pow, mul_one]
  rw [hsum, Complex.tsum_ordinaryHypergeometricCoefficient hb₁ hs]
  field_simp [hGb₁]

/-- **Real Gauss summation formula** (Section 3.1, Eq (81)):
for `0 < b₁ - a₁ - a₂` and `∀ k : ℕ, b₁ + k ≠ 0`,
`₂F₁(a₁, a₂; b₁; 1) / Γ(b₁) = Γ(b₁ - a₁ - a₂) / (Γ(b₁ - a₁) * Γ(b₁ - a₂))`. -/
theorem generalized_two_one_one_div_Gamma_real {a₁ a₂ b₁ : ℝ}
    (hb₁ : ∀ k : ℕ, b₁ + k ≠ 0) (hs : 0 < b₁ - a₁ - a₂) :
    Hypergeometric.generalized ![a₁, a₂] ![b₁] 1 / Real.Gamma b₁ =
      Real.Gamma (b₁ - a₁ - a₂) / (Real.Gamma (b₁ - a₁) * Real.Gamma (b₁ - a₂)) := by
  have hGb₁ : Real.Gamma b₁ ≠ 0 :=
    Real.Gamma_ne_zero fun m hm ↦ hb₁ m (by linarith)
  have hsum : Hypergeometric.generalized ![a₁, a₂] ![b₁] 1 =
      ∑' k : ℕ, ordinaryHypergeometricCoefficient a₁ a₂ b₁ k := by
    rw [Hypergeometric.generalized_def]
    refine tsum_congr fun k ↦ ?_
    rw [Hypergeometric.generalizedCoeff_two_one_eq_ordinaryHypergeometricCoefficient,
      one_pow, mul_one]
  rw [hsum, Real.tsum_ordinaryHypergeometricCoefficient hb₁ hs]
  field_simp [hGb₁]

/-- **Divergence of `ζ^F(1) = ₂F₁(1, 1; 2; 1)`** (Section 3.1):
the series defining `₂F₁(1, 1; 2; 1)` equals the harmonic series `∑ 1 / (k + 1)` and diverges. -/
theorem not_summable_zetaHG_one_real :
    ¬ Summable (Hypergeometric.generalizedCoeff ![(1 : ℝ), 1] ![2] (1 : ℝ)) := by
  have hvec1 : (![(1 : ℝ), 1] : Fin 2 → ℝ) = constVec (1 : ℝ) 2 := by
    funext i; fin_cases i <;> rfl
  have hvec2 : (![(2 : ℝ)] : Fin 1 → ℝ) = constVec (2 : ℝ) 1 := by
    funext i; fin_cases i; rfl
  rw [hvec1, hvec2]
  have hfun : Hypergeometric.generalizedCoeff (constVec (1 : ℝ) 2) (constVec (2 : ℝ) 1) 1 =
      fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := by
    funext k
    rw [generalizedCoeff_constOne_constTwo, one_pow, pow_one]
  rw [hfun]
  intro hs
  have hs' : Summable (fun k : ℕ ↦ ((k : ℝ))⁻¹) := by
    refine (summable_nat_add_iff 1).mp ?_
    refine hs.congr fun k ↦ ?_
    simp [one_div]
  exact Real.not_summable_natCast_inv hs'

end GaussConnectionAndSummation

/-! ### 3. Bühring–Srivastava Recurrence for `_{n+1}F_n` -/
section BuhringSrivastava

/-- Lower parameter vector `(b₁, ..., b_{n-2}, b_{n-1} + b_n - a_{n+1} + m)` of length `n - 1`
occurring inside the Bühring–Srivastava recurrence (Section 3.1, Eq (82)). -/
def bsLowerVec {K : Type*} [AddGroupWithOne K] {n : ℕ} (hn : 2 ≤ n)
    (b : Fin n → K) (a : Fin (n + 1) → K) (m : ℕ) : Fin (n - 1) → K :=
  fun j ↦
    if j.val + 1 = n - 1 then
      b ⟨n - 2, by omega⟩ + b ⟨n - 1, by omega⟩ - a (Fin.last n) + m
    else
      b ⟨j.val, by omega⟩

/-- Definitional expansion of `bsLowerVec`. -/
theorem bsLowerVec_def {K : Type*} [AddGroupWithOne K] {n : ℕ} (hn : 2 ≤ n)
    (b : Fin n → K) (a : Fin (n + 1) → K) (m : ℕ) :
    bsLowerVec hn b a m =
      fun j : Fin (n - 1) ↦
        if j.val + 1 = n - 1 then
          b ⟨n - 2, by omega⟩ + b ⟨n - 1, by omega⟩ - a (Fin.last n) + m
        else
          b ⟨j.val, by omega⟩ := rfl

/-- Evaluation of `bsLowerVec` at the last coordinate `n - 2`. -/
@[simp, grind =]
theorem bsLowerVec_last {K : Type*} [AddGroupWithOne K] {n : ℕ} (hn : 2 ≤ n)
    (b : Fin n → K) (a : Fin (n + 1) → K) (m : ℕ) :
    bsLowerVec hn b a m ⟨n - 2, by omega⟩ =
      b ⟨n - 2, by omega⟩ + b ⟨n - 1, by omega⟩ - a (Fin.last n) + m := by
  simp [bsLowerVec_def, show n - 2 + 1 = n - 1 by omega]

/-- Evaluation of `bsLowerVec` at any non-last coordinate `j < n - 2`. -/
@[simp, grind =]
theorem bsLowerVec_of_lt {K : Type*} [AddGroupWithOne K] {n : ℕ} (hn : 2 ≤ n)
    (b : Fin n → K) (a : Fin (n + 1) → K) (m : ℕ)
    {j : Fin (n - 1)} (hj : j.val + 1 ≠ n - 1) :
    bsLowerVec hn b a m j = b ⟨j.val, by omega⟩ := by
  simp [bsLowerVec_def, hj]

private lemma fin_prod_split_last_two {K : Type*} [CommSemiring K] {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → K) :
    (∏ j : Fin n, f j) =
      (∏ j : Fin (n - 2), f ⟨j.val, by omega⟩) *
        f ⟨n - 2, by omega⟩ * f ⟨n - 1, by omega⟩ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [show r + 2 - 2 = r by omega, show r + 2 - 1 = r + 1 by omega]
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]; rfl

private lemma fin_prod_split_last_one {K : Type*} [CommSemiring K] {n : ℕ} (hn : 2 ≤ n)
    (f : Fin (n - 1) → K) :
    (∏ j : Fin (n - 1), f j) =
      (∏ j : Fin (n - 2), f ⟨j.val, by omega⟩) * f ⟨n - 2, by omega⟩ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let g : Fin (r + 1) → K := fun j ↦ f ⟨j.val, by omega⟩
  have h1 : (∏ j : Fin (r + 2 - 1), f j) = ∏ j : Fin (r + 1), g j :=
    prod_bij (fun j _ ↦ ⟨j.val, by omega⟩) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b _ ↦ ⟨⟨b.val, by omega⟩, mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  have h2 : (∏ j : Fin (r + 2 - 2), f ⟨j.val, by omega⟩) = ∏ j : Fin r, g j.castSucc :=
    prod_bij (fun j _ ↦ ⟨j.val, by omega⟩) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b _ ↦ ⟨⟨b.val, by omega⟩, mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  rw [h1, h2, Fin.prod_univ_castSucc]; rfl

private lemma bs_inner_term_eq {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    (a : Fin (n + 1) → K) (b : Fin n → K) (t C : K) (k m : ℕ)
    (hpre : (∏ j : Fin (n - 2), (ascPochhammer K k).eval (b ⟨j.val, by omega⟩)) ≠ 0)
    (hs0 : (ascPochhammer K k).eval
      (b ⟨n - 1, by omega⟩ + b ⟨n - 2, by omega⟩ - a (Fin.last n)) ≠ 0)
    (hsm : (ascPochhammer K m).eval
      (b ⟨n - 1, by omega⟩ + b ⟨n - 2, by omega⟩ - a (Fin.last n)) ≠ 0)
    (hsk : (ascPochhammer K k).eval
      (b ⟨n - 1, by omega⟩ + b ⟨n - 2, by omega⟩ - a (Fin.last n) + m) ≠ 0)
    (hskm : (ascPochhammer K m).eval
      (b ⟨n - 1, by omega⟩ + b ⟨n - 2, by omega⟩ - a (Fin.last n) + k) ≠ 0) :
    let aL := a (Fin.last n)
    let b1 := b ⟨n - 1, by omega⟩
    let b2 := b ⟨n - 2, by omega⟩
    (C * ((∏ i : Fin n, (ascPochhammer K k).eval (a i.castSucc)) /
      ((k ! : K) * (∏ j : Fin (n - 2), (ascPochhammer K k).eval (b ⟨j.val, by omega⟩)) *
        (ascPochhammer K k).eval (b1 + b2 - aL))) * t ^ k) *
      ordinaryHypergeometricCoefficient (b1 - aL) (b2 - aL) (b1 + b2 - aL + k) m =
      C * (((ascPochhammer K m).eval (b1 - aL) * (ascPochhammer K m).eval (b2 - aL)) /
          ((ascPochhammer K m).eval (b1 + b2 - aL) * (m ! : K))) *
        Hypergeometric.generalizedCoeff (a ∘ Fin.castSucc) (bsLowerVec hn b a m) t k := by
  intro aL b1 b2
  have hpoch_shift :
      (ascPochhammer K k).eval (b1 + b2 - aL) * (ascPochhammer K m).eval (b1 + b2 - aL + k) =
      (ascPochhammer K m).eval (b1 + b2 - aL) * (ascPochhammer K k).eval (b1 + b2 - aL + m) := by
    have h1 := Hypergeometric.ascPochhammer_eval_add k m (b1 + b2 - aL)
    have h2 := Hypergeometric.ascPochhammer_eval_add m k (b1 + b2 - aL)
    rw [add_comm k m] at h1; exact h1.symm.trans h2
  have hprod_den :
      (∏ j : Fin (n - 1), (ascPochhammer K k).eval (bsLowerVec hn b a m j)) =
        (∏ j : Fin (n - 2), (ascPochhammer K k).eval (b ⟨j.val, by omega⟩)) *
          (ascPochhammer K k).eval (b1 + b2 - aL + m) := by
    rw [fin_prod_split_last_one hn]
    congr 1
    · refine prod_congr rfl fun j _ ↦ ?_
      rw [bsLowerVec_of_lt hn b a m (by dsimp; have := j.isLt; omega)]
    · rw [bsLowerVec_last, add_comm b2 b1]
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmf : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  dsimp only [aL, b1, b2] at hpoch_shift hprod_den ⊢
  rw [Hypergeometric.generalizedCoeff_def, hprod_den]
  simp only [ordinaryHypergeometricCoefficient, Function.comp_apply]
  rw [← div_eq_mul_inv (a := _ * (ascPochhammer K m).eval _) (b := (ascPochhammer K m).eval _)]
  field_simp [hs0, hsm, hsk, hskm, hpre, hkf, hmf]
  linear_combination (C * (∏ i : Fin n, (ascPochhammer K k).eval (a i.castSucc)) * t ^ k *
    (ascPochhammer K m).eval (b ⟨n - 1, by omega⟩ - a (Fin.last n)) *
    (ascPochhammer K m).eval (b ⟨n - 2, by omega⟩ - a (Fin.last n))) * hpoch_shift.symm

private lemma bs_inner_gauss_hasSum {n : ℕ} (hn : 2 ≤ n)
    {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hab1 : a (Fin.last n) < b ⟨n - 1, by omega⟩)
    (hab2 : a (Fin.last n) < b ⟨n - 2, by omega⟩) (t : ℝ) (k : ℕ) :
    let aL := a (Fin.last n)
    let b1 := b ⟨n - 1, by omega⟩
    let b2 := b ⟨n - 2, by omega⟩
    let C := Real.Gamma b1 * Real.Gamma b2 / (Real.Gamma aL * Real.Gamma (b1 + b2 - aL))
    HasSum
      (fun m : ℕ ↦
        C * (((ascPochhammer ℝ m).eval (b1 - aL) * (ascPochhammer ℝ m).eval (b2 - aL)) /
            ((ascPochhammer ℝ m).eval (b1 + b2 - aL) * (m ! : ℝ))) *
          Hypergeometric.generalizedCoeff (a ∘ Fin.castSucc) (bsLowerVec hn b a m) t k)
      (Hypergeometric.generalizedCoeff a b t k) := by
  intro aL b1 b2 C
  have haL_pos : 0 < aL := ha (Fin.last n)
  have hb1_pos : 0 < b1 := hb ⟨n - 1, by omega⟩
  have hb2_pos : 0 < b2 := hb ⟨n - 2, by omega⟩
  have hsum_pos : 0 < b1 + b2 - aL := by linarith
  have hgauss := Real.hasSum_ordinaryHypergeometricCoefficient (a := b1 - aL) (b := b2 - aL)
    (c := b1 + b2 - aL + k) (fun _ ↦ by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let prefixVal : ℝ :=
    C * ((∏ i : Fin n, (ascPochhammer ℝ k).eval (a i.castSucc)) /
      ((k ! : ℝ) * (∏ j : Fin (n - 2), (ascPochhammer ℝ k).eval (b ⟨j.val, by omega⟩)) *
        (ascPochhammer ℝ k).eval (b1 + b2 - aL))) * t ^ k
  have hpre_ne : (∏ j : Fin (n - 2), (ascPochhammer ℝ k).eval (b ⟨j.val, by omega⟩)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ (ascPochhammer_eval_pos_real (hb ⟨j.val, by omega⟩) k).ne'
  have hGaL : Real.Gamma aL ≠ 0 := (Real.Gamma_pos_of_pos haL_pos).ne'
  have hGb1 : Real.Gamma b1 ≠ 0 := (Real.Gamma_pos_of_pos hb1_pos).ne'
  have hGb2 : Real.Gamma b2 ≠ 0 := (Real.Gamma_pos_of_pos hb2_pos).ne'
  have hGsum : Real.Gamma (b1 + b2 - aL) ≠ 0 := (Real.Gamma_pos_of_pos hsum_pos).ne'
  have hp_sum : (ascPochhammer ℝ k).eval (b1 + b2 - aL) ≠ 0 :=
    (ascPochhammer_eval_pos_real hsum_pos k).ne'
  have hp_b1 : (ascPochhammer ℝ k).eval b1 ≠ 0 := (ascPochhammer_eval_pos_real hb1_pos k).ne'
  have hp_b2 : (ascPochhammer ℝ k).eval b2 ≠ 0 := (ascPochhammer_eval_pos_real hb2_pos k).ne'
  have hval :
      prefixVal *
        (Real.Gamma (b1 + b2 - aL + k) *
            Real.Gamma ((b1 + b2 - aL + k) - (b1 - aL) - (b2 - aL)) /
          (Real.Gamma ((b1 + b2 - aL + k) - (b1 - aL)) *
            Real.Gamma ((b1 + b2 - aL + k) - (b2 - aL)))) =
        Hypergeometric.generalizedCoeff a b t k := by
    rw [show (b1 + b2 - aL + k) - (b1 - aL) - (b2 - aL) = aL + k by ring,
      show (b1 + b2 - aL + k) - (b1 - aL) = b2 + k by ring,
      show (b1 + b2 - aL + k) - (b2 - aL) = b1 + k by ring,
      real_Gamma_add_nat_eq_pochhammer_mul (fun _ ↦ by positivity) k,
      real_Gamma_add_nat_eq_pochhammer_mul (fun _ ↦ by positivity) k,
      real_Gamma_add_nat_eq_pochhammer_mul (fun _ ↦ by positivity) k,
      real_Gamma_add_nat_eq_pochhammer_mul (fun _ ↦ by positivity) k,
      Hypergeometric.generalizedCoeff_def, Fin.prod_univ_castSucc,
      fin_prod_split_last_two hn (fun j ↦ (ascPochhammer ℝ k).eval (b j))]
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    dsimp only [aL, b1, b2] at hGaL hGb1 hGb2 hGsum hp_sum hp_b1 hp_b2
    dsimp only [prefixVal, C, aL, b1, b2]
    field_simp [hGaL, hGb1, hGb2, hGsum, hp_sum, hp_b1, hp_b2, hpre_ne, hkf]
  rw [← hval]
  refine (hgauss.mul_left prefixVal).congr_fun fun m ↦ ?_
  exact (bs_inner_term_eq hn a b t C k m hpre_ne hp_sum
    (ascPochhammer_eval_pos_real hsum_pos m).ne'
    (ascPochhammer_eval_pos_real (by positivity) k).ne'
    (ascPochhammer_eval_pos_real (by positivity) m).ne').symm

/-- **Repaired Bühring–Srivastava recurrence for `_{n+1}F_n`** (Section 3.1, Eq (82)):
fixing the preprint's `(b_{n-1} - a_{n-1})_m` typo to `(b_{n-1} - a_{n+1})_m`, for `n ≥ 2`,
positive real parameters `a : Fin (n + 1) → ℝ`, `b : Fin n → ℝ` satisfying `a_{n+1} < b_{n-1}` and
`a_{n+1} < b_n`, and `0 ≤ t` such that `_{n+1}F_n(a; b; t)` is summable (in particular any
`0 ≤ t < 1`, or `t = 1` when the series converges),
```
_{n+1}F_n(a; b; t) =
  (Γ(b_n) Γ(b_{n-1}) / (Γ(a_{n+1}) Γ(b_n + b_{n-1} - a_{n+1}))) *
  ∑' m, ((b_n - a_{n+1})_m (b_{n-1} - a_{n+1})_m / ((b_n + b_{n-1} - a_{n+1})_m m!)) *
    _nF_{n-1}(a₁,...,a_n; b₁,...,b_{n-2}, b_{n-1} + b_n - a_{n+1} + m; t).
``` -/
theorem generalized_buhringSrivastava_recurrence {n : ℕ} (hn : 2 ≤ n)
    {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hab1 : a (Fin.last n) < b ⟨n - 1, by omega⟩)
    (hab2 : a (Fin.last n) < b ⟨n - 2, by omega⟩)
    {t : ℝ} (ht : 0 ≤ t)
    (hs : Summable (Hypergeometric.generalizedCoeff a b t)) :
    let aL := a (Fin.last n)
    let b1 := b ⟨n - 1, by omega⟩
    let b2 := b ⟨n - 2, by omega⟩
    Hypergeometric.generalized a b t =
      (Real.Gamma b1 * Real.Gamma b2 / (Real.Gamma aL * Real.Gamma (b1 + b2 - aL))) *
        ∑' m : ℕ,
          ((ascPochhammer ℝ m).eval (b1 - aL) * (ascPochhammer ℝ m).eval (b2 - aL) /
            ((ascPochhammer ℝ m).eval (b1 + b2 - aL) * (m ! : ℝ))) *
          Hypergeometric.generalized (a ∘ Fin.castSucc) (bsLowerVec hn b a m) t := by
  intro aL b1 b2
  let C : ℝ := Real.Gamma b1 * Real.Gamma b2 / (Real.Gamma aL * Real.Gamma (b1 + b2 - aL))
  let w : ℕ → ℝ := fun m ↦
    (ascPochhammer ℝ m).eval (b1 - aL) * (ascPochhammer ℝ m).eval (b2 - aL) /
      ((ascPochhammer ℝ m).eval (b1 + b2 - aL) * (m ! : ℝ))
  let f : ℕ → ℕ → ℝ := fun k m ↦
    C * w m * Hypergeometric.generalizedCoeff (a ∘ Fin.castSucc) (bsLowerVec hn b a m) t k
  have hC_pos : 0 < C :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos (hb _)) (Real.Gamma_pos_of_pos (hb _)))
      (mul_pos (Real.Gamma_pos_of_pos (ha _))
        (Real.Gamma_pos_of_pos (by linarith [hb ⟨n - 2, by omega⟩])))
  have hw_nonneg : ∀ m : ℕ, 0 ≤ w m := fun m ↦
    div_nonneg
      (mul_nonneg (ascPochhammer_eval_pos_real (sub_pos.mpr hab1) m).le
        (ascPochhammer_eval_pos_real (sub_pos.mpr hab2) m).le)
      (mul_nonneg (ascPochhammer_eval_pos_real (by linarith [hb ⟨n - 2, by omega⟩]) m).le
        (Nat.cast_nonneg _))
  have hf_nonneg : ∀ p : ℕ × ℕ, 0 ≤ f p.1 p.2 := fun ⟨k, m⟩ ↦ by
    refine mul_nonneg (mul_nonneg hC_pos.le (hw_nonneg m)) ?_
    rw [Hypergeometric.generalizedCoeff_def]
    refine div_nonneg (mul_nonneg
      (prod_nonneg fun i _ ↦ (ascPochhammer_eval_pos_real (ha i.castSucc) k).le)
      (pow_nonneg ht k)) (mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun j _ ↦ ?_))
    refine (ascPochhammer_eval_pos_real ?_ k).le
    rw [bsLowerVec_def]; dsimp only; split_ifs
    · linarith [hb ⟨n - 2, by omega⟩, Nat.cast_nonneg (α := ℝ) m]
    · exact hb ⟨j.val, by omega⟩
  have hinner : ∀ k : ℕ, HasSum (fun m ↦ f k m) (Hypergeometric.generalizedCoeff a b t k) :=
    fun k ↦ bs_inner_gauss_hasSum hn ha hb hab1 hab2 t k
  have hprod_sum : Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg hf_nonneg).mpr
      ⟨fun k ↦ (hinner k).summable, hs.congr fun k ↦ ((hinner k).tsum_eq).symm⟩
  have hswap := Summable.tsum_comm' hprod_sum (fun k ↦ (hinner k).summable)
    (fun m ↦ hprod_sum.comp_injective (i := fun k ↦ (k, m)) (fun _ _ h ↦ by simpa using h))
  rw [Hypergeometric.generalized_def]
  calc (∑' k : ℕ, Hypergeometric.generalizedCoeff a b t k)
      = ∑' k : ℕ, ∑' m : ℕ, f k m := tsum_congr fun k ↦ (hinner k).tsum_eq.symm
    _ = ∑' m : ℕ, ∑' k : ℕ, f k m := hswap.symm
    _ = ∑' m : ℕ, (C * w m) *
          Hypergeometric.generalized (a ∘ Fin.castSucc) (bsLowerVec hn b a m) t :=
        tsum_congr fun m ↦ by rw [Hypergeometric.generalized_def, ← tsum_mul_left]
    _ = C * ∑' m : ℕ, w m *
          Hypergeometric.generalized (a ∘ Fin.castSucc) (bsLowerVec hn b a m) t := by
        rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring

private lemma hasSum_tsum_of_summable_norm {f : ℕ → ℕ → ℂ} {g : ℕ → ℂ} {S : ℂ}
    (hrow_norm : ∀ k : ℕ, Summable fun m : ℕ ↦ ‖f k m‖)
    (houter_norm : Summable fun k : ℕ ↦ ∑' m : ℕ, ‖f k m‖)
    (hrow : ∀ k : ℕ, HasSum (fun m : ℕ ↦ f k m) (g k)) (hsum : HasSum g S) :
    HasSum (fun m : ℕ ↦ ∑' k : ℕ, f k m) S := by
  have hprod_norm : Summable (fun p : ℕ × ℕ ↦ ‖Function.uncurry f p‖) :=
    (summable_prod_of_nonneg (fun p ↦ norm_nonneg (f p.1 p.2))).mpr ⟨hrow_norm, houter_norm⟩
  have hprod : Summable (Function.uncurry f) := hprod_norm.of_norm
  have hprod_swap : Summable (fun p : ℕ × ℕ ↦ f p.2 p.1) :=
    hprod.comp_injective (Equiv.prodComm ℕ ℕ).injective
  have hcol : HasSum (fun m : ℕ ↦ ∑' k : ℕ, f k m) (∑' p : ℕ × ℕ, f p.2 p.1) :=
    hprod_swap.hasSum.prod_fiberwise fun m ↦ (hprod_swap.prod_factor m).hasSum
  have hcomm : (∑' p : ℕ × ℕ, f p.2 p.1) = S := by
    change (∑' p : ℕ × ℕ, Function.uncurry f (Equiv.prodComm ℕ ℕ p)) = S
    rw [Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) (Function.uncurry f), hprod.tsum_prod]
    change (∑' b : ℕ, ∑' c : ℕ, f b c) = S
    rw [tsum_congr fun k ↦ (hrow k).tsum_eq, hsum.tsum_eq]
  rwa [hcomm] at hcol

private lemma complex_Gamma_add_nat_eq_pochhammer_mul {z : ℂ} (hz : ∀ j : ℕ, z + j ≠ 0) (n : ℕ) :
    Complex.Gamma (z + n) = (ascPochhammer ℂ n).eval z * Complex.Gamma z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ (hz n), ih, ascPochhammer_succ_eval]
    ring

private lemma ascPochhammer_eval_ne_zero_complex {z : ℂ} (hz : ∀ j : ℕ, z + j ≠ 0) (k : ℕ) :
    (ascPochhammer ℂ k).eval z ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_ne_zero ih (hz k)

private lemma norm_ascPochhammer_le_real (z : ℂ) (m : ℕ) :
    ‖(ascPochhammer ℂ m).eval z‖ ≤ (ascPochhammer ℝ m).eval ‖z‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have hstep : ‖z + (m : ℂ)‖ ≤ ‖z‖ + (m : ℝ) := by
      simpa [Complex.norm_natCast] using norm_add_le z (m : ℂ)
    exact mul_le_mul ih hstep (norm_nonneg _) (by
      clear ih hstep
      induction m with
      | zero => simp
      | succ k ihk => rw [ascPochhammer_succ_eval]; exact mul_nonneg ihk (by positivity))

private lemma real_ascPochhammer_le_norm {R : ℝ} (hR : 0 ≤ R) {w : ℂ}
    (hw : ∀ j : ℕ, R + (j : ℝ) ≤ ‖w + (j : ℂ)‖) (m : ℕ) :
    (ascPochhammer ℝ m).eval R ≤ ‖(ascPochhammer ℂ m).eval w‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    exact mul_le_mul ih (hw m) (by positivity) (norm_nonneg _)

private lemma summable_norm_generalizedCoeff_of_norm_lt_one {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℂ) {b : Fin q → ℂ} (hb : Hypergeometric.NonResonantLower b)
    {t : ℂ} (ht : ‖t‖ < 1) :
    Summable fun k : ℕ ↦ ‖Hypergeometric.generalizedCoeff a b t k‖ := by
  let r : ℝ := (‖t‖ + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg t]
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have htr : ‖t‖ / r < 1 := (div_lt_one hr_pos).mpr (by dsimp [r]; linarith)
  have hsum_r := Hypergeometric.summable_generalizedCoeff_of_norm_lt_one hpq a hb (z := (r : ℂ))
    (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] using hr_lt)
  have hev : ∀ᶠ k : ℕ in atTop, ‖Hypergeometric.generalizedCoeff a b (r : ℂ) k‖ ≤ 1 := by
    have h0 := hsum_r.tendsto_atTop_zero.norm
    rw [norm_zero] at h0
    exact (tendsto_order.mp h0).2 1 zero_lt_one |>.mono fun _ h ↦ h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff N]
  have hgeom : Summable fun k : ℕ ↦ (‖t‖ / r) ^ (k + N) :=
    (summable_nat_add_iff N).mpr (summable_geometric_of_lt_one (by positivity) htr)
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hpow : ‖t‖ ^ (k + N) = r ^ (k + N) * (‖t‖ / r) ^ (k + N) := by
    rw [div_pow (‖t‖) r, mul_div_cancel₀ _ (pow_ne_zero _ hr_pos.ne')]
  have hsplit : ‖Hypergeometric.generalizedCoeff a b t (k + N)‖ =
      ‖Hypergeometric.generalizedCoeff a b (r : ℂ) (k + N)‖ * (‖t‖ / r) ^ (k + N) := by
    rw [Hypergeometric.generalizedCoeff_eq_mul_pow a b t,
      Hypergeometric.generalizedCoeff_eq_mul_pow a b (r : ℂ), norm_mul, norm_mul, norm_pow,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos, hpow, mul_assoc]
  rw [hsplit]
  exact mul_le_of_le_one_left (by positivity) (hN (k + N) (Nat.le_add_left N k))

private lemma bs_inner_gauss_hasSum_complex {n : ℕ} (hn : 2 ≤ n)
    {a : Fin (n + 1) → ℂ} {b : Fin n → ℂ}
    (haL : 0 < (a (Fin.last n)).re) (hb : Hypergeometric.NonResonantLower b)
    (hs : ∀ m : ℕ, b ⟨n - 1, by omega⟩ + b ⟨n - 2, by omega⟩ - a (Fin.last n) + m ≠ 0)
    (t : ℂ) (k : ℕ) :
    let aL := a (Fin.last n)
    let b1 := b ⟨n - 1, by omega⟩
    let b2 := b ⟨n - 2, by omega⟩
    let s := b1 + b2 - aL
    let C := Complex.Gamma b1 * Complex.Gamma b2 / (Complex.Gamma aL * Complex.Gamma s)
    let prefixVal := C * ((∏ i : Fin n, (ascPochhammer ℂ k).eval (a i.castSucc)) /
      ((k ! : ℂ) * (∏ j : Fin (n - 2), (ascPochhammer ℂ k).eval (b ⟨j.val, by omega⟩)) *
        (ascPochhammer ℂ k).eval s)) * t ^ k
    HasSum
      (fun m : ℕ ↦
        C * ((ascPochhammer ℂ m).eval (b1 - aL) * (ascPochhammer ℂ m).eval (b2 - aL) /
            ((ascPochhammer ℂ m).eval s * (m ! : ℂ))) *
          Hypergeometric.generalizedCoeff (a ∘ Fin.castSucc) (bsLowerVec hn b a m) t k)
      (Hypergeometric.generalizedCoeff a b t k) ∧
      (∀ m : ℕ,
        C * ((ascPochhammer ℂ m).eval (b1 - aL) * (ascPochhammer ℂ m).eval (b2 - aL) /
            ((ascPochhammer ℂ m).eval s * (m ! : ℂ))) *
          Hypergeometric.generalizedCoeff (a ∘ Fin.castSucc) (bsLowerVec hn b a m) t k =
        prefixVal * ordinaryHypergeometricCoefficient (b1 - aL) (b2 - aL) (s + k) m) ∧
      Summable (fun m : ℕ ↦
        ‖C * ((ascPochhammer ℂ m).eval (b1 - aL) * (ascPochhammer ℂ m).eval (b2 - aL) /
            ((ascPochhammer ℂ m).eval s * (m ! : ℂ))) *
          Hypergeometric.generalizedCoeff (a ∘ Fin.castSucc) (bsLowerVec hn b a m) t k‖) := by
  intro aL b1 b2 s C prefixVal
  have haL_np : ∀ j : ℕ, aL + j ≠ 0 := fun j h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hs_shift : ∀ r m : ℕ, (s + r) + m ≠ 0 := fun r m ↦ by
    simpa [add_assoc, Nat.cast_add] using hs (r + m)
  have hpre_ne : (∏ j : Fin (n - 2), (ascPochhammer ℂ k).eval (b ⟨j.val, by omega⟩)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ ascPochhammer_eval_ne_zero_complex (hb ⟨j.val, by omega⟩) k
  have hf_eq : ∀ m : ℕ,
      C * ((ascPochhammer ℂ m).eval (b1 - aL) * (ascPochhammer ℂ m).eval (b2 - aL) /
          ((ascPochhammer ℂ m).eval s * (m ! : ℂ))) *
        Hypergeometric.generalizedCoeff (a ∘ Fin.castSucc) (bsLowerVec hn b a m) t k =
      prefixVal * ordinaryHypergeometricCoefficient (b1 - aL) (b2 - aL) (s + k) m := fun m ↦
    (bs_inner_term_eq hn a b t C k m hpre_ne
      (ascPochhammer_eval_ne_zero_complex hs k) (ascPochhammer_eval_ne_zero_complex hs m)
      (ascPochhammer_eval_ne_zero_complex (hs_shift m) k)
      (ascPochhammer_eval_ne_zero_complex (hs_shift k) m)).symm
  have hbal : 0 < ((s + k) - (b1 - aL) - (b2 - aL)).re := by
    have heq : (s + k) - (b1 - aL) - (b2 - aL) = aL + k := by dsimp [s]; ring
    rw [heq, Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hgauss := (Complex.hasSum_ordinaryHypergeometricCoefficient (hs_shift k) hbal).mul_left
    prefixVal
  have hGaL : Complex.Gamma aL ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ haL_np m (by linear_combination hm)
  have hGb1 : Complex.Gamma b1 ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ hb ⟨n - 1, by omega⟩ m
      (by dsimp [b1] at hm; linear_combination hm)
  have hGb2 : Complex.Gamma b2 ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ hb ⟨n - 2, by omega⟩ m
      (by dsimp [b2] at hm; linear_combination hm)
  have hGs : Complex.Gamma s ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ hs m (by dsimp [s, b1, b2, aL] at hm; linear_combination hm)
  have hp_s : (ascPochhammer ℂ k).eval s ≠ 0 := ascPochhammer_eval_ne_zero_complex hs k
  have hp_b1 : (ascPochhammer ℂ k).eval b1 ≠ 0 :=
    ascPochhammer_eval_ne_zero_complex (hb ⟨n - 1, by omega⟩) k
  have hp_b2 : (ascPochhammer ℂ k).eval b2 ≠ 0 :=
    ascPochhammer_eval_ne_zero_complex (hb ⟨n - 2, by omega⟩) k
  have hval :
      prefixVal *
        (Complex.Gamma (s + k) * Complex.Gamma ((s + k) - (b1 - aL) - (b2 - aL)) /
          (Complex.Gamma ((s + k) - (b1 - aL)) * Complex.Gamma ((s + k) - (b2 - aL)))) =
        Hypergeometric.generalizedCoeff a b t k := by
    rw [show (s + k) - (b1 - aL) - (b2 - aL) = aL + k by dsimp [s]; ring,
      show (s + k) - (b1 - aL) = b2 + k by dsimp [s]; ring,
      show (s + k) - (b2 - aL) = b1 + k by dsimp [s]; ring,
      complex_Gamma_add_nat_eq_pochhammer_mul hs k,
      complex_Gamma_add_nat_eq_pochhammer_mul haL_np k,
      complex_Gamma_add_nat_eq_pochhammer_mul (hb ⟨n - 2, by omega⟩) k,
      complex_Gamma_add_nat_eq_pochhammer_mul (hb ⟨n - 1, by omega⟩) k,
      Hypergeometric.generalizedCoeff_def, Fin.prod_univ_castSucc,
      fin_prod_split_last_two hn (fun j ↦ (ascPochhammer ℂ k).eval (b j))]
    have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    dsimp only [s, aL, b1, b2] at hGaL hGb1 hGb2 hGs hp_s hp_b1 hp_b2
    dsimp only [prefixVal, C, s, aL, b1, b2]
    field_simp [hGaL, hGb1, hGb2, hGs, hp_s, hp_b1, hp_b2, hpre_ne, hkf]
  refine ⟨?_, hf_eq, ?_⟩
  · rw [← hval]; exact hgauss.congr_fun fun m ↦ hf_eq m
  · refine ((Complex.summable_norm_ordinaryHypergeometricCoefficient (hs_shift k) hbal).mul_left
      ‖prefixVal‖).congr fun m ↦ ?_
    rw [hf_eq m]; exact (norm_mul prefixVal _).symm

private lemma bs_outer_summable_complex {n : ℕ} (hn : 2 ≤ n)
    {a : Fin (n + 1) → ℂ} {b : Fin n → ℂ}
    (haL : 0 < (a (Fin.last n)).re) (hb : Hypergeometric.NonResonantLower b)
    (hs : ∀ m : ℕ, b ⟨n - 1, by omega⟩ + b ⟨n - 2, by omega⟩ - a (Fin.last n) + m ≠ 0)
    {t : ℂ} (ht : ‖t‖ < 1) :
    let aL := a (Fin.last n)
    let b1 := b ⟨n - 1, by omega⟩
    let b2 := b ⟨n - 2, by omega⟩
    let s := b1 + b2 - aL
    let C := Complex.Gamma b1 * Complex.Gamma b2 / (Complex.Gamma aL * Complex.Gamma s)
    Summable fun k : ℕ ↦ ∑' m : ℕ,
      ‖C * ((ascPochhammer ℂ m).eval (b1 - aL) * (ascPochhammer ℂ m).eval (b2 - aL) /
          ((ascPochhammer ℂ m).eval s * (m ! : ℂ))) *
        Hypergeometric.generalizedCoeff (a ∘ Fin.castSucc) (bsLowerVec hn b a m) t k‖ := by
  intro aL b1 b2 s C
  let prefixVal : ℕ → ℂ := fun k ↦
    C * ((∏ i : Fin n, (ascPochhammer ℂ k).eval (a i.castSucc)) /
      ((k ! : ℂ) * (∏ j : Fin (n - 2), (ascPochhammer ℂ k).eval (b ⟨j.val, by omega⟩)) *
        (ascPochhammer ℂ k).eval s)) * t ^ k
  have hpre_sum : Summable fun k : ℕ ↦ ‖prefixVal k‖ := by
    have hb0 : Hypergeometric.NonResonantLower (bsLowerVec hn b a 0) := fun j m ↦ by
      rw [bsLowerVec_def]; dsimp only; split_ifs
      · intro h0; exact hs m (by linear_combination h0)
      · exact hb ⟨j.val, by omega⟩ m
    have hbase := (summable_norm_generalizedCoeff_of_norm_lt_one (by omega)
      (a ∘ Fin.castSucc) hb0 ht).mul_left ‖C‖
    refine hbase.congr fun k ↦ ?_
    have hden0 : (∏ j : Fin (n - 1), (ascPochhammer ℂ k).eval (bsLowerVec hn b a 0 j)) =
        (∏ j : Fin (n - 2), (ascPochhammer ℂ k).eval (b ⟨j.val, by omega⟩)) *
          (ascPochhammer ℂ k).eval s := by
      rw [fin_prod_split_last_one hn]
      congr 1
      · refine prod_congr rfl fun j _ ↦ ?_
        rw [bsLowerVec_of_lt hn b a 0 (by dsimp; have := j.isLt; omega)]
      · rw [bsLowerVec_last, Nat.cast_zero, add_zero, add_comm b2 b1]
    have hpeq : prefixVal k =
        C * Hypergeometric.generalizedCoeff (a ∘ Fin.castSucc) (bsLowerVec hn b a 0) t k := by
      rw [Hypergeometric.generalizedCoeff_def, hden0]
      simp only [Function.comp_apply, prefixVal]; ring
    rw [hpeq]; exact (norm_mul C _).symm
  let R : ℝ := ‖b1 - aL‖ + ‖b2 - aL‖ + 2
  have hR_pos : 0 < R := by dsimp [R]; positivity
  obtain ⟨K, hK⟩ := exists_nat_ge (‖s‖ + R)
  rw [← summable_nat_add_iff K]
  have hdom_m :
      Summable fun m : ℕ ↦ ordinaryHypergeometricCoefficient ‖b1 - aL‖ ‖b2 - aL‖ R m := by
    have h := Real.summable_ordinaryHypergeometricCoefficient (a := ‖b1 - aL‖) (b := ‖b2 - aL‖)
      (c := R) (fun _ ↦ by positivity) (by dsimp [R]; linarith)
    refine h.congr fun m ↦ abs_of_nonneg ?_
    simp only [ordinaryHypergeometricCoefficient]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      ((norm_nonneg _).trans (norm_ascPochhammer_le_real (b1 - aL) m)))
      ((norm_nonneg _).trans (norm_ascPochhammer_le_real (b2 - aL) m)))
      (inv_nonneg.mpr (ascPochhammer_eval_pos_real hR_pos m).le)
  let M : ℝ := ∑' m : ℕ, ordinaryHypergeometricCoefficient ‖b1 - aL‖ ‖b2 - aL‖ R m
  refine (((summable_nat_add_iff K).mpr hpre_sum).mul_right M).of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [← tsum_mul_left]
  have hrow := bs_inner_gauss_hasSum_complex hn haL hb hs t (k + K)
  refine hrow.2.2.tsum_le_tsum (fun m ↦ ?_) (hdom_m.mul_left ‖prefixVal (k + K)‖)
  rw [hrow.2.1 m, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simp only [ordinaryHypergeometricCoefficient, norm_mul, norm_inv, Complex.norm_natCast]
  have hden_le : (ascPochhammer ℝ m).eval R ≤ ‖(ascPochhammer ℂ m).eval (s + (k + K : ℕ))‖ := by
    refine real_ascPochhammer_le_norm hR_pos.le (fun j ↦ ?_) m
    have htri : (k : ℝ) + (K : ℝ) + (j : ℝ) ≤ ‖s + ((k + K : ℕ) : ℂ) + (j : ℂ)‖ + ‖s‖ := by
      have h1 : (((k + K + j : ℕ) : ℂ)) = (s + ((k + K : ℕ) : ℂ) + (j : ℂ)) + (-s) := by
        push_cast; ring
      have h2 := norm_add_le (s + ((k + K : ℕ) : ℂ) + (j : ℂ)) (-s)
      rw [← h1, Complex.norm_natCast, norm_neg] at h2
      simpa [Nat.cast_add, add_assoc] using h2
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hR_m_pos : 0 < (ascPochhammer ℝ m).eval R := ascPochhammer_eval_pos_real hR_pos m
  have hnum_le :
      ‖(ascPochhammer ℂ m).eval (b1 - aL)‖ * ‖(ascPochhammer ℂ m).eval (b2 - aL)‖ ≤
        (ascPochhammer ℝ m).eval ‖b1 - aL‖ * (ascPochhammer ℝ m).eval ‖b2 - aL‖ :=
    mul_le_mul (norm_ascPochhammer_le_real _ m) (norm_ascPochhammer_le_real _ m)
      (norm_nonneg _) ((norm_nonneg _).trans (norm_ascPochhammer_le_real _ m))
  have hinv_le : (‖(ascPochhammer ℂ m).eval (s + (k + K : ℕ))‖)⁻¹ ≤
      ((ascPochhammer ℝ m).eval R)⁻¹ := inv_anti₀ hR_m_pos hden_le
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (mul_le_mul hnum_le hinv_le (inv_nonneg.mpr (norm_nonneg _))
      (mul_nonneg ((norm_nonneg _).trans (norm_ascPochhammer_le_real _ m))
        ((norm_nonneg _).trans (norm_ascPochhammer_le_real _ m))))
    (by positivity : (0 : ℝ) ≤ (m ! : ℝ)⁻¹)

/-- **Complex Bühring–Srivastava recurrence for `_{n+1}F_n`** (Section 3.1, Eq (82)):
for `2 ≤ n`, complex parameters `a : Fin (n + 1) → ℂ`, `b : Fin n → ℂ` with `0 < (a_{n+1}).re`,
`NonResonantLower b`, and non-pole balance `b_n + b_{n-1} - a_{n+1} + m ≠ 0` (`∀ m : ℕ`), and
every `t : ℂ` in the open unit disk `‖t‖ < 1`,
```
_{n+1}F_n(a; b; t) =
  (Γ(b_n) Γ(b_{n-1}) / (Γ(a_{n+1}) Γ(b_n + b_{n-1} - a_{n+1}))) *
  ∑' m, ((b_n - a_{n+1})_m (b_{n-1} - a_{n+1})_m / ((b_n + b_{n-1} - a_{n+1})_m m!)) *
    _nF_{n-1}(a₁,...,a_n; b₁,...,b_{n-2}, b_{n-1} + b_n - a_{n+1} + m; t).
``` -/
theorem generalized_buhringSrivastava_recurrence_complex {n : ℕ} (hn : 2 ≤ n)
    {a : Fin (n + 1) → ℂ} {b : Fin n → ℂ}
    (haL : 0 < (a (Fin.last n)).re) (hb : Hypergeometric.NonResonantLower b)
    (hs : ∀ m : ℕ, b ⟨n - 1, by omega⟩ + b ⟨n - 2, by omega⟩ - a (Fin.last n) + m ≠ 0)
    {t : ℂ} (ht : ‖t‖ < 1) :
    let aL := a (Fin.last n)
    let b1 := b ⟨n - 1, by omega⟩
    let b2 := b ⟨n - 2, by omega⟩
    Hypergeometric.generalized a b t =
      (Complex.Gamma b1 * Complex.Gamma b2 /
        (Complex.Gamma aL * Complex.Gamma (b1 + b2 - aL))) *
        ∑' m : ℕ,
          ((ascPochhammer ℂ m).eval (b1 - aL) * (ascPochhammer ℂ m).eval (b2 - aL) /
            ((ascPochhammer ℂ m).eval (b1 + b2 - aL) * (m ! : ℂ))) *
          Hypergeometric.generalized (a ∘ Fin.castSucc) (bsLowerVec hn b a m) t := by
  intro aL b1 b2
  have hsum_g : HasSum (Hypergeometric.generalizedCoeff a b t) (Hypergeometric.generalized a b t) :=
    (Hypergeometric.summable_generalizedCoeff_of_norm_lt_one le_rfl a hb ht).hasSum
  have hcol := hasSum_tsum_of_summable_norm
    (fun k ↦ (bs_inner_gauss_hasSum_complex hn haL hb hs t k).2.2)
    (bs_outer_summable_complex hn haL hb hs ht)
    (fun k ↦ (bs_inner_gauss_hasSum_complex hn haL hb hs t k).1) hsum_g
  rw [← hcol.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [Hypergeometric.generalized_def, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by ring

/-- **Counterexample to the literal typo in Section 3.1, Eq (82)**:
at `n = 2`, `a = ![1, 2, 1/2]`, `b = ![2, 2]`, `t = 0`, we have `₃F₂(a; b; 0) = 1`, whereas
replacing `(b₁ - a₃)_m = (3/2)_m` by the preprint's literal `(b₁ - a₁)_m = (1)_m` yields
`(Γ(2) Γ(2) / (Γ(1/2) Γ(7/2))) * ₂F₁(3/2, 1; 7/2; 1) = 4 / (3 * π) ≠ 1`. -/
theorem buhringSrivastava_eq1142_literal_ne :
    let a : Fin 3 → ℝ := ![1, 2, 1 / 2]
    let b : Fin 2 → ℝ := ![2, 2]
    Hypergeometric.generalized a b (0 : ℝ) ≠
      (Real.Gamma (b 1) * Real.Gamma (b 0) /
        (Real.Gamma (a 2) * Real.Gamma (b 1 + b 0 - a 2))) *
      ∑' m : ℕ,
        ((ascPochhammer ℝ m).eval (b 1 - a 2) * (ascPochhammer ℝ m).eval (b 0 - a 0) /
          ((ascPochhammer ℝ m).eval (b 1 + b 0 - a 2) * (m ! : ℝ))) *
        Hypergeometric.generalized (a ∘ Fin.castSucc)
          (bsLowerVec (le_refl 2) b a m) (0 : ℝ) := by
  intro a b; simp_rw [Hypergeometric.generalized_zero, mul_one]
  rw [show a 0 = 1 from rfl, show a 2 = 1 / 2 from rfl,
    show b 0 = 2 from rfl, show b 1 = 2 from rfl]
  have htsum : (∑' m : ℕ,
      (ascPochhammer ℝ m).eval (2 - 1 / 2) * (ascPochhammer ℝ m).eval (2 - 1) /
        ((ascPochhammer ℝ m).eval (2 + 2 - 1 / 2) * (m ! : ℝ))) =
      Real.Gamma (7 / 2) * Real.Gamma 1 / (Real.Gamma 2 * Real.Gamma (5 / 2)) := by
    have hgauss := Real.tsum_ordinaryHypergeometricCoefficient
      (a := (3 / 2 : ℝ)) (b := 1) (c := 7 / 2) (fun _ ↦ by positivity) (by norm_num)
    rw [show (7 / 2 : ℝ) - 3 / 2 - 1 = 1 by norm_num, show (7 / 2 : ℝ) - 3 / 2 = 2 by norm_num,
      show (7 / 2 : ℝ) - 1 = 5 / 2 by norm_num] at hgauss
    rw [← hgauss]; refine tsum_congr fun m ↦ ?_
    simp only [ordinaryHypergeometricCoefficient, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) + 2 - 1 / 2 = 7 / 2 by norm_num]; ring
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hG52 : Real.Gamma (5 / 2 : ℝ) = (3 / 4) * Real.sqrt Real.pi := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG32]; ring
  have hG72 : Real.Gamma (7 / 2 : ℝ) = (15 / 8) * Real.sqrt Real.pi := by
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG52]; ring
  rw [htsum, show (2 : ℝ) + 2 - 1 / 2 = 7 / 2 by norm_num, Real.Gamma_one, hG2, hG52, hG72,
    Real.Gamma_one_half_eq]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hrhs_eq : 1 * 1 / (Real.sqrt Real.pi * (15 / 8 * Real.sqrt Real.pi)) *
      (15 / 8 * Real.sqrt Real.pi * 1 / (1 * (3 / 4 * Real.sqrt Real.pi))) = 4 / (3 * Real.pi) := by
    field_simp [hsq, Real.pi_ne_zero]; nlinarith [Real.mul_self_sqrt Real.pi_pos.le]
  rw [hrhs_eq]; intro heq
  have hmul := congrArg (fun x : ℝ ↦ x * (3 * Real.pi)) heq
  rw [one_mul, div_mul_cancel₀ _ (mul_ne_zero three_ne_zero Real.pi_ne_zero)] at hmul
  linarith [Real.pi_gt_three]

end BuhringSrivastava

/-! ### 4. Contiguous Functions of `Li_n^F(t)` -/
section ContiguousFunctions

/-- Shifting one upper parameter of `Li_n^F(t)` up by `1` lowers the index by `1` (Section 3.2):
for `1 ≤ n` and `‖t‖ < 1`, the shifted hypergeometric series converges and satisfies
`t * _{n+1}F_n(\vec{1}^+_{n+1}; \vec{2}_n; t) = Li_{n-1}^F(t)`. -/
theorem shift_upper_pos_eq_polylogHG {n : ℕ} (hn : 1 ≤ n) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable
        (Hypergeometric.generalizedCoeff (shiftLastVec (1 : ℂ) (n + 1) 1) (constVec (2 : ℂ) n) t) ∧
      t * Hypergeometric.generalized (shiftLastVec (1 : ℂ) (n + 1) 1) (constVec (2 : ℂ) n) t =
        polylogHG (n - 1) t := by
  have hb : Hypergeometric.NonResonantLower (constVec (2 : ℂ) n) := fun _ m h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [constVec_apply, Complex.add_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  refine ⟨Hypergeometric.summable_generalizedCoeff_of_norm_lt_one le_rfl _ hb ht, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, polylogHG_def]
  congr 1
  rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def]
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_castSucc, shiftLastVec_last,
    generalizedCoeff_constOne_constTwo]
  have hpre : (∏ i : Fin (m + 1), (ascPochhammer ℂ k).eval
      (shiftLastVec (1 : ℂ) (m + 1 + 1) 1 i.castSucc)) = ((k ! : ℂ) ^ (m + 1)) := by
    simp only [shiftLastVec_castSucc, ascPochhammer_eval_one', prod_const, card_univ,
      Fintype.card_fin]
  rw [hpre]
  simp only [constVec_apply, one_add_one_eq_two, ascPochhammer_eval_two', prod_const, card_univ,
    Fintype.card_fin]
  have hfac : ((k + 1)! : ℂ) = (k + 1 : ℂ) * (k ! : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [hfac, mul_pow, pow_succ, pow_succ]
  field_simp [hkf, hk1]

/-- Shifting one lower parameter of `Li_n^F(t)` down by `1` lowers the index by `1` (Section 3.2):
for `1 ≤ n` and `‖t‖ < 1`, the shifted hypergeometric series converges and satisfies
`t * _{n+1}F_n(\vec{1}_{n+1}; \vec{2}^-_n; t) = Li_{n-1}^F(t)`. -/
theorem shift_lower_neg_eq_polylogHG {n : ℕ} (hn : 1 ≤ n) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable
        (Hypergeometric.generalizedCoeff (constVec (1 : ℂ) (n + 1))
          (shiftLastVec (2 : ℂ) n (-1)) t) ∧
      t * Hypergeometric.generalized (constVec (1 : ℂ) (n + 1)) (shiftLastVec (2 : ℂ) n (-1)) t =
        polylogHG (n - 1) t := by
  have hb : Hypergeometric.NonResonantLower (shiftLastVec (2 : ℂ) n (-1)) := fun j m h0 ↦ by
    have hre := congrArg Complex.re h0
    rw [shiftLastVec_def] at hre
    dsimp only at hre
    split_ifs at hre <;>
      simp only [Complex.add_re, Complex.neg_re, Complex.re_ofNat, Complex.one_re,
        Complex.natCast_re, Complex.zero_re] at hre <;>
      linarith [Nat.cast_nonneg (α := ℝ) m]
  refine ⟨Hypergeometric.summable_generalizedCoeff_of_norm_lt_one le_rfl _ hb ht, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, polylogHG_def]
  congr 1
  rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def]
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_castSucc (fun j ↦ (ascPochhammer ℂ k).eval (shiftLastVec (2 : ℂ) (m + 1) (-1) j)),
    shiftLastVec_last, generalizedCoeff_constOne_constTwo]
  have hpre : (∏ i : Fin m, (ascPochhammer ℂ k).eval
      (shiftLastVec (2 : ℂ) (m + 1) (-1) i.castSucc)) = (((k + 1)! : ℂ) ^ m) := by
    simp only [shiftLastVec_castSucc, ascPochhammer_eval_two', prod_const, card_univ,
      Fintype.card_fin]
  rw [hpre, show (2 : ℂ) + -1 = 1 by ring, ascPochhammer_eval_one']
  simp only [constVec_apply, ascPochhammer_eval_one', prod_const, card_univ, Fintype.card_fin]
  have hfac : ((k + 1)! : ℂ) = (k + 1 : ℂ) * (k ! : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [hfac, mul_pow, pow_succ ((k ! : ℂ)), pow_succ ((k ! : ℂ))]
  field_simp [hkf, hk1]

/-- Equivalence of the two contiguous index-lowering shifts on the open unit disk (Section 3.2):
for `1 ≤ n` and `‖t‖ < 1`, both shifted series converge and shifting an upper parameter up by `1`
equals shifting a lower parameter down by `1`. -/
theorem shift_upper_pos_eq_shift_lower_neg {n : ℕ} (hn : 1 ≤ n) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable
        (Hypergeometric.generalizedCoeff (shiftLastVec (1 : ℂ) (n + 1) 1) (constVec (2 : ℂ) n) t) ∧
      Summable
        (Hypergeometric.generalizedCoeff (constVec (1 : ℂ) (n + 1))
          (shiftLastVec (2 : ℂ) n (-1)) t) ∧
      t * Hypergeometric.generalized (shiftLastVec (1 : ℂ) (n + 1) 1) (constVec (2 : ℂ) n) t =
        t * Hypergeometric.generalized (constVec (1 : ℂ) (n + 1))
          (shiftLastVec (2 : ℂ) n (-1)) t := by
  have h1 := shift_upper_pos_eq_polylogHG hn ht
  have h2 := shift_lower_neg_eq_polylogHG hn ht
  exact ⟨h1.1, h2.1, h1.2.trans h2.2.symm⟩

/-- Shifting an upper parameter of `Li_n^F(t)` down by `1` yields the identity function
(Section 3.2): `t * _{n+1}F_n(\vec{1}^-_{n+1}; \vec{2}_n; t) = t`. -/
theorem shift_upper_neg_eq_id (n : ℕ) (t : ℂ) :
    t * Hypergeometric.generalized (shiftLastVec (1 : ℂ) (n + 1) (-1)) (constVec (2 : ℂ) n) t =
      t := by
  have h1 : Hypergeometric.generalized (shiftLastVec (1 : ℂ) (n + 1) (-1)) (constVec (2 : ℂ) n) t =
      1 := by
    refine Hypergeometric.generalized_eq_one_of_upper_zero
      (constVec (2 : ℂ) n) t (i₀ := Fin.last n) ?_
    rw [shiftLastVec_last]; ring
  rw [h1, mul_one]

/-- Repaired Bessel closed form for `₀F₁(; 3; t)` (Section 3.2):
for real `t > 0`, `₀F₁(; 3; t) = (2 / t) * (I_0(2 √t) - I_1(2 √t) / √t)`. -/
theorem generalized_zero_one_three_eq_besselI {t : ℝ} (ht : 0 < t) :
    Hypergeometric.generalized (Fin.elim0 : Fin 0 → ℝ) ![(3 : ℝ)] t =
      (2 / t) * (Real.besselI 0 (2 * Real.sqrt t) -
        (1 / Real.sqrt t) * Real.besselI 1 (2 * Real.sqrt t)) := by
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h0 : HasSum (fun k : ℕ ↦ t ^ k / ((k ! : ℝ) * (k ! : ℝ)))
      (Real.besselI 0 (2 * Real.sqrt t)) := by
    have hb0 := Real.hasSum_besselI_natCast 0 (2 * Real.sqrt t)
    rw [Nat.cast_zero] at hb0
    exact hb0.congr_fun fun k ↦ by
      rw [mul_div_cancel_left₀ _ two_ne_zero, add_zero, pow_mul, hsq, add_zero]
  have h1 : HasSum (fun k : ℕ ↦ t ^ k / ((k ! : ℝ) * ((k + 1)! : ℝ)))
      ((1 / Real.sqrt t) * Real.besselI 1 (2 * Real.sqrt t)) := by
    have hb1 := (Real.hasSum_besselI_natCast 1 (2 * Real.sqrt t)).mul_left (1 / Real.sqrt t)
    rw [Nat.cast_one] at hb1
    exact hb1.congr_fun fun k ↦ by
      rw [mul_div_cancel_left₀ _ two_ne_zero, pow_succ, pow_mul, hsq]; field_simp [hsq_pos.ne']
  have hdiff := (hasSum_nat_add_iff' 1).mpr (h0.sub h1)
  have h0term : ∑ i ∈ range 1, (t ^ i / ((i ! : ℝ) * (i ! : ℝ)) -
      t ^ i / ((i ! : ℝ) * ((i + 1)! : ℝ))) = 0 := by simp [Nat.factorial]
  rw [h0term, sub_zero] at hdiff
  have hres := hdiff.mul_left (2 / t)
  rw [Hypergeometric.generalized_def, ← hres.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_zero, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, one_mul]
  rw [eq_div_of_mul_eq two_ne_zero (ascPochhammer_eval_three' (R := ℝ) j), pow_succ,
    Nat.factorial_succ (j + 1), Nat.factorial_succ j]
  push_cast
  field_simp [ht.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
    (by positivity : (j + 1 : ℝ) ≠ 0), (by positivity : (j + 2 : ℝ) ≠ 0)]
  ring

/-- Repaired exponential closed form for `₁F₁(1; 3; t)` (Section 3.2):
for `t ≠ 0`, `₁F₁(1; 3; t) = (2 / t ^ 2) * (exp t - 1 - t)`. -/
theorem generalized_one_one_three_eq_exp {t : ℝ} (ht : t ≠ 0) :
    Hypergeometric.generalized ![(1 : ℝ)] ![3] t = (2 / t ^ 2) * (Real.exp t - 1 - t) := by
  have hexp : HasSum (fun n : ℕ ↦ t ^ n / (n ! : ℝ)) (Real.exp t) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp t
  rw [← hasSum_nat_add_iff' 2] at hexp
  have hhead : ∑ i ∈ range 2, t ^ i / (i ! : ℝ) = 1 + t := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hhead, show Real.exp t - (1 + t) = Real.exp t - 1 - t by ring] at hexp
  rw [Hypergeometric.generalized_def, ← (hexp.mul_left (2 / t ^ 2)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, ascPochhammer_eval_one']
  rw [eq_div_of_mul_eq two_ne_zero (ascPochhammer_eval_three' (R := ℝ) k), pow_add]
  field_simp [ht, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 2))]

/-- Repaired exact polylogarithm closed form for `Li_n^{F+1}(t)` (Section 3.2):
for `1 ≤ n`, `‖t‖ < 1`, and `t ≠ 0`,
```
_{n+1}F_n(\vec{1}_{n+1}; \vec{2}^+_n; t) =
  2 * ((∑ j ∈ Icc 1 n, (-1)^(n - j) * Li_j(t) / t) + (-1)^n * (Li_1(t) - t) / t^2).
``` -/
theorem generalized_shiftLast_one_eq_sum_polylog {n : ℕ} (hn : 1 ≤ n) {t : ℂ}
    (ht : ‖t‖ < 1) (ht0 : t ≠ 0) :
    Hypergeometric.generalized (constVec (1 : ℂ) (n + 1)) (shiftLastVec (2 : ℂ) n 1) t =
      2 * ((∑ j ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (n - j) * Complex.polylog (j : ℂ) t / t) +
        (-1 : ℂ) ^ n * (Complex.polylog 1 t - t) / t ^ 2) := by
  have hcoeff : ∀ k : ℕ,
      Hypergeometric.generalizedCoeff (constVec (1 : ℂ) (n + 1)) (shiftLastVec (2 : ℂ) n 1) t k =
        2 * t ^ k / ((k + 1 : ℂ) ^ n * (k + 2 : ℂ)) := fun k ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_castSucc (fun j ↦ (ascPochhammer ℂ k).eval (shiftLastVec (2 : ℂ) (m + 1) 1 j)),
      shiftLastVec_last]
    have hpre : (∏ i : Fin m, (ascPochhammer ℂ k).eval
        (shiftLastVec (2 : ℂ) (m + 1) 1 i.castSucc)) = (((k + 1)! : ℂ) ^ m) := by
      simp only [shiftLastVec_castSucc, ascPochhammer_eval_two', prod_const, card_univ,
        Fintype.card_fin]
    rw [hpre, show (2 : ℂ) + 1 = 3 by ring,
      eq_div_of_mul_eq two_ne_zero (ascPochhammer_eval_three' (R := ℂ) k)]
    simp only [constVec_apply, ascPochhammer_eval_one', prod_const, card_univ, Fintype.card_fin]
    have hfac1 : ((k + 1)! : ℂ) = (k + 1 : ℂ) * (k ! : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : ((k + 2)! : ℂ) = (k + 2 : ℂ) * ((k + 1)! : ℂ) := by
      rw [Nat.factorial_succ (k + 1)]; push_cast; ring
    rw [hfac2, hfac1, mul_pow, pow_succ ((k ! : ℂ)), pow_succ ((k ! : ℂ)), pow_succ ((k + 1 : ℂ))]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      (by exact_mod_cast Nat.succ_ne_zero k : (k + 1 : ℂ) ≠ 0),
      (by exact_mod_cast Nat.succ_ne_zero (k + 1) : (k + 2 : ℂ) ≠ 0)]
  have hpf : ∀ (m k : ℕ),
      (1 : ℂ) / ((k + 1 : ℂ) ^ m * (k + 2 : ℂ)) =
        (∑ j ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (m - j) / ((k + 1 : ℂ) ^ j)) +
          (-1 : ℂ) ^ m / (k + 2 : ℂ) := fun m k ↦ by
    have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hk2 : (k + 2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
    induction m with
    | zero => simp
    | succ r ih =>
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, sum_insert (by simp), Nat.sub_self, pow_zero]
      have hsum_shift :
          (∑ j ∈ Finset.Icc 1 r, (-1 : ℂ) ^ (r + 1 - j) / ((k + 1 : ℂ) ^ j)) =
            -(∑ j ∈ Finset.Icc 1 r, (-1 : ℂ) ^ (r - j) / ((k + 1 : ℂ) ^ j)) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun j hj ↦ by
          rw [show r + 1 - j = (r - j) + 1 by have := (Finset.mem_Icc.mp hj).2; omega, pow_succ]
          ring
      have hstep : (1 : ℂ) / ((k + 1 : ℂ) ^ (r + 1) * (k + 2 : ℂ)) =
          1 / ((k + 1 : ℂ) ^ (r + 1)) - 1 / ((k + 1 : ℂ) ^ r * (k + 2 : ℂ)) := by
        rw [pow_succ]; field_simp [hk1, hk2, pow_ne_zero r hk1]; ring
      rw [hsum_shift, hstep, ih, pow_succ]; ring
  have hpoly : ∀ j : ℕ,
      HasSum (fun k : ℕ ↦ t ^ k / ((k + 1 : ℂ) ^ j)) (Complex.polylog (j : ℂ) t / t) := fun j ↦
    ((Complex.hasSum_polylog (j : ℂ) ht).div_const t).congr_fun fun k ↦ by
      rw [Complex.cpow_natCast, pow_succ', mul_div_assoc, mul_div_cancel_left₀ _ ht0]
  have htail : HasSum (fun k : ℕ ↦ t ^ k / (k + 2 : ℂ)) ((Complex.polylog 1 t - t) / t ^ 2) := by
    have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_polylog 1 ht)
    simp only [Finset.range_one, sum_singleton, Nat.cast_zero, zero_add, pow_one,
      Complex.one_cpow, div_one] at h
    refine (h.div_const (t ^ 2)).congr_fun fun k ↦ ?_
    rw [Complex.cpow_one, Nat.cast_add, Nat.cast_one, pow_add, pow_add, pow_one,
      show (k : ℂ) + 1 + 1 = (k : ℂ) + 2 by ring]
    field_simp [ht0, (by exact_mod_cast Nat.succ_ne_zero (k + 1) : (k : ℂ) + 2 ≠ 0)]
  have hsum_fin :
      HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (n - j) * (t ^ k / ((k + 1 : ℂ) ^ j)))
        (∑ j ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (n - j) * Complex.polylog (j : ℂ) t / t) :=
    hasSum_sum fun j _ ↦ by simpa [mul_div_assoc] using (hpoly j).mul_left ((-1 : ℂ) ^ (n - j))
  have htot := (hsum_fin.add (htail.mul_left ((-1 : ℂ) ^ n))).mul_left (2 : ℂ)
  have hcongr : ∀ k : ℕ,
      2 * ((∑ j ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (n - j) * (t ^ k / ((k + 1 : ℂ) ^ j))) +
        (-1 : ℂ) ^ n * (t ^ k / (k + 2 : ℂ))) =
      Hypergeometric.generalizedCoeff (constVec (1 : ℂ) (n + 1))
        (shiftLastVec (2 : ℂ) n 1) t k := fun k ↦ by
    rw [hcoeff k, show 2 * t ^ k / ((k + 1 : ℂ) ^ n * (k + 2 : ℂ)) =
      2 * t ^ k * (1 / ((k + 1 : ℂ) ^ n * (k + 2 : ℂ))) by ring, hpf n k, mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    congr 1; · exact sum_congr rfl fun _ _ ↦ by ring
    · ring
  rw [Hypergeometric.generalized_def, (htot.congr_fun fun k ↦ (hcongr k).symm).tsum_eq]
  ring

/-- **Counterexample to the literal piecewise formula for `Li_n^{F+1}(t)` (Section 3.2)**:
the `n = 1` branch fails both for `₁F₁(1; 3; 1) = 2(e - 2) ≠ e - 2` and for the literal
`₂F₁(1, 1; 3; 1) = 2 ≠ e - 2`, and the `n = 2` branch fails for the literal
`₃F₂(1, 1, 1; 2, 3; 1/2) ≠ (-1)^2 * (1 - Li_1(1/2)/(1/2) + (-1)^2 * Li_1(1/2))`. -/
theorem liFPlusOne_eq1206_literal_ne :
    Hypergeometric.generalized ![(1 : ℝ)] ![3] (1 : ℝ) ≠ Real.exp 1 / 1 - 1 / 1 - 1 ∧
      Hypergeometric.generalized (constVec (1 : ℝ) 2) (shiftLastVec (2 : ℝ) 1 1) (1 : ℝ) ≠
        Real.exp 1 / 1 - 1 / 1 - 1 ∧
      Hypergeometric.generalized (constVec (1 : ℂ) 3) (shiftLastVec (2 : ℂ) 2 1) (1 / 2 : ℂ) ≠
        (-1 : ℂ) ^ (2 : ℕ) *
          (1 - Complex.polylog 1 (1 / 2) / (1 / 2) +
            (-1 : ℂ) ^ (2 : ℕ) * Complex.polylog 1 (1 / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [generalized_one_one_three_eq_exp one_ne_zero]; linarith [Real.exp_one_gt_d9]
  · have hv1 : constVec (1 : ℝ) 2 = ![(1 : ℝ), 1] := by funext i; fin_cases i <;> rfl
    have hv2 : shiftLastVec (2 : ℝ) 1 1 = ![(3 : ℝ)] := by
      funext i; fin_cases i; simp [shiftLastVec_def]; norm_num
    rw [hv1, hv2]
    have hg := generalized_two_one_one_div_Gamma_real (a₁ := (1 : ℝ)) (a₂ := 1) (b₁ := 3)
      (fun _ ↦ by positivity) (by norm_num)
    have hG2 : Real.Gamma (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    have hG3 : Real.Gamma (3 : ℝ) = 2 := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, hG2, mul_one]
    rw [show (3 : ℝ) - 1 - 1 = 1 by norm_num, show (3 : ℝ) - 1 = 2 by norm_num, hG3, hG2,
      Real.Gamma_one] at hg
    have hval : Hypergeometric.generalized ![(1 : ℝ), 1] ![3] 1 = 2 := by linarith
    rw [hval]; linarith [Real.exp_one_lt_d9]
  · have h12 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
    have hlog : Complex.polylog 1 (1 / 2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by
      rw [Complex.polylog_one_eq h12, show (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.log_div one_ne_zero two_ne_zero,
        Real.log_one, zero_sub, Complex.ofReal_neg, neg_neg]
    have hterm : ∀ k : ℕ,
        Hypergeometric.generalizedCoeff (constVec (1 : ℂ) 3) (shiftLastVec (2 : ℂ) 2 1)
            (1 / 2 : ℂ) k =
          (((2 * (1 / 2 : ℝ) ^ k / (((k + 1 : ℝ) ^ 2) * (k + 2 : ℝ))) : ℝ) : ℂ) := fun k ↦ by
      rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [constVec_apply, shiftLastVec_def, Fin.val_zero, Fin.val_one, Nat.zero_add,
        OfNat.one_ne_ofNat, ↓reduceIte, one_add_one_eq_two, ascPochhammer_eval_one',
        ascPochhammer_eval_two']
      rw [show (2 : ℂ) + 1 = 3 by norm_num,
        eq_div_of_mul_eq two_ne_zero (ascPochhammer_eval_three' (R := ℂ) k),
        Nat.factorial_succ (k + 1), Nat.factorial_succ k]
      push_cast
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
        (by exact_mod_cast Nat.succ_ne_zero k : (k + 1 : ℂ) ≠ 0),
        (by exact_mod_cast Nat.succ_ne_zero (k + 1) : (k + 2 : ℂ) ≠ 0)]
      ring
    have hsum_r : Summable fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ k / (((k + 1 : ℝ) ^ 2) * (k + 2 : ℝ)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).of_nonneg_of_le
        (fun _ ↦ by positivity) fun k ↦ by
          rw [div_le_iff₀ (by positivity)]
          have hden : (2 : ℝ) ≤ ((k + 1 : ℝ) ^ 2) * (k + 2 : ℝ) := by
            have h1 : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 2 :=
              one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
            have h2 : (2 : ℝ) ≤ (k + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
            nlinarith
          have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
          nlinarith
    have hge : (1 : ℝ) ≤ ∑' k : ℕ, 2 * (1 / 2 : ℝ) ^ k / (((k + 1 : ℝ) ^ 2) * (k + 2 : ℝ)) := by
      simpa using hsum_r.le_tsum 0 (fun _ _ ↦ by positivity)
    rw [hlog]
    intro heq
    have hre := congrArg Complex.re heq
    rw [Hypergeometric.generalized_def] at hre
    simp_rw [hterm] at hre
    rw [← Complex.ofReal_tsum, Complex.ofReal_re,
      show (-1 : ℂ) ^ (2 : ℕ) * (1 - ((Real.log 2 : ℝ) : ℂ) / (1 / 2) +
        (-1 : ℂ) ^ (2 : ℕ) * ((Real.log 2 : ℝ) : ℂ)) = (((1 - Real.log 2 : ℝ) : ℂ)) by
          push_cast; ring,
      Complex.ofReal_re] at hre
    linarith [Real.log_pos one_lt_two]

end ContiguousFunctions

/-! ### 5. Shift-Operator Continuation for `Li_n^F(t)` and `ζ^F(n)` -/
section ShiftContinuation

/-- Universal telescoping factorial identity over `ℝ`:
`∑' m : ℕ, m! / (m + k + 2)! = 1 / ((k + 1) * (k + 1)!)`. -/
theorem hasSum_factorial_div_add_add_two (k : ℕ) :
    HasSum (fun m : ℕ ↦ (m ! : ℝ) / (((m + k + 2)! : ℝ)))
      (1 / (((k + 1 : ℝ)) * ((k + 1)! : ℝ))) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun _ ↦ by positivity]
  have hpart : ∀ N : ℕ,
      ∑ m ∈ range N, (m ! : ℝ) / (((m + k + 2)! : ℝ)) =
        1 / (((k + 1 : ℝ)) * ((k + 1)! : ℝ)) -
          (N ! : ℝ) / (((k + 1 : ℝ)) * (((N + k + 1)! : ℝ))) := fun N ↦ by
    induction N with
    | zero => simp only [sum_range_zero, Nat.factorial_zero, Nat.cast_one, zero_add]; ring
    | succ N ih =>
      rw [sum_range_succ, ih, show N + 1 + k + 1 = N + k + 2 by omega,
        show N + k + 2 = (N + k + 1) + 1 by omega, Nat.factorial_succ N,
        Nat.factorial_succ (N + k + 1)]
      push_cast
      field_simp [(by positivity : (k + 1 : ℝ) ≠ 0),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N + k + 1)),
        (by positivity : ((N + k + 1 : ℝ) + 1) ≠ 0)]
      ring
  simp_rw [hpart]
  have hlim : Tendsto (fun N : ℕ ↦ (N ! : ℝ) / (((k + 1 : ℝ)) * (((N + k + 1)! : ℝ))))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun N ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hle_nat : (N + 1) * N ! ≤ (N + k + 1)! := by
      rw [← Nat.factorial_succ]; exact Nat.factorial_le (by omega)
    have hle : ((N : ℝ) + 1) * (N ! : ℝ) ≤ (((N + k + 1)! : ℝ)) := by exact_mod_cast hle_nat
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hNfac : (0 : ℝ) < (N ! : ℝ) := by exact_mod_cast Nat.factorial_pos N
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) ((N + k + 1)!)]
  simpa using tendsto_const_nhds.sub hlim

/-- Universal telescoping factorial identity over `ℂ`:
`∑' m : ℕ, m! / (m + k + 2)! = 1 / ((k + 1) * (k + 1)!)`. -/
theorem hasSum_factorial_div_add_add_two_complex (k : ℕ) :
    HasSum (fun m : ℕ ↦ (m ! : ℂ) / (((m + k + 2)! : ℂ)))
      (1 / (((k + 1 : ℂ)) * ((k + 1)! : ℂ))) := by
  simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_add,
    Complex.ofReal_natCast] using Complex.hasSum_ofReal.mpr (hasSum_factorial_div_add_add_two k)

/-- Gamma prefactor reduction for `Li_n^F(t)` in Bühring–Srivastava's recurrence (Section 3.2):
`Γ(2) * Γ(2) / (Γ(1) * Γ(2 + 2 - 1)) = 1 / 2`. -/
theorem buhringSrivastava_prefactor_constOne_constTwo :
    Real.Gamma 2 * Real.Gamma 2 / (Real.Gamma 1 * Real.Gamma (2 + 2 - 1)) = 1 / 2 := by
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [show (2 : ℝ) + 2 - 1 = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, hG2, Real.Gamma_one]
  norm_num

/-- Pochhammer factor reduction for `Li_n^F(t)` in Bühring–Srivastava's recurrence (Section 3.2):
`(1)_m * (1)_m / ((3)_m * m!) = 2 / ((m + 1) * (m + 2))`. -/
theorem buhringSrivastava_pochhammer_constOne_constTwo (m : ℕ) :
    (ascPochhammer ℝ m).eval 1 * (ascPochhammer ℝ m).eval 1 /
        ((ascPochhammer ℝ m).eval 3 * (m ! : ℝ)) =
      2 / (((m + 1 : ℝ)) * (m + 2)) := by
  rw [ascPochhammer_eval_one', eq_div_of_mul_eq two_ne_zero (ascPochhammer_eval_three' (R := ℝ) m),
    Nat.factorial_succ (m + 1), Nat.factorial_succ m]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
    (by positivity : (m + 1 : ℝ) ≠ 0), (by positivity : (m + 2 : ℝ) ≠ 0)]
  ring

private lemma generalizedCoeff_constOne_shiftLast (n m k : ℕ) (hn : 2 ≤ n) (t : ℂ) :
    Hypergeometric.generalizedCoeff (constVec (1 : ℂ) n)
        (shiftLastVec (2 : ℂ) (n - 1) ((m : ℂ) + 1)) t k /
      (((m + 1 : ℂ)) * (m + 2)) =
      (t ^ k * (k ! : ℂ) / ((k + 1 : ℂ) ^ (n - 2))) * ((m ! : ℂ) / (((m + k + 2)! : ℂ))) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega,
    Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_castSucc
      (fun j ↦ (ascPochhammer ℂ k).eval (shiftLastVec (2 : ℂ) (r + 1) ((m : ℂ) + 1) j)),
    shiftLastVec_last]
  have hpre : (∏ i : Fin r, (ascPochhammer ℂ k).eval
      (shiftLastVec (2 : ℂ) (r + 1) ((m : ℂ) + 1) i.castSucc)) = (((k + 1)! : ℂ) ^ r) := by
    simp only [shiftLastVec_castSucc, ascPochhammer_eval_two', prod_const, card_univ,
      Fintype.card_fin]
  rw [hpre, show (2 : ℂ) + ((m : ℂ) + 1) = (((m + 2) + 1 : ℕ) : ℂ) by push_cast; ring,
    eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 2)))
      (ascPochhammer_eval_natCast_add_one (R := ℂ) (m + 2) k), show m + 2 + k = m + k + 2 by omega]
  simp only [constVec_apply, ascPochhammer_eval_one', prod_const, card_univ, Fintype.card_fin]
  have hfac_k : ((k + 1)! : ℂ) = (k + 1 : ℂ) * (k ! : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac_m2 : ((m + 2)! : ℂ) = (m + 2 : ℂ) * (m + 1 : ℂ) * (m ! : ℂ) := by
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; push_cast; ring
  have hm2 : (m : ℂ) + 2 ≠ 0 := by
    rw [show (m : ℂ) + 2 = ((m + 2 : ℕ) : ℂ) by push_cast; ring]
    exact_mod_cast Nat.succ_ne_zero (m + 1)
  rw [hfac_k, hfac_m2, mul_pow, pow_succ, pow_succ]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k + 2)),
    (by exact_mod_cast Nat.succ_ne_zero k : (k + 1 : ℂ) ≠ 0),
    (by exact_mod_cast Nat.succ_ne_zero m : (m + 1 : ℂ) ≠ 0), hm2]

/-- **Factored continuation formula for `_{n+1}F_n(\vec{1}_{n+1}; \vec{2}_n; t)`**
(Section 3.2, Eq (89) without the outer `t`):
for every `2 ≤ n` and every `t : ℂ` with `‖t‖ ≤ 1`,
```
HasSum (fun m ↦ _nF_{n-1}(\vec{1}_n; \vec{2}^{+(m+1)}_{n-1}; t) / ((m + 1) * (m + 2)))
  (_{n+1}F_n(\vec{1}_{n+1}; \vec{2}_n; t)).
``` -/
theorem hasSum_generalized_constOne_constTwo_continuation {n : ℕ} (hn : 2 ≤ n)
    {t : ℂ} (ht : ‖t‖ ≤ 1) :
    HasSum
      (fun m : ℕ ↦
        Hypergeometric.generalized (constVec (1 : ℂ) n)
            (shiftLastVec (2 : ℂ) (n - 1) ((m : ℂ) + 1)) t /
          (((m + 1 : ℂ)) * (m + 2)))
      (Hypergeometric.generalized (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n) t) := by
  let f : ℕ → ℕ → ℂ := fun k m ↦
    Hypergeometric.generalizedCoeff (constVec (1 : ℂ) n)
        (shiftLastVec (2 : ℂ) (n - 1) ((m : ℂ) + 1)) t k / (((m + 1 : ℂ)) * (m + 2))
  have hf_eq : ∀ k m : ℕ,
      f k m = (t ^ k * (k ! : ℂ) / ((k + 1 : ℂ) ^ (n - 2))) *
        ((m ! : ℂ) / (((m + k + 2)! : ℂ))) :=
    fun k m ↦ generalizedCoeff_constOne_shiftLast n m k hn t
  have hnorm_inner : ∀ k : ℕ, HasSum (fun m : ℕ ↦ ‖f k m‖) (‖t‖ ^ k / ((k + 1 : ℝ) ^ n)) := by
    intro k
    have h := (hasSum_factorial_div_add_add_two k).mul_left
      (‖t‖ ^ k * (k ! : ℝ) / ((k + 1 : ℝ) ^ (n - 2)))
    have hval : (‖t‖ ^ k * (k ! : ℝ) / ((k + 1 : ℝ) ^ (n - 2))) *
        (1 / (((k + 1 : ℝ)) * ((k + 1)! : ℝ))) = ‖t‖ ^ k / ((k + 1 : ℝ) ^ n) := by
      have hfac : ((k + 1)! : ℝ) = (k + 1 : ℝ) * (k ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpow : (k + 1 : ℝ) ^ n = (k + 1 : ℝ) ^ (n - 2) * (k + 1 : ℝ) * (k + 1 : ℝ) := by
        rw [← pow_succ, ← pow_succ, show n - 2 + 1 + 1 = n by omega]
      rw [hfac, hpow]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
        (by positivity : (k + 1 : ℝ) ≠ 0)]
    rw [← hval]
    refine h.congr_fun fun m ↦ ?_
    rw [hf_eq k m, norm_mul, norm_div, norm_div, norm_mul, norm_pow, norm_pow,
      show ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) by
        simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (k + 1),
      Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
  have hbase : Summable fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ n) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega : 1 < n))
  have hnorm_outer : Summable (fun k : ℕ ↦ ∑' m : ℕ, ‖f k m‖) := by
    refine hbase.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [(hnorm_inner k).tsum_eq]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg t) ht) (by positivity)
  have hrow_hasSum : ∀ k : ℕ,
      HasSum (fun m : ℕ ↦ f k m)
        (Hypergeometric.generalizedCoeff (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n) t k) := by
    intro k
    have h := (hasSum_factorial_div_add_add_two_complex k).mul_left
      (t ^ k * (k ! : ℂ) / ((k + 1 : ℂ) ^ (n - 2)))
    have hval : (t ^ k * (k ! : ℂ) / ((k + 1 : ℂ) ^ (n - 2))) *
        (1 / (((k + 1 : ℂ)) * ((k + 1)! : ℂ))) =
        Hypergeometric.generalizedCoeff (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n) t k := by
      rw [generalizedCoeff_constOne_constTwo]
      have hfac : ((k + 1)! : ℂ) = (k + 1 : ℂ) * (k ! : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpow : (k + 1 : ℂ) ^ n = (k + 1 : ℂ) ^ (n - 2) * (k + 1 : ℂ) * (k + 1 : ℂ) := by
        rw [← pow_succ, ← pow_succ, show n - 2 + 1 + 1 = n by omega]
      rw [hfac, hpow]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
        (by exact_mod_cast Nat.succ_ne_zero k : (k + 1 : ℂ) ≠ 0)]
    rw [← hval]; exact h.congr_fun fun m ↦ hf_eq k m
  have hsum_target : HasSum
      (Hypergeometric.generalizedCoeff (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n) t)
      (Hypergeometric.generalized (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n) t) := by
    rw [Hypergeometric.generalized_def]
    refine Summable.hasSum (hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_).of_norm
    rw [generalizedCoeff_constOne_constTwo, norm_div, norm_pow, norm_pow,
      show ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) by
        simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (k + 1)]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg t) ht) (by positivity)
  exact (hasSum_tsum_of_summable_norm (fun k ↦ (hnorm_inner k).summable) hnorm_outer
    hrow_hasSum hsum_target).congr_fun fun _ ↦ by
      rw [Hypergeometric.generalized_def, ← tsum_div_const]

/-- **Main continuation formula for `Li_n^F(t)`** (Section 3.2, Eq (89)):
for every `2 ≤ n` and every `t : ℂ` with `‖t‖ ≤ 1`,
```
HasSum (fun m ↦ t * (_nF_{n-1}(\vec{1}_n; \vec{2}^{+(m+1)}_{n-1}; t) / ((m + 1) * (m + 2))))
  (Li_n^F(t)).
``` -/
theorem hasSum_polylogHG_continuation {n : ℕ} (hn : 2 ≤ n) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    HasSum
      (fun m : ℕ ↦
        t * (Hypergeometric.generalized (constVec (1 : ℂ) n)
              (shiftLastVec (2 : ℂ) (n - 1) ((m : ℂ) + 1)) t /
            (((m + 1 : ℂ)) * (m + 2))))
      (polylogHG n t) := by
  rw [polylogHG_def]
  exact (hasSum_generalized_constOne_constTwo_continuation hn ht).mul_left t

/-- **Main continuation formula for `ζ^F(n) = ζ(n)`** (Section 3.2, Eq (93)):
for every `2 ≤ n`,
```
HasSum (fun m ↦ _nF_{n-1}(\vec{1}_n; \vec{2}^{+(m+1)}_{n-1}; 1) / ((m + 1) * (m + 2))) (ζ(n)).
``` -/
theorem hasSum_riemannZeta_continuation {n : ℕ} (hn : 2 ≤ n) :
    HasSum
      (fun m : ℕ ↦
        Hypergeometric.generalized (constVec (1 : ℂ) n)
            (shiftLastVec (2 : ℂ) (n - 1) ((m : ℂ) + 1)) 1 /
          (((m + 1 : ℂ)) * (m + 2)))
      (riemannZeta (n : ℂ)) := by
  rw [riemannZeta_nat_eq_constOne_generalized hn]
  exact hasSum_generalized_constOne_constTwo_continuation hn (by norm_num)

/-- **Real continuation formula for `(ζ(n)).re`** (Section 3.2, Eq (93)):
for every `2 ≤ n`,
```
HasSum (fun m ↦ _nF_{n-1}(\vec{1}_n; \vec{2}^{+(m+1)}_{n-1}; 1) / ((m + 1) * (m + 2)))
  ((ζ(n)).re).
``` -/
theorem hasSum_riemannZeta_re_continuation {n : ℕ} (hn : 2 ≤ n) :
    HasSum
      (fun m : ℕ ↦
        Hypergeometric.generalized (constVec (1 : ℝ) n)
            (shiftLastVec (2 : ℝ) (n - 1) ((m : ℝ) + 1)) 1 /
          (((m + 1 : ℝ)) * (m + 2)))
      (riemannZeta (n : ℂ)).re := by
  refine (Complex.reCLM.hasSum (hasSum_riemannZeta_continuation hn)).congr_fun fun m ↦ ?_
  rw [Complex.reCLM_apply]
  have hpoch : ∀ (k : ℕ) (x : ℝ), (((ascPochhammer ℝ k).eval x : ℝ) : ℂ) =
      (ascPochhammer ℂ k).eval (x : ℂ) := fun k x ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]; push_cast; rw [ih]
  have hofReal :
      ((Hypergeometric.generalized (constVec (1 : ℝ) n)
          (shiftLastVec (2 : ℝ) (n - 1) ((m : ℝ) + 1)) 1 /
        (((m + 1 : ℝ)) * (m + 2)) : ℝ) : ℂ) =
      Hypergeometric.generalized (constVec (1 : ℂ) n)
          (shiftLastVec (2 : ℂ) (n - 1) ((m : ℂ) + 1)) 1 /
        (((m + 1 : ℂ)) * (m + 2)) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Hypergeometric.generalized_def,
      Hypergeometric.generalized_def, Complex.ofReal_tsum]
    congr 1
    · refine tsum_congr fun k ↦ ?_
      rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
        Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_prod,
        Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_natCast]
      congr 1
      · congr 1
        refine prod_congr rfl fun i _ ↦ ?_
        rw [hpoch, constVec_apply, constVec_apply, Complex.ofReal_one]
      · congr 1
        refine prod_congr rfl fun j _ ↦ ?_
        rw [hpoch, shiftLastVec_def, shiftLastVec_def]
        dsimp only; split_ifs <;> push_cast <;> rfl
    · push_cast; ring
  rw [← hofReal, Complex.ofReal_re]

end ShiftContinuation

end Papers.arxiv_1207_1126

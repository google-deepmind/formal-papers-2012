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

public import Papers.arxiv_1207_1126.GaussMapAndSawtooth

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Harmonic Sawtooth Map and Its Mellin Zeta Series

This module formalizes Section 2.3 of Stephen Crowley's preprint *Two New Zeta Constants: Fractal
String, Continued Fraction, and Hypergeometric Aspects of the Riemann Zeta Function*
(`arXiv:1207.1126v1`), covering the harmonic sawtooth map $w(x) = \lfloor 1/x \rfloor (x \lfloor 1/x
\rfloor + x - 1)$ on $(0, 1]$, its Heaviside step-difference decomposition, its piecewise and unit
integrals, its complex and real Mellin-transform series for $\zeta(s)$ (Section 2.3, Eq (73)), and
divergence outside $\mathrm{Re}(s) > 0$.

## Main declarations

- `Papers.arxiv_1207_1126.sawtoothPiece`, `Papers.arxiv_1207_1126.harmonicSawtooth`,
  `Papers.arxiv_1207_1126.sawtoothPiece_eq_mul_heaviside_sub`,
  `Papers.arxiv_1207_1126.harmonicSawtooth_eq_tsum_sawtoothPiece`,
  `Papers.arxiv_1207_1126.harmonicSawtooth_eq_zero_of_one_lt_abs`,
  `Papers.arxiv_1207_1126.harmonicSawtooth_unguarded_neg_two_ne_zero`: piecewise and floor
  definitions of $w(x)$ together with the $(0, 1]$ support guard counterexample.
- `Papers.arxiv_1207_1126.integral_harmonicSawtooth_I_n`,
  `Papers.arxiv_1207_1126.partIntegral_harmonicSawtooth`,
  `Papers.arxiv_1207_1126.integral_harmonicSawtooth_unit`: piecewise integrals
  $\frac{1}{2n(n+1)}$ and total string length $\int_0^1 w(x)\,dx = \frac{1}{2}$.
- `Papers.arxiv_1207_1126.mellin_harmonicSawtooth_I_n`,
  `Papers.arxiv_1207_1126.mellin_harmonicSawtooth_I_n_complex`,
  `Papers.arxiv_1207_1126.sawtooth_mellin_eq990_counterexample`: complex and real piecewise Mellin
  transforms of $w(x)$ and counterexample to the repeated Gauss-map formula.
- `Papers.arxiv_1207_1126.hasSum_riemannZeta_sawtooth`,
  `Papers.arxiv_1207_1126.hasSum_riemannZeta_re_sawtooth`,
  `Papers.arxiv_1207_1126.riemannZeta_eq_mul_mellin_harmonicSawtooth`,
  `Papers.arxiv_1207_1126.riemannZeta_re_eq_mul_mellin_harmonicSawtooth`,
  `Papers.arxiv_1207_1126.not_summable_sawtooth_zeta_neg_one`: complex and real $\zeta(s)$
  representations on $\mathrm{Re}(s) > 0$, $s \neq 1$, and divergence counterexample at
  $s = -1/2$.

## Source correspondence

- `TwoNewZetaConstants.tex` (Section 2.3, Eqs (68)–(73)):
  `sawtoothPiece`, `harmonicSawtooth`, `sawtoothPiece_eq_mul_heaviside_sub`,
  `harmonicSawtooth_eq_tsum_sawtoothPiece`, `harmonicSawtooth_eq_zero_of_one_lt_abs`,
  `harmonicSawtooth_unguarded_neg_two_ne_zero`, `integral_harmonicSawtooth_I_n`,
  `partIntegral_harmonicSawtooth`, `integral_harmonicSawtooth_unit`,
  `mellin_harmonicSawtooth_I_n`, `mellin_harmonicSawtooth_I_n_complex`,
  `sawtooth_mellin_eq990_counterexample`, `hasSum_riemannZeta_sawtooth`,
  `hasSum_riemannZeta_re_sawtooth`, `riemannZeta_eq_mul_mellin_harmonicSawtooth`,
  `riemannZeta_re_eq_mul_mellin_harmonicSawtooth`, `not_summable_sawtooth_zeta_neg_one`.

## Formalization notes

- In Section 2.3, Eq (69), the unguarded floor expression
  $\lfloor 1/x \rfloor (x \lfloor 1/x \rfloor + x - 1)$ does not vanish for $x < -1$
  (`harmonicSawtooth_unguarded_neg_two_ne_zero`), the piecewise Mellin transform in Eq (72)
  and Eq (73) of $w_n(x)$ repeats the formula for $M_{x \to s}^{I_n} h(x)$
  (`sawtooth_mellin_eq990_counterexample`), and Eq (73) claims convergence on $s \notin
  \mathbb{N}_{0^-}$ rather than $\mathrm{Re}(s) > 0$, $s \neq 1$
  (`not_summable_sawtooth_zeta_neg_one`).
-/

@[expose] public section

namespace Papers.arxiv_1207_1126

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### 1. Definition and Piecewise Structure of `w(x)` -/

/-- The `n`-th piecewise component `w_n(x)` of the harmonic sawtooth map, supported on
`(1 / (n + 1), 1 / n)`. -/
noncomputable def sawtoothPiece (n : ℕ) (x : ℝ) : ℝ :=
  if 1 / ((n : ℝ) + 1) < x ∧ x < 1 / (n : ℝ) then (n : ℝ) * (x * (n : ℝ) + x - 1) else 0

/-- Definitional unfolding of `sawtoothPiece`. -/
theorem sawtoothPiece_def (n : ℕ) (x : ℝ) :
    sawtoothPiece n x =
      if 1 / ((n : ℝ) + 1) < x ∧ x < 1 / (n : ℝ) then (n : ℝ) * (x * (n : ℝ) + x - 1) else 0 :=
  rfl

/-- Heaviside step-difference representation of `sawtoothPiece` (Section 2.3): for `1 ≤ n` and
`x ≠ 1 / (n + 1)`,
`w_n(x) = n * (x n + x - 1) * (θ((x n + x - 1) / (n + 1)) - θ((x n - 1) / n))`. -/
theorem sawtoothPiece_eq_mul_heaviside_sub {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ≠ 1 / ((n : ℝ) + 1)) :
    sawtoothPiece n x =
      ((n : ℝ) * (x * (n : ℝ) + x - 1)) *
        (heaviside ((x * (n : ℝ) + x - 1) / ((n : ℝ) + 1)) -
          heaviside ((x * (n : ℝ) - 1) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [sawtoothPiece_def]
  rcases lt_trichotomy x (1 / ((n : ℝ) + 1)) with hlt | heq | hgt
  · have h1 : (x * (n : ℝ) + x - 1) / ((n : ℝ) + 1) < 0 :=
      div_neg_of_neg_of_pos (by have := (lt_div_iff₀ hn1_pos).mp hlt; linarith) hn1_pos
    have h2 : (x * (n : ℝ) - 1) / (n : ℝ) < 0 := by
      have hlt' : x < 1 / (n : ℝ) := hlt.trans (one_div_lt_one_div_of_lt hn_pos (by linarith))
      exact div_neg_of_neg_of_pos (by have := (lt_div_iff₀ hn_pos).mp hlt'; linarith) hn_pos
    rw [ite_eq_right (fun h ↦ not_lt_of_gt hlt h.1), heaviside_of_neg h1, heaviside_of_neg h2,
      sub_zero, mul_zero]
  · exact absurd heq hx
  · have h1 : 0 ≤ (x * (n : ℝ) + x - 1) / ((n : ℝ) + 1) :=
      div_nonneg (by have := (div_lt_iff₀ hn1_pos).mp hgt; linarith) hn1_pos.le
    rw [heaviside_of_nonneg h1]
    rcases lt_or_ge x (1 / (n : ℝ)) with hlt2 | hge2
    · have h2 : (x * (n : ℝ) - 1) / (n : ℝ) < 0 :=
        div_neg_of_neg_of_pos (by have := (lt_div_iff₀ hn_pos).mp hlt2; linarith) hn_pos
      rw [ite_eq_left ⟨hgt, hlt2⟩, heaviside_of_neg h2, sub_zero, mul_one]
    · have h2 : 0 ≤ (x * (n : ℝ) - 1) / (n : ℝ) :=
        div_nonneg (by have := (div_le_iff₀ hn_pos).mp hge2; linarith) hn_pos.le
      rw [ite_eq_right (fun h ↦ not_lt_of_ge hge2 h.2), heaviside_of_nonneg h2, sub_self,
        mul_zero]

/-- The harmonic sawtooth map `w(x) = ⌊1 / x⌋ * (x * ⌊1 / x⌋ + x - 1)` for `x ∈ (0, 1]` and `0`
otherwise. -/
noncomputable def harmonicSawtooth (x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ 1 then (⌊1 / x⌋ : ℝ) * (x * (⌊1 / x⌋ : ℝ) + x - 1) else 0

/-- Definitional unfolding of `harmonicSawtooth`. -/
theorem harmonicSawtooth_def (x : ℝ) :
    harmonicSawtooth x =
      if 0 < x ∧ x ≤ 1 then (⌊1 / x⌋ : ℝ) * (x * (⌊1 / x⌋ : ℝ) + x - 1) else 0 := rfl

/-- The harmonic sawtooth vanishes identically for `|x| > 1`. -/
theorem harmonicSawtooth_eq_zero_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) :
    harmonicSawtooth x = 0 := by
  rw [harmonicSawtooth_def, ite_eq_right_iff]
  rintro ⟨hx0, hx1⟩; rw [abs_of_pos hx0] at hx; linarith

/-- Counterexample showing why `harmonicSawtooth` requires the `(0, 1]` guard (Section 2.3): at
`x = -2` (`|x| = 2 > 1`), the unguarded floor expression evaluates to `1 ≠ 0`. -/
theorem harmonicSawtooth_unguarded_neg_two_ne_zero :
    ((⌊1 / (-2 : ℝ)⌋ : ℝ) * ((-2 : ℝ) * (⌊1 / (-2 : ℝ)⌋ : ℝ) + (-2 : ℝ) - 1)) ≠ 0 := by
  rw [floor_inv_of_lt_neg_one (by norm_num : (-2 : ℝ) < -1)]; norm_num

/-- On `(0, 1) \ {1 / (n + 1) : n : ℕ}`, `harmonicSawtooth x = ∑' n, sawtoothPiece (n + 1) x`. -/
theorem harmonicSawtooth_eq_tsum_sawtoothPiece {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hne : ∀ n : ℕ, x ≠ 1 / ((n : ℝ) + 1)) :
    harmonicSawtooth x = ∑' n : ℕ, sawtoothPiece (n + 1) x := by
  have hmem : x ∈ ⋃ n : ℕ, gaussInterval (n + 1) := by
    rw [iUnion_gaussInterval_eq]; exact ⟨⟨hx0, hx1⟩, fun ⟨n, hn⟩ ↦ hne n hn⟩
  rcases mem_iUnion.mp hmem with ⟨k, hk⟩
  rw [gaussInterval_succ] at hk
  have hsingle : ∀ n : ℕ, n ≠ k → sawtoothPiece (n + 1) x = 0 := fun n hnk ↦ by
    rw [sawtoothPiece_def, ite_eq_right_iff]
    intro hmem_n
    have hdisj := pairwiseDisjoint_gaussInterval (show n + 1 ≠ k + 1 by omega)
    have hxn : x ∈ gaussInterval (n + 1) := by
      rw [gaussInterval_succ]; push_cast at hmem_n
      simpa [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] using hmem_n
    exact absurd hxn (Set.disjoint_right.mp hdisj (by rw [gaussInterval_succ]; exact hk))
  rw [tsum_eq_single k hsingle, sawtoothPiece_def, harmonicSawtooth_def,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx0, hx1.le⟩ h]
  have hk' : 1 / (((k + 1 : ℕ) : ℝ) + 1) < x ∧ x < 1 / ((k + 1 : ℕ) : ℝ) := by
    push_cast; simpa [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] using hk
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hk' h]
  have hdig := (GenContFract.genGaussMap_eq_on_Ioo (K := ℝ) zero_lt_one
    (k := ((k + 1 : ℕ) : ℤ)) (by omega) (by simpa using hk')).1
  have hfl : ⌊1 / x⌋ = ((k + 1 : ℕ) : ℤ) := by
    simpa [GenContFract.genGaussDigit_def] using hdig
  rw [hfl]; push_cast; rfl

/-! ### 2. Integrability, Piecewise Integrals, and Unit Integral -/

private lemma harmonicSawtooth_eq_on_Ioc {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ))) :
    harmonicSawtooth x = (n : ℝ) * (x * (n : ℝ) + x - 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hx0 : 0 < x := lt_trans (one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)) hx.1
  have hx1 : x ≤ 1 := hx.2.trans ((div_le_one hn_pos).mpr (by exact_mod_cast hn))
  rw [harmonicSawtooth_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx0, hx1⟩ h]
  have hx' : x ∈ Ioc ((1 : ℝ) / (((n : ℤ) : ℝ) + 1)) ((1 : ℝ) / ((n : ℤ) : ℝ)) := by
    simpa using hx
  have hdig := (GenContFract.genGaussDigit_eq_iff_mem_Ioc (K := ℝ) (α := 1) hx0
    (k := (n : ℤ)) (by exact_mod_cast hn)).mpr hx'
  have hfl : ⌊1 / x⌋ = (n : ℤ) := by simpa [GenContFract.genGaussDigit_def] using hdig
  rw [hfl]; simp

private lemma harmonicSawtooth_nonneg (x : ℝ) : 0 ≤ harmonicSawtooth x := by
  rw [harmonicSawtooth_def]
  split_ifs with hx
  · have hfl_ge : (1 : ℤ) ≤ ⌊1 / x⌋ := by
      rw [Int.le_floor, Int.cast_one, le_div_iff₀ hx.1, one_mul]; exact hx.2
    have hfl_pos : (0 : ℝ) ≤ (⌊1 / x⌋ : ℝ) := by
      have : (1 : ℝ) ≤ (⌊1 / x⌋ : ℝ) := by exact_mod_cast hfl_ge
      linarith
    have hmul : 1 < x * ((⌊1 / x⌋ : ℝ) + 1) := by
      have h := (div_lt_iff₀ hx.1).mp (Int.lt_floor_add_one (1 / x))
      linarith
    exact mul_nonneg hfl_pos (by linarith)
  · exact le_rfl

private lemma harmonicSawtooth_le_one (x : ℝ) : harmonicSawtooth x ≤ 1 := by
  rw [harmonicSawtooth_def]
  split_ifs with hx
  · have hfl_ge : (1 : ℤ) ≤ ⌊1 / x⌋ := by
      rw [Int.le_floor, Int.cast_one, le_div_iff₀ hx.1, one_mul]; exact hx.2
    have hfl_pos : (0 : ℝ) ≤ (⌊1 / x⌋ : ℝ) := by
      have : (1 : ℝ) ≤ (⌊1 / x⌋ : ℝ) := by exact_mod_cast hfl_ge
      linarith
    have hxf : x * (⌊1 / x⌋ : ℝ) ≤ 1 := by
      have := (le_div_iff₀ hx.1).mp (Int.floor_le (1 / x)); linarith
    nlinarith [mul_le_mul_of_nonneg_left hxf hfl_pos]
  · exact zero_le_one

private lemma measurable_harmonicSawtooth : Measurable harmonicSawtooth := by
  have hmeas_fl : Measurable (fun x : ℝ ↦ (⌊1 / x⌋ : ℝ)) :=
    measurable_from_top.comp (measurable_const.div measurable_id).floor
  have h : harmonicSawtooth =
      (Ioc (0 : ℝ) 1).indicator (fun x : ℝ ↦ (⌊1 / x⌋ : ℝ) * (x * (⌊1 / x⌋ : ℝ) + x - 1)) := by
    ext x; simp [harmonicSawtooth_def, Set.indicator, Set.mem_Ioc]
  rw [h]
  exact (hmeas_fl.mul (((measurable_id.mul hmeas_fl).add measurable_id).sub measurable_const))
    |>.indicator measurableSet_Ioc

private lemma integrableOn_harmonicSawtooth_mul_rpow {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ harmonicSawtooth x * x ^ (s - 1)) (Ioc 0 1) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (s - 1)) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine hdom.mono'
    (measurable_harmonicSawtooth.mul (measurable_id.pow_const (s - 1))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (harmonicSawtooth_nonneg x),
    abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hx.1.le _) (harmonicSawtooth_le_one x)

private lemma integrableOn_harmonicSawtooth_mul_cpow {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (harmonicSawtooth x : ℂ) * (x : ℂ) ^ (s - 1)) (Ioc 0 1) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (s.re - 1)) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine hdom.mono'
    ((Complex.continuous_ofReal.measurable.comp measurable_harmonicSawtooth).mul
      (Complex.continuous_ofReal.measurable.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (harmonicSawtooth_nonneg x),
    Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re, Complex.one_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hx.1.le _) (harmonicSawtooth_le_one x)

/-- Piecewise integral of `harmonicSawtooth` over `I_n = (1 / (n + 1), 1 / n)` for `n ≥ 1`:
`∫_{1/(n+1)}^{1/n} w(x) dx = 1 / (2 * (n + 1) * n)`. -/
theorem integral_harmonicSawtooth_I_n {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (1 / ((n : ℝ) + 1))..(1 / (n : ℝ)), harmonicSawtooth x =
      1 / (2 * ((n : ℝ) + 1) * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos (by linarith)
  rw [intervalIntegral.integral_of_le hle,
    setIntegral_congr_fun measurableSet_Ioc (fun _ hx ↦ harmonicSawtooth_eq_on_Ioc hn hx),
    ← intervalIntegral.integral_of_le hle]
  have hderiv : ∀ x ∈ uIcc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)),
      HasDerivAt (fun t : ℝ ↦ (n : ℝ) * (((n : ℝ) + 1) * t ^ 2 / 2 - t))
        ((n : ℝ) * (x * (n : ℝ) + x - 1)) x := fun x _ ↦
    ((((hasDerivAt_pow 2 x).const_mul ((n : ℝ) + 1)).div_const 2).sub
      (hasDerivAt_id' x)).const_mul (n : ℝ) |>.congr_deriv (by ring)
  have hcont : ContinuousOn (fun x : ℝ ↦ (n : ℝ) * (x * (n : ℝ) + x - 1))
      (uIcc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  field_simp [hn_pos.ne', hn1_pos.ne']; ring

/-- Explicit evaluation of `partIntegral harmonicSawtooth n` for `1 ≤ n`. -/
theorem partIntegral_harmonicSawtooth {n : ℕ} (hn : 1 ≤ n) :
    partIntegral harmonicSawtooth n = 1 / (2 * ((n : ℝ) + 1) * (n : ℝ)) := by
  rw [partIntegral_of_pos _ hn, integral_harmonicSawtooth_I_n hn]

/-- The unit integral of the harmonic sawtooth equals `1 / 2`. -/
theorem integral_harmonicSawtooth_unit :
    ∫ x in (0 : ℝ)..1, harmonicSawtooth x = 1 / 2 := by
  have hint : IntegrableOn harmonicSawtooth (Ioc (0 : ℝ) 1) := by
    simpa using integrableOn_harmonicSawtooth_mul_rpow (s := 1) zero_lt_one
  have hsum : HasSum (fun n : ℕ ↦
      ∫ x in (1 / (((n : ℝ) + 1) + 1))..(1 / ((n : ℝ) + 1)), harmonicSawtooth x) (1 / 2) := by
    refine hasSum_oblong_inv.div_const 2 |>.congr_fun fun n ↦ ?_
    have hi := integral_harmonicSawtooth_I_n (n := n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    push_cast at hi; rw [hi, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 2 ≠ 0 by positivity]
  exact (integral_unit_eq_tsum_part hint).unique hsum

/-! ### 3. Mellin Transforms and Sawtooth Series for `ζ(s)` -/

private lemma mul_cpow_eq_cpow_one_add {a : ℝ} (ha : 0 < a) (p : ℂ) :
    (a : ℂ) * (a : ℂ) ^ p = (a : ℂ) ^ (1 + p) := by
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne'), Complex.cpow_one]

private lemma one_div_cpow_of_pos {a : ℝ} (ha : 0 < a) (p : ℂ) :
    ((1 / a : ℝ) : ℂ) ^ p = (a : ℂ) ^ (-p) := by
  rw [one_div, Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
    ite_eq_right (by rw [Complex.arg_ofReal_of_nonneg ha.le]; exact Real.pi_ne_zero.symm),
    ← Complex.cpow_neg]

/-- Complex piecewise Mellin transform of `harmonicSawtooth` on `I_n = (1 / (n + 1), 1 / n)` for
`n ≥ 1`, `s ≠ 0`, and `s ≠ -1` (Section 2.3). -/
theorem mellin_harmonicSawtooth_I_n_complex {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs0 : s ≠ 0)
    (hs1 : s ≠ -1) :
    ∫ x in (1 / ((n : ℝ) + 1))..(1 / (n : ℝ)), (harmonicSawtooth x : ℂ) * (x : ℂ) ^ (s - 1) =
      ((n : ℂ) * ((n : ℂ) + 1) ^ (-s) - (n : ℂ) ^ (1 - s) + s * (n : ℂ) ^ (-s)) /
        (s * (s + 1)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos (by linarith)
  have hcongr : EqOn (fun x : ℝ ↦ (harmonicSawtooth x : ℂ) * (x : ℂ) ^ (s - 1))
      (fun x : ℝ ↦ ((n : ℂ) * ((n : ℂ) + 1)) * (x : ℂ) ^ s - (n : ℂ) * (x : ℂ) ^ (s - 1))
      (Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ))) := fun x hx ↦ by
    dsimp only
    have hxpos : 0 < x := lt_trans (one_div_pos.mpr hn1_pos) hx.1
    rw [harmonicSawtooth_eq_on_Ioc hn hx]
    have hxpow : (x : ℂ) * (x : ℂ) ^ (s - 1) = (x : ℂ) ^ s := by
      simpa [show (1 : ℂ) + (s - 1) = s by ring] using mul_cpow_eq_cpow_one_add hxpos (s - 1)
    push_cast
    calc (n : ℂ) * ((x : ℂ) * (n : ℂ) + (x : ℂ) - 1) * (x : ℂ) ^ (s - 1)
        = (n : ℂ) * ((n : ℂ) + 1) * ((x : ℂ) * (x : ℂ) ^ (s - 1)) -
            (n : ℂ) * (x : ℂ) ^ (s - 1) := by ring
      _ = (n : ℂ) * ((n : ℂ) + 1) * (x : ℂ) ^ s - (n : ℂ) * (x : ℂ) ^ (s - 1) := by rw [hxpow]
  rw [intervalIntegral.integral_of_le hle,
    setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hle]
  have hnotmem : (0 : ℝ) ∉ uIcc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) := by
    rw [uIcc_of_le hle]; intro h0; linarith [one_div_pos.mpr hn1_pos, h0.1]
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ ((n : ℂ) * ((n : ℂ) + 1)) * (x : ℂ) ^ s) volume
      (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) :=
    (intervalIntegral.intervalIntegrable_cpow (Or.inr hnotmem)).const_mul _
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (n : ℂ) * (x : ℂ) ^ (s - 1)) volume
      (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) :=
    (intervalIntegral.intervalIntegrable_cpow (Or.inr hnotmem)).const_mul _
  have hs1_ne : s + 1 ≠ 0 := fun h ↦ hs1 (by linear_combination h)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cpow (Or.inr ⟨hs1, hnotmem⟩),
    integral_cpow (Or.inr ⟨fun h ↦ hs0 (by linear_combination h), hnotmem⟩),
    show s - 1 + 1 = s by ring,
    one_div_cpow_of_pos hn_pos, one_div_cpow_of_pos hn1_pos,
    one_div_cpow_of_pos hn_pos, one_div_cpow_of_pos hn1_pos,
    show (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 by push_cast; rfl,
    show ((n : ℝ) : ℂ) = (n : ℂ) by rfl]
  have hn_s : (n : ℂ) * (n : ℂ) ^ (-(s + 1)) = (n : ℂ) ^ (-s) := by
    simpa [show (1 : ℂ) + -(s + 1) = -s by ring] using mul_cpow_eq_cpow_one_add hn_pos (-(s + 1))
  have hn_1s : (n : ℂ) * (n : ℂ) ^ (-s) = (n : ℂ) ^ (1 - s) := by
    simpa [show (1 : ℂ) + -s = 1 - s by ring] using mul_cpow_eq_cpow_one_add hn_pos (-s)
  have hn1_s : ((n : ℂ) + 1) * ((n : ℂ) + 1) ^ (-(s + 1)) = ((n : ℂ) + 1) ^ (-s) := by
    have h := mul_cpow_eq_cpow_one_add hn1_pos (-(s + 1))
    push_cast at h
    simpa [show (1 : ℂ) + -(s + 1) = -s by ring] using h
  have hterm1 : (n : ℂ) * ((n : ℂ) + 1) *
      (((n : ℂ) ^ (-(s + 1)) - ((n : ℂ) + 1) ^ (-(s + 1))) / (s + 1)) =
      (((n : ℂ) + 1) * (n : ℂ) ^ (-s) - (n : ℂ) * ((n : ℂ) + 1) ^ (-s)) / (s + 1) := by
    rw [← mul_div_assoc]; congr 1
    calc (n : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) ^ (-(s + 1)) - ((n : ℂ) + 1) ^ (-(s + 1)))
        = ((n : ℂ) + 1) * ((n : ℂ) * (n : ℂ) ^ (-(s + 1))) -
            (n : ℂ) * (((n : ℂ) + 1) * ((n : ℂ) + 1) ^ (-(s + 1))) := by ring
      _ = ((n : ℂ) + 1) * (n : ℂ) ^ (-s) - (n : ℂ) * ((n : ℂ) + 1) ^ (-s) := by rw [hn_s, hn1_s]
  rw [hterm1]; field_simp [hs0, hs1_ne]
  linear_combination -(s + 1) * hn_1s + s * hn_1s

/-- True piecewise Mellin transform of `harmonicSawtooth` on `I_n = (1 / (n + 1), 1 / n)` for
`n ≥ 1`, `s ≠ 0`, and `s ≠ -1` (correcting the repeated Gauss-map Mellin formula in Section 2.3). -/
theorem mellin_harmonicSawtooth_I_n {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ -1) :
    ∫ x in (1 / ((n : ℝ) + 1))..(1 / (n : ℝ)), harmonicSawtooth x * x ^ (s - 1) =
      ((n : ℝ) * ((n : ℝ) + 1) ^ (-s) - (n : ℝ) ^ (1 - s) + s * (n : ℝ) ^ (-s)) /
        (s * (s + 1)) := by
  have hc := congrArg Complex.re
    (mellin_harmonicSawtooth_I_n_complex hn (s := (s : ℂ))
      (by exact_mod_cast hs0) (by exact_mod_cast hs1))
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < n)) (by linarith)
  have hint :
      (∫ x in (1 / ((n : ℝ) + 1))..(1 / (n : ℝ)),
        (harmonicSawtooth x : ℂ) * (x : ℂ) ^ ((s : ℂ) - 1)) =
      (((∫ x in (1 / ((n : ℝ) + 1))..(1 / (n : ℝ)),
          harmonicSawtooth x * x ^ (s - 1)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_of_le hle]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hxpos : 0 ≤ x := (lt_trans (one_div_pos.mpr (by positivity)) hx.1).le
    rw [show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hxpos,
      Complex.ofReal_mul]
  have hrhs :
      (((n : ℂ) * ((n : ℂ) + 1) ^ (-(s : ℂ)) - (n : ℂ) ^ (1 - (s : ℂ)) +
          (s : ℂ) * (n : ℂ) ^ (-(s : ℂ))) / ((s : ℂ) * ((s : ℂ) + 1))) =
      (((((n : ℝ) * ((n : ℝ) + 1) ^ (-s) - (n : ℝ) ^ (1 - s) + s * (n : ℝ) ^ (-s)) /
        (s * (s + 1))) : ℝ) : ℂ) := by
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      show (n : ℂ) = ((n : ℝ) : ℂ) by rfl,
      show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity),
      ← Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  rw [hint, hrhs, Complex.ofReal_re, Complex.ofReal_re] at hc
  exact hc

/-- Counterexample to the repeated Gauss-map formula for `M_{x → s}^{I_n} w(x)` in Section 2.3: at
`n = 1` and `s = 2`, the true integral is `5 / 24`, whereas the printed formula evaluates to
`1 / 8 ≠ 5 / 24`. -/
theorem sawtooth_mellin_eq990_counterexample :
    (∫ x in (1 / ((1 : ℝ) + 1))..(1 / (1 : ℝ)), harmonicSawtooth x * x ^ ((2 : ℝ) - 1)) = 5 / 24 ∧
      -(((1 : ℝ) * ((1 : ℝ) + 1) ^ (-(2 : ℝ)) + 2 * ((1 : ℝ) + 1) ^ (-(2 : ℝ)) -
          (1 : ℝ) ^ (1 - (2 : ℝ))) / (2 * (2 - 1))) = 1 / 8 ∧
      (5 / 24 : ℝ) ≠ 1 / 8 := by
  have hm := mellin_harmonicSawtooth_I_n (n := 1) le_rfl (s := 2) (by norm_num) (by norm_num)
  have h1 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have h2 : (1 : ℝ) ^ (1 - (2 : ℝ)) = 1 := Real.one_rpow _
  have h3 : (1 : ℝ) ^ (-(2 : ℝ)) = 1 := Real.one_rpow _
  refine ⟨?_, ?_, by norm_num⟩
  · push_cast at hm
    rw [hm, show (1 : ℝ) + 1 = 2 by norm_num, h1, h2, h3]; norm_num
  · rw [show (1 : ℝ) + 1 = 2 by norm_num, h1, h2]; norm_num

/-- Complex integral representation of `ζ(s)` via the harmonic sawtooth (Section 2.3, Eq (73)): for
every `s : ℂ` with `0 < s.re` and `s ≠ 1`,
`ζ(s) = s * ((s + 1) / (s - 1)) * ∫_0^1 w(x) x^{s - 1} dx`. -/
theorem riemannZeta_eq_mul_mellin_harmonicSawtooth {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      s * ((s + 1) / (s - 1)) *
        ∫ x in (0 : ℝ)..1, (harmonicSawtooth x : ℂ) * (x : ℂ) ^ (s - 1) := by
  have hmeas_gm : Measurable (GenContFract.gaussMap (K := ℝ)) := by
    have h : (GenContFract.gaussMap (K := ℝ)) = fun x : ℝ ↦ Int.fract (1 / x) :=
      funext fun x ↦ by rw [GenContFract.gaussMap_def, GenContFract.genGaussMap_def]
    rw [h]; exact measurable_fract.comp (measurable_const.div measurable_id)
  have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (s.re - 1)) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_w : IntegrableOn
      (fun x : ℝ ↦ (harmonicSawtooth x : ℂ) * (x : ℂ) ^ (s - 1)) (Ioc 0 1) :=
    integrableOn_harmonicSawtooth_mul_cpow hs0
  have hint_h : IntegrableOn
      (fun x : ℝ ↦ (GenContFract.gaussMap (K := ℝ) x : ℂ) * (x : ℂ) ^ (s - 1)) (Ioc 0 1) := by
    refine hdom.mono'
      ((Complex.continuous_ofReal.measurable.comp hmeas_gm).mul
        (Complex.continuous_ofReal.measurable.pow_const _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (GenContFract.gaussMap_nonneg x),
      Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re, Complex.one_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hx.1.le _) (GenContFract.gaussMap_lt_one x).le
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs0
  have hs1_ne : s + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hpart_w := (integral_unit_eq_tsum_part hint_w).mul_left (s * ((s + 1) / (s - 1)))
  have hpart_h := (integral_unit_eq_tsum_part hint_h).mul_left (-s)
  have hdiff_tele : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) ^ (-s) - ((n : ℂ) + 2) ^ (-s)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hpart : ∀ N : ℕ,
          (∑ n ∈ Finset.range N, (((n : ℂ) + 1) ^ (-s) - ((n : ℂ) + 2) ^ (-s))) =
            1 - ((N : ℂ) + 1) ^ (-s) := fun N ↦ by
        have hsum := Finset.sum_range_sub' (fun k : ℕ ↦ ((k : ℂ) + 1) ^ (-s)) N
        simp only [Nat.cast_zero, zero_add, Complex.one_cpow] at hsum
        exact (Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring_nf).trans hsum
      simp_rw [hpart]
      have hlim : Tendsto (fun N : ℕ ↦ ((N : ℂ) + 1) ^ (-s)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hr : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ (-s.re)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop hs0).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        refine hr.congr fun N ↦ ?_
        have hcast : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
      simpa using tendsto_const_nhds.sub hlim
    · -- `‖(n+1)^{-s} - (n+2)^{-s}‖ = ‖-s * ∫_{n+1}^{n+2} u^{-s-1} du‖ ≤ ‖s‖ (n+1)^{-s.re - 1}`
      have hdom_n : Summable fun n : ℕ ↦ ‖s‖ * ((n : ℝ) + 1) ^ (-(s.re + 1)) := by
        have h0 := (summable_nat_add_iff 1).mpr
          (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < s.re + 1))
        refine (h0.mul_left ‖s‖).congr fun n ↦ ?_
        push_cast; rw [Real.rpow_neg (by positivity), one_div]
      refine hdom_n.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      have hftc : ((n : ℂ) + 1) ^ (-s) - ((n : ℂ) + 2) ^ (-s) =
          s * ∫ u in ((n : ℝ) + 1)..((n : ℝ) + 2), (u : ℂ) ^ (-(s + 1)) := by
        have hnot0 : (0 : ℝ) ∉ uIcc ((n : ℝ) + 1) ((n : ℝ) + 2) := by
          rw [uIcc_of_le (by linarith)]; intro h0; linarith [h0.1, Nat.cast_nonneg (α := ℝ) n]
        rw [integral_cpow (Or.inr ⟨fun h ↦ hs_ne (by linear_combination -h), hnot0⟩),
          show -(s + 1) + 1 = -s by ring,
          show (((n : ℝ) + 2 : ℝ) : ℂ) = (n : ℂ) + 2 by push_cast; rfl,
          show (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 by push_cast; rfl]
        field_simp [hs_ne]; ring
      rw [hftc, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
      have hbound_u : ∀ u ∈ Ioc ((n : ℝ) + 1) ((n : ℝ) + 2),
          ‖(u : ℂ) ^ (-(s + 1))‖ ≤ ((n : ℝ) + 1) ^ (-(s.re + 1)) := fun u hu ↦ by
        have hu_pos : 0 < u := lt_trans (by positivity) hu.1
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, Complex.neg_re, Complex.add_re,
          Complex.one_re, Real.rpow_neg hu_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hu.1.le (by linarith))
      calc ‖∫ u in ((n : ℝ) + 1)..((n : ℝ) + 2), (u : ℂ) ^ (-(s + 1))‖
          ≤ ∫ u in ((n : ℝ) + 1)..((n : ℝ) + 2), ((n : ℝ) + 1) ^ (-(s.re + 1)) :=
            intervalIntegral.norm_integral_le_of_norm_le (by linarith)
              (Eventually.of_forall hbound_u) intervalIntegrable_const
        _ = ((n : ℝ) + 1) ^ (-(s.re + 1)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hcomb := hpart_h.add (hdiff_tele.mul_left (s / (s - 1)))
  have hterm_eq : ∀ n : ℕ,
      -s * (∫ x in (1 / (((n : ℝ) + 1) + 1))..(1 / ((n : ℝ) + 1)),
          (GenContFract.gaussMap (K := ℝ) x : ℂ) * (x : ℂ) ^ (s - 1)) +
        (s / (s - 1)) * (((n : ℂ) + 1) ^ (-s) - ((n : ℂ) + 2) ^ (-s)) =
      s * ((s + 1) / (s - 1)) *
        (∫ x in (1 / (((n : ℝ) + 1) + 1))..(1 / ((n : ℝ) + 1)),
          (harmonicSawtooth x : ℂ) * (x : ℂ) ^ (s - 1)) := fun n ↦ by
    have hmh := mellin_gaussMap_I_n_complex (n := n + 1)
      (Nat.succ_le_succ (Nat.zero_le n)) hs_ne hs1
    have hmw := mellin_harmonicSawtooth_I_n_complex (n := n + 1)
      (Nat.succ_le_succ (Nat.zero_le n)) hs_ne (fun h ↦ hs1_ne (by linear_combination h))
    push_cast at hmh hmw
    rw [hmh, hmw, show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring]
    field_simp [hs_ne, hs1_ne, hsub_ne]; ring
  have huniq := (hcomb.congr_fun fun n ↦ (hterm_eq n).symm).unique hpart_w
  rw [riemannZeta_eq_sub_mul_mellin_gaussMap hs0 hs1, ← huniq]; ring

/-- Complex series representation of `ζ(s)` from the harmonic sawtooth (Section 2.3, Eq (73)): for
every `s : ℂ` with `0 < s.re` and `s ≠ 1`,
`∑_{n=0}^∞ ((n + 1)(n + 2)^{-s} - (n + 1)^{1 - s} + s (n + 1)^{-s}) / (s - 1) = ζ(s)`. -/
theorem hasSum_riemannZeta_sawtooth {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    HasSum (fun n : ℕ ↦
      (((n : ℂ) + 1) * ((n : ℂ) + 2) ^ (-s) - ((n : ℂ) + 1) ^ (1 - s) +
        s * ((n : ℂ) + 1) ^ (-s)) / (s - 1))
      (riemannZeta s) := by
  have hint_w : IntegrableOn
      (fun x : ℝ ↦ (harmonicSawtooth x : ℂ) * (x : ℂ) ^ (s - 1)) (Ioc 0 1) :=
    integrableOn_harmonicSawtooth_mul_cpow hs0
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs0
  have hs1_ne : s + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hpart := (integral_unit_eq_tsum_part hint_w).mul_left (s * ((s + 1) / (s - 1)))
  rw [← riemannZeta_eq_mul_mellin_harmonicSawtooth hs0 hs1] at hpart
  refine hpart.congr_fun fun n ↦ ?_
  have hmw := mellin_harmonicSawtooth_I_n_complex (n := n + 1)
    (Nat.succ_le_succ (Nat.zero_le n)) hs_ne (fun h ↦ hs1_ne (by linear_combination h))
  push_cast at hmw
  rw [hmw, show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring]
  field_simp [hs_ne, hs1_ne, hsub_ne]

/-- Series representation of `Re(ζ(s))` from the harmonic sawtooth (Section 2.3, Eq (73)): for real
`s > 1`, `∑_{n=0}^∞ ((n + 1)(n + 2)^{-s} - (n + 1)^{1 - s} + s (n + 1)^{-s}) / (s - 1) = Re(ζ(s))`.
-/
theorem hasSum_riemannZeta_re_sawtooth {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ ↦
      (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ (-s) - ((n : ℝ) + 1) ^ (1 - s) +
        s * ((n : ℝ) + 1) ^ (-s)) / (s - 1))
      (riemannZeta (s : ℂ)).re := by
  have hc := Complex.reCLM.hasSum
    (hasSum_riemannZeta_sawtooth (s := (s : ℂ)) (by simp; linarith) (by exact_mod_cast hs.ne'))
  refine hc.congr_fun fun n ↦ ?_
  rw [Complex.reCLM_apply]
  have hcast :
      ((((n : ℂ) + 1) * ((n : ℂ) + 2) ^ (-(s : ℂ)) - ((n : ℂ) + 1) ^ (1 - (s : ℂ)) +
          (s : ℂ) * ((n : ℂ) + 1) ^ (-(s : ℂ))) / ((s : ℂ) - 1)) =
      (((((n : ℝ) + 1) * ((n : ℝ) + 2) ^ (-s) - ((n : ℝ) + 1) ^ (1 - s) +
        s * ((n : ℝ) + 1) ^ (-s)) / (s - 1) : ℝ) : ℂ) := by
    rw [show ((n : ℂ) + 2) = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl,
      show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity),
      ← Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]

/-- Integral representation of `Re(ζ(s))` via the harmonic sawtooth (Section 2.3, Eq (73)): for real
`s > 1`, `Re(ζ(s)) = s * ((s + 1) / (s - 1)) * ∫_0^1 w(x) x^{s - 1} dx`. -/
theorem riemannZeta_re_eq_mul_mellin_harmonicSawtooth {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re =
      s * ((s + 1) / (s - 1)) * ∫ x in (0 : ℝ)..1, harmonicSawtooth x * x ^ (s - 1) := by
  have hs0 : 0 < s := by linarith
  have hpart := (integral_unit_eq_tsum_part (integrableOn_harmonicSawtooth_mul_rpow hs0)).mul_left
    (s * ((s + 1) / (s - 1)))
  refine (hasSum_riemannZeta_re_sawtooth hs).unique (hpart.congr_fun fun n ↦ ?_)
  have hm := mellin_harmonicSawtooth_I_n (n := n + 1)
    (Nat.succ_le_succ (Nat.zero_le n)) hs0.ne' (by linarith)
  push_cast at hm; rw [hm, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
  field_simp [hs0.ne', (by linarith : s + 1 ≠ 0), (by linarith : s - 1 ≠ 0)]

/-- Counterexample to the overclaimed domain `s ∉ ℕ_{0^-}` in Section 2.3, Eq (73): at `s = -1 / 2`
(not a nonpositive integer), the harmonic-sawtooth zeta series diverges. -/
theorem not_summable_sawtooth_zeta_neg_one :
    (∀ k : ℕ, (-1 / 2 : ℝ) ≠ -(k : ℝ)) ∧
      ¬ Summable (fun n : ℕ ↦
        (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ (-(-1 / 2 : ℝ)) -
            ((n : ℝ) + 1) ^ (1 - (-1 / 2 : ℝ)) +
            (-1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (-(-1 / 2 : ℝ))) /
          ((-1 / 2 : ℝ) - 1)) := by
  refine ⟨fun k hk ↦ ?_, fun hsum ↦ ?_⟩
  · have hk2 : (k : ℝ) = 1 / 2 := by linarith
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · norm_num at hk2
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
  · have hge : ∀ n : ℕ,
        1 / (24 * ((n : ℝ) + 2)) ≤
          (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ (-(-1 / 2 : ℝ)) -
              ((n : ℝ) + 1) ^ (1 - (-1 / 2 : ℝ)) +
              (-1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (-(-1 / 2 : ℝ))) /
            ((-1 / 2 : ℝ) - 1) := by
      intro n
      have ha_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hb_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hr1 : ((n : ℝ) + 2) ^ (-(-1 / 2 : ℝ)) = Real.sqrt ((n : ℝ) + 2) := by
        rw [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      have hr2 : ((n : ℝ) + 1) ^ (-(-1 / 2 : ℝ)) = Real.sqrt ((n : ℝ) + 1) := by
        rw [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      have hr3 : ((n : ℝ) + 1) ^ (1 - (-1 / 2 : ℝ)) = ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) := by
        rw [show (1 : ℝ) - (-1 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha_pos,
          Real.rpow_one, Real.sqrt_eq_rpow]
      rw [hr1, hr2, hr3]
      set u := Real.sqrt ((n : ℝ) + 1)
      set v := Real.sqrt ((n : ℝ) + 2)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr ha_pos
      have hv_pos : 0 < v := Real.sqrt_pos.mpr hb_pos
      have hu2 : u ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt ha_pos.le
      have hv2 : v ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt hb_pos.le
      have huv_lt : u ≤ v := Real.sqrt_le_sqrt (by linarith)
      have hvu : (v - u) * (v + u) = 1 := by nlinarith [hu2, hv2]
      have hid : ((n : ℝ) + 1) * v - ((n : ℝ) + 1) * u + (-1 / 2 : ℝ) * u =
          -u / (2 * (v + u) ^ 2) := by
        have hsum_ne : v + u ≠ 0 := by positivity
        field_simp [hsum_ne]
        calc (((n : ℝ) + 1) * (v - u) * 2 + -u) * (v + u) ^ 2
            = 2 * u ^ 2 * ((v - u) * (v + u)) * (v + u) - u * (v + u) ^ 2 := by rw [hu2]; ring
          _ = 2 * u ^ 2 * 1 * (v + u) - u * (v + u) ^ 2 := by rw [hvu]
          _ = -u * ((v - u) * (v + u)) := by ring
          _ = -u := by rw [hvu, mul_one]
      rw [hid, show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num]
      have hsimp : -u / (2 * (v + u) ^ 2) / (-3 / 2 : ℝ) = u / (3 * (v + u) ^ 2) := by
        have hsum_ne : v + u ≠ 0 := by positivity
        field_simp [hsum_ne]
      rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
      have hvu_sq : (v + u) ^ 2 ≤ 4 * ((n : ℝ) + 2) := by nlinarith [hv2, huv_lt]
      have hu_ge1 : 1 ≤ u := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
      nlinarith
    have hdiv : ¬ Summable (fun n : ℕ ↦ 1 / (24 * ((n : ℝ) + 2))) := by
      intro hs
      have hs' : Summable (fun n : ℕ ↦ ((n : ℝ))⁻¹) := by
        refine (summable_nat_add_iff 2).mp ?_
        refine (hs.mul_left 24).congr fun n ↦ ?_
        push_cast; field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]
      exact Real.not_summable_natCast_inv hs'
    exact hdiv (hsum.of_nonneg_of_le (fun n ↦ by positivity) hge)

end Papers.arxiv_1207_1126

end

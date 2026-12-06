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

public import Papers.arxiv_1201_1315.OzdenIdentities
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# Complex Generating Functions, Real-Parameter Corollaries, and Disk-Pole Witnesses

This module develops the complex-analytic exponential generating functions, Taylor power-series
convergences, real `(a, b)` exponent specializations (`a ^ b` and `β ^ (b : ℂ)`), and disk-pole
counterexamples for `main.tex` (`arXiv:1201.1315v1`).

## Main declarations

- Complex generating kernels and functions: `ozdenComplexFactor`,
  `multiTwistedOzdenComplexFun`, `dirichletOzdenComplexFun`,
  `mul_ozdenComplexFactor`, `differentiableOn_ozdenComplexFactor`,
  `exists_pos_poleFree_ozdenComplexFactor`,
  `differentiableOn_multiTwistedOzdenComplexFun`,
  `differentiableOn_dirichletOzdenComplexFun`.
- Convergent Taylor expansions (`HasSum`): `hasSum_multiTwistedOzdenComplexFun`,
  `hasSum_multiTwistedOzdenNumber`, `hasSum_ozdenComplexPoly`,
  `hasSum_dirichletOzdenComplexFun`.
- Real `(a, b, β)` exponent corollaries (`0 < a`, `b : ℝ`, `β : ℂ`):
  `hasSum_ozdenComplexPoly_realPow`,
  `hasSum_multiTwistedOzdenComplexFun_realPow`,
  `hasSum_multiTwistedOzdenNumber_realPow`,
  `hasSum_dirichletOzdenComplexFun_realPow`.
- Disk-pole counterexamples:
  `ozdenComplex_disk_pole_center_counterexample`,
  `ozdenComplex_origin_pole_counterexample`,
  `dirichletOzdenComplex_disk_pole_counterexample`.

## Source correspondence (`main.tex`, `arXiv:1201.1315v1`)

- Section 1 (`Definition 1 Eq. (1.4)`, lines 398–453): `ozdenComplexFactor`,
  `hasSum_ozdenComplexPoly`, `hasSum_ozdenComplexPoly_realPow`.
- Section 1 (`Definition 2 Eq. (1.7)`, lines 680–714): `dirichletOzdenComplexFun`,
  `hasSum_dirichletOzdenComplexFun`,
  `hasSum_dirichletOzdenComplexFun_realPow`.
- Section 2 (`Eq. (2.6)`, lines 1071–1075) and Section 3 (`Eq. (3.1)`, lines 1210–1215):
  `multiTwistedOzdenComplexFun`, `hasSum_multiTwistedOzdenComplexFun`,
  `hasSum_multiTwistedOzdenNumber`,
  `hasSum_multiTwistedOzdenComplexFun_realPow`,
  `hasSum_multiTwistedOzdenNumber_realPow`.

## Formalization notes

- **Unchecked poles in `Eq. (1.4)`, `Eq. (1.7)`, and `Eq. (3.1)` disks (`lines 405, 696, 1213`)**:
  At $a = 1, b = 1, \beta = 2, w = 1$ and every $k \in \mathbb{N}$ (including $k \ge 1$), the disk
  center $t = -\log 2$ lies inside $\lvert t + \log((\beta / a)^b) \rvert < 2\pi$ while the
  denominator $2 e^t - 1$ vanishes and $2 (t / 2)^k \ne 0$
  (`ozdenComplex_disk_pole_center_counterexample`); at $w = a = b = \beta = 1, k = 0$, $t = 0$ is
  already a pole (`ozdenComplex_origin_pole_counterexample`); and for `Eq. (1.7)` with primitive
  character $\chi_4$ of conductor $d = 4$, $k = 1$, and $a = b = \beta = 1$, $t = \pi i / 2$
  satisfies $\lvert t + b\log(\beta / a) \rvert < 2\pi$ while $e^{4 t} - 1 = 0$ and the numerator is
  nonzero (`dirichletOzdenComplex_disk_pole_counterexample`). Moreover, the radius condition in
  `Eq. (1.4)` omits the exponent $b$ in $b \log(\beta / a)$.
-/

public section

open Finset
open scoped Polynomial Topology NNReal

namespace Papers.arxiv_1201_1315

section ComplexGenerating

open Complex

/-- The single complex Ozden generating factor, with the removable singularity at $t = 0$
resolved via `Bernoulli.bernoulliGenKernel 0 t` when $w B = A$ and $1 \le k$. -/
@[expose] noncomputable def ozdenComplexFactor (w : ℂ) (k : ℕ) (A B t : ℂ) : ℂ :=
  if w * B = A then
    if k = 0 then 0
    else 2 * (2 : ℂ)⁻¹ ^ k * t ^ (k - 1) * A⁻¹ * Bernoulli.bernoulliGenKernel 0 t
  else
    2 * (t / 2) ^ k / (w * B * Complex.exp t - A)

/-- Explicit definitional formula for `ozdenComplexFactor`. -/
theorem ozdenComplexFactor_def (w : ℂ) (k : ℕ) (A B t : ℂ) :
    ozdenComplexFactor w k A B t =
      if w * B = A then
        if k = 0 then 0
        else 2 * (2 : ℂ)⁻¹ ^ k * t ^ (k - 1) * A⁻¹ * Bernoulli.bernoulliGenKernel 0 t
      else
        2 * (t / 2) ^ k / (w * B * Complex.exp t - A) := rfl

/-- Evaluation of `ozdenComplexFactor` in the non-degenerate case $w B \ne A$. -/
theorem ozdenComplexFactor_of_ne {w A B : ℂ} (h : w * B ≠ A) (k : ℕ) (t : ℂ) :
    ozdenComplexFactor w k A B t = 2 * (t / 2) ^ k / (w * B * Complex.exp t - A) := by
  simp [ozdenComplexFactor, h]

/-- Evaluation of `ozdenComplexFactor` in the degenerate case $w B = A$ with $1 \le k$. -/
theorem ozdenComplexFactor_of_eq {w A B : ℂ} (h : w * B = A) {k : ℕ} (hk : 1 ≤ k) (t : ℂ) :
    ozdenComplexFactor w k A B t =
      2 * (2 : ℂ)⁻¹ ^ k * t ^ (k - 1) * A⁻¹ * Bernoulli.bernoulliGenKernel 0 t := by
  have hk0 : k ≠ 0 := by omega
  rw [ozdenComplexFactor_def, ite_eq_left h, ite_eq_right hk0]

/-- Evaluation of `ozdenComplexFactor` in the degenerate case $w B = A$ with $k = 0$. -/
@[simp, grind =]
theorem ozdenComplexFactor_of_eq_zero {w A B : ℂ} (h : w * B = A) (t : ℂ) :
    ozdenComplexFactor w 0 A B t = 0 := by
  rw [ozdenComplexFactor_def, ite_eq_left h, ite_eq_left rfl]

/-- Clearing identity $(w B e^t - A) \, \mathrm{ozdenComplexFactor}(w, k, A, B, t) = 2 (t/2)^k$
on the pole-free domain. -/
theorem mul_ozdenComplexFactor {w : ℂ} {k : ℕ} {A B t : ℂ}
    (h : (w * B ≠ A ∧ w * B * Complex.exp t - A ≠ 0) ∨
      (w * B = A ∧ 1 ≤ k ∧ A ≠ 0 ∧ ‖t‖ < 2 * Real.pi)) :
    (w * B * Complex.exp t - A) * ozdenComplexFactor w k A B t = 2 * (t / 2) ^ k := by
  rcases h with ⟨hne, hden⟩ | ⟨heq, hk, hA, ht⟩
  · rw [ozdenComplexFactor_of_ne hne, mul_div_cancel₀ _ hden]
  · rw [ozdenComplexFactor_of_eq heq hk, heq]
    by_cases ht0 : t = 0
    · subst ht0; simp [show k ≠ 0 by omega]
    · have hexp : Complex.exp t - 1 ≠ 0 := Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi ht0 ht
      rw [Bernoulli.bernoulliGenKernel_of_ne_zero 0 ht0, zero_mul, Complex.exp_zero, mul_one]
      have hpow : t * t ^ (k - 1) = t ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
      calc (A * Complex.exp t - A) *
            (2 * (2 : ℂ)⁻¹ ^ k * t ^ (k - 1) * A⁻¹ * (t / (Complex.exp t - 1)))
          = 2 * (2 : ℂ)⁻¹ ^ k * (t * t ^ (k - 1)) * (A * A⁻¹) *
              ((Complex.exp t - 1) / (Complex.exp t - 1)) := by ring
        _ = 2 * (t / 2) ^ k := by
          rw [hpow, mul_inv_cancel₀ hA, div_self hexp, mul_one, mul_one, div_eq_mul_inv,
            mul_pow]; ring

/-- Complex differentiability of `ozdenComplexFactor w k A B` on `Metric.ball 0 R`. -/
theorem differentiableOn_ozdenComplexFactor {w : ℂ} {k : ℕ} {A B : ℂ} {R : ℝ}
    (h : (w * B ≠ A ∧ ∀ t : ℂ, ‖t‖ < R → w * B * Complex.exp t - A ≠ 0) ∨
      (w * B = A ∧ 1 ≤ k ∧ A ≠ 0 ∧ R ≤ 2 * Real.pi)) :
    DifferentiableOn ℂ (ozdenComplexFactor w k A B) (Metric.ball 0 R) := by
  rcases h with ⟨hne, hden⟩ | ⟨heq, hk, _, hR⟩
  · rw [show ozdenComplexFactor w k A B = fun t : ℂ ↦
        2 * (t / 2) ^ k / (w * B * Complex.exp t - A) from
      funext fun t ↦ ozdenComplexFactor_of_ne hne k t]
    exact DifferentiableOn.div (by fun_prop) (by fun_prop) fun t ht ↦
      hden t (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  · rw [show ozdenComplexFactor w k A B = fun t : ℂ ↦
        2 * (2 : ℂ)⁻¹ ^ k * t ^ (k - 1) * A⁻¹ * Bernoulli.bernoulliGenKernel 0 t from
      funext fun t ↦ ozdenComplexFactor_of_eq heq hk t]
    exact DifferentiableOn.mul (by fun_prop) <|
      (Bernoulli.differentiableOn_bernoulliGenKernel 0).mono fun t ht ↦
        lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using ht) hR

/-- Existence of a positive pole-free radius for `ozdenComplexFactor`. -/
theorem exists_pos_poleFree_ozdenComplexFactor {w : ℂ} {k : ℕ} {A B : ℂ}
    (h : w * B ≠ A ∨ (1 ≤ k ∧ A ≠ 0)) :
    ∃ R > 0, (w * B ≠ A ∧ ∀ t : ℂ, ‖t‖ < R → w * B * Complex.exp t - A ≠ 0) ∨
      (w * B = A ∧ 1 ≤ k ∧ A ≠ 0 ∧ R ≤ 2 * Real.pi) := by
  by_cases heq : w * B = A
  · rcases h with hne | ⟨hk, hA⟩
    · exact absurd heq hne
    · exact ⟨2 * Real.pi, by positivity, Or.inr ⟨heq, hk, hA, le_rfl⟩⟩
  · have hcont : Continuous fun t : ℂ ↦ w * B * Complex.exp t - A := by fun_prop
    have h0 : w * B * Complex.exp 0 - A ≠ 0 := by simpa using sub_ne_zero.mpr heq
    obtain ⟨R, hR, hb⟩ := Metric.mem_nhds_iff.mp (hcont.continuousAt.eventually_ne h0)
    exact ⟨R, hR, Or.inl ⟨heq, fun t ht ↦
      hb (by simpa [Metric.mem_ball, dist_zero_right] using ht)⟩⟩

/-- Complex analytic generating function for the multiple twisted Ozden polynomials. -/
@[expose] noncomputable def multiTwistedOzdenComplexFun (h : ℕ) (w x : ℂ) (k : ℕ) (A B t : ℂ) : ℂ :=
  ozdenComplexFactor w k A B t ^ h * Complex.exp (x * t)

/-- Explicit definitional formula for `multiTwistedOzdenComplexFun`. -/
theorem multiTwistedOzdenComplexFun_def (h : ℕ) (w x : ℂ) (k : ℕ) (A B t : ℂ) :
    multiTwistedOzdenComplexFun h w x k A B t =
      ozdenComplexFactor w k A B t ^ h * Complex.exp (x * t) := rfl

/-- Complex differentiability of `multiTwistedOzdenComplexFun` on `Metric.ball 0 R`. -/
theorem differentiableOn_multiTwistedOzdenComplexFun (h : ℕ) (w x : ℂ) {k : ℕ} {A B : ℂ} {R : ℝ}
    (hcond : (w * B ≠ A ∧ ∀ t : ℂ, ‖t‖ < R → w * B * Complex.exp t - A ≠ 0) ∨
      (w * B = A ∧ 1 ≤ k ∧ A ≠ 0 ∧ R ≤ 2 * Real.pi)) :
    DifferentiableOn ℂ (multiTwistedOzdenComplexFun h w x k A B) (Metric.ball 0 R) :=
  ((differentiableOn_ozdenComplexFactor hcond).pow h).mul (by fun_prop)

/-- Complex analytic generating function for the Dirichlet-character twisted Ozden polynomials. -/
@[expose]
noncomputable def dirichletOzdenComplexFun {d : ℕ} (χ : DirichletCharacter ℂ d) (x : ℂ) (k : ℕ)
    (A B t : ℂ) : ℂ :=
  (d : ℂ)⁻¹ ^ k * ∑ j ∈ range d, χ j * (B / A) ^ j *
    ozdenComplexFactor 1 k (A ^ d) (B ^ d) ((d : ℂ) * t) * Complex.exp ((x + (j : ℂ)) * t)

/-- Explicit definitional formula for `dirichletOzdenComplexFun`. -/
theorem dirichletOzdenComplexFun_def {d : ℕ} (χ : DirichletCharacter ℂ d) (x : ℂ) (k : ℕ)
    (A B t : ℂ) :
    dirichletOzdenComplexFun χ x k A B t = (d : ℂ)⁻¹ ^ k * ∑ j ∈ range d,
      χ j * (B / A) ^ j * ozdenComplexFactor 1 k (A ^ d) (B ^ d) ((d : ℂ) * t) *
        Complex.exp ((x + (j : ℂ)) * t) := rfl

/-- Complex differentiability of `dirichletOzdenComplexFun` on `Metric.ball 0 R`. -/
theorem differentiableOn_dirichletOzdenComplexFun {d : ℕ} (χ : DirichletCharacter ℂ d)
    (x : ℂ) {k : ℕ} {A B : ℂ} {R : ℝ}
    (hcond : (B ^ d ≠ A ^ d ∧ ∀ t : ℂ, ‖t‖ < (d : ℝ) * R → B ^ d * Complex.exp t - A ^ d ≠ 0) ∨
      (B ^ d = A ^ d ∧ 1 ≤ k ∧ A ^ d ≠ 0 ∧ (d : ℝ) * R ≤ 2 * Real.pi)) :
    DifferentiableOn ℂ (dirichletOzdenComplexFun χ x k A B) (Metric.ball 0 R) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · have hfn : dirichletOzdenComplexFun χ x k A B = fun _ ↦ 0 := by
      ext t; simp [dirichletOzdenComplexFun_def]
    rw [hfn]; exact differentiableOn_const 0
  · have hcond1 : ((1 : ℂ) * B ^ d ≠ A ^ d ∧
        ∀ t : ℂ, ‖t‖ < (d : ℝ) * R → (1 : ℂ) * B ^ d * Complex.exp t - A ^ d ≠ 0) ∨
        ((1 : ℂ) * B ^ d = A ^ d ∧ 1 ≤ k ∧ A ^ d ≠ 0 ∧ (d : ℝ) * R ≤ 2 * Real.pi) := by
      simpa only [one_mul] using hcond
    have hd_fac : DifferentiableOn ℂ
        (fun t : ℂ ↦ ozdenComplexFactor 1 k (A ^ d) (B ^ d) ((d : ℂ) * t)) (Metric.ball 0 R) :=
      (differentiableOn_ozdenComplexFactor hcond1).comp (by fun_prop) fun t ht ↦ by
        rw [Metric.mem_ball, dist_zero_right] at ht ⊢; rw [norm_mul, Complex.norm_natCast]
        exact mul_lt_mul_of_pos_left ht (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0))
    have hfn : dirichletOzdenComplexFun χ x k A B = fun t : ℂ ↦ (d : ℂ)⁻¹ ^ k *
        ∑ j ∈ range d, χ j * (B / A) ^ j *
          ozdenComplexFactor 1 k (A ^ d) (B ^ d) ((d : ℂ) * t) *
          Complex.exp ((x + (j : ℂ)) * t) := rfl
    rw [hfn]; exact DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun _ _ ↦
      (hd_fac.const_mul _).mul (by fun_prop)) _

private noncomputable def taylorSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)

private lemma taylorSeries_congr_nhds {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    taylorSeries f = taylorSeries g := by
  ext n; simp only [taylorSeries, PowerSeries.coeff_mk]; rw [h.iteratedDeriv_eq n]

private lemma taylorSeries_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (fun t ↦ f t * g t) = taylorSeries f * taylorSeries g := by
  ext n; simp only [taylorSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [iteratedDeriv_fun_mul (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top),
    Finset.sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  have hchC : ((n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ)) =
      (n.factorial : ℂ) := mod_cast Nat.choose_mul_factorial_mul_factorial
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))]; rw [← hchC]; ring

private lemma taylorSeries_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h : ℕ) :
    taylorSeries (fun t ↦ f t ^ h) = taylorSeries f ^ h := by
  induction h with
  | zero =>
    ext n; simp only [pow_zero, taylorSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases n with | zero => simp | succ m => rw [iteratedDeriv_succ', deriv_const']; simp
  | succ h ih =>
    rw [show (fun t ↦ f t ^ (h + 1)) = fun t ↦ f t ^ h * f t from funext fun t ↦ pow_succ _ _,
      taylorSeries_mul (hf.fun_pow h) hf, ih, pow_succ]

private lemma taylorSeries_exp_mul (x : ℂ) :
    taylorSeries (fun t ↦ Complex.exp (x * t)) = PowerSeries.rescale x (PowerSeries.exp ℂ) := by
  have hid : ∀ n : ℕ, iteratedDeriv n (fun t : ℂ ↦ Complex.exp (x * t)) =
      fun t : ℂ ↦ x ^ n * Complex.exp (x * t) := fun n ↦ by
    induction n with
    | zero => ext t; simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]; ext t
      have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (x * w)) (Complex.exp (x * t) * x) t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul x).cexp
      exact ((hexp.const_mul (x ^ n)).congr_deriv (by rw [pow_succ]; ring)).deriv
  ext n; simp only [taylorSeries, PowerSeries.coeff_mk, hid n, mul_zero, Complex.exp_zero, mul_one,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, eq_ratCast]; push_cast; ring

private lemma taylorSeries_C_mul_X_pow (a : ℂ) (k : ℕ) :
    taylorSeries (fun t : ℂ ↦ a * t ^ k) = PowerSeries.C a * PowerSeries.X ^ k := by
  ext n; simp only [taylorSeries, PowerSeries.coeff_mk, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_pow_zero, PowerSeries.coeff_C_mul_X_pow]
  split_ifs with h
  · subst h; have hfk : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [mul_div_cancel_right₀ _ hfk]
  · simp

private lemma taylorSeries_ozdenComplexFactor {w : ℂ} {k : ℕ} {A B : ℂ}
    (h : w * B ≠ A ∨ (1 ≤ k ∧ A ≠ 0)) :
    taylorSeries (ozdenComplexFactor w k A B) = ozdenFactorSeries w k A B := by
  obtain ⟨R, hR, hcond⟩ := exists_pos_poleFree_ozdenComplexFactor h
  have han : AnalyticAt ℂ (ozdenComplexFactor w k A B) 0 :=
    (differentiableOn_ozdenComplexFactor hcond).analyticAt (Metric.ball_mem_nhds 0 hR)
  have hev : (fun t : ℂ ↦ (w * B * Complex.exp t - A) * ozdenComplexFactor w k A B t) =ᶠ[𝓝 0]
      fun t : ℂ ↦ 2 * (2 : ℂ)⁻¹ ^ k * t ^ k := by
    filter_upwards [Metric.ball_mem_nhds 0 hR] with t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    have hmul : (w * B * Complex.exp t - A) * ozdenComplexFactor w k A B t = 2 * (t / 2) ^ k :=
      hcond.elim (fun p ↦ mul_ozdenComplexFactor (Or.inl ⟨p.1, p.2 t ht⟩))
        (fun p ↦ mul_ozdenComplexFactor (Or.inr ⟨p.1, p.2.1, p.2.2.1, ht.trans_le p.2.2.2⟩))
    rw [hmul, div_eq_mul_inv, mul_pow]; ring
  have hts_lhs : taylorSeries (fun t : ℂ ↦ w * B * Complex.exp t - A) =
      PowerSeries.C (w * B) * PowerSeries.exp ℂ - PowerSeries.C A := by
    ext n; simp only [taylorSeries, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_exp, PowerSeries.coeff_C]
    have hd_sub : iteratedDeriv n (fun t : ℂ ↦ w * B * Complex.exp t - A) 0 =
        w * B - if n = 0 then A else 0 := by
      rw [iteratedDeriv_fun_sub (by fun_prop) contDiffAt_const, iteratedDeriv_const_mul_field,
        show iteratedDeriv n Complex.exp 0 = 1 by
          rw [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp, Complex.exp_zero], mul_one]
      cases n with | zero => simp | succ m => rw [iteratedDeriv_succ', deriv_const']; simp
    rw [hd_sub]; cases n <;> simp [div_eq_mul_inv]
  refine eq_ozdenFactorSeries_of_mul_eq h ?_
  rw [← hts_lhs, ← taylorSeries_mul (Differentiable.analyticAt (by fun_prop) 0) han,
    taylorSeries_congr_nhds hev, taylorSeries_C_mul_X_pow]

private lemma cauchyPowerSeries_eq_coeff_taylorSeries {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (Metric.closedBall 0 R)) (n : ℕ) (t : ℂ) :
    cauchyPowerSeries f 0 R n (fun _ ↦ t) = PowerSeries.coeff n (taylorSeries f) * t ^ n := by
  have hRnn : (0 : ℝ≥0) < ⟨R, hR.le⟩ := by exact_mod_cast hR
  have hfac := (hd.hasFPowerSeriesOnBall hRnn).factorial_smul 1 n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, prod_const_one, one_smul, nsmul_eq_mul]
    at hfac
  have hone : cauchyPowerSeries f 0 R n (fun _ ↦ (1 : ℂ)) =
      PowerSeries.coeff n (taylorSeries f) := by
    rw [taylorSeries, PowerSeries.coeff_mk,
      eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_comm]; exact hfac
  have hfun : (fun _ : Fin n ↦ t) = fun _ : Fin n ↦ t • (1 : ℂ) := by ext; simp
  rw [hfun, (cauchyPowerSeries f 0 R n).map_smul_univ]; simp [hone, mul_comm]

private lemma hasSum_coeff_taylorSeries {f : ℂ → ℂ} {R : ℝ}
    (hd : DifferentiableOn ℂ f (Metric.ball 0 R)) {t : ℂ} (ht : ‖t‖ < R) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (taylorSeries f) * t ^ n) (f t) := by
  let r : ℝ := (‖t‖ + R) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith [norm_nonneg t]
  have hdc : DifferentiableOn ℂ f (Metric.closedBall 0 r) := hd.mono fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [r] at hw; linarith
  let rnn : ℝ≥0 := ⟨r, hr0.le⟩
  have hmem : t ∈ Metric.eball (0 : ℂ) rnn := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
    exact_mod_cast (by dsimp only [r]; linarith : ‖t‖ < r)
  have hsum := (hdc.hasFPowerSeriesOnBall (by exact_mod_cast hr0 : (0 : ℝ≥0) < rnn)).hasSum hmem
  rw [zero_add] at hsum
  exact hsum.congr_fun fun n ↦ (cauchyPowerSeries_eq_coeff_taylorSeries hr0 hdc n t).symm

/-- Convergent exponential generating series for `multiTwistedOzdenPolyVal`. -/
theorem hasSum_multiTwistedOzdenComplexFun (h : ℕ) (w x : ℂ) {k : ℕ} {A B t : ℂ} {R : ℝ}
    (hcond : (w * B ≠ A ∧ ∀ z : ℂ, ‖z‖ < R → w * B * Complex.exp z - A ≠ 0) ∨
      (w * B = A ∧ 1 ≤ k ∧ A ≠ 0 ∧ R ≤ 2 * Real.pi))
    (ht : ‖t‖ < R) :
    HasSum (fun n : ℕ ↦ multiTwistedOzdenPolyVal n h w x k A B * t ^ n / (n.factorial : ℂ))
      (multiTwistedOzdenComplexFun h w x k A B t) := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg t) ht
  have hcond0 : w * B ≠ A ∨ (1 ≤ k ∧ A ≠ 0) :=
    hcond.elim (fun p ↦ Or.inl p.1) (fun p ↦ Or.inr ⟨p.2.1, p.2.2.1⟩)
  have han_fac : AnalyticAt ℂ (ozdenComplexFactor w k A B) 0 :=
    (differentiableOn_ozdenComplexFactor hcond).analyticAt (Metric.ball_mem_nhds 0 hR)
  have han_exp : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (x * z)) 0 :=
    Differentiable.analyticAt (by fun_prop) 0
  have hts : taylorSeries (multiTwistedOzdenComplexFun h w x k A B) =
      multiTwistedOzdenGenSeries h w x k A B := by
    rw [multiTwistedOzdenGenSeries_def]
    calc taylorSeries (multiTwistedOzdenComplexFun h w x k A B)
        = taylorSeries (fun z ↦ ozdenComplexFactor w k A B z ^ h) *
            taylorSeries (fun z ↦ Complex.exp (x * z)) :=
          taylorSeries_mul (han_fac.pow h) han_exp
      _ = ozdenFactorSeries w k A B ^ h * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
          rw [taylorSeries_pow han_fac h, taylorSeries_exp_mul x,
            taylorSeries_ozdenComplexFactor hcond0]
  have hsum := hasSum_coeff_taylorSeries
    (differentiableOn_multiTwistedOzdenComplexFun h w x hcond) ht
  rw [hts] at hsum; refine hsum.congr_fun fun n ↦ ?_
  rw [multiTwistedOzdenPolyVal_def]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- Convergent exponential generating series for `multiTwistedOzdenNumber`. -/
theorem hasSum_multiTwistedOzdenNumber (h : ℕ) (w : ℂ) {k : ℕ} {A B t : ℂ} {R : ℝ}
    (hcond : (w * B ≠ A ∧ ∀ z : ℂ, ‖z‖ < R → w * B * Complex.exp z - A ≠ 0) ∨
      (w * B = A ∧ 1 ≤ k ∧ A ≠ 0 ∧ R ≤ 2 * Real.pi))
    (ht : ‖t‖ < R) :
    HasSum (fun n : ℕ ↦ multiTwistedOzdenNumber n h w k A B * t ^ n / (n.factorial : ℂ))
      (ozdenComplexFactor w k A B t ^ h) := by
  have hs := hasSum_multiTwistedOzdenComplexFun h w 0 hcond ht
  simp only [multiTwistedOzdenComplexFun, zero_mul, Complex.exp_zero, mul_one] at hs
  exact hs.congr_fun fun n ↦ by rw [multiTwistedOzdenNumber_def, multiTwistedOzdenPolyVal_zero_x]

/-- Convergent exponential generating series for `ozdenPolyVal` on any pole-free origin disk
(Definition 1, Eq. (1.4) / equation 8, `main.tex:398–446`). -/
theorem hasSum_ozdenComplexPoly (x : ℂ) {k : ℕ} {A B t : ℂ} {R : ℝ}
    (hcond : (B ≠ A ∧ ∀ z : ℂ, ‖z‖ < R → B * Complex.exp z - A ≠ 0) ∨
      (B = A ∧ 1 ≤ k ∧ A ≠ 0 ∧ R ≤ 2 * Real.pi))
    (ht : ‖t‖ < R) :
    HasSum (fun n : ℕ ↦ ozdenPolyVal n x k A B * t ^ n / (n.factorial : ℂ))
      (ozdenComplexFactor 1 k A B t * Complex.exp (x * t)) := by
  have hs := hasSum_multiTwistedOzdenComplexFun 1 1 x (by simpa only [one_mul] using hcond) ht
  simp only [multiTwistedOzdenComplexFun, pow_one] at hs
  exact hs.congr_fun fun n ↦ by
    rw [ozdenPolyVal_def, ozdenGenSeries_eq_multiTwisted, ← multiTwistedOzdenPolyVal_def]

/-- Convergent exponential generating series for `dirichletOzdenPolyVal` on any pole-free origin
disk (Definition 2, Eq. (1.7) / equation 17, `main.tex:680–714`). -/
theorem hasSum_dirichletOzdenComplexFun {d : ℕ} (hd : 1 ≤ d) (χ : DirichletCharacter ℂ d)
    (x : ℂ) {k : ℕ} {A B t : ℂ} {R : ℝ}
    (hcond : (B ^ d ≠ A ^ d ∧ ∀ z : ℂ, ‖z‖ < (d : ℝ) * R → B ^ d * Complex.exp z - A ^ d ≠ 0) ∨
      (B ^ d = A ^ d ∧ 1 ≤ k ∧ A ^ d ≠ 0 ∧ (d : ℝ) * R ≤ 2 * Real.pi))
    (ht : ‖t‖ < R) :
    HasSum (fun n : ℕ ↦ dirichletOzdenPolyVal χ n x k A B * t ^ n / (n.factorial : ℂ))
      (dirichletOzdenComplexFun χ x k A B t) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdt : ‖(d : ℂ) * t‖ < (d : ℝ) * R := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_lt_mul_of_pos_left ht (Nat.cast_pos.mpr (by omega))
  have hsum := hasSum_sum fun j (_ : j ∈ range d) ↦
    (hasSum_ozdenComplexPoly ((x + (j : ℂ)) / (d : ℂ)) hcond hdt).mul_left
      ((d : ℂ)⁻¹ ^ k * (χ j * (B / A) ^ j))
  have hrhs : (∑ j ∈ range d, (d : ℂ)⁻¹ ^ k * (χ j * (B / A) ^ j) *
        (ozdenComplexFactor 1 k (A ^ d) (B ^ d) ((d : ℂ) * t) *
          Complex.exp ((x + (j : ℂ)) / (d : ℂ) * ((d : ℂ) * t)))) =
      dirichletOzdenComplexFun χ x k A B t := by
    rw [dirichletOzdenComplexFun_def, mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
    have hexp : (x + (j : ℂ)) / (d : ℂ) * ((d : ℂ) * t) = (x + (j : ℂ)) * t := by
      field_simp [hd_ne]
    rw [hexp]; ring
  rw [hrhs] at hsum; refine hsum.congr_fun fun n ↦ ?_
  rw [dirichletOzdenPolyVal_distribution hd χ n x k A B, zpow_sub₀ hd_ne, zpow_natCast,
    zpow_natCast, div_eq_mul_inv, inv_pow, mul_pow, mul_sum, sum_mul, sum_mul]
  exact sum_congr rfl fun j _ ↦ by ring

section RealPowCorollaries

/-- Real-exponent `(a, b, β)` specialization of `hasSum_ozdenComplexPoly` (`0 < a`, `b : ℝ`,
`β : ℂ`). -/
theorem hasSum_ozdenComplexPoly_realPow (x : ℂ) {k : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ)
    {β t : ℂ} {R : ℝ}
    (hcond : (β ^ (b : ℂ) ≠ ((a ^ b : ℝ) : ℂ) ∧
        ∀ z : ℂ, ‖z‖ < R → β ^ (b : ℂ) * Complex.exp z - ((a ^ b : ℝ) : ℂ) ≠ 0) ∨
      (β ^ (b : ℂ) = ((a ^ b : ℝ) : ℂ) ∧ 1 ≤ k ∧ R ≤ 2 * Real.pi))
    (ht : ‖t‖ < R) :
    HasSum
      (fun n : ℕ ↦ ozdenPolyVal n x k ((a ^ b : ℝ) : ℂ) (β ^ (b : ℂ)) * t ^ n / (n.factorial : ℂ))
      (ozdenComplexFactor 1 k ((a ^ b : ℝ) : ℂ) (β ^ (b : ℂ)) t * Complex.exp (x * t)) :=
  hasSum_ozdenComplexPoly x
    (hcond.elim Or.inl fun p ↦
      Or.inr ⟨p.1, p.2.1, Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha b).ne', p.2.2⟩)
    ht

/-- Real-exponent `(a, b, β)` specialization of `hasSum_multiTwistedOzdenComplexFun`
(`0 < a`, `b : ℝ`, `β : ℂ`). -/
theorem hasSum_multiTwistedOzdenComplexFun_realPow (h : ℕ) (w x : ℂ) {k : ℕ} {a : ℝ}
    (ha : 0 < a) (b : ℝ) {β t : ℂ} {R : ℝ}
    (hcond : (w * β ^ (b : ℂ) ≠ ((a ^ b : ℝ) : ℂ) ∧
        ∀ z : ℂ, ‖z‖ < R → w * β ^ (b : ℂ) * Complex.exp z - ((a ^ b : ℝ) : ℂ) ≠ 0) ∨
      (w * β ^ (b : ℂ) = ((a ^ b : ℝ) : ℂ) ∧ 1 ≤ k ∧ R ≤ 2 * Real.pi))
    (ht : ‖t‖ < R) :
    HasSum
      (fun n : ℕ ↦ multiTwistedOzdenPolyVal n h w x k ((a ^ b : ℝ) : ℂ) (β ^ (b : ℂ)) * t ^ n /
        (n.factorial : ℂ))
      (multiTwistedOzdenComplexFun h w x k ((a ^ b : ℝ) : ℂ) (β ^ (b : ℂ)) t) :=
  hasSum_multiTwistedOzdenComplexFun h w x
    (hcond.elim Or.inl fun p ↦
      Or.inr ⟨p.1, p.2.1, Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha b).ne', p.2.2⟩)
    ht

/-- Real-exponent `(a, b, β)` specialization of `hasSum_multiTwistedOzdenNumber`
(`0 < a`, `b : ℝ`, `β : ℂ`). -/
theorem hasSum_multiTwistedOzdenNumber_realPow (h : ℕ) (w : ℂ) {k : ℕ} {a : ℝ}
    (ha : 0 < a) (b : ℝ) {β t : ℂ} {R : ℝ}
    (hcond : (w * β ^ (b : ℂ) ≠ ((a ^ b : ℝ) : ℂ) ∧
        ∀ z : ℂ, ‖z‖ < R → w * β ^ (b : ℂ) * Complex.exp z - ((a ^ b : ℝ) : ℂ) ≠ 0) ∨
      (w * β ^ (b : ℂ) = ((a ^ b : ℝ) : ℂ) ∧ 1 ≤ k ∧ R ≤ 2 * Real.pi))
    (ht : ‖t‖ < R) :
    HasSum
      (fun n : ℕ ↦ multiTwistedOzdenNumber n h w k ((a ^ b : ℝ) : ℂ) (β ^ (b : ℂ)) * t ^ n /
        (n.factorial : ℂ))
      (ozdenComplexFactor w k ((a ^ b : ℝ) : ℂ) (β ^ (b : ℂ)) t ^ h) :=
  hasSum_multiTwistedOzdenNumber h w
    (hcond.elim Or.inl fun p ↦
      Or.inr ⟨p.1, p.2.1, Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha b).ne', p.2.2⟩)
    ht

/-- Real-exponent `(a, b, β)` specialization of `hasSum_dirichletOzdenComplexFun`
(`0 < a`, `b : ℝ`, `β : ℂ`). -/
theorem hasSum_dirichletOzdenComplexFun_realPow {d : ℕ} (hd : 1 ≤ d)
    (χ : DirichletCharacter ℂ d) (x : ℂ) {k : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ)
    {β t : ℂ} {R : ℝ}
    (hcond : ((β ^ (b : ℂ)) ^ d ≠ ((a ^ b : ℝ) : ℂ) ^ d ∧
        ∀ z : ℂ, ‖z‖ < (d : ℝ) * R →
          (β ^ (b : ℂ)) ^ d * Complex.exp z - ((a ^ b : ℝ) : ℂ) ^ d ≠ 0) ∨
      ((β ^ (b : ℂ)) ^ d = ((a ^ b : ℝ) : ℂ) ^ d ∧ 1 ≤ k ∧ (d : ℝ) * R ≤ 2 * Real.pi))
    (ht : ‖t‖ < R) :
    HasSum
      (fun n : ℕ ↦ dirichletOzdenPolyVal χ n x k ((a ^ b : ℝ) : ℂ) (β ^ (b : ℂ)) * t ^ n /
        (n.factorial : ℂ))
      (dirichletOzdenComplexFun χ x k ((a ^ b : ℝ) : ℂ) (β ^ (b : ℂ)) t) :=
  hasSum_dirichletOzdenComplexFun hd χ x
    (hcond.elim Or.inl fun p ↦ Or.inr
      ⟨p.1, p.2.1, pow_ne_zero d (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha b).ne'),
        p.2.2⟩)
    ht

end RealPowCorollaries

section PoleCounterexamples

/-- Disk-center pole counterexample at $a = 1, b = 1, \beta = 2, w = 1$ for every $k \in \mathbb{N}$
(including $k \ge 1$): the point $t = -\log 2$ lies at the center of
$\lvert t + \log((\beta / a)^b) \rvert < 2\pi$ while the denominator $w \beta^b e^t - a^b =
2 e^{-\log 2} - 1$ vanishes and the numerator $2 (t / 2)^k$ is nonzero for all $k \in \mathbb{N}$.
-/
theorem ozdenComplex_disk_pole_center_counterexample :
    let a : ℝ := 1
    let b : ℝ := 1
    let β : ℂ := 2
    let t : ℂ := -(Real.log 2 : ℂ)
    ‖t + ((b * Real.log (2 / a) : ℝ) : ℂ)‖ < 2 * Real.pi ∧
      (1 : ℂ) * β ^ (b : ℂ) * Complex.exp t - ((a ^ b : ℝ) : ℂ) = 0 ∧
      ∀ k : ℕ, (2 : ℂ) * (t / 2) ^ k ≠ 0 := by
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · simpa only [div_one, one_mul, neg_add_cancel, norm_zero] using mul_pos two_pos Real.pi_pos
  · rw [one_mul, Real.rpow_one, ofReal_one, cpow_one, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  · have ht_ne : -(Real.log 2 : ℂ) ≠ 0 :=
      neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne')
    exact mul_ne_zero two_ne_zero (pow_ne_zero k (div_ne_zero ht_ne two_ne_zero))

/-- Degenerate origin pole counterexample at $w = 1, a = 1, b = 1, \beta = 1, k = 0$: $t = 0$
lies inside $\lvert t \rvert < 2\pi$ while $w \beta^b e^0 - a^b = 0$ and the numerator
$2 (t / 2)^0 = 2 \ne 0$. -/
theorem ozdenComplex_origin_pole_counterexample :
    let a : ℝ := 1
    let b : ℝ := 1
    let β : ℂ := 1
    let t : ℂ := 0
    ‖t + ((b * Real.log (1 / a) : ℝ) : ℂ)‖ < 2 * Real.pi ∧
      (1 : ℂ) * β ^ (b : ℂ) * Complex.exp t - ((a ^ b : ℝ) : ℂ) = 0 ∧
      (2 : ℂ) * (t / 2) ^ 0 ≠ 0 := by
  simp [Real.pi_pos]

/-- Primitive conductor-$4$ disk-pole counterexample ($d = 4$, $k = 1$, $a = b = \beta = 1$,
primitive character $\chi_4$ of conductor $4$): at $t = \pi i / 2$, one has
$\lvert t + b \log(\beta / a) \rvert = \pi / 2 < 2\pi$ while the denominator
$\beta^{bd} e^{dt} - a^{bd} = 0$ vanishes and the numerator
$2 (t / 2)^1 \sum_{j=1}^4 \chi_4(j) (\beta / a)^{bj} e^{j t} = 2 i t = -\pi \ne 0$. -/
theorem dirichletOzdenComplex_disk_pole_counterexample :
    let d : ℕ := 4
    let a : ℝ := 1
    let b : ℝ := 1
    let β : ℂ := 1
    let χ : DirichletCharacter ℂ d := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    let t : ℂ := Real.pi * Complex.I / 2
    χ.conductor = 4 ∧
      ‖t + ((b * Real.log (1 / a) : ℝ) : ℂ)‖ < 2 * Real.pi ∧
      (β ^ (b : ℂ)) ^ d * Complex.exp ((d : ℂ) * t) - ((a ^ b : ℝ) : ℂ) ^ d = 0 ∧
      2 * (t / 2) ^ 1 *
        ∑ j ∈ Icc (1 : ℕ) d, χ j * (β ^ (b : ℂ) / ((a ^ b : ℝ) : ℂ)) ^ j *
          Complex.exp ((j : ℂ) * t) ≠ 0 := by
  dsimp only
  set χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hcond : χ.conductor = 4 := by
    refine DirichletCharacter.conductor_eq_four_of_apply_one_ne_apply_three χ ?_
    have h1 : χ (1 : ℤ) = 1 := by simp [χ]
    have h3 : χ (3 : ℤ) = -1 := by
      change (ZMod.χ₄ (3 : ZMod 4) : ℂ) = -1
      rw [(by decide : ZMod.χ₄ (3 : ZMod 4) = -1), Int.cast_neg, Int.cast_one]
    rw [h1, h3]; norm_num
  have ht_norm : ‖(Real.pi * Complex.I / 2 : ℂ) + ((1 * Real.log (1 / 1) : ℝ) : ℂ)‖ <
      2 * Real.pi := by
    rw [div_one, Real.log_one, mul_zero, ofReal_zero, add_zero, norm_div, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith [Real.pi_pos]
  have hden : ((1 : ℂ) ^ ((1 : ℝ) : ℂ)) ^ 4 *
      Complex.exp ((4 : ℕ) * (Real.pi * Complex.I / 2)) -
      ((1 ^ (1 : ℝ) : ℝ) : ℂ) ^ 4 = 0 := by
    rw [ofReal_one, cpow_one, Real.rpow_one, ofReal_one, one_pow, one_mul,
      show ((4 : ℕ) : ℂ) * (Real.pi * Complex.I / 2) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, sub_self]
  have hc1 : χ (1 : ZMod 4) = 1 := by
    change (ZMod.χ₄ 1 : ℂ) = 1; rw [(by decide : ZMod.χ₄ 1 = 1)]; norm_num
  have hc2 : χ (2 : ZMod 4) = 0 := by
    change (ZMod.χ₄ 2 : ℂ) = 0; rw [(by decide : ZMod.χ₄ 2 = 0)]; norm_num
  have hc3 : χ (3 : ZMod 4) = -1 := by
    change (ZMod.χ₄ 3 : ℂ) = -1; rw [(by decide : ZMod.χ₄ 3 = -1)]; norm_num
  have hc4 : χ (4 : ZMod 4) = 0 := by
    change (ZMod.χ₄ 4 : ℂ) = 0; rw [(by decide : ZMod.χ₄ 4 = 0)]; norm_num
  have hexp1 : Complex.exp (Real.pi * Complex.I / 2) = Complex.I := by
    rw [show (Real.pi * Complex.I / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  have hexp3 : Complex.exp ((3 : ℂ) * (Real.pi * Complex.I / 2)) = -Complex.I := by
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, hexp1]
    norm_num [pow_three]
  have hsum_val : ∑ j ∈ Icc (1 : ℕ) 4, χ j *
      ((1 : ℂ) ^ ((1 : ℝ) : ℂ) / ((1 ^ (1 : ℝ) : ℝ) : ℂ)) ^ j *
      Complex.exp ((j : ℂ) * (Real.pi * Complex.I / 2)) = 2 * Complex.I := by
    rw [show Icc (1 : ℕ) 4 = {1, 2, 3, 4} from by decide, sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [Nat.cast_one, Nat.cast_ofNat, hc1, hc2, hc3, hc4, ofReal_one, cpow_one,
      Real.rpow_one, div_one, one_pow, mul_one, one_mul, zero_mul, add_zero, zero_add]
    rw [hexp1, hexp3]; ring
  have hnum : 2 * ((Real.pi * Complex.I / 2 : ℂ) / 2) ^ 1 *
      ∑ j ∈ Icc (1 : ℕ) 4, χ j *
        ((1 : ℂ) ^ ((1 : ℝ) : ℂ) / ((1 ^ (1 : ℝ) : ℝ) : ℂ)) ^ j *
        Complex.exp ((j : ℂ) * (Real.pi * Complex.I / 2)) ≠ 0 := by
    rw [hsum_val, pow_one]
    have hval : 2 * ((Real.pi * Complex.I / 2 : ℂ) / 2) * (2 * Complex.I) = -(Real.pi : ℂ) := by
      ring_nf; simp
    rw [hval]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact ⟨hcond, ht_norm, hden, hnum⟩

end PoleCounterexamples

end ComplexGenerating

end Papers.arxiv_1201_1315

/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Circle Method Fourier Decomposition & Bessel Bound (Section 3.2)

Formalizes the analytic circle-method decomposition of Section 3.2 of Bourgain–Kontorovich
(`arXiv:1205.4416v2`):
- **Hat function** $\mathfrak{t}(x) = \max(0, \min(1 + x, 1 - x))$ (`eq:hatFunc`) and its
  Fourier transform $\hat{\mathfrak{t}}(y) = \left(\frac{\sin(\pi y)}{\pi y}\right)^2$,
- **Major/minor arc decomposition** (`eq:cMNUdef`, `eq:cENUdef`, `eq:RNcMcE`),
- **Bessel / $L^2$ Parseval inequality** for the minor-arc error $\mathcal{E}_N^U(n)$
  (`minorArc_L2_le`, `eq:cEN2bnd`).
-/

public section

namespace Papers.arxiv_1205_4416

/-- The hat function $\mathfrak{t}(x) = \min(1 + x, 1 - x)^+$ from `(eq:hatFunc)`. -/
@[expose] noncomputable def hatFunc (x : ℝ) : ℝ :=
  max 0 (min (1 + x) (1 - x))

theorem hatFunc_nonneg (x : ℝ) : 0 ≤ hatFunc x :=
  le_max_left 0 _

theorem hatFunc_le_one (x : ℝ) : hatFunc x ≤ 1 := by
  dsimp only [hatFunc]
  refine max_le zero_le_one ?_
  rcases le_total x 0 with hx | hx
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem hatFunc_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ |x|) : hatFunc x = 0 := by
  dsimp only [hatFunc]
  refine max_eq_left ?_
  rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)

theorem one_sub_hatFunc_abs {x : ℝ} (hx : |x| ≤ 1) : |1 - hatFunc x| = |x| := by
  have hx1 : -1 ≤ x ∧ x ≤ 1 := abs_le.mp hx
  rcases le_total x 0 with hx0 | hx0
  · have hmin : min (1 + x) (1 - x) = 1 + x := min_eq_left (by linarith)
    have hmax : hatFunc x = 1 + x := by
      dsimp only [hatFunc]; rw [hmin]; exact max_eq_right (by linarith)
    rw [hmax, show 1 - (1 + x) = -x by ring, abs_neg]
  · have hmin : min (1 + x) (1 - x) = 1 - x := min_eq_right (by linarith)
    have hmax : hatFunc x = 1 - x := by
      dsimp only [hatFunc]; rw [hmin]; exact max_eq_right (by linarith)
    rw [hmax, show 1 - (1 - x) = x by ring]

/-- Fourier transform of the hat function (`eq:hatFunc`): for $y \ne 0$,
$$\int_{-1}^{1} \mathfrak{t}(x) e^{-2\pi i x y}\, dx =
  \left(\frac{\sin(\pi y)}{\pi y}\right)^2.$$ -/
theorem hatFunc_fourierTransform {y : ℝ} (hy : y ≠ 0) :
    ∫ x in (-1 : ℝ)..1, (hatFunc x : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * x * y) =
      (((Real.sin (Real.pi * y) / (Real.pi * y)) ^ 2 : ℝ) : ℂ) := by
  have hsplit : ∫ x in (-1 : ℝ)..1,
        (hatFunc x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * y) =
      (∫ x in (-1 : ℝ)..0, (hatFunc x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * y)) +
      (∫ x in (0 : ℝ)..1, (hatFunc x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * y)) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · refine Continuous.intervalIntegrable ?_ _ _
      dsimp only [hatFunc]; fun_prop
    · refine Continuous.intervalIntegrable ?_ _ _
      dsimp only [hatFunc]; fun_prop
  rw [hsplit]
  have hleft_eq : ∫ x in (-1 : ℝ)..0,
        (hatFunc x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * y) =
      ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x * y) := by
    have hneg := intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ (hatFunc x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * y))
      (a := (0 : ℝ)) (b := 1)
    rw [neg_zero] at hneg
    rw [← hneg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hhat : hatFunc (-x) = 1 - x := by
      dsimp only [hatFunc]
      have hmin : min (1 + -x) (1 - -x) = 1 - x := min_eq_left (by linarith [hx.1])
      rw [hmin]
      exact max_eq_right (by linarith [hx.2])
    rw [hhat]
    congr 2
    push_cast
    ring
  have hright_eq : ∫ x in (0 : ℝ)..1,
        (hatFunc x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * y) =
      ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * y) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hhat : hatFunc x = 1 - x := by
      dsimp only [hatFunc]
      have hmin : min (1 + x) (1 - x) = 1 - x := min_eq_right (by linarith [hx.1])
      rw [hmin]
      exact max_eq_right (by linarith [hx.2])
    rw [hhat]
  rw [hleft_eq, hright_eq, ← intervalIntegral.integral_add]
  · have hcos_eq : ∀ x : ℝ,
        ((1 - x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x * y) +
          ((1 - x : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * y) =
        ((2 * (1 - x) * Real.cos (2 * Real.pi * y * x) : ℝ) : ℂ) := by
      intro x
      have h1 : (2 * Real.pi * Complex.I * x * y) =
          ((2 * Real.pi * y * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : (-2 * Real.pi * Complex.I * x * y) =
          (-((2 * Real.pi * y * x : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos]
      push_cast
      ring
    simp_rw [hcos_eq, intervalIntegral.integral_ofReal]
    congr 1
    let c : ℝ := 2 * Real.pi * y
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hy
    let F : ℝ → ℝ := fun x ↦
      (2 * (1 - x) * Real.sin (c * x)) / c - (2 * Real.cos (c * x)) / c ^ 2
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (2 * (1 - x) * Real.cos (2 * Real.pi * y * x)) x := by
      intro x _
      have hd1 : HasDerivAt (fun t ↦ 2 * (1 - t)) (-2) x := by
        simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul 2
      have hd_cx : HasDerivAt (fun t ↦ c * t) c x := by
        simpa using (hasDerivAt_id x).const_mul c
      have hdsin : HasDerivAt (fun t ↦ Real.sin (c * t)) (Real.cos (c * x) * c) x :=
        (Real.hasDerivAt_sin (c * x)).comp x hd_cx
      have hdcos : HasDerivAt (fun t ↦ Real.cos (c * t)) (-Real.sin (c * x) * c) x :=
        (Real.hasDerivAt_cos (c * x)).comp x hd_cx
      have hd_prod : HasDerivAt (fun t ↦ (2 * (1 - t)) * Real.sin (c * t) / c)
          (((-2) * Real.sin (c * x) + 2 * (1 - x) * (Real.cos (c * x) * c)) / c) x :=
        (hd1.mul hdsin).div_const c
      have hd_sub : HasDerivAt (fun t ↦ 2 * Real.cos (c * t) / c ^ 2)
          ((2 * (-Real.sin (c * x) * c)) / c ^ 2) x :=
        (hdcos.const_mul 2).div_const (c ^ 2)
      convert hd_prod.sub hd_sub using 1
      dsimp only [c]
      field_simp [hc]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
      refine Continuous.intervalIntegrable ?_ _ _
      fun_prop)]
    dsimp only [F, c]
    simp only [sub_self, mul_zero, zero_mul, zero_div, zero_sub, Real.sin_zero, Real.cos_zero]
    have hcos_sq : Real.cos (2 * Real.pi * y * 1) = 1 - 2 * Real.sin (Real.pi * y) ^ 2 := by
      rw [mul_one, show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * y)]
    rw [hcos_sq]
    have hpiy : Real.pi * y ≠ 0 := mul_ne_zero Real.pi_ne_zero hy
    field_simp [Real.pi_ne_zero, hy, hpiy]
    ring
  · refine Continuous.intervalIntegrable (by fun_prop) _ _
  · refine Continuous.intervalIntegrable (by fun_prop) _ _

/-- Fourier coefficient on $[0, 1]$: $\int_0^1 F(\theta) e(-n\theta)\, d\theta$. -/
@[expose] noncomputable def fourierCoeffUnit (F : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ θ in (0 : ℝ)..1, F θ * Complex.exp (-2 * Real.pi * Complex.I * n * θ)

/-- Major-arc term $\mathcal{M}_N^U(n)$ from `(eq:cMNUdef)`. -/
@[expose] noncomputable def majorArcTerm (T Rhat : ℝ → ℂ) (n : ℤ) : ℂ :=
  fourierCoeffUnit (fun θ ↦ T θ * Rhat θ) n

/-- Minor-arc error term $\mathcal{E}_N^U(n)$ from `(eq:cENUdef)`. -/
@[expose] noncomputable def minorArcTerm (T Rhat : ℝ → ℂ) (n : ℤ) : ℂ :=
  fourierCoeffUnit (fun θ ↦ (1 - T θ) * Rhat θ) n

/-- **Circle-method decomposition** (`eq:RNcMcE`):
$\mathcal{R}_N^U(n) = \mathcal{M}_N^U(n) + \mathcal{E}_N^U(n)$. -/
theorem circleMethod_decomp (T Rhat : ℝ → ℂ) (n : ℤ)
    (hM : IntervalIntegrable (fun θ ↦ T θ * Rhat θ *
      Complex.exp (-2 * Real.pi * Complex.I * n * θ)) MeasureTheory.volume 0 1)
    (hE : IntervalIntegrable (fun θ ↦ (1 - T θ) * Rhat θ *
      Complex.exp (-2 * Real.pi * Complex.I * n * θ)) MeasureTheory.volume 0 1) :
    fourierCoeffUnit Rhat n = majorArcTerm T Rhat n + minorArcTerm T Rhat n := by
  dsimp only [fourierCoeffUnit, majorArcTerm, minorArcTerm]
  rw [← intervalIntegral.integral_add hM hE]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  ring

private lemma integral_exp_unit (k : ℤ) :
    ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * k * θ) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    let c : ℂ := 2 * Real.pi * Complex.I * k
    have hc : c ≠ 0 := by
      simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t) / c)
          (Complex.exp (2 * Real.pi * Complex.I * k * θ)) θ := by
      intro θ _
      have hdc : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c θ := by
        simpa using (hasDerivAt_id θ).ofReal_comp.const_mul c
      have hdexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * θ) * c) θ :=
        (Complex.hasDerivAt_exp (c * θ)).comp θ hdc
      convert hdexp.div_const c using 1
      rw [mul_div_cancel_right₀ _ hc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
      refine Continuous.intervalIntegrable ?_ _ _
      fun_prop)]
    have h1 : Complex.exp (c * (1 : ℝ)) = 1 := by
      simp only [c, Complex.ofReal_one, mul_one]
      rw [show 2 * ↑Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have h0 : Complex.exp (c * (0 : ℝ)) = 1 := by simp
    rw [h1, h0, sub_self]

private lemma intervalIntegrable_re {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ (f x).re) MeasureTheory.volume a b :=
  ⟨Complex.reCLM.integrable_comp hf.1, Complex.reCLM.integrable_comp hf.2⟩

private lemma intervalIntegrable_finset_sum_01 {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    IntervalIntegrable (fun θ ↦ ∑ i ∈ s, f i θ) MeasureTheory.volume 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_01 {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    ∫ θ in (0 : ℝ)..1, ∑ i ∈ s, f i θ = ∑ i ∈ s, ∫ θ in (0 : ℝ)..1, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add (hf a (Finset.mem_insert_self a s))
      (intervalIntegrable_finset_sum_01 s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Bessel's inequality on $[0, 1]$**: for any finite set $S \subset \mathbb{Z}$ and
square-integrable $F$ on $[0, 1]$,
$$\sum_{n \in S} |\hat{F}(n)|^2 \le \int_0^1 |F(\theta)|^2\, d\theta.$$ -/
theorem bessel_ineq_unit (F : ℝ → ℂ) (S : Finset ℤ)
    (hF_sq : IntervalIntegrable (fun θ ↦ ‖F θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hF_coeff : ∀ n ∈ S, IntervalIntegrable
      (fun θ ↦ F θ * Complex.exp (-2 * Real.pi * Complex.I * n * θ)) MeasureTheory.volume 0 1) :
    ∑ n ∈ S, ‖fourierCoeffUnit F n‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..1, ‖F θ‖ ^ 2 := by
  let c : ℤ → ℂ := fun n ↦ fourierCoeffUnit F n
  let P : ℝ → ℂ := fun θ ↦ ∑ n ∈ S, c n * Complex.exp (2 * Real.pi * Complex.I * n * θ)
  have hP_cont : Continuous P := by
    dsimp only [P]
    fun_prop
  have hdiff_nn : 0 ≤ ∫ θ in (0 : ℝ)..1, ‖F θ - P θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun θ _ ↦ sq_nonneg _
  have hre_term : ∀ n ∈ S,
      ∫ θ in (0 : ℝ)..1, (F θ * star (c n * Complex.exp (2 * Real.pi * Complex.I * n * θ))).re =
        ‖c n‖ ^ 2 := by
    intro n hn
    have heq : ∀ θ : ℝ,
        F θ * star (c n * Complex.exp (2 * Real.pi * Complex.I * n * θ)) =
          star (c n) * (F θ * Complex.exp (-2 * Real.pi * Complex.I * n * θ)) := by
      intro θ
      have hconj : star (Complex.exp (2 * Real.pi * Complex.I * n * θ)) =
          Complex.exp (-2 * Real.pi * Complex.I * n * θ) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
        ring
      rw [star_mul', hconj]
      ring
    simp_rw [heq]
    have hre_int : ∫ θ in (0 : ℝ)..1,
          (star (c n) * (F θ * Complex.exp (-2 * Real.pi * Complex.I * n * θ))).re =
        (∫ θ in (0 : ℝ)..1,
          star (c n) * (F θ * Complex.exp (-2 * Real.pi * Complex.I * n * θ))).re := by
      rw [← Complex.reCLM_apply]
      exact Complex.reCLM.intervalIntegral_comp_comm ((hF_coeff n hn).const_mul (star (c n)))
    rw [hre_int, intervalIntegral.integral_const_mul]
    change (star (c n) * c n).re = ‖c n‖ ^ 2
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hcross_int :
      ∫ θ in (0 : ℝ)..1, 2 * (F θ * star (P θ)).re = 2 * ∑ n ∈ S, ‖c n‖ ^ 2 := by
    have hfun : ∀ θ : ℝ, 2 * (F θ * star (P θ)).re =
        2 * ∑ n ∈ S, (F θ * star (c n * Complex.exp (2 * Real.pi * Complex.I * n * θ))).re := by
      intro θ
      dsimp only [P]
      rw [star_sum, Finset.mul_sum, Complex.re_sum]
    simp_rw [hfun, intervalIntegral.integral_const_mul]
    congr 1
    rw [integral_finset_sum_01 S _ fun n hn ↦ ?_]
    · exact Finset.sum_congr rfl hre_term
    · have h1 : ∀ θ : ℝ,
          (F θ * star (c n * Complex.exp (2 * Real.pi * Complex.I * n * θ))).re =
            Complex.reCLM
              (star (c n) * (F θ * Complex.exp (-2 * Real.pi * Complex.I * n * θ))) := by
        intro θ
        have hconj : star (Complex.exp (2 * Real.pi * Complex.I * n * θ)) =
            Complex.exp (-2 * Real.pi * Complex.I * n * θ) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1
          simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
          ring
        rw [star_mul', hconj]
        simp only [Complex.reCLM_apply]
        congr 1
        ring
      simp_rw [h1]
      exact intervalIntegrable_re ((hF_coeff n hn).const_mul _)
  have hP_sq_int : ∫ θ in (0 : ℝ)..1, ‖P θ‖ ^ 2 = ∑ n ∈ S, ‖c n‖ ^ 2 := by
    have hnorm : ∀ θ : ℝ, (‖P θ‖ ^ 2 : ℂ) = P θ * star (P θ) := by
      intro θ
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hcast : ((∫ θ in (0 : ℝ)..1, ‖P θ‖ ^ 2 : ℝ) : ℂ) =
        ∫ θ in (0 : ℝ)..1, (‖P θ‖ ^ 2 : ℂ) := by
      simp_rw [← Complex.ofReal_pow]
      exact (intervalIntegral.integral_ofReal).symm
    have hC : ∫ θ in (0 : ℝ)..1, (‖P θ‖ ^ 2 : ℂ) = ∑ n ∈ S, (‖c n‖ ^ 2 : ℂ) := by
      simp_rw [hnorm]
      have hexp : ∀ θ : ℝ, P θ * star (P θ) =
          ∑ n ∈ S, ∑ m ∈ S,
            c n * star (c m) * Complex.exp (2 * Real.pi * Complex.I * (n - m : ℤ) * θ) := by
        intro θ
        dsimp only [P]
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hconj : star (Complex.exp (2 * Real.pi * Complex.I * m * θ)) =
            Complex.exp (-2 * Real.pi * Complex.I * m * θ) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1
          simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
          ring
        rw [star_mul', hconj]
        calc c n * Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑θ) *
              (star (c m) * Complex.exp (-2 * ↑Real.pi * Complex.I * ↑m * ↑θ))
            = c n * star (c m) * (Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑θ) *
                Complex.exp (-2 * ↑Real.pi * Complex.I * ↑m * ↑θ)) := by ring
          _ = c n * star (c m) *
                Complex.exp (2 * ↑Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * ↑θ) := by
              rw [← Complex.exp_add]
              congr 2
              push_cast
              ring
      simp_rw [hexp]
      rw [integral_finset_sum_01 S _ fun n _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [integral_finset_sum_01 S _ fun m _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _]
      have hterm : ∀ m ∈ S,
            ∫ θ in (0 : ℝ)..1,
              c n * star (c m) * Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * θ) =
            if m = n then (‖c n‖ ^ 2 : ℂ) else 0 := by
          intro m _
          rw [intervalIntegral.integral_const_mul, integral_exp_unit (n - m)]
          by_cases hmn : m = n
          · subst hmn
            simp only [sub_self, ↓reduceIte, mul_one]
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          · have hne : n - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmn)
            simp [hmn, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [hn, ↓reduceIte]
    have hre := congrArg Complex.re hC
    rw [← hcast, Complex.ofReal_re, Complex.re_sum] at hre
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using hre
  have hexpand : ∀ θ : ℝ,
      ‖F θ - P θ‖ ^ 2 = ‖F θ‖ ^ 2 - 2 * (F θ * star (P θ)).re + ‖P θ‖ ^ 2 := by
    intro θ
    have h1 : (‖F θ - P θ‖ ^ 2 : ℂ) = (F θ - P θ) * star (F θ - P θ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have h2 : (F θ - P θ) * star (F θ - P θ) =
        (‖F θ‖ ^ 2 : ℂ) - (F θ * star (P θ) + star (F θ * star (P θ))) + (‖P θ‖ ^ 2 : ℂ) := by
      rw [star_sub, star_mul', star_star]
      have hF : (‖F θ‖ ^ 2 : ℂ) = F θ * star (F θ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hP : (‖P θ‖ ^ 2 : ℂ) = P θ * star (P θ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hF, hP]
      ring
    have h3 : (F θ * star (P θ) + star (F θ * star (P θ))).re = 2 * (F θ * star (P θ)).re := by
      rw [Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    have hre := congrArg Complex.re (h1.trans h2)
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.sub_re, Complex.add_re, h3] using
      hre
  have hP_sq_intble : IntervalIntegrable (fun θ ↦ ‖P θ‖ ^ 2) MeasureTheory.volume 0 1 :=
    (hP_cont.norm.pow 2).intervalIntegrable 0 1
  have hcross_intble : IntervalIntegrable (fun θ ↦ 2 * (F θ * star (P θ)).re)
      MeasureTheory.volume 0 1 := by
    have hfun : ∀ θ : ℝ, 2 * (F θ * star (P θ)).re =
        2 * ∑ n ∈ S, (F θ * star (c n * Complex.exp (2 * Real.pi * Complex.I * n * θ))).re := by
      intro θ
      dsimp only [P]
      rw [star_sum, Finset.mul_sum, Complex.re_sum]
    simp_rw [hfun]
    refine IntervalIntegrable.const_mul ?_ 2
    refine intervalIntegrable_finset_sum_01 S _ fun n hn ↦ ?_
    have h1 : ∀ θ : ℝ,
        (F θ * star (c n * Complex.exp (2 * Real.pi * Complex.I * n * θ))).re =
          (star (c n) * (F θ * Complex.exp (-2 * Real.pi * Complex.I * n * θ))).re := by
      intro θ
      have hconj : star (Complex.exp (2 * Real.pi * Complex.I * n * θ)) =
          Complex.exp (-2 * Real.pi * Complex.I * n * θ) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
        ring
      rw [star_mul', hconj]
      congr 1
      ring
    simp_rw [h1]
    exact intervalIntegrable_re ((hF_coeff n hn).const_mul _)
  simp_rw [hexpand] at hdiff_nn
  rw [intervalIntegral.integral_add (hF_sq.sub hcross_intble) hP_sq_intble,
    intervalIntegral.integral_sub hF_sq hcross_intble, hcross_int, hP_sq_int] at hdiff_nn
  linarith

/-- **Minor-arc $L^2$ Bessel bound** (`eq:cEN2bnd`):
$$\sum_{n \in S} |\mathcal{E}_N^U(n)|^2 \le \int_0^1 |1 - \mathfrak{T}(\theta)|^2
  |\widehat{\mathcal{R}_N^U}(\theta)|^2\, d\theta.$$ -/
theorem minorArc_L2_le (T Rhat : ℝ → ℂ) (S : Finset ℤ)
    (hE_sq : IntervalIntegrable (fun θ ↦ ‖(1 - T θ) * Rhat θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hE_coeff : ∀ n ∈ S, IntervalIntegrable
      (fun θ ↦ (1 - T θ) * Rhat θ * Complex.exp (-2 * Real.pi * Complex.I * n * θ))
      MeasureTheory.volume 0 1) :
    ∑ n ∈ S, ‖minorArcTerm T Rhat n‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..1, ‖1 - T θ‖ ^ 2 * ‖Rhat θ‖ ^ 2 := by
  have h := bessel_ineq_unit (fun θ ↦ (1 - T θ) * Rhat θ) S hE_sq hE_coeff
  refine h.trans_eq ?_
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [norm_mul, mul_pow]

/-- Fourier transform of the hat function $\hat{\mathfrak{t}}(y) = (\sin(\pi y)/(\pi y))^2$
(with $\hat{\mathfrak{t}}(0) = 1$). -/
@[expose] noncomputable def hatFuncFT (y : ℝ) : ℝ :=
  if y = 0 then 1 else (Real.sin (Real.pi * y) / (Real.pi * y)) ^ 2

theorem hatFuncFT_nonneg (y : ℝ) : 0 ≤ hatFuncFT y := by
  dsimp only [hatFuncFT]
  split_ifs
  · exact zero_le_one
  · exact sq_nonneg _

theorem hatFuncFT_neg (y : ℝ) : hatFuncFT (-y) = hatFuncFT y := by
  dsimp only [hatFuncFT]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (neg_eq_zero.mp h1) h2
  · exact absurd (neg_eq_zero.mpr h2) h1
  · rw [mul_neg, Real.sin_neg, neg_div_neg_eq]

/-- Upper bound $\hat{\mathfrak{t}}(y) \le 1$ for all $y \in \mathbb{R}$. -/
theorem hatFuncFT_le_one (y : ℝ) : hatFuncFT y ≤ 1 := by
  dsimp only [hatFuncFT]
  split_ifs with hy
  · exact le_rfl
  · have hpiy : Real.pi * y ≠ 0 := mul_ne_zero Real.pi_ne_zero hy
    have hsin : |Real.sin (Real.pi * y)| ≤ |Real.pi * y| := Real.abs_sin_le_abs
    have hdiv : |Real.sin (Real.pi * y) / (Real.pi * y)| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr hpiy)]
      exact hsin
    have hsq : (Real.sin (Real.pi * y) / (Real.pi * y)) ^ 2 ≤ 1 ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (Real.pi * y) / (Real.pi * y))]) hdiv
    linarith

/-- Quadratic decay $\hat{\mathfrak{t}}(y) \le (\pi y)^{-2}$ for $y \neq 0$. -/
theorem hatFuncFT_decay {y : ℝ} (hy : y ≠ 0) :
    hatFuncFT y ≤ 1 / (Real.pi * y) ^ 2 := by
  dsimp only [hatFuncFT]
  simp only [hy, ↓reduceIte, div_pow]
  exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg _)

private lemma hatFunc_integral_one :
    ∫ x in (-1 : ℝ)..1, hatFunc x = 1 := by
  have hsplit : ∫ x in (-1 : ℝ)..1, hatFunc x =
      (∫ x in (-1 : ℝ)..0, hatFunc x) + (∫ x in (0 : ℝ)..1, hatFunc x) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm <;>
    · refine Continuous.intervalIntegrable ?_ _ _
      rw [show hatFunc = fun x ↦ max 0 (min (1 + x) (1 - x)) from rfl]
      fun_prop
  rw [hsplit]
  have hleft : ∫ x in (-1 : ℝ)..0, hatFunc x = ∫ x in (-1 : ℝ)..0, (1 + x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
    rw [hatFunc, min_eq_left (by linarith [hx.2])]
    exact max_eq_right (by linarith [hx.1])
  have hright : ∫ x in (0 : ℝ)..1, hatFunc x = ∫ x in (0 : ℝ)..1, (1 - x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [hatFunc, min_eq_right (by linarith [hx.1])]
    exact max_eq_right (by linarith [hx.2])
  rw [hleft, hright]
  have hl : ∫ x in (-1 : ℝ)..0, (1 + x) = 1 / 2 := by
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t + t * t / 2) (1 + x) x := fun x ↦ by
      have h := (hasDerivAt_id x).add (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2)
      convert h using 1
      · ext t; simp
      · simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      ((continuous_const.add continuous_id).intervalIntegrable (-1) 0)]
    norm_num
  have hr : ∫ x in (0 : ℝ)..1, (1 - x) = 1 / 2 := by
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t - t * t / 2) (1 - x) x := fun x ↦ by
      have h := (hasDerivAt_id x).sub (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2)
      convert h using 1
      · ext t; simp
      · simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
    norm_num
  rw [hl, hr]
  norm_num

theorem hatFunc_fourierTransform_all (y : ℝ) :
    ∫ x in (-1 : ℝ)..1, (hatFunc x : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * x * y) =
      ((hatFuncFT y : ℝ) : ℂ) := by
  by_cases hy : y = 0
  · subst hy
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hatFuncFT, ↓reduceIte,
      Complex.ofReal_one]
    have hc := intervalIntegral.integral_ofReal
      (a := (-1 : ℝ)) (b := 1) (μ := MeasureTheory.volume) (f := hatFunc)
    simpa [hatFunc_integral_one] using hc
  · rw [hatFunc_fourierTransform hy]
    simp [hatFuncFT, hy]

theorem hatFunc_fourierTransform_pos_all (y : ℝ) :
    ∫ x in (-1 : ℝ)..1, (hatFunc x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * x * y) =
      ((hatFuncFT y : ℝ) : ℂ) := by
  have h := hatFunc_fourierTransform_all (-y)
  rw [hatFuncFT_neg] at h
  convert h using 3 with x
  push_cast
  ring_nf

/-- Rescaled hat-function Fourier integral on $[-K_0/N, K_0/N]$:
$$\int_{-K_0/N}^{K_0/N} \mathfrak{t}\!\left(\frac{N}{K_0}\beta\right) e^{2\pi i \beta m}\, d\beta
  = \frac{K_0}{N} \hat{\mathfrak{t}}\!\left(\frac{K_0}{N} m\right).$$ -/
theorem hatFunc_rescaled_fourierTransform {N K₀ : ℝ} (hN : 0 < N) (hK₀ : 0 < K₀) (m : ℝ) :
    ∫ β in (-K₀ / N)..(K₀ / N), (hatFunc (N / K₀ * β) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * β * m) =
      ((K₀ / N * hatFuncFT (K₀ / N * m) : ℝ) : ℂ) := by
  have hscale : N / K₀ ≠ 0 := div_ne_zero hN.ne' hK₀.ne'
  have hinv : (N / K₀)⁻¹ = K₀ / N := by field_simp
  have hch := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ ↦ (hatFunc x : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * ((K₀ / N * m : ℝ) : ℂ)))
    (a := -K₀ / N) (b := K₀ / N) hscale
  have ha : N / K₀ * (-K₀ / N) = -1 := by field_simp
  have hb : N / K₀ * (K₀ / N) = 1 := by field_simp
  rw [ha, hb, hinv] at hch
  have hN_c : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have hK₀_c : (K₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK₀.ne'
  have hfn : (fun β : ℝ ↦ (hatFunc (N / K₀ * β) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * β * m)) =
      (fun β : ℝ ↦ (hatFunc (N / K₀ * β) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((N / K₀ * β : ℝ) : ℂ) *
          ((K₀ / N * m : ℝ) : ℂ))) := by
    ext β
    congr 2
    push_cast
    field_simp [hN_c, hK₀_c]
  rw [hfn]
  erw [hch]
  rw [hatFunc_fourierTransform_pos_all]
  simp only [Complex.real_smul, Complex.ofReal_mul]

/-- **Section 6 Major Arc Decomposition** (`eq:fMdecomp`):
Decomposes the major-arc sum
$$\mathfrak{M}(n) = \sum_{1 \le q < Q_0} \sum_{(r, q) = 1} \sum_{\gamma \in \mathfrak{F}}
  e_q(r \cdot \mathrm{phase}(q, \mathrm{coset}_q(\gamma)))
  \int_{-K_0/N}^{K_0/N} \mathfrak{t}\!\left(\frac{N}{K_0}\beta\right)
  e(\beta \cdot \mathrm{val}(\gamma))\, d\beta$$
into $\mathfrak{S}_{Q_0}(n) \cdot \mathfrak{W}(n) + \mathrm{err}$ with
$\|\mathrm{err}\| \le Q_0^4 \cdot \frac{K_0}{N} E_{\mathrm{coset}}$ whenever each coset
$\gamma_0 \in G_0(q)$ (with $|G_0(q)| \le q^2$ and index $\mathrm{idx}(q) \ge 1$) satisfies
the spectral-counting bound
$\|\sum_{\gamma \in \mathfrak{F} \cap \gamma_0} \hat{\mathfrak{t}} -
\frac{1}{\mathrm{idx}(q)} \sum_{\gamma \in \mathfrak{F}} \hat{\mathfrak{t}}\| \le
E_{\mathrm{coset}}$. -/
theorem majorArc_decomp {G : Type*} (F : Finset G)
    (Q₀ : ℕ) (_hQ₀ : 1 ≤ Q₀)
    (G₀ : ℕ → Type*) [∀ q, Fintype (G₀ q)] [∀ q, DecidableEq (G₀ q)]
    (coset : ∀ q, G → G₀ q) (phase : ∀ q, G₀ q → ℤ) (idx : ℕ → ℕ)
    (hG₀_card : ∀ q, 1 ≤ q → q < Q₀ → Fintype.card (G₀ q) ≤ q ^ 2)
    (val : G → ℝ) (N K₀ : ℝ) (hN : 0 < N) (hK₀ : 0 < K₀)
    (E_coset : ℝ) (hE_nn : 0 ≤ E_coset)
    (hspec : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q,
      ‖∑ γ ∈ F.filter (fun γ ↦ coset q γ = γ₀),
          ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ) -
        (1 / (idx q : ℂ)) * ∑ γ ∈ F, ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ)‖ ≤ E_coset) :
    let eMod : ℕ → ℤ → ℂ := fun q a ↦
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ))
    let fM : ℂ := ∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∑ γ ∈ F, eMod q ((r : ℤ) * phase q (coset q γ)) *
        ∫ β in (-K₀ / N)..(K₀ / N), (hatFunc (N / K₀ * β) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * β * val γ)
    let fS : ℂ := ∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∑ γ₀ : G₀ q, eMod q ((r : ℤ) * phase q γ₀) / (idx q : ℂ)
    let fW : ℂ := ((K₀ / N : ℝ) : ℂ) * ∑ γ ∈ F, ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ)
    ‖fM - fS * fW‖ ≤ (Q₀ : ℝ) ^ 4 * (K₀ / N * E_coset) := by
  intro eMod fM fS fW
  have hKN_nn : 0 ≤ K₀ / N := (div_pos hK₀ hN).le
  have h_eval : fM = ((K₀ / N : ℝ) : ℂ) *
      ∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∑ γ₀ : G₀ q, eMod q ((r : ℤ) * phase q γ₀) *
        ∑ γ ∈ F.filter (fun γ ↦ coset q γ = γ₀),
          ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ) := by
    simp only [fM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpart : ∑ γ ∈ F, eMod q ((r : ℤ) * phase q (coset q γ)) *
          ∫ β in (-K₀ / N)..(K₀ / N), (hatFunc (N / K₀ * β) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * β * val γ) =
        ∑ γ₀ : G₀ q, ∑ γ ∈ F.filter (fun γ ↦ coset q γ = γ₀),
          eMod q ((r : ℤ) * phase q (coset q γ)) *
            ((K₀ / N * hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (G₀ q)))
        (g := coset q) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun γ₀ _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [hatFunc_rescaled_fourierTransform hN hK₀]
    rw [hpart]
    refine Finset.sum_congr rfl fun γ₀ _ ↦ Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [(Finset.mem_filter.mp hγ).2]
    push_cast
    ring
  have h_fSfW : fS * fW = ((K₀ / N : ℝ) : ℂ) *
      ∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∑ γ₀ : G₀ q, eMod q ((r : ℤ) * phase q γ₀) *
        ((1 / (idx q : ℂ)) * ∑ γ ∈ F, ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ)) := by
    have hcomm : fS * fW =
        ((K₀ / N : ℝ) : ℂ) * (fS * ∑ γ ∈ F, ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ)) := by
      simp only [fW]; ring
    rw [hcomm]
    congr 1
    simp only [fS, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun γ₀ _ ↦ ?_
    ring
  rw [h_eval, h_fSfW, ← mul_sub, norm_mul]
  have h_eMod_norm : ∀ q a, ‖eMod q a‖ ≤ 1 := by
    intro q a
    dsimp only [eMod]
    have harg : (2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ)) =
        ((2 * Real.pi * (a : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have h_sum_err :
      ‖∑ q ∈ Finset.Ico 1 Q₀,
          ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∑ γ₀ : G₀ q, eMod q ((r : ℤ) * phase q γ₀) *
            (∑ γ ∈ F.filter (fun γ ↦ coset q γ = γ₀),
                ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ) -
              (1 / (idx q : ℂ)) *
                ∑ γ ∈ F, ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ))‖ ≤
        (Q₀ : ℝ) ^ 4 * E_coset := by
    refine (norm_sum_le _ _).trans ?_
    have hq_le : ∀ q ∈ Finset.Ico 1 Q₀,
        ‖∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∑ γ₀ : G₀ q, eMod q ((r : ℤ) * phase q γ₀) *
            (∑ γ ∈ F.filter (fun γ ↦ coset q γ = γ₀),
                ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ) -
              (1 / (idx q : ℂ)) *
                ∑ γ ∈ F, ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ))‖ ≤
          (Q₀ : ℝ) ^ 3 * E_coset := by
      intro q hq
      rw [Finset.mem_Ico] at hq
      refine (norm_sum_le _ _).trans ?_
      have hr_le : ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ‖∑ γ₀ : G₀ q, eMod q ((r : ℤ) * phase q γ₀) *
            (∑ γ ∈ F.filter (fun γ ↦ coset q γ = γ₀),
                ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ) -
              (1 / (idx q : ℂ)) *
                ∑ γ ∈ F, ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ))‖ ≤
            (q : ℝ) ^ 2 * E_coset := by
        intro r _
        refine (norm_sum_le _ _).trans ?_
        have hγ₀_le : ∀ γ₀ : G₀ q,
            ‖eMod q ((r : ℤ) * phase q γ₀) *
              (∑ γ ∈ F.filter (fun γ ↦ coset q γ = γ₀),
                  ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ) -
                (1 / (idx q : ℂ)) *
                  ∑ γ ∈ F, ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ))‖ ≤ E_coset := by
          intro γ₀
          rw [norm_mul]
          exact (mul_le_mul (h_eMod_norm _ _) (hspec q hq.1 hq.2 γ₀) (norm_nonneg _)
            zero_le_one).trans (by rw [one_mul])
        refine (Finset.sum_le_sum fun γ₀ _ ↦ hγ₀_le γ₀).trans ?_
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast hG₀_card q hq.1 hq.2) hE_nn
      refine (Finset.sum_le_sum hr_le).trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hcard_r : ((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card ≤ q :=
        (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
      have hq_real : (q : ℝ) ≤ Q₀ := by exact_mod_cast hq.2.le
      calc (((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card : ℝ) *
            ((q : ℝ) ^ 2 * E_coset)
        _ ≤ (q : ℝ) * ((q : ℝ) ^ 2 * E_coset) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_r)
            (mul_nonneg (sq_nonneg _) hE_nn)
        _ = (q : ℝ) ^ 3 * E_coset := by ring
        _ ≤ (Q₀ : ℝ) ^ 3 * E_coset := by
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hq_real 3) hE_nn
    refine (Finset.sum_le_sum hq_le).trans ?_
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard_q : (Q₀ - 1 : ℝ) ≤ Q₀ := by
      have : Q₀ - 1 ≤ Q₀ := Nat.sub_le Q₀ 1
      exact_mod_cast this
    calc ((Q₀ - 1 : ℕ) : ℝ) * ((Q₀ : ℝ) ^ 3 * E_coset)
      _ ≤ (Q₀ : ℝ) * ((Q₀ : ℝ) ^ 3 * E_coset) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le Q₀ 1)
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) hE_nn)
      _ = (Q₀ : ℝ) ^ 4 * E_coset := by ring
  have hnorm_KN : ‖((K₀ / N : ℝ) : ℂ)‖ = K₀ / N := by
    rw [Complex.norm_real, Real.norm_of_nonneg hKN_nn]
  rw [hnorm_KN]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  calc (K₀ / N) * ‖∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∑ γ₀ : G₀ q, eMod q ((r : ℤ) * phase q γ₀) *
          (∑ γ ∈ F.filter (fun γ ↦ coset q γ = γ₀),
              ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ) -
            (1 / (idx q : ℂ)) *
              ∑ γ ∈ F, ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ))‖
    _ ≤ (K₀ / N) * ((Q₀ : ℝ) ^ 4 * E_coset) := by
      exact mul_le_mul_of_nonneg_left h_sum_err hKN_nn
    _ = (Q₀ : ℝ) ^ 4 * (K₀ / N * E_coset) := by ring

/-! ### Section 6.1: Ramanujan Sums, Truncated Singular Series, and Archimedean Lower Bound -/

/-- The Ramanujan sum $c_q(m) = \sum_{r \pmod q, \gcd(r,q)=1} e_q(rm)$. -/
@[expose] noncomputable def ramanujanSum (q : ℕ) (m : ℤ) : ℂ :=
  ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
    Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * m : ℤ) : ℝ) / (q : ℝ))

theorem ramanujanSum_one (m : ℤ) : ramanujanSum 1 m = 1 := by
  simp [ramanujanSum]

theorem ramanujanSum_norm_le (q : ℕ) (m : ℤ) :
    ‖ramanujanSum q m‖ ≤ (Nat.totient q : ℝ) := by
  rw [ramanujanSum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ‖Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * m : ℤ) : ℝ) / (q : ℝ))‖ ≤ 1 := by
    intro r _
    rw [show 2 * Real.pi * Complex.I * (((r : ℤ) * m : ℤ) : ℝ) / (q : ℝ) =
        ((2 * Real.pi * (((r : ℤ) * m : ℤ) : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.norm_exp_ofReal_mul_I]
  refine (Finset.sum_le_sum hterm).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [show ((Finset.range q).filter (fun r ↦ Nat.Coprime r q)) =
      ((Finset.range q).filter (fun r ↦ Nat.Coprime q r)) by
    ext r; simp [Nat.coprime_comm]]
  rw [← Nat.totient_eq_card_coprime]

theorem ramanujanSum_isReal (q : ℕ) (m : ℤ) : (ramanujanSum q m).im = 0 := by
  by_cases hq0 : q = 0
  · subst hq0; simp [ramanujanSum]
  by_cases hq1 : q = 1
  · subst hq1; simp [ramanujanSum]
  have hconj : starRingEnd ℂ (ramanujanSum q m) = ramanujanSum q m := by
    rw [ramanujanSum, map_sum]
    refine Finset.sum_bij (fun r _ ↦ q - r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      have hr0 : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | hpos
        · simp [hq1] at hr
        · exact hpos
      refine ⟨Nat.sub_lt (Nat.pos_of_ne_zero hq0) hr0, ?_⟩
      refine Nat.coprime_of_dvd fun k hk h1 h2 ↦ ?_
      have hkr : k ∣ r := by
        rw [← Nat.sub_sub_self hr.1.le]
        exact Nat.dvd_sub h2 h1
      have hkd : k ∣ Nat.gcd r q := Nat.dvd_gcd hkr h2
      rw [hr.2.gcd_eq_one] at hkd
      exact hk.not_dvd_one hkd
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      have hr0 : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | hpos
        · simp [hq1] at hr
        · exact hpos
      refine ⟨q - r, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.sub_lt (Nat.pos_of_ne_zero hq0) hr0, ?_⟩
      refine Nat.coprime_of_dvd fun k hk h1 h2 ↦ ?_
      have hkr : k ∣ r := by
        rw [← Nat.sub_sub_self hr.1.le]
        exact Nat.dvd_sub h2 h1
      have hkd : k ∣ Nat.gcd r q := Nat.dvd_gcd hkr h2
      rw [hr.2.gcd_eq_one] at hkd
      exact hk.not_dvd_one hkd
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      rw [← Complex.exp_conj]
      have harg : (starRingEnd ℂ)
          (2 * Real.pi * Complex.I * (((r : ℤ) * m : ℤ) : ℝ) / (q : ℝ)) =
          2 * Real.pi * Complex.I * ((((q - r : ℕ) : ℤ) * m : ℤ) : ℝ) / (q : ℝ) -
            (2 * Real.pi * Complex.I * (m : ℤ)) := by
        have hqr : ((q - r : ℕ) : ℂ) = (q : ℂ) - (r : ℂ) := by
          rw [Nat.cast_sub hr.1.le]
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        rw [hqr]
        have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
        field_simp
        ring
      rw [harg, Complex.exp_sub]
      have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℤ)) = 1 := by
        rw [show (2 * Real.pi * Complex.I * (m : ℤ) : ℂ) = (m : ℤ) * (2 * Real.pi * Complex.I) by
          ring]
        exact Complex.exp_int_mul_two_pi_mul_I m
      rw [hexp1, div_one]
  exact Complex.conj_eq_iff_im.mp hconj

/-- The truncated singular series $\mathfrak{S}_{Q_0}(n)$ in Section 6.1. -/
@[expose] noncomputable def singularSeriesTrunc (Q₀ : ℕ) (G₀ : ℕ → Type*)
    [∀ q, Fintype (G₀ q)] (phase : ∀ q, G₀ q → ℤ) (idx : ℕ → ℕ) : ℂ :=
  ∑ q ∈ Finset.Ico 1 Q₀, (1 / (idx q : ℂ)) * ∑ γ₀ : G₀ q, ramanujanSum q (phase q γ₀)

theorem majorArc_modular_eq_singularSeries (Q₀ : ℕ) (G₀ : ℕ → Type*)
    [∀ q, Fintype (G₀ q)] (phase : ∀ q, G₀ q → ℤ) (idx : ℕ → ℕ) :
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∑ γ₀ : G₀ q,
        Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * phase q γ₀ : ℤ) : ℝ) / (q : ℝ)) /
          (idx q : ℂ)) =
      singularSeriesTrunc Q₀ G₀ phase idx := by
  rw [singularSeriesTrunc]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ₀ _ ↦ ?_
  rw [ramanujanSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

theorem hatFuncFT_gt_two_fifths {y : ℝ} (hy : |y| < 1 / 2) :
    (2 / 5 : ℝ) < hatFuncFT y := by
  by_cases hy0 : y = 0
  · subst hy0; simp [hatFuncFT]; norm_num
  have hsym : ∀ z : ℝ, 0 < z → z < 1 / 2 → (2 / 5 : ℝ) < hatFuncFT z := by
    intro z hz0 hz1
    have hθ_pos : 0 < Real.pi * z := mul_pos Real.pi_pos hz0
    have hθ_half : Real.pi * z < Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin_ge : (2 / Real.pi) * (Real.pi * z) ≤ Real.sin (Real.pi * z) := by
      by_contra hlt
      push Not at hlt
      let g : ℝ → ℝ := fun x ↦ Real.sin x - (2 / Real.pi) * x
      have hg_deriv : ∀ x : ℝ, HasDerivAt g (Real.cos x - 2 / Real.pi) x := fun x ↦ by
        have h := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).const_mul (2 / Real.pi))
        convert h using 1
        · ext y; simp [g]
        · simp
      have hg0 : g 0 = 0 := by simp [g]
      have hgpi2 : g (Real.pi / 2) = 0 := by
        simp [g, Real.sin_pi_div_two]
      have hgθ : g (Real.pi * z) < 0 := sub_lt_zero.mpr hlt
      have hg_cont : Continuous g := by fun_prop
      have hg_diff : Differentiable ℝ g := fun x ↦ (hg_deriv x).differentiableAt
      obtain ⟨c₁, hc₁, hslope₁⟩ := exists_deriv_eq_slope g hθ_pos
        hg_cont.continuousOn hg_diff.differentiableOn
      obtain ⟨c₂, hc₂, hslope₂⟩ := exists_deriv_eq_slope g hθ_half
        hg_cont.continuousOn hg_diff.differentiableOn
      rw [(hg_deriv c₁).deriv] at hslope₁
      rw [(hg_deriv c₂).deriv] at hslope₂
      have hc₁_lt : Real.cos c₁ < 2 / Real.pi := by
        have : (g (Real.pi * z) - g 0) / (Real.pi * z - 0) < 0 := by
          rw [hg0, sub_zero, sub_zero]
          exact div_neg_of_neg_of_pos hgθ hθ_pos
        linarith
      have hc₂_gt : 2 / Real.pi < Real.cos c₂ := by
        have : 0 < (g (Real.pi / 2) - g (Real.pi * z)) / (Real.pi / 2 - Real.pi * z) := by
          rw [hgpi2, zero_sub]
          exact div_pos (neg_pos.mpr hgθ) (sub_pos.mpr hθ_half)
        linarith
      have hcos_le : Real.cos c₂ ≤ Real.cos c₁ :=
        Real.cos_le_cos_of_nonneg_of_le_pi hc₁.1.le (by linarith [hc₂.2, Real.pi_pos])
          (by linarith [hc₁.2, hc₂.1])
      linarith
    have hdiv : 2 / Real.pi ≤ Real.sin (Real.pi * z) / (Real.pi * z) := by
      rw [le_div_iff₀ hθ_pos]
      exact hsin_ge
    have hsq : (2 / Real.pi) ^ 2 ≤ (Real.sin (Real.pi * z) / (Real.pi * z)) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) hdiv 2
    have hpi_sq : Real.pi ^ 2 < 10 := by
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith [Real.pi_pos]
    have h25 : (2 / 5 : ℝ) < (2 / Real.pi) ^ 2 := by
      rw [div_pow, lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
      nlinarith
    simp only [hatFuncFT, hz0.ne', ↓reduceIte]
    exact h25.trans_le hsq
  rcases lt_or_gt_of_ne hy0 with hneg | hpos
  · rw [← hatFuncFT_neg]
    exact hsym (-y) (neg_pos.mpr hneg) (by rw [abs_of_neg hneg] at hy; exact hy)
  · exact hsym y hpos (by rw [abs_of_pos hpos] at hy; exact hy)

/-- The archimedean component $\mathfrak{W}(n)$ in Section 6.1. -/
@[expose] noncomputable def archimedeanWeight {G : Type*} (F : Finset G) (val : G → ℝ)
    (N K₀ : ℝ) : ℝ :=
  (K₀ / N) * ∑ γ ∈ F, hatFuncFT (K₀ / N * val γ)

theorem archimedeanWeight_nonneg {G : Type*} (F : Finset G) (val : G → ℝ)
    {N K₀ : ℝ} (hN : 0 < N) (hK₀ : 0 < K₀) :
    0 ≤ archimedeanWeight F val N K₀ := by
  refine mul_nonneg (div_pos hK₀ hN).le ?_
  exact Finset.sum_nonneg fun γ _ ↦ hatFuncFT_nonneg _

theorem archimedeanWeight_ge {G : Type*} (F : Finset G) (val : G → ℝ)
    {N K₀ : ℝ} (hN : 0 < N) (hK₀ : 0 < K₀) :
    (2 / 5 : ℝ) * (K₀ / N) *
        ((F.filter (fun γ ↦ |val γ| < N / (2 * K₀))).card : ℝ) ≤
      archimedeanWeight F val N K₀ := by
  rw [archimedeanWeight]
  have hKN : 0 ≤ K₀ / N := (div_pos hK₀ hN).le
  have hsum : (2 / 5 : ℝ) * ((F.filter (fun γ ↦ |val γ| < N / (2 * K₀))).card : ℝ) ≤
      ∑ γ ∈ F, hatFuncFT (K₀ / N * val γ) := by
    have hsub : ∑ γ ∈ F.filter (fun γ ↦ |val γ| < N / (2 * K₀)), (2 / 5 : ℝ) ≤
        ∑ γ ∈ F.filter (fun γ ↦ |val γ| < N / (2 * K₀)), hatFuncFT (K₀ / N * val γ) := by
      refine Finset.sum_le_sum fun γ hγ ↦ ?_
      rw [Finset.mem_filter] at hγ
      have harg : |K₀ / N * val γ| < 1 / 2 := by
        rw [abs_mul, abs_of_nonneg hKN]
        calc (K₀ / N) * |val γ| < (K₀ / N) * (N / (2 * K₀)) :=
              mul_lt_mul_of_pos_left hγ.2 (div_pos hK₀ hN)
          _ = 1 / 2 := by field_simp [hN.ne', hK₀.ne']
      exact (hatFuncFT_gt_two_fifths harg).le
    have hle_full : ∑ γ ∈ F.filter (fun γ ↦ |val γ| < N / (2 * K₀)),
          hatFuncFT (K₀ / N * val γ) ≤
        ∑ γ ∈ F, hatFuncFT (K₀ / N * val γ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun γ _ _ ↦ hatFuncFT_nonneg _)
    calc (2 / 5 : ℝ) * ((F.filter (fun γ ↦ |val γ| < N / (2 * K₀))).card : ℝ)
      _ = ∑ γ ∈ F.filter (fun γ ↦ |val γ| < N / (2 * K₀)), (2 / 5 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ γ ∈ F.filter (fun γ ↦ |val γ| < N / (2 * K₀)), hatFuncFT (K₀ / N * val γ) := hsub
      _ ≤ ∑ γ ∈ F, hatFuncFT (K₀ / N * val γ) := hle_full
  calc (2 / 5 : ℝ) * (K₀ / N) *
        ((F.filter (fun γ ↦ |val γ| < N / (2 * K₀))).card : ℝ)
    _ = (K₀ / N) * ((2 / 5 : ℝ) *
        ((F.filter (fun γ ↦ |val γ| < N / (2 * K₀))).card : ℝ)) := by ring
    _ ≤ (K₀ / N) * ∑ γ ∈ F, hatFuncFT (K₀ / N * val γ) :=
      mul_le_mul_of_nonneg_left hsum hKN

/-- Combined Section 6.1 major-arc approximation. -/
theorem majorArc_singularSeries_approx {G : Type*} (F : Finset G)
    (Q₀ : ℕ) (hQ₀ : 1 ≤ Q₀)
    (G₀ : ℕ → Type*) [∀ q, Fintype (G₀ q)] [∀ q, DecidableEq (G₀ q)]
    (coset : ∀ q, G → G₀ q) (phase : ∀ q, G₀ q → ℤ) (idx : ℕ → ℕ)
    (hG₀_card : ∀ q, 1 ≤ q → q < Q₀ → Fintype.card (G₀ q) ≤ q ^ 2)
    (val : G → ℝ) (N K₀ : ℝ) (hN : 0 < N) (hK₀ : 0 < K₀)
    (E_coset : ℝ) (hE_nn : 0 ≤ E_coset)
    (hspec : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q,
      ‖∑ γ ∈ F.filter (fun γ ↦ coset q γ = γ₀),
          ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ) -
        (1 / (idx q : ℂ)) * ∑ γ ∈ F, ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ)‖ ≤ E_coset) :
    let eMod : ℕ → ℤ → ℂ := fun q a ↦
      Complex.exp (2 * Real.pi * Complex.I * (a : ℝ) / (q : ℝ))
    let fM : ℂ := ∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∑ γ ∈ F, eMod q ((r : ℤ) * phase q (coset q γ)) *
        ∫ β in (-K₀ / N)..(K₀ / N), (hatFunc (N / K₀ * β) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * β * val γ)
    ‖fM - singularSeriesTrunc Q₀ G₀ phase idx * (archimedeanWeight F val N K₀ : ℂ)‖ ≤
      (Q₀ : ℝ) ^ 4 * (K₀ / N * E_coset) := by
  have h := majorArc_decomp F Q₀ hQ₀ G₀ coset phase idx hG₀_card val N K₀ hN hK₀
    E_coset hE_nn hspec
  dsimp only at h ⊢
  rw [← majorArc_modular_eq_singularSeries Q₀ G₀ phase idx]
  have hW : ((archimedeanWeight F val N K₀ : ℝ) : ℂ) =
      ((K₀ / N : ℝ) : ℂ) * ∑ γ ∈ F, ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ) := by
    simp only [archimedeanWeight, Complex.ofReal_mul, Complex.ofReal_sum]
  rw [hW]
  exact h

/-- Multiplicativity of the Ramanujan sum $c_{q_1 q_2}(m) = c_{q_1}(m) c_{q_2}(m)$ for
coprime $q_1, q_2 \ge 1$. -/
theorem ramanujanSum_mul_coprime {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂) (m : ℤ) :
    ramanujanSum (q₁ * q₂) m = ramanujanSum q₁ m * ramanujanSum q₂ m := by
  let S₁ := (Finset.range q₁).filter (fun r ↦ Nat.Coprime r q₁)
  let S₂ := (Finset.range q₂).filter (fun r ↦ Nat.Coprime r q₂)
  let S₁₂ := (Finset.range (q₁ * q₂)).filter (fun r ↦ Nat.Coprime r (q₁ * q₂))
  let f : ℕ × ℕ → ℕ := fun p ↦ (p.1 * q₂ + p.2 * q₁) % (q₁ * q₂)
  have hq₁₂_pos : 0 < q₁ * q₂ := Nat.mul_pos hq₁ hq₂
  have hsub : (S₁ ×ˢ S₂).image f ⊆ S₁₂ := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨r₁, r₂⟩, hmem, rfl⟩
    rcases Finset.mem_product.mp hmem with ⟨hr₁, hr₂⟩
    have hc₁ : Nat.Coprime r₁ q₁ := (Finset.mem_filter.mp hr₁).2
    have hc₂ : Nat.Coprime r₂ q₂ := (Finset.mem_filter.mp hr₂).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq₁₂_pos), ?_⟩
    refine Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ ?_
    have hp_sum : p ∣ r₁ * q₂ + r₂ * q₁ := by
      rw [← Nat.mod_add_div (r₁ * q₂ + r₂ * q₁) (q₁ * q₂)]
      exact dvd_add hp1 (dvd_mul_of_dvd_left hp2 _)
    rcases hp.dvd_mul.mp hp2 with hpq₁ | hpq₂
    · have hp_dvd : p ∣ r₁ * q₂ := by
        have hsub_dvd : p ∣ (r₁ * q₂ + r₂ * q₁) - r₂ * q₁ :=
          Nat.dvd_sub hp_sum (dvd_mul_of_dvd_right hpq₁ r₂)
        simpa using hsub_dvd
      rcases hp.dvd_mul.mp hp_dvd with hpr₁ | hpq₂'
      · exact hp.not_dvd_one (hc₁.gcd_eq_one ▸ Nat.dvd_gcd hpr₁ hpq₁)
      · exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpq₁ hpq₂')
    · have hp_dvd : p ∣ r₂ * q₁ := by
        have hsub_dvd : p ∣ (r₁ * q₂ + r₂ * q₁) - r₁ * q₂ :=
          Nat.dvd_sub hp_sum (dvd_mul_of_dvd_right hpq₂ r₁)
        simpa using hsub_dvd
      rcases hp.dvd_mul.mp hp_dvd with hpr₂ | hpq₁'
      · exact hp.not_dvd_one (hc₂.gcd_eq_one ▸ Nat.dvd_gcd hpr₂ hpq₂)
      · exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpq₁' hpq₂)
  have hinj : Set.InjOn f (S₁ ×ˢ S₂ : Finset (ℕ × ℕ)) := by
    rintro ⟨r₁, r₂⟩ h1 ⟨s₁, s₂⟩ h2 heq
    rcases Finset.mem_product.mp h1 with ⟨hr₁, hr₂⟩
    rcases Finset.mem_product.mp h2 with ⟨hs₁, hs₂⟩
    have hr₁_lt : r₁ < q₁ := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have hr₂_lt : r₂ < q₂ := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    have hs₁_lt : s₁ < q₁ := Finset.mem_range.mp (Finset.mem_filter.mp hs₁).1
    have hs₂_lt : s₂ < q₂ := Finset.mem_range.mp (Finset.mem_filter.mp hs₂).1
    have hdvd : (q₁ : ℤ) * (q₂ : ℤ) ∣ (r₁ * q₂ + r₂ * q₁ : ℤ) - (s₁ * q₂ + s₂ * q₁ : ℤ) := by
      have hdiv_r : (f (r₁, r₂) : ℤ) + (q₁ : ℤ) * (q₂ : ℤ) *
          (((r₁ * q₂ + r₂ * q₁) / (q₁ * q₂) : ℕ) : ℤ) = (r₁ * q₂ + r₂ * q₁ : ℤ) := by
        exact_mod_cast Nat.mod_add_div (r₁ * q₂ + r₂ * q₁) (q₁ * q₂)
      have hdiv_s : (f (s₁, s₂) : ℤ) + (q₁ : ℤ) * (q₂ : ℤ) *
          (((s₁ * q₂ + s₂ * q₁) / (q₁ * q₂) : ℕ) : ℤ) = (s₁ * q₂ + s₂ * q₁ : ℤ) := by
        exact_mod_cast Nat.mod_add_div (s₁ * q₂ + s₂ * q₁) (q₁ * q₂)
      have hfeqZ : (f (r₁, r₂) : ℤ) = (f (s₁, s₂) : ℤ) := by exact_mod_cast heq
      refine ⟨(((r₁ * q₂ + r₂ * q₁) / (q₁ * q₂) : ℕ) : ℤ) -
          (((s₁ * q₂ + s₂ * q₁) / (q₁ * q₂) : ℕ) : ℤ), ?_⟩
      linarith
    have hdvd1 : (q₁ : ℤ) ∣ ((r₁ : ℤ) - (s₁ : ℤ)) * (q₂ : ℤ) := by
      have h1 : (q₁ : ℤ) ∣ (r₁ * q₂ + r₂ * q₁ : ℤ) - (s₁ * q₂ + s₂ * q₁ : ℤ) :=
        (dvd_mul_right (q₁ : ℤ) (q₂ : ℤ)).trans (by simpa using hdvd)
      have heq1 : (r₁ * q₂ + r₂ * q₁ : ℤ) - (s₁ * q₂ + s₂ * q₁ : ℤ) =
          ((r₁ : ℤ) - (s₁ : ℤ)) * (q₂ : ℤ) + ((r₂ : ℤ) - (s₂ : ℤ)) * (q₁ : ℤ) := by ring
      rw [heq1] at h1
      exact (dvd_add_left (dvd_mul_left (q₁ : ℤ) _)).mp h1
    have hcopZ : IsCoprime (q₁ : ℤ) (q₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have h1_eq : r₁ = s₁ := by
      have hd : (q₁ : ℤ) ∣ (r₁ : ℤ) - (s₁ : ℤ) := hcopZ.dvd_of_dvd_mul_right hdvd1
      rcases hd with ⟨t, ht⟩
      have hlt : |(r₁ : ℤ) - (s₁ : ℤ)| < q₁ := abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
      have ht0 : t = 0 := by
        by_contra hne
        have h1t : 1 ≤ |t| := Int.one_le_abs hne
        have : (q₁ : ℤ) ≤ |(r₁ : ℤ) - (s₁ : ℤ)| := by
          rw [ht, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ q₁)]
          nlinarith
        omega
      rw [ht0] at ht; simp only [mul_zero, sub_eq_zero] at ht; exact_mod_cast ht
    have hdvd2 : (q₂ : ℤ) ∣ ((r₂ : ℤ) - (s₂ : ℤ)) * (q₁ : ℤ) := by
      have h2 : (q₂ : ℤ) ∣ (r₁ * q₂ + r₂ * q₁ : ℤ) - (s₁ * q₂ + s₂ * q₁ : ℤ) :=
        (dvd_mul_left (q₂ : ℤ) (q₁ : ℤ)).trans (by simpa using hdvd)
      have heq2 : (r₁ * q₂ + r₂ * q₁ : ℤ) - (s₁ * q₂ + s₂ * q₁ : ℤ) =
          ((r₁ : ℤ) - (s₁ : ℤ)) * (q₂ : ℤ) + ((r₂ : ℤ) - (s₂ : ℤ)) * (q₁ : ℤ) := by ring
      rw [heq2] at h2
      exact (dvd_add_right (dvd_mul_left (q₂ : ℤ) _)).mp h2
    have h2_eq : r₂ = s₂ := by
      have hd : (q₂ : ℤ) ∣ (r₂ : ℤ) - (s₂ : ℤ) := hcopZ.symm.dvd_of_dvd_mul_right hdvd2
      rcases hd with ⟨t, ht⟩
      have hlt : |(r₂ : ℤ) - (s₂ : ℤ)| < q₂ := abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
      have ht0 : t = 0 := by
        by_contra hne
        have h1t : 1 ≤ |t| := Int.one_le_abs hne
        have : (q₂ : ℤ) ≤ |(r₂ : ℤ) - (s₂ : ℤ)| := by
          rw [ht, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ q₂)]
          nlinarith
        omega
      rw [ht0] at ht; simp only [mul_zero, sub_eq_zero] at ht; exact_mod_cast ht
    exact Prod.ext h1_eq h2_eq
  have hcard1 : S₁.card = q₁.totient := by
    rw [show S₁ = (Finset.range q₁).filter (fun r ↦ Nat.Coprime q₁ r) from by
      ext r; simp [S₁, Nat.coprime_comm], ← Nat.totient_eq_card_coprime]
  have hcard2 : S₂.card = q₂.totient := by
    rw [show S₂ = (Finset.range q₂).filter (fun r ↦ Nat.Coprime q₂ r) from by
      ext r; simp [S₂, Nat.coprime_comm], ← Nat.totient_eq_card_coprime]
  have hcard12 : S₁₂.card = (q₁ * q₂).totient := by
    rw [show S₁₂ = (Finset.range (q₁ * q₂)).filter (fun r ↦ Nat.Coprime (q₁ * q₂) r) from by
      ext r; simp [S₁₂, Nat.coprime_comm], ← Nat.totient_eq_card_coprime]
  have himg_eq : (S₁ ×ˢ S₂).image f = S₁₂ := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, hcard1, hcard2, hcard12,
      Nat.totient_mul hcop]
  rw [ramanujanSum, ramanujanSum, ramanujanSum]
  change ∑ r ∈ S₁₂, _ = (∑ r₁ ∈ S₁, _) * (∑ r₂ ∈ S₂, _)
  rw [← himg_eq, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  have hq₁ne : (q₁ : ℝ) ≠ 0 := by positivity
  have hq₂ne : (q₂ : ℝ) ≠ 0 := by positivity
  have hmod_exp : Complex.exp (2 * Real.pi * Complex.I *
      (((f (r₁, r₂) : ℤ) * m : ℤ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (((r₁ : ℤ) * m : ℤ) : ℝ) / (q₁ : ℝ)) *
      Complex.exp (2 * Real.pi * Complex.I * (((r₂ : ℤ) * m : ℤ) : ℝ) / (q₂ : ℝ)) := by
    let k : ℤ := (((r₁ * q₂ + r₂ * q₁) / (q₁ * q₂) : ℕ) : ℤ)
    have hdiv : (r₁ : ℤ) * (q₂ : ℤ) + (r₂ : ℤ) * (q₁ : ℤ) =
        ((f (r₁, r₂) : ℤ)) + ((q₁ : ℤ) * (q₂ : ℤ)) * k := by
      dsimp only [f, k]
      exact_mod_cast (Nat.mod_add_div (r₁ * q₂ + r₂ * q₁) (q₁ * q₂)).symm
    have harg : 2 * Real.pi * Complex.I * (((f (r₁, r₂) : ℤ) * m : ℤ) : ℝ) /
          ((q₁ * q₂ : ℕ) : ℝ) =
        2 * Real.pi * Complex.I * (((r₁ : ℤ) * m : ℤ) : ℝ) / (q₁ : ℝ) +
        2 * Real.pi * Complex.I * (((r₂ : ℤ) * m : ℤ) : ℝ) / (q₂ : ℝ) -
        ((k * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hf_eq : ((f (r₁, r₂) : ℕ) : ℂ) =
          (r₁ : ℂ) * (q₂ : ℂ) + (r₂ : ℂ) * (q₁ : ℂ) - (q₁ : ℂ) * (q₂ : ℂ) * (k : ℂ) := by
        have hZ : (f (r₁, r₂) : ℤ) = (r₁ : ℤ) * (q₂ : ℤ) + (r₂ : ℤ) * (q₁ : ℤ) -
            (q₁ : ℤ) * (q₂ : ℤ) * k := by
          linear_combination -hdiv
        exact_mod_cast hZ
      have hq₁C : (q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq₂C : (q₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      rw [hf_eq]
      field_simp [hq₁C, hq₂C]
    rw [harg, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, Complex.exp_add]
  exact hmod_exp

private lemma geomSum_exp_eq {q : ℕ} (hq : 1 ≤ q) (m : ℤ) :
    (∑ r ∈ Finset.range q,
      Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * m : ℤ) : ℝ) / (q : ℝ))) =
      if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) / (q : ℝ))
  have hterm : ∀ r : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * m : ℤ) : ℝ) / (q : ℝ)) = ζ ^ r := by
    intro r
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  by_cases hd : (q : ℤ) ∣ m
  · simp only [hd, ↓reduceIte]
    rcases hd with ⟨t, rfl⟩
    have hζ : ζ = 1 := by
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : 2 * ↑Real.pi * Complex.I * (((q : ℤ) * t : ℤ) : ℝ) / (q : ℝ) =
          (t : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hqC]
      rw [show ζ = Complex.exp (2 * Real.pi * Complex.I *
          (((q : ℤ) * t : ℤ) : ℝ) / (q : ℝ)) from rfl, harg]
      exact Complex.exp_int_mul_two_pi_mul_I t
    simp [hζ]
  · simp only [hd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [show ζ = Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) / (q : ℝ)) from rfl,
        Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hC : (m : ℂ) = (n : ℂ) * (q : ℂ) := by
        have hmul : 2 * ↑Real.pi * Complex.I * (m : ℂ) =
            (n : ℂ) * (2 * ↑Real.pi * Complex.I) * (q : ℂ) := by
          calc 2 * ↑Real.pi * Complex.I * (m : ℂ)
              = (2 * ↑Real.pi * Complex.I * (m : ℂ) / (q : ℂ)) * (q : ℂ) := by
                  field_simp [hqC]
            _ = (n : ℂ) * (2 * ↑Real.pi * Complex.I) * (q : ℂ) := by
                push_cast at hn ⊢; rw [hn]
        exact mul_left_cancel₀ h2pi (by linear_combination hmul)
      have hZ : m = n * (q : ℤ) := by
        have hre := congr_arg Complex.re hC
        norm_cast at hre
      exact hd ⟨n, by linarith⟩
    have hgeom := geom_sum_mul ζ q
    have hζq : ζ ^ q = 1 := by
      rw [← hterm q]
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : 2 * ↑Real.pi * Complex.I * (((q : ℤ) * m : ℤ) : ℝ) / (q : ℝ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hqC]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hζq, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hζ_ne)

/-- Prime-power evaluation of the Ramanujan sum:
$c_{p^k}(m) = \mathbf{1}_{p^k \mid m} p^k - \mathbf{1}_{p^{k-1} \mid m} p^{k-1}$
for prime $p$ and $k \ge 1$. -/
theorem ramanujanSum_prime_pow {p : ℕ} (hp : Nat.Prime p) {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    ramanujanSum (p ^ k) m =
      (if ((p ^ k : ℕ) : ℤ) ∣ m then ((p ^ k : ℕ) : ℂ) else 0) -
      (if ((p ^ (k - 1) : ℕ) : ℤ) ∣ m then ((p ^ (k - 1) : ℕ) : ℂ) else 0) := by
  rw [ramanujanSum]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (p ^ k))
    (fun r ↦ Nat.Coprime r (p ^ k))
    (fun r ↦ Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * m : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ)))
  have hfull : (∑ r ∈ Finset.range (p ^ k),
      Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * m : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ))) =
      if ((p ^ k : ℕ) : ℤ) ∣ m then ((p ^ k : ℕ) : ℂ) else 0 :=
    geomSum_exp_eq (Nat.one_le_pow k p hp.pos) m
  have hnot_cop : (∑ r ∈ (Finset.range (p ^ k)).filter (fun r ↦ ¬ Nat.Coprime r (p ^ k)),
      Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * m : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ))) =
      if ((p ^ (k - 1) : ℕ) : ℤ) ∣ m then ((p ^ (k - 1) : ℕ) : ℂ) else 0 := by
    have hbij : (∑ r ∈ (Finset.range (p ^ k)).filter (fun r ↦ ¬ Nat.Coprime r (p ^ k)),
        Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * m : ℤ) : ℝ) /
          ((p ^ k : ℕ) : ℝ))) =
        ∑ s ∈ Finset.range (p ^ (k - 1)),
          Complex.exp (2 * Real.pi * Complex.I * (((s : ℤ) * m : ℤ) : ℝ) /
            ((p ^ (k - 1) : ℕ) : ℝ)) := by
      refine Finset.sum_bij (fun r _ ↦ r / p) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        rw [Finset.mem_range]
        have hk_eq : p ^ k = p * p ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        rw [hk_eq] at hr
        exact Nat.div_lt_of_lt_mul hr.1
      · intro r₁ h1 r₂ h2 heq
        rw [Finset.mem_filter] at h1 h2
        have hd1 : p ∣ r₁ := hp.dvd_iff_not_coprime.mpr fun hc ↦ h1.2 (hc.symm.pow_right k)
        have hd2 : p ∣ r₂ := hp.dvd_iff_not_coprime.mpr fun hc ↦ h2.2 (hc.symm.pow_right k)
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
      · intro s hs
        rw [Finset.mem_range] at hs
        have hk_eq : p ^ k = p ^ (k - 1) * p := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        refine ⟨p * s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
        · rw [hk_eq, mul_comm]
          exact Nat.mul_lt_mul_of_pos_right hs hp.pos
        · intro hc
          have hcp : Nat.Coprime (p * s) p := hc.coprime_dvd_right (dvd_pow_self p (by omega))
          have hd : p ∣ 1 := by
            rw [← hcp.gcd_eq_one]
            exact Nat.dvd_gcd (dvd_mul_right p s) dvd_rfl
          exact hp.not_dvd_one hd
        · exact Nat.mul_div_right s hp.pos
      · intro r hr
        rw [Finset.mem_filter] at hr
        have hd : p ∣ r := hp.dvd_iff_not_coprime.mpr fun hc ↦ hr.2 (hc.symm.pow_right k)
        have hk_eq : (p ^ k : ℕ) = p * p ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hpkC : ((p ^ (k - 1) : ℕ) : ℂ) ≠ 0 := by
          exact_mod_cast (pow_ne_zero (k - 1) hp.ne_zero)
        congr 1
        rw [hk_eq]
        have hr_eq : (r : ℂ) = (p : ℂ) * ((r / p : ℕ) : ℂ) := by
          exact_mod_cast (Nat.mul_div_cancel' hd).symm
        simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, Complex.ofReal_mul,
          Complex.ofReal_natCast, Complex.ofReal_intCast]
        rw [hr_eq]
        field_simp [hpC, hpkC]
    rw [hbij]
    exact geomSum_exp_eq (Nat.one_le_pow (k - 1) p hp.pos) m
  rw [hfull, hnot_cop] at hsplit
  linear_combination hsplit

/-- Evaluation of the Ramanujan sum at a prime $p$: $c_p(m) = p - 1$ if $p \mid m$, else $-1$. -/
theorem ramanujanSum_prime {p : ℕ} (hp : Nat.Prime p) (m : ℤ) :
    ramanujanSum p m = if (p : ℤ) ∣ m then (p : ℂ) - 1 else -1 := by
  have h := ramanujanSum_prime_pow hp (k := 1) le_rfl m
  simp only [pow_one, Nat.sub_self, pow_zero, Nat.cast_one, one_dvd, ↓reduceIte] at h
  rw [h]
  split_ifs <;> ring

/-- Global GCD bound on the Ramanujan sum: $\|c_q(m)\| \le \gcd(q, |m|)$ for all $q \ge 1$. -/
theorem ramanujanSum_norm_le_gcd :
    ∀ q : ℕ, 1 ≤ q → ∀ m : ℤ, ‖ramanujanSum q m‖ ≤ (Nat.gcd q m.natAbs : ℝ) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq1 m
    by_cases hq_one : q = 1
    · subst hq_one
      simp [ramanujanSum_one]
    · let p := q.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hq_one
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      let k := q.factorization p
      have hk : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) hp_dvd
      let q₁ := p ^ k
      let q₂ := q / q₁
      have hq₁_dvd : q₁ ∣ q := Nat.ordProj_dvd q p
      have hq_eq : q = q₁ * q₂ := (Nat.mul_div_cancel' hq₁_dvd).symm
      have hq₁_pos : 1 ≤ q₁ := Nat.one_le_pow k p hp.pos
      have hq₂_pos : 1 ≤ q₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hq₁_dvd) hq₁_pos
      have hq₁_gt1 : 1 < q₁ := Nat.one_lt_pow (by omega) hp.one_lt
      have hq₂_lt : q₂ < q := by
        rw [hq_eq]
        exact lt_mul_of_one_lt_left hq₂_pos hq₁_gt1
      have hcop : Nat.Coprime q₁ q₂ := by
        refine Nat.Coprime.pow_left k ?_
        exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))
      have hmul : ramanujanSum q m = ramanujanSum q₁ m * ramanujanSum q₂ m := by
        rw [hq_eq]
        exact ramanujanSum_mul_coprime hq₁_pos hq₂_pos hcop m
      have h1 : ‖ramanujanSum q₁ m‖ ≤ (Nat.gcd q₁ m.natAbs : ℝ) := by
        have hpp := ramanujanSum_prime_pow hp hk m
        dsimp only [q₁]
        rw [hpp]
        have hdvd_iff : ∀ a : ℕ, ((a : ℤ) ∣ m) ↔ a ∣ m.natAbs := fun a ↦ Int.natCast_dvd
        by_cases hpk : p ^ k ∣ m.natAbs
        · have hpkZ : ((p ^ k : ℕ) : ℤ) ∣ m := (hdvd_iff (p ^ k)).mpr hpk
          have hpk1Z : ((p ^ (k - 1) : ℕ) : ℤ) ∣ m :=
            (hdvd_iff (p ^ (k - 1))).mpr ((Nat.pow_dvd_pow p (Nat.sub_le k 1)).trans hpk)
          simp only [hpkZ, hpk1Z, ↓reduceIte]
          have hnorm : ‖((p ^ k : ℕ) : ℂ) - ((p ^ (k - 1) : ℕ) : ℂ)‖ =
              ((p ^ k : ℕ) : ℝ) - ((p ^ (k - 1) : ℕ) : ℝ) := by
            rw [show ((p ^ k : ℕ) : ℂ) - ((p ^ (k - 1) : ℕ) : ℂ) =
                ((((p ^ k : ℕ) : ℝ) - ((p ^ (k - 1) : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; rfl]
            rw [Complex.norm_real, Real.norm_of_nonneg]
            have hle : p ^ (k - 1) ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.sub_le k 1)
            exact sub_nonneg.mpr (by exact_mod_cast hle)
          rw [hnorm, Nat.gcd_eq_left hpk]
          have h0 : (0 : ℝ) ≤ ((p ^ (k - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        · have hpkZ : ¬ ((p ^ k : ℕ) : ℤ) ∣ m := fun h ↦ hpk ((hdvd_iff _).mp h)
          simp only [hpkZ, ↓reduceIte, zero_sub, norm_neg]
          by_cases hpk1 : p ^ (k - 1) ∣ m.natAbs
          · have hpk1Z : ((p ^ (k - 1) : ℕ) : ℤ) ∣ m := (hdvd_iff _).mpr hpk1
            simp only [hpk1Z, ↓reduceIte, Complex.norm_natCast]
            have hd_gcd : p ^ (k - 1) ∣ Nat.gcd (p ^ k) m.natAbs :=
              Nat.dvd_gcd (Nat.pow_dvd_pow p (Nat.sub_le k 1)) hpk1
            exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hq₁_pos) hd_gcd
          · have hpk1Z : ¬ ((p ^ (k - 1) : ℕ) : ℤ) ∣ m := fun h ↦ hpk1 ((hdvd_iff _).mp h)
            simp only [hpk1Z, ↓reduceIte, norm_zero]
            exact Nat.cast_nonneg _
      have h2 : ‖ramanujanSum q₂ m‖ ≤ (Nat.gcd q₂ m.natAbs : ℝ) := ih q₂ hq₂_lt hq₂_pos m
      have hgcd_mul : Nat.gcd q m.natAbs = Nat.gcd q₁ m.natAbs * Nat.gcd q₂ m.natAbs := by
        rw [hq_eq, Nat.gcd_comm, Nat.gcd_comm q₁, Nat.gcd_comm q₂]
        exact hcop.gcd_mul m.natAbs
      rw [hmul, norm_mul, hgcd_mul, Nat.cast_mul]
      exact mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)

/-- **Farey Fraction Separation**: Distinct reduced fractions $r_1/q_1 \ne r_2/q_2$ with
$q_1, q_2 \ge 1$ satisfy $|r_1/q_1 - r_2/q_2| \ge 1/(q_1 q_2)$. -/
theorem farey_fraction_sep {q₁ q₂ r₁ r₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hc₁ : Nat.Coprime r₁ q₁) (hc₂ : Nat.Coprime r₂ q₂)
    (hne : (q₁, r₁) ≠ (q₂, r₂)) :
    1 / ((q₁ : ℝ) * (q₂ : ℝ)) ≤ |(r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ)| := by
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂
  have hneZ : (r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ) ≠ 0 := by
    intro hzero
    have heqN : r₁ * q₂ = r₂ * q₁ := by omega
    have hq₁_dvd : q₁ ∣ q₂ := by
      have hd : q₁ ∣ r₁ * q₂ := ⟨r₂, by linarith⟩
      exact hc₁.symm.dvd_of_dvd_mul_left hd
    have hq₂_dvd : q₂ ∣ q₁ := by
      have hd : q₂ ∣ r₂ * q₁ := ⟨r₁, by linarith⟩
      exact hc₂.symm.dvd_of_dvd_mul_left hd
    have hq_eq : q₁ = q₂ := Nat.dvd_antisymm hq₁_dvd hq₂_dvd
    subst hq_eq
    have hr_eq : r₁ = r₂ := Nat.eq_of_mul_eq_mul_right hq₁ heqN
    exact hne (Prod.ext rfl hr_eq)
  have hdiff : (r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ) =
      (((r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ) : ℤ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
    push_cast
    field_simp [hq₁_pos.ne', hq₂_pos.ne']
  rw [hdiff, abs_div, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
  refine div_le_div_of_nonneg_right ?_ (mul_pos hq₁_pos hq₂_pos).le
  have h1 : (1 : ℤ) ≤ |((r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ))| := Int.one_le_abs hneZ
  exact_mod_cast h1

/-- **Major-Arc Disjointness**: If $2 K_0 Q_0^2 \le N$ and $1 \le q_1, q_2 < Q_0$ with distinct
reduced fractions $r_1/q_1 \ne r_2/q_2$, then the hat-function major arcs around $r_1/q_1$ and
$r_2/q_2$ have disjoint open supports. -/
theorem farey_hatFunc_disjoint {Q₀ q₁ q₂ r₁ r₂ : ℕ} {N K₀ θ : ℝ}
    (hN : 0 < N) (hK₀ : 0 < K₀)
    (hq₁ : 1 ≤ q₁) (hq₁Q : q₁ < Q₀) (hq₂ : 1 ≤ q₂) (_hq₂Q : q₂ < Q₀)
    (hc₁ : Nat.Coprime r₁ q₁) (hc₂ : Nat.Coprime r₂ q₂)
    (hne : (q₁, r₁) ≠ (q₂, r₂))
    (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N)
    (hsupp₁ : hatFunc (N / K₀ * (θ - (r₁ : ℝ) / (q₁ : ℝ))) ≠ 0) :
    hatFunc (N / K₀ * (θ - (r₂ : ℝ) / (q₂ : ℝ))) = 0 := by
  have hlt₁ : |N / K₀ * (θ - (r₁ : ℝ) / (q₁ : ℝ))| < 1 := by
    by_contra hge
    exact hsupp₁ (hatFunc_eq_zero_of_one_le (not_lt.mp hge))
  have hNK_pos : 0 < N / K₀ := div_pos hN hK₀
  rw [abs_mul, abs_of_pos hNK_pos] at hlt₁
  have hd₁ : |θ - (r₁ : ℝ) / (q₁ : ℝ)| < K₀ / N := by
    calc |θ - (r₁ : ℝ) / (q₁ : ℝ)|
        = (K₀ / N) * (N / K₀ * |θ - (r₁ : ℝ) / (q₁ : ℝ)|) := by
          field_simp [hN.ne', hK₀.ne']
      _ < (K₀ / N) * 1 := mul_lt_mul_of_pos_left hlt₁ (div_pos hK₀ hN)
      _ = K₀ / N := mul_one _
  have hsep := farey_fraction_sep hq₁ hq₂ hc₁ hc₂ hne
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂
  have hQ_pos : (0 : ℝ) < (Q₀ : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans hq₁ hq₁Q.le))
  have hsep2 : 2 * K₀ / N ≤ |(r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ)| := by
    have hq_prod : (q₁ : ℝ) * (q₂ : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by
      have h1 : (q₁ : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hq₁Q.le
      have h2 : (q₂ : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast _hq₂Q.le
      nlinarith
    have hinv : 1 / (Q₀ : ℝ) ^ 2 ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos hq₁_pos hq₂_pos) hq_prod
    have hKN_le : 2 * K₀ / N ≤ 1 / (Q₀ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hN (sq_pos_of_pos hQ_pos)]
      linarith
    exact hKN_le.trans (hinv.trans hsep)
  have hd₂ : K₀ / N ≤ |θ - (r₂ : ℝ) / (q₂ : ℝ)| := by
    have htri : |(r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ)| ≤
        |θ - (r₁ : ℝ) / (q₁ : ℝ)| + |θ - (r₂ : ℝ) / (q₂ : ℝ)| := by
      have heq : (r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ) =
          (θ - (r₂ : ℝ) / (q₂ : ℝ)) - (θ - (r₁ : ℝ) / (q₁ : ℝ)) := by ring
      rw [heq]
      exact (abs_sub _ _).trans_eq (add_comm _ _)
    rw [show 2 * K₀ / N = K₀ / N + K₀ / N by ring] at hsep2
    linarith
  refine hatFunc_eq_zero_of_one_le ?_
  rw [abs_mul, abs_of_pos hNK_pos]
  calc (1 : ℝ) = N / K₀ * (K₀ / N) := by field_simp [hN.ne', hK₀.ne']
    _ ≤ N / K₀ * |θ - (r₂ : ℝ) / (q₂ : ℝ)| := mul_le_mul_of_nonneg_left hd₂ hNK_pos.le

end Papers.arxiv_1205_4416

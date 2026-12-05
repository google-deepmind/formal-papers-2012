/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Hassan
   Jolany, "p-adic interpolating function associated with modified Dirichlet's type of twisted
   q-euler numbers and polynomials with weight alpha", arXiv:1201.5490 (v1),
   https://arxiv.org/abs/1201.5490, DOI: https://doi.org/10.7153/jca-02-04. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_1201_5490.ComplexGeneratingFunctions

import PaperLib.Analysis.LaplaceTransform.WienerIkehara.Kernel
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Complex Hurwitz-Zeta and Dirichlet $q$-Euler $L$-Series (`arxiv-1201.5490`, §§1, 3)

This module formalizes the convergent Dirichlet-type complex series on $\lVert w \rVert < 1$,
their Mellin integral representations, entire differentiability, negative-integer evaluations, and
partial zeta decompositions from Sections 1 and 3 of Araci, Acikgoz, and Jolany (*On $p$-adic
interpolating Function Associated with Modified Dirichlet's type of twisted $q$-Euler Numbers and
Polynomials with weight $\alpha$*, `arXiv:1201.5490v1`):

1. Two-variable $L$-series (`modifiedDirichletLSeriesC`) and modified Hurwitz zeta series
   (`modifiedHurwitzZetaSeriesC`), with Mellin transform bridge and negative-integer values.
2. One-variable $L$-series (`modifiedDirichletLFunctionSeriesC`), Hurwitz-zeta reduction, and
   partial zeta series (`modifiedPartialZetaSeriesC`) decomposition for $d \mid F$.

## Main declarations

* `Papers.arxiv_1201_5490.modifiedDirichletLSeriesC`
* `Papers.arxiv_1201_5490.modifiedHurwitzZetaSeriesC`
* `Papers.arxiv_1201_5490.summable_modifiedDirichletLSeriesC`
* `Papers.arxiv_1201_5490.differentiable_modifiedDirichletLSeriesC`
* `Papers.arxiv_1201_5490.modifiedDirichletLSeriesC_eq_mellin`
* `Papers.arxiv_1201_5490.modifiedHurwitzZetaSeriesC_eq_mellin`
* `Papers.arxiv_1201_5490.modifiedHurwitzZetaSeriesC_neg_natCast_eq_polyC`
* `Papers.arxiv_1201_5490.modifiedDirichletLSeriesC_neg_natCast_eq_polyC`
* `Papers.arxiv_1201_5490.modifiedDirichletLFunctionSeriesC`
* `Papers.arxiv_1201_5490.modifiedDirichletLFunctionSeriesC_eq_hurwitz_sum`
* `Papers.arxiv_1201_5490.modifiedPartialZetaSeriesC`
* `Papers.arxiv_1201_5490.modifiedPartialZetaSeriesC_eq_hurwitzZeta`
* `Papers.arxiv_1201_5490.modifiedPartialZetaSeriesC_neg_natCast_eq_eulerPolyC`
* `Papers.arxiv_1201_5490.modifiedDirichletLFunctionSeriesC_eq_sum_partialZeta`

## Source correspondence

* Section 1, Eqs. (1.9)–(1.10) (lines 564–584): `modifiedHurwitzZetaSeriesC_eq_mellin`,
  `modifiedHurwitzZetaSeriesC_neg_natCast_eq_polyC`.
* Section 3, Definition 2 / Eq. (3.1) (lines 949–992), Theorem 6 / Eq. (3.2) (lines 1003–1021),
  Theorem 7 / Eq. (3.4) (lines 1048–1063), Eqs. (3.5)–(3.6) (lines 1067–1090), Theorem 8 /
  Eq. (3.7) (lines 1095–1114), Corollary 2 / Eq. (3.8) (lines 1119–1133).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_1201_5490

/-! ### 1. Complex Hurwitz-zeta and 2-variable $q$-Euler $L$-series -/

section TwoVarLSeries

/-- Two-variable modified Dirichlet's type of twisted $q$-Euler $L$-series. -/
noncomputable def modifiedDirichletLSeriesC {d : ℕ} (χ : DirichletCharacter ℂ d)
    (q q_α w x s : ℂ) : ℂ :=
  (1 + q) * ∑' m : ℕ, (-1 : ℂ) ^ m * w ^ m * χ m * complexQBracket q_α (x + m) ^ (-s)

/-- Definitional unfolding of `modifiedDirichletLSeriesC`. -/
theorem modifiedDirichletLSeriesC_def {d : ℕ} (χ : DirichletCharacter ℂ d) (q q_α w x s : ℂ) :
    modifiedDirichletLSeriesC χ q q_α w x s = (1 + q) *
      ∑' m : ℕ, (-1 : ℂ) ^ m * w ^ m * χ m * complexQBracket q_α (x + m) ^ (-s) := by rfl

/-- Modified twisted $q$-Hurwitz zeta series ($d = 1, \chi = 1$). -/
noncomputable def modifiedHurwitzZetaSeriesC (q q_α w s x : ℂ) : ℂ :=
  modifiedDirichletLSeriesC (1 : DirichletCharacter ℂ 1) q q_α w x s

/-- Definitional unfolding of `modifiedHurwitzZetaSeriesC`. -/
theorem modifiedHurwitzZetaSeriesC_def (q q_α w s x : ℂ) :
    modifiedHurwitzZetaSeriesC q q_α w s x =
      modifiedDirichletLSeriesC (1 : DirichletCharacter ℂ 1) q q_α w x s := by rfl

/-- Explicit series form of `modifiedHurwitzZetaSeriesC`. -/
theorem modifiedHurwitzZetaSeriesC_eq_tsum (q q_α w s x : ℂ) :
    modifiedHurwitzZetaSeriesC q q_α w s x =
      (1 + q) * ∑' m : ℕ, (-1 : ℂ) ^ m * w ^ m * complexQBracket q_α (x + m) ^ (-s) := by
  have h1 : ∀ m : ℕ, (1 : DirichletCharacter ℂ 1) m = 1 :=
    fun _ ↦ MulChar.one_apply (isUnit_of_subsingleton _)
  rw [modifiedHurwitzZetaSeriesC_def, modifiedDirichletLSeriesC_def]; simp_rw [h1, mul_one]

private lemma norm_cpow_neg_le_of_bounds {z : ℂ} {c C R : ℝ} (hc : 0 < c) (hcz : c ≤ ‖z‖)
    (hzC : ‖z‖ ≤ C) {s : ℂ} (hsR : ‖s‖ ≤ R) :
    let L := max |Real.log c| |Real.log C| + Real.pi
    ‖z ^ (-s)‖ ≤ Real.exp (R * L) ∧ ‖Complex.log z * z ^ (-s)‖ ≤ L * Real.exp (R * L) := by
  intro L
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hc.trans_le hcz).ne'
  have hlog_re : |Real.log ‖z‖| ≤ max |Real.log c| |Real.log C| := abs_le.mpr
    ⟨by linarith [Real.log_le_log hc hcz, neg_abs_le (Real.log c),
        le_max_left |Real.log c| |Real.log C|],
     by linarith [Real.log_le_log (hc.trans_le hcz) hzC, le_abs_self (Real.log C),
        le_max_right |Real.log c| |Real.log C|]⟩
  have hlog : ‖Complex.log z‖ ≤ L := by
    have h := norm_add_le (Real.log ‖z‖ : ℂ) ((Complex.arg z : ℂ) * Complex.I)
    rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im, Complex.norm_real, norm_mul,
      Complex.norm_real, Complex.norm_I, mul_one, Complex.log_re, Complex.log_im] at h
    exact h.trans (add_le_add hlog_re (Complex.abs_arg_le_pi z))
  have hcp : ‖z ^ (-s)‖ ≤ Real.exp (R * L) := by
    rw [Complex.cpow_def_of_ne_zero hz0, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul, norm_neg, mul_comm]
    exact mul_le_mul hsR hlog (norm_nonneg _) ((norm_nonneg s).trans hsR)
  exact ⟨hcp, by rw [norm_mul]; exact mul_le_mul hlog hcp (norm_nonneg _) (by positivity)⟩

private lemma summable_and_diff_coeff_mul_cpow_neg {a z : ℕ → ℂ} {r c C : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hc : 0 < c) (ha : ∀ m, ‖a m‖ ≤ r ^ m)
    (hz : ∀ m, a m ≠ 0 → c ≤ ‖z m‖ ∧ ‖z m‖ ≤ C) :
    (∀ s : ℂ, Summable fun m : ℕ ↦ a m * z m ^ (-s)) ∧
      Differentiable ℂ fun s : ℂ ↦ ∑' m : ℕ, a m * z m ^ (-s) := by
  let L : ℝ := max |Real.log c| |Real.log C| + Real.pi
  have hsum : ∀ s : ℂ, Summable fun m : ℕ ↦ a m * z m ^ (-s) := fun s ↦
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left
      (Real.exp (‖s‖ * L))) fun m ↦ by
      by_cases hm : a m = 0
      · simp only [hm, zero_mul, norm_zero]; positivity
      · rw [norm_mul, mul_comm (Real.exp _)]
        exact mul_le_mul (ha m) (norm_cpow_neg_le_of_bounds hc (hz m hm).1 (hz m hm).2 le_rfl).1
          (norm_nonneg _) (pow_nonneg hr0 m)
  refine ⟨hsum, fun s₀ ↦ ?_⟩
  let K : ℝ := L * Real.exp ((‖s₀‖ + 1) * L)
  let f' : ℕ → ℂ → ℂ := fun m s ↦ -(a m * (Complex.log (z m) * z m ^ (-s)))
  have hderiv : ∀ m s, s ∈ Metric.ball s₀ 1 →
      HasDerivAt (fun x : ℂ ↦ a m * z m ^ (-x)) (f' m s) s := fun m s _ ↦ by
    by_cases hm : a m = 0
    · dsimp only [f']; simp only [hm, zero_mul, neg_zero]
      exact hasDerivAt_const s (0 : ℂ)
    · exact (((hasDerivAt_neg' s).const_cpow (Or.inl (norm_ne_zero_iff.mp
        (hc.trans_le (hz m hm).1).ne'))).const_mul (a m)).congr_deriv (by
          dsimp only [f']; ring)
  have hbound : ∀ m s, s ∈ Metric.ball s₀ 1 → ‖f' m s‖ ≤ K * r ^ m := fun m s hs ↦ by
    by_cases hm : a m = 0
    · dsimp only [f']; simp only [hm, zero_mul, neg_zero, norm_zero]; positivity
    · have hsR : ‖s‖ ≤ ‖s₀‖ + 1 := by
        have h := Metric.mem_ball.mp hs; rw [dist_eq_norm] at h
        linarith [norm_sub_norm_le s s₀]
      dsimp only [f']
      rw [norm_neg, norm_mul, mul_comm K]
      exact mul_le_mul (ha m) (norm_cpow_neg_le_of_bounds hc (hz m hm).1 (hz m hm).2 hsR).2
        (norm_nonneg _) (pow_nonneg hr0 m)
  exact (hasDerivAt_tsum_of_isPreconnected (g' := f')
    ((summable_geometric_of_lt_one hr0 hr1).mul_left K)
    Metric.isOpen_ball (convex_ball s₀ 1).isPreconnected hderiv hbound
    (Metric.mem_ball_self zero_lt_one) (hsum s₀)
    (Metric.mem_ball_self zero_lt_one)).differentiableAt

private lemma qBracket_ofReal_bounds {q_α x : ℝ} (hq_pos : 0 < q_α) (hq_lt : q_α < 1)
    (hx : 0 < x) (m : ℕ) :
    (1 - q_α ^ x) / (1 - q_α) ≤ (complexQBracket (q_α : ℂ) ((x : ℂ) + m)).re ∧
      (1 - q_α ^ x) / (1 - q_α) ≤ ‖complexQBracket (q_α : ℂ) ((x : ℂ) + m)‖ := by
  have h1q : 0 < 1 - q_α := sub_pos.mpr hq_lt
  have heq : complexQBracket (q_α : ℂ) ((x : ℂ) + m) =
      (((1 - q_α ^ (x + m)) / (1 - q_α) : ℝ) : ℂ) := by
    rw [show (x : ℂ) + m = ((x + m : ℝ) : ℂ) by push_cast; rfl]
    exact complexQBracket_ofReal hq_pos.le hq_lt.ne (x + m)
  have hpos : 0 < (1 - q_α ^ (x + m)) / (1 - q_α) :=
    div_pos (sub_pos.mpr (Real.rpow_lt_one hq_pos.le hq_lt (by positivity))) h1q
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlow : (1 - q_α ^ x) / (1 - q_α) ≤ (1 - q_α ^ (x + m)) / (1 - q_α) :=
    div_le_div_of_nonneg_right (sub_le_sub_left (Real.rpow_le_rpow_of_exponent_ge hq_pos hq_lt.le
      (by linarith)) 1) h1q.le
  rw [heq, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  exact ⟨hlow, hlow⟩

private lemma norm_dirichlet_term_le {d : ℕ} (χ : DirichletCharacter ℂ d) (w : ℂ) (m : ℕ) :
    ‖(-1 : ℂ) ^ m * w ^ m * χ m‖ ≤ ‖w‖ ^ m := by
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (norm_dirichletChar_le_one χ m)

private lemma summable_and_diff_dirichletLSeriesC {d : ℕ} (χ : DirichletCharacter ℂ d)
    {q_α w : ℂ} (hw : ‖w‖ < 1) (hq1 : q_α ≠ 1) (hq0 : q_α ≠ 0) (hq_le : ‖q_α‖ ≤ 1)
    {x : ℂ} {c : ℝ} (hc : 0 < c)
    (hc_le : ∀ m : ℕ, χ m ≠ 0 → c ≤ ‖complexQBracket q_α (x + m)‖) :
    (∀ s : ℂ, Summable fun m : ℕ ↦ (-1 : ℂ) ^ m * w ^ m * χ m *
      complexQBracket q_α (x + m) ^ (-s)) ∧
      Differentiable ℂ fun s : ℂ ↦ ∑' m : ℕ, (-1 : ℂ) ^ m * w ^ m * χ m *
        complexQBracket q_α (x + m) ^ (-s) :=
  summable_and_diff_coeff_mul_cpow_neg (norm_nonneg w) hw hc (norm_dirichlet_term_le χ w)
    fun m hm ↦ ⟨hc_le m fun h0 ↦ hm (by simp [h0]),
      norm_complexQBracket_add_natCast_le hq1 hq0 hq_le x m⟩

/-- Absolute summability of `modifiedDirichletLSeriesC` for $\lVert w \rVert < 1$ and uniform
positive lower bound on $\lVert [x + m]_{q_\alpha} \rVert$ whenever $\chi(m) \ne 0$. -/
theorem summable_modifiedDirichletLSeriesC {d : ℕ} (χ : DirichletCharacter ℂ d)
    {q_α w : ℂ} (hw : ‖w‖ < 1) (hq1 : q_α ≠ 1) (hq0 : q_α ≠ 0) (hq_le : ‖q_α‖ ≤ 1)
    {x : ℂ} {c : ℝ} (hc : 0 < c)
    (hc_le : ∀ m : ℕ, χ m ≠ 0 → c ≤ ‖complexQBracket q_α (x + m)‖) (s : ℂ) :
    Summable fun m : ℕ ↦ (-1 : ℂ) ^ m * w ^ m * χ m * complexQBracket q_α (x + m) ^ (-s) :=
  (summable_and_diff_dirichletLSeriesC χ hw hq1 hq0 hq_le hc hc_le).1 s

/-- Entire differentiability of `s ↦ modifiedDirichletLSeriesC χ q q_α w x s` on $\mathbb{C}$. -/
theorem differentiable_modifiedDirichletLSeriesC {d : ℕ} (χ : DirichletCharacter ℂ d)
    (q : ℂ) {q_α w : ℂ} (hw : ‖w‖ < 1) (hq1 : q_α ≠ 1) (hq0 : q_α ≠ 0) (hq_le : ‖q_α‖ ≤ 1)
    {x : ℂ} {c : ℝ} (hc : 0 < c)
    (hc_le : ∀ m : ℕ, χ m ≠ 0 → c ≤ ‖complexQBracket q_α (x + m)‖) :
    Differentiable ℂ (modifiedDirichletLSeriesC χ q q_α w x) := by
  rw [show modifiedDirichletLSeriesC χ q q_α w x = fun s ↦ (1 + q) * ∑' m : ℕ,
      ((-1 : ℂ) ^ m * w ^ m * χ m) * complexQBracket q_α (x + m) ^ (-s) from
    funext (modifiedDirichletLSeriesC_def χ q q_α w x)]
  exact (summable_and_diff_dirichletLSeriesC χ hw hq1 hq0 hq_le hc hc_le).2.const_mul (1 + q)

/-- Absolute summability of `modifiedHurwitzZetaSeriesC` for $0 < q_\alpha < 1$, $0 < x$, and
$\lVert w \rVert < 1$. -/
theorem summable_modifiedHurwitzZetaSeriesC_pos {q_α x : ℝ} (hq_pos : 0 < q_α) (hq_lt : q_α < 1)
    (hx : 0 < x) {w : ℂ} (hw : ‖w‖ < 1) (s : ℂ) :
    Summable fun m : ℕ ↦ (-1 : ℂ) ^ m * w ^ m * (1 : DirichletCharacter ℂ 1) m *
      complexQBracket (q_α : ℂ) ((x : ℂ) + m) ^ (-s) :=
  summable_modifiedDirichletLSeriesC 1 hw (by exact_mod_cast hq_lt.ne)
    (by exact_mod_cast hq_pos.ne')
    (by rw [Complex.norm_real, Real.norm_of_nonneg hq_pos.le]; exact hq_lt.le)
    (div_pos (sub_pos.mpr (Real.rpow_lt_one hq_pos.le hq_lt hx)) (sub_pos.mpr hq_lt))
    (fun m _ ↦ (qBracket_ofReal_bounds hq_pos hq_lt hx m).2) s

/-- Entire differentiability of `s ↦ modifiedHurwitzZetaSeriesC q q_α w s x` for
$0 < q_\alpha < 1$, $0 < x$, and $\lVert w \rVert < 1$. -/
theorem differentiable_modifiedHurwitzZetaSeriesC_pos (q : ℂ) {q_α x : ℝ} (hq_pos : 0 < q_α)
    (hq_lt : q_α < 1) (hx : 0 < x) {w : ℂ} (hw : ‖w‖ < 1) :
    Differentiable ℂ (fun s : ℂ ↦ modifiedHurwitzZetaSeriesC q (q_α : ℂ) w s (x : ℂ)) :=
  differentiable_modifiedDirichletLSeriesC 1 q hw (by exact_mod_cast hq_lt.ne)
    (by exact_mod_cast hq_pos.ne')
    (by rw [Complex.norm_real, Real.norm_of_nonneg hq_pos.le]; exact hq_lt.le)
    (div_pos (sub_pos.mpr (Real.rpow_lt_one hq_pos.le hq_lt hx)) (sub_pos.mpr hq_lt))
    (fun m _ ↦ (qBracket_ofReal_bounds hq_pos hq_lt hx m).2)

/-- Mellin integral representation of `modifiedDirichletLSeriesC` for $\mathrm{Re}(s) > 0$,
$\lVert w \rVert < 1$, $\lVert q_\alpha \rVert \le 1$, $q_\alpha \ne 1$, $q_\alpha \ne 0$, and
uniform positive lower bound on $\mathrm{Re}([x + m]_{q_\alpha})$. -/
theorem modifiedDirichletLSeriesC_eq_mellin {d : ℕ} (χ : DirichletCharacter ℂ d) (q : ℂ)
    {q_α w : ℂ} (hw : ‖w‖ < 1) (hq1 : q_α ≠ 1) (hq0 : q_α ≠ 0) (hq_le : ‖q_α‖ ≤ 1)
    {x s : ℂ} (hs : 0 < s.re) {c : ℝ} (hc : 0 < c)
    (hc_re : ∀ m : ℕ, c ≤ (complexQBracket q_α (x + m)).re) :
    modifiedDirichletLSeriesC χ q q_α w x s = (Complex.Gamma s)⁻¹ *
      ∫ t : ℝ in Ioi 0, modifiedDirichletGenFunC χ (-t) x q q_α w * (t : ℂ) ^ (s - 1) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℂ := fun m t ↦ ((-1 : ℂ) ^ m * w ^ m * χ m) *
    ((t : ℂ) ^ (s - 1) * Complex.exp (-complexQBracket q_α (x + m) * (t : ℂ)))
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (s.re - 1) * Real.exp (-(c * t))) (Ioi 0) volume :=
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hc
  have hpt : ∀ m : ℕ, ∀ᵐ t ∂μ, ‖F m t‖ ≤
      ‖(-1 : ℂ) ^ m * w ^ m * χ m‖ * (t ^ (s.re - 1) * Real.exp (-(c * t))) := fun m ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [F]; rw [norm_mul, norm_mul ((t : ℂ) ^ (s - 1)),
      Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re, Complex.norm_exp,
      show (-complexQBracket q_α (x + m) * (t : ℂ)).re = -((complexQBracket q_α (x + m)).re * t)
        by simp]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (hc_re m) ht.le)))
      (Real.rpow_pos_of_pos ht _).le) (norm_nonneg _)
  have hF_int : ∀ m : ℕ, Integrable (F m) μ := fun m ↦ (hdom.const_mul _).mono'
    ((ContinuousOn.mul continuousOn_const (ContinuousOn.mul (ContinuousOn.cpow_const
      Complex.continuous_ofReal.continuousOn fun t (ht : 0 < t) ↦ Or.inl (by simpa using ht))
      (by fun_prop))).aestronglyMeasurable measurableSet_Ioi) (hpt m)
  have htsum_eq := integral_tsum_of_summable_integral_norm hF_int
    (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hdom.const_mul _)
        (hpt m)).trans (by
          rw [integral_const_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_dirichlet_term_le χ w m)
            (setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
              mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))))
      ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left _))
  have hgen : ∀ t : ℝ, modifiedDirichletGenFunC χ (-t) x q q_α w * (t : ℂ) ^ (s - 1) =
      (1 + q) * ∑' m : ℕ, F m t := fun t ↦ by
    rw [modifiedDirichletGenFunC_def, mul_assoc, mul_comm _ ((t : ℂ) ^ (s - 1)), ← tsum_mul_left]
    refine congrArg ((1 + q) * ·) (tsum_congr fun m ↦ ?_)
    dsimp only [F]
    rw [show ((-t : ℂ) * complexQBracket q_α (x + m)) = -complexQBracket q_α (x + m) * (t : ℂ) by
      ring]; ring
  have hterm_int : ∀ m : ℕ, ∫ t : ℝ, F m t ∂μ =
      ((-1 : ℂ) ^ m * w ^ m * χ m * complexQBracket q_α (x + m) ^ (-s)) * Complex.Gamma s :=
    fun m ↦ by
      dsimp only [F, μ]; rw [integral_const_mul,
        LaplaceTransform.integral_cpow_mul_exp_neg_mul_Ioi_complex hs (hc.trans_le (hc_re m))]; ring
  have hsum_s := summable_modifiedDirichletLSeriesC χ hw hq1 hq0 hq_le hc
    (fun m _ ↦ (hc_re m).trans (Complex.re_le_norm _)) s
  rw [modifiedDirichletLSeriesC_def]; simp_rw [hgen, integral_const_mul]
  change (1 + q) * ∑' m : ℕ, (-1 : ℂ) ^ m * w ^ m * χ m * complexQBracket q_α (x + m) ^ (-s) =
    (Complex.Gamma s)⁻¹ * ((1 + q) * ∫ t : ℝ, (∑' m : ℕ, F m t) ∂μ)
  rw [← htsum_eq]; simp_rw [hterm_int]; rw [hsum_s.tsum_mul_right]
  field_simp [Complex.Gamma_ne_zero_of_re_pos hs]

/-- Mellin integral representation of `modifiedHurwitzZetaSeriesC` for $0 < q_\alpha < 1$,
$0 < x$, $\lVert w \rVert < 1$, and $\mathrm{Re}(s) > 0$. -/
theorem modifiedHurwitzZetaSeriesC_eq_mellin (q : ℂ) {q_α x : ℝ} (hq_pos : 0 < q_α)
    (hq_lt : q_α < 1) (hx : 0 < x) {w : ℂ} (hw : ‖w‖ < 1) {s : ℂ} (hs : 0 < s.re) :
    modifiedHurwitzZetaSeriesC q (q_α : ℂ) w s (x : ℂ) = (Complex.Gamma s)⁻¹ *
      ∫ t : ℝ in Ioi 0, modifiedEulerGenFunC (-t) x q (q_α : ℂ) w * (t : ℂ) ^ (s - 1) := by
  simpa only [modifiedHurwitzZetaSeriesC_def, modifiedEulerGenFunC_def] using
    modifiedDirichletLSeriesC_eq_mellin 1 q hw (by exact_mod_cast hq_lt.ne)
      (by exact_mod_cast hq_pos.ne')
      (by rw [Complex.norm_real, Real.norm_of_nonneg hq_pos.le]; exact hq_lt.le) hs
      (div_pos (sub_pos.mpr (Real.rpow_lt_one hq_pos.le hq_lt hx)) (sub_pos.mpr hq_lt))
      fun m ↦ (qBracket_ofReal_bounds hq_pos hq_lt hx m).1

/-- Negative-integer evaluation of `modifiedHurwitzZetaSeriesC`. -/
theorem modifiedHurwitzZetaSeriesC_neg_natCast_eq_polyC (q : ℂ) {q_α w : ℂ} (hw : ‖w‖ < 1)
    (hq1 : q_α ≠ 1) (hq0 : q_α ≠ 0) (hq_le : ‖q_α‖ ≤ 1) (n : ℕ) (x : ℂ) :
    modifiedHurwitzZetaSeriesC q q_α w (-(n : ℂ)) x = modifiedEulerPolyC q q_α w n x := by
  rw [← modifiedEulerSeriesC_eq_polyC q hw hq1 hq0 hq_le n x, modifiedHurwitzZetaSeriesC_def,
    modifiedEulerSeriesC_def, modifiedDirichletLSeriesC_def, modifiedDirichletEulerSeriesC_def]
  simp only [neg_neg, Complex.cpow_natCast]

/-- Negative-integer evaluation of `modifiedDirichletLSeriesC` for odd $d$ and
$\lVert w \rVert < 1$. -/
theorem modifiedDirichletLSeriesC_neg_natCast_eq_polyC {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter ℂ d) (q : ℂ) {q_α w : ℂ} (hw : ‖w‖ < 1) (hq1 : q_α ≠ 1)
    (hq0 : q_α ≠ 0) (hq_le : ‖q_α‖ ≤ 1) (n : ℕ) (x : ℂ) :
    modifiedDirichletLSeriesC χ q q_α w x (-(n : ℂ)) =
      modifiedDirichletEulerPolyC χ q q_α w n x := by
  rw [← modifiedDirichletEulerSeriesC_eq_polyC hd χ q hw hq1 hq0 hq_le n x,
    modifiedDirichletLSeriesC_def, modifiedDirichletEulerSeriesC_def]
  simp only [neg_neg, Complex.cpow_natCast]

end TwoVarLSeries

/-! ### 2. One-variable $L$-series, partial zeta function, and coset decompositions -/

section OneVarAndPartialZeta

private lemma tsum_split_mod {d : ℕ} (hd : 0 < d) {f : ℕ → ℂ} (hf : Summable f) :
    ∑' m : ℕ, f m = ∑ a ∈ Finset.range d, ∑' k : ℕ, f (a + d * k) := by
  let e : Fin d × ℕ ≃ ℕ :=
    ⟨fun p ↦ p.1.1 + d * p.2, fun m ↦ (⟨m % d, Nat.mod_lt m hd⟩, m / d),
      fun ⟨l, k⟩ ↦ Prod.ext (Fin.ext (by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l.2]))
        (by simp [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt l.2]),
      fun m ↦ by dsimp; rw [mul_comm d, Nat.mod_add_div']⟩
  rw [← e.tsum_eq f]; erw [(e.summable_iff.mpr hf).tsum_prod' fun _ ↦
    hf.comp_injective fun _ _ h ↦ mul_left_cancel₀ hd.ne' (add_left_cancel h)]
  rw [tsum_fintype]; exact Fin.sum_univ_eq_sum_range (fun l ↦ ∑' k : ℕ, f (l + d * k)) d

private lemma norm_qInt_bounds_of_norm_lt_one {q_α : ℂ} (hq : ‖q_α‖ < 1) (n : ℕ) (hn : 0 < n) :
    (1 - ‖q_α‖) / ‖1 - q_α‖ ≤ ‖QAnalogue.qInt q_α n‖ ∧
      ‖QAnalogue.qInt q_α n‖ ≤ 2 / ‖1 - q_α‖ := by
  have h1q : 0 < ‖1 - q_α‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hq; exact lt_irrefl 1 hq)
  have hmul : ‖1 - q_α‖ * ‖QAnalogue.qInt q_α n‖ = ‖1 - q_α ^ n‖ := by
    rw [← norm_mul, QAnalogue.one_sub_mul_qInt]
  have hlow : 1 - ‖q_α‖ ≤ ‖1 - q_α ^ n‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (q_α ^ n)
    have hp : ‖q_α‖ ^ n ≤ ‖q_α‖ := by simpa using pow_le_pow_of_le_one (norm_nonneg _) hq.le hn
    rw [norm_one, norm_pow] at htri; linarith
  have hup : ‖1 - q_α ^ n‖ ≤ 2 := (norm_sub_le (1 : ℂ) (q_α ^ n)).trans (by
    rw [norm_one, norm_pow]; linarith [pow_le_one₀ (norm_nonneg q_α) hq.le (n := n)])
  rw [← hmul] at hlow hup
  exact ⟨(div_le_iff₀' h1q).mpr hlow, (le_div_iff₀' h1q).mpr hup⟩

private lemma qInt_mul_qBracket_cpow_neg {q_α : ℝ} (hq_pos : 0 < q_α) (hq_lt : q_α < 1)
    {D : ℕ} (hD : 0 < D) (a k : ℕ) (ha_pos : 0 < a + D * k) (s : ℂ) :
    (QAnalogue.qInt (q_α : ℂ) D) ^ (-s) *
        complexQBracket ((q_α : ℂ) ^ D) ((a : ℂ) / D + k) ^ (-s) =
      complexQBracket (q_α : ℂ) ((a + D * k : ℕ) : ℂ) ^ (-s) := by
  have hqD_pos : 0 < q_α ^ D := pow_pos hq_pos D
  have hqD_lt : q_α ^ D < 1 := pow_lt_one₀ hq_pos.le hq_lt hD.ne'
  have hm_pos : 0 < (a : ℝ) / D + k := by
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp at ha_pos
        · exact hk0
      positivity
    · positivity
  have hmul_exp : (q_α ^ D) ^ ((a : ℝ) / D + k) = q_α ^ ((a + D * k : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast q_α D, ← Real.rpow_mul hq_pos.le]; congr 1
    push_cast; field_simp [Nat.cast_ne_zero.mpr hD.ne']
  have h2 : complexQBracket (q_α : ℂ) (D : ℂ) = (((1 - q_α ^ D) / (1 - q_α) : ℝ) : ℂ) := by
    simpa [Real.rpow_natCast] using complexQBracket_ofReal hq_pos.le hq_lt.ne D
  have h3 : complexQBracket ((q_α : ℂ) ^ D) ((a : ℂ) / D + k) =
      (((1 - (q_α ^ D) ^ ((a : ℝ) / D + k)) / (1 - q_α ^ D) : ℝ) : ℂ) := by
    rw [show ((q_α : ℂ) ^ D) = (((q_α ^ D : ℝ) : ℂ)) by push_cast; rfl,
      show (a : ℂ) / D + k = (((a : ℝ) / D + k : ℝ) : ℂ) by push_cast; rfl]
    exact complexQBracket_ofReal hqD_pos.le hqD_lt.ne ((a : ℝ) / D + k)
  have h4 : complexQBracket (q_α : ℂ) ((a + D * k : ℕ) : ℂ) =
      (((1 - q_α ^ ((a + D * k : ℕ) : ℝ)) / (1 - q_α) : ℝ) : ℂ) := by
    rw [show ((a + D * k : ℕ) : ℂ) = (((a + D * k : ℕ) : ℝ) : ℂ) by push_cast; rfl]
    exact complexQBracket_ofReal hq_pos.le hq_lt.ne ((a + D * k : ℕ) : ℝ)
  rw [← complexQBracket_natCast, h2, h3, h4, ← Complex.mul_cpow_ofReal_nonneg
    (div_nonneg (sub_nonneg.mpr hqD_lt.le) (sub_nonneg.mpr hq_lt.le))
    (div_nonneg (sub_nonneg.mpr (Real.rpow_le_one hqD_pos.le hqD_lt.le hm_pos.le))
      (sub_nonneg.mpr hqD_lt.le)) (-s), ← Complex.ofReal_mul]
  congr 2; rw [Real.rpow_natCast, hmul_exp, Real.rpow_natCast]
  field_simp [(sub_pos.mpr hq_lt).ne', (sub_pos.mpr hqD_lt).ne']

/-- One-variable modified Dirichlet's type of twisted $q$-Euler $L$-series. -/
noncomputable def modifiedDirichletLFunctionSeriesC {d : ℕ} (χ : DirichletCharacter ℂ d)
    (q q_α w s : ℂ) : ℂ :=
  (1 + q) * ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * w ^ (m + 1) * χ ((m + 1 : ℕ)) *
    complexQBracket q_α ((m + 1 : ℕ) : ℂ) ^ (-s)

/-- Definitional unfolding of `modifiedDirichletLFunctionSeriesC`. -/
theorem modifiedDirichletLFunctionSeriesC_def {d : ℕ} (χ : DirichletCharacter ℂ d)
    (q q_α w s : ℂ) :
    modifiedDirichletLFunctionSeriesC χ q q_α w s =
      (1 + q) * ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * w ^ (m + 1) * χ ((m + 1 : ℕ)) *
        complexQBracket q_α ((m + 1 : ℕ) : ℂ) ^ (-s) := by rfl

private lemma summable_and_diff_LFunctionSeriesC {d : ℕ} (χ : DirichletCharacter ℂ d)
    {q_α w : ℂ} (hw : ‖w‖ < 1) (hq : ‖q_α‖ < 1) :
    (∀ s : ℂ, Summable fun m : ℕ ↦ (-1 : ℂ) ^ (m + 1) * w ^ (m + 1) * χ ((m + 1 : ℕ)) *
      complexQBracket q_α ((m + 1 : ℕ) : ℂ) ^ (-s)) ∧
      Differentiable ℂ fun s : ℂ ↦ ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * w ^ (m + 1) * χ ((m + 1 : ℕ)) *
        complexQBracket q_α ((m + 1 : ℕ) : ℂ) ^ (-s) := by
  have h1q : 0 < ‖1 - q_α‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hq; exact lt_irrefl 1 hq)
  refine summable_and_diff_coeff_mul_cpow_neg (norm_nonneg w) hw (div_pos (sub_pos.mpr hq) h1q)
    (fun m ↦ (norm_dirichlet_term_le χ w (m + 1)).trans (by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hw.le))
    fun m _ ↦ by simpa only [complexQBracket_natCast] using
      norm_qInt_bounds_of_norm_lt_one hq (m + 1) (by omega)

/-- Absolute summability of `modifiedDirichletLFunctionSeriesC`. -/
theorem summable_modifiedDirichletLFunctionSeriesC {d : ℕ} (χ : DirichletCharacter ℂ d)
    {q_α w : ℂ} (hw : ‖w‖ < 1) (hq : ‖q_α‖ < 1) (s : ℂ) :
    Summable fun m : ℕ ↦ (-1 : ℂ) ^ (m + 1) * w ^ (m + 1) * χ ((m + 1 : ℕ)) *
      complexQBracket q_α ((m + 1 : ℕ) : ℂ) ^ (-s) :=
  (summable_and_diff_LFunctionSeriesC χ hw hq).1 s

/-- Entire differentiability of `s ↦ modifiedDirichletLFunctionSeriesC χ q q_α w s`. -/
theorem differentiable_modifiedDirichletLFunctionSeriesC {d : ℕ} (χ : DirichletCharacter ℂ d)
    (q : ℂ) {q_α w : ℂ} (hw : ‖w‖ < 1) (hq : ‖q_α‖ < 1) :
    Differentiable ℂ (modifiedDirichletLFunctionSeriesC χ q q_α w) := by
  rw [show modifiedDirichletLFunctionSeriesC χ q q_α w = fun s ↦ (1 + q) * ∑' m : ℕ,
      (-1 : ℂ) ^ (m + 1) * w ^ (m + 1) * χ ((m + 1 : ℕ)) *
        complexQBracket q_α ((m + 1 : ℕ) : ℂ) ^ (-s) from
    funext (modifiedDirichletLFunctionSeriesC_def χ q q_α w)]
  exact (summable_and_diff_LFunctionSeriesC χ hw hq).2.const_mul (1 + q)

/-- Agreement of `modifiedDirichletLFunctionSeriesC` with `modifiedDirichletLSeriesC χ q q_α w 0 s`
when `χ 0 = 0` or `s ≠ 0`. -/
theorem modifiedDirichletLFunctionSeriesC_eq_twoVar_zero {d : ℕ} (χ : DirichletCharacter ℂ d)
    (q : ℂ) {q_α w : ℂ} (hw : ‖w‖ < 1) (hq : ‖q_α‖ < 1) (s : ℂ) (hs : χ 0 = 0 ∨ s ≠ 0) :
    modifiedDirichletLFunctionSeriesC χ q q_α w s = modifiedDirichletLSeriesC χ q q_α w 0 s := by
  let f : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ m * w ^ m * χ m * complexQBracket q_α (0 + m) ^ (-s)
  have hf_sum : Summable f := (summable_nat_add_iff 1).mp
    ((summable_modifiedDirichletLFunctionSeriesC χ hw hq s).congr fun m ↦ by
      dsimp only [f]; rw [zero_add, Nat.cast_add, Nat.cast_one])
  have hf0 : f 0 = 0 := by
    dsimp only [f]; rcases hs with hχ | hs0
    · simp [hχ]
    · simp [Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  rw [modifiedDirichletLFunctionSeriesC_def, modifiedDirichletLSeriesC_def,
    hf_sum.tsum_eq_zero_add, hf0, zero_add]
  congr 1; exact tsum_congr fun m ↦ by dsimp only [f]; rw [zero_add, Nat.cast_add, Nat.cast_one]

private lemma summable_coset_hurwitz {q_α : ℝ} (hq_pos : 0 < q_α) (hq_lt : q_α < 1)
    {D : ℕ} (hD : 0 < D) (a : ℕ) {w : ℂ} (hw : ‖w‖ < 1) (s : ℂ) :
    Summable fun k : ℕ ↦ (-1 : ℂ) ^ k * (w ^ D) ^ k *
      complexQBracket ((q_α : ℂ) ^ D) ((a : ℂ) / D + k) ^ (-s) := by
  have hw_D : ‖w ^ D‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw hD.ne'
  have hqD_lt : q_α ^ D < 1 := pow_lt_one₀ hq_pos.le hq_lt hD.ne'
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · refine (summable_nat_add_iff 1).mp
      ((summable_modifiedDirichletLFunctionSeriesC (1 : DirichletCharacter ℂ 1)
        (q_α := (q_α : ℂ) ^ D) hw_D
        (by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq_pos.le]; exact hqD_lt)
        s).congr fun k ↦ ?_)
    have h1 : (1 : DirichletCharacter ℂ 1) ((k + 1 : ℕ)) = 1 :=
      MulChar.one_apply (isUnit_of_subsingleton _)
    rw [h1, mul_one, Nat.cast_zero, zero_div, zero_add, Nat.cast_add, Nat.cast_one]
  · refine (summable_modifiedHurwitzZetaSeriesC_pos (pow_pos hq_pos D) hqD_lt
      (div_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr hD)) hw_D s).congr fun k ↦ ?_
    have h1 : (1 : DirichletCharacter ℂ 1) k = 1 := MulChar.one_apply (isUnit_of_subsingleton _)
    rw [h1, mul_one]; push_cast; rfl

/-- Coset decomposition of `modifiedDirichletLFunctionSeriesC` into modified Hurwitz-zeta
series. -/
theorem modifiedDirichletLFunctionSeriesC_eq_hurwitz_sum {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter ℂ d) {q w : ℂ} (hqd : 1 + q ^ d ≠ 0) (hw : ‖w‖ < 1)
    {q_α : ℝ} (hq_pos : 0 < q_α) (hq_lt : q_α < 1) {s : ℂ} (hs : χ 0 = 0 ∨ s ≠ 0) :
    modifiedDirichletLFunctionSeriesC χ q (q_α : ℂ) w s =
      ((1 + q) / (1 + q ^ d)) * (QAnalogue.qInt (q_α : ℂ) d) ^ (-s) *
        ∑ a ∈ Finset.range d, (-1 : ℂ) ^ a * χ a * w ^ a *
          modifiedHurwitzZetaSeriesC (q ^ d) ((q_α : ℂ) ^ d) (w ^ d) s ((a : ℂ) / d) := by
  have hq_norm : ‖(q_α : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq_pos.le]; exact hq_lt
  let f : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ m * w ^ m * χ m * complexQBracket (q_α : ℂ) (0 + m) ^ (-s)
  have hf_sum : Summable f := (summable_nat_add_iff 1).mp
    ((summable_modifiedDirichletLFunctionSeriesC χ hw hq_norm s).congr fun m ↦ by
      dsimp only [f]; rw [zero_add, Nat.cast_add, Nat.cast_one])
  have hcoset : ∀ a ∈ Finset.range d, ∑' k : ℕ, f (a + d * k) =
      (QAnalogue.qInt (q_α : ℂ) d) ^ (-s) * ((-1 : ℂ) ^ a * χ a * w ^ a *
        ∑' k : ℕ, (-1 : ℂ) ^ k * (w ^ d) ^ k *
          complexQBracket ((q_α : ℂ) ^ d) ((a : ℂ) / d + k) ^ (-s)) := fun a _ ↦ by
    rw [← (summable_coset_hurwitz hq_pos hq_lt hd.pos a hw s).tsum_mul_left,
      ← ((summable_coset_hurwitz hq_pos hq_lt hd.pos a hw s).mul_left _).tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hχ : χ ((a + d * k : ℕ)) = χ a := by congr 1; simp [Nat.cast_add, Nat.cast_mul]
    by_cases h0 : a + d * k = 0
    · obtain ⟨rfl, hk0⟩ := Nat.add_eq_zero_iff.mp h0
      obtain rfl : k = 0 := (Nat.mul_eq_zero.mp hk0).resolve_left hd.pos.ne'
      dsimp only [f]; rcases hs with hχ0 | hs0
      · simp [hχ0]
      · simp [Complex.zero_cpow (neg_ne_zero.mpr hs0)]
    · have hcp := qInt_mul_qBracket_cpow_neg hq_pos hq_lt hd.pos a k (Nat.pos_of_ne_zero h0) s
      dsimp only [f]; rw [zero_add, hχ, pow_add, pow_mul (-1 : ℂ) d k, hd.neg_one_pow, pow_add,
        pow_mul w d k, ← hcp]; ring
  rw [modifiedDirichletLFunctionSeriesC_eq_twoVar_zero χ q hw hq_norm s hs,
    modifiedDirichletLSeriesC_def, tsum_split_mod hd.pos hf_sum, Finset.sum_congr rfl hcoset]
  simp_rw [modifiedHurwitzZetaSeriesC_eq_tsum]; rw [← Finset.mul_sum]
  simp_rw [mul_left_comm ((-1 : ℂ) ^ _ * χ _ * w ^ _) (1 + q ^ d)]
  rw [← Finset.mul_sum]; field_simp [hqd]

/-- Modified $q$-partial zeta series summed over $m > 0$ with $m \equiv a \pmod{F}$. -/
noncomputable def modifiedPartialZetaSeriesC (F : ℕ) (q q_α w s : ℂ) (a : ℕ) : ℂ :=
  (1 + q) * ∑' m : ℕ, if 0 < m ∧ m % F = a % F then
    (-1 : ℂ) ^ m * w ^ m * complexQBracket q_α (m : ℂ) ^ (-s) else 0

/-- Definitional unfolding of `modifiedPartialZetaSeriesC`. -/
theorem modifiedPartialZetaSeriesC_def (F : ℕ) (q q_α w s : ℂ) (a : ℕ) :
    modifiedPartialZetaSeriesC F q q_α w s a = (1 + q) * ∑' m : ℕ,
      if 0 < m ∧ m % F = a % F then
        (-1 : ℂ) ^ m * w ^ m * complexQBracket q_α (m : ℂ) ^ (-s) else 0 := by rfl

/-- Modulo-$F$ periodicity of `modifiedPartialZetaSeriesC` at `a = 0` vs `a = F`. -/
@[simp] theorem modifiedPartialZetaSeriesC_zero_eq_self (F : ℕ) (q q_α w s : ℂ) :
    modifiedPartialZetaSeriesC F q q_α w s 0 = modifiedPartialZetaSeriesC F q q_α w s F := by
  rw [modifiedPartialZetaSeriesC_def, modifiedPartialZetaSeriesC_def, Nat.zero_mod, Nat.mod_self]

private lemma summable_and_diff_partialZetaSeriesC (F : ℕ) {q_α w : ℂ} (hw : ‖w‖ < 1)
    (hq : ‖q_α‖ < 1) (a : ℕ) :
    (∀ s : ℂ, Summable fun m : ℕ ↦ (if 0 < m ∧ m % F = a % F then (-1 : ℂ) ^ m * w ^ m else 0) *
      complexQBracket q_α (m : ℂ) ^ (-s)) ∧
      Differentiable ℂ fun s : ℂ ↦ ∑' m : ℕ, (if 0 < m ∧ m % F = a % F then
        (-1 : ℂ) ^ m * w ^ m else 0) * complexQBracket q_α (m : ℂ) ^ (-s) := by
  have h1q : 0 < ‖1 - q_α‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hq; exact lt_irrefl 1 hq)
  refine summable_and_diff_coeff_mul_cpow_neg (norm_nonneg w) hw (div_pos (sub_pos.mpr hq) h1q)
    (C := 2 / ‖1 - q_α‖) (fun m ↦ by split_ifs <;> simp) fun m hm ↦ ?_
  have hcond : 0 < m ∧ m % F = a % F := by
    by_contra h; exact hm (ite_eq_right_iff.mpr fun h' ↦ (h h').elim)
  simpa only [complexQBracket_natCast] using norm_qInt_bounds_of_norm_lt_one hq m hcond.1

/-- Absolute summability of `modifiedPartialZetaSeriesC`. -/
theorem summable_modifiedPartialZetaSeriesC (F : ℕ) {q_α w : ℂ} (hw : ‖w‖ < 1)
    (hq : ‖q_α‖ < 1) (s : ℂ) (a : ℕ) :
    Summable fun m : ℕ ↦ if 0 < m ∧ m % F = a % F then
      (-1 : ℂ) ^ m * w ^ m * complexQBracket q_α (m : ℂ) ^ (-s) else 0 :=
  ((summable_and_diff_partialZetaSeriesC F hw hq a).1 s).congr fun m ↦ by split_ifs <;> simp

/-- Entire differentiability of `s ↦ modifiedPartialZetaSeriesC F q q_α w s a`. -/
theorem differentiable_modifiedPartialZetaSeriesC (F : ℕ) (q : ℂ) {q_α w : ℂ} (hw : ‖w‖ < 1)
    (hq : ‖q_α‖ < 1) (a : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ modifiedPartialZetaSeriesC F q q_α w s a) := by
  have hfun : (fun s : ℂ ↦ modifiedPartialZetaSeriesC F q q_α w s a) = fun s ↦ (1 + q) * ∑' m : ℕ,
      (if 0 < m ∧ m % F = a % F then (-1 : ℂ) ^ m * w ^ m else 0) *
        complexQBracket q_α (m : ℂ) ^ (-s) := by
    ext s; rw [modifiedPartialZetaSeriesC_def]; congr 1
    exact tsum_congr fun m ↦ by split_ifs <;> simp
  rw [hfun]; exact (summable_and_diff_partialZetaSeriesC F hw hq a).2.const_mul (1 + q)

private lemma mem_range_emb_of_mod_eq {F a : ℕ} (hF : 0 < F) (haF : a ≤ F)
    {g : ℕ → ℂ} (hg : ∀ m, g m ≠ 0 → 0 < m ∧ m % F = a % F) :
    Function.support g ⊆ Set.range (⟨fun k ↦ a + F * k,
      fun _ _ h ↦ mul_left_cancel₀ hF.ne' (add_left_cancel h)⟩ : ℕ ↪ ℕ) := fun m hm ↦ by
  obtain ⟨hm0, hmod⟩ := hg m (Function.mem_support.mp hm)
  rcases eq_or_lt_of_le haF with rfl | hlt
  · rw [Nat.mod_self] at hmod; have hdvd := Nat.dvd_of_mod_eq_zero hmod
    refine ⟨m / a - 1, ?_⟩; change a + a * (m / a - 1) = m
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_div_cancel' hdvd,
      Nat.add_sub_cancel' (Nat.le_of_dvd hm0 hdvd)]
  · refine ⟨m / F, ?_⟩; change a + F * (m / F) = m
    rw [add_comm, ← hmod.trans (Nat.mod_eq_of_lt hlt), Nat.div_add_mod]

/-- Reduction of `modifiedPartialZetaSeriesC` ($1 \le a \le F$, $F$ odd) to
`modifiedHurwitzZetaSeriesC`. -/
theorem modifiedPartialZetaSeriesC_eq_hurwitzZeta {F a : ℕ} (hF : Odd F) (ha1 : 1 ≤ a)
    (haF : a ≤ F) {q w : ℂ} (hqF : 1 + q ^ F ≠ 0) (hw : ‖w‖ < 1) {q_α : ℝ} (hq_pos : 0 < q_α)
    (hq_lt : q_α < 1) (s : ℂ) :
    modifiedPartialZetaSeriesC F q (q_α : ℂ) w s a =
      ((1 + q) / (1 + q ^ F)) * ((-1 : ℂ) ^ a * w ^ a / (QAnalogue.qInt (q_α : ℂ) F) ^ s) *
        modifiedHurwitzZetaSeriesC (q ^ F) ((q_α : ℂ) ^ F) (w ^ F) s ((a : ℂ) / F) := by
  let emb : ℕ ↪ ℕ :=
    ⟨fun k ↦ a + F * k, fun _ _ h ↦ mul_left_cancel₀ hF.pos.ne' (add_left_cancel h)⟩
  let g : ℕ → ℂ := fun m ↦ if 0 < m ∧ m % F = a % F then
    (-1 : ℂ) ^ m * w ^ m * complexQBracket (q_α : ℂ) (m : ℂ) ^ (-s) else 0
  have hsupp : Function.support g ⊆ Set.range emb :=
    mem_range_emb_of_mod_eq hF.pos haF fun _ hm ↦ by
      by_contra h; exact hm (ite_eq_right_iff.mpr fun h' ↦ (h h').elim)
  have hg_eval : ∀ k : ℕ, g (emb k) = (-1 : ℂ) ^ a * w ^ a * (QAnalogue.qInt (q_α : ℂ) F) ^ (-s) *
      ((-1 : ℂ) ^ k * (w ^ F) ^ k *
        complexQBracket ((q_α : ℂ) ^ F) ((a : ℂ) / F + k) ^ (-s)) := fun k ↦ by
    have hpos : 0 < a + F * k := by omega
    change g (a + F * k) = _; dsimp only [g]
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hpos, by simp [Nat.add_mul_mod_self_left]⟩).elim,
      ← qInt_mul_qBracket_cpow_neg hq_pos hq_lt hF.pos a k hpos s,
      pow_add, pow_mul (-1 : ℂ) F k, hF.neg_one_pow, pow_add, pow_mul w F k]; ring
  rw [modifiedPartialZetaSeriesC_def, modifiedHurwitzZetaSeriesC_eq_tsum,
    ← (Function.Injective.tsum_eq emb.injective hsupp), tsum_congr hg_eval,
    (summable_coset_hurwitz hq_pos hq_lt hF.pos a hw s).tsum_mul_left,
    div_eq_mul_inv ((-1 : ℂ) ^ a * w ^ a), ← Complex.cpow_neg]
  field_simp [hqF]

/-- Negative-integer evaluation of `modifiedPartialZetaSeriesC` ($1 \le a \le F$, $F$ odd). -/
theorem modifiedPartialZetaSeriesC_neg_natCast_eq_eulerPolyC {F a : ℕ} (hF : Odd F)
    (ha1 : 1 ≤ a) (haF : a ≤ F) {q w : ℂ} (hqF : 1 + q ^ F ≠ 0) (hw : ‖w‖ < 1)
    {q_α : ℝ} (hq_pos : 0 < q_α) (hq_lt : q_α < 1) (n : ℕ) :
    modifiedPartialZetaSeriesC F q (q_α : ℂ) w (-(n : ℂ)) a =
      ((1 + q) / (1 + q ^ F)) * (-1 : ℂ) ^ a * w ^ a * (QAnalogue.qInt (q_α : ℂ) F) ^ n *
        modifiedEulerPolyC (q ^ F) ((q_α : ℂ) ^ F) (w ^ F) n ((a : ℂ) / F) := by
  have hwF : ‖w ^ F‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw hF.pos.ne'
  have hqF_lt : q_α ^ F < 1 := pow_lt_one₀ hq_pos.le hq_lt hF.pos.ne'
  rw [modifiedPartialZetaSeriesC_eq_hurwitzZeta hF ha1 haF hqF hw hq_pos hq_lt (-(n : ℂ)),
    modifiedHurwitzZetaSeriesC_neg_natCast_eq_polyC (q ^ F) hwF
      (by rw [← Complex.ofReal_pow]; exact_mod_cast hqF_lt.ne)
      (pow_ne_zero F (by exact_mod_cast hq_pos.ne'))
      (by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq_pos.le]; exact hqF_lt.le)
      n ((a : ℂ) / F),
    Complex.cpow_neg, Complex.cpow_natCast, div_inv_eq_mul]; ring

/-- Decomposition of `modifiedDirichletLFunctionSeriesC` into `modifiedPartialZetaSeriesC` modulo
$F$ when $0 < F$ and $d \mid F$. -/
theorem modifiedDirichletLFunctionSeriesC_eq_sum_partialZeta {d F : ℕ} (hF : 0 < F)
    (hdF : d ∣ F) (χ : DirichletCharacter ℂ d) (q : ℂ) {q_α w : ℂ} (hw : ‖w‖ < 1)
    (hq : ‖q_α‖ < 1) (s : ℂ) :
    modifiedDirichletLFunctionSeriesC χ q q_α w s =
      ∑ a ∈ Finset.range F, χ a * modifiedPartialZetaSeriesC F q q_α w s a ∧
    modifiedDirichletLFunctionSeriesC χ q q_α w s =
      ∑ a ∈ Finset.Icc 1 F, χ a * modifiedPartialZetaSeriesC F q q_α w s a := by
  let term : ℕ → ℂ := fun m ↦
    if 0 < m then (-1 : ℂ) ^ m * w ^ m * χ m * complexQBracket q_α (m : ℂ) ^ (-s) else 0
  have hterm_sum : Summable term := (summable_nat_add_iff 1).mp
    ((summable_modifiedDirichletLFunctionSeriesC χ hw hq s).congr fun m ↦ by
      dsimp only [term]; rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.succ_pos m)).elim,
        Nat.cast_add, Nat.cast_one])
  have hpiece : ∀ a ∈ Finset.range F,
      χ a * (∑' m : ℕ, if 0 < m ∧ m % F = a % F then
          (-1 : ℂ) ^ m * w ^ m * complexQBracket q_α (m : ℂ) ^ (-s) else 0) =
        ∑' m : ℕ, (if m % F = a then term m else 0) := fun a ha ↦ by
    have haF : a % F = a := Nat.mod_eq_of_lt (Finset.mem_range.mp ha)
    rw [← (summable_modifiedPartialZetaSeriesC F hw hq s a).tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    by_cases h1 : 0 < m
    · by_cases h2 : m % F = a
      · have hχ : χ m = χ a := by
          congr 1; exact (ZMod.natCast_eq_natCast_iff m a d).mpr
            (Nat.ModEq.of_dvd hdF (by rw [Nat.ModEq, h2, haF]))
        dsimp only [term]
        rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨h1, by rw [h2, haF]⟩).elim,
          ite_eq_left_iff.mpr fun h ↦ (h h2).elim,
          ite_eq_left_iff.mpr fun h ↦ (h h1).elim, hχ]; ring
      · dsimp only [term]; simp [h2, haF]
    · dsimp only [term]; simp [h1]
  have hpart : ∑' m : ℕ, term m = ∑ a ∈ Finset.range F, ∑' m : ℕ,
      (if m % F = a then term m else 0) := by
    rw [← Summable.tsum_finsetSum fun a _ ↦
      Summable.of_norm_bounded hterm_sum.norm fun m ↦ by split_ifs <;> simp]
    refine tsum_congr fun m ↦ ?_
    rw [Finset.sum_eq_single_of_mem (m % F) (Finset.mem_range.mpr (Nat.mod_lt m hF))]
    · simp
    · intro b _ hb; simp [hb.symm]
  have hrange : modifiedDirichletLFunctionSeriesC χ q q_α w s =
      ∑ a ∈ Finset.range F, χ a * modifiedPartialZetaSeriesC F q q_α w s a := by
    have hL : modifiedDirichletLFunctionSeriesC χ q q_α w s = (1 + q) * ∑' m : ℕ, term m := by
      rw [modifiedDirichletLFunctionSeriesC_def, hterm_sum.tsum_eq_zero_add,
        show term 0 = 0 by simp [term], zero_add]
      congr 1
    rw [hL, hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [modifiedPartialZetaSeriesC_def, mul_left_comm (χ a) (1 + q), hpiece a ha]
  refine ⟨hrange, hrange.trans ?_⟩
  rw [show Finset.range F = insert 0 (Finset.Ico 1 F) by ext; simp; omega,
    show Finset.Icc 1 F = insert F (Finset.Ico 1 F) by ext; simp; omega,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hχF : χ F = χ (0 : ℕ) := by
    congr 1; rw [Nat.cast_zero]; exact (ZMod.natCast_eq_zero_iff F d).mpr hdF
  simp only [Nat.cast_zero, hχF, modifiedPartialZetaSeriesC_zero_eq_self]

end OneVarAndPartialZeta

end Papers.arxiv_1201_5490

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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Contour-Deformed Mellin Continuation of the Polylogarithm

This module develops the contour-deformed Mellin analytic continuation
`mellinPolylogPart z s K` of the polylogarithm $\mathrm{Li}_s(z)$ on
$\mathrm{Re}(s) > -K$ for arbitrary $z \neq 1$ (including $\lVert z \rVert > 1$ and the real branch
cut $(1, \infty)$). When $z \in (1, \infty)$, the integration ray $[0, \infty)$ is deformed into the
open upper half-plane via $\gamma(u) = u + i u / (u + 1)$ so that $1 - z e^{-\gamma(u)}$
approaches the branch cut from the upper half-plane, matching the principal branch convention
`TauCeti.Polylog.polylog 1 z = -Complex.log (1 - z)`.

## Main declarations

- `mellinContour`, `mellinContourDeriv`: contour path and derivative.
- `ozdenMellinKernel`, `ozdenMellinPoly`,
  `ozdenMellinRem`: Mellin generating kernel $z e^{-w} / (1 - z e^{-w})$ and its
  order-$K$ Taylor polynomial and remainder at $0$.
- `mellinPolylogPart`, `mellinPolylogPart_def`: order-$K$ Mellin
  analytic continuation.
- `differentiableOn_mellinPolylogPart`: holomorphy on
  $\{s : \mathbb{C} \mid -K < \mathrm{Re}(s)\}$.
- `mellinPolylogPart_succ_of_re_pos`,
  `mellinPolylogPart_eq_mellinPolylogPart`: step identity and $K$-independence.
- `mellinPolylogPart_eq_tsum_of_norm_lt_one`,
  `continuousOn_mellinPolylogPart_zero_cutCompl`: series identity for $\lVert z \rVert
  < 1$ and $z$-continuity away from $[1, \infty)$ on $\mathrm{Re}(s) > 0$.
- `mellinPolylogPart_neg_nat_eq_iteratedDeriv`,
  `mellinPolylogPart_one_eq_neg_log`: exact evaluations at $s = -n$ ($n < K$) and
  $s = 1$ for all $z \neq 1$.

## Source correspondence (`main.tex`, `arXiv:1201.1315v1`)

- Section 3 (`lines 1244–1285`): contour-deformed Mellin analytic continuation backing
  $\zeta_{\beta, w}^{(h)}(s : k, a, b)$ across all parameters $w \beta^b \neq a^b$.

## Formalization notes

None.
-/

public section

open Complex Filter Finset MeasureTheory Set
open scoped Interval NNReal Topology

namespace Papers.arxiv_1201_1315

section MellinPolylogPart

/-- Deformed integration contour for the Mellin integral of $\mathrm{Li}_s(z)$: for real $z > 1$,
$\gamma(u) = u + i \frac{u}{u + 1}$ bends into the open upper half-plane, matching the principal
logarithm branch convention on the cut; otherwise $\gamma(u) = u$. -/
@[expose] noncomputable def mellinContour (z : ℂ) (u : ℝ) : ℂ :=
  if z.im = 0 ∧ 1 < z.re then (u : ℂ) + Complex.I * ((u / (u + 1) : ℝ) : ℂ)
  else (u : ℂ)

/-- Explicit definitional formula for `mellinContour`. -/
theorem mellinContour_def (z : ℂ) (u : ℝ) :
    mellinContour z u =
      if z.im = 0 ∧ 1 < z.re then (u : ℂ) + Complex.I * ((u / (u + 1) : ℝ) : ℂ)
      else (u : ℂ) := rfl

/-- Derivative $\gamma'(u)$ of `mellinContour z u` with respect to $u \ge 0$. -/
@[expose] noncomputable def mellinContourDeriv (z : ℂ) (u : ℝ) : ℂ :=
  if z.im = 0 ∧ 1 < z.re then 1 + Complex.I * (((u + 1)⁻¹ ^ 2 : ℝ) : ℂ)
  else 1

/-- Explicit definitional formula for `mellinContourDeriv`. -/
theorem mellinContourDeriv_def (z : ℂ) (u : ℝ) :
    mellinContourDeriv z u =
      if z.im = 0 ∧ 1 < z.re then 1 + Complex.I * (((u + 1)⁻¹ ^ 2 : ℝ) : ℂ)
      else 1 := rfl

/-- Mellin generating kernel $K_z(w) = \frac{z e^{-w}}{1 - z e^{-w}}$. -/
@[expose] noncomputable def ozdenMellinKernel (z w : ℂ) : ℂ :=
  z * Complex.exp (-w) / (1 - z * Complex.exp (-w))

/-- Explicit definitional formula for `ozdenMellinKernel`. -/
theorem ozdenMellinKernel_def (z w : ℂ) :
    ozdenMellinKernel z w = z * Complex.exp (-w) / (1 - z * Complex.exp (-w)) := rfl

/-- Order-$K$ Taylor polynomial of `ozdenMellinKernel z` around $0$. -/
@[expose] noncomputable def ozdenMellinPoly (z : ℂ) (K : ℕ) (w : ℂ) : ℂ :=
  ∑ m ∈ Finset.range K, (iteratedDeriv m (ozdenMellinKernel z) 0 / (m.factorial : ℂ)) * w ^ m

/-- Explicit definitional formula for `ozdenMellinPoly`. -/
theorem ozdenMellinPoly_def (z : ℂ) (K : ℕ) (w : ℂ) :
    ozdenMellinPoly z K w =
      ∑ m ∈ Finset.range K,
        (iteratedDeriv m (ozdenMellinKernel z) 0 / (m.factorial : ℂ)) * w ^ m := rfl

/-- Order-$K$ Taylor remainder of `ozdenMellinKernel z` around $0$. -/
@[expose] noncomputable def ozdenMellinRem (z : ℂ) (K : ℕ) (w : ℂ) : ℂ :=
  ozdenMellinKernel z w - ozdenMellinPoly z K w

/-- Explicit definitional formula for `ozdenMellinRem`. -/
theorem ozdenMellinRem_def (z : ℂ) (K : ℕ) (w : ℂ) :
    ozdenMellinRem z K w = ozdenMellinKernel z w - ozdenMellinPoly z K w := rfl

/-- Order-$K$ Mellin analytic continuation of $\mathrm{Li}_s(z)$ on $\mathrm{Re}(s) > -K$ for any
$z \ne 1$, with the Gamma-function poles at $s = 0, -1, \dots, -(K - 1)$ analytically canceled. -/
@[expose] noncomputable def mellinPolylogPart (z s : ℂ) (K : ℕ) : ℂ :=
  (Complex.Gamma s)⁻¹ *
      (∫ u in Set.Ioc (0 : ℝ) 1, ozdenMellinRem z K (mellinContour z u) *
        (mellinContour z u) ^ (s - 1) * mellinContourDeriv z u) +
    (∑ m ∈ Finset.range K, (iteratedDeriv m (ozdenMellinKernel z) 0 / (m.factorial : ℂ)) *
      (mellinContour z 1) ^ (s + (m : ℂ)) *
      (∏ i ∈ Finset.range m, (s + (i : ℂ))) * (Complex.Gamma (s + (m : ℂ) + 1))⁻¹) +
    (Complex.Gamma s)⁻¹ *
      (∫ u in Set.Ioi (1 : ℝ), ozdenMellinKernel z (mellinContour z u) *
        (mellinContour z u) ^ (s - 1) * mellinContourDeriv z u)

/-- Explicit definitional formula for `mellinPolylogPart`. -/
theorem mellinPolylogPart_def (z s : ℂ) (K : ℕ) :
    mellinPolylogPart z s K =
      (Complex.Gamma s)⁻¹ *
          (∫ u in Set.Ioc (0 : ℝ) 1, ozdenMellinRem z K (mellinContour z u) *
            (mellinContour z u) ^ (s - 1) * mellinContourDeriv z u) +
        (∑ m ∈ Finset.range K, (iteratedDeriv m (ozdenMellinKernel z) 0 / (m.factorial : ℂ)) *
          (mellinContour z 1) ^ (s + (m : ℂ)) *
          (∏ i ∈ Finset.range m, (s + (i : ℂ))) * (Complex.Gamma (s + (m : ℂ) + 1))⁻¹) +
        (Complex.Gamma s)⁻¹ *
          (∫ u in Set.Ioi (1 : ℝ), ozdenMellinKernel z (mellinContour z u) *
            (mellinContour z u) ^ (s - 1) * mellinContourDeriv z u) := rfl

private lemma mellinContour_of_not (z : ℂ) (h : ¬(z.im = 0 ∧ 1 < z.re)) (u : ℝ) :
    mellinContour z u = (u : ℂ) := ite_eq_right h

private lemma mellinContourDeriv_of_not (z : ℂ) (h : ¬(z.im = 0 ∧ 1 < z.re)) (u : ℝ) :
    mellinContourDeriv z u = 1 := ite_eq_right h

private lemma mellinContour_zero (z : ℂ) : mellinContour z 0 = 0 := by
  by_cases h : z.im = 0 ∧ 1 < z.re <;> simp [mellinContour, h]

private lemma mellinContour_re (z : ℂ) (u : ℝ) : (mellinContour z u).re = u := by
  by_cases h : z.im = 0 ∧ 1 < z.re
  · rw [mellinContour, ite_eq_left h, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
  · rw [mellinContour_of_not z h, Complex.ofReal_re]

private lemma mellinContour_ne_zero {z : ℂ} {u : ℝ} (hu : 0 < u) :
    mellinContour z u ≠ 0 := fun h0 ↦ by
  have hr := congr_arg Complex.re h0
  rw [mellinContour_re, zero_re] at hr; linarith

private lemma mellinContour_mem_slitPlane {z : ℂ} {u : ℝ} (hu : 0 < u) :
    mellinContour z u ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (by rw [mellinContour_re]; exact hu))

private lemma le_norm_mellinContour {z : ℂ} {u : ℝ} (hu : 0 ≤ u) :
    u ≤ ‖mellinContour z u‖ := by
  calc u = |(mellinContour z u).re| := by rw [mellinContour_re, abs_of_nonneg hu]
    _ ≤ ‖mellinContour z u‖ := Complex.abs_re_le_norm _

private lemma norm_mellinContour_le {z : ℂ} {u : ℝ} (hu : 0 ≤ u) :
    ‖mellinContour z u‖ ≤ 2 * u := by
  by_cases h : z.im = 0 ∧ 1 < z.re
  · rw [mellinContour, ite_eq_left h]
    have hdiv : u / (u + 1) ≤ u := div_le_self hu (by linarith)
    calc ‖(u : ℂ) + Complex.I * ((u / (u + 1) : ℝ) : ℂ)‖
        ≤ ‖(u : ℂ)‖ + ‖Complex.I * ((u / (u + 1) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = u + u / (u + 1) := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hu, Real.norm_of_nonneg (div_nonneg hu (by linarith))]
      _ ≤ 2 * u := by linarith
  · rw [mellinContour_of_not z h, Complex.norm_real, Real.norm_of_nonneg hu]; linarith

private lemma norm_mellinContourDeriv_le (z : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖mellinContourDeriv z u‖ ≤ 2 := by
  by_cases h : z.im = 0 ∧ 1 < z.re
  · rw [mellinContourDeriv, ite_eq_left h]
    have hsq : (u + 1)⁻¹ ^ 2 ≤ 1 := by
      have : (u + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ u + 1)]
    calc ‖(1 : ℂ) + Complex.I * (((u + 1)⁻¹ ^ 2 : ℝ) : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (((u + 1)⁻¹ ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = 1 + (u + 1)⁻¹ ^ 2 := by
          rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ 2 := by linarith
  · rw [mellinContourDeriv_of_not z h, norm_one]; norm_num

private lemma hasDerivAt_mellinContour (z : ℂ) {u : ℝ} (hu : -1 < u) :
    HasDerivAt (mellinContour z) (mellinContourDeriv z u) u := by
  by_cases h : z.im = 0 ∧ 1 < z.re
  · have hfn : mellinContour z = fun t : ℝ ↦ (t : ℂ) + Complex.I * ((t / (t + 1) : ℝ) : ℂ) :=
      funext fun _ ↦ ite_eq_left h
    rw [hfn, mellinContourDeriv, ite_eq_left h]
    have hu1 : u + 1 ≠ 0 := by linarith
    have hd_real : HasDerivAt (fun t : ℝ ↦ t / (t + 1)) ((u + 1)⁻¹ ^ 2) u := by
      refine ((hasDerivAt_id u).div ((hasDerivAt_id u).add_const 1) hu1).congr_deriv ?_
      dsimp; field_simp [hu1]; ring
    exact ((hasDerivAt_id u).ofReal_comp).add (hd_real.ofReal_comp.const_mul Complex.I)
  · have hfn : mellinContour z = fun t : ℝ ↦ (t : ℂ) := funext fun _ ↦ ite_eq_right h
    rw [hfn, mellinContourDeriv_of_not z h]
    exact (hasDerivAt_id u).ofReal_comp

private lemma continuousOn_mellinContour (z : ℂ) :
    ContinuousOn (mellinContour z) (Set.Ici 0) := fun u hu ↦
  (hasDerivAt_mellinContour z (by linarith [Set.mem_Ici.mp hu])).continuousAt.continuousWithinAt

private lemma continuousOn_mellinContourDeriv (z : ℂ) :
    ContinuousOn (mellinContourDeriv z) (Set.Ici 0) := by
  by_cases h : z.im = 0 ∧ 1 < z.re
  · have hfn : mellinContourDeriv z =
        fun t : ℝ ↦ 1 + Complex.I * (((t + 1)⁻¹ ^ 2 : ℝ) : ℂ) := funext fun _ ↦ ite_eq_left h
    rw [hfn]
    refine continuousOn_const.add (continuousOn_const.mul (continuous_ofReal.comp_continuousOn ?_))
    exact ((continuousOn_id.add continuousOn_const).inv₀ fun u hu ↦
      by simp only [Pi.add_apply, id_eq]; linarith [Set.mem_Ici.mp hu]).pow 2
  · have hfn : mellinContourDeriv z = fun _ ↦ 1 := funext fun _ ↦ ite_eq_right h
    rw [hfn]; exact continuousOn_const

private lemma abs_arg_mellinContour_le (z : ℂ) {u : ℝ} (hu : 0 < u) :
    |(mellinContour z u).arg| ≤ Real.pi / 2 :=
  (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [mellinContour_re]; exact hu))).le

private lemma norm_mellinContour_cpow_le (z w : ℂ) {u : ℝ} (hu : 0 < u) :
    ‖(mellinContour z u) ^ w‖ ≤ Real.exp ((Real.pi / 2) * |w.im|) * ‖mellinContour z u‖ ^ w.re := by
  rw [norm_cpow_of_ne_zero (mellinContour_ne_zero hu), div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (Real.rpow_nonneg (norm_nonneg _) _)
  calc -((mellinContour z u).arg * w.im)
      ≤ |-((mellinContour z u).arg * w.im)| := le_abs_self _
    _ = |(mellinContour z u).arg| * |w.im| := by rw [abs_neg, abs_mul]
    _ ≤ (Real.pi / 2) * |w.im| :=
        mul_le_mul_of_nonneg_right (abs_arg_mellinContour_le z hu) (abs_nonneg _)

private lemma norm_log_mellinContour_le_of_add {w : ℂ} :
    ‖Complex.log w‖ ≤ |Real.log ‖w‖| + |w.arg| := by
  rw [Complex.log]
  exact (norm_add_le _ _).trans <| by
    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs]

private lemma norm_log_mellinContour_Ioc_le (z : ℂ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    1 + ‖Complex.log (mellinContour z u)‖ ≤
      (1 + Real.log 2 + Real.pi / 2 + 1 / ε) * u ^ (-ε) := by
  have hu_le : u ≤ ‖mellinContour z u‖ := le_norm_mellinContour hu0.le
  have hlog_neg : -Real.log ‖mellinContour z u‖ ≤ -Real.log u :=
    neg_le_neg (Real.log_le_log hu0 hu_le)
  have hlog_pos : Real.log ‖mellinContour z u‖ ≤ Real.log 2 :=
    Real.log_le_log (lt_of_lt_of_le hu0 hu_le) ((norm_mellinContour_le hu0.le).trans (by linarith))
  have hneg_log_u : -Real.log u ≤ (1 / ε) * u ^ (-ε) := by
    have hpow : Real.log (u ^ (-ε)) = (-ε) * Real.log u := Real.log_rpow hu0 (-ε)
    have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 (-ε))
    have h1 : ε * (-Real.log u) ≤ u ^ (-ε) := by linarith
    calc -Real.log u = (1 / ε) * (ε * (-Real.log u)) := by field_simp [hε.ne']
      _ ≤ (1 / ε) * u ^ (-ε) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have habs_log : |Real.log ‖mellinContour z u‖| ≤ Real.log 2 + (1 / ε) * u ^ (-ε) :=
    abs_le.mpr ⟨by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],
      by linarith [(by positivity : 0 ≤ (1 / ε) * u ^ (-ε))]⟩
  have h1_le : (1 : ℝ) ≤ u ^ (-ε) := by
    rw [Real.rpow_neg hu0.le, one_le_inv₀ (Real.rpow_pos_of_pos hu0 ε)]
    exact Real.rpow_le_one hu0.le hu1 hε.le
  calc 1 + ‖Complex.log (mellinContour z u)‖
      ≤ 1 + (Real.log 2 + (1 / ε) * u ^ (-ε)) + Real.pi / 2 := by
        linarith [habs_log, abs_arg_mellinContour_le z hu0,
          norm_log_mellinContour_le_of_add (w := mellinContour z u)]
    _ = (1 + Real.log 2 + Real.pi / 2) * 1 + (1 / ε) * u ^ (-ε) := by ring
    _ ≤ (1 + Real.log 2 + Real.pi / 2) * u ^ (-ε) + (1 / ε) * u ^ (-ε) := by gcongr
    _ = (1 + Real.log 2 + Real.pi / 2 + 1 / ε) * u ^ (-ε) := by ring

private lemma norm_log_mellinContour_Ioi_le (z : ℂ) {u : ℝ} (hu : 1 ≤ u) :
    1 + ‖Complex.log (mellinContour z u)‖ ≤ (3 + Real.pi / 2) * u := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hu_le : u ≤ ‖mellinContour z u‖ := le_norm_mellinContour hu0.le
  have hlog_nn : 0 ≤ Real.log ‖mellinContour z u‖ := Real.log_nonneg (le_trans hu hu_le)
  have hlog_le : Real.log ‖mellinContour z u‖ ≤ 2 * u :=
    (Real.log_le_log (lt_of_lt_of_le hu0 hu_le) (norm_mellinContour_le hu0.le)).trans
      ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
  have habs_eq : |Real.log ‖mellinContour z u‖| = Real.log ‖mellinContour z u‖ :=
    abs_of_nonneg hlog_nn
  calc 1 + ‖Complex.log (mellinContour z u)‖
      ≤ 1 + 2 * u + Real.pi / 2 := by
        linarith [norm_log_mellinContour_le_of_add (w := mellinContour z u), habs_eq, hlog_le,
          abs_arg_mellinContour_le z hu0]
    _ ≤ (3 + Real.pi / 2) * u := by nlinarith [Real.pi_pos]

private lemma norm_mellinContour_rpow_Ioc_le {z : ℂ} {u a σ R : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hlo : σ ≤ a) (hhi : a ≤ R) :
    ‖mellinContour z u‖ ^ a ≤ 2 ^ max R 0 * u ^ min σ 0 := by
  have h2pos : (1 : ℝ) ≤ 2 ^ max R 0 := Real.one_le_rpow (by norm_num) (le_max_right _ _)
  have hu_le : 1 ≤ u ^ min σ 0 := by
    rw [← Real.one_rpow (min σ 0)]
    exact Real.rpow_le_rpow_of_nonpos hu0 hu1 (min_le_right _ _)
  by_cases ha : 0 ≤ a
  · calc ‖mellinContour z u‖ ^ a
        ≤ 2 ^ a := Real.rpow_le_rpow (norm_nonneg _)
            ((norm_mellinContour_le hu0.le).trans (by linarith)) ha
      _ ≤ 2 ^ max R 0 :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (hhi.trans (le_max_left _ _))
      _ ≤ 2 ^ max R 0 * u ^ min σ 0 := le_mul_of_one_le_right (by positivity) hu_le
  · calc ‖mellinContour z u‖ ^ a
        ≤ u ^ a := Real.rpow_le_rpow_of_nonpos hu0 (le_norm_mellinContour hu0.le) (not_le.mp ha).le
      _ ≤ u ^ min σ 0 :=
          Real.rpow_le_rpow_of_exponent_ge hu0 hu1 ((min_le_left _ _).trans hlo)
      _ ≤ 2 ^ max R 0 * u ^ min σ 0 := le_mul_of_one_le_left (by positivity) h2pos

private lemma ozdenMellinKernel_denom_pos_cut {z : ℂ} (hz : z.im = 0 ∧ 1 < z.re)
    {u : ℝ} (hu : 0 < u) :
    0 < (1 - z * Complex.exp (-mellinContour z u)).im := by
  let θ : ℝ := u / (u + 1)
  have hθ0 : 0 < θ := div_pos hu (by positivity)
  have hθpi : θ < Real.pi :=
    ((div_lt_one (by positivity : 0 < u + 1)).mpr (by linarith)).trans
      (by linarith [Real.two_le_pi])
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hcongr : -mellinContour z u = ((-u : ℝ) : ℂ) + (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [mellinContour, ite_eq_left hz]; push_cast [θ]; ring
  have him : (1 - z * Complex.exp (-mellinContour z u)).im =
      z.re * Real.exp (-u) * Real.sin θ := by
    rw [hcongr, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
    simp only [sub_im, one_im, mul_im, add_im, ofReal_im, mul_re, ofReal_re, I_re, I_im, mul_zero,
      sub_zero, hz.1, zero_mul, Real.sin_neg, Real.cos_neg]; ring
  rw [him]; exact mul_pos (mul_pos (by linarith [hz.2]) (Real.exp_pos (-u))) hsin

private lemma ozdenMellinKernel_denom_mem_slitPlane {z : ℂ} (hz1 : z ≠ 1) {u : ℝ} (hu : 0 < u) :
    1 - z * Complex.exp (-mellinContour z u) ∈ slitPlane := by
  by_cases hcut : z.im = 0 ∧ 1 < z.re
  · exact mem_slitPlane_iff.mpr (Or.inr (ozdenMellinKernel_denom_pos_cut hcut hu).ne')
  · have hU : ¬(z.im = 0 ∧ 1 ≤ z.re) := fun ⟨hi, hr⟩ ↦
      hcut ⟨hi, hr.lt_of_ne (fun hre ↦ hz1 (Complex.ext hre.symm hi))⟩
    rw [mellinContour_of_not z hcut]
    by_contra hmem
    rw [mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hmem
    have hexp_c : Complex.exp (-(u : ℂ)) = ((Real.exp (-u) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, Complex.ofReal_exp]
    rw [hexp_c] at hmem
    have hre : z.re * Real.exp (-u) ≥ 1 := by
      simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at hmem
      linarith [hmem.1]
    have him : z.im * Real.exp (-u) = 0 := by
      simp only [sub_im, one_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_sub]
        at hmem
      linarith [hmem.2]
    exact hU ⟨(mul_eq_zero.mp him).resolve_right (Real.exp_pos (-u)).ne',
      by nlinarith [Real.exp_pos (-u), Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]⟩

private lemma ozdenMellinKernel_denom_ne_zero {z : ℂ} (hz1 : z ≠ 1) {u : ℝ} (hu : 0 ≤ u) :
    1 - z * Complex.exp (-mellinContour z u) ≠ 0 := by
  rcases hu.eq_or_lt with rfl | hu0
  · simp [mellinContour_zero, sub_ne_zero, hz1.symm]
  · exact slitPlane_ne_zero (ozdenMellinKernel_denom_mem_slitPlane hz1 hu0)

private lemma continuousOn_ozdenMellinKernel_contour {z : ℂ} (hz1 : z ≠ 1) :
    ContinuousOn (fun u : ℝ ↦ ozdenMellinKernel z (mellinContour z u)) (Set.Ici 0) :=
  ContinuousOn.div (continuousOn_const.mul ((continuousOn_mellinContour z).neg.cexp))
    (continuousOn_const.sub (continuousOn_const.mul ((continuousOn_mellinContour z).neg.cexp)))
    fun _u hu ↦ ozdenMellinKernel_denom_ne_zero hz1 (Set.mem_Ici.mp hu)

private lemma continuousOn_ozdenMellinRem_contour {z : ℂ} (hz1 : z ≠ 1) (K : ℕ) :
    ContinuousOn (fun u : ℝ ↦ ozdenMellinRem z K (mellinContour z u)) (Set.Ici 0) :=
  (continuousOn_ozdenMellinKernel_contour hz1).sub
    (continuousOn_finsetSum _ fun _ _ ↦ continuousOn_const.mul
      ((continuousOn_mellinContour z).pow _))

private lemma one_sub_norm_ge_half_of_log_le {w : ℂ} {B u : ℝ} (hw : ‖w‖ ≤ B)
    (hlog : Real.log (2 * B + 1) ≤ u) {γ_re : ℝ} (hγ : γ_re = u) :
    ‖w * Complex.exp (-γ_re)‖ ≤ B * Real.exp (-u) ∧
      1 / 2 ≤ ‖1 - w * Complex.exp (-γ_re)‖ := by
  have h2b : 2 * B + 1 ≤ Real.exp u := by
    rw [← Real.exp_log (by linarith [norm_nonneg w] : 0 < 2 * B + 1)]
    exact Real.exp_le_exp.mpr hlog
  have hnorm : ‖w * Complex.exp (-γ_re)‖ ≤ B * Real.exp (-u) := by
    rw [norm_mul, Complex.norm_exp, neg_re, ofReal_re, hγ]
    exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
  have hhalf : ‖w * Complex.exp (-γ_re)‖ ≤ 1 / 2 := hnorm.trans <| by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u)]; linarith [norm_nonneg w]
  have htri := norm_add_le (1 - w * Complex.exp (-γ_re)) (w * Complex.exp (-γ_re))
  rw [sub_add_cancel, norm_one] at htri
  exact ⟨hnorm, by linarith⟩

private lemma ozdenMellinKernel_exp_bound {z : ℂ} (hz1 : z ≠ 1) :
    ∃ C ≥ 0, ∀ u : ℝ, 0 ≤ u →
      ‖ozdenMellinKernel z (mellinContour z u)‖ ≤ C * Real.exp (-u) := by
  let T : ℝ := max 1 (Real.log (2 * ‖z‖ + 1))
  have hcont : ContinuousOn (fun u : ℝ ↦ ‖ozdenMellinKernel z (mellinContour z u)‖ * Real.exp u)
      (Set.Icc 0 T) :=
    ((continuousOn_ozdenMellinKernel_contour hz1).mono Set.Icc_subset_Ici_self).norm.mul
      (continuous_id.rexp.continuousOn)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M (2 * ‖z‖), le_trans (by positivity) (le_max_right _ _), fun u hu ↦ ?_⟩
  by_cases huT : u ≤ T
  · have hM_u := hM u ⟨hu, huT⟩
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos u).le)] at hM_u
    exact (by rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos u)]; exact hM_u :
        _ ≤ M * Real.exp (-u)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hlog_le : Real.log (2 * ‖z‖ + 1) ≤ u := (le_max_right _ _).trans (not_le.mp huT).le
    have h2z : 2 * ‖z‖ + 1 ≤ Real.exp u := by
      rw [← Real.exp_log (by positivity : 0 < 2 * ‖z‖ + 1)]; exact Real.exp_le_exp.mpr hlog_le
    have hexp : ‖z * Complex.exp (-mellinContour z u)‖ = ‖z‖ * Real.exp (-u) := by
      rw [norm_mul, Complex.norm_exp, neg_re, mellinContour_re]
    have hhalf : ‖z * Complex.exp (-mellinContour z u)‖ ≤ 1 / 2 := by
      rw [hexp, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u)]; linarith
    have htri := norm_add_le (1 - z * Complex.exp (-mellinContour z u))
      (z * Complex.exp (-mellinContour z u))
    rw [sub_add_cancel, norm_one] at htri
    have hle : ‖ozdenMellinKernel z (mellinContour z u)‖ ≤ (2 * ‖z‖) * Real.exp (-u) := by
      rw [ozdenMellinKernel, norm_div, hexp, div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (norm_nonneg z) (Real.exp_pos (-u)).le]
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

private lemma exists_ozdenMellinRem_bound {z : ℂ} (hz1 : z ≠ 1) (K : ℕ) :
    ∃ B ≥ 0, ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      ‖ozdenMellinRem z K (mellinContour z u)‖ ≤ B * ‖mellinContour z u‖ ^ K := by
  have h0 : 1 - z * Complex.exp (-0) ≠ 0 := by simpa [sub_ne_zero] using hz1.symm
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp
    (((by fun_prop : Continuous fun w : ℂ ↦ 1 - z * Complex.exp (-w)).continuousAt).eventually_ne
      h0)
  let R' : ℝ := R / 2; have hR' : 0 < R' := half_pos hR
  let R'nn : ℝ≥0 := ⟨R', hR'.le⟩; have hR'nn : (0 : ℝ≥0) < R'nn := hR'
  have hd_cb : DifferentiableOn ℂ (ozdenMellinKernel z) (Metric.closedBall 0 R') :=
    DifferentiableOn.div (by fun_prop) (by fun_prop) fun w hw ↦
      hball (Metric.closedBall_subset_ball (by dsimp [R']; linarith) hw)
  let r : ℝ := R' / 2; have hr : 0 < r := half_pos hR'
  let rnn : ℝ≥0 := ⟨r, hr.le⟩
  have hrR' : (rnn : ENNReal) < (R'nn : ENNReal) :=
    ENNReal.coe_lt_coe.mpr (by exact_mod_cast (by dsimp [r]; linarith : r < R'))
  have hp := hd_cb.hasFPowerSeriesOnBall hR'nn
  obtain ⟨a, ha, C, hC, happrox⟩ := hp.uniform_geometric_approx' (r' := rnn) hrR'
  have hps_eq : ∀ w : ℂ, (cauchyPowerSeries (ozdenMellinKernel z) 0 R'nn).partialSum K w =
      ozdenMellinPoly z K w := fun w ↦ by
    simp only [FormalMultilinearSeries.partialSum, ozdenMellinPoly]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfac := hp.factorial_smul 1 m
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, prod_const_one, one_smul, nsmul_eq_mul]
      at hfac
    have hone : cauchyPowerSeries (ozdenMellinKernel z) 0 R'nn m (fun _ ↦ (1 : ℂ)) =
        iteratedDeriv m (ozdenMellinKernel z) 0 / (m.factorial : ℂ) := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), mul_comm]; exact hfac
    rw [show (fun _ : Fin m ↦ w) = fun _ : Fin m ↦ w • (1 : ℂ) by ext; simp,
      (cauchyPowerSeries (ozdenMellinKernel z) 0 R'nn m).map_smul_univ]
    simp [hone, mul_comm]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_ozdenMellinRem_contour hz1 K).mono Set.Icc_subset_Ici_self)
  refine ⟨max (C * r⁻¹ ^ K) (max M 0 * r⁻¹ ^ K), by positivity, fun u hu ↦ ?_⟩
  by_cases hur : ‖mellinContour z u‖ < r
  · have hap := happrox (mellinContour z u) (by
      change ‖mellinContour z u‖ < (rnn : ℝ) at hur
      simpa [Metric.mem_ball, dist_zero_right] using hur) K
    rw [zero_add, hps_eq] at hap
    have hle : C * (a * (‖mellinContour z u‖ / r)) ^ K ≤
        (C * r⁻¹ ^ K) * ‖mellinContour z u‖ ^ K := by
      have ha1 : a * (‖mellinContour z u‖ / r) ≤ ‖mellinContour z u‖ * r⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (by positivity) ha.2.le
      calc C * (a * (‖mellinContour z u‖ / r)) ^ K
          ≤ C * (‖mellinContour z u‖ * r⁻¹) ^ K :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (mul_nonneg ha.1.le (by positivity)) ha1 K) hC.le
        _ = (C * r⁻¹ ^ K) * ‖mellinContour z u‖ ^ K := by rw [mul_pow]; ring
    exact hap.trans (hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hru : r ≤ ‖mellinContour z u‖ := not_lt.mp hur
    have h1 : 1 ≤ (r⁻¹ * ‖mellinContour z u‖) ^ K :=
      one_le_pow₀ (by rw [inv_mul_eq_div, one_le_div hr]; exact hru)
    have hle : ‖ozdenMellinRem z K (mellinContour z u)‖ ≤
        (max M 0 * r⁻¹ ^ K) * ‖mellinContour z u‖ ^ K := by
      calc ‖ozdenMellinRem z K (mellinContour z u)‖
          ≤ max M 0 := (hM u ⟨hu.1.le, hu.2⟩).trans (le_max_left _ _)
        _ ≤ max M 0 * (r⁻¹ * ‖mellinContour z u‖) ^ K :=
            le_mul_of_one_le_right (le_max_right _ _) h1
        _ = (max M 0 * r⁻¹ ^ K) * ‖mellinContour z u‖ ^ K := by rw [mul_pow]; ring
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma continuousWithinAt_mellinContour_cpow {z : ℂ} {S : Set ℝ} {u : ℝ} (hu : 0 < u)
    (hS : u ∈ S) (hcont : ContinuousOn (mellinContour z) S) (w : ℂ) :
    ContinuousWithinAt (fun v : ℝ ↦ (mellinContour z v) ^ w) S u :=
  (continuousAt_cpow_const (mellinContour_mem_slitPlane hu)).comp_continuousWithinAt (hcont u hS)

private lemma differentiableOn_mellin_integral {S : Set ℝ} (hS_meas : MeasurableSet S)
    {γ γ' g : ℝ → ℂ} (hγ_cont : ContinuousOn γ S) (hγ'_cont : ContinuousOn γ' S)
    (hg_cont : ContinuousOn g S) (hγ_pos : ∀ u ∈ S, 0 < (γ u).re) {Ω : Set ℂ}
    (hΩ : ∀ s₀ ∈ Ω, ∃ δ > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound S volume ∧
      (∀ u ∈ S, ‖g u * γ u ^ (s₀ - 1) * γ' u‖ ≤ bound u) ∧
      (∀ u ∈ S, ∀ s ∈ Metric.ball s₀ δ,
        ‖g u * (Complex.log (γ u) * γ u ^ (s - 1)) * γ' u‖ ≤ bound u)) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∫ u in S, g u * γ u ^ (s - 1) * γ' u) Ω := by
  intro s₀ hs₀
  obtain ⟨δ, hδ, bound, hbound_int, hF₀_bd, hF'_bd⟩ := hΩ s₀ hs₀
  have hγ_slit : ∀ u ∈ S, γ u ∈ slitPlane := fun u hu ↦ mem_slitPlane_iff.mpr (Or.inl (hγ_pos u hu))
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable
      (fun u : ℝ ↦ g u * γ u ^ (s - 1) * γ' u) (volume.restrict S) :=
    Filter.Eventually.of_forall fun s ↦ ContinuousOn.aestronglyMeasurable (fun u hu ↦
      ((hg_cont u hu).mul ((continuousAt_cpow_const (hγ_slit u hu)).comp_continuousWithinAt
        (hγ_cont u hu))).mul (hγ'_cont u hu)) hS_meas
  have hF_int : Integrable (fun u : ℝ ↦ g u * γ u ^ (s₀ - 1) * γ' u) (volume.restrict S) :=
    hbound_int.mono' hF_meas.self_of_nhds ((ae_restrict_mem hS_meas).mono hF₀_bd)
  have hF'_meas : AEStronglyMeasurable
      (fun u : ℝ ↦ g u * (Complex.log (γ u) * γ u ^ (s₀ - 1)) * γ' u) (volume.restrict S) :=
    ContinuousOn.aestronglyMeasurable (fun u hu ↦
      ((hg_cont u hu).mul (((continuousAt_clog (hγ_slit u hu)).comp_continuousWithinAt
        (hγ_cont u hu)).mul ((continuousAt_cpow_const (hγ_slit u hu)).comp_continuousWithinAt
        (hγ_cont u hu)))).mul (hγ'_cont u hu)) hS_meas
  have hderiv : ∀ᵐ u : ℝ ∂(volume.restrict S), ∀ s ∈ Metric.ball s₀ δ,
      HasDerivAt (fun w : ℂ ↦ g u * γ u ^ (w - 1) * γ' u)
        (g u * (Complex.log (γ u) * γ u ^ (s - 1)) * γ' u) s :=
    (ae_restrict_mem hS_meas).mono fun u hu s _ ↦ by
      have hc := (((hasDerivAt_id s).sub_const 1).const_cpow
        (.inl (slitPlane_ne_zero (hγ_slit u hu)))).const_mul (g u) |>.mul_const (γ' u)
      refine hc.congr_deriv ?_; simp only [id_eq]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ) hF_meas
    hF_int hF'_meas ((ae_restrict_mem hS_meas).mono hF'_bd) hbound_int hderiv).2.differentiableAt
    |>.differentiableWithinAt

private lemma norm_sub_ball_le {s s₀ : ℂ} {δ : ℝ} (hs : s ∈ Metric.ball s₀ δ) :
    |s.re - s₀.re| < δ ∧ ‖s‖ ≤ ‖s₀‖ + δ := by
  have hdist : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
  have htri : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by simpa using norm_add_le (s - s₀) s₀
  exact ⟨(Complex.abs_re_le_norm _).trans_lt hdist, by linarith⟩

private lemma differentiableOn_mellin_Ioc_part {z : ℂ} (hz1 : z ≠ 1) (K : ℕ) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∫ u in Set.Ioc (0 : ℝ) 1,
      ozdenMellinRem z K (mellinContour z u) * (mellinContour z u) ^ (s - 1) *
        mellinContourDeriv z u) {s : ℂ | -(K : ℝ) < s.re} := by
  obtain ⟨B, hB, hrem⟩ := exists_ozdenMellinRem_bound hz1 K
  refine differentiableOn_mellin_integral measurableSet_Ioc
    ((continuousOn_mellinContour z).mono (fun _ hu ↦ hu.1.le))
    ((continuousOn_mellinContourDeriv z).mono (fun _ hu ↦ hu.1.le))
    ((continuousOn_ozdenMellinRem_contour hz1 K).mono (fun _ hu ↦ hu.1.le))
    (fun u hu ↦ by rw [mellinContour_re]; exact hu.1) fun s₀ hs₀ ↦ ?_
  change -(K : ℝ) < s₀.re at hs₀
  let σ : ℝ := (s₀.re - (K : ℝ)) / 2
  let δ : ℝ := min ((s₀.re - σ) / 2) 1
  let R : ℝ := ‖s₀‖ + 1
  let ε : ℝ := min ((σ + (K : ℝ)) / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by dsimp [σ]; linarith) zero_lt_one
  have hε : 0 < ε := lt_min (by dsimp [σ]; linarith) (by norm_num)
  have hexp_gt : -1 < min (σ + (K : ℝ) - 1) 0 - ε := by
    have h1 : ε ≤ (σ + (K : ℝ)) / 2 := min_le_left _ _
    have h2 : ε ≤ 1 / 2 := min_le_right _ _
    rcases le_total (σ + (K : ℝ) - 1) 0 with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  let C_bd : ℝ := 2 * B * Real.exp ((Real.pi / 2) * (R + 1)) * 2 ^ max (R + (K : ℝ) - 1) 0 *
    (1 + Real.log 2 + Real.pi / 2 + 1 / ε)
  have hbound_int : IntegrableOn (fun u : ℝ ↦ C_bd * u ^ (min (σ + (K : ℝ) - 1) 0 - ε))
      (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegral.intervalIntegrable_rpow' hexp_gt).const_mul C_bd)
  have hmain : ∀ s ∈ Metric.ball s₀ δ, ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (1 + ‖Complex.log (mellinContour z u)‖) *
        ‖ozdenMellinRem z K (mellinContour z u) * (mellinContour z u) ^ (s - 1) *
          mellinContourDeriv z u‖ ≤ C_bd * u ^ (min (σ + (K : ℝ) - 1) 0 - ε) := fun s hs u hu ↦ by
    obtain ⟨hre_sub, hs_norm⟩ := norm_sub_ball_le hs
    have hs_normR : ‖s‖ ≤ R :=
      hs_norm.trans (by dsimp [R]; linarith [min_le_right ((s₀.re - σ) / 2) 1])
    have hs_re_lo : σ + (K : ℝ) - 1 ≤ s.re + (K : ℝ) - 1 := by
      linarith [(abs_lt.mp hre_sub).1, (min_le_left ((s₀.re - σ) / 2) 1 : δ ≤ (s₀.re - σ) / 2)]
    have hsim_le : |(s - 1).im| ≤ R + 1 := by
      rw [Complex.sub_im, Complex.one_im, sub_zero]
      exact (Complex.abs_im_le_norm s).trans (by linarith)
    have hcp : ‖(mellinContour z u) ^ (s - 1)‖ ≤
        Real.exp ((Real.pi / 2) * (R + 1)) * ‖mellinContour z u‖ ^ (s.re - 1) := by
      refine (norm_mellinContour_cpow_le z (s - 1) hu.1).trans ?_
      rw [Complex.sub_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsim_le (by positivity)))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hcomb : ‖mellinContour z u‖ ^ K * ‖mellinContour z u‖ ^ (s.re - 1) =
        ‖mellinContour z u‖ ^ (s.re + (K : ℝ) - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr (mellinContour_ne_zero hu.1))]
      congr 1; ring
    have hs_re_hi : s.re + (K : ℝ) - 1 ≤ R + (K : ℝ) - 1 := by
      linarith [Complex.re_le_norm s]
    have hrpow := norm_mellinContour_rpow_Ioc_le (z := z) hu.1 hu.2 hs_re_lo hs_re_hi
    have hsub_rpow : u ^ min (σ + (K : ℝ) - 1) 0 * u ^ (-ε) =
        u ^ (min (σ + (K : ℝ) - 1) 0 - ε) := by rw [← Real.rpow_add hu.1]; ring_nf
    calc (1 + ‖Complex.log (mellinContour z u)‖) *
          ‖ozdenMellinRem z K (mellinContour z u) * (mellinContour z u) ^ (s - 1) *
            mellinContourDeriv z u‖
        = (1 + ‖Complex.log (mellinContour z u)‖) *
            (‖ozdenMellinRem z K (mellinContour z u)‖ * ‖(mellinContour z u) ^ (s - 1)‖ *
              ‖mellinContourDeriv z u‖) := by rw [norm_mul, norm_mul]
      _ ≤ ((1 + Real.log 2 + Real.pi / 2 + 1 / ε) * u ^ (-ε)) *
            ((B * ‖mellinContour z u‖ ^ K) *
              (Real.exp ((Real.pi / 2) * (R + 1)) * ‖mellinContour z u‖ ^ (s.re - 1)) * 2) :=
          mul_le_mul (norm_log_mellinContour_Ioc_le z hu.1 hu.2 hε)
            (mul_le_mul (mul_le_mul (hrem u hu) hcp (norm_nonneg _)
              (mul_nonneg hB (pow_nonneg (norm_nonneg _) _)))
              (norm_mellinContourDeriv_le z hu.1.le) (norm_nonneg _) (by positivity))
            (by positivity)
            (mul_nonneg (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Real.pi_pos,
              one_div_pos.mpr hε]) (Real.rpow_nonneg hu.1.le _))
      _ = 2 * B * Real.exp ((Real.pi / 2) * (R + 1)) * (1 + Real.log 2 + Real.pi / 2 + 1 / ε) *
            (‖mellinContour z u‖ ^ (s.re + (K : ℝ) - 1) * u ^ (-ε)) := by rw [← hcomb]; ring
      _ ≤ 2 * B * Real.exp ((Real.pi / 2) * (R + 1)) * (1 + Real.log 2 + Real.pi / 2 + 1 / ε) *
            ((2 ^ max (R + (K : ℝ) - 1) 0 * u ^ min (σ + (K : ℝ) - 1) 0) * u ^ (-ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow
            (Real.rpow_nonneg hu.1.le _)) (by positivity)
      _ = C_bd * u ^ (min (σ + (K : ℝ) - 1) 0 - ε) := by
          rw [mul_assoc (2 ^ max (R + (K : ℝ) - 1) 0), hsub_rpow]; dsimp [C_bd]; ring
  refine ⟨δ, hδ, _, hbound_int, fun u hu ↦ le_trans (le_mul_of_one_le_left (norm_nonneg _)
      (by linarith [norm_nonneg (Complex.log (mellinContour z u))]))
      (hmain s₀ (Metric.mem_ball_self hδ) u hu), fun u hu s hs ↦ ?_⟩
  calc ‖ozdenMellinRem z K (mellinContour z u) *
          (Complex.log (mellinContour z u) * (mellinContour z u) ^ (s - 1)) *
          mellinContourDeriv z u‖
      = ‖Complex.log (mellinContour z u)‖ *
          ‖ozdenMellinRem z K (mellinContour z u) * (mellinContour z u) ^ (s - 1) *
            mellinContourDeriv z u‖ := by simp only [norm_mul]; ring
    _ ≤ (1 + ‖Complex.log (mellinContour z u)‖) *
          ‖ozdenMellinRem z K (mellinContour z u) * (mellinContour z u) ^ (s - 1) *
            mellinContourDeriv z u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ ≤ _ := hmain s hs u hu

private lemma differentiableOn_mellin_Ioi_part {z : ℂ} (hz1 : z ≠ 1) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∫ u in Set.Ioi (1 : ℝ),
      ozdenMellinKernel z (mellinContour z u) * (mellinContour z u) ^ (s - 1) *
        mellinContourDeriv z u) Set.univ := by
  obtain ⟨Cz, hCz, hker⟩ := ozdenMellinKernel_exp_bound hz1
  refine differentiableOn_mellin_integral measurableSet_Ioi
    ((continuousOn_mellinContour z).mono (Set.Ioi_subset_Ici zero_le_one))
    ((continuousOn_mellinContourDeriv z).mono (Set.Ioi_subset_Ici zero_le_one))
    ((continuousOn_ozdenMellinKernel_contour hz1).mono (Set.Ioi_subset_Ici zero_le_one))
    (fun u hu ↦ by rw [mellinContour_re]; exact zero_lt_one.trans hu) fun s₀ _ ↦ ?_
  let R : ℝ := ‖s₀‖ + 1; let M : ℝ := max R 0
  let C_bd : ℝ := 2 * Cz * Real.exp ((Real.pi / 2) * (R + 1)) * 2 ^ M * (3 + Real.pi / 2)
  have hbound_int : IntegrableOn (fun u : ℝ ↦ C_bd * (Real.exp (-u) * u ^ ((M + 2) - 1)))
      (Set.Ioi 1) volume :=
    ((Real.GammaIntegral_convergent (by positivity : 0 < M + 2)).mono_set
      (Set.Ioi_subset_Ioi zero_le_one)).const_mul C_bd
  have hmain : ∀ s ∈ Metric.ball s₀ 1, ∀ u ∈ Set.Ioi (1 : ℝ),
      (1 + ‖Complex.log (mellinContour z u)‖) *
        ‖ozdenMellinKernel z (mellinContour z u) * (mellinContour z u) ^ (s - 1) *
          mellinContourDeriv z u‖ ≤ C_bd * (Real.exp (-u) * u ^ ((M + 2) - 1)) := fun s hs u hu ↦ by
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hs_norm : ‖s‖ ≤ R := (norm_sub_ball_le hs).2
    have hsim : |(s - 1).im| ≤ R + 1 := by
      rw [Complex.sub_im, Complex.one_im, sub_zero]
      exact (Complex.abs_im_le_norm s).trans (by linarith)
    have hcp : ‖(mellinContour z u) ^ (s - 1)‖ ≤
        Real.exp ((Real.pi / 2) * (R + 1)) * (2 ^ M * u ^ M) := by
      have h1 := norm_mellinContour_cpow_le z (s - 1) hu0
      have h2 : ‖mellinContour z u‖ ^ (s - 1).re ≤ (2 * u) ^ M := by
        rw [Complex.sub_re, Complex.one_re]
        exact (Real.rpow_le_rpow_of_exponent_le (le_trans hu.le (le_norm_mellinContour hu0.le))
          (le_trans (by linarith [Complex.re_le_norm s]) (le_max_left R 0))).trans
          (Real.rpow_le_rpow (norm_nonneg _) (norm_mellinContour_le hu0.le) (le_max_right R 0))
      rw [Real.mul_rpow (by norm_num) hu0.le] at h2
      exact h1.trans <| mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsim
        (by positivity))) h2 (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
    have hupow : u ^ M * u = u ^ ((M + 2) - 1) := by
      rw [show (M + 2) - 1 = M + 1 by ring, Real.rpow_add hu0, Real.rpow_one]
    calc (1 + ‖Complex.log (mellinContour z u)‖) *
          ‖ozdenMellinKernel z (mellinContour z u) * (mellinContour z u) ^ (s - 1) *
            mellinContourDeriv z u‖
        = (1 + ‖Complex.log (mellinContour z u)‖) *
            (‖ozdenMellinKernel z (mellinContour z u)‖ * ‖(mellinContour z u) ^ (s - 1)‖ *
              ‖mellinContourDeriv z u‖) := by rw [norm_mul, norm_mul]
      _ ≤ ((3 + Real.pi / 2) * u) *
            ((Cz * Real.exp (-u)) * (Real.exp ((Real.pi / 2) * (R + 1)) * (2 ^ M * u ^ M)) * 2) :=
          mul_le_mul (norm_log_mellinContour_Ioi_le z hu.le)
            (mul_le_mul (mul_le_mul (hker u hu0.le) hcp (norm_nonneg _) (by positivity))
              (norm_mellinContourDeriv_le z hu0.le) (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = C_bd * (Real.exp (-u) * (u ^ M * u)) := by dsimp [C_bd]; ring
      _ = C_bd * (Real.exp (-u) * u ^ ((M + 2) - 1)) := by rw [hupow]
  refine ⟨1, zero_lt_one, _, hbound_int, fun u hu ↦ le_trans (le_mul_of_one_le_left (norm_nonneg _)
      (by linarith [norm_nonneg (Complex.log (mellinContour z u))]))
      (hmain s₀ (Metric.mem_ball_self zero_lt_one) u hu), fun u hu s hs ↦ ?_⟩
  calc ‖ozdenMellinKernel z (mellinContour z u) *
          (Complex.log (mellinContour z u) * (mellinContour z u) ^ (s - 1)) *
          mellinContourDeriv z u‖
      = ‖Complex.log (mellinContour z u)‖ *
          ‖ozdenMellinKernel z (mellinContour z u) * (mellinContour z u) ^ (s - 1) *
            mellinContourDeriv z u‖ := by simp only [norm_mul]; ring
    _ ≤ (1 + ‖Complex.log (mellinContour z u)‖) *
          ‖ozdenMellinKernel z (mellinContour z u) * (mellinContour z u) ^ (s - 1) *
            mellinContourDeriv z u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ ≤ _ := hmain s hs u hu

/-- Complex differentiability of `s ↦ mellinPolylogPart z s K` on $\{-(K : ℝ) < \mathrm{Re}(s)\}$
for every $z \ne 1$. -/
theorem differentiableOn_mellinPolylogPart {z : ℂ} (hz1 : z ≠ 1) (K : ℕ) :
    DifferentiableOn ℂ (fun s : ℂ ↦ mellinPolylogPart z s K) {s : ℂ | -(K : ℝ) < s.re} := by
  have hd_gam : Differentiable ℂ (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) :=
    Complex.differentiable_one_div_Gamma
  have hd_prod : ∀ m : ℕ, Differentiable ℂ fun s : ℂ ↦ ∏ i ∈ Finset.range m, (s + (i : ℂ)) :=
    fun m ↦ by induction m with
      | zero => simp [differentiable_const]
      | succ m ih => simp_rw [Finset.prod_range_succ]; exact ih.mul (differentiable_id.add_const _)
  have hd_sum : Differentiable ℂ (fun s : ℂ ↦
      ∑ m ∈ Finset.range K, (iteratedDeriv m (ozdenMellinKernel z) 0 / (m.factorial : ℂ)) *
        (mellinContour z 1) ^ (s + (m : ℂ)) *
        (∏ i ∈ Finset.range m, (s + (i : ℂ))) * (Complex.Gamma (s + (m : ℂ) + 1))⁻¹) :=
    Differentiable.fun_sum fun m _ ↦
      (((((differentiable_id.add_const _).const_cpow
        (.inl (mellinContour_ne_zero zero_lt_one))).const_mul _).mul (hd_prod m)).mul
        (hd_gam.comp ((differentiable_id.add_const _).add_const 1)))
  have hd1 := hd_gam.differentiableOn.mul (differentiableOn_mellin_Ioc_part hz1 K)
  have hd2_univ : DifferentiableOn ℂ (fun s : ℂ ↦ (Complex.Gamma s)⁻¹ * ∫ u in Set.Ioi (1 : ℝ),
      ozdenMellinKernel z (mellinContour z u) * (mellinContour z u) ^ (s - 1) *
        mellinContourDeriv z u) Set.univ :=
    (hd_gam.differentiableOn (s := Set.univ)).mul (differentiableOn_mellin_Ioi_part hz1)
  have hd2 := hd2_univ.mono (Set.subset_univ {s : ℂ | -(K : ℝ) < s.re})
  exact (hd1.add hd_sum.differentiableOn).add hd2

private lemma integrableOn_mellin_cpow_Ioc {z s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ ↦ (mellinContour z u) ^ (s - 1) * mellinContourDeriv z u)
      (Set.Ioc 0 1) volume := by
  let bd : ℝ → ℝ := fun u ↦ 2 * Real.exp ((Real.pi / 2) * |s.im|) * 2 ^ max (s.re - 1) 0 *
    u ^ min (s.re - 1) 0
  have hint : IntegrableOn bd (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegral.intervalIntegrable_rpow' (lt_min (by linarith) (by norm_num))).const_mul _)
  refine hint.mono' (ContinuousOn.aestronglyMeasurable (fun u hu ↦
      (continuousWithinAt_mellinContour_cpow hu.1 hu
        ((continuousOn_mellinContour z).mono
          (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ici le_rfl))) (s - 1)).mul
        ((continuousOn_mellinContourDeriv z).mono
          (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ici le_rfl)) u hu))
      measurableSet_Ioc) ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
  rw [norm_mul]
  have hcp : ‖(mellinContour z u) ^ (s - 1)‖ ≤
      Real.exp ((Real.pi / 2) * |s.im|) * (2 ^ max (s.re - 1) 0 * u ^ min (s.re - 1) 0) := by
    have h1 := norm_mellinContour_cpow_le z (s - 1) hu.1
    rw [Complex.sub_im, Complex.one_im, sub_zero, Complex.sub_re, Complex.one_re] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (norm_mellinContour_rpow_Ioc_le hu.1 hu.2 le_rfl le_rfl) (Real.exp_pos _).le)
  calc ‖(mellinContour z u) ^ (s - 1)‖ * ‖mellinContourDeriv z u‖
      ≤ (Real.exp ((Real.pi / 2) * |s.im|) * (2 ^ max (s.re - 1) 0 * u ^ min (s.re - 1) 0)) * 2 :=
        mul_le_mul hcp (norm_mellinContourDeriv_le z hu.1.le) (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (by positivity) (Real.rpow_nonneg hu.1.le _)))
    _ = bd u := by dsimp [bd]; ring

private lemma integral_mellin_cpow_Ioc {z s : ℂ} (hs : 0 < s.re) :
    ∫ u in Set.Ioc (0 : ℝ) 1, (mellinContour z u) ^ (s - 1) * mellinContourDeriv z u =
      (mellinContour z 1) ^ s / s := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  let g : ℝ → ℂ := fun u ↦ (mellinContour z u) ^ (s - 1) * mellinContourDeriv z u
  have hg_int : IntegrableOn g (Set.Ioc 0 1) volume := integrableOn_mellin_cpow_Ioc hs
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let F : ℕ → ℝ → ℂ := fun n u ↦ if ε n < u then g u else 0
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioc 0 1)) := fun n ↦
    (hg_int.1.indicator (measurableSet_Ioi (a := ε n))).congr
      (ae_of_all _ fun u ↦ by simp [F, Set.indicator_apply, Set.mem_Ioi])
  have hF_lim : ∀ᵐ u ∂(volume.restrict (Set.Ioc 0 1)), Tendsto (fun n ↦ F n u) atTop (𝓝 (g u)) := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hu.1
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hle : ε n < u := lt_trans (one_div_lt_one_div_of_lt (by positivity)
      (by exact_mod_cast (by omega : N + 1 < n + 2))) hN
    simp [F, hle]
  have htend_int : Tendsto (fun n ↦ ∫ u in Set.Ioc (0 : ℝ) 1, F n u) atTop
      (𝓝 (∫ u in Set.Ioc (0 : ℝ) 1, g u)) :=
    tendsto_integral_of_dominated_convergence (fun u ↦ ‖g u‖) hF_meas hg_int.norm
      (fun n ↦ ae_of_all _ fun u ↦ by dsimp [F]; split_ifs <;> simp) hF_lim
  have hF_eq : ∀ n : ℕ, ∫ u in Set.Ioc (0 : ℝ) 1, F n u =
      ((mellinContour z 1) ^ s - (mellinContour z (ε n)) ^ s) / s := fun n ↦ by
    have hε0 : 0 < ε n := by dsimp [ε]; positivity
    have hε1 : ε n ≤ 1 := by
      dsimp [ε]; rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have hsub : ∫ u in Set.Ioc (0 : ℝ) 1, F n u = ∫ u in ε n..1, g u := by
      have hset : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioi (ε n) = Set.Ioc (ε n) 1 := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]; constructor
        · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨⟨hε0.trans h2, h1⟩, h2⟩
      rw [intervalIntegral.integral_of_le hε1, ← hset, ← setIntegral_indicator measurableSet_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      simp [F, Set.indicator_apply, Set.mem_Ioi]
    rw [hsub]
    have hderiv : ∀ u ∈ Set.uIcc (ε n) 1,
        HasDerivAt (fun v : ℝ ↦ (mellinContour z v) ^ s / s) (g u) u := fun u hu ↦ by
      rw [Set.uIcc_of_le hε1] at hu
      have hcp := (hasStrictDerivAt_cpow_const (c := s)
        (mellinContour_mem_slitPlane (z := z) (lt_of_lt_of_le hε0 hu.1))).hasDerivAt
      refine ((hcp.comp u (hasDerivAt_mellinContour z (by linarith [hu.1]))).div_const
        s).congr_deriv ?_
      dsimp [g]; field_simp [hs0]
    have hint_g : IntervalIntegrable g volume (ε n) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hε1).mpr
        (hg_int.mono_set fun u hu ↦ ⟨lt_trans hε0 hu.1, hu.2⟩)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g, sub_div]
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by dsimp [ε]; push_cast; ring
  have hcp_lim : Tendsto (fun n ↦ (mellinContour z (ε n)) ^ s) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom_lim : Tendsto (fun n ↦ Real.exp ((Real.pi / 2) * |s.im|) * (2 * ε n) ^ s.re)
        atTop (𝓝 0) := by
      have ht := ((Real.continuousAt_rpow_const (0 : ℝ) s.re (Or.inr hs.le)).tendsto.comp
        (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hε_lim)).const_mul
        (Real.exp ((Real.pi / 2) * |s.im|))
      rwa [Real.zero_rpow hs.ne', mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom_lim
      (fun _ ↦ norm_nonneg _) fun n ↦
        (norm_mellinContour_cpow_le z s (by dsimp [ε]; positivity)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
            (norm_mellinContour_le (by dsimp [ε]; positivity)) hs.le) (Real.exp_pos _).le)
  exact tendsto_nhds_unique (htend_int.congr hF_eq)
    (by simpa only [sub_zero] using (tendsto_const_nhds.sub hcp_lim).div_const s)

private lemma prod_add_mul_inv_Gamma (s : ℂ) (m : ℕ) :
    (∏ i ∈ Finset.range m, (s + (i : ℂ))) * (Complex.Gamma (s + (m : ℂ) + 1))⁻¹ * (s + (m : ℂ)) =
      (Complex.Gamma s)⁻¹ := by
  induction m with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty, one_mul, Nat.cast_zero, add_zero, mul_comm,
      ← Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s]
  | succ m ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ]
    have hrec := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s + (m : ℂ) + 1)
    rw [show s + (m : ℂ) + 1 + 1 = s + ((m : ℂ) + 1) + 1 by ring] at hrec
    calc (∏ i ∈ Finset.range m, (s + (i : ℂ))) * (s + (m : ℂ)) *
          (Complex.Gamma (s + ((m : ℂ) + 1) + 1))⁻¹ * (s + ((m : ℂ) + 1))
        = (∏ i ∈ Finset.range m, (s + (i : ℂ))) * (s + (m : ℂ)) *
            ((s + (m : ℂ) + 1) * (Complex.Gamma (s + ((m : ℂ) + 1) + 1))⁻¹) := by ring
      _ = (∏ i ∈ Finset.range m, (s + (i : ℂ))) * (Complex.Gamma (s + (m : ℂ) + 1))⁻¹ *
            (s + (m : ℂ)) := by rw [← hrec]; ring
      _ = (Complex.Gamma s)⁻¹ := ih

/-- Step relation `mellinPolylogPart z s (K + 1) = mellinPolylogPart z s K` on
$\mathrm{Re}(s) > 0$. -/
theorem mellinPolylogPart_succ_of_re_pos {z s : ℂ} (hz1 : z ≠ 1) (hs : 0 < s.re) (K : ℕ) :
    mellinPolylogPart z s (K + 1) = mellinPolylogPart z s K := by
  let cK : ℂ := iteratedDeriv K (ozdenMellinKernel z) 0 / (K.factorial : ℂ)
  have hI_diff : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      ozdenMellinRem z (K + 1) (mellinContour z u) * (mellinContour z u) ^ (s - 1) *
          mellinContourDeriv z u =
        ozdenMellinRem z K (mellinContour z u) * (mellinContour z u) ^ (s - 1) *
            mellinContourDeriv z u -
          cK * ((mellinContour z u) ^ (s + (K : ℂ) - 1) * mellinContourDeriv z u) := fun u hu ↦ by
    have hpow : (mellinContour z u) ^ K * (mellinContour z u) ^ (s - 1) =
        (mellinContour z u) ^ (s + (K : ℂ) - 1) := by
      rw [← cpow_natCast, ← cpow_add _ _ (mellinContour_ne_zero hu.1)]; congr 1; ring
    have hrem_eq : ozdenMellinRem z (K + 1) (mellinContour z u) =
        ozdenMellinRem z K (mellinContour z u) - cK * mellinContour z u ^ K := by
      simp only [ozdenMellinRem, ozdenMellinPoly, Finset.sum_range_succ, cK]; ring
    rw [hrem_eq]; linear_combination -cK * mellinContourDeriv z u * hpow
  have hint_sub : IntegrableOn (fun u : ℝ ↦ ozdenMellinRem z K (mellinContour z u) *
      (mellinContour z u) ^ (s - 1) * mellinContourDeriv z u) (Set.Ioc 0 1) volume := by
    obtain ⟨B, hB, hrem⟩ := exists_ozdenMellinRem_bound hz1 K
    let C0 : ℝ := 2 * B * Real.exp ((Real.pi / 2) * |s.im|) * 2 ^ max (s.re + K - 1) 0
    have hint0 : IntegrableOn (fun u : ℝ ↦ C0 * u ^ min (s.re + K - 1) 0) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        ((intervalIntegral.intervalIntegrable_rpow'
          (lt_min (by linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]) (by norm_num))).const_mul C0)
    refine hint0.mono' (ContinuousOn.aestronglyMeasurable (fun u hu ↦
        (((continuousOn_ozdenMellinRem_contour hz1 K).mono
            (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ici le_rfl)) u hu).mul
          (continuousWithinAt_mellinContour_cpow hu.1 hu
            ((continuousOn_mellinContour z).mono
              (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ici le_rfl))) (s - 1))).mul
          ((continuousOn_mellinContourDeriv z).mono
            (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ici le_rfl)) u hu))
        measurableSet_Ioc) ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
    rw [norm_mul, norm_mul]
    have hcp := norm_mellinContour_cpow_le z (s - 1) hu.1
    rw [Complex.sub_im, Complex.one_im, sub_zero, Complex.sub_re, Complex.one_re] at hcp
    have hcomb : ‖mellinContour z u‖ ^ K * ‖mellinContour z u‖ ^ (s.re - 1) =
        ‖mellinContour z u‖ ^ (s.re + (K : ℝ) - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr (mellinContour_ne_zero hu.1))]
      congr 1; ring
    have hbd1 : ‖ozdenMellinRem z K (mellinContour z u)‖ * ‖(mellinContour z u) ^ (s - 1)‖ *
        ‖mellinContourDeriv z u‖ ≤
        2 * B * Real.exp ((Real.pi / 2) * |s.im|) * ‖mellinContour z u‖ ^ (s.re + (K : ℝ) - 1) := by
      calc _ ≤ (B * ‖mellinContour z u‖ ^ K) *
            (Real.exp ((Real.pi / 2) * |s.im|) * ‖mellinContour z u‖ ^ (s.re - 1)) * 2 :=
          mul_le_mul (mul_le_mul (hrem u hu) hcp (norm_nonneg _) (by positivity))
            (norm_mellinContourDeriv_le z hu.1.le) (norm_nonneg _) (by positivity)
        _ = _ := by rw [← hcomb]; ring
    calc ‖ozdenMellinRem z K (mellinContour z u)‖ * ‖(mellinContour z u) ^ (s - 1)‖ *
          ‖mellinContourDeriv z u‖
        ≤ 2 * B * Real.exp ((Real.pi / 2) * |s.im|) *
            ‖mellinContour z u‖ ^ (s.re + (K : ℝ) - 1) := hbd1
      _ ≤ 2 * B * Real.exp ((Real.pi / 2) * |s.im|) *
            (2 ^ max (s.re + (K : ℝ) - 1) 0 * u ^ min (s.re + (K : ℝ) - 1) 0) :=
          mul_le_mul_of_nonneg_left
            (norm_mellinContour_rpow_Ioc_le (z := z) hu.1 hu.2 le_rfl le_rfl) (by positivity)
      _ = C0 * u ^ min (s.re + (K : ℝ) - 1) 0 := by dsimp [C0]; ring
  have hsK : 0 < (s + (K : ℂ)).re := by simp; linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
  have hsK0 : s + (K : ℂ) ≠ 0 := fun h ↦ by simp [h] at hsK
  have hint_cpow : IntegrableOn
      (fun u : ℝ ↦ cK * ((mellinContour z u) ^ (s + (K : ℂ) - 1) * mellinContourDeriv z u))
      (Set.Ioc 0 1) volume :=
    (integrableOn_mellin_cpow_Ioc (z := z) (s := s + (K : ℂ)) hsK).const_mul cK
  rw [mellinPolylogPart_def, mellinPolylogPart_def,
    setIntegral_congr_fun measurableSet_Ioc hI_diff, integral_sub hint_sub hint_cpow,
    integral_const_mul, integral_mellin_cpow_Ioc hsK, Finset.sum_range_succ]
  have hterm : cK * (mellinContour z 1) ^ (s + (K : ℂ)) * (∏ i ∈ Finset.range K, (s + (i : ℂ))) *
      (Complex.Gamma (s + (K : ℂ) + 1))⁻¹ =
      (Complex.Gamma s)⁻¹ * (cK * ((mellinContour z 1) ^ (s + (K : ℂ)) / (s + (K : ℂ)))) := by
    calc cK * (mellinContour z 1) ^ (s + (K : ℂ)) * (∏ i ∈ Finset.range K, (s + (i : ℂ))) *
          (Complex.Gamma (s + (K : ℂ) + 1))⁻¹
        = ((∏ i ∈ Finset.range K, (s + (i : ℂ))) * (Complex.Gamma (s + (K : ℂ) + 1))⁻¹ *
            (s + (K : ℂ))) * (cK * ((mellinContour z 1) ^ (s + (K : ℂ)) / (s + (K : ℂ)))) := by
          field_simp [hsK0]
      _ = _ := by rw [prod_add_mul_inv_Gamma s K]
  rw [hterm]; ring

/-- Independence of `mellinPolylogPart z s K` from the regularization order $K$. -/
theorem mellinPolylogPart_eq_mellinPolylogPart {z s : ℂ} (hz1 : z ≠ 1) {K₁ K₂ : ℕ}
    (h₁ : -(K₁ : ℝ) < s.re) (h₂ : -(K₂ : ℝ) < s.re) :
    mellinPolylogPart z s K₁ = mellinPolylogPart z s K₂ := by
  let K := min K₁ K₂
  have hsK : -(K : ℝ) < s.re := by
    rcases le_total K₁ K₂ with h | h <;> [simpa [K, h] using h₁; simpa [K, h] using h₂]
  let Ω : Set ℂ := {w : ℂ | -(K : ℝ) < w.re}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_re
  have hΩ_sub₁ : Ω ⊆ {w : ℂ | -(K₁ : ℝ) < w.re} := fun w hw ↦ by
    change -(K : ℝ) < w.re at hw; change -(K₁ : ℝ) < w.re
    linarith [(Nat.cast_le.mpr (min_le_left K₁ K₂) : (K : ℝ) ≤ K₁)]
  have hΩ_sub₂ : Ω ⊆ {w : ℂ | -(K₂ : ℝ) < w.re} := fun w hw ↦ by
    change -(K : ℝ) < w.re at hw; change -(K₂ : ℝ) < w.re
    linarith [(Nat.cast_le.mpr (min_le_right K₁ K₂) : (K : ℝ) ≤ K₂)]
  have hm_base : ∀ (m : ℕ) {w : ℂ}, 0 < w.re → mellinPolylogPart z w m = mellinPolylogPart z w 0 :=
    fun m w hw ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [mellinPolylogPart_succ_of_re_pos hz1 hw m, ih]
  have hev : (fun w : ℂ ↦ mellinPolylogPart z w K₁) =ᶠ[𝓝 (2 : ℂ)]
      fun w : ℂ ↦ mellinPolylogPart z w K₂ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by change 0 < (2 : ℂ).re; norm_num)] with w hw
    rw [hm_base K₁ hw, hm_base K₂ hw]
  exact ((differentiableOn_mellinPolylogPart hz1 K₁).mono hΩ_sub₁ |>.analyticOnNhd hΩ_open
    |>.eqOn_of_preconnected_of_eventuallyEq
      ((differentiableOn_mellinPolylogPart hz1 K₂).mono hΩ_sub₂ |>.analyticOnNhd hΩ_open)
      (convex_halfSpace_gt Complex.reCLM.isLinear _).isPreconnected
      (by change -(K : ℝ) < (2 : ℂ).re; norm_num; linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)])
      hev) hsK

private lemma mellinPolylogPart_zero_of_not_cut {z s : ℂ} (hz1 : z ≠ 1)
    (hcut : ¬(z.im = 0 ∧ 1 < z.re)) (hs : 0 < s.re) :
    mellinPolylogPart z s 0 =
      (Complex.Gamma s)⁻¹ *
        ∫ u in Set.Ioi (0 : ℝ), ozdenMellinKernel z (u : ℂ) * (u : ℂ) ^ (s - 1) := by
  have hint_oi : IntegrableOn (fun u : ℝ ↦ ozdenMellinKernel z (u : ℂ) * (u : ℂ) ^ (s - 1))
      (Set.Ioi 0) volume := by
    obtain ⟨Cz, hCz, hker⟩ := ozdenMellinKernel_exp_bound hz1
    have hgam : IntegrableOn (fun u : ℝ ↦ Cz * (Real.exp (-u) * u ^ (s.re - 1)))
        (Set.Ioi 0) volume :=
      (Real.GammaIntegral_convergent hs).const_mul Cz
    refine hgam.mono' (ContinuousOn.aestronglyMeasurable (fun u hu ↦ by
        have hk : ContinuousWithinAt (fun v : ℝ ↦ ozdenMellinKernel z (v : ℂ)) (Set.Ioi 0) u :=
          (((continuousOn_ozdenMellinKernel_contour hz1).mono
            (Set.Ioi_subset_Ici le_rfl)).congr
            (fun v _ ↦ by rw [mellinContour_of_not z hcut])) u hu
        have hcp : ContinuousWithinAt (fun v : ℝ ↦ (v : ℂ) ^ (s - 1)) (Set.Ioi 0) u :=
          (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hu)).comp_continuousWithinAt
            continuous_ofReal.continuousAt.continuousWithinAt
        exact hk.mul hcp)
        measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_)
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re, Complex.one_re,
      ← mellinContour_of_not z hcut, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hker u hu.le) (Real.rpow_nonneg hu.le _)
  rw [mellinPolylogPart_def, Finset.range_zero, Finset.sum_empty, add_zero]
  simp_rw [ozdenMellinRem, ozdenMellinPoly, Finset.range_zero, Finset.sum_empty, sub_zero,
    mellinContour_of_not z hcut, mellinContourDeriv_of_not z hcut, mul_one]
  rw [← mul_add, ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint_oi.mono_set Set.Ioc_subset_Ioi_self) (hint_oi.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
    Set.Ioc_union_Ioi_eq_Ioi zero_le_one]

/-- On $\lVert z \rVert < 1$ and $\mathrm{Re}(s) > 0$, `mellinPolylogPart z s 0` equals the
defining polylogarithm power series $\sum_{m=0}^\infty z^{m+1} (m+1)^{-s}$. -/
theorem mellinPolylogPart_eq_tsum_of_norm_lt_one {z s : ℂ} (hz : ‖z‖ < 1) (hs : 0 < s.re) :
    mellinPolylogPart z s 0 = ∑' m : ℕ, z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-s) := by
  have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
  have hcut : ¬(z.im = 0 ∧ 1 < z.re) := fun ⟨_, hr⟩ ↦ by linarith [Complex.re_le_norm z]
  let F : ℕ → ℝ → ℂ := fun m u ↦
    z ^ (m + 1) * ((u : ℂ) ^ (s - 1) * Complex.exp (-(((m + 1 : ℝ) * u : ℝ) : ℂ)))
  have hF_int : ∀ m : ℕ, IntegrableOn (F m) (Set.Ioi 0) volume := fun m ↦ by
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hcomp : IntegrableOn (fun u : ℝ ↦
        (((-((m + 1 : ℝ) * u)).exp : ℝ) : ℂ) * (((m + 1 : ℝ) * u : ℝ) : ℂ) ^ (s - 1))
        (Set.Ioi 0) volume := by
      rw [integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ ↦ (((-t).exp : ℝ) : ℂ) * (t : ℂ) ^ (s - 1))
        0 hm_pos, mul_zero]
      exact Complex.GammaIntegral_convergent hs
    refine (integrableOn_congr_fun (fun u hu ↦ ?_) measurableSet_Ioi).mp
      (hcomp.const_mul (z ^ (m + 1) * ((m + 1 : ℝ) : ℂ) ^ (-(s - 1))))
    have hcp : ((m + 1 : ℝ) : ℂ) ^ (-(s - 1)) * (((m + 1 : ℝ) * u : ℝ) : ℂ) ^ (s - 1) =
        (u : ℂ) ^ (s - 1) := by
      rw [ofReal_mul, mul_cpow_ofReal_nonneg hm_pos.le (le_of_lt hu), ← mul_assoc,
        ← cpow_add _ _ (ofReal_ne_zero.mpr hm_pos.ne'), neg_add_cancel, cpow_zero, one_mul]
    have hexp : (((-((m + 1 : ℝ) * u)).exp : ℝ) : ℂ) =
        Complex.exp (-(((m + 1 : ℝ) * u : ℝ) : ℂ)) := by
      rw [ofReal_exp, ofReal_neg]
    dsimp [F]
    calc _ = z ^ (m + 1) * ((((m + 1 : ℝ) : ℂ) ^ (-(s - 1)) *
            (((m + 1 : ℝ) * u : ℝ) : ℂ) ^ (s - 1)) *
            Complex.exp (-(((m + 1 : ℝ) * u : ℝ) : ℂ))) := by rw [hexp]; ring
      _ = z ^ (m + 1) * ((u : ℂ) ^ (s - 1) * Complex.exp (-(((m + 1 : ℝ) * u : ℝ) : ℂ))) := by
          rw [hcp]
  have hF_norm_int : ∀ m : ℕ, ∫ u in Set.Ioi (0 : ℝ), ‖F m u‖ =
      ‖z‖ ^ (m + 1) * ((1 / (m + 1 : ℝ)) ^ s.re * Real.Gamma s.re) := fun m ↦ by
    have heq : Set.EqOn (fun u : ℝ ↦ ‖F m u‖)
        (fun u : ℝ ↦ ‖z‖ ^ (m + 1) * (u ^ (s.re - 1) * Real.exp (-((m + 1 : ℝ) * u))))
        (Set.Ioi 0) := fun u hu ↦ by
      dsimp [F]; rw [norm_mul, norm_pow, norm_mul, norm_cpow_eq_rpow_re_of_pos hu,
        Complex.sub_re, Complex.one_re, ← ofReal_neg, Complex.norm_exp, ofReal_re]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs (by positivity : (0 : ℝ) < m + 1)]
  have hsum_norm : Summable (fun m : ℕ ↦ ∫ u in Set.Ioi (0 : ℝ), ‖F m u‖) := by
    simp_rw [hF_norm_int]
    have hdom : Summable (fun m : ℕ ↦ ‖z‖ ^ (m + 1) * Real.Gamma s.re) :=
      ((summable_geometric_of_norm_lt_one (x := ‖z‖) (by simpa using hz)).mul_left
        ‖z‖).congr (fun m ↦ (pow_succ' ‖z‖ m).symm) |>.mul_right _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hdom
    have hle1 : (1 / (m + 1 : ℝ)) ^ s.re ≤ 1 := Real.rpow_le_one (by positivity)
      (div_le_one_of_le₀ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]) (by positivity)) hs.le
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.Gamma_pos_of_pos hs).le hle1)
      (by positivity)
  have hpt : Set.EqOn (fun u : ℝ ↦ ozdenMellinKernel z (u : ℂ) * (u : ℂ) ^ (s - 1))
      (fun u : ℝ ↦ ∑' m : ℕ, F m u) (Set.Ioi 0) := fun u hu ↦ by
    have hzu : ‖z * Complex.exp (-(u : ℂ))‖ < 1 := by
      rw [norm_mul, Complex.norm_exp, neg_re, ofReal_re]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg z)
        ((Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)).le)) hz
    have hgeom := (hasSum_geometric_of_norm_lt_one hzu).mul_left (z * Complex.exp (-(u : ℂ)))
    have hrew : ∑' m : ℕ, F m u = (u : ℂ) ^ (s - 1) *
        ∑' m : ℕ, (z * Complex.exp (-(u : ℂ))) * (z * Complex.exp (-(u : ℂ))) ^ m := by
      rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
      have hexp : ((m : ℂ) * -(u : ℂ)) + -(u : ℂ) = -(((m + 1 : ℝ) * u : ℝ) : ℂ) := by
        push_cast; ring
      have hmul : (z * Complex.exp (-(u : ℂ))) * (z * Complex.exp (-(u : ℂ))) ^ m =
          z ^ (m + 1) * Complex.exp (-(((m + 1 : ℝ) * u : ℝ) : ℂ)) := by
        calc (z * Complex.exp (-(u : ℂ))) * (z * Complex.exp (-(u : ℂ))) ^ m
            = z * z ^ m * (Complex.exp ((m : ℂ) * -(u : ℂ)) * Complex.exp (-(u : ℂ))) := by
              rw [mul_pow, ← Complex.exp_nat_mul]; ring
          _ = z ^ (m + 1) * Complex.exp (-(((m + 1 : ℝ) * u : ℝ) : ℂ)) := by
              rw [← Complex.exp_add, hexp, ← pow_succ']
      dsimp only [F]; rw [hmul]; ring
    dsimp only; rw [hrew, hgeom.tsum_eq, ozdenMellinKernel, ← div_eq_mul_inv]; ring
  have hterm_val : ∀ m : ℕ, ∫ u in Set.Ioi (0 : ℝ), F m u =
      z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-s) * Complex.Gamma s := fun m ↦ by
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    dsimp [F]; rw [integral_const_mul]
    have hint := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hm_pos
    have hinv : (1 / ((m + 1 : ℝ) : ℂ)) ^ s = ((m + 1 : ℕ) : ℂ) ^ (-s) := by
      rw [one_div, ← ofReal_inv, cpow_def_of_ne_zero (ofReal_ne_zero.mpr (inv_ne_zero hm_pos.ne')),
        cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)),
        ← ofReal_log (inv_nonneg.mpr hm_pos.le), Real.log_inv,
        show ((m + 1 : ℕ) : ℂ) = ((m + 1 : ℝ) : ℂ) by push_cast; rfl,
        ← ofReal_log hm_pos.le]
      push_cast; ring_nf
    rw [show (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * Complex.exp (-(((m + 1 : ℝ) * u : ℝ) : ℂ))) =
        fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * Complex.exp (-((m + 1 : ℝ) * (u : ℂ))) from
      funext fun u ↦ by push_cast; ring_nf, hint, hinv, mul_assoc]
  rw [mellinPolylogPart_zero_of_not_cut hz1 hcut hs, setIntegral_congr_fun measurableSet_Ioi hpt,
    ← integral_tsum_of_summable_integral_norm hF_int hsum_norm]
  simp_rw [hterm_val, tsum_mul_right]
  rw [mul_comm _ (Complex.Gamma s), ← mul_assoc,
    inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hs), one_mul]

/-- Continuity of `w ↦ mellinPolylogPart w s 0` away from $[1, \infty)$ for $\mathrm{Re}(s) > 0$. -/
theorem continuousOn_mellinPolylogPart_zero_cutCompl {s : ℂ} (hs : 0 < s.re) :
    ContinuousOn (fun w : ℂ ↦ mellinPolylogPart w s 0) {w : ℂ | ¬(w.im = 0 ∧ 1 ≤ w.re)} := by
  let U : Set ℂ := {w : ℂ | ¬(w.im = 0 ∧ 1 ≤ w.re)}
  have hU_open : IsOpen U :=
    ((isClosed_eq continuous_im continuous_zero).inter
      (isClosed_le continuous_const continuous_re)).isOpen_compl
  intro w₀ hw₀
  obtain ⟨r₀, hr₀, hball_U⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hw₀)
  let δ : ℝ := r₀ / 2; have hδ : 0 < δ := half_pos hr₀
  have hcb_U : Metric.closedBall w₀ δ ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp [δ]; linarith)).trans hball_U
  let T : ℝ := max 1 (Real.log (2 * (‖w₀‖ + δ) + 1))
  let Kset : Set (ℝ × ℂ) := Set.Icc 0 T ×ˢ Metric.closedBall w₀ δ
  have hK_ne : Kset.Nonempty :=
    ⟨(0, w₀), ⟨le_rfl, le_trans zero_le_one (le_max_left _ _)⟩, Metric.mem_closedBall_self hδ.le⟩
  let g_den : ℝ × ℂ → ℝ := fun p ↦ ‖1 - p.2 * Complex.exp (-(p.1 : ℂ))‖
  obtain ⟨⟨u_m, w_m⟩, hm_mem, hm_min⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall w₀ δ)).exists_isMinOn hK_ne
      (by fun_prop : Continuous g_den).continuousOn
  have hc₀_pos : 0 < g_den (u_m, w_m) := by
    dsimp [g_den]; rw [norm_pos_iff]
    have hw_U : w_m ∈ U := hcb_U hm_mem.2
    have hcut_m : ¬(w_m.im = 0 ∧ 1 < w_m.re) := fun ⟨hi, hr⟩ ↦ hw_U ⟨hi, hr.le⟩
    rw [← mellinContour_of_not w_m hcut_m]
    exact ozdenMellinKernel_denom_ne_zero (fun h ↦ hw_U (by subst h; simp)) hm_mem.1.1
  let c : ℝ := min (g_den (u_m, w_m)) (1 / 2); have hc_pos : 0 < c := lt_min hc₀_pos (by norm_num)
  have hden_ge : ∀ w ∈ Metric.closedBall w₀ δ, ∀ u : ℝ, 0 ≤ u →
      c ≤ ‖1 - w * Complex.exp (-(u : ℂ))‖ := fun w hw u hu ↦ by
    by_cases huT : u ≤ T
    · have hm := hm_min (show (u, w) ∈ Kset from ⟨⟨hu, huT⟩, hw⟩)
      dsimp [g_den] at hm
      exact (min_le_left _ _).trans hm
    · have hw_norm : ‖w‖ ≤ ‖w₀‖ + δ := by
        have htri := norm_add_le (w - w₀) w₀; rw [sub_add_cancel, ← dist_eq_norm] at htri
        linarith [Metric.mem_closedBall.mp hw]
      exact (min_le_right _ _).trans (one_sub_norm_ge_half_of_log_le hw_norm
        ((le_max_right _ _).trans (not_le.mp huT).le) rfl).2
  let C_dom : ℝ := (‖w₀‖ + δ) / c
  have hbound_int : IntegrableOn (fun u : ℝ ↦ C_dom * (Real.exp (-u) * u ^ (s.re - 1)))
      (Set.Ioi 0) volume := (Real.GammaIntegral_convergent hs).const_mul C_dom
  have hF_lim : ∀ᵐ u : ℝ ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun w : ℂ ↦ ozdenMellinKernel w (u : ℂ) * (u : ℂ) ^ (s - 1)) (𝓝 w₀)
        (𝓝 (ozdenMellinKernel w₀ (u : ℂ) * (u : ℂ) ^ (s - 1))) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
      have hden0 : 1 - w₀ * Complex.exp (-(u : ℂ)) ≠ 0 := norm_pos_iff.mp
        (lt_of_lt_of_le hc_pos (hden_ge w₀ (Metric.mem_closedBall_self hδ.le) u hu.le))
      have hd : ContinuousAt (fun w : ℂ ↦ ozdenMellinKernel w (u : ℂ)) w₀ := by
        simp only [ozdenMellinKernel]
        exact (continuousAt_id.mul continuousAt_const).div
          (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) hden0
      exact (hd.mul continuousAt_const).tendsto
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable
      (fun u : ℝ ↦ ozdenMellinKernel w (u : ℂ) * (u : ℂ) ^ (s - 1))
      (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [Metric.closedBall_mem_nhds w₀ hδ] with w hw
    have hw_U : w ∈ U := hcb_U hw
    have hcut_w : ¬(w.im = 0 ∧ 1 < w.re) := fun ⟨hi, hr⟩ ↦ hw_U ⟨hi, hr.le⟩
    refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_Ioi
    have hk : ContinuousWithinAt (fun v : ℝ ↦ ozdenMellinKernel w (v : ℂ)) (Set.Ioi 0) u :=
      (((continuousOn_ozdenMellinKernel_contour (z := w) (fun h ↦ hw_U (by subst h; simp))).mono
        (Set.Ioi_subset_Ici le_rfl)).congr (fun v _ ↦ by rw [mellinContour_of_not w hcut_w])) u hu
    have hcp : ContinuousWithinAt (fun v : ℝ ↦ (v : ℂ) ^ (s - 1)) (Set.Ioi 0) u :=
      (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hu)).comp_continuousWithinAt
        continuous_ofReal.continuousAt.continuousWithinAt
    exact hk.mul hcp
  have hF_bd : ∀ᶠ w in 𝓝 w₀, ∀ᵐ u : ℝ ∂(volume.restrict (Set.Ioi 0)),
      ‖ozdenMellinKernel w (u : ℂ) * (u : ℂ) ^ (s - 1)‖ ≤
        C_dom * (Real.exp (-u) * u ^ (s.re - 1)) := by
    filter_upwards [Metric.closedBall_mem_nhds w₀ hδ] with w hw
    refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_
    have hw_norm : ‖w‖ ≤ ‖w₀‖ + δ := by
      have htri := norm_add_le (w - w₀) w₀; rw [sub_add_cancel, ← dist_eq_norm] at htri
      linarith [Metric.mem_closedBall.mp hw]
    rw [norm_mul, ozdenMellinKernel, norm_div, norm_mul, Complex.norm_exp, neg_re, ofReal_re,
      norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re, Complex.one_re, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu.le _)
    calc ‖w‖ * Real.exp (-u) / ‖1 - w * Complex.exp (-(u : ℂ))‖
        ≤ (‖w₀‖ + δ) * Real.exp (-u) / c := div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right hw_norm (Real.exp_pos _).le) hc_pos (hden_ge w hw u hu.le)
      _ = C_dom * Real.exp (-u) := by dsimp [C_dom]; ring
  have hcongr : (fun w : ℂ ↦ mellinPolylogPart w s 0) =ᶠ[𝓝 w₀] fun w : ℂ ↦ (Complex.Gamma s)⁻¹ *
      ∫ u in Set.Ioi (0 : ℝ), ozdenMellinKernel w (u : ℂ) * (u : ℂ) ^ (s - 1) := by
    filter_upwards [hU_open.mem_nhds hw₀] with w hw
    exact mellinPolylogPart_zero_of_not_cut (fun h ↦ hw (by subst h; simp))
      (fun ⟨hi, hr⟩ ↦ hw ⟨hi, hr.le⟩) hs
  have hca : ContinuousAt (fun w : ℂ ↦ mellinPolylogPart w s 0) w₀ := by
    have ht := ((tendsto_integral_filter_of_dominated_convergence _ hF_meas hF_bd hbound_int
      hF_lim).const_mul (Complex.Gamma s)⁻¹).congr' hcongr.symm
    have hself : mellinPolylogPart w₀ s 0 = (Complex.Gamma s)⁻¹ *
        ∫ u in Set.Ioi (0 : ℝ), ozdenMellinKernel w₀ (u : ℂ) * (u : ℂ) ^ (s - 1) :=
      hcongr.self_of_nhds
    rw [← hself] at ht
    exact ht
  exact hca.continuousWithinAt

private lemma prod_range_neg_add (n : ℕ) :
    ∏ i ∈ Finset.range n, (-(n : ℂ) + (i : ℂ)) = (-1 : ℂ) ^ n * (n.factorial : ℂ) := by
  have hfac : ∏ i ∈ Finset.range n, ((i + 1 : ℕ) : ℂ) = (n.factorial : ℂ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
  have href := Finset.prod_range_reflect (fun i ↦ ((i + 1 : ℕ) : ℂ)) n
  rw [hfac] at href
  calc ∏ i ∈ Finset.range n, (-(n : ℂ) + (i : ℂ))
      = ∏ i ∈ Finset.range n, ((-1 : ℂ) * ((n - 1 - i + 1 : ℕ) : ℂ)) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hin : i < n := Finset.mem_range.mp hi
          rw [show n - 1 - i + 1 = n - i by omega, Nat.cast_sub hin.le]; ring
    _ = (-1 : ℂ) ^ n * ∏ i ∈ Finset.range n, ((n - 1 - i + 1 : ℕ) : ℂ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ = (-1 : ℂ) ^ n * (n.factorial : ℂ) := by rw [href]

/-- Exact nonpositive-integer evaluation `mellinPolylogPart z (-n) K` for any $z \ne 1$ and
$n < K$. -/
theorem mellinPolylogPart_neg_nat_eq_iteratedDeriv (z : ℂ) (n : ℕ) {K : ℕ} (hK : n < K) :
    mellinPolylogPart z (-(n : ℂ)) K = (-1 : ℂ) ^ n * iteratedDeriv n (ozdenMellinKernel z) 0 := by
  rw [mellinPolylogPart_def, Complex.Gamma_neg_nat_eq_zero, inv_zero, zero_mul, zero_add,
    zero_mul, add_zero]
  refine (Finset.sum_eq_single n (fun m _ hmn ↦ ?_)
    (fun hn ↦ absurd (Finset.mem_range.mpr hK) hn)).trans ?_
  · rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hsub : -(n : ℂ) + (m : ℂ) + 1 = -((n - m - 1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero]
    · have hprod : ∏ i ∈ Finset.range m, (-(n : ℂ) + (i : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hgt) (by ring)
      rw [hprod, mul_zero, zero_mul]
  · rw [neg_add_cancel, cpow_zero, mul_one, zero_add, Complex.Gamma_one, inv_one, mul_one,
      prod_range_neg_add n]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- Weight-$1$ contour evaluation: `mellinPolylogPart z 1 0 = -Complex.log (1 - z)` for all
$z \ne 1$, matching the lower boundary convention on $(1, \infty)$. -/
theorem mellinPolylogPart_one_eq_neg_log {z : ℂ} (hz1 : z ≠ 1) :
    mellinPolylogPart z 1 0 = -Complex.log (1 - z) := by
  let g : ℝ → ℂ := fun u ↦ ozdenMellinKernel z (mellinContour z u) * mellinContourDeriv z u
  let F : ℝ → ℂ := fun u ↦ Complex.log (1 - z * Complex.exp (-mellinContour z u))
  have hg_int : IntegrableOn g (Set.Ioi 0) volume := by
    obtain ⟨Cz, _, hker⟩ := ozdenMellinKernel_exp_bound hz1
    exact ((Real.GammaIntegral_convergent (s := 1) zero_lt_one).const_mul (2 * Cz)).mono'
      (ContinuousOn.aestronglyMeasurable (fun u hu ↦
        (((continuousOn_ozdenMellinKernel_contour hz1).mono (Set.Ioi_subset_Ici le_rfl)) u hu).mul
          (((continuousOn_mellinContourDeriv z).mono (Set.Ioi_subset_Ici le_rfl)) u hu))
        measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
        rw [sub_self, Real.rpow_zero, mul_one, norm_mul]
        calc ‖ozdenMellinKernel z (mellinContour z u)‖ * ‖mellinContourDeriv z u‖
            ≤ (Cz * Real.exp (-u)) * 2 :=
              mul_le_mul (hker u hu.le) (norm_mellinContourDeriv_le z hu.le) (norm_nonneg _)
                (by
                  have := hker u hu.le
                  linarith [norm_nonneg (ozdenMellinKernel z (mellinContour z u))])
          _ = 2 * Cz * Real.exp (-u) := by ring)
  have hm_eq : mellinPolylogPart z 1 0 = ∫ u in Set.Ioi (0 : ℝ), g u := by
    simp only [mellinPolylogPart_def, Complex.Gamma_one, inv_one, one_mul, Finset.range_zero,
      Finset.sum_empty, add_zero]
    have hcongr_ioc : Set.EqOn (fun u : ℝ ↦ ozdenMellinRem z 0 (mellinContour z u) *
        (mellinContour z u) ^ ((1 : ℂ) - 1) * mellinContourDeriv z u) g (Set.Ioc 0 1) :=
      fun u _ ↦ by simp [g, ozdenMellinRem, ozdenMellinPoly]
    have hcongr_ioi : Set.EqOn (fun u : ℝ ↦ ozdenMellinKernel z (mellinContour z u) *
        (mellinContour z u) ^ ((1 : ℂ) - 1) * mellinContourDeriv z u) g (Set.Ioi 1) :=
      fun u _ ↦ by simp [g]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr_ioc,
      setIntegral_congr_fun measurableSet_Ioi hcongr_ioi,
      ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hg_int.mono_set Set.Ioc_subset_Ioi_self)
        (hg_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  have hF_cont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    let φ : ℝ → ℂ := fun u ↦ 1 - z * Complex.exp (-mellinContour z u)
    have hφ : ContinuousWithinAt φ (Set.Ici 0) 0 :=
      continuousWithinAt_const.sub (continuousWithinAt_const.mul
        ((continuousOn_mellinContour z 0 le_rfl).neg.cexp))
    have hφ0 : φ 0 = 1 - z := by simp [φ, mellinContour_zero]
    by_cases hcut : z.im = 0 ∧ 1 < z.re
    · have hclog : ContinuousWithinAt Complex.log {w : ℂ | 0 ≤ w.im} (φ 0) := by
        rw [hφ0]
        exact Complex.continuousWithinAt_log_of_re_neg_of_im_zero
          (by simp [hcut.2]) (by simp [hcut.1])
      refine hclog.comp hφ fun u hu ↦ ?_
      rcases (Set.mem_Ici.mp hu).eq_or_lt with rfl | hu0
      · simp [φ, mellinContour_zero, hcut.1]
      · exact (ozdenMellinKernel_denom_pos_cut hcut hu0).le
    · have hne_cut : ¬(z.im = 0 ∧ 1 ≤ z.re) := fun ⟨hi, hr⟩ ↦
        hcut ⟨hi, hr.lt_of_ne (fun hre ↦ hz1 (Complex.ext hre.symm hi))⟩
      have h1z_slit : φ 0 ∈ slitPlane := by
        rw [hφ0, mem_slitPlane_iff]; by_contra hle
        push Not at hle; apply hne_cut
        exact ⟨by simp [sub_im] at hle; linarith [hle.2],
          by simp [sub_re] at hle; linarith [hle.1]⟩
      exact (continuousAt_clog h1z_slit).comp_continuousWithinAt hφ
  have hF_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt F (g u) u := fun u hu ↦ by
    have hd_φ : HasDerivAt (fun v : ℝ ↦ 1 - z * Complex.exp (-mellinContour z v))
        (z * Complex.exp (-mellinContour z u) * mellinContourDeriv z u) u := by
      have hd_m := hasDerivAt_mellinContour z (by linarith [Set.mem_Ioi.mp hu])
      have hd_e := hd_m.neg.cexp.const_mul z
      exact ((hasDerivAt_const u (1 : ℂ)).sub hd_e).congr_deriv
        (by dsimp only [Pi.neg_apply]; ring)
    have hd_l := (Complex.hasDerivAt_log (ozdenMellinKernel_denom_mem_slitPlane hz1 hu)).comp u hd_φ
    refine hd_l.congr_deriv ?_; dsimp [g]; rw [ozdenMellinKernel]; ring
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    have hnorm_lim : Tendsto (fun u : ℝ ↦ ‖z‖ * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul ‖z‖
    have hφ_lim : Tendsto (fun u : ℝ ↦ 1 - z * Complex.exp (-mellinContour z u)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun u : ℝ ↦ z * Complex.exp (-mellinContour z u)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_lim
          (fun _ ↦ norm_nonneg _) fun u ↦ by
            rw [norm_mul, Complex.norm_exp, neg_re, mellinContour_re]
      simpa using tendsto_const_nhds.sub h0
    have hlog1 : Complex.log 1 = 0 := Complex.log_one
    rw [← hlog1]
    exact (continuousAt_clog one_mem_slitPlane).tendsto.comp hφ_lim
  rw [hm_eq, MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hg_int hF_tend,
    zero_sub]
  simp [F, mellinContour_zero]

end MellinPolylogPart

end Papers.arxiv_1201_1315

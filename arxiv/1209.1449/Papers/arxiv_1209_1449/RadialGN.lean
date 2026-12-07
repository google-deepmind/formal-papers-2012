module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisong Yang, Ruifeng Zhang, "Existence of
   Optical Vortices", arXiv:1209.1449 (v2), https://arxiv.org/abs/1209.1449. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1209_1449.RadialCompactness

import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Radial Gagliardo--Nirenberg Inequality

Formalization of the two-dimensional radial Gagliardo--Nirenberg (Ladyzhenskaya) inequality
$$\int_0^R r u(r)^4 \, dr \le \pi \left(\int_0^R r u(r)^2 \, dr\right)
  \left(\int_0^R r (u'(r))^2 \, dr\right)
\le 4\pi \left(\int_0^R r u(r)^2 \, dr\right) \left(\int_0^R r (u'(r))^2 \, dr\right)$$
for all $u \in \mathrm{VortexSpace}(R)$ and all admissible functions `IsAdmissible R u`.

## Main declarations

- `ladyzhenskaya_closedBall_complex`: 2D Ladyzhenskaya inequality for compactly supported $C^1$
  functions on $\mathbb{C}$.
- `integral_mul_pow_four_le_pi_mul_integrals`: sharp radial Gagliardo--Nirenberg inequality with
  constant $\pi$ on `VortexSpace R`.
- `integral_mul_pow_four_le_gn`: radial Gagliardo--Nirenberg inequality `(GN)` with constant
  $4\pi$ on `VortexSpace R`.
- `integral_mul_pow_four_le_two_beamPower`: beam-power form of `(GN)` on `VortexSpace R`.
- `integral_mul_pow_four_le_pi_mul_integrals_ofAdmissible`,
  `integral_mul_pow_four_le_gn_ofAdmissible`,
  `integral_mul_pow_four_le_two_beamPower_ofAdmissible`: admissible-function versions.

## Source correspondence

Formalizes the radial Gagliardo--Nirenberg inequality `(2.45)` of `arXiv:1209.1449v2`
(`main.tex`), Section 2, proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Interval Real

namespace Papers.arxiv_1209_1449

/-! ### 2D Ladyzhenskaya inequality on `ℂ` -/

private lemma measurableEquivRealProd_symm_eq (p : ℝ × ℝ) :
    Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]

private lemma continuous_measurableEquivRealProd_symm :
    Continuous (Complex.measurableEquivRealProd.symm : ℝ × ℝ → ℂ) := by
  have h : (Complex.measurableEquivRealProd.symm : ℝ × ℝ → ℂ) =
      fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I :=
    funext measurableEquivRealProd_symm_eq
  rw [h]
  fun_prop

private lemma fderiv_eq_zero_of_outside {R : ℝ} {f : ℂ → ℝ}
    (hsupp : ∀ z : ℂ, R ≤ ‖z‖ → f z = 0) {z : ℂ} (hz : z ∉ closedBall (0 : ℂ) R) :
    f z = 0 ∧ fderiv ℝ f z = 0 := by
  have hnorm : R < ‖z‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hopen : IsOpen {w : ℂ | R < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hev : f =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hnorm) fun w hw ↦ hsupp w (le_of_lt hw)
  exact ⟨hsupp z hnorm.le, by rw [hev.fderiv_eq]; simp⟩

private lemma setIntegral_closedBall_eq_prod_Icc {R : ℝ} {h : ℂ → ℝ}
    (hh : ∀ z ∉ closedBall (0 : ℂ) R, h z = 0) :
    ∫ z in closedBall (0 : ℂ) R, h z =
      ∫ p in Icc (-R) R ×ˢ Icc (-R) R, h (Complex.measurableEquivRealProd.symm p) := by
  have h1 : ∫ z in closedBall (0 : ℂ) R, h z = ∫ z, h z :=
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hh
  have h2 : ∫ z, h z = ∫ p : ℝ × ℝ, h (Complex.measurableEquivRealProd.symm p) :=
    (Complex.volume_preserving_equiv_real_prod.symm.integral_comp' h).symm
  have h3 : ∫ p : ℝ × ℝ, h (Complex.measurableEquivRealProd.symm p) =
      ∫ p in Icc (-R) R ×ˢ Icc (-R) R, h (Complex.measurableEquivRealProd.symm p) := by
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_).symm
    refine hh _ ?_
    simp only [Metric.mem_closedBall, dist_zero_right, not_le]
    have hp' : ¬ (p.1 ∈ Icc (-R) R ∧ p.2 ∈ Icc (-R) R) := fun hmem ↦ hp hmem
    have hre : (Complex.measurableEquivRealProd.symm p).re = p.1 := by
      simp [Complex.measurableEquivRealProd_symm_apply]
    have him : (Complex.measurableEquivRealProd.symm p).im = p.2 := by
      simp [Complex.measurableEquivRealProd_symm_apply]
    by_cases h1p : p.1 ∈ Icc (-R) R
    · have h2p : p.2 ∉ Icc (-R) R := fun h2' ↦ hp' ⟨h1p, h2'⟩
      have hgt : R < |p.2| := by
        rcases lt_or_ge R (-p.2) with ha | ha
        · exact lt_of_lt_of_le ha (neg_le_abs p.2)
        · have : R < p.2 := by
            by_contra hle
            exact h2p ⟨by linarith, not_lt.mp hle⟩
          exact lt_of_lt_of_le this (le_abs_self p.2)
      exact hgt.trans_le (him ▸ Complex.abs_im_le_norm _)
    · have hgt : R < |p.1| := by
        rcases lt_or_ge R (-p.1) with ha | ha
        · exact lt_of_lt_of_le ha (neg_le_abs p.1)
        · have : R < p.1 := by
            by_contra hle
            exact h1p ⟨by linarith, not_lt.mp hle⟩
          exact lt_of_lt_of_le this (le_abs_self p.1)
      exact hgt.trans_le (hre ▸ Complex.abs_re_le_norm _)
  rw [h1, h2, h3]

private lemma line_sq_le_integral_abs_mul {g dg : ℝ → ℝ} {a b x : ℝ}
    (ha : a ≤ x) (hx : x ≤ b) (hga : g a = 0) (hgb : g b = 0)
    (hd : ∀ s, HasDerivAt g (dg s) s) (hdg_cont : Continuous dg) (hg_cont : Continuous g) :
    (g x) ^ 2 ≤ ∫ s in a..b, |g s * dg s| := by
  have hsq_deriv : ∀ s, HasDerivAt (fun t ↦ (g t) ^ 2) (2 * (g s * dg s)) s := fun s ↦ by
    have hpow : HasDerivAt (fun t ↦ (g t) ^ 2) ((2 : ℕ) * g s ^ (2 - 1) * dg s) s :=
      (hd s).pow 2
    convert hpow using 1
    ring
  have hint_cont : Continuous (fun s ↦ 2 * (g s * dg s)) :=
    continuous_const.mul (hg_cont.mul hdg_cont)
  have hleft : ∫ s in a..x, 2 * (g s * dg s) = (g x) ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hsq_deriv s)
      (hint_cont.intervalIntegrable a x), hga]
    ring
  have hright : ∫ s in x..b, 2 * (g s * dg s) = -((g x) ^ 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hsq_deriv s)
      (hint_cont.intervalIntegrable x b), hgb]
    ring
  have h1 : (g x) ^ 2 ≤ ∫ s in a..x, |2 * (g s * dg s)| := by
    calc (g x) ^ 2 = |∫ s in a..x, 2 * (g s * dg s)| := by
          rw [hleft, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ∫ s in a..x, |2 * (g s * dg s)| := intervalIntegral.abs_integral_le_integral_abs ha
  have h2 : (g x) ^ 2 ≤ ∫ s in x..b, |2 * (g s * dg s)| := by
    calc (g x) ^ 2 = |∫ s in x..b, 2 * (g s * dg s)| := by
          rw [hright, abs_neg, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ∫ s in x..b, |2 * (g s * dg s)| := intervalIntegral.abs_integral_le_integral_abs hx
  have hint_abs : Continuous (fun s ↦ |2 * (g s * dg s)|) := hint_cont.abs
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint_abs.intervalIntegrable (μ := volume) a x)
    (hint_abs.intervalIntegrable (μ := volume) x b)
  have hsum : 2 * (g x) ^ 2 ≤ ∫ s in a..b, |2 * (g s * dg s)| := by linarith
  have hrew : ∫ s in a..b, |2 * (g s * dg s)| = 2 * ∫ s in a..b, |g s * dg s| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

private lemma memLp_of_continuous_compact {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [T2Space α] [BorelSpace α] {μ : Measure α} [IsLocallyFiniteMeasure μ] {Q : Set α}
    (hQ : IsCompact Q) {u : α → ℝ} (hu : Continuous u) :
    MemLp u 2 (μ.restrict Q) := by
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn hu.continuousOn
  have : IsFiniteMeasure (μ.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hQ.measure_lt_top⟩
  exact MemLp.of_bound hu.aestronglyMeasurable C
    (ae_restrict_of_forall_mem hQ.isClosed.measurableSet hC)

private lemma integral_abs_mul_le_sqrt_mul_sqrt_gen {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ∫ a, |u a * v a| ∂μ ≤
      Real.sqrt (∫ a, (u a) ^ 2 ∂μ) * Real.sqrt (∫ a, (v a) ^ 2 ∂μ) := by
  have hu' : MemLp (fun a ↦ |u a|) (ENNReal.ofReal 2) μ := by simpa using hu.norm
  have hv' : MemLp (fun a ↦ |v a|) (ENNReal.ofReal 2) μ := by simpa using hv.norm
  have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun a ↦ abs_nonneg (u a))
    (Eventually.of_forall fun a ↦ abs_nonneg (v a)) hu' hv'
  have hrew : (fun a ↦ |u a * v a|) = fun a ↦ |u a| * |v a| := funext fun a ↦ abs_mul _ _
  have hu_sq : (∫ a, |u a| ^ (2 : ℝ) ∂μ) = ∫ a, (u a) ^ 2 ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    dsimp only; rw [Real.rpow_two, sq_abs]
  have hv_sq : (∫ a, |v a| ^ (2 : ℝ) ∂μ) = ∫ a, (v a) ^ 2 ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    dsimp only; rw [Real.rpow_two, sq_abs]
  rw [hrew, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← hu_sq, ← hv_sq]
  exact h

/-- Two-dimensional Ladyzhenskaya inequality on `ℂ` for compactly supported $C^1$ functions:
$$\int_{\overline{B}(0, R)} f(z)^4 \, dz \le \frac{1}{2}
  \left(\int_{\overline{B}(0, R)} f(z)^2 \, dz\right)
  \left(\int_{\overline{B}(0, R)} ((\partial_x f(z))^2 + (\partial_y f(z))^2) \, dz\right).$$ -/
theorem ladyzhenskaya_closedBall_complex {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ}
    (hf : ContDiff ℝ 1 f) (hsupp : ∀ z : ℂ, R ≤ ‖z‖ → f z = 0) :
    ∫ z in closedBall (0 : ℂ) R, (f z) ^ 4 ≤
      (1 / 2 : ℝ) * (∫ z in closedBall (0 : ℂ) R, (f z) ^ 2) *
        ∫ z in closedBall (0 : ℂ) R, ((fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z Complex.I) ^ 2) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ f (Complex.measurableEquivRealProd.symm p)
  let gx : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ f (Complex.measurableEquivRealProd.symm p) 1
  let gy : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ f (Complex.measurableEquivRealProd.symm p) Complex.I
  have hf_diff : ∀ z : ℂ, HasFDerivAt f (fderiv ℝ f z) z :=
    fun z ↦ (hf.differentiable one_ne_zero z).hasFDerivAt
  have hg_cont : Continuous g := hf.continuous.comp continuous_measurableEquivRealProd_symm
  have hfd_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hgx_cont : Continuous gx :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp hfd_cont).comp
      continuous_measurableEquivRealProd_symm
  have hgy_cont : Continuous gy :=
    ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp hfd_cont).comp
      continuous_measurableEquivRealProd_symm
  have hdx : ∀ (y s : ℝ), HasDerivAt (fun t ↦ g (t, y)) (gx (s, y)) s := fun y s ↦ by
    have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 s := by
      have h0 : HasDerivAt (fun t : ℝ ↦ Complex.ofRealCLM t) (Complex.ofRealCLM 1) s :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)
      simpa [Complex.ofRealCLM_apply] using h0
    have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I) 1 s :=
      hof.add_const ((y : ℂ) * Complex.I)
    have heq : (fun t : ℝ ↦ g (t, y)) =
        fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * Complex.I) := by
      ext t; dsimp only [g]; rw [measurableEquivRealProd_symm_eq]
    rw [heq]
    have hcomp := (hf_diff ((s : ℂ) + (y : ℂ) * Complex.I)).comp_hasDerivAt s hline
    simpa only [Function.comp_def, gx, measurableEquivRealProd_symm_eq] using hcomp
  have hdy : ∀ (x t : ℝ), HasDerivAt (fun s ↦ g (x, s)) (gy (x, t)) t := fun x t ↦ by
    have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ Complex.ofRealCLM s) (Complex.ofRealCLM 1) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
      simpa [Complex.ofRealCLM_apply] using h0
    have hline : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (hof.mul_const Complex.I).const_add (x : ℂ)
    have heq : (fun s : ℝ ↦ g (x, s)) =
        fun s : ℝ ↦ f ((x : ℂ) + (s : ℂ) * Complex.I) := by
      ext s; dsimp only [g]; rw [measurableEquivRealProd_symm_eq]
    rw [heq]
    have hcomp := (hf_diff ((x : ℂ) + (t : ℂ) * Complex.I)).comp_hasDerivAt t hline
    simpa only [Function.comp_def, gy, measurableEquivRealProd_symm_eq] using hcomp
  have hbx : ∀ y : ℝ, g (-R, y) = 0 ∧ g (R, y) = 0 := fun y ↦ by
    have h1 : R ≤ ‖Complex.measurableEquivRealProd.symm (-R, y)‖ := by
      have hre : (Complex.measurableEquivRealProd.symm (-R, y)).re = -R := by
        simp [Complex.measurableEquivRealProd_symm_apply]
      calc R = |-R| := by rw [abs_neg, abs_of_pos hR]
        _ ≤ ‖Complex.measurableEquivRealProd.symm (-R, y)‖ := hre ▸ Complex.abs_re_le_norm _
    have h2 : R ≤ ‖Complex.measurableEquivRealProd.symm (R, y)‖ := by
      have hre : (Complex.measurableEquivRealProd.symm (R, y)).re = R := by
        simp [Complex.measurableEquivRealProd_symm_apply]
      calc R = |R| := (abs_of_pos hR).symm
        _ ≤ ‖Complex.measurableEquivRealProd.symm (R, y)‖ := hre ▸ Complex.abs_re_le_norm _
    exact ⟨hsupp _ h1, hsupp _ h2⟩
  have hby : ∀ x : ℝ, g (x, -R) = 0 ∧ g (x, R) = 0 := fun x ↦ by
    have h1 : R ≤ ‖Complex.measurableEquivRealProd.symm (x, -R)‖ := by
      have him : (Complex.measurableEquivRealProd.symm (x, -R)).im = -R := by
        simp [Complex.measurableEquivRealProd_symm_apply]
      calc R = |-R| := by rw [abs_neg, abs_of_pos hR]
        _ ≤ ‖Complex.measurableEquivRealProd.symm (x, -R)‖ := him ▸ Complex.abs_im_le_norm _
    have h2 : R ≤ ‖Complex.measurableEquivRealProd.symm (x, R)‖ := by
      have him : (Complex.measurableEquivRealProd.symm (x, R)).im = R := by
        simp [Complex.measurableEquivRealProd_symm_apply]
      calc R = |R| := (abs_of_pos hR).symm
        _ ≤ ‖Complex.measurableEquivRealProd.symm (x, R)‖ := him ▸ Complex.abs_im_le_norm _
    exact ⟨hsupp _ h1, hsupp _ h2⟩
  let A : ℝ → ℝ := fun y ↦ ∫ s in (-R)..R, |g (s, y) * gx (s, y)|
  let B : ℝ → ℝ := fun x ↦ ∫ t in (-R)..R, |g (x, t) * gy (x, t)|
  have hA_cont : Continuous A := by
    have hc : Continuous (Function.uncurry fun y s ↦ |g (s, y) * gx (s, y)|) :=
      ((hg_cont.comp (continuous_snd.prodMk continuous_fst)).mul
        (hgx_cont.comp (continuous_snd.prodMk continuous_fst))).abs
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc (-R) R
  have hB_cont : Continuous B := by
    have hc : Continuous (Function.uncurry fun x t ↦ |g (x, t) * gy (x, t)|) :=
      ((hg_cont.comp (continuous_fst.prodMk continuous_snd)).mul
        (hgy_cont.comp (continuous_fst.prodMk continuous_snd))).abs
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc (-R) R
  let I : Set ℝ := Icc (-R) R
  let Q : Set (ℝ × ℝ) := I ×ˢ I
  have hQ_comp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hpt : ∀ p ∈ Q, (g p) ^ 4 ≤ B p.1 * A p.2 := fun ⟨x, y⟩ hp ↦ by
    rcases hp with ⟨hx, hy⟩
    have hx_le : (g (x, y)) ^ 2 ≤ A y := line_sq_le_integral_abs_mul hx.1 hx.2
      (hbx y).1 (hbx y).2 (hdx y) (hgx_cont.comp (continuous_id.prodMk continuous_const))
      (hg_cont.comp (continuous_id.prodMk continuous_const))
    have hy_le : (g (x, y)) ^ 2 ≤ B x := line_sq_le_integral_abs_mul hy.1 hy.2
      (hby x).1 (hby x).2 (hdy x) (hgy_cont.comp (continuous_const.prodMk continuous_id))
      (hg_cont.comp (continuous_const.prodMk continuous_id))
    calc (g (x, y)) ^ 4 = (g (x, y)) ^ 2 * (g (x, y)) ^ 2 := by ring
      _ ≤ B x * A y := mul_le_mul hy_le hx_le (sq_nonneg _)
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _)
  have hint_g4 : IntegrableOn (fun p ↦ (g p) ^ 4) Q :=
    (hg_cont.pow 4).continuousOn.integrableOn_compact hQ_comp
  have hint_BA : IntegrableOn (fun p : ℝ × ℝ ↦ B p.1 * A p.2) Q :=
    ((hB_cont.comp continuous_fst).mul
      (hA_cont.comp continuous_snd)).continuousOn.integrableOn_compact hQ_comp
  have hmono : ∫ p in Q, (g p) ^ 4 ≤ (∫ x in I, B x) * (∫ y in I, A y) := by
    have h1 := setIntegral_mono_on hint_g4 hint_BA hQ_meas hpt
    rwa [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul] at h1
  have hle_RR : -R ≤ R := by linarith
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have hB_eq : ∫ x in I, B x = ∫ p in Q, |g p * gy p| := by
    have hcongr : ∫ x in I, B x = ∫ x in I, ∫ t in I, |g (x, t) * gy (x, t)| := by
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      dsimp only [B]
      rw [intervalIntegral.integral_of_le hle_RR, ← integral_Icc_eq_integral_Ioc]
    have hint_gy : IntegrableOn (fun p ↦ |g p * gy p|) Q (volume.prod volume) := by
      rw [← hvol]
      exact (hg_cont.mul hgy_cont).abs.continuousOn.integrableOn_compact hQ_comp
    rw [hcongr, hvol, ← MeasureTheory.setIntegral_prod (fun p ↦ |g p * gy p|) hint_gy]
  have hA_eq : ∫ y in I, A y = ∫ p in Q, |g p * gx p| := by
    have hcongr : ∫ y in I, A y = ∫ y in I, ∫ s in I, |g (s, y) * gx (s, y)| := by
      refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      dsimp only [A]
      rw [intervalIntegral.integral_of_le hle_RR, ← integral_Icc_eq_integral_Ioc]
    have hint_gx : IntegrableOn (fun p ↦ |g p * gx p|) Q :=
      (hg_cont.mul hgx_cont).abs.continuousOn.integrableOn_compact hQ_comp
    have hprod : Integrable (fun p ↦ |g p * gx p|)
        ((volume.restrict I).prod (volume.restrict I)) := by
      rwa [Measure.prod_restrict, ← hvol]
    rw [hcongr, ← MeasureTheory.integral_prod_symm _ hprod, Measure.prod_restrict, ← hvol]
  have hmem_g : MemLp g 2 (volume.restrict Q) := memLp_of_continuous_compact hQ_comp hg_cont
  have hmem_gx : MemLp gx 2 (volume.restrict Q) := memLp_of_continuous_compact hQ_comp hgx_cont
  have hmem_gy : MemLp gy 2 (volume.restrict Q) := memLp_of_continuous_compact hQ_comp hgy_cont
  have hcs_x := integral_abs_mul_le_sqrt_mul_sqrt_gen hmem_g hmem_gx
  have hcs_y := integral_abs_mul_le_sqrt_mul_sqrt_gen hmem_g hmem_gy
  set J : ℝ := ∫ p in Q, (g p) ^ 2
  set Ix : ℝ := ∫ p in Q, (gx p) ^ 2
  set Iy : ℝ := ∫ p in Q, (gy p) ^ 2
  have hJ_nn : 0 ≤ J := setIntegral_nonneg hQ_meas fun _ _ ↦ sq_nonneg _
  have hIx_nn : 0 ≤ Ix := setIntegral_nonneg hQ_meas fun _ _ ↦ sq_nonneg _
  have hIy_nn : 0 ≤ Iy := setIntegral_nonneg hQ_meas fun _ _ ↦ sq_nonneg _
  have hQ_bound : ∫ p in Q, (g p) ^ 4 ≤ (1 / 2 : ℝ) * J * (Ix + Iy) := by
    have hmul := mul_le_mul hcs_y hcs_x
      (setIntegral_nonneg hQ_meas fun _ _ ↦ abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have h1 : ∫ p in Q, (g p) ^ 4 ≤ (Real.sqrt J * Real.sqrt Iy) * (Real.sqrt J * Real.sqrt Ix) :=
      hmono.trans (by rwa [← hB_eq, ← hA_eq] at hmul)
    have hsq : 0 ≤ (Real.sqrt Ix - Real.sqrt Iy) ^ 2 := sq_nonneg _
    have ham : Real.sqrt Ix * Real.sqrt Iy ≤ (Ix + Iy) / 2 := by
      nlinarith [Real.sq_sqrt hIx_nn, Real.sq_sqrt hIy_nn]
    have hprod_eq : (Real.sqrt J * Real.sqrt Iy) * (Real.sqrt J * Real.sqrt Ix) =
        J * (Real.sqrt Ix * Real.sqrt Iy) := by
      calc (Real.sqrt J * Real.sqrt Iy) * (Real.sqrt J * Real.sqrt Ix)
          = (Real.sqrt J) ^ 2 * (Real.sqrt Ix * Real.sqrt Iy) := by ring
        _ = J * (Real.sqrt Ix * Real.sqrt Iy) := by rw [Real.sq_sqrt hJ_nn]
    rw [hprod_eq] at h1
    calc ∫ p in Q, (g p) ^ 4 ≤ J * (Real.sqrt Ix * Real.sqrt Iy) := h1
      _ ≤ J * ((Ix + Iy) / 2) := mul_le_mul_of_nonneg_left ham hJ_nn
      _ = (1 / 2 : ℝ) * J * (Ix + Iy) := by ring
  have hint_gx2 : IntegrableOn (fun p ↦ (gx p) ^ 2) Q :=
    (hgx_cont.pow 2).continuousOn.integrableOn_compact hQ_comp
  have hint_gy2 : IntegrableOn (fun p ↦ (gy p) ^ 2) Q :=
    (hgy_cont.pow 2).continuousOn.integrableOn_compact hQ_comp
  have hIx_add_Iy : Ix + Iy = ∫ p in Q, ((gx p) ^ 2 + (gy p) ^ 2) :=
    (integral_add hint_gx2 hint_gy2).symm
  have h_eq4 : ∫ z in closedBall (0 : ℂ) R, (f z) ^ 4 = ∫ p in Q, (g p) ^ 4 :=
    setIntegral_closedBall_eq_prod_Icc fun z hz ↦ by
      rw [(fderiv_eq_zero_of_outside hsupp hz).1, zero_pow (by norm_num)]
  have h_eq2 : ∫ z in closedBall (0 : ℂ) R, (f z) ^ 2 = J :=
    setIntegral_closedBall_eq_prod_Icc fun z hz ↦ by
      rw [(fderiv_eq_zero_of_outside hsupp hz).1, zero_pow (by norm_num)]
  have h_eqd : ∫ z in closedBall (0 : ℂ) R,
      ((fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z Complex.I) ^ 2) =
      ∫ p in Q, ((gx p) ^ 2 + (gy p) ^ 2) :=
    setIntegral_closedBall_eq_prod_Icc fun z hz ↦ by
      rw [(fderiv_eq_zero_of_outside hsupp hz).2]; simp
  rw [h_eq4, h_eq2, h_eqd, ← hIx_add_Iy]
  exact hQ_bound

/-! ### Polar reduction for compactly supported radial functions -/

private lemma integral_closedBall_comp_norm {R : ℝ} (hR : 0 < R) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) :
    ∫ z in closedBall (0 : ℂ) R, ψ ‖z‖ = (2 * Real.pi) * ∫ r in (0 : ℝ)..R, r * ψ r := by
  have hset : closedBall (0 : ℂ) R = {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ R} := by
    ext z; simp [dist_zero_right, norm_nonneg]
  have hcont : ContinuousOn (fun z : ℂ ↦ ψ ‖z‖) {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ R} :=
    (hψ.comp continuous_norm).continuousOn
  rw [hset, TauCeti.integral_annulus_eq_integral_circleMap le_rfl hR.le hcont]
  have hcongr : ∫ r in (0 : ℝ)..R, r • ∫ θ in -π..π, ψ ‖circleMap 0 r θ‖ =
      ∫ r in (0 : ℝ)..R, (2 * Real.pi) * (r * ψ r) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hR.le] at hr
    have hθ : ∫ θ in -π..π, ψ ‖circleMap 0 r θ‖ = ∫ _ in -π..π, ψ r := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [norm_circleMap_zero, abs_of_nonneg hr.1]
    rw [hθ, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul]

private lemma innerSL_complex_one (z : ℂ) : innerSL ℝ z (1 : ℂ) = z.re := by
  change inner ℝ z (1 : ℂ) = z.re
  rw [Complex.inner]
  simp

private lemma innerSL_complex_I (z : ℂ) : innerSL ℝ z Complex.I = z.im := by
  change inner ℝ z Complex.I = z.im
  rw [Complex.inner]
  simp

private lemma radial_comp_norm_contDiff_and_deriv {R : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ Ioo 0 R) :
    ContDiff ℝ 1 (fun z : ℂ ↦ φ ‖z‖) ∧
      (∀ z : ℂ, R ≤ ‖z‖ → φ ‖z‖ = 0) ∧
      ∀ z : ℂ, (fderiv ℝ (fun w : ℂ ↦ φ ‖w‖) z 1) ^ 2 +
          (fderiv ℝ (fun w : ℂ ↦ φ ‖w‖) z Complex.I) ^ 2 = (deriv φ ‖z‖) ^ 2 := by
  have h0_not : (0 : ℝ) ∉ tsupport φ := fun h ↦ (hsupp h).1.ne rfl
  have hev0 : φ =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp h0_not
  have hc0_lim : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝 (0 : ℂ)) (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto
  have hc0 : (fun z : ℂ ↦ φ ‖z‖) =ᶠ[𝓝 (0 : ℂ)] (fun _ ↦ (0 : ℝ)) := hc0_lim.eventually hev0
  have hcd : ContDiff ℝ 1 (fun z : ℂ ↦ φ ‖z‖) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hc0
    · exact hφ.contDiffAt.comp z (contDiffAt_norm (𝕜 := ℝ) hz)
  have hsupp_c : ∀ z : ℂ, R ≤ ‖z‖ → φ ‖z‖ = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ not_lt_of_ge hz (hsupp h).2
  refine ⟨hcd, hsupp_c, fun z ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · have hfd0 : fderiv ℝ (fun w : ℂ ↦ φ ‖w‖) 0 = 0 := by
      rw [hc0.fderiv_eq]; simp
    have hd0 : deriv φ 0 = 0 := hev0.deriv_eq.trans (deriv_const 0 (0 : ℝ))
    simp [hfd0, hd0]
  · have hnorm_d := TauCeti.hasFDerivAt_norm_of_ne (E := ℂ) hz
    have hphi_d := (hφ.differentiable one_ne_zero ‖z‖).hasDerivAt
    have hcomp := hphi_d.comp_hasFDerivAt z hnorm_d
    have hfd_eq : fderiv ℝ (fun w : ℂ ↦ φ ‖w‖) z =
        deriv φ ‖z‖ • (‖z‖⁻¹ • innerSL ℝ z) := hcomp.fderiv
    rw [hfd_eq]
    simp only [smul_apply, smul_eq_mul, innerSL_complex_one, innerSL_complex_I]
    have hsq_sum : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      have h1 := Complex.sq_norm z
      rw [Complex.normSq_apply] at h1
      linarith
    have hn0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    calc (deriv φ ‖z‖ * (‖z‖⁻¹ * z.re)) ^ 2 + (deriv φ ‖z‖ * (‖z‖⁻¹ * z.im)) ^ 2
        = (deriv φ ‖z‖) ^ 2 * (‖z‖⁻¹) ^ 2 * (z.re ^ 2 + z.im ^ 2) := by ring
      _ = (deriv φ ‖z‖) ^ 2 * (‖z‖⁻¹) ^ 2 * ‖z‖ ^ 2 := by rw [hsq_sum]
      _ = (deriv φ ‖z‖) ^ 2 := by field_simp [hn0]

private lemma integral_mul_pow_four_le_pi_of_compactC1 {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ Ioo 0 R) :
    ∫ r in (0 : ℝ)..R, r * (φ r) ^ 4 ≤
      Real.pi * (∫ r in (0 : ℝ)..R, r * (φ r) ^ 2) *
        (∫ r in (0 : ℝ)..R, r * (deriv φ r) ^ 2) := by
  obtain ⟨hf_cd, hf_supp, hf_grad⟩ := radial_comp_norm_contDiff_and_deriv hφ hsupp
  have hlad := ladyzhenskaya_closedBall_complex hR hf_cd hf_supp
  have hgrad_int :
      ∫ z in closedBall (0 : ℂ) R,
        ((fderiv ℝ (fun w : ℂ ↦ φ ‖w‖) z 1) ^ 2 +
          (fderiv ℝ (fun w : ℂ ↦ φ ‖w‖) z Complex.I) ^ 2) =
        ∫ z in closedBall (0 : ℂ) R, (deriv φ ‖z‖) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ hf_grad z
  rw [hgrad_int] at hlad
  have h1 : ∫ z in closedBall (0 : ℂ) R, (φ ‖z‖) ^ 4 =
      (2 * Real.pi) * ∫ r in (0 : ℝ)..R, r * (φ r) ^ 4 :=
    integral_closedBall_comp_norm hR (hφ.continuous.pow 4)
  have h2 : ∫ z in closedBall (0 : ℂ) R, (φ ‖z‖) ^ 2 =
      (2 * Real.pi) * ∫ r in (0 : ℝ)..R, r * (φ r) ^ 2 :=
    integral_closedBall_comp_norm hR (hφ.continuous.pow 2)
  have h3 : ∫ z in closedBall (0 : ℂ) R, (deriv φ ‖z‖) ^ 2 =
      (2 * Real.pi) * ∫ r in (0 : ℝ)..R, r * (deriv φ r) ^ 2 :=
    integral_closedBall_comp_norm hR ((hφ.continuous_deriv le_rfl).pow 2)
  rw [h1, h2, h3] at hlad
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hmul_le : (2 * Real.pi) * (∫ r in (0 : ℝ)..R, r * (φ r) ^ 4) ≤
      (2 * Real.pi) * (Real.pi * (∫ r in (0 : ℝ)..R, r * (φ r) ^ 2) *
        (∫ r in (0 : ℝ)..R, r * (deriv φ r) ^ 2)) := by
    linarith
  exact (mul_le_mul_iff_right₀ h2pi_pos).mp hmul_le

/-! ### Density extension to `VortexSpace R` and `IsAdmissible R u` -/

private lemma tendsto_integral_mul_pow_of_tendsto {R : ℝ} (hR : 0 < R) (p : ℕ)
    {u : ℕ → VortexSpace R} {u₀ : VortexSpace R}
    (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun m ↦ ∫ r in (0 : ℝ)..R, r * (u m r) ^ p) atTop
      (𝓝 (∫ r in (0 : ℝ)..R, r * (u₀ r) ^ p)) := by
  have hclose : ∀ᶠ m in atTop, ‖u m - u₀‖ < 1 := by
    simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hu 1 one_pos
  have hnorm_le : ∀ᶠ m in atTop, ‖u m‖ ≤ ‖u₀‖ + 1 :=
    hclose.mono fun m hm ↦ by
      have htri : ‖u m‖ ≤ ‖u m - u₀‖ + ‖u₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (u m - u₀) u₀
      linarith
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ ↦ R * (‖u₀‖ + 1) ^ p) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun m ↦ ?_
    rw [uIoc_of_le hR.le]
    exact ((continuousOn_id.mul (((u m).continuousOn_Icc hR).pow p)).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · refine hnorm_le.mono fun m hm ↦ Eventually.of_forall fun r hr ↦ ?_
    rw [uIoc_of_le hR.le] at hr
    have hr_icc : r ∈ Icc 0 R := Ioc_subset_Icc_self hr
    have hu_abs : |u m r| ≤ ‖u₀‖ + 1 := ((u m).abs_apply_le_norm hR hr_icc).trans hm
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr_icc.1, abs_pow]
    exact mul_le_mul hr.2 (pow_le_pow_left₀ (abs_nonneg _) hu_abs p) (by positivity) hR.le
  · refine Eventually.of_forall fun r hr ↦ ?_
    rw [uIoc_of_le hR.le] at hr
    have hr_icc : r ∈ Icc 0 R := Ioc_subset_Icc_self hr
    have hpt : Tendsto (fun m ↦ u m r) atTop (𝓝 (u₀ r)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp hu)
      simpa only [Real.norm_eq_abs, ← VortexSpace.sub_apply] using
        (u m - u₀).abs_apply_le_norm hR hr_icc
    exact tendsto_const_nhds.mul (hpt.pow p)

private lemma tendsto_integral_mul_deriv_sq_of_tendsto {R : ℝ} (hR : 0 < R)
    {u : ℕ → VortexSpace R} {u₀ : VortexSpace R}
    (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun m ↦ ∫ r in (0 : ℝ)..R, r * (deriv (u m) r) ^ 2) atTop
      (𝓝 (∫ r in (0 : ℝ)..R, r * (deriv u₀ r) ^ 2)) := by
  have hcont : Continuous (fun v : VortexSpace R ↦ ‖weightedDerivCLM R v‖ ^ 2) :=
    ((weightedDerivCLM R).continuous.norm).pow 2
  have hlim := (hcont.tendsto u₀).comp hu
  simpa only [Function.comp_def, weightedDerivCLM_apply, VortexSpace.norm_weightedDeriv_sq hR]
    using hlim

/-- Sharp two-dimensional radial Gagliardo--Nirenberg inequality on `VortexSpace R`:
$$\int_0^R r u(r)^4 \, dr \le \pi \left(\int_0^R r u(r)^2 \, dr\right)
  \left(\int_0^R r (u'(r))^2 \, dr\right).$$ -/
theorem integral_mul_pow_four_le_pi_mul_integrals {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 ≤
      Real.pi * (∫ r in (0 : ℝ)..R, r * (u r) ^ 2) *
        (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) := by
  obtain ⟨φ, hφ, hlim⟩ := u.exists_seq_smoothCompact_tendsto hR
  let v : ℕ → VortexSpace R := fun m ↦
    VortexSpace.ofCompactC1 hR ((hφ m).1.of_le (by simp)) (hφ m).2
  have hseq : ∀ m, ∫ r in (0 : ℝ)..R, r * (v m r) ^ 4 ≤
      Real.pi * (∫ r in (0 : ℝ)..R, r * (v m r) ^ 2) *
        (∫ r in (0 : ℝ)..R, r * (deriv (v m) r) ^ 2) := fun m ↦ by
    have hm := integral_mul_pow_four_le_pi_of_compactC1 hR ((hφ m).1.of_le (by simp)) (hφ m).2
    simpa only [v, VortexSpace.ofCompactC1_apply, VortexSpace.deriv_ofCompactC1] using hm
  have hlhs := tendsto_integral_mul_pow_of_tendsto hR 4 hlim
  have hrhs1 := tendsto_integral_mul_pow_of_tendsto hR 2 hlim
  have hrhs2 := tendsto_integral_mul_deriv_sq_of_tendsto hR hlim
  have hrhs : Tendsto (fun m ↦ Real.pi * (∫ r in (0 : ℝ)..R, r * (v m r) ^ 2) *
      (∫ r in (0 : ℝ)..R, r * (deriv (v m) r) ^ 2)) atTop
      (𝓝 (Real.pi * (∫ r in (0 : ℝ)..R, r * (u r) ^ 2) *
        (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2))) :=
    (tendsto_const_nhds.mul hrhs1).mul hrhs2
  exact le_of_tendsto_of_tendsto' hlhs hrhs hseq

/-- Radial Gagliardo--Nirenberg inequality `(GN)` on `VortexSpace R`:
$$\int_0^R r u(r)^4 \, dr \le 4\pi \left(\int_0^R r u(r)^2 \, dr\right)
  \left(\int_0^R r (u'(r))^2 \, dr\right).$$ -/
theorem integral_mul_pow_four_le_gn {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 ≤
      4 * Real.pi * (∫ r in (0 : ℝ)..R, r * (u r) ^ 2) *
        (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) := by
  have hA : 0 ≤ ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 :=
    intervalIntegral.integral_nonneg hR.le fun _ hr ↦ mul_nonneg hr.1 (sq_nonneg _)
  have hB : 0 ≤ ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2 :=
    intervalIntegral.integral_nonneg hR.le fun _ hr ↦ mul_nonneg hr.1 (sq_nonneg _)
  have hpi : Real.pi ≤ 4 * Real.pi := by linarith [Real.pi_pos]
  calc ∫ r in (0 : ℝ)..R, r * (u r) ^ 4
      ≤ Real.pi * (∫ r in (0 : ℝ)..R, r * (u r) ^ 2) *
          (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) :=
        integral_mul_pow_four_le_pi_mul_integrals hR u
    _ ≤ (4 * Real.pi) * (∫ r in (0 : ℝ)..R, r * (u r) ^ 2) *
          (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi hA) hB

/-- Beam-power form of the radial Gagliardo--Nirenberg inequality on `VortexSpace R`:
$$\int_0^R r u(r)^4 \, dr \le 2 P(u) \int_0^R r (u'(r))^2 \, dr.$$ -/
theorem integral_mul_pow_four_le_two_beamPower {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 ≤
      2 * beamPower R u * (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) := by
  have h := integral_mul_pow_four_le_gn hR u
  rwa [show 4 * Real.pi * (∫ r in (0 : ℝ)..R, r * (u r) ^ 2) = 2 * beamPower R u by
    rw [beamPower_def]; ring] at h

private lemma intervalIntegral_congr_Ioo {R : ℝ} (hR : 0 < R) {g₁ g₂ : ℝ → ℝ}
    (h : ∀ r ∈ Ioo 0 R, g₁ r = g₂ r) :
    ∫ r in (0 : ℝ)..R, g₁ r = ∫ r in (0 : ℝ)..R, g₂ r := by
  rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- Sharp radial Gagliardo--Nirenberg inequality with constant $\pi$ for admissible functions. -/
theorem integral_mul_pow_four_le_pi_mul_integrals_ofAdmissible {R : ℝ} (hR : 0 < R)
    {u : ℝ → ℝ} (hu : IsAdmissible R u) :
    ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 ≤
      Real.pi * (∫ r in (0 : ℝ)..R, r * (u r) ^ 2) *
        (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) := by
  let v := VortexSpace.ofAdmissible hR hu
  have h := integral_mul_pow_four_le_pi_mul_integrals hR v
  have h4 : ∫ r in (0 : ℝ)..R, r * (v r) ^ 4 = ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 :=
    intervalIntegral_congr_Ioo hR fun r hr ↦ by
      rw [VortexSpace.ofAdmissible_apply hR hu (Ioo_subset_Icc_self hr)]
  have h2 : ∫ r in (0 : ℝ)..R, r * (v r) ^ 2 = ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 :=
    intervalIntegral_congr_Ioo hR fun r hr ↦ by
      rw [VortexSpace.ofAdmissible_apply hR hu (Ioo_subset_Icc_self hr)]
  have hd : ∫ r in (0 : ℝ)..R, r * (deriv v r) ^ 2 = ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2 :=
    intervalIntegral_congr_Ioo hR fun r hr ↦ by
      rw [VortexSpace.deriv_ofAdmissible hR hu hr]
  rwa [h4, h2, hd] at h

/-- Radial Gagliardo--Nirenberg inequality `(GN)` for admissible functions on `[0, R]`. -/
theorem integral_mul_pow_four_le_gn_ofAdmissible {R : ℝ} (hR : 0 < R)
    {u : ℝ → ℝ} (hu : IsAdmissible R u) :
    ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 ≤
      4 * Real.pi * (∫ r in (0 : ℝ)..R, r * (u r) ^ 2) *
        (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) := by
  let v := VortexSpace.ofAdmissible hR hu
  have h := integral_mul_pow_four_le_gn hR v
  have h4 : ∫ r in (0 : ℝ)..R, r * (v r) ^ 4 = ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 :=
    intervalIntegral_congr_Ioo hR fun r hr ↦ by
      rw [VortexSpace.ofAdmissible_apply hR hu (Ioo_subset_Icc_self hr)]
  have h2 : ∫ r in (0 : ℝ)..R, r * (v r) ^ 2 = ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 :=
    intervalIntegral_congr_Ioo hR fun r hr ↦ by
      rw [VortexSpace.ofAdmissible_apply hR hu (Ioo_subset_Icc_self hr)]
  have hd : ∫ r in (0 : ℝ)..R, r * (deriv v r) ^ 2 = ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2 :=
    intervalIntegral_congr_Ioo hR fun r hr ↦ by
      rw [VortexSpace.deriv_ofAdmissible hR hu hr]
  rwa [h4, h2, hd] at h

/-- Beam-power form of `(GN)` for admissible functions on `[0, R]`. -/
theorem integral_mul_pow_four_le_two_beamPower_ofAdmissible {R : ℝ} (hR : 0 < R)
    {u : ℝ → ℝ} (hu : IsAdmissible R u) :
    ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 ≤
      2 * beamPower R u * (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) := by
  have h := integral_mul_pow_four_le_gn_ofAdmissible hR hu
  rwa [show 4 * Real.pi * (∫ r in (0 : ℝ)..R, r * (u r) ^ 2) = 2 * beamPower R u by
    rw [beamPower_def]; ring] at h

end Papers.arxiv_1209_1449

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Kitavtsev, "Coarsening rates for the
   dynamics of slipping droplets", arXiv:1207.1057, https://arxiv.org/abs/1207.1057, DOI:
   https://doi.org/10.1017/S0956792513000314. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_1207_1057.CollisionModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuum Coarsening Law and Appendix B Discrete-to-Continuum Recovery

This module formalizes the continuum coarsening law, the equivalence between its two integral
representations, its evaluation on step survival distributions, and the Appendix B large-droplet
limit from Section 3 and Appendix B of Georgy Kitavtsev's paper
*Coarsening rates for the dynamics of slipping droplets* (`arXiv:1207.1057`), in Lean with standard
axioms.

## Main declarations

- `survivalFraction`, `coarseningTimeMs7`, `coarseningTimeCRL`: survival fraction `n(d)` and the
  two integral representations of the continuum coarsening law `T(d)`.
- `coarseningTimeMs7_eq_coarseningTimeCRL`,
  `coarseningTimeMs7_eq_coarseningTimeCRL_survivalFraction`: equivalence of `coarseningTimeMs7`
  and `coarseningTimeCRL` under open-interval differentiability (`Ioo 0 d`) and direct
  specialization to `survivalFraction f`.
- `stepSurvival`, `coarseningTimeCRL_stepSurvival`, `tendsto_discreteCoarseningTime_div_atTop`:
  recovery of the discrete coarsening law from `coarseningTimeCRL` for a step survival function
  and convergence of the rescaled discrete law `discreteCoarseningTime / N` as `N → ∞`.

## Source correspondence

- Section 3, eq. (3.12)–(3.14): `survivalFraction`, `coarseningTimeMs7`,
  `coarseningTimeCRL`, `coarseningTimeMs7_eq_coarseningTimeCRL`,
  `coarseningTimeMs7_eq_coarseningTimeCRL_survivalFraction`.
- Section 3, eq. (3.15) and Appendix B, eq. (B.1): `stepSurvival`, `coarseningTimeCRL_stepSurvival`,
  `tendsto_discreteCoarseningTime_div_atTop`.

## Formalization Notes

- Appendix B, eq. (B.1) retains an unscaled factor `N` on `d_p` despite the `1 / N`
  rescaling and fixes the outer index `m` inside the logarithm sum;
  `coarseningTimeCRL_stepSurvival` and `tendsto_discreteCoarseningTime_div_atTop` formalize the
  repaired `1 / N`-rescaled limit with running index `p`.
- `coarseningTimeMs7_eq_coarseningTimeCRL` requires `HasDerivAt n (-f x) x` only on `Ioo 0 d`
  (with `ContinuousOn n (Icc 0 d)`), ensuring applicability to `n = survivalFraction f` when
  `f(0⁺) > 0` (`f(x) = 0` for `x ≤ 0`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_1207_1057

/-! ## Section 4: Continuum coarsening law and Appendix B discrete recovery -/

/-- Survival fraction `n(d) = 1 - ∫ x in 0..d, f x`. -/
def survivalFraction (f : ℝ → ℝ) (d : ℝ) : ℝ :=
  1 - ∫ x in (0 : ℝ)..d, f x

theorem survivalFraction_def (f : ℝ → ℝ) (d : ℝ) :
    survivalFraction f d = 1 - ∫ x in (0 : ℝ)..d, f x := rfl

/-- Integral form of the continuum coarsening law. -/
def coarseningTimeMs7 (B : ℝ) (f : ℝ → ℝ) (d : ℝ) : ℝ :=
  (1 / B) * ∫ x in (0 : ℝ)..d,
    (x + ∫ y in (0 : ℝ)..x, (y - x) * f y) * f x / (1 - ∫ y in (0 : ℝ)..x, f y)

theorem coarseningTimeMs7_def (B : ℝ) (f : ℝ → ℝ) (d : ℝ) :
    coarseningTimeMs7 B f d = (1 / B) * ∫ x in (0 : ℝ)..d,
      (x + ∫ y in (0 : ℝ)..x, (y - x) * f y) * f x / (1 - ∫ y in (0 : ℝ)..x, f y) := rfl

/-- Entropy-like form of the continuum coarsening law. -/
def coarseningTimeCRL (B : ℝ) (n : ℝ → ℝ) (d : ℝ) : ℝ :=
  (1 / B) * ∫ x in (0 : ℝ)..d, n x * Real.log (n x / n d)

theorem coarseningTimeCRL_def (B : ℝ) (n : ℝ → ℝ) (d : ℝ) :
    coarseningTimeCRL B n d = (1 / B) * ∫ x in (0 : ℝ)..d, n x * Real.log (n x / n d) := rfl

/-- Equivalence between `coarseningTimeMs7` and `coarseningTimeCRL` via integration by parts. -/
theorem coarseningTimeMs7_eq_coarseningTimeCRL (B : ℝ) {d : ℝ} {f n : ℝ → ℝ} (hd : 0 ≤ d)
    (hf : ContinuousOn f (Icc 0 d)) (hn_cont : ContinuousOn n (Icc 0 d))
    (hn_deriv : ∀ x ∈ Ioo 0 d, HasDerivAt n (-f x) x)
    (hn0 : n 0 = 1) (hn_pos : ∀ x ∈ Icc 0 d, 0 < n x) :
    coarseningTimeMs7 B f d = coarseningTimeCRL B n d := by
  rw [coarseningTimeMs7_def, coarseningTimeCRL_def]
  congr 1
  let nC : ℝ → ℝ := fun x ↦ n (max 0 (min d x))
  have hnC_cont : Continuous nC := hn_cont.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    fun x ↦ ⟨le_max_left 0 _, max_le hd (min_le_left d x)⟩
  have hnC_eq : ∀ x ∈ Icc 0 d, nC x = n x := fun x hx ↦ by
    simp only [nC, min_eq_right hx.2, max_eq_right hx.1]
  let NC : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, nC y
  have hNC_deriv : ∀ x : ℝ, HasDerivAt NC (nC x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hnC_cont.intervalIntegrable 0 x)
      hnC_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hnC_cont.continuousAt
  have hNC_cont : Continuous NC := Differentiable.continuous fun x ↦ (hNC_deriv x).differentiableAt
  have h_sub_deriv : ∀ x ∈ Icc 0 d,
      1 - ∫ y in (0 : ℝ)..x, f y = n x ∧ x + ∫ y in (0 : ℝ)..x, (y - x) * f y = NC x := by
    intro x hx
    have hsub : Icc 0 x ⊆ Icc 0 d := Icc_subset_Icc_right hx.2
    have hfx_int : IntervalIntegrable f volume 0 x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]
      exact (hf.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hftc1 : ∫ y in (0 : ℝ)..x, f y = (-n x) - (-n 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (hn_cont.mono hsub).neg
        (fun y hy ↦ (hn_deriv y (Ioo_subset_Ioo_right hx.2 hy)).neg.congr_deriv (neg_neg _))
        hfx_int
    have hibp : ∫ y in (0 : ℝ)..x, (y - x) * f y =
        (x - x) * (-n x) - (0 - x) * (-n 0) - ∫ y in (0 : ℝ)..x, (1 : ℝ) * (-n y) :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (u := fun y ↦ y - x) (u' := fun _ ↦ 1) (v := fun y ↦ -n y) (v' := f)
        (continuous_id.sub continuous_const).continuousOn
        (by rw [uIcc_of_le hx.1]; exact (hn_cont.mono hsub).neg)
        (fun y _ ↦ (hasDerivAt_id y).sub_const x)
        (fun y hy ↦ by
          rw [min_eq_left hx.1, max_eq_right hx.1] at hy
          exact (hn_deriv y (Ioo_subset_Ioo_right hx.2 hy)).neg.congr_deriv (neg_neg _))
        (continuous_const.intervalIntegrable 0 x) hfx_int
    have hn_eq_nC : ∫ y in (0 : ℝ)..x, n y = NC x := intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hx.1] at hy; exact (hnC_eq y (hsub hy)).symm
    refine ⟨by rw [hftc1, hn0]; linarith, ?_⟩
    rw [hibp, hn0]
    simp only [sub_self, zero_mul, zero_sub, mul_neg, one_mul, intervalIntegral.integral_neg]
    rw [hn_eq_nC]; ring
  have hlhs_eq : ∫ x in (0 : ℝ)..d, (x + ∫ y in (0 : ℝ)..x, (y - x) * f y) * f x /
      (1 - ∫ y in (0 : ℝ)..x, f y) = ∫ x in (0 : ℝ)..d, NC x * f x / n x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le hd] at hx; rcases h_sub_deriv x hx with ⟨h1, h2⟩; rw [h1, h2]
  rw [hlhs_eq]
  have hnd_pos : 0 < n d := hn_pos d ⟨hd, le_rfl⟩
  let F : ℝ → ℝ := fun x ↦ NC x * Real.log (n x / n d)
  have hF_deriv : ∀ x ∈ Ioo 0 d,
      HasDerivAt F (n x * Real.log (n x / n d) - NC x * f x / n x) x := fun x hx ↦ by
    have hnx_pos : 0 < n x := hn_pos x (Ioo_subset_Icc_self hx)
    have hlog_deriv : HasDerivAt (fun y ↦ Real.log (n y / n d)) (-f x / n x) x := by
      have hcomp := ((hn_deriv x hx).div_const (n d)).log (ne_of_gt (div_pos hnx_pos hnd_pos))
      convert hcomp using 1; field_simp [ne_of_gt hnx_pos, ne_of_gt hnd_pos]
    convert ((hNC_deriv x).congr_deriv (hnC_eq x (Ioo_subset_Icc_self hx))).mul hlog_deriv using 1
    ring
  have hcont1 : ContinuousOn (fun x ↦ n x * Real.log (n x / n d)) (Icc 0 d) :=
    hn_cont.mul (ContinuousOn.log (hn_cont.div_const _) fun x hx ↦
      ne_of_gt (div_pos (hn_pos x hx) hnd_pos))
  have hcont2 : ContinuousOn (fun x ↦ NC x * f x / n x) (Icc 0 d) :=
    (hNC_cont.continuousOn.mul hf).div hn_cont fun x hx ↦ ne_of_gt (hn_pos x hx)
  have hint1 : IntervalIntegrable (fun x ↦ n x * Real.log (n x / n d)) volume 0 d := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd]
    exact hcont1.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint2 : IntervalIntegrable (fun x ↦ NC x * f x / n x) volume 0 d := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd]
    exact hcont2.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF_cont : ContinuousOn F (Icc 0 d) :=
    hNC_cont.continuousOn.mul (ContinuousOn.log (hn_cont.div_const _) fun x hx ↦
      ne_of_gt (div_pos (hn_pos x hx) hnd_pos))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd hF_cont hF_deriv
    (hint1.sub hint2)
  have hFd : F d = 0 := by simp [F, ne_of_gt hnd_pos]
  have hF0 : F 0 = 0 := by simp [F, NC]
  rw [hFd, hF0, sub_zero, intervalIntegral.integral_sub hint1 hint2] at hftc
  linarith

/-- Specialization of `coarseningTimeMs7_eq_coarseningTimeCRL` to `n = survivalFraction f` for
any continuous density `f` on `[0, d]` with positive survival fraction on `[0, d]`. -/
theorem coarseningTimeMs7_eq_coarseningTimeCRL_survivalFraction (B : ℝ) {d : ℝ} {f : ℝ → ℝ}
    (hd : 0 ≤ d) (hf : ContinuousOn f (Icc 0 d))
    (hn_pos : ∀ x ∈ Icc 0 d, 0 < survivalFraction f x) :
    coarseningTimeMs7 B f d = coarseningTimeCRL B (survivalFraction f) d := by
  have hint : IntegrableOn f (uIcc 0 d) volume := by
    rw [uIcc_of_le hd]
    exact hf.integrableOn_Icc
  have hn_cont : ContinuousOn (survivalFraction f) (Icc 0 d) := by
    have hc := intervalIntegral.continuousOn_primitive_interval hint
    rw [uIcc_of_le hd] at hc
    exact ((continuousOn_const : ContinuousOn (fun _ ↦ (1 : ℝ)) (Icc 0 d)).sub hc).congr
      fun x _ ↦ (survivalFraction_def f x).symm
  have hn_deriv : ∀ x ∈ Ioo 0 d, HasDerivAt (survivalFraction f) (-f x) x := fun x hx ↦ by
    have hix : IntervalIntegrable f volume 0 x :=
      (hf.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le
    have hmeas : StronglyMeasurableAtFilter f (𝓝 x) volume :=
      (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
    have hcont : ContinuousAt f x := hf.continuousAt (Icc_mem_nhds hx.1 hx.2)
    exact ((hasDerivAt_const x 1).sub
      (intervalIntegral.integral_hasDerivAt_right hix hmeas hcont)).congr_deriv (zero_sub _)
  have hn0 : survivalFraction f 0 = 1 := by simp [survivalFraction_def]
  exact coarseningTimeMs7_eq_coarseningTimeCRL B hd hf hn_cont hn_deriv hn0 hn_pos

/-- Step survival function `n(x) = ∑_{p} p_p · 1_{x < d_p}` for a discrete `k`-family distance
distribution. -/
def stepSurvival {k : ℕ} (dVals pVals : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ p : Fin k, if x < dVals p then pVals p else 0

theorem stepSurvival_def {k : ℕ} (dVals pVals : Fin k → ℝ) (x : ℝ) :
    stepSurvival dVals pVals x = ∑ p : Fin k, if x < dVals p then pVals p else 0 := rfl

private theorem stepSurvival_eq_Iic {k : ℕ} {dVals : Fin k → ℝ} (hd : StrictAnti dVals)
    (pVals : Fin k → ℝ) {p : Fin k} {x : ℝ} (hx_lt : x < dVals p)
    (hx_ge : ∀ q : Fin k, p < q → dVals q ≤ x) :
    stepSurvival dVals pVals x = ∑ q ∈ Finset.Iic p, pVals q := by
  rw [stepSurvival_def, ← Finset.sum_filter]; congr 1; ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
  refine ⟨fun hxq ↦ by_contra fun hqp ↦
    absurd (lt_of_le_of_lt (hx_ge q (not_le.mp hqp)) hxq) (lt_irrefl _),
    fun hqp ↦ lt_of_lt_of_le hx_lt (hd.antitone hqp)⟩

private theorem stepSurvival_at_val {k : ℕ} {dVals : Fin k → ℝ} (hd : StrictAnti dVals)
    (pVals : Fin k → ℝ) (m : Fin k) :
    stepSurvival dVals pVals (dVals m) = ∑ q ∈ Finset.Iio m, pVals q := by
  rw [stepSurvival_def, ← Finset.sum_filter]; congr 1; ext q; simp [hd.lt_iff_gt]

private theorem integral_const_of_eqOn_Ioo {a b c : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ∀ x ∈ Ioo a b, g x = c) :
    IntervalIntegrable g volume a b ∧ ∫ x in a..b, g x = (b - a) * c := by
  have hg_Ioc : IntegrableOn g (Ioc a b) volume :=
    ((integrableOn_const measure_Ioo_lt_top.ne).congr_fun
      (fun x hx ↦ (hg x hx).symm) measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc a b → g x = c := by
    have hne : ∀ᵐ x ∂volume, x ≠ b := ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [hne] with x hx hxmem
    rw [uIoc_of_le hab] at hxmem; exact hg x ⟨hxmem.1, lt_of_le_of_ne hxmem.2 hx⟩
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hg_Ioc, ?_⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]

private theorem finset_sum_log_ratio {k : ℕ} (pVals : Fin k → ℝ) (hp_pos : ∀ p, 0 < pVals p)
    {m p : Fin k} (hm : 1 ≤ (m : ℕ)) (hmp : m ≤ p) :
    Real.log ((∑ q ∈ Finset.Iic p, pVals q) / (∑ q ∈ Finset.Iio m, pVals q)) =
      ∑ r ∈ Finset.Icc m p,
        Real.log ((∑ q ∈ Finset.Iic r, pVals q) / (∑ q ∈ Finset.Iio r, pVals q)) := by
  have hS_le_pos : ∀ r : Fin k, 0 < ∑ q ∈ Finset.Iic r, pVals q := fun r ↦
    Finset.sum_pos (fun q _ ↦ hp_pos q) ⟨r, Finset.mem_Iic.mpr le_rfl⟩
  have hS_lt_pos : ∀ r : Fin k, 1 ≤ (r : ℕ) → 0 < ∑ q ∈ Finset.Iio r, pVals q := fun r hr ↦
    Finset.sum_pos (fun q _ ↦ hp_pos q)
      ⟨⟨0, by omega⟩, by rw [Finset.mem_Iio, Fin.lt_def]; exact hr⟩
  have haux : ∀ d : ℕ, ∀ r : Fin k, m ≤ r → r.1 - m.1 = d →
      Real.log ((∑ q ∈ Finset.Iic r, pVals q) / (∑ q ∈ Finset.Iio m, pVals q)) =
        ∑ s ∈ Finset.Icc m r,
          Real.log ((∑ q ∈ Finset.Iic s, pVals q) / (∑ q ∈ Finset.Iio s, pVals q)) := by
    intro d
    induction d with
    | zero => intro r hmr hd0; have hrm : r = m := Fin.ext (by omega); subst hrm; simp
    | succ d ih =>
      intro r hmr hdiff
      have hm_lt_r : m < r := lt_of_le_of_ne hmr (fun h ↦ by subst h; omega)
      let rPrev : Fin k := ⟨r.1 - 1, by omega⟩
      have hmrPrev : m ≤ rPrev := by rw [Fin.le_def]; simp [rPrev]; omega
      have hIcc_split : Finset.Icc m r = insert r (Finset.Icc m rPrev) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert, Fin.le_def, Fin.ext_iff, rPrev]; omega
      have hr_notin : r ∉ Finset.Icc m rPrev := by
        rw [Finset.mem_Icc, not_and]; intro _; rw [Fin.le_def]; simp [rPrev]; omega
      have hlt_eq : Finset.Iio r = Finset.Iic rPrev := by
        ext s; simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, rPrev]; omega
      rw [hIcc_split, Finset.sum_insert hr_notin,
        ← ih rPrev hmrPrev (by simp [rPrev]; omega), hlt_eq]
      have h1 : 0 < (∑ q ∈ Finset.Iic rPrev, pVals q) / (∑ q ∈ Finset.Iio m, pVals q) :=
        div_pos (hS_le_pos rPrev) (hS_lt_pos m hm)
      have h2 : 0 < (∑ q ∈ Finset.Iic r, pVals q) / (∑ q ∈ Finset.Iic rPrev, pVals q) :=
        div_pos (hS_le_pos r) (hS_le_pos rPrev)
      rw [← Real.log_mul (ne_of_gt h2) (ne_of_gt h1)]
      congr 1; field_simp [ne_of_gt (hS_le_pos rPrev), ne_of_gt (hS_lt_pos m hm)]
  exact haux (p.1 - m.1) p hmp rfl

private theorem finset_sum_Ici_delta {k : ℕ} (dVals : Fin k → ℝ) :
    ∀ d : ℕ, ∀ a : Fin k, k - 1 - a.1 = d →
      ∑ p ∈ Finset.Ici a,
        (if h : (p : ℕ) + 1 < k then dVals p - dVals ⟨p.1 + 1, h⟩ else dVals p) = dVals a := by
  intro d
  induction d with
  | zero =>
    intro a ha
    have ha_lt := a.isLt
    have ha_val : a.1 = k - 1 := by omega
    have hIci : Finset.Ici a = {a} := by
      ext p; have hp_lt := p.isLt
      simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
    have hnot : ¬ (a : ℕ) + 1 < k := by omega
    simp [hIci, hnot]
  | succ d ih =>
    intro a ha
    have ha1 : (a : ℕ) + 1 < k := by omega
    let aNext : Fin k := ⟨a.1 + 1, ha1⟩
    have hIci : Finset.Ici a = insert a (Finset.Ici aNext) := by
      ext p; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff, aNext]; omega
    have ha_notin : a ∉ Finset.Ici aNext := by rw [Finset.mem_Ici, Fin.le_def]; simp [aNext]
    rw [hIci, Finset.sum_insert ha_notin, ih aNext (by simp [aNext]; omega)]
    simp only [ha1, ↓reduceDIte]; ring

private theorem sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, (f r - f (r + 1)) = f a - f b := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.le_of_lt_succ hlt), ih (Nat.le_of_lt_succ hlt)]; ring

private theorem sum_Iic_add_Ioi {k : ℕ} {M : Type*} [AddCommMonoid M]
    (m : Fin k) (f : Fin k → M) :
    (∑ p ∈ Finset.Iic m, f p) + ∑ p ∈ Finset.Ioi m, f p = ∑ p : Fin k, f p := by
  have h1 : Finset.Iic m = Finset.univ.filter (· ≤ m) := by ext; simp
  have h2 : Finset.Ioi m = Finset.univ.filter (fun p ↦ ¬ p ≤ m) := by ext; simp
  rw [h1, h2]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ m) f

private theorem insert_Ioi_eq_Ici {k : ℕ} (p : Fin k) :
    insert p (Finset.Ioi p) = Finset.Ici p := by
  ext q; simp [le_iff_eq_or_lt]

private theorem insert_Iio_eq_Iic {k : ℕ} (p : Fin k) :
    insert p (Finset.Iio p) = Finset.Iic p := by
  ext q; simp [le_iff_eq_or_lt]

/-- Recovery of the discrete coarsening law from `coarseningTimeCRL` applied to the step survival
function `stepSurvival dVals pVals`. -/
theorem coarseningTimeCRL_stepSurvival {k : ℕ} (B : ℝ) {dVals pVals : Fin k → ℝ}
    (hd : StrictAnti dVals) (hd_pos : ∀ p, 0 < dVals p) (hp_pos : ∀ p, 0 < pVals p)
    (hp_sum : ∑ p, pVals p = 1) {m : Fin k} (hm : 1 ≤ (m : ℕ)) :
    coarseningTimeCRL B (stepSurvival dVals pVals) (dVals m) =
      ∑ p ∈ Finset.Ici m,
        (1 / B) * (dVals p + ∑ q ∈ Finset.Ici p, (dVals q - dVals p) * pVals q) *
          Real.log ((∑ q ∈ Finset.Iic p, pVals q) / (∑ q ∈ Finset.Iio p, pVals q)) := by
  let S_le : Fin k → ℝ := fun p ↦ ∑ q ∈ Finset.Iic p, pVals q
  let S_lt : Fin k → ℝ := fun p ↦ ∑ q ∈ Finset.Iio p, pVals q
  let Δ : Fin k → ℝ := fun p ↦
    if h : (p : ℕ) + 1 < k then dVals p - dVals ⟨p.1 + 1, h⟩ else dVals p
  have hS_lt_m : stepSurvival dVals pVals (dVals m) = S_lt m := stepSurvival_at_val hd pVals m
  let g : ℝ → ℝ := fun x ↦
    stepSurvival dVals pVals x * Real.log (stepSurvival dVals pVals x / S_lt m)
  have hLHS : coarseningTimeCRL B (stepSurvival dVals pVals) (dVals m) =
      (1 / B) * ∫ x in (0 : ℝ)..(dVals m), g x := by
    simp [coarseningTimeCRL_def, g, hS_lt_m]
  have hpiece : ∀ d : ℕ, ∀ p : Fin k, m ≤ p → k - 1 - p.1 = d →
      IntervalIntegrable g volume 0 (dVals p) ∧
      ∫ x in (0 : ℝ)..(dVals p), g x =
        ∑ r ∈ Finset.Ici p, Δ r * S_le r * Real.log (S_le r / S_lt m) := by
    intro d
    induction d with
    | zero =>
      intro p _ hdp
      have hp_lt := p.isLt
      have hp_val : p.1 = k - 1 := by omega
      have hconst : ∀ x ∈ Ioo 0 (dVals p),
          g x = S_le p * Real.log (S_le p / S_lt m) := fun x hx ↦ by
        have hstep : stepSurvival dVals pVals x = S_le p :=
          stepSurvival_eq_Iic hd pVals hx.2 fun q hq ↦ by
            exfalso; have hpq : p.1 < q.1 := hq; have hq_lt := q.isLt; omega
        simp [g, hstep]
      rcases integral_const_of_eqOn_Ioo (hd_pos p).le hconst with ⟨hint, heq⟩
      refine ⟨hint, ?_⟩
      have hIci : Finset.Ici p = {p} := by
        ext r; have hr_lt := r.isLt
        simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
      have hnot : ¬ (p : ℕ) + 1 < k := by omega
      rw [heq, hIci, Finset.sum_singleton]; simp [Δ, hnot]; ring
    | succ d ih =>
      intro p hmp hdp
      have hp1 : (p : ℕ) + 1 < k := by omega
      let pNext : Fin k := ⟨p.1 + 1, hp1⟩
      have ih_res := ih pNext (le_trans hmp (by rw [Fin.le_def]; simp [pNext]))
        (by simp [pNext]; omega)
      have hle_dp : dVals pNext ≤ dVals p := (hd (by rw [Fin.lt_def]; simp [pNext])).le
      have hconst : ∀ x ∈ Ioo (dVals pNext) (dVals p),
          g x = S_le p * Real.log (S_le p / S_lt m) := fun x hx ↦ by
        have hstep : stepSurvival dVals pVals x = S_le p :=
          stepSurvival_eq_Iic hd pVals hx.2 fun q hq ↦
            le_trans (hd.antitone (by rw [Fin.le_def]; exact hq)) hx.1.le
        simp [g, hstep]
      rcases integral_const_of_eqOn_Ioo hle_dp hconst with ⟨hint_sub, heq_sub⟩
      refine ⟨ih_res.1.trans hint_sub, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals ih_res.1 hint_sub, ih_res.2, heq_sub]
      have hIci : Finset.Ici p = insert p (Finset.Ici pNext) := by
        ext r; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff, pNext]; omega
      have hp_notin : p ∉ Finset.Ici pNext := by rw [Finset.mem_Ici, Fin.le_def]; simp [pNext]
      rw [hIci, Finset.sum_insert hp_notin, add_comm]
      congr 1; simp [Δ, hp1]; ring
  have hint_m := (hpiece (k - 1 - m.1) m le_rfl rfl).2
  have halg :
      ∑ p ∈ Finset.Ici m, Δ p * S_le p * Real.log (S_le p / S_lt m) =
        ∑ r ∈ Finset.Ici m,
          (dVals r + ∑ q ∈ Finset.Ici r, (dVals q - dVals r) * pVals q) *
            Real.log (S_le r / S_lt r) := by
    have hstep1 :
        ∑ p ∈ Finset.Ici m, Δ p * S_le p * Real.log (S_le p / S_lt m) =
          ∑ p ∈ Finset.Ici m, ∑ r ∈ Finset.Icc m p,
            Δ p * S_le p * Real.log (S_le r / S_lt r) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [finset_sum_log_ratio pVals hp_pos hm (Finset.mem_Ici.mp hp), Finset.mul_sum]
    have hstep2 :
        (∑ p ∈ Finset.Ici m, ∑ r ∈ Finset.Icc m p,
            Δ p * S_le p * Real.log (S_le r / S_lt r)) =
          ∑ r ∈ Finset.Ici m, (∑ p ∈ Finset.Ici r, Δ p * S_le p) *
            Real.log (S_le r / S_lt r) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij (fun x ↦ ⟨x.2, x.1⟩)
        (fun x hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_Ici, Finset.mem_Icc] at hx ⊢
          exact ⟨hx.2.1, hx.2.2⟩)
        (fun x _ y _ hxy ↦ by ext <;> simp_all)
        (fun y hy ↦ by
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ici] at hy
          exact ⟨⟨y.2, y.1⟩, by simp [le_trans hy.1 hy.2, hy.1, hy.2], rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hstep1, hstep2]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    have hcoeff : ∑ p ∈ Finset.Ici r, Δ p * S_le p =
        ∑ q : Fin k, pVals q * ∑ p ∈ Finset.Ici (max q r), Δ p := by
      simp only [S_le, Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij (fun x ↦ ⟨x.2, x.1⟩)
        (fun x hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_Ici, Finset.mem_Iic, Finset.mem_univ,
            true_and] at hx ⊢
          exact max_le hx.2 hx.1)
        (fun x _ y _ hxy ↦ by ext <;> simp_all)
        (fun y hy ↦ by
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ici,
            true_and] at hy
          exact ⟨⟨y.2, y.1⟩, by simp [le_trans (le_max_right y.1 r) hy,
            le_trans (le_max_left y.1 r) hy], rfl⟩)
        (fun _ _ ↦ by ring)
    rw [hcoeff]
    have hdelta : ∀ q : Fin k, ∑ p ∈ Finset.Ici (max q r), Δ p = dVals (max q r) :=
      fun q ↦ finset_sum_Ici_delta dVals (k - 1 - (max q r).1) (max q r) rfl
    simp_rw [hdelta]
    have hsplit : ∑ q : Fin k, pVals q * dVals (max q r) =
        (∑ q ∈ Finset.Iic r, pVals q) * dVals r + ∑ q ∈ Finset.Ioi r, pVals q * dVals q := by
      have h1 : Finset.Iic r = Finset.univ.filter (· ≤ r) := by ext; simp
      have h2 : Finset.Ioi r = Finset.univ.filter (fun q ↦ ¬ q ≤ r) := by ext; simp
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
        (· ≤ r) (fun q ↦ pVals q * dVals (max q r))]
      congr 1
      · rw [← h1, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q hq ↦ by rw [max_eq_right (Finset.mem_Iic.mp hq)]
      · rw [← h2]
        exact Finset.sum_congr rfl fun q hq ↦ by rw [max_eq_left (Finset.mem_Ioi.mp hq).le]
    have hsub1 : ∑ q ∈ Finset.Iic r, pVals q = 1 - ∑ q ∈ Finset.Ioi r, pVals q := by
      have hpart := sum_Iic_add_Ioi r pVals; rw [hp_sum] at hpart; linarith
    have hIci_r : ∑ q ∈ Finset.Ici r, (dVals q - dVals r) * pVals q =
        ∑ q ∈ Finset.Ioi r, (dVals q - dVals r) * pVals q := by
      rw [← insert_Ioi_eq_Ici r, Finset.sum_insert Finset.notMem_Ioi_self]; simp
    rw [hsplit, hsub1, hIci_r, sub_mul, one_mul, Finset.sum_mul]
    have hdiff : ∑ q ∈ Finset.Ioi r, pVals q * dVals q - ∑ q ∈ Finset.Ioi r, pVals q * dVals r =
        ∑ q ∈ Finset.Ioi r, (dVals q - dVals r) * pVals q := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    linarith
  rw [hLHS, hint_m, halg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

private theorem sum_Ico_inv_bounds {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b : ℝ) / (a : ℝ)) ≤ ∑ j ∈ Finset.Ico a b, (1 : ℝ) / (j : ℝ) ∧
      ∑ j ∈ Finset.Ico a b, (1 : ℝ) / (j : ℝ) ≤
        Real.log ((b : ℝ) / (a : ℝ)) + (1 : ℝ) / (a : ℝ) := by
  have hlog_sum :
      ∑ j ∈ Finset.Ico a b, Real.log (((j : ℝ) + 1) / (j : ℝ)) = Real.log ((b : ℝ) / (a : ℝ)) := by
    have hrew : ∀ j ∈ Finset.Ico a b,
        Real.log (((j : ℝ) + 1) / (j : ℝ)) =
          -(Real.log (j : ℝ) - Real.log ((j + 1 : ℕ) : ℝ)) := fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_add, Nat.cast_one, Real.log_div (by positivity) hj0]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_neg_distrib,
      sum_Ico_sub_succ (fun r ↦ Real.log (r : ℝ)) hab, neg_sub,
      Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
  have hlo : ∑ j ∈ Finset.Ico a b, Real.log (((j : ℝ) + 1) / (j : ℝ)) ≤
      ∑ j ∈ Finset.Ico a b, (1 : ℝ) / (j : ℝ) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have h1 := Real.log_le_sub_one_of_pos (div_pos (add_pos hj0 zero_lt_one) hj0)
    have h2 : ((j : ℝ) + 1) / (j : ℝ) - 1 = (1 : ℝ) / (j : ℝ) := by
      field_simp [ne_of_gt hj0]; ring
    linarith
  have hhi : ∑ j ∈ Finset.Ico a b, (1 : ℝ) / ((j : ℝ) + 1) ≤
      ∑ j ∈ Finset.Ico a b, Real.log (((j : ℝ) + 1) / (j : ℝ)) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := add_pos hj0 zero_lt_one
    have h1 := Real.log_le_sub_one_of_pos (div_pos hj0 hj1)
    rw [Real.log_div (ne_of_gt hj0) (ne_of_gt hj1)] at h1
    rw [Real.log_div (ne_of_gt hj1) (ne_of_gt hj0)]
    have h2 : (j : ℝ) / ((j : ℝ) + 1) - 1 = -((1 : ℝ) / ((j : ℝ) + 1)) := by
      field_simp [ne_of_gt hj1]; ring
    linarith
  have hshift : ∑ j ∈ Finset.Ico a b, (1 : ℝ) / ((j : ℝ) + 1) =
      (∑ j ∈ Finset.Ico a b, (1 : ℝ) / (j : ℝ)) + (1 : ℝ) / (b : ℝ) - (1 : ℝ) / (a : ℝ) := by
    have h1 : ∑ j ∈ Finset.Ico a b, (1 : ℝ) / ((j : ℝ) + 1) =
        ∑ j ∈ Finset.Ico (a + 1) (b + 1), (1 : ℝ) / (j : ℝ) := by
      rw [← Finset.sum_Ico_add' (fun (j : ℕ) ↦ (1 : ℝ) / (j : ℝ)) a b 1]
      exact Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl
    rw [h1]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_eq_sum_Ico_succ_bot hlt]; ring
  have hbpos : (0 : ℝ) ≤ (1 : ℝ) / (b : ℝ) := by positivity
  rw [hlog_sum] at hlo hhi; rw [hshift] at hhi
  exact ⟨hlo, by linarith⟩

private theorem tendsto_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Convergence of the rescaled discrete coarsening time `discreteCoarseningTime / N` to the
continuum coarsening time `coarseningTimeCRL` of `stepSurvival` as `N → ∞`. -/
theorem tendsto_discreteCoarseningTime_div_atTop {k : ℕ} (B : ℝ) {dVals pVals : Fin k → ℝ}
    (hd : StrictAnti dVals) (hd_pos : ∀ p, 0 < dVals p) (hp_pos : ∀ p, 0 < pVals p)
    {m : Fin k} (hm : 1 ≤ (m : ℕ)) (cntSeq : ℕ → Fin k → ℕ)
    (hcnt : ∀ N p, 1 ≤ cntSeq N p)
    (hlim : ∀ p, Tendsto (fun N ↦ (cntSeq N p : ℝ) / (∑ q : Fin k, (cntSeq N q : ℝ)))
      atTop (𝓝 (pVals p)))
    (htot : Tendsto (fun N ↦ ∑ q : Fin k, (cntSeq N q : ℝ)) atTop atTop) :
    Tendsto
      (fun N ↦ discreteCoarseningTime B dVals (cntSeq N) m / (∑ q : Fin k, (cntSeq N q : ℝ)))
      atTop
      (𝓝 (coarseningTimeCRL B (stepSurvival dVals pVals) (dVals m))) := by
  let T : ℕ → ℝ := fun N ↦ ∑ q : Fin k, (cntSeq N q : ℝ)
  have hT_pos : ∀ N, 0 < T N := fun N ↦
    Finset.sum_pos (fun q _ ↦ Nat.cast_pos.mpr (hcnt N q)) ⟨m, Finset.mem_univ m⟩
  have hp_sum : ∑ p : Fin k, pVals p = 1 := by
    have h1 := tendsto_sum_finset Finset.univ
      (fun p N ↦ (cntSeq N p : ℝ) / T N) pVals (fun p _ ↦ hlim p)
    have h2 : (fun N ↦ ∑ p : Fin k, (cntSeq N p : ℝ) / T N) = fun _ ↦ (1 : ℝ) := by
      ext N; rw [← Finset.sum_div, div_self (ne_of_gt (hT_pos N))]
    rw [h2] at h1; exact tendsto_nhds_unique h1 tendsto_const_nhds
  rw [coarseningTimeCRL_stepSurvival B hd hd_pos hp_pos hp_sum hm]
  have hrew :
      (fun N ↦ discreteCoarseningTime B dVals (cntSeq N) m / T N) =
        fun N ↦ ∑ p ∈ Finset.Ici m,
          (1 / B) *
            (dVals p + ∑ q ∈ Finset.Ici p, (dVals q - dVals p) * ((cntSeq N q : ℝ) / T N)) *
            ∑ r ∈ Finset.Icc 1 (cntSeq N p),
              1 / ((∑ q ∈ Finset.Iic p, (cntSeq N q : ℝ)) - (r : ℝ)) := by
    ext N; rw [discreteCoarseningTime_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hTn : T N ≠ 0 := ne_of_gt (hT_pos N)
    rw [mul_div_right_comm, mul_div_assoc, add_div, mul_div_cancel_left₀ _ hTn, Finset.sum_div]
    congr 2; congr 1; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hrew]
  refine tendsto_sum_finset _ _ _ fun p hp ↦ ?_
  have hp1 : 1 ≤ (p : ℕ) := le_trans hm (Fin.le_def.mp (Finset.mem_Ici.mp hp))
  have hpref : Tendsto
      (fun N ↦ (1 / B) *
        (dVals p + ∑ q ∈ Finset.Ici p, (dVals q - dVals p) * ((cntSeq N q : ℝ) / T N)))
      atTop (𝓝 ((1 / B) * (dVals p + ∑ q ∈ Finset.Ici p, (dVals q - dVals p) * pVals q))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add
      (tendsto_sum_finset _ _ _ fun q _ ↦ tendsto_const_nhds.mul (hlim q)))
  have hS_lt_pos : 0 < ∑ q ∈ Finset.Iio p, pVals q :=
    Finset.sum_pos (fun q _ ↦ hp_pos q)
      ⟨⟨0, by omega⟩, by rw [Finset.mem_Iio, Fin.lt_def]; exact hp1⟩
  have hS_le_pos : 0 < ∑ q ∈ Finset.Iic p, pVals q :=
    Finset.sum_pos (fun q _ ↦ hp_pos q) ⟨p, Finset.mem_Iic.mpr le_rfl⟩
  let A : ℕ → ℕ := fun N ↦ ∑ q ∈ Finset.Iio p, cntSeq N q
  let M : ℕ → ℕ := fun N ↦ ∑ q ∈ Finset.Iic p, cntSeq N q
  have hA_lim : Tendsto (fun N ↦ (A N : ℝ) / T N) atTop (𝓝 (∑ q ∈ Finset.Iio p, pVals q)) := by
    simpa [A, Nat.cast_sum, Finset.sum_div] using
      tendsto_sum_finset (Finset.Iio p) (fun q N ↦ (cntSeq N q : ℝ) / T N) pVals fun q _ ↦ hlim q
  have hM_lim : Tendsto (fun N ↦ (M N : ℝ) / T N) atTop (𝓝 (∑ q ∈ Finset.Iic p, pVals q)) := by
    simpa [M, Nat.cast_sum, Finset.sum_div] using
      tendsto_sum_finset (Finset.Iic p) (fun q N ↦ (cntSeq N q : ℝ) / T N) pVals fun q _ ↦ hlim q
  have hinvA : Tendsto (fun N ↦ (1 : ℝ) / (A N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((hA_lim.pos_mul_atTop hS_lt_pos htot).congr fun N ↦ div_mul_cancel₀ _ (ne_of_gt (hT_pos N)))
  have hratio : Tendsto (fun N ↦ (M N : ℝ) / (A N : ℝ)) atTop
      (𝓝 ((∑ q ∈ Finset.Iic p, pVals q) / (∑ q ∈ Finset.Iio p, pVals q))) :=
    (hM_lim.div hA_lim (ne_of_gt hS_lt_pos)).congr fun N ↦ by
      have hTn : T N ≠ 0 := ne_of_gt (hT_pos N)
      simp only [Pi.div_apply]; field_simp [hTn]
  have hlog_lim : Tendsto (fun N ↦ Real.log ((M N : ℝ) / (A N : ℝ))) atTop
      (𝓝 (Real.log ((∑ q ∈ Finset.Iic p, pVals q) / (∑ q ∈ Finset.Iio p, pVals q)))) :=
    (Real.continuousAt_log (ne_of_gt (div_pos hS_le_pos hS_lt_pos))).tendsto.comp hratio
  have hsum_eq : ∀ N, (∑ r ∈ Finset.Icc 1 (cntSeq N p),
      1 / ((∑ q ∈ Finset.Iic p, (cntSeq N q : ℝ)) - (r : ℝ))) =
      ∑ j ∈ Finset.Ico (A N) (M N), (1 : ℝ) / (j : ℝ) := fun N ↦ by
    have hMA : M N = A N + cntSeq N p := by
      dsimp only [M, A]; rw [← insert_Iio_eq_Iic p, Finset.sum_insert Finset.notMem_Iio_self]; ring
    refine Finset.sum_nbij (fun r ↦ M N - r)
      (fun r hr ↦ by rw [Finset.mem_Icc] at hr; rw [Finset.mem_Ico]; omega)
      (fun r₁ hr₁ r₂ hr₂ heq ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂; dsimp only at heq; omega)
      (fun j hj ↦ by
        simp only [Finset.mem_coe, Finset.mem_Ico] at hj
        exact ⟨M N - j, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩)
      (fun r hr ↦ by rw [Finset.mem_Icc] at hr; rw [Nat.cast_sub (by omega), Nat.cast_sum])
  have hharmonic :
      Tendsto (fun N ↦ ∑ r ∈ Finset.Icc 1 (cntSeq N p),
          1 / ((∑ q ∈ Finset.Iic p, (cntSeq N q : ℝ)) - (r : ℝ))) atTop
        (𝓝 (Real.log ((∑ q ∈ Finset.Iic p, pVals q) / (∑ q ∈ Finset.Iio p, pVals q)))) := by
    simp_rw [hsum_eq]
    have hA1 : ∀ N, 1 ≤ A N := fun N ↦ (hcnt N ⟨0, by omega⟩).trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (by rw [Finset.mem_Iio, Fin.lt_def]; exact hp1))
    have hAM : ∀ N, A N ≤ M N := fun N ↦ Finset.sum_le_sum_of_subset Finset.Iio_subset_Iic_self
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlog_lim (by simpa using hlog_lim.add hinvA)
      (fun N ↦ (sum_Ico_inv_bounds (hA1 N) (hAM N)).1)
      (fun N ↦ (sum_Ico_inv_bounds (hA1 N) (hAM N)).2)
  exact hpref.mul hharmonic

end Papers.arxiv_1207_1057

end

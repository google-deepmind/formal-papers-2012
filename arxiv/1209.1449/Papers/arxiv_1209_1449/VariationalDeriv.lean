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

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_1209_1449.RadialCompactness

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Distribution.DuBoisReymond

/-!
# Fréchet Differentiability and Weak-to-Classical Vortex Regularity

Fréchet differentiability and $C^\infty$ smoothness of the beam power $P$, action functional $I$,
and saddle action $I_\beta$ on `VortexSpace R`, together with Lagrange-multiplier and
Du Bois--Reymond weak-to-classical regularity for the two-point boundary value problem.

## Main declarations

- `beamPowerDeriv`, `beamPowerDeriv_apply`, `beamPowerDeriv_self`,
  `hasStrictFDerivAt_beamPower`, `contDiff_beamPower`.
- `actionFunctionalDeriv`, `actionFunctionalDeriv_apply`, `hasStrictFDerivAt_actionFunctional`,
  `contDiff_actionFunctional`, `saddleAction_eq_actionFunctional`, `contDiff_saddleAction`,
  `hasStrictFDerivAt_saddleAction`, `fderiv_saddleAction`, `fderiv_saddleAction_apply`.
- `IsWeakVortexSolution`, `isWeakVortexSolution_def`, `isWeakVortexSolution_iff`,
  `isWeakVortexSolution_of_fderiv_saddleAction_eq_zero`, `isVortexSolution_of_weak`,
  `isVortexSolution_of_constrained_minimizer`, `isVortexSolution_of_isConstrainedMinimizer`.

## Source correspondence

Formalizes the variational differentiability, critical-point equation, Lagrange-multiplier rule,
and Du Bois--Reymond elliptic ODE regularity of `arXiv:1209.1449v2`
(`main.tex`), Sections 2–3 (`(3.8)` and Theorem 2.1(i)),
proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Interval

namespace Papers.arxiv_1209_1449

/-! ### Fréchet differentiability and smoothness on `VortexSpace R` -/

private lemma vortex_apply_eq_zero_of_nonpos {R : ℝ} (hR : R ≤ 0) (u : VortexSpace R) (r : ℝ) :
    u r = 0 :=
  u.apply_of_notMem fun hr ↦ not_le_of_gt hr.1 (hr.2.trans hR)

private lemma intervalIntegrable_weighted {R : ℝ} (hR : 0 < R) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc 0 R)) (u v : VortexSpace R) :
    IntervalIntegrable (fun r ↦ w r * (u r * v r)) volume 0 R :=
  (hw.mul ((u.continuousOn_Icc hR).mul (v.continuousOn_Icc hR))).intervalIntegrable_of_Icc hR.le

private lemma abs_integral_weighted_le (R : ℝ) {w : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw_bd : ∀ r ∈ Icc 0 R, |w r| ≤ C) (u v : VortexSpace R) :
    |∫ r in (0 : ℝ)..R, w r * (u r * v r)| ≤ (max R 0 * C) * ‖u‖ * ‖v‖ := by
  by_cases hR : 0 < R
  · rw [max_eq_left hR.le]
    have hle : |∫ r in (0 : ℝ)..R, w r * (u r * v r)| ≤ (C * ‖u‖ * ‖v‖) * |R - 0| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun r ↦ w r * (u r * v r)) (a := (0 : ℝ)) (b := R)
          (C := C * ‖u‖ * ‖v‖) fun r hr ↦ by
            rw [uIoc_of_le hR.le] at hr
            have hIcc : r ∈ Icc 0 R := Ioc_subset_Icc_self hr
            rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
            exact mul_le_mul (mul_le_mul (hw_bd r hIcc) (u.abs_apply_le_norm hR hIcc)
              (abs_nonneg _) hC) (v.abs_apply_le_norm hR hIcc) (abs_nonneg _)
              (mul_nonneg hC (norm_nonneg _))
    rw [sub_zero, abs_of_pos hR] at hle
    calc |∫ r in (0 : ℝ)..R, w r * (u r * v r)|
        ≤ (C * ‖u‖ * ‖v‖) * R := hle
      _ = R * C * ‖u‖ * ‖v‖ := by ring
  · have h0 : (∫ r in (0 : ℝ)..R, w r * (u r * v r)) = 0 := by
      simp [vortex_apply_eq_zero_of_nonpos (not_lt.mp hR)]
    rw [h0, abs_zero]
    positivity

private def weightedVortexBilin (R : ℝ) (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 R))
    (C : ℝ) (hC : 0 ≤ C) (hw_bd : ∀ r ∈ Icc 0 R, |w r| ≤ C) :
    VortexSpace R →L[ℝ] VortexSpace R →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ∫ r in (0 : ℝ)..R, w r * (u r * v r)
          map_add' := fun v₁ v₂ ↦ by
            by_cases hR : 0 < R
            · rw [← intervalIntegral.integral_add (intervalIntegrable_weighted hR w hw u v₁)
                (intervalIntegrable_weighted hR w hw u v₂)]
              exact intervalIntegral.integral_congr fun r _ ↦ by
                simp only [VortexSpace.add_apply]; ring
            · simp [vortex_apply_eq_zero_of_nonpos (not_lt.mp hR)]
          map_smul' := fun c v ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun r _ ↦ by
              simp only [VortexSpace.smul_apply]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        by_cases hR : 0 < R
        · rw [← intervalIntegral.integral_add (intervalIntegrable_weighted hR w hw u₁ v)
            (intervalIntegrable_weighted hR w hw u₂ v)]
          exact intervalIntegral.integral_congr fun r _ ↦ by
            simp only [VortexSpace.add_apply]; ring
        · simp [vortex_apply_eq_zero_of_nonpos (not_lt.mp hR)]
      map_smul' := fun c u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun r _ ↦ by
          simp only [VortexSpace.smul_apply]; ring }
    (max R 0 * C) fun u v ↦ Real.norm_eq_abs _ ▸ abs_integral_weighted_le R hC hw_bd u v

private lemma weightedVortexBilin_apply (R : ℝ) (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 R))
    (C : ℝ) (hC : 0 ≤ C) (hw_bd : ∀ r ∈ Icc 0 R, |w r| ≤ C) (u v : VortexSpace R) :
    weightedVortexBilin R w hw C hC hw_bd u v = ∫ r in (0 : ℝ)..R, w r * (u r * v r) :=
  LinearMap.mkContinuous₂_apply _ _ u v

private lemma weightedVortexBilin_flip (R : ℝ) (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 R))
    (C : ℝ) (hC : 0 ≤ C) (hw_bd : ∀ r ∈ Icc 0 R, |w r| ≤ C) (u : VortexSpace R) :
    (weightedVortexBilin R w hw C hC hw_bd).flip u = weightedVortexBilin R w hw C hC hw_bd u := by
  ext v
  simp only [ContinuousLinearMap.flip_apply, weightedVortexBilin_apply]
  exact intervalIntegral.integral_congr fun r _ ↦ by ring

private def beamPowerBilin (R : ℝ) : VortexSpace R →L[ℝ] VortexSpace R →L[ℝ] ℝ :=
  weightedVortexBilin R (fun r ↦ 2 * Real.pi * r) (continuousOn_const.mul continuousOn_id)
    (2 * Real.pi * max R 0) (by positivity) fun r hr ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), abs_of_nonneg hr.1]
      exact mul_le_mul_of_nonneg_left (hr.2.trans (le_max_left _ _)) (by positivity)

private lemma beamPowerBilin_apply (R : ℝ) (u v : VortexSpace R) :
    beamPowerBilin R u v = 2 * Real.pi * ∫ r in (0 : ℝ)..R, r * u r * v r := by
  rw [beamPowerBilin, weightedVortexBilin_apply, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma beamPower_eq_beamPowerBilin (R : ℝ) (u : VortexSpace R) :
    beamPower R u = beamPowerBilin R u u := by
  rw [beamPower_def, beamPowerBilin_apply]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Fréchet derivative of the beam power functional $P(u) = 2\pi \int_0^R r u^2\,dr$ on
`VortexSpace R`, given by $P'(u)(v) = 4\pi \int_0^R r u(r) v(r)\,dr$. -/
def beamPowerDeriv (R : ℝ) (u : VortexSpace R) : StrongDual ℝ (VortexSpace R) :=
  (2 : ℝ) • beamPowerBilin R u

private lemma beamPowerDeriv_eq (R : ℝ) (u : VortexSpace R) :
    beamPowerDeriv R u = (2 : ℝ) • beamPowerBilin R u := by
  unfold beamPowerDeriv; rfl

/-- Pointwise evaluation of `beamPowerDeriv`:
$P'(u)(v) = 4\pi \int_0^R r u(r) v(r)\,dr$. -/
@[simp]
theorem beamPowerDeriv_apply (R : ℝ) (u v : VortexSpace R) :
    beamPowerDeriv R u v = 4 * Real.pi * ∫ r in (0 : ℝ)..R, r * u r * v r := by
  rw [beamPowerDeriv_eq, smul_apply, smul_eq_mul, beamPowerBilin_apply]; ring

/-- Evaluating `beamPowerDeriv R u` at `u` gives $2 P(u)$. -/
theorem beamPowerDeriv_self (R : ℝ) (u : VortexSpace R) :
    beamPowerDeriv R u u = 2 * beamPower R u := by
  rw [beamPowerDeriv_apply, beamPower_def]
  have heq : (fun r ↦ r * u r * u r) = fun r ↦ r * (u r) ^ 2 := by ext r; ring
  rw [heq]; ring

/-- Strict Fréchet differentiability of `beamPower R` on `VortexSpace R`. -/
theorem hasStrictFDerivAt_beamPower {R : ℝ} (u : VortexSpace R) :
    HasStrictFDerivAt (fun w : VortexSpace R ↦ beamPower R w) (beamPowerDeriv R u) u := by
  have hfn : (fun w : VortexSpace R ↦ beamPower R w) = fun w ↦ beamPowerBilin R w w :=
    funext (beamPower_eq_beamPowerBilin R)
  have hder : beamPowerDeriv R u = (beamPowerBilin R).flip u + beamPowerBilin R u := by
    rw [beamPowerBilin, weightedVortexBilin_flip, ← beamPowerBilin, beamPowerDeriv_eq, two_smul]
  rw [hfn, hder]
  exact (beamPowerBilin R).hasStrictFDerivAt_apply_self u

/-- Smoothness (`ContDiff ℝ k`) of `beamPower R` on `VortexSpace R` for any smoothness order
`k : ℕ∞ω`. -/
theorem contDiff_beamPower {R : ℝ} {k : ℕ∞ω} :
    ContDiff ℝ k (fun u : VortexSpace R ↦ beamPower R u) := by
  have hfn : (fun w : VortexSpace R ↦ beamPower R w) = fun w ↦ beamPowerBilin R w w :=
    funext (beamPower_eq_beamPowerBilin R)
  rw [hfn]
  exact (beamPowerBilin R).contDiff_apply_self

private def potBilin (R : ℝ) (V : ℝ → ℝ) (hV : ContinuousOn V (Icc 0 R)) :
    VortexSpace R →L[ℝ] VortexSpace R →L[ℝ] ℝ :=
  weightedVortexBilin R (fun r ↦ r * V r) (continuousOn_id.mul hV)
    (max (max R 0 * potAbsMax V R) 0) (le_max_right _ _) fun r hr ↦ by
      have hV0 := potAbsMax_nonneg (hr.1.trans hr.2) hV
      rw [abs_mul, abs_of_nonneg hr.1]
      exact (mul_le_mul (hr.2.trans (le_max_left _ _)) (abs_le_potAbsMax hV hr)
        (abs_nonneg _) (le_max_right _ _)).trans (le_max_left _ _)

private lemma potBilin_flip {R : ℝ} {V : ℝ → ℝ} (hV : ContinuousOn V (Icc 0 R))
    (u : VortexSpace R) : (potBilin R V hV).flip u = potBilin R V hV u := by
  ext v
  simp only [ContinuousLinearMap.flip_apply, potBilin, weightedVortexBilin_apply]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma memLp_sqVortex {R : ℝ} (hR : 0 < R) (u v : VortexSpace R) :
    MemLp (fun r ↦ Real.sqrt r * (u r * v r)) 2 (vortexMeasure R) := by
  have : IsFiniteMeasure (vortexMeasure R) := ⟨by
    change (volume.restrict (Ioo 0 R)) univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hcont : ContinuousOn (fun r ↦ Real.sqrt r * (u r * v r)) (Ioo 0 R) :=
    (Real.continuous_sqrt.continuousOn.mul
      ((u.continuousOn_Icc hR).mul (v.continuousOn_Icc hR))).mono Ioo_subset_Icc_self
  refine MemLp.of_bound (hcont.aestronglyMeasurable measurableSet_Ioo)
    (Real.sqrt R * ‖u‖ * ‖v‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hrIcc := Ioo_subset_Icc_self hr
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg r), ← mul_assoc]
  exact mul_le_mul (mul_le_mul (Real.sqrt_le_sqrt hr.2.le) (u.abs_apply_le_norm hR hrIcc)
    (abs_nonneg _) (Real.sqrt_nonneg R)) (v.abs_apply_le_norm hR hrIcc) (abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg R) (norm_nonneg _))

private lemma norm_toLp_sqVortex_le {R : ℝ} (hR : 0 < R) (u v : VortexSpace R) :
    ‖(memLp_sqVortex hR u v).toLp (fun r ↦ Real.sqrt r * (u r * v r))‖ ≤ R * ‖u‖ * ‖v‖ := by
  set x := (memLp_sqVortex hR u v).toLp (fun r ↦ Real.sqrt r * (u r * v r))
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hin : ‖x‖ ^ 2 = ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 * (v r) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq x, MeasureTheory.L2.inner_def,
      intervalIntegral.integral_of_le hR.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      (memLp_sqVortex hR u v).coeFn_toLp] with r hr hx
    rw [RCLike.inner_apply, conj_trivial, hx]
    have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.1.le
    calc Real.sqrt r * (u r * v r) * (Real.sqrt r * (u r * v r))
        = (Real.sqrt r * Real.sqrt r) * (u r) ^ 2 * (v r) ^ 2 := by ring
      _ = r * (u r) ^ 2 * (v r) ^ 2 := by rw [hsq]
  have hint_le : ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 * (v r) ^ 2 ≤ (R * ‖u‖ * ‖v‖) ^ 2 := by
    have hi : IntervalIntegrable (fun r ↦ r * (u r) ^ 2 * (v r) ^ 2) volume 0 R :=
      ((continuousOn_id.mul ((u.continuousOn_Icc hR).pow 2)).mul
        ((v.continuousOn_Icc hR).pow 2)).intervalIntegrable_of_Icc hR.le
    have hpt : ∀ r ∈ Icc 0 R, r * (u r) ^ 2 * (v r) ^ 2 ≤ (‖u‖ ^ 2 * ‖v‖ ^ 2) * r := fun r hr ↦ by
      have hu2 : (u r) ^ 2 ≤ ‖u‖ ^ 2 :=
        (sq_abs (u r)) ▸ pow_le_pow_left₀ (abs_nonneg _) (u.abs_apply_le_norm hR hr) 2
      have hv2 : (v r) ^ 2 ≤ ‖v‖ ^ 2 :=
        (sq_abs (v r)) ▸ pow_le_pow_left₀ (abs_nonneg _) (v.abs_apply_le_norm hR hr) 2
      have h1 := mul_le_mul hu2 hv2 (sq_nonneg _) (sq_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left h1 hr.1
      linarith
    have hm := intervalIntegral.integral_mono_on hR.le hi
      ((continuousOn_id.const_mul (‖u‖ ^ 2 * ‖v‖ ^ 2)).intervalIntegrable_of_Icc hR.le) hpt
    have hid_int : ∫ r in (0 : ℝ)..R, id r = R ^ 2 / 2 := by
      have hd : ∀ t ∈ uIcc 0 R, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (id t) t := fun t _ ↦ by
        simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd continuousOn_id.intervalIntegrable]
      ring
    rw [intervalIntegral.integral_const_mul, hid_int] at hm
    nlinarith [sq_nonneg R, sq_nonneg ‖u‖, sq_nonneg ‖v‖]
  linarith

private def sqVortexLinear {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    VortexSpace R →ₗ[ℝ] Lp ℝ 2 (vortexMeasure R) where
  toFun v := (memLp_sqVortex hR u v).toLp (fun r ↦ Real.sqrt r * (u r * v r))
  map_add' v₁ v₂ := by
    apply Lp.ext
    filter_upwards [(memLp_sqVortex hR u (v₁ + v₂)).coeFn_toLp,
      (memLp_sqVortex hR u v₁).coeFn_toLp, (memLp_sqVortex hR u v₂).coeFn_toLp,
      Lp.coeFn_add ((memLp_sqVortex hR u v₁).toLp _)
        ((memLp_sqVortex hR u v₂).toLp _)] with r h12 h1 h2 hadd
    rw [hadd, Pi.add_apply, h12, h1, h2, VortexSpace.add_apply]; ring
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [(memLp_sqVortex hR u (c • v)).coeFn_toLp,
      (memLp_sqVortex hR u v).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_sqVortex hR u v).toLp _)] with r hcv hv hsmul
    rw [RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hcv, hv, VortexSpace.smul_apply]
    ring

private lemma sqVortexLinear_apply {R : ℝ} (hR : 0 < R) (u v : VortexSpace R) :
    sqVortexLinear hR u v =
      (memLp_sqVortex hR u v).toLp (fun r ↦ Real.sqrt r * (u r * v r)) := rfl

private def sqVortexBilin {R : ℝ} (hR : 0 < R) :
    VortexSpace R →L[ℝ] VortexSpace R →L[ℝ] Lp ℝ 2 (vortexMeasure R) :=
  LinearMap.mkContinuous₂
    { toFun := sqVortexLinear hR
      map_add' := fun u₁ u₂ ↦ by
        apply LinearMap.ext; intro v
        rw [LinearMap.add_apply]
        apply Lp.ext
        filter_upwards [(memLp_sqVortex hR (u₁ + u₂) v).coeFn_toLp,
          (memLp_sqVortex hR u₁ v).coeFn_toLp, (memLp_sqVortex hR u₂ v).coeFn_toLp,
          Lp.coeFn_add (sqVortexLinear hR u₁ v) (sqVortexLinear hR u₂ v)] with r h12 h1 h2 hadd
        simp only [sqVortexLinear_apply] at h1 h2 h12 hadd ⊢
        rw [hadd, Pi.add_apply, h12, h1, h2, VortexSpace.add_apply]; ring
      map_smul' := fun c u ↦ by
        apply LinearMap.ext; intro v
        rw [RingHom.id_apply, LinearMap.smul_apply]
        apply Lp.ext
        filter_upwards [(memLp_sqVortex hR (c • u) v).coeFn_toLp,
          (memLp_sqVortex hR u v).coeFn_toLp,
          Lp.coeFn_smul c (sqVortexLinear hR u v)] with r hcu hu hsmul
        simp only [sqVortexLinear_apply] at hcu hu hsmul ⊢
        rw [hsmul, Pi.smul_apply, smul_eq_mul, hcu, hu, VortexSpace.smul_apply]; ring }
    R fun u v ↦ norm_toLp_sqVortex_le hR u v

private lemma sqVortexBilin_apply {R : ℝ} (hR : 0 < R) (u v : VortexSpace R) :
    sqVortexBilin hR u v =
      (memLp_sqVortex hR u v).toLp (fun r ↦ Real.sqrt r * (u r * v r)) :=
  LinearMap.mkContinuous₂_apply _ _ u v

private lemma sqVortexBilin_flip {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    (sqVortexBilin hR).flip u = sqVortexBilin hR u := by
  apply ContinuousLinearMap.ext; intro v
  rw [ContinuousLinearMap.flip_apply, sqVortexBilin_apply, sqVortexBilin_apply]
  apply Lp.ext
  filter_upwards [(memLp_sqVortex hR v u).coeFn_toLp,
    (memLp_sqVortex hR u v).coeFn_toLp] with r hvu huv
  rw [hvu, huv]; ring

private def quarticVal {R : ℝ} (hR : 0 < R) (u : VortexSpace R) : ℝ :=
  inner ℝ (sqVortexBilin hR u u) (sqVortexBilin hR u u)

private lemma quarticVal_eq_integral {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    quarticVal hR u = ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 := by
  simp only [quarticVal, sqVortexBilin_apply, MeasureTheory.L2.inner_def]
  rw [intervalIntegral.integral_of_le hR.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    (memLp_sqVortex hR u u).coeFn_toLp] with r hr huu
  rw [RCLike.inner_apply, conj_trivial, huu]
  have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.1.le
  calc Real.sqrt r * (u r * u r) * (Real.sqrt r * (u r * u r))
      = (Real.sqrt r * Real.sqrt r) * (u r) ^ 4 := by ring
    _ = r * (u r) ^ 4 := by rw [hsq]

private def quarticDeriv {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    StrongDual ℝ (VortexSpace R) :=
  (innerSL (E := Lp ℝ 2 (vortexMeasure R)) ℝ (sqVortexBilin hR u u)).comp (sqVortexBilin hR u)

private lemma quarticDeriv_apply {R : ℝ} (hR : 0 < R) (u v : VortexSpace R) :
    quarticDeriv hR u v = ∫ r in (0 : ℝ)..R, r * (u r) ^ 3 * v r := by
  simp only [quarticDeriv, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    sqVortexBilin_apply, MeasureTheory.L2.inner_def]
  rw [intervalIntegral.integral_of_le hR.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, (memLp_sqVortex hR u u).coeFn_toLp,
    (memLp_sqVortex hR u v).coeFn_toLp] with r hr huu huv
  rw [RCLike.inner_apply, conj_trivial, huu, huv]
  have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.1.le
  calc Real.sqrt r * (u r * v r) * (Real.sqrt r * (u r * u r))
      = (Real.sqrt r * Real.sqrt r) * (u r) ^ 3 * v r := by ring
    _ = r * (u r) ^ 3 * v r := by rw [hsq]

private lemma hasStrictFDerivAt_quartic {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    HasStrictFDerivAt (fun w : VortexSpace R ↦ quarticVal hR w)
      ((4 : ℝ) • quarticDeriv hR u) u := by
  let Q : VortexSpace R → Lp ℝ 2 (vortexMeasure R) := fun w ↦ sqVortexBilin hR w w
  have hQ : HasStrictFDerivAt Q ((2 : ℝ) • sqVortexBilin hR u) u := by
    refine ((sqVortexBilin hR).hasStrictFDerivAt_apply_self u).congr_fderiv ?_
    rw [sqVortexBilin_flip hR u, two_smul]
  refine (hQ.inner ℝ hQ).congr_fderiv ?_
  ext v
  simp only [Q, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, smul_apply, smul_eq_mul, quarticDeriv, innerSL_apply_apply,
    inner_smul_left, inner_smul_right, real_inner_comm, conj_trivial]
  ring

private lemma contDiff_quartic {R : ℝ} (hR : 0 < R) {k : ℕ∞ω} :
    ContDiff ℝ k (fun w : VortexSpace R ↦ quarticVal hR w) :=
  (innerSL (E := Lp ℝ 2 (vortexMeasure R)) ℝ).contDiff_apply_self.comp
    (sqVortexBilin hR).contDiff_apply_self

private def kineticBilin (R : ℝ) : VortexSpace R →L[ℝ] VortexSpace R →L[ℝ] ℝ :=
  (innerSL (E := Lp ℝ 2 (vortexMeasure R)) ℝ).bilinearComp
    (weightedDerivCLM R) (weightedDerivCLM R)

private def centrifugalBilin (R : ℝ) : VortexSpace R →L[ℝ] VortexSpace R →L[ℝ] ℝ :=
  (innerSL (E := Lp ℝ 2 (vortexMeasure R)) ℝ).bilinearComp
    (weightedValCLM R) (weightedValCLM R)

private lemma kineticBilin_flip (R : ℝ) (u : VortexSpace R) :
    (kineticBilin R).flip u = kineticBilin R u := by
  ext v
  simp [kineticBilin, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, real_inner_comm]

private lemma centrifugalBilin_flip (R : ℝ) (u : VortexSpace R) :
    (centrifugalBilin R).flip u = centrifugalBilin R u := by
  ext v
  simp [centrifugalBilin, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    real_inner_comm]

private lemma intervalIntegrable_mul_deriv_vortex {R : ℝ} (hR : 0 < R) (u v : VortexSpace R) :
    IntervalIntegrable (fun r ↦ r * deriv u r * deriv v r) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le, IntegrableOn,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  refine ((Lp.memLp u.weightedDeriv).integrable_mul (Lp.memLp v.weightedDeriv)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, u.ae_deriv_eq_weightedDeriv_div_sqrt hR,
    v.ae_deriv_eq_weightedDeriv_div_sqrt hR] with r hr hdu hdv
  simp only [Pi.mul_apply, hdu, hdv]
  field_simp [(Real.sqrt_pos.mpr hr.1).ne']
  rw [Real.sq_sqrt hr.1.le]

private lemma intervalIntegrable_div_vortex {R : ℝ} (hR : 0 < R) (u v : VortexSpace R) :
    IntervalIntegrable (fun r ↦ (u r * v r) / r) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le, IntegrableOn,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  refine ((Lp.memLp u.weightedVal).integrable_mul (Lp.memLp v.weightedVal)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, u.ae_weightedVal_eq,
    v.ae_weightedVal_eq] with r hr hwu hwv
  simp only [Pi.mul_apply, ← hwu, ← hwv]
  field_simp [hr.1.ne', (Real.sqrt_pos.mpr hr.1).ne']
  rw [Real.sq_sqrt hr.1.le]; ring

private lemma kineticBilin_eq_integral {R : ℝ} (hR : 0 < R) (u v : VortexSpace R) :
    kineticBilin R u v = ∫ r in (0 : ℝ)..R, r * deriv u r * deriv v r := by
  simp only [kineticBilin, ContinuousLinearMap.bilinearComp_apply, weightedDerivCLM_apply,
    innerSL_apply_apply, MeasureTheory.L2.inner_def]
  rw [intervalIntegral.integral_of_le hR.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, u.ae_deriv_eq_weightedDeriv_div_sqrt hR,
    v.ae_deriv_eq_weightedDeriv_div_sqrt hR] with r hr hdu hdv
  rw [RCLike.inner_apply, conj_trivial, hdu, hdv]
  field_simp [(Real.sqrt_pos.mpr hr.1).ne']; rw [Real.sq_sqrt hr.1.le]

private lemma centrifugalBilin_eq_integral {R : ℝ} (hR : 0 < R) (u v : VortexSpace R) :
    centrifugalBilin R u v = ∫ r in (0 : ℝ)..R, (u r * v r) / r := by
  simp only [centrifugalBilin, ContinuousLinearMap.bilinearComp_apply, weightedValCLM_apply,
    innerSL_apply_apply, MeasureTheory.L2.inner_def]
  rw [intervalIntegral.integral_of_le hR.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, u.ae_weightedVal_eq,
    v.ae_weightedVal_eq] with r hr hwu hwv
  rw [RCLike.inner_apply, conj_trivial, ← hwu, ← hwv]
  field_simp [hr.1.ne', (Real.sqrt_pos.mpr hr.1).ne']; rw [Real.sq_sqrt hr.1.le]; ring

private lemma actionFunctional_eq_quad_quartic {R : ℝ} (hR : 0 < R) (n : ℤ) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 R)) (s : ℝ) (u : VortexSpace R) :
    actionFunctional R n V s u =
      (1 / 2 : ℝ) * kineticBilin R u u + ((n : ℝ) ^ 2 / 2) * centrifugalBilin R u u -
        (1 / 2 : ℝ) * potBilin R V hV u u - (s / 4) * quarticVal hR u := by
  have h1 : IntervalIntegrable (fun r ↦ r * (deriv u r) ^ 2) volume 0 R :=
    (intervalIntegrable_mul_deriv_vortex hR u u).congr (fun _ _ ↦ by ring)
  have h2 : IntervalIntegrable (fun r ↦ ((n : ℝ) ^ 2 / r) * (u r) ^ 2) volume 0 R :=
    ((intervalIntegrable_div_vortex hR u u).const_mul ((n : ℝ) ^ 2)).congr
      (fun _ _ ↦ by ring)
  have hwV : ContinuousOn (fun r ↦ r * V r) (Icc 0 R) := continuousOn_id.mul hV
  have h3 : IntervalIntegrable (fun r ↦ r * V r * (u r) ^ 2) volume 0 R :=
    (intervalIntegrable_weighted hR (fun r ↦ r * V r) hwV u u).congr (fun _ _ ↦ by ring)
  have hwu2 : ContinuousOn (fun r ↦ r * u r * u r) (Icc 0 R) :=
    (continuousOn_id.mul (u.continuousOn_Icc hR)).mul (u.continuousOn_Icc hR)
  have h4 : IntervalIntegrable (fun r ↦ s * (r / 2) * (u r) ^ 4) volume 0 R :=
    ((intervalIntegrable_weighted hR (fun r ↦ r * u r * u r) hwu2 u u).const_mul
      (s / 2)).congr (fun _ _ ↦ by ring)
  rw [actionFunctional_def, kineticBilin_eq_integral hR, centrifugalBilin_eq_integral hR,
    potBilin, weightedVortexBilin_apply, quarticVal_eq_integral,
    intervalIntegral.integral_sub ((h1.add h2).sub h3) h4,
    intervalIntegral.integral_sub (h1.add h2) h3, intervalIntegral.integral_add h1 h2]
  have hk : (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) =
      ∫ r in (0 : ℝ)..R, r * deriv u r * deriv u r :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hc : (∫ r in (0 : ℝ)..R, ((n : ℝ) ^ 2 / r) * (u r) ^ 2) =
      (n : ℝ) ^ 2 * ∫ r in (0 : ℝ)..R, (u r * u r) / r := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hp : (∫ r in (0 : ℝ)..R, r * V r * (u r * u r)) =
      ∫ r in (0 : ℝ)..R, r * V r * (u r) ^ 2 :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  have h4' : (∫ r in (0 : ℝ)..R, s * (r / 2) * (u r) ^ 4) =
      (s / 2) * ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hk, hc, hp, h4']; ring

/-- Fréchet derivative of the action functional $I$ on `VortexSpace R`:
$$I'(u)(v) = \int_0^R \left( r u' v' + \frac{n^2}{r} u v - r V u v - s r u^3 v \right) dr.$$ -/
def actionFunctionalDeriv (R : ℝ) (n : ℤ) (V : ℝ → ℝ) (s : ℝ) (u : VortexSpace R) :
    StrongDual ℝ (VortexSpace R) := by
  classical
  exact if h : 0 < R ∧ ContinuousOn V (Icc 0 R) then
    kineticBilin R u + (n : ℝ) ^ 2 • centrifugalBilin R u - potBilin R V h.2 u -
      s • quarticDeriv h.1 u
  else 0

private lemma actionFunctionalDeriv_of_pos {R : ℝ} (hR : 0 < R) (n : ℤ) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 R)) (s : ℝ) (u : VortexSpace R) :
    actionFunctionalDeriv R n V s u =
      kineticBilin R u + (n : ℝ) ^ 2 • centrifugalBilin R u - potBilin R V hV u -
        s • quarticDeriv hR u := by
  classical
  unfold actionFunctionalDeriv
  split_ifs with h
  · rfl
  · exact absurd ⟨hR, hV⟩ h

/-- Pointwise evaluation of `actionFunctionalDeriv` for $R > 0$ and continuous $V$ on $[0, R]$. -/
theorem actionFunctionalDeriv_apply {R : ℝ} (hR : 0 < R) (n : ℤ) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 R)) (s : ℝ) (u v : VortexSpace R) :
    actionFunctionalDeriv R n V s u v =
      ∫ r in (0 : ℝ)..R, (r * deriv u r * deriv v r + ((n : ℝ) ^ 2 / r) * (u r * v r) -
        r * V r * (u r * v r) - s * r * (u r) ^ 3 * (v r)) := by
  rw [actionFunctionalDeriv_of_pos hR n hV s u]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, kineticBilin_eq_integral hR,
    centrifugalBilin_eq_integral hR, potBilin, weightedVortexBilin_apply, quarticDeriv_apply]
  have h1 := intervalIntegrable_mul_deriv_vortex hR u v
  have h2 : IntervalIntegrable (fun r ↦ ((n : ℝ) ^ 2 / r) * (u r * v r)) volume 0 R :=
    ((intervalIntegrable_div_vortex hR u v).const_mul ((n : ℝ) ^ 2)).congr (fun _ _ ↦ by ring)
  have hwV : ContinuousOn (fun r ↦ r * V r) (Icc 0 R) := continuousOn_id.mul hV
  have h3 := intervalIntegrable_weighted hR (fun r ↦ r * V r) hwV u v
  have hwu2 : ContinuousOn (fun r ↦ r * u r * u r) (Icc 0 R) :=
    (continuousOn_id.mul (u.continuousOn_Icc hR)).mul (u.continuousOn_Icc hR)
  have h4 : IntervalIntegrable (fun r ↦ s * r * (u r) ^ 3 * v r) volume 0 R :=
    ((intervalIntegrable_weighted hR (fun r ↦ r * u r * u r) hwu2 u v).const_mul s).congr
      (fun _ _ ↦ by ring)
  rw [intervalIntegral.integral_sub ((h1.add h2).sub h3) h4,
    intervalIntegral.integral_sub (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  · congr 1; congr 1
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  · exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Strict Fréchet differentiability of `actionFunctional R n V s` on `VortexSpace R`. -/
theorem hasStrictFDerivAt_actionFunctional {R : ℝ} (hR : 0 < R) (n : ℤ) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 R)) (s : ℝ) (u : VortexSpace R) :
    HasStrictFDerivAt (fun w : VortexSpace R ↦ actionFunctional R n V s w)
      (actionFunctionalDeriv R n V s u) u := by
  have hfn : (fun w : VortexSpace R ↦ actionFunctional R n V s w) = fun w ↦
      (1 / 2 : ℝ) * kineticBilin R w w + ((n : ℝ) ^ 2 / 2) * centrifugalBilin R w w -
        (1 / 2 : ℝ) * potBilin R V hV w w - (s / 4) * quarticVal hR w :=
    funext (actionFunctional_eq_quad_quartic hR n hV s)
  have hcomb := ((((kineticBilin R).hasStrictFDerivAt_apply_self u).const_mul (1 / 2 : ℝ)).add
    (((centrifugalBilin R).hasStrictFDerivAt_apply_self u).const_mul ((n : ℝ) ^ 2 / 2))).sub
    (((potBilin R V hV).hasStrictFDerivAt_apply_self u).const_mul (1 / 2 : ℝ)) |>.sub
    ((hasStrictFDerivAt_quartic hR u).const_mul (s / 4))
  have hder : actionFunctionalDeriv R n V s u =
      (1 / 2 : ℝ) • ((kineticBilin R).flip u + kineticBilin R u) +
      ((n : ℝ) ^ 2 / 2) • ((centrifugalBilin R).flip u + centrifugalBilin R u) -
      (1 / 2 : ℝ) • ((potBilin R V hV).flip u + potBilin R V hV u) -
      (s / 4) • ((4 : ℝ) • quarticDeriv hR u) := by
    rw [kineticBilin_flip, centrifugalBilin_flip, potBilin_flip hV,
      actionFunctionalDeriv_of_pos hR n hV s u]
    ext v; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
  rw [hfn, hder]
  exact hcomb

/-- Smoothness (`ContDiff ℝ k`) of `actionFunctional R n V s` on `VortexSpace R` for any
smoothness order `k : ℕ∞ω`. -/
theorem contDiff_actionFunctional {R : ℝ} (hR : 0 < R) (n : ℤ) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 R)) (s : ℝ) {k : ℕ∞ω} :
    ContDiff ℝ k (fun u : VortexSpace R ↦ actionFunctional R n V s u) := by
  have hfn : (fun w : VortexSpace R ↦ actionFunctional R n V s w) = fun w ↦
      (1 / 2 : ℝ) * kineticBilin R w w + ((n : ℝ) ^ 2 / 2) * centrifugalBilin R w w -
        (1 / 2 : ℝ) * potBilin R V hV w w - (s / 4) * quarticVal hR w :=
    funext (actionFunctional_eq_quad_quartic hR n hV s)
  rw [hfn]
  exact (((((kineticBilin R).contDiff_apply_self.const_smul (1 / 2 : ℝ)).add
    ((centrifugalBilin R).contDiff_apply_self.const_smul ((n : ℝ) ^ 2 / 2))).sub
    ((potBilin R V hV).contDiff_apply_self.const_smul (1 / 2 : ℝ))).sub
    ((contDiff_quartic hR).const_smul (s / 4)))

/-- Exact identification of the saddle-point action $I_\beta(u)$ with the shifted action functional
`actionFunctional R n (fun r ↦ V r - β) 1 u`. -/
theorem saddleAction_eq_actionFunctional (R : ℝ) (n : ℤ) (V : ℝ → ℝ) (β : ℝ) (u : ℝ → ℝ) :
    saddleAction R n V β u = actionFunctional R n (fun r ↦ V r - β) 1 u := by
  rw [saddleAction_def, actionFunctional_def]
  congr 1
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Smoothness (`ContDiff ℝ k`) of `saddleAction R n V β` on `VortexSpace R`. -/
theorem contDiff_saddleAction {R : ℝ} (hR : 0 < R) (n : ℤ) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 R)) (β : ℝ) {k : ℕ∞ω} :
    ContDiff ℝ k (fun u : VortexSpace R ↦ saddleAction R n V β u) := by
  have hV' : ContinuousOn (fun r ↦ V r - β) (Icc 0 R) := hV.sub continuousOn_const
  simpa only [saddleAction_eq_actionFunctional] using
    contDiff_actionFunctional hR n hV' 1

/-- Strict Fréchet differentiability of `saddleAction R n V β` on `VortexSpace R`. -/
theorem hasStrictFDerivAt_saddleAction {R : ℝ} (hR : 0 < R) (n : ℤ) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 R)) (β : ℝ) (u : VortexSpace R) :
    HasStrictFDerivAt (fun w : VortexSpace R ↦ saddleAction R n V β w)
      (actionFunctionalDeriv R n (fun r ↦ V r - β) 1 u) u := by
  have hV' : ContinuousOn (fun r ↦ V r - β) (Icc 0 R) := hV.sub continuousOn_const
  simpa only [saddleAction_eq_actionFunctional] using
    hasStrictFDerivAt_actionFunctional hR n hV' 1 u

/-- Fréchet derivative of `saddleAction R n V β` on `VortexSpace R` as a continuous linear form. -/
theorem fderiv_saddleAction {R : ℝ} (hR : 0 < R) (n : ℤ) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 R)) (β : ℝ) (u : VortexSpace R) :
    fderiv ℝ (fun w : VortexSpace R ↦ saddleAction R n V β w) u =
      actionFunctionalDeriv R n (fun r ↦ V r - β) 1 u :=
  (hasStrictFDerivAt_saddleAction hR n hV β u).hasFDerivAt.fderiv

/-- Pointwise evaluation of the Fréchet derivative of `saddleAction R n V β` on `VortexSpace R`. -/
theorem fderiv_saddleAction_apply {R : ℝ} (hR : 0 < R) (n : ℤ) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 R)) (β : ℝ) (u v : VortexSpace R) :
    fderiv ℝ (fun w : VortexSpace R ↦ saddleAction R n V β w) u v =
      actionFunctionalDeriv R n (fun r ↦ V r - β) 1 u v := by
  rw [fderiv_saddleAction hR n hV β u]

/-! ### Weak solutions, Du Bois--Reymond regularity, and Lagrange multipliers -/

/-- Weak solution predicate for $(r u_r)_r - \frac{n^2}{r} u + r (V + s u^2) u = \beta r u$ in
`VortexSpace R`: $I'(u)(v) + \beta \int_0^R r u v \, dr = 0$ for all `v : VortexSpace R`. -/
def IsWeakVortexSolution (R : ℝ) (n : ℤ) (V : ℝ → ℝ) (s β : ℝ) (u : VortexSpace R) : Prop :=
  ∀ v : VortexSpace R, actionFunctionalDeriv R n (fun r ↦ V r - β) s u v = 0

/-- Definitional unfolding of `IsWeakVortexSolution`. -/
theorem isWeakVortexSolution_def (R : ℝ) (n : ℤ) (V : ℝ → ℝ) (s β : ℝ) (u : VortexSpace R) :
    IsWeakVortexSolution R n V s β u =
      ∀ v : VortexSpace R, actionFunctionalDeriv R n (fun r ↦ V r - β) s u v = 0 := by
  unfold IsWeakVortexSolution; rfl

/-- Simp characterization of `IsWeakVortexSolution`. -/
@[simp]
theorem isWeakVortexSolution_iff {R : ℝ} {n : ℤ} {V : ℝ → ℝ} {s β : ℝ} {u : VortexSpace R} :
    IsWeakVortexSolution R n V s β u ↔
      ∀ v : VortexSpace R, actionFunctionalDeriv R n (fun r ↦ V r - β) s u v = 0 := Iff.rfl

/-- Critical points of `saddleAction R n V β` on `VortexSpace R` are weak vortex solutions
for $s = 1$. -/
theorem isWeakVortexSolution_of_fderiv_saddleAction_eq_zero {R : ℝ} (hR : 0 < R) (n : ℤ)
    {V : ℝ → ℝ} (hV : ContinuousOn V (Icc 0 R)) (β : ℝ) {u : VortexSpace R}
    (hcrit : fderiv ℝ (fun w : VortexSpace R ↦ saddleAction R n V β w) u = 0) :
    IsWeakVortexSolution R n V 1 β u := by
  intro v
  rw [← fderiv_saddleAction_apply hR n hV β u v, hcrit]
  simp

private lemma integrableOn_mul_deriv_Ioo_reg {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    IntegrableOn (fun r ↦ r * deriv u r) (Ioo 0 R) := by
  have : IsFiniteMeasure (vortexMeasure R) := ⟨by
    change (volume.restrict (Ioo 0 R)) univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hsqrt : MemLp (fun r : ℝ ↦ Real.sqrt r) 2 (vortexMeasure R) := by
    refine MemLp.of_bound Real.continuous_sqrt.aestronglyMeasurable (Real.sqrt R) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg r)]; exact Real.sqrt_le_sqrt hr.2.le
  refine (hsqrt.integrable_mul (Lp.memLp u.weightedDeriv)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, u.ae_deriv_eq_weightedDeriv_div_sqrt hR] with
    r hr hdu
  simp only [Pi.mul_apply, hdu]; field_simp [(Real.sqrt_pos.mpr hr.1).ne']
  rw [Real.sq_sqrt hr.1.le, mul_comm]

private lemma exists_subinterval_of_tsupport {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ}
    (hsupp : tsupport φ ⊆ Ioo 0 R) :
    ∃ a b : ℝ, 0 < a ∧ a < R / 2 ∧ R / 2 < b ∧ b < R ∧ tsupport φ ⊆ Ioo a b := by
  obtain ⟨ε₀, hε₀, hball0⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun h ↦ (hsupp h).1.ne rfl)
  obtain ⟨ε₁, hε₁, hballR⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun h ↦ (hsupp h).2.ne rfl)
  refine ⟨min (ε₀ / 2) (R / 4), max (R - ε₁ / 2) (3 * R / 4),
    lt_min (half_pos hε₀) (by linarith), (min_le_right _ _).trans_lt (by linarith),
    (by linarith : R / 2 < 3 * R / 4).trans_le (le_max_right _ _),
    max_lt (by linarith) (by linarith), fun x hx ↦ ?_⟩
  have hx0 := hsupp hx
  have hx_ge : ε₀ ≤ x := by_contra fun _ ↦ hball0 (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0.1]; linarith) hx
  have hx_le : x ≤ R - ε₁ := by_contra fun _ ↦ hballR (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hx0.2]) hx
  exact ⟨lt_of_le_of_lt (min_le_left _ _) (by linarith),
    lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩

/-- Weak-to-classical ODE regularity: any weak vortex solution in `VortexSpace R` is a
classical $C^2((0, R)) \cap C([0, R])$ solution of `(2.1)`--`(2.2)`. -/
theorem isVortexSolution_of_weak {R : ℝ} (hR : 0 < R) (n : ℤ) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 R)) (s β : ℝ) {u : VortexSpace R}
    (hu : IsWeakVortexSolution R n V s β u) : IsVortexSolution R n V s β u := by
  let a₀ : ℝ := R / 2
  have ha₀ : a₀ ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
  let q : ℝ → ℝ := fun t ↦
    ((n : ℝ) ^ 2 / t) * u t - t * (V t - β) * u t - s * t * (u t) ^ 3
  let G : ℝ → ℝ := fun r ↦ ∫ t in a₀..r, q t
  have hq_cont : ContinuousOn q (Ioo 0 R) := by
    have huI := (u.continuousOn_Icc hR).mono Ioo_subset_Icc_self
    have hVI : ContinuousOn (fun r ↦ V r - β) (Ioo 0 R) :=
      (hV.mono Ioo_subset_Icc_self).sub continuousOn_const
    exact (((continuousOn_const.div (continuousOn_id (s := Ioo 0 R))
      fun t ht ↦ ht.1.ne').mul huI).sub
      ((continuousOn_id.mul hVI).mul huI)).sub
      ((continuousOn_const.mul continuousOn_id).mul (huI.pow 3))
  have hq_int x (hx : x ∈ Ioo 0 R) y (hy : y ∈ Ioo 0 R) : IntervalIntegrable q volume x y :=
    (hq_cont.mono (ordConnected_Ioo.uIcc_subset hx hy)).intervalIntegrable
  have hG_deriv r (hr : r ∈ Ioo 0 R) : HasDerivAt G (q r) r :=
    intervalIntegral.integral_hasDerivAt_right (hq_int a₀ ha₀ r hr)
      (hq_cont.stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hq_cont.continuousAt (isOpen_Ioo.mem_nhds hr))
  have hG_cont : ContinuousOn G (Ioo 0 R) := fun r hr ↦
    (hG_deriv r hr).continuousAt.continuousWithinAt
  have hVsub : ContinuousOn (fun r ↦ V r - β) (Icc 0 R) := hV.sub continuousOn_const
  have hdb : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo 0 R →
      ∫ r, deriv φ r • (r * deriv u r - G r) = 0 := by
    intro φ hφ hsupp
    obtain ⟨a, b, ha0, ha_mid, hb_mid, hbR, hab_supp⟩ :=
      exists_subinterval_of_tsupport hR hsupp
    have hab : a ≤ b := (ha_mid.trans hb_mid).le
    have haI : a ∈ Ioo 0 R := ⟨ha0, ha_mid.trans (hb_mid.trans hbR)⟩
    have hbI : b ∈ Ioo 0 R := ⟨(ha0.trans ha_mid).trans hb_mid, hbR⟩
    have hφ0 r (hr : r ∉ Ioo a b) : φ r = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hr (hab_supp h)
    have hdφ0 r (hr : r ∉ Ioo a b) : deriv φ r = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hr (hab_supp (tsupport_deriv_subset h))
    let v : VortexSpace R := VortexSpace.ofCompactC1 hR (hφ.of_le (by simp)) hsupp
    have hw := hu v
    rw [actionFunctionalDeriv_apply hR n hVsub s u v] at hw
    have h_ab : ∫ r in a..b, (r * deriv u r * deriv φ r + q r * φ r) = 0 := by
      rw [← hw, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hR.le,
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b) (fun r hr ↦ by
          simp [hφ0 r fun h ↦ hr ⟨h.1, h.2.le⟩, hdφ0 r fun h ↦ hr ⟨h.1, h.2.le⟩]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 R) (fun r hr ↦ by
          have hn : r ∉ Ioo a b := fun h ↦ hr ⟨ha0.trans h.1, (h.2.trans hbR).le⟩
          simp only [v, VortexSpace.ofCompactC1_apply, VortexSpace.deriv_ofCompactC1,
            hφ0 r hn, hdφ0 r hn]; ring)]
      congr 1; ext r; simp only [v, VortexSpace.ofCompactC1_apply, VortexSpace.deriv_ofCompactC1, q]
      ring
    have hG_ac : AbsolutelyContinuousOnInterval G a b := by
      refine ((contDiffOn_const (c := G a)).absolutelyContinuousOnInterval.add
        ((hq_int a haI b hbI).absolutelyContinuousOnInterval_intervalIntegral
          left_mem_uIcc)).congr fun r hr ↦ ?_
      rw [uIcc_of_le hab] at hr
      exact intervalIntegral.integral_add_adjacent_intervals
        (hq_int a₀ ha₀ a haI) (hq_int a haI r ⟨ha0.trans_le hr.1, hr.2.trans_lt hbR⟩)
    have hibp := hG_ac.integral_mul_deriv_eq_deriv_mul
      ((hφ.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval)
    have hdG : ∫ r in a..b, deriv G r * φ r = ∫ r in a..b, q r * φ r :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le hab] at hr
        rw [(hG_deriv r ⟨ha0.trans_le hr.1, hr.2.trans_lt hbR⟩).deriv]
    rw [hφ0 a fun h ↦ h.1.ne rfl, hφ0 b fun h ↦ h.2.ne rfl,
      mul_zero, mul_zero, sub_self, zero_sub, hdG] at hibp
    have hdφ_cont : ContinuousOn (deriv φ) (Icc a b) :=
      (hφ.continuous_deriv (by simp)).continuousOn
    have h1 : IntervalIntegrable (fun r ↦ r * deriv u r * deriv φ r) volume a b :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (by
        rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact (integrableOn_mul_deriv_Ioo_reg hR u).mono_set fun x hx ↦
          ⟨ha0.trans hx.1, hx.2.trans hbR⟩)).mul_continuousOn ((uIcc_of_le hab).symm ▸ hdφ_cont)
    have h2 : IntervalIntegrable (fun r ↦ q r * φ r) volume a b :=
      ((hq_cont.mono (ordConnected_Ioo.uIcc_subset haI hbI)).mul
        hφ.continuous.continuousOn).intervalIntegrable
    have h3 : IntervalIntegrable (fun r ↦ G r * deriv φ r) volume a b :=
      ((hG_cont.mono (ordConnected_Ioo.uIcc_subset haI hbI)).mul
        ((uIcc_of_le hab).symm ▸ hdφ_cont)).intervalIntegrable
    have h_ab' : (∫ r in a..b, r * deriv u r * deriv φ r) + (∫ r in a..b, q r * φ r) = 0 := by
      rwa [← intervalIntegral.integral_add h1 h2]
    have hq_neg : ∫ r in a..b, q r * φ r = -∫ r in a..b, G r * deriv φ r := by linarith [hibp]
    rw [hq_neg] at h_ab'
    simp_rw [smul_eq_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b) (fun r hr ↦ by
        simp [hdφ0 r fun h ↦ hr ⟨h.1, h.2.le⟩]),
      ← intervalIntegral.integral_of_le hab,
      show (fun r ↦ deriv φ r * (r * deriv u r - G r)) =
        fun r ↦ r * deriv u r * deriv φ r - G r * deriv φ r from funext fun _ ↦ by ring,
      intervalIntegral.integral_sub h1 h3]
    linarith
  have hf_loc : LocallyIntegrableOn (fun r ↦ r * deriv u r - G r) (Ioo 0 R) :=
    (integrableOn_mul_deriv_Ioo_reg hR u).locallyIntegrableOn.sub
      (hG_cont.locallyIntegrableOn measurableSet_Ioo)
  obtain ⟨c, hc_ae⟩ := hf_loc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hdb
  have hdu_ae : (fun r ↦ deriv u r) =ᵐ[vortexMeasure R] fun r ↦ (G r + c) / r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hc_ae] with r hr hcr
    change r * deriv u r - G r = c at hcr; field_simp [hr.1.ne']; linarith
  have hu_int_eq r (hr : r ∈ Ioo 0 R) : u r = u a₀ + ∫ t in a₀..r, (G t + c) / t := by
    have hac : AbsolutelyContinuousOnInterval u a₀ r := (le_total a₀ r).elim
      (fun har ↦ u.absolutelyContinuousOnInterval_of_pos ha₀.1 har hr.2.le)
      fun hra ↦ (u.absolutelyContinuousOnInterval_of_pos hr.1 hra ha₀.2.le).symm
    have hint2 : ∫ t in a₀..r, deriv u t = ∫ t in a₀..r, (G t + c) / t :=
      intervalIntegral.integral_congr_ae (by
        rw [← ae_restrict_iff' measurableSet_uIoc]
        exact ae_restrict_of_ae_restrict_of_subset
          (uIoc_subset_uIcc.trans (ordConnected_Ioo.uIcc_subset ha₀ hr)) hdu_ae)
    linarith [hac.integral_deriv_eq_sub]
  have hrhs_cont : ContinuousOn (fun t ↦ (G t + c) / t) (Ioo 0 R) :=
    (hG_cont.add continuousOn_const).div (continuousOn_id (s := Ioo 0 R)) fun t ht ↦ ht.1.ne'
  have hu_deriv r (hr : r ∈ Ioo 0 R) : HasDerivAt u ((G r + c) / r) r := by
    have hnhds : Ioo 0 R ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
    exact ((intervalIntegral.integral_hasDerivAt_right
      ((hrhs_cont.mono (ordConnected_Ioo.uIcc_subset ha₀ hr)).intervalIntegrable)
      (hrhs_cont.stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hrhs_cont.continuousAt hnhds)).const_add (u a₀)).congr_of_eventuallyEq
      (Eventually.mono hnhds hu_int_eq)
  rw [isVortexSolution_iff]
  refine ⟨u.continuousOn_Icc hR, ?_, u.apply_zero, u.apply_R, ?_⟩
  · have hG_c1 : ContDiffOn ℝ 1 G (Ioo 0 R) :=
      (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo (n := 0)).mpr
        ⟨fun r hr ↦ (hG_deriv r hr).differentiableAt.differentiableWithinAt,
          fun h ↦ by simp at h,
          contDiffOn_zero.mpr (hq_cont.congr fun r hr ↦ (hG_deriv r hr).deriv)⟩
    have hdu_c1 : ContDiffOn ℝ 1 (deriv u) (Ioo 0 R) :=
      ((hG_c1.add (contDiffOn_const (c := c))).div contDiffOn_id
        fun r hr ↦ hr.1.ne').congr fun r hr ↦ (hu_deriv r hr).deriv
    exact (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo (n := 1)).mpr
      ⟨fun r hr ↦ (hu_deriv r hr).differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h, hdu_c1⟩
  · intro r hr
    have hev : (fun t ↦ t * deriv u t) =ᶠ[𝓝 r] fun t ↦ G t + c :=
      Eventually.mono (isOpen_Ioo.mem_nhds hr) fun t ht ↦ by
        dsimp only; rw [(hu_deriv t ht).deriv, mul_div_cancel₀ _ ht.1.ne']
    rw [(((hG_deriv r hr).add_const c).congr_of_eventuallyEq hev).deriv]
    dsimp only [q]; ring

private lemma actionFunctionalDeriv_sub_const {R : ℝ} (hR : 0 < R) (n : ℤ) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 R)) (s β : ℝ) (u v : VortexSpace R) :
    actionFunctionalDeriv R n (fun r ↦ V r - β) s u v =
      actionFunctionalDeriv R n V s u v + β * ∫ r in (0 : ℝ)..R, r * u r * v r := by
  have hV' : ContinuousOn (fun r ↦ V r - β) (Icc 0 R) := hV.sub continuousOn_const
  rw [actionFunctionalDeriv_of_pos hR n hV' s u, actionFunctionalDeriv_of_pos hR n hV s u]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, potBilin, weightedVortexBilin_apply]
  have hwV : ContinuousOn (fun r ↦ r * V r) (Icc 0 R) := continuousOn_id.mul hV
  have h1 := intervalIntegrable_weighted hR (fun r ↦ r * V r) hwV u v
  have h2 := (intervalIntegrable_weighted hR (fun r ↦ r) continuousOn_id u v).const_mul β
  have hsub : (∫ r in (0 : ℝ)..R, r * (V r - β) * (u r * v r)) =
      (∫ r in (0 : ℝ)..R, r * V r * (u r * v r)) -
        β * ∫ r in (0 : ℝ)..R, r * u r * v r := by
    have heq : (fun r ↦ r * (V r - β) * (u r * v r)) =
        fun r ↦ r * V r * (u r * v r) - β * (r * (u r * v r)) := funext fun _ ↦ by ring
    have heq2 : (∫ r in (0 : ℝ)..R, r * (u r * v r)) = ∫ r in (0 : ℝ)..R, r * u r * v r :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [heq, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul, heq2]
  rw [hsub]; ring

/-- Lagrange-multiplier regularity on `VortexSpace R`: any minimizer of `actionFunctional R n V s`
on the power sphere `{v : VortexSpace R | beamPower R v = P₀}` ($P_0 > 0$) satisfies the classical
Euler--Lagrange BVP for some $\beta \in \mathbb{R}$. -/
theorem isVortexSolution_of_constrained_minimizer {R P₀ : ℝ} (hR : 0 < R) (hP0 : 0 < P₀)
    (n : ℤ) {V : ℝ → ℝ} (hV : ContinuousOn V (Icc 0 R)) (s : ℝ) {u : VortexSpace R}
    (hP : beamPower R u = P₀)
    (hmin : ∀ v : VortexSpace R, beamPower R v = P₀ →
      actionFunctional R n V s u ≤ actionFunctional R n V s v) :
    ∃ β : ℝ, IsVortexSolution R n V s β u := by
  have hextr : IsLocalExtrOn (fun w : VortexSpace R ↦ actionFunctional R n V s w)
      {w : VortexSpace R | beamPower R w = beamPower R u} u :=
    Or.inl (IsMinOn.isLocalMinOn fun w hw ↦ hmin w (hw.trans hP))
  obtain ⟨a, b, hab, hcomb⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt_1d
    (hasStrictFDerivAt_beamPower u) (hasStrictFDerivAt_actionFunctional hR n hV s u)
  have hb0 : b ≠ 0 := by
    intro hb; subst hb
    have ha0 : a ≠ 0 := fun ha ↦ hab (Prod.ext ha rfl)
    rw [zero_smul, add_zero] at hcomb
    have h0 := congrArg (fun f : StrongDual ℝ (VortexSpace R) ↦ f u) hcomb
    simp only [smul_apply, smul_eq_mul, zero_apply, beamPowerDeriv_self, hP] at h0
    rcases mul_eq_zero.mp h0 with rfl | hP0' <;> [exact ha0 rfl; linarith]
  refine ⟨4 * Real.pi * a / b, isVortexSolution_of_weak hR n hV s (4 * Real.pi * a / b) ?_⟩
  intro v
  have hcomb_v := congrArg (fun f : StrongDual ℝ (VortexSpace R) ↦ f v) hcomb
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply, beamPowerDeriv_apply] at hcomb_v
  rw [actionFunctionalDeriv_sub_const hR n hV s (4 * Real.pi * a / b) u v]
  have hb_mul : b * (actionFunctionalDeriv R n V s u v +
      4 * Real.pi * a / b * ∫ r in (0 : ℝ)..R, r * u r * v r) = 0 := by
    calc b * (actionFunctionalDeriv R n V s u v +
          4 * Real.pi * a / b * ∫ r in (0 : ℝ)..R, r * u r * v r)
        = a * (4 * Real.pi * ∫ r in (0 : ℝ)..R, r * u r * v r) +
            b * actionFunctionalDeriv R n V s u v := by field_simp [hb0]; ring
      _ = 0 := hcomb_v
  exact (mul_eq_zero.mp hb_mul).resolve_left hb0

private lemma isAdmissible_ofCompactC1 {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : tsupport φ ⊆ Ioo 0 R) : IsAdmissible R φ := by
  let ψ := VortexSpace.ofCompactC1 hR (hφ.of_le (by simp)) hsupp
  have hfe := ψ.hasFiniteEnergy hR
  rw [show (ψ : ℝ → ℝ) = φ from funext (VortexSpace.ofCompactC1_apply hR _ hsupp)] at hfe
  exact isAdmissible_iff.mpr ⟨(hφ.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval,
    image_eq_zero_of_notMem_tsupport fun h ↦ (hsupp h).1.ne rfl,
    image_eq_zero_of_notMem_tsupport fun h ↦ (hsupp h).2.ne rfl, hfe⟩

/-- Any constrained minimizer `IsConstrainedMinimizer R n V s P₀ u` over admissible functions
with $P(u) = P_0 > 0$ satisfies the classical Euler--Lagrange BVP for some $\beta \in \mathbb{R}$.
-/
theorem isVortexSolution_of_isConstrainedMinimizer {R P₀ : ℝ} (hR : 0 < R) (hP0 : 0 < P₀)
    (n : ℤ) {V : ℝ → ℝ} (hV : ContinuousOn V (Icc 0 R)) (s : ℝ) {u : ℝ → ℝ}
    (hu : IsConstrainedMinimizer R n V s P₀ u) :
    ∃ β : ℝ, IsVortexSolution R n V s β u := by
  rcases isConstrainedMinimizer_iff.mp hu with ⟨hu_adm, hu_P, hu_min⟩
  let uH : VortexSpace R := VortexSpace.ofAdmissible hR hu_adm
  have huH_P : beamPower R uH = P₀ := (VortexSpace.beamPower_ofAdmissible hR hu_adm).trans hu_P
  have huH_min : ∀ v : VortexSpace R, beamPower R v = P₀ →
      actionFunctional R n V s uH ≤ actionFunctional R n V s v := by
    intro v hvP
    obtain ⟨φ, hφ, hlim⟩ := v.exists_seq_smoothCompact_tendsto hR
    let ψ : ℕ → VortexSpace R := fun m ↦
      VortexSpace.ofCompactC1 hR ((hφ m).1.of_le (by simp)) (hφ m).2
    have hP_lim : Tendsto (fun m ↦ beamPower R (ψ m : VortexSpace R)) atTop (𝓝 P₀) :=
      hvP ▸ ((contDiff_beamPower (R := R) (k := 0)).continuous.tendsto v).comp hlim
    let c : ℕ → ℝ := fun m ↦ Real.sqrt (P₀ / beamPower R (ψ m))
    have hc_lim : Tendsto c atTop (𝓝 1) := by
      have hdiv := (tendsto_const_nhds (x := P₀)).div hP_lim hP0.ne'
      rw [div_self hP0.ne'] at hdiv
      simpa [c, Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hdiv
    have hI_lim : Tendsto (fun m ↦ actionFunctional R n V s (c m • ψ m : VortexSpace R)) atTop
        (𝓝 (actionFunctional R n V s (v : VortexSpace R))) := by
      have hsmul : Tendsto (fun m ↦ c m • ψ m) atTop (𝓝 ((1 : ℝ) • v)) := hc_lim.smul hlim
      rw [one_smul] at hsmul
      exact ((contDiff_actionFunctional hR n hV s (k := 0)).continuous.tendsto v).comp hsmul
    have hle_ev : ∀ᶠ m in atTop,
        actionFunctional R n V s uH ≤ actionFunctional R n V s (c m • ψ m : VortexSpace R) := by
      refine (hP_lim.eventually (Ioi_mem_nhds hP0)).mono fun m hm ↦ ?_
      let w : ℝ → ℝ := fun r ↦ c m * φ m r
      have hw_adm : IsAdmissible R w :=
        isAdmissible_ofCompactC1 hR ((contDiff_const (c := c m)).mul (hφ m).1)
          ((tsupport_mul_subset_right (f := fun _ : ℝ ↦ c m) (g := φ m)).trans (hφ m).2)
      have hw_eq : ((c m • ψ m : VortexSpace R) : ℝ → ℝ) = w := by
        ext r; simp [ψ, VortexSpace.ofCompactC1_apply, w]
      have hw_P : beamPower R w = P₀ := by
        have hφ_P : beamPower R (φ m) = beamPower R (ψ m) := by
          simp [beamPower_def, ψ, VortexSpace.ofCompactC1_apply]
        rw [show w = fun r ↦ c m * φ m r from rfl, beamPower_smul, hφ_P,
          Real.sq_sqrt (div_nonneg hP0.le hm.le), div_mul_cancel₀ P₀ hm.ne']
      rw [VortexSpace.actionFunctional_ofAdmissible hR n V s hu_adm, hw_eq]
      exact hu_min w hw_adm hw_P
    exact ge_of_tendsto hI_lim hle_ev
  obtain ⟨β, hsol⟩ := isVortexSolution_of_constrained_minimizer hR hP0 n hV s huH_P huH_min
  rcases isVortexSolution_iff.mp hsol with ⟨hc, hc2, h0, hR0, hode⟩
  refine ⟨β, isVortexSolution_iff.mpr ⟨
    hc.congr fun r hr ↦ (VortexSpace.ofAdmissible_apply hR hu_adm hr).symm,
    hc2.congr fun r hr ↦ (VortexSpace.ofAdmissible_apply hR hu_adm (Ioo_subset_Icc_self hr)).symm,
    (VortexSpace.ofAdmissible_apply hR hu_adm (left_mem_Icc.mpr hR.le)).symm ▸ h0,
    (VortexSpace.ofAdmissible_apply hR hu_adm (right_mem_Icc.mpr hR.le)).symm ▸ hR0,
    fun r hr ↦ ?_⟩⟩
  have hev : (fun t ↦ t * deriv uH t) =ᶠ[𝓝 r] fun t ↦ t * deriv u t :=
    Eventually.mono (isOpen_Ioo.mem_nhds hr) fun t ht ↦ by
      dsimp only; rw [VortexSpace.deriv_ofAdmissible hR hu_adm ht]
  have h1 := hode r hr
  rwa [hev.deriv_eq, VortexSpace.ofAdmissible_apply hR hu_adm (Ioo_subset_Icc_self hr)] at h1

end Papers.arxiv_1209_1449

end

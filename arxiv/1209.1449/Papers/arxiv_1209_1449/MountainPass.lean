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

public import PaperLib.Analysis.CalculusOfVariations.MountainPass
public import PaperLib.Analysis.Variational.Ekeland
public import PaperLib.Analysis.Variational.WeakStarCompactness
public import Papers.arxiv_1209_1449.Inequalities
public import Papers.arxiv_1209_1449.Regularity
public import Papers.arxiv_1209_1449.TentProfile
public import Papers.arxiv_1209_1449.VariationalDeriv

import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Saddle-Point Optical Vortices via the Mountain Pass Theorem

Existence of nontrivial classical solutions for the focusing two-point radial $n$-vortex boundary
value problem `(2.1)`--`(2.2)` ($s = 1$) at any prescribed propagation constant $\beta \ge V_0^+$
via the Ambrosetti--Rabinowitz mountain pass theorem on `VortexSpace R`.

## Main declarations

- `isPalaisSmale_saddleAction`: global Palais--Smale compactness for `saddleAction R n V β` on
  `VortexSpace R` when $|n| \ge 1$ and $\beta \ge V_0^+$.
- `saddleAction_sphere_barrier`: positive lower barrier $C_0 = \frac{1}{8 R^2}$ on the sphere
  $\|u\|_H^2 = \frac{1}{2 R^2}$.
- `exists_saddleAction_neg_outside`: unboundedness below via tent profiles (`I_β(v) < 0` with
  arbitrarily large $\|v\|_H^2$).
- `hasMountainPassGeometry_saddleAction`: verification of `TauCeti.HasMountainPassGeometry` for
  `saddleAction R n V β`.
- `exists_vortexSpace_critical_saddleAction`: nontrivial mountain-pass critical point in
  `VortexSpace R` attaining `TauCeti.originMountainPassLevel`.
- `theorem2`: existence of a nontrivial classical admissible vortex solution for
  $\beta \ge V_0^+$.
- `theorem2_of_pot_nonpos`: Section 4 specialization of Theorem 3.4 for nonpositive potentials
  $V \le 0$ and any $\beta \ge 0$.

## Source correspondence

Formalizes Section 3 (Lemmas 3.1--3.3 and Theorem 3.4) and the Section 4 nonpositive-potential
specialization of Theorem 3.4 of `arXiv:1209.1449v2` (`main.tex`), proved under standard Lean
axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace Papers.arxiv_1209_1449

/-! ### Private integrability and variational identity helpers -/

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

private lemma intervalIntegrable_const_div_vortex {R : ℝ} (hR : 0 < R) (c : ℝ)
    (u v : VortexSpace R) :
    IntervalIntegrable (fun r ↦ (c / r) * (u r * v r)) volume 0 R :=
  (show (fun r ↦ (c / r) * (u r * v r)) = fun r ↦ c * ((u r * v r) / r) from
    funext fun _ ↦ by ring) ▸ (intervalIntegrable_div_vortex hR u v).const_mul c

private lemma ae_deriv_sub_vortex {R : ℝ} (hR : 0 < R) (u₁ u₂ : VortexSpace R) :
    ∀ᵐ r ∂vortexMeasure R, deriv (u₁ - u₂) r = deriv u₁ r - deriv u₂ r := by
  filter_upwards [(u₁ - u₂).ae_deriv_eq_weightedDeriv_div_sqrt hR,
    u₁.ae_deriv_eq_weightedDeriv_div_sqrt hR, u₂.ae_deriv_eq_weightedDeriv_div_sqrt hR,
    Lp.coeFn_sub u₁.weightedDeriv u₂.weightedDeriv] with r h12 h1 h2 hsub
  rw [h12, h1, h2, VortexSpace.weightedDeriv_sub, hsub, Pi.sub_apply, sub_div]

private lemma saddleAction_vortex_zero (R : ℝ) (n : ℤ) (V : ℝ → ℝ) (β : ℝ) :
    saddleAction R n V β (0 : VortexSpace R) = 0 := by
  have h0 : ((0 : VortexSpace R) : ℝ → ℝ) = fun _ ↦ 0 := funext (VortexSpace.zero_apply R)
  rw [saddleAction_def]
  have hz : ∫ r in (0 : ℝ)..R,
      (r * (deriv (0 : VortexSpace R) r) ^ 2 + ((n : ℝ) ^ 2 / r) * ((0 : VortexSpace R) r) ^ 2 +
        (β - V r) * r * ((0 : VortexSpace R) r) ^ 2 - (r / 2) * ((0 : VortexSpace R) r) ^ 4) =
      ∫ _ in (0 : ℝ)..R, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp [h0]
  rw [hz, intervalIntegral.integral_zero, mul_zero]

private lemma one_le_int_sq {n : ℤ} (hn : n ≠ 0) : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
  have habs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  nlinarith [sq_abs (n : ℝ)]

private lemma norm_sq_le_saddleAction_sub_half_fderiv {R β : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R)) (hβ : potPosMax V R ≤ β)
    (u : VortexSpace R) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤
      2 * saddleAction R n V β u -
        (1 / 2 : ℝ) * fderiv ℝ (fun w : VortexSpace R ↦ saddleAction R n V β w) u u := by
  have hV' : ContinuousOn (fun r ↦ V r - β) (Icc 0 R) := hV.sub continuousOn_const
  have hi_d : IntervalIntegrable (fun r ↦ r * (deriv u r) ^ 2) volume 0 R :=
    (intervalIntegrable_mul_deriv_vortex hR u u).congr (fun _ _ ↦ by ring)
  have hi_c : IntervalIntegrable (fun r ↦ ((n : ℝ) ^ 2 / r) * (u r) ^ 2) volume 0 R :=
    (intervalIntegrable_const_div_vortex hR ((n : ℝ) ^ 2) u u).congr (fun _ _ ↦ by ring)
  have hi_p : IntervalIntegrable (fun r ↦ (β - V r) * r * (u r) ^ 2) volume 0 R :=
    (((continuousOn_const.sub hV).mul continuousOn_id).mul
      ((u.continuousOn_Icc hR).pow 2)).intervalIntegrable_of_Icc hR.le
  have hi_q : IntervalIntegrable (fun r ↦ (r / 2) * (u r) ^ 4) volume 0 R :=
    ((continuousOn_id.div_const 2).mul
      ((u.continuousOn_Icc hR).pow 4)).intervalIntegrable_of_Icc hR.le
  have hi_p2 : IntervalIntegrable (fun r ↦ r * (V r - β) * (u r * u r)) volume 0 R :=
    ((continuousOn_id.mul hV').mul
      ((u.continuousOn_Icc hR).mul (u.continuousOn_Icc hR))).intervalIntegrable_of_Icc hR.le
  have hi_q2 : IntervalIntegrable (fun r ↦ 1 * r * (u r) ^ 3 * u r) volume 0 R :=
    (((continuousOn_const.mul continuousOn_id).mul ((u.continuousOn_Icc hR).pow 3)).mul
      (u.continuousOn_Icc hR)).intervalIntegrable_of_Icc hR.le
  have hi_lhs : IntervalIntegrable
      (fun r ↦ r * (deriv u r) ^ 2 + ((n : ℝ) ^ 2 / r) * (u r) ^ 2 +
        (β - V r) * r * (u r) ^ 2 - (r / 2) * (u r) ^ 4) volume 0 R :=
    ((hi_d.add hi_c).add hi_p).sub hi_q
  have hi_rhs : IntervalIntegrable
      (fun r ↦ r * deriv u r * deriv u r + ((n : ℝ) ^ 2 / r) * (u r * u r) -
        r * (V r - β) * (u r * u r) - 1 * r * (u r) ^ 3 * u r) volume 0 R :=
    (((intervalIntegrable_mul_deriv_vortex hR u u).add
      (intervalIntegrable_const_div_vortex hR ((n : ℝ) ^ 2) u u)).sub hi_p2).sub hi_q2
  have hid :
      2 * saddleAction R n V β u -
          (1 / 2 : ℝ) * fderiv ℝ (fun w : VortexSpace R ↦ saddleAction R n V β w) u u =
        ∫ r in (0 : ℝ)..R,
          (1 / 2 : ℝ) * (r * (deriv u r) ^ 2 + ((n : ℝ) ^ 2 / r) * (u r) ^ 2 +
            (β - V r) * r * (u r) ^ 2) := by
    rw [saddleAction_def, fderiv_saddleAction_apply hR n hV β u u,
      actionFunctionalDeriv_apply hR n hV' 1 u u,
      show 2 * ((1 / 2 : ℝ) * ∫ r in (0 : ℝ)..R,
        (r * (deriv u r) ^ 2 + ((n : ℝ) ^ 2 / r) * (u r) ^ 2 +
          (β - V r) * r * (u r) ^ 2 - (r / 2) * (u r) ^ 4)) =
        ∫ r in (0 : ℝ)..R,
          (r * (deriv u r) ^ 2 + ((n : ℝ) ^ 2 / r) * (u r) ^ 2 +
            (β - V r) * r * (u r) ^ 2 - (r / 2) * (u r) ^ 4) from by ring,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi_lhs (hi_rhs.const_mul _)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hi_norm : IntervalIntegrable
      (fun r ↦ (1 / 2 : ℝ) * (r * (deriv u r) ^ 2 + (u r) ^ 2 / r)) volume 0 R :=
    (hi_d.add ((intervalIntegrable_div_vortex hR u u).congr (fun _ _ ↦ by ring))).const_mul _
  have hi_dom : IntervalIntegrable
      (fun r ↦ (1 / 2 : ℝ) * (r * (deriv u r) ^ 2 + ((n : ℝ) ^ 2 / r) * (u r) ^ 2 +
        (β - V r) * r * (u r) ^ 2)) volume 0 R :=
    ((hi_d.add hi_c).add hi_p).const_mul _
  have hmono := intervalIntegral.integral_mono_on hR.le hi_norm hi_dom fun r hr ↦ by
    have hn_ge := one_le_int_sq hn
    have hdiv_nn : 0 ≤ (u r) ^ 2 / r := div_nonneg (sq_nonneg _) hr.1
    have h1 : (u r) ^ 2 / r ≤ ((n : ℝ) ^ 2 / r) * (u r) ^ 2 := by
      rw [show ((n : ℝ) ^ 2 / r) * (u r) ^ 2 = (n : ℝ) ^ 2 * ((u r) ^ 2 / r) from by ring]
      exact le_mul_of_one_le_left hdiv_nn hn_ge
    have h2 : 0 ≤ (β - V r) * r * (u r) ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ((le_potPosMax hV hr).trans hβ)) hr.1) (sq_nonneg _)
    linarith
  have hnorm : (1 / 2 : ℝ) * ‖u‖ ^ 2 =
      ∫ r in (0 : ℝ)..R, (1 / 2 : ℝ) * (r * (deriv u r) ^ 2 + (u r) ^ 2 / r) := by
    rw [u.norm_sq_eq_add_integrals hR, ← intervalIntegral.integral_add hi_d
      ((intervalIntegrable_div_vortex hR u u).congr (fun _ _ ↦ by ring)),
      ← intervalIntegral.integral_const_mul]
  rw [hid, hnorm]
  exact hmono

private lemma norm_sub_sq_le_fderiv_sub_add_cubic {R β : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R)) (hβ : potPosMax V R ≤ β)
    (u₁ u₂ : VortexSpace R) :
    ‖u₁ - u₂‖ ^ 2 ≤
      |fderiv ℝ (fun w : VortexSpace R ↦ saddleAction R n V β w) u₁ (u₁ - u₂) -
        fderiv ℝ (fun w : VortexSpace R ↦ saddleAction R n V β w) u₂ (u₁ - u₂)| +
      ∫ r in (0 : ℝ)..R, r * |((u₁ r) ^ 3 - (u₂ r) ^ 3) * (u₁ r - u₂ r)| := by
  set v : VortexSpace R := u₁ - u₂
  have hV' : ContinuousOn (fun r ↦ V r - β) (Icc 0 R) := hV.sub continuousOn_const
  have hi_w (w : VortexSpace R) : IntervalIntegrable
      (fun r ↦ r * deriv w r * deriv v r + ((n : ℝ) ^ 2 / r) * (w r * v r) -
        r * (V r - β) * (w r * v r) - 1 * r * (w r) ^ 3 * v r) volume 0 R :=
    (((intervalIntegrable_mul_deriv_vortex hR w v).add
      (intervalIntegrable_const_div_vortex hR ((n : ℝ) ^ 2) w v)).sub
      (((continuousOn_id.mul hV').mul
        ((w.continuousOn_Icc hR).mul (v.continuousOn_Icc hR))).intervalIntegrable_of_Icc
          hR.le)).sub
      ((((continuousOn_const.mul continuousOn_id).mul ((w.continuousOn_Icc hR).pow 3)).mul
        (v.continuousOn_Icc hR)).intervalIntegrable_of_Icc hR.le)
  have hdiff_id :
      fderiv ℝ (fun w : VortexSpace R ↦ saddleAction R n V β w) u₁ v -
          fderiv ℝ (fun w : VortexSpace R ↦ saddleAction R n V β w) u₂ v =
        ∫ r in (0 : ℝ)..R,
          (r * (deriv v r) ^ 2 + ((n : ℝ) ^ 2 / r) * (v r) ^ 2 +
            (β - V r) * r * (v r) ^ 2 - r * ((u₁ r) ^ 3 - (u₂ r) ^ 3) * v r) := by
    rw [fderiv_saddleAction_apply hR n hV β u₁ v, fderiv_saddleAction_apply hR n hV β u₂ v,
      actionFunctionalDeriv_apply hR n hV' 1 u₁ v, actionFunctionalDeriv_apply hR n hV' 1 u₂ v,
      ← intervalIntegral.integral_sub (hi_w u₁) (hi_w u₂)]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hR.le, ← ae_restrict_iff' measurableSet_Ioc,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_deriv_sub_vortex hR u₁ u₂] with r hdr
    have hv_pt : v r = u₁ r - u₂ r := u₁.sub_apply u₂ r
    rw [hdr, hv_pt]
    ring
  have hi_quad : IntervalIntegrable
      (fun r ↦ r * (deriv v r) ^ 2 + ((n : ℝ) ^ 2 / r) * (v r) ^ 2 +
        (β - V r) * r * (v r) ^ 2) volume 0 R :=
    (((intervalIntegrable_mul_deriv_vortex hR v v).congr (fun _ _ ↦ by ring)).add
      ((intervalIntegrable_const_div_vortex hR ((n : ℝ) ^ 2) v v).congr
        (fun _ _ ↦ by ring))).add
      ((((continuousOn_const.sub hV).mul continuousOn_id).mul
        ((v.continuousOn_Icc hR).pow 2)).intervalIntegrable_of_Icc hR.le)
  have hi_cub : IntervalIntegrable
      (fun r ↦ r * ((u₁ r) ^ 3 - (u₂ r) ^ 3) * v r) volume 0 R :=
    ((continuousOn_id.mul (((u₁.continuousOn_Icc hR).pow 3).sub
      ((u₂.continuousOn_Icc hR).pow 3))).mul (v.continuousOn_Icc hR)).intervalIntegrable_of_Icc
      hR.le
  have hi_cub_abs : IntervalIntegrable
      (fun r ↦ r * |((u₁ r) ^ 3 - (u₂ r) ^ 3) * (u₁ r - u₂ r)|) volume 0 R :=
    (continuousOn_id.mul
      (((((u₁.continuousOn_Icc hR).pow 3).sub ((u₂.continuousOn_Icc hR).pow 3)).mul
        ((u₁.continuousOn_Icc hR).sub (u₂.continuousOn_Icc hR))).abs)).intervalIntegrable_of_Icc
      hR.le
  have hsplit :
      ∫ r in (0 : ℝ)..R,
          (r * (deriv v r) ^ 2 + ((n : ℝ) ^ 2 / r) * (v r) ^ 2 +
            (β - V r) * r * (v r) ^ 2) =
        (fderiv ℝ (fun w : VortexSpace R ↦ saddleAction R n V β w) u₁ v -
          fderiv ℝ (fun w : VortexSpace R ↦ saddleAction R n V β w) u₂ v) +
        ∫ r in (0 : ℝ)..R, r * ((u₁ r) ^ 3 - (u₂ r) ^ 3) * v r := by
    rw [hdiff_id, intervalIntegral.integral_sub hi_quad hi_cub, sub_add_cancel]
  have hnorm_le :
      ‖v‖ ^ 2 ≤
        ∫ r in (0 : ℝ)..R,
          (r * (deriv v r) ^ 2 + ((n : ℝ) ^ 2 / r) * (v r) ^ 2 +
            (β - V r) * r * (v r) ^ 2) := by
    rw [v.norm_sq_eq_add_integrals hR, ← intervalIntegral.integral_add
      ((intervalIntegrable_mul_deriv_vortex hR v v).congr (fun _ _ ↦ by ring))
      ((intervalIntegrable_div_vortex hR v v).congr (fun _ _ ↦ by ring))]
    refine intervalIntegral.integral_mono_on hR.le
      (((intervalIntegrable_mul_deriv_vortex hR v v).congr (fun _ _ ↦ by ring)).add
        ((intervalIntegrable_div_vortex hR v v).congr (fun _ _ ↦ by ring)))
      hi_quad fun r hr ↦ ?_
    have h1 : (v r) ^ 2 / r ≤ ((n : ℝ) ^ 2 / r) * (v r) ^ 2 := by
      rw [show ((n : ℝ) ^ 2 / r) * (v r) ^ 2 = (n : ℝ) ^ 2 * ((v r) ^ 2 / r) from by ring]
      exact le_mul_of_one_le_left (div_nonneg (sq_nonneg _) hr.1) (one_le_int_sq hn)
    have h2 : 0 ≤ (β - V r) * r * (v r) ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ((le_potPosMax hV hr).trans hβ)) hr.1) (sq_nonneg _)
    linarith
  have hcub_le :
      ∫ r in (0 : ℝ)..R, r * ((u₁ r) ^ 3 - (u₂ r) ^ 3) * v r ≤
        ∫ r in (0 : ℝ)..R, r * |((u₁ r) ^ 3 - (u₂ r) ^ 3) * (u₁ r - u₂ r)| := by
    refine intervalIntegral.integral_mono_on hR.le hi_cub hi_cub_abs fun r hr ↦ ?_
    have hv_pt : v r = u₁ r - u₂ r := u₁.sub_apply u₂ r
    rw [hv_pt, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hr.1
  linarith [le_abs_self (fderiv ℝ (fun w : VortexSpace R ↦ saddleAction R n V β w) u₁ v -
    fderiv ℝ (fun w : VortexSpace R ↦ saddleAction R n V β w) u₂ v)]

/-! ### Section 3: Palais--Smale condition, mountain pass geometry, and Theorem 3.4 -/

/-- **Lemma 3.1**: When $R > 0$, $n \neq 0$, $V$ is continuous on $[0, R]$, and
$\beta \ge V_0^+$, the saddle-point action functional `saddleAction R n V β` satisfies the
Palais--Smale condition on `VortexSpace R`. -/
theorem isPalaisSmale_saddleAction {R β : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R)) (hβ : potPosMax V R ≤ β) :
    TauCeti.IsPalaisSmale (fun u : VortexSpace R ↦ saddleAction R n V β u) := by
  rw [TauCeti.isPalaisSmale_iff]
  intro c
  rw [TauCeti.isPalaisSmaleAt_iff]
  intro u hu
  obtain ⟨hval, hdf⟩ := TauCeti.isPalaisSmaleSeqAt_iff.mp hu
  let D : ℕ → ℝ := fun m ↦ ‖fderiv ℝ (fun w : VortexSpace R ↦ saddleAction R n V β w) (u m)‖
  have hquad (m : ℕ) :
      (1 / 4 : ℝ) * ‖u m‖ ^ 2 ≤ 2 * saddleAction R n V β (u m) + (1 / 4 : ℝ) * (D m) ^ 2 := by
    have hcoerc := norm_sq_le_saddleAction_sub_half_fderiv hR hn hV hβ (u m)
    have hfd_bd :
        -(fderiv ℝ (fun w : VortexSpace R ↦ saddleAction R n V β w) (u m) (u m)) ≤
          D m * ‖u m‖ :=
      (neg_le_abs _).trans ((fderiv ℝ (fun w : VortexSpace R ↦ saddleAction R n V β w)
        (u m)).le_opNorm (u m))
    have ham : D m * ‖u m‖ ≤ (1 / 2 : ℝ) * ‖u m‖ ^ 2 + (1 / 2 : ℝ) * (D m) ^ 2 := by
      have hsq : 0 ≤ (‖u m‖ - D m) ^ 2 := sq_nonneg _
      linarith
    linarith
  have hev_val : ∀ᶠ m in atTop, saddleAction R n V β (u m) ≤ c + 1 :=
    (hval.eventually (gt_mem_nhds (lt_add_one c))).mono fun _ hm ↦ hm.le
  have hev_df : ∀ᶠ m in atTop, D m ≤ 1 :=
    (hdf.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hm ↦ hm.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_val.and hev_df)
  let B₁ : ℝ := Real.sqrt (max (8 * (c + 1) + 1) 0)
  have htail (m : ℕ) (hm : N ≤ m) : ‖u m‖ ≤ B₁ := by
    obtain ⟨hm_val, hm_df⟩ := hN m hm
    have hD_sq : (D m) ^ 2 ≤ 1 := by nlinarith [show 0 ≤ D m from norm_nonneg _]
    have hsq_le : ‖u m‖ ^ 2 ≤ max (8 * (c + 1) + 1) 0 := by
      have : (1 / 4 : ℝ) * ‖u m‖ ^ 2 ≤ 2 * (c + 1) + 1 / 4 := by linarith [hquad m]
      exact le_max_of_le_left (by linarith)
    rw [← Real.sqrt_sq (norm_nonneg (u m))]
    exact Real.sqrt_le_sqrt hsq_le
  let B₀ : ℝ := ∑ k ∈ Finset.range N, ‖u k‖
  let C : ℝ := max B₀ B₁
  have hbdd : ∀ m, ‖u m‖ ≤ C := fun m ↦ by
    by_cases hm : N ≤ m
    · exact (htail m hm).trans (le_max_right B₀ B₁)
    · exact (Finset.single_le_sum (fun k _ ↦ norm_nonneg (u k))
        (Finset.mem_range.mpr (not_le.mp hm))).trans (le_max_left B₀ B₁)
  obtain ⟨w, hw_norm, σ, hσ, hw⟩ := TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded hbdd
  refine ⟨w, σ, hσ, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  let Φ : VortexSpace R → ℝ := fun x ↦ saddleAction R n V β x
  let G : ℕ → ℝ := fun k ↦
    D (σ k) * (C + ‖w‖) + |fderiv ℝ Φ w (u (σ k) - w)| +
      ∫ r in (0 : ℝ)..R, r * |((u (σ k) r) ^ 3 - (w r) ^ 3) * (u (σ k) r - w r)|
  have hbound (k : ℕ) : ‖u (σ k) - w‖ ^ 2 ≤ G k := by
    have hbase := norm_sub_sq_le_fderiv_sub_add_cubic hR hn hV hβ (u (σ k)) w
    have htri : |fderiv ℝ Φ (u (σ k)) (u (σ k) - w) - fderiv ℝ Φ w (u (σ k) - w)| ≤
        |fderiv ℝ Φ (u (σ k)) (u (σ k) - w)| + |fderiv ℝ Φ w (u (σ k) - w)| := abs_sub _ _
    have hop : |fderiv ℝ Φ (u (σ k)) (u (σ k) - w)| ≤ D (σ k) * (C + ‖w‖) := by
      have h1 : |fderiv ℝ Φ (u (σ k)) (u (σ k) - w)| ≤ D (σ k) * ‖u (σ k) - w‖ :=
        (fderiv ℝ Φ (u (σ k))).le_opNorm (u (σ k) - w)
      have h2 : ‖u (σ k) - w‖ ≤ C + ‖w‖ := (norm_sub_le _ _).trans (add_le_add (hbdd _) le_rfl)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    dsimp only [G, Φ]
    linarith
  have hterm1 : Tendsto (fun k ↦ D (σ k) * (C + ‖w‖)) atTop (𝓝 0) := by
    dsimp only [D]
    simpa only [zero_mul, Function.comp_def] using (hdf.comp hσ.tendsto_atTop).mul_const (C + ‖w‖)
  have hterm2 : Tendsto (fun k ↦ |fderiv ℝ Φ w (u (σ k) - w)|) atTop (𝓝 0) := by
    have heval : Tendsto (fun k ↦ fderiv ℝ Φ w (u (σ k))) atTop (𝓝 (fderiv ℝ Φ w w)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw (fderiv ℝ Φ w)
    have hsub_lim : Tendsto (fun k ↦ fderiv ℝ Φ w (u (σ k) - w)) atTop (𝓝 0) := by
      simpa only [map_sub, sub_self] using heval.sub_const (fderiv ℝ Φ w w)
    simpa only [abs_zero] using hsub_lim.abs
  have hterm3 : Tendsto
      (fun k ↦ ∫ r in (0 : ℝ)..R, r * |((u (σ k) r) ^ 3 - (w r) ^ 3) * (u (σ k) r - w r)|)
      atTop (𝓝 0) :=
    tendsto_integral_cubic_diff_of_tendsto_toWeakSpace hR hw
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    simpa only [add_zero] using (hterm1.add hterm2).add hterm3
  have hsq_lim : Tendsto (fun k ↦ ‖u (σ k) - w‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hbound hG_lim
  have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt (‖u (σ k) - w‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, Function.comp_def] using hsqrt_lim

/-- **Lemma 3.2**: Sphere barrier for `saddleAction R n V β`: there exist $K > 0$ and $C_0 > 0$
(namely $K = \frac{1}{2 R^2}$ and $C_0 = \frac{1}{8 R^2}$) such that $C_0 \le I_\beta(u)$
whenever $\|u\|_H^2 = K$. -/
theorem saddleAction_sphere_barrier {R β : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R)) (hβ : potPosMax V R ≤ β) :
    ∃ K > 0, ∃ C₀ > 0, ∀ u : VortexSpace R, ‖u‖ ^ 2 = K → C₀ ≤ saddleAction R n V β u :=
  ⟨1 / (2 * R ^ 2), by positivity, 1 / (8 * R ^ 2), by positivity,
    fun u hu ↦ saddleAction_ge_of_norm_sq_eq hR hn hV hβ hu⟩

/-- **Lemma 3.3**: For any $K \in \mathbb{R}$, there exists $v \in \mathrm{VortexSpace}(R)$ with
$K < \|v\|_H^2$ and $I_\beta(v) < 0$. -/
theorem exists_saddleAction_neg_outside {R : ℝ} (hR : 0 < R) (n : ℤ) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 R)) (β : ℝ) :
    ∀ K : ℝ, ∃ v : VortexSpace R, K < ‖v‖ ^ 2 ∧ saddleAction R n V β v < 0 :=
  fun K ↦ exists_tentVortex_norm_gt_and_saddleAction_neg hR n hV β K

/-- Verification of Ambrosetti--Rabinowitz mountain pass geometry
(`TauCeti.HasMountainPassGeometry`) for `saddleAction R n V β` on `VortexSpace R`. -/
theorem hasMountainPassGeometry_saddleAction {R β : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R)) (hβ : potPosMax V R ≤ β) :
    ∃ e : VortexSpace R,
      TauCeti.HasMountainPassGeometry (fun u : VortexSpace R ↦ saddleAction R n V β u) e
        (Real.sqrt (1 / (2 * R ^ 2))) (1 / (8 * R ^ 2)) := by
  obtain ⟨e, he_norm, he_neg⟩ := exists_saddleAction_neg_outside hR n hV β (1 / (2 * R ^ 2))
  refine ⟨e, Real.sqrt_pos.mpr (by positivity), by positivity, ?_, ?_, he_neg.le, ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg e)]
    exact Real.sqrt_lt_sqrt (by positivity) he_norm
  · dsimp only
    rw [saddleAction_vortex_zero]
  · exact fun u hu ↦ saddleAction_ge_of_norm_eq hR hn hV hβ hu

/-- Existence of a nontrivial critical point of `saddleAction R n V β` in `VortexSpace R`
attaining the Ambrosetti--Rabinowitz mountain pass level. -/
theorem exists_vortexSpace_critical_saddleAction {R β : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R)) (hβ : potPosMax V R ≤ β) :
    ∃ u : VortexSpace R, u ≠ 0 ∧ 1 / (8 * R ^ 2) ≤ saddleAction R n V β u ∧
      (∃ e : VortexSpace R,
        TauCeti.HasMountainPassGeometry (fun w : VortexSpace R ↦ saddleAction R n V β w) e
          (Real.sqrt (1 / (2 * R ^ 2))) (1 / (8 * R ^ 2)) ∧
        saddleAction R n V β u =
          TauCeti.originMountainPassLevel (fun w : VortexSpace R ↦ saddleAction R n V β w) e) ∧
      fderiv ℝ (fun w : VortexSpace R ↦ saddleAction R n V β w) u = 0 := by
  obtain ⟨e, hmp⟩ := hasMountainPassGeometry_saddleAction hR hn hV hβ
  have hcd : ContDiff ℝ 1 (fun w : VortexSpace R ↦ saddleAction R n V β w) :=
    contDiff_saddleAction hR n hV β
  have hps := isPalaisSmale_saddleAction hR hn hV hβ
  obtain ⟨u, hu_ne0, -, hu_lvl, hu_crit⟩ :=
    hmp.exists_critical_point_of_isPalaisSmale hcd hps
  have hu_lb : 1 / (8 * R ^ 2) ≤ saddleAction R n V β u :=
    hu_lvl.symm ▸ hmp.le_mountainPassLevel hcd.continuous
  exact ⟨u, hu_ne0, hu_lb, ⟨e, hmp, hu_lvl⟩, hu_crit⟩

/-- **Theorem 3.4**: For any $R > 0$, $n \neq 0$, continuous potential $V$ on $[0, R]$, and
$\beta \ge V_0^+$, the focusing boundary value problem `(2.1)`--`(2.2)` ($s = 1$) admits a
nontrivial classical admissible solution $u$ with $I_\beta(u) \ge \frac{1}{8 R^2}$. -/
theorem theorem2 {R β : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R)) (hβ : potPosMax V R ≤ β) :
    ∃ u : ℝ → ℝ, IsVortexSolution R n V 1 β u ∧ IsAdmissible R u ∧
      (∃ r ∈ Ioo 0 R, u r ≠ 0) ∧ 1 / (8 * R ^ 2) ≤ saddleAction R n V β u := by
  obtain ⟨u, hu_ne0, hu_lb, -, hu_crit⟩ :=
    exists_vortexSpace_critical_saddleAction hR hn hV hβ
  have hw : IsWeakVortexSolution R n V 1 β u :=
    isWeakVortexSolution_of_fderiv_saddleAction_eq_zero hR n hV β hu_crit
  have hsol : IsVortexSolution R n V 1 β u := isVortexSolution_of_weak hR n hV 1 β hw
  have hadm : IsAdmissible R u := isAdmissible_of_isVortexSolution hR hn hV 1 β hsol
  have hex : ∃ r ∈ Ioo 0 R, u r ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hu_ne0 (u.ext_fun hR fun r hr ↦ by rw [hnone r hr, VortexSpace.zero_apply])
  exact ⟨u, hsol, hadm, hex, hu_lb⟩

/-- **Section 4 Corollary**: When $V \le 0$ on $[0, R]$, $V_0^+ = 0$, so Theorem 3.4 gives
a nontrivial classical admissible focusing vortex solution for every prescribed propagation
constant $\beta \ge 0$. -/
theorem theorem2_of_pot_nonpos {R β : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R))
    (hV_nonpos : ∀ r ∈ Icc 0 R, V r ≤ 0) (hβ : 0 ≤ β) :
    ∃ u : ℝ → ℝ, IsVortexSolution R n V 1 β u ∧ IsAdmissible R u ∧
      (∃ r ∈ Ioo 0 R, u r ≠ 0) ∧ 1 / (8 * R ^ 2) ≤ saddleAction R n V β u :=
  theorem2 hR hn hV ((potPosMax_eq_zero_of_nonpos hR.le hV hV_nonpos).le.trans hβ)

end Papers.arxiv_1209_1449

end

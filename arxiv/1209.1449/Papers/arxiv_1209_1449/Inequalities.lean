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

public import Papers.arxiv_1209_1449.VortexSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.Compact

/-!
# Integral and Energy Inequalities for Optical Vortices

Variational, Cauchy--Schwarz, coercivity, and virial inequalities on `VortexSpace R` and
admissible radial profiles `IsAdmissible R u` over `[0, R]`.

## Main declarations

- `integral_mul_pow_four_le_cs`, `integral_mul_pow_four_le_eps`: quartic interpolation
  inequalities `(2.13)` on `VortexSpace R` (with `_ofAdmissible` corollaries).
- `actionFunctional_ge_of_eps`: lower bound `(2.14)` for the focusing action functional $I(u)$.
- `exists_coercive_constants`, `actionFunctional_coercive_of_beamPower_lt`,
  `vortex_norm_sq_le_of_actionFunctional_le`: coercivity `(2.16)`--`(low)` and a priori $H$-norm
  bounds for subcritical beam power $P_0 < 4\pi |n|$.
- `integral_mul_sq_le_sq_mul_integral_sq_div`, `beamPower_le_two_pi_mul_sq_mul_norm_sq`:
  weighted $L^2$ inequality `(R22)`.
- `sq_integral_mul_sq_le_half_sq_mul_integral_mul_pow_four`: Cauchy--Schwarz bound `(P2)`.
- `integral_mul_pow_four_le_four_mul_integrals`,
  `integral_mul_pow_four_le_two_mul_sq_norm_pow_four`, `saddleAction_ge_sphere`,
  `saddleAction_ge_of_norm_eq`: mountain-pass sphere bounds `(3.11)` and `(3.13)`.
- `beamPower_mul_beta_le_of_virial`, `beta_neg_of_virial`,
  `beta_neg_of_virial_weightedPotPosMax`: virial bound `(2.35)` and negative $\beta$ criterion.

## Source correspondence

Formalizes the integral inequalities of `arXiv:1209.1449v2`
(`main.tex`), Section 2 (equations `(2.13)`, `(2.14)`, `(2.16)`,
`(2.17)`, `(2.20)`, `(2.40)`, `(2.43)`) and Section 3 (equations `(3.12)`, `(3.13)`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace Papers.arxiv_1209_1449

/-! ### Private integrability, monotonicity, and admissibility helpers -/

private lemma intervalIntegrable_id_Icc {R : ℝ} (hR : 0 < R) :
    IntervalIntegrable (fun r : ℝ ↦ r) volume 0 R :=
  continuousOn_id.intervalIntegrable_of_Icc hR.le

private lemma intervalIntegrable_mul_deriv_sq {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    IntervalIntegrable (fun r ↦ r * (deriv u r) ^ 2) volume 0 R :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr (u.integrableOn_mul_deriv_sq hR)

private lemma intervalIntegrable_sq_div {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    IntervalIntegrable (fun r ↦ (u r) ^ 2 / r) volume 0 R :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr u.integrableOn_sq_div

private lemma intervalIntegrable_const_div_mul_sq {R : ℝ} (hR : 0 < R) (u : VortexSpace R)
    (c : ℝ) : IntervalIntegrable (fun r ↦ c / r * (u r) ^ 2) volume 0 R :=
  (show (fun r ↦ c / r * (u r) ^ 2) = fun r ↦ c * ((u r) ^ 2 / r) from
    funext fun _ ↦ by ring) ▸ (intervalIntegrable_sq_div hR u).const_mul c

private lemma intervalIntegrable_mul_sq {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    IntervalIntegrable (fun r ↦ r * (u r) ^ 2) volume 0 R :=
  (continuousOn_id.mul ((u.continuousOn_Icc hR).pow 2)).intervalIntegrable_of_Icc hR.le

private lemma intervalIntegrable_mul_pow_four {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    IntervalIntegrable (fun r ↦ r * (u r) ^ 4) volume 0 R :=
  (continuousOn_id.mul ((u.continuousOn_Icc hR).pow 4)).intervalIntegrable_of_Icc hR.le

private lemma intervalIntegrable_mul_pot_mul_sq {R : ℝ} (hR : 0 < R) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 R)) (u : VortexSpace R) :
    IntervalIntegrable (fun r ↦ r * V r * (u r) ^ 2) volume 0 R :=
  ((continuousOn_id.mul hV).mul ((u.continuousOn_Icc hR).pow 2)).intervalIntegrable_of_Icc hR.le

private lemma integral_mul_sq_eq_beamPower {R : ℝ} (u : ℝ → ℝ) :
    ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 = beamPower R u / (2 * Real.pi) := by
  rw [beamPower_def]; field_simp [Real.pi_ne_zero]

private lemma integral_const_div_mul_sq {R : ℝ} (u : ℝ → ℝ) (c : ℝ) :
    ∫ r in (0 : ℝ)..R, (c / r) * (u r) ^ 2 = c * ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma integral_half_mul_pow_four {R : ℝ} (u : ℝ → ℝ) :
    ∫ r in (0 : ℝ)..R, (r / 2) * (u r) ^ 4 = (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma integral_mul_deriv_sq_nonneg {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    0 ≤ ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2 :=
  intervalIntegral.integral_nonneg hR.le fun _ hr ↦ mul_nonneg hr.1 (sq_nonneg _)

private lemma integral_sq_div_nonneg {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    0 ≤ ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r :=
  intervalIntegral.integral_nonneg hR.le fun _ hr ↦ div_nonneg (sq_nonneg _) hr.1

private lemma integral_mul_deriv_sq_mono {R r : ℝ} (hR : 0 < R) (u : VortexSpace R)
    (hr : r ∈ Icc 0 R) :
    ∫ s in (0 : ℝ)..r, s * (deriv u s) ^ 2 ≤ ∫ s in (0 : ℝ)..R, s * (deriv u s) ^ 2 := by
  rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hR.le]
  exact setIntegral_mono_set (u.integrableOn_mul_deriv_sq hR)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ mul_nonneg hs.1.le (sq_nonneg _))
    (Ioc_subset_Ioc_right hr.2).eventuallySubset

private lemma integral_sq_div_mono {R r : ℝ} (hR : 0 < R) (u : VortexSpace R) (hr : r ∈ Icc 0 R) :
    ∫ s in (0 : ℝ)..r, (u s) ^ 2 / s ≤ ∫ s in (0 : ℝ)..R, (u s) ^ 2 / s := by
  rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hR.le]
  exact setIntegral_mono_set u.integrableOn_sq_div
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ div_nonneg (sq_nonneg _) hs.1.le)
    (Ioc_subset_Ioc_right hr.2).eventuallySubset

private lemma sq_le_two_mul_sqrt_global {R r : ℝ} (hR : 0 < R) (u : VortexSpace R)
    (hr : r ∈ Icc 0 R) :
    (u r) ^ 2 ≤
      2 * Real.sqrt (∫ s in (0 : ℝ)..R, s * (deriv u s) ^ 2) *
        Real.sqrt (∫ s in (0 : ℝ)..R, (u s) ^ 2 / s) := by
  have h1 := Real.sqrt_le_sqrt (integral_mul_deriv_sq_mono hR u hr)
  have h2 := Real.sqrt_le_sqrt (integral_sq_div_mono hR u hr)
  linarith [mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    u.sq_le_two_mul_sqrt_mul_sqrt hR hr]

private lemma intervalIntegral_congr_Ioo {R : ℝ} (hR : 0 < R) {g₁ g₂ : ℝ → ℝ}
    (h : ∀ r ∈ Ioo 0 R, g₁ r = g₂ r) :
    ∫ r in (0 : ℝ)..R, g₁ r = ∫ r in (0 : ℝ)..R, g₂ r := by
  rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma integral_mul_deriv_sq_ofAdmissible {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf : IsAdmissible R f) :
    ∫ r in (0 : ℝ)..R, r * (deriv (VortexSpace.ofAdmissible hR hf) r) ^ 2 =
      ∫ r in (0 : ℝ)..R, r * (deriv f r) ^ 2 :=
  intervalIntegral_congr_Ioo hR fun r hr ↦ by rw [VortexSpace.deriv_ofAdmissible hR hf hr]

private lemma integral_fn_ofAdmissible {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf : IsAdmissible R f) (F : ℝ → ℝ → ℝ) :
    ∫ r in (0 : ℝ)..R, F r (VortexSpace.ofAdmissible hR hf r) = ∫ r in (0 : ℝ)..R, F r (f r) :=
  intervalIntegral_congr_Ioo hR fun r hr ↦ by
    rw [VortexSpace.ofAdmissible_apply hR hf (Ioo_subset_Icc_self hr)]

private lemma virial_ofAdmissible {R β : ℝ} {n : ℤ} {V u : ℝ → ℝ} (hR : 0 < R)
    (hu : IsAdmissible R u)
    (hvirial : β * ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 =
      (∫ r in (0 : ℝ)..R, (r * V r * (u r) ^ 2 + r * (u r) ^ 4)) -
        ∫ r in (0 : ℝ)..R, ((n : ℝ) ^ 2 / r * (u r) ^ 2 + r * (deriv u r) ^ 2)) :
    let v := VortexSpace.ofAdmissible hR hu
    β * ∫ r in (0 : ℝ)..R, r * (v r) ^ 2 =
      (∫ r in (0 : ℝ)..R, (r * V r * (v r) ^ 2 + r * (v r) ^ 4)) -
        ∫ r in (0 : ℝ)..R, ((n : ℝ) ^ 2 / r * (v r) ^ 2 + r * (deriv v r) ^ 2) := by
  intro v
  have h3 := intervalIntegral_congr_Ioo hR (g₁ := fun r ↦ (n : ℝ) ^ 2 / r * (v r) ^ 2 +
    r * (deriv v r) ^ 2) (g₂ := fun r ↦ (n : ℝ) ^ 2 / r * (u r) ^ 2 + r * (deriv u r) ^ 2)
    fun r hr ↦ by rw [VortexSpace.ofAdmissible_apply hR hu (Ioo_subset_Icc_self hr),
      VortexSpace.deriv_ofAdmissible hR hu hr]
  rw [integral_fn_ofAdmissible hR hu (fun r y ↦ r * y ^ 2),
    integral_fn_ofAdmissible hR hu (fun r y ↦ r * V r * y ^ 2 + r * y ^ 4), h3, hvirial]

/-! ### Quartic interpolation inequalities `(2.13)` -/

/-- Quartic Cauchy--Schwarz interpolation inequality on `VortexSpace R`. -/
theorem integral_mul_pow_four_le_cs {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 ≤
      (beamPower R u / Real.pi) *
        Real.sqrt (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) *
        Real.sqrt (∫ r in (0 : ℝ)..R, (u r) ^ 2 / r) := by
  set M : ℝ := 2 * Real.sqrt (∫ s in (0 : ℝ)..R, s * (deriv u s) ^ 2) *
    Real.sqrt (∫ s in (0 : ℝ)..R, (u s) ^ 2 / s)
  have hpt : ∀ r ∈ Icc 0 R, r * (u r) ^ 4 ≤ M * (r * (u r) ^ 2) := fun r hr ↦ by
    calc r * (u r) ^ 4 = (u r) ^ 2 * (r * (u r) ^ 2) := by ring
      _ ≤ M * (r * (u r) ^ 2) := mul_le_mul_of_nonneg_right (sq_le_two_mul_sqrt_global hR u hr)
          (mul_nonneg hr.1 (sq_nonneg _))
  have hint := intervalIntegral.integral_mono_on hR.le (intervalIntegrable_mul_pow_four hR u)
    ((intervalIntegrable_mul_sq hR u).const_mul M) hpt
  rw [intervalIntegral.integral_const_mul, integral_mul_sq_eq_beamPower] at hint
  refine hint.trans_eq ?_
  dsimp only [M]; field_simp [Real.pi_ne_zero]

/-- Weighted Young-type quartic interpolation inequality on `VortexSpace R` for
$\varepsilon > 0$. -/
theorem integral_mul_pow_four_le_eps {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (u : VortexSpace R) :
    ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 ≤
      ε * (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) +
        (1 / ε) * (beamPower R u / (2 * Real.pi)) ^ 2 *
          (∫ r in (0 : ℝ)..R, (u r) ^ 2 / r) := by
  set A : ℝ := ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2
  set B : ℝ := ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r
  set P : ℝ := beamPower R u
  have hA : 0 ≤ A := integral_mul_deriv_sq_nonneg hR u
  have hB : 0 ≤ B := integral_sq_div_nonneg hR u
  have hmul : ε * ((P / Real.pi) * Real.sqrt A * Real.sqrt B) ≤
      ε * (ε * A + (1 / ε) * (P / (2 * Real.pi)) ^ 2 * B) := by
    have hsq : 0 ≤ (ε * Real.sqrt A - (P / (2 * Real.pi)) * Real.sqrt B) ^ 2 := sq_nonneg _
    have h3 : ε * ((P / Real.pi) * Real.sqrt A * Real.sqrt B) =
        2 * (ε * Real.sqrt A) * ((P / (2 * Real.pi)) * Real.sqrt B) := by ring
    have h4 : ε * (ε * A + (1 / ε) * (P / (2 * Real.pi)) ^ 2 * B) =
        ε ^ 2 * A + (P / (2 * Real.pi)) ^ 2 * B := by field_simp [hε.ne']
    nlinarith [hsq, Real.sq_sqrt hA, Real.sq_sqrt hB, h3, h4]
  exact (integral_mul_pow_four_le_cs hR u).trans (le_of_mul_le_mul_left hmul hε)

/-- Quartic Cauchy--Schwarz interpolation inequality for admissible functions on `[0, R]`. -/
theorem integral_mul_pow_four_le_cs_ofAdmissible {R : ℝ} (hR : 0 < R) {u : ℝ → ℝ}
    (hu : IsAdmissible R u) :
    ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 ≤
      (beamPower R u / Real.pi) *
        Real.sqrt (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) *
        Real.sqrt (∫ r in (0 : ℝ)..R, (u r) ^ 2 / r) := by
  have h := integral_mul_pow_four_le_cs hR (VortexSpace.ofAdmissible hR hu)
  rwa [integral_fn_ofAdmissible hR hu (fun r y ↦ r * y ^ 4),
    VortexSpace.beamPower_ofAdmissible hR hu, integral_mul_deriv_sq_ofAdmissible hR hu,
    integral_fn_ofAdmissible hR hu (fun r y ↦ y ^ 2 / r)] at h

/-- Weighted Young-type quartic interpolation inequality for admissible functions on `[0, R]`. -/
theorem integral_mul_pow_four_le_eps_ofAdmissible {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {u : ℝ → ℝ} (hu : IsAdmissible R u) :
    ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 ≤
      ε * (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) +
        (1 / ε) * (beamPower R u / (2 * Real.pi)) ^ 2 *
          (∫ r in (0 : ℝ)..R, (u r) ^ 2 / r) := by
  have h := integral_mul_pow_four_le_eps hR hε (VortexSpace.ofAdmissible hR hu)
  rwa [integral_fn_ofAdmissible hR hu (fun r y ↦ r * y ^ 4),
    VortexSpace.beamPower_ofAdmissible hR hu, integral_mul_deriv_sq_ofAdmissible hR hu,
    integral_fn_ofAdmissible hR hu (fun r y ↦ y ^ 2 / r)] at h

/-! ### Action lower bound `(2.14)` and coercivity `(2.16)`--`(low)` -/

/-- Lower bound for $I(u)$ on `VortexSpace R` for $\varepsilon > 0$ when $V$ is continuous. -/
theorem actionFunctional_ge_of_eps {R ε : ℝ} {V : ℝ → ℝ}
    (hR : 0 < R) (hV : ContinuousOn V (Icc 0 R)) (n : ℤ) (hε : 0 < ε) (u : VortexSpace R) :
    (1 / 2 : ℝ) * (1 - ε / 2) * (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) +
        (1 / 2 : ℝ) * ((n : ℝ) ^ 2 - (beamPower R u) ^ 2 / (8 * Real.pi ^ 2 * ε)) *
          (∫ r in (0 : ℝ)..R, (u r) ^ 2 / r) -
        (1 / (4 * Real.pi)) * beamPower R u * potAbsMax V R ≤
      actionFunctional R n V 1 u := by
  set A : ℝ := ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2
  set B : ℝ := ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r
  set P : ℝ := beamPower R u
  have hi1 := intervalIntegrable_mul_deriv_sq hR u
  have hi2 := intervalIntegrable_const_div_mul_sq hR u ((n : ℝ) ^ 2)
  have hi3 := intervalIntegrable_mul_pot_mul_sq hR hV u
  have hi4 : IntervalIntegrable (fun r ↦ (1 : ℝ) * (r / 2) * (u r) ^ 4) volume 0 R :=
    (show (fun r ↦ (1 : ℝ) * (r / 2) * (u r) ^ 4) = fun r ↦ (1 / 2 : ℝ) * (r * (u r) ^ 4) from
      funext fun _ ↦ by ring) ▸ (intervalIntegrable_mul_pow_four hR u).const_mul _
  have hpot : ∫ r in (0 : ℝ)..R, r * V r * (u r) ^ 2 ≤
      potAbsMax V R * (P / (2 * Real.pi)) := by
    have hint := intervalIntegral.integral_mono_on hR.le hi3
      ((intervalIntegrable_mul_sq hR u).const_mul (potAbsMax V R)) fun r hr ↦ by
        rw [show r * V r * (u r) ^ 2 = V r * (r * (u r) ^ 2) from by ring]
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_le_potAbsMax hV hr))
          (mul_nonneg hr.1 (sq_nonneg _))
    rwa [intervalIntegral.integral_const_mul, integral_mul_sq_eq_beamPower] at hint
  have hsplit : actionFunctional R n V 1 u = (1 / 2 : ℝ) *
      (A + (n : ℝ) ^ 2 * B - (∫ r in (0 : ℝ)..R, r * V r * (u r) ^ 2) -
        (1 / 2 : ℝ) * (∫ r in (0 : ℝ)..R, r * (u r) ^ 4)) := by
    rw [actionFunctional_def]; congr 1
    rw [intervalIntegral.integral_sub ((hi1.add hi2).sub hi3) hi4,
      intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      integral_const_div_mul_sq,
      show (∫ r in (0 : ℝ)..R, (1 : ℝ) * (r / 2) * (u r) ^ 4) =
        ∫ r in (0 : ℝ)..R, (r / 2) * (u r) ^ 4 from
        intervalIntegral.integral_congr fun _ _ ↦ by ring,
      integral_half_mul_pow_four]
  have halg : (1 / 2 : ℝ) * (1 - ε / 2) * A +
      (1 / 2 : ℝ) * ((n : ℝ) ^ 2 - P ^ 2 / (8 * Real.pi ^ 2 * ε)) * B -
      (1 / (4 * Real.pi)) * P * potAbsMax V R =
      (1 / 2 : ℝ) * (A + (n : ℝ) ^ 2 * B - potAbsMax V R * (P / (2 * Real.pi)) -
        (1 / 2 : ℝ) * (ε * A + (1 / ε) * (P / (2 * Real.pi)) ^ 2 * B)) := by
    field_simp [Real.pi_ne_zero, hε.ne']; ring
  rw [hsplit, halg]
  linarith [integral_mul_pow_four_le_eps hR hε u]

/-- Lower bound for $I(u)$ on admissible functions over `[0, R]` for $\varepsilon > 0$. -/
theorem actionFunctional_ge_of_eps_ofAdmissible {R ε : ℝ} {V : ℝ → ℝ}
    (hR : 0 < R) (hV : ContinuousOn V (Icc 0 R)) (n : ℤ) (hε : 0 < ε)
    {u : ℝ → ℝ} (hu : IsAdmissible R u) :
    (1 / 2 : ℝ) * (1 - ε / 2) * (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) +
        (1 / 2 : ℝ) * ((n : ℝ) ^ 2 - (beamPower R u) ^ 2 / (8 * Real.pi ^ 2 * ε)) *
          (∫ r in (0 : ℝ)..R, (u r) ^ 2 / r) -
        (1 / (4 * Real.pi)) * beamPower R u * potAbsMax V R ≤
      actionFunctional R n V 1 u := by
  have h := actionFunctional_ge_of_eps hR hV n hε (VortexSpace.ofAdmissible hR hu)
  rwa [VortexSpace.beamPower_ofAdmissible hR hu,
    VortexSpace.actionFunctional_ofAdmissible hR n V 1 hu,
    integral_mul_deriv_sq_ofAdmissible hR hu,
    integral_fn_ofAdmissible hR hu (fun r y ↦ y ^ 2 / r)] at h

private lemma coercive_eps_bounds {P₀ : ℝ} {n : ℤ} (hn : n ≠ 0) (hP0 : 0 < P₀)
    (hP0_lt : P₀ < 4 * Real.pi * |(n : ℝ)|) :
    let ε := 1 + P₀ ^ 2 / (16 * Real.pi ^ 2 * (n : ℝ) ^ 2)
    0 < ε ∧ 0 < 1 - ε / 2 ∧
      1 - ε / 2 ≤ (n : ℝ) ^ 2 - P₀ ^ 2 / (8 * Real.pi ^ 2 * ε) := by
  intro ε
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    nlinarith [sq_abs (n : ℝ)]
  set x : ℝ := P₀ ^ 2 / (16 * Real.pi ^ 2 * (n : ℝ) ^ 2)
  have hx_lt : x < 1 := (div_lt_one (by positivity)).mpr <| by
    have hsq : P₀ ^ 2 < (4 * Real.pi * |(n : ℝ)|) ^ 2 := by nlinarith
    nlinarith [sq_abs (n : ℝ)]
  have hx_nn : 0 ≤ x := by positivity
  refine ⟨by linarith, by linarith, ?_⟩
  have hP : P₀ ^ 2 = 16 * Real.pi ^ 2 * (n : ℝ) ^ 2 * x := by
    dsimp only [x]; field_simp [Real.pi_ne_zero, hn_pos.ne']
  have h2 : (n : ℝ) ^ 2 - P₀ ^ 2 / (8 * Real.pi ^ 2 * ε) =
      (n : ℝ) ^ 2 * (1 - x) / (1 + x) := by
    dsimp only [ε]; rw [hP]
    field_simp [Real.pi_ne_zero, (show (0 : ℝ) < 1 + x by linarith).ne']; ring
  rw [show 1 - ε / 2 = (1 - x) / 2 from by dsimp only [ε]; ring, h2,
    div_le_div_iff₀ (by norm_num) (by linarith)]
  nlinarith

/-- Positive coercivity constants on `VortexSpace R` for $n \neq 0$ and subcritical beam power
$P_0 < 4\pi |n|$. -/
theorem exists_coercive_constants {R P₀ : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hP0 : 0 < P₀) (hP0_lt : P₀ < 4 * Real.pi * |(n : ℝ)|)
    (hV : ContinuousOn V (Icc 0 R)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ u : VortexSpace R, beamPower R u = P₀ →
      C₁ * (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) +
        C₂ * (∫ r in (0 : ℝ)..R, (u r) ^ 2 / r) -
        (1 / (4 * Real.pi)) * P₀ * potAbsMax V R ≤ actionFunctional R n V 1 u := by
  set ε : ℝ := 1 + P₀ ^ 2 / (16 * Real.pi ^ 2 * (n : ℝ) ^ 2)
  obtain ⟨hε_pos, h1, h2⟩ := coercive_eps_bounds hn hP0 hP0_lt
  refine ⟨(1 / 2 : ℝ) * (1 - ε / 2), mul_pos (by norm_num) h1,
    (1 / 2 : ℝ) * ((n : ℝ) ^ 2 - P₀ ^ 2 / (8 * Real.pi ^ 2 * ε)),
    mul_pos (by norm_num) (lt_of_lt_of_le h1 h2), fun u hu ↦ ?_⟩
  simpa only [hu] using actionFunctional_ge_of_eps hR hV n hε_pos u

/-- Positive coercivity constants for admissible functions on `[0, R]` with $n \neq 0$ and
$P_0 < 4\pi |n|$. -/
theorem exists_coercive_constants_ofAdmissible {R P₀ : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hP0 : 0 < P₀) (hP0_lt : P₀ < 4 * Real.pi * |(n : ℝ)|)
    (hV : ContinuousOn V (Icc 0 R)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ u : ℝ → ℝ, IsAdmissible R u → beamPower R u = P₀ →
      C₁ * (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) +
        C₂ * (∫ r in (0 : ℝ)..R, (u r) ^ 2 / r) -
        (1 / (4 * Real.pi)) * P₀ * potAbsMax V R ≤ actionFunctional R n V 1 u := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hmain⟩ := exists_coercive_constants hR hn hP0 hP0_lt hV
  refine ⟨C₁, hC₁, C₂, hC₂, fun u hu hPu ↦ ?_⟩
  have hv := hmain (VortexSpace.ofAdmissible hR hu) (by rwa [VortexSpace.beamPower_ofAdmissible])
  rwa [integral_mul_deriv_sq_ofAdmissible hR hu,
    integral_fn_ofAdmissible hR hu (fun r y ↦ y ^ 2 / r),
    VortexSpace.actionFunctional_ofAdmissible hR n V 1 hu] at hv

/-- Explicit $H$-norm coercivity of the focusing action on `VortexSpace R` for $n \neq 0$ and
$P_0 < 4\pi |n|$. -/
theorem actionFunctional_coercive_of_beamPower_lt {R P₀ : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hP0 : 0 < P₀) (hP0_lt : P₀ < 4 * Real.pi * |(n : ℝ)|)
    (hV : ContinuousOn V (Icc 0 R)) {u : VortexSpace R} (hu : beamPower R u = P₀) :
    ((1 - P₀ ^ 2 / (16 * Real.pi ^ 2 * (n : ℝ) ^ 2)) / 4) * ‖u‖ ^ 2 -
        (1 / (4 * Real.pi)) * P₀ * potAbsMax V R ≤
      actionFunctional R n V 1 u := by
  set ε : ℝ := 1 + P₀ ^ 2 / (16 * Real.pi ^ 2 * (n : ℝ) ^ 2)
  obtain ⟨hε_pos, _, h2⟩ := coercive_eps_bounds hn hP0 hP0_lt
  have hge := actionFunctional_ge_of_eps hR hV n hε_pos u
  rw [hu] at hge
  have hc_eq : (1 - P₀ ^ 2 / (16 * Real.pi ^ 2 * (n : ℝ) ^ 2)) / 4 =
      (1 / 2 : ℝ) * (1 - ε / 2) := by dsimp only [ε]; ring
  have hmul : (1 / 2 : ℝ) * (1 - ε / 2) * (∫ r in (0 : ℝ)..R, (u r) ^ 2 / r) ≤
      (1 / 2 : ℝ) * ((n : ℝ) ^ 2 - P₀ ^ 2 / (8 * Real.pi ^ 2 * ε)) *
        (∫ r in (0 : ℝ)..R, (u r) ^ 2 / r) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num))
      (integral_sq_div_nonneg hR u)
  rw [hc_eq, u.norm_sq_eq_add_integrals hR, mul_add]
  linarith

/-- A priori $H$-norm bound on `VortexSpace R` when $P(u) = P_0 < 4\pi |n|$ and $I(u) \le M$. -/
theorem vortex_norm_sq_le_of_actionFunctional_le {R P₀ M : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hP0 : 0 < P₀) (hP0_lt : P₀ < 4 * Real.pi * |(n : ℝ)|)
    (hV : ContinuousOn V (Icc 0 R)) {u : VortexSpace R} (hu : beamPower R u = P₀)
    (hM : actionFunctional R n V 1 u ≤ M) :
    ‖u‖ ^ 2 ≤
      (M + (1 / (4 * Real.pi)) * P₀ * potAbsMax V R) /
        ((1 - P₀ ^ 2 / (16 * Real.pi ^ 2 * (n : ℝ) ^ 2)) / 4) := by
  have hcoerc := actionFunctional_coercive_of_beamPower_lt hR hn hP0 hP0_lt hV hu
  have hc_pos : 0 < (1 - P₀ ^ 2 / (16 * Real.pi ^ 2 * (n : ℝ) ^ 2)) / 4 := by
    linarith [(coercive_eps_bounds hn hP0 hP0_lt).2.1]
  rw [le_div_iff₀ hc_pos, mul_comm]; linarith

/-! ### Weighted $L^2$ inequality `(R22)` and Cauchy--Schwarz bound `(P2)` -/

/-- Weighted $L^2$ inequality on `VortexSpace R`:
$\int_0^R r u(r)^2 \, dr \le R^2 \int_0^R \frac{u(r)^2}{r} \, dr$. -/
theorem integral_mul_sq_le_sq_mul_integral_sq_div {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 ≤ R ^ 2 * ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r := by
  rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
    ← integral_const_mul]
  refine setIntegral_mono_on
    ((continuousOn_id.mul ((u.continuousOn_Icc hR).pow 2)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)
    ((u.integrableOn_sq_div).const_mul _) measurableSet_Ioc fun r hr ↦ ?_
  have hrew : r * (u r) ^ 2 = r ^ 2 * ((u r) ^ 2 / r) := by field_simp [hr.1.ne']
  rw [hrew]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le hr.2 2)
    (div_nonneg (sq_nonneg _) hr.1.le)

/-- Weighted $L^2$ inequality for admissible functions on `[0, R]`. -/
theorem integral_mul_sq_le_sq_mul_integral_sq_div_ofAdmissible {R : ℝ} (hR : 0 < R)
    {u : ℝ → ℝ} (hu : IsAdmissible R u) :
    ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 ≤ R ^ 2 * ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r := by
  have h := integral_mul_sq_le_sq_mul_integral_sq_div hR (VortexSpace.ofAdmissible hR hu)
  rwa [integral_fn_ofAdmissible hR hu (fun r y ↦ r * y ^ 2),
    integral_fn_ofAdmissible hR hu (fun r y ↦ y ^ 2 / r)] at h

/-- Upper bound on beam power by the $H$-norm: $P(u) \le 2 \pi R^2 \|u\|_H^2$. -/
theorem beamPower_le_two_pi_mul_sq_mul_norm_sq {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    beamPower R u ≤ 2 * Real.pi * R ^ 2 * ‖u‖ ^ 2 := by
  have h1 := integral_mul_sq_le_sq_mul_integral_sq_div hR u
  have h2 : ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r ≤ ‖u‖ ^ 2 := by
    linarith [integral_mul_deriv_sq_nonneg hR u, u.norm_sq_eq_add_integrals hR]
  rw [beamPower_def]
  exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg R)))
    (by positivity)).trans_eq (by ring)

/-- Cauchy--Schwarz bound on `VortexSpace R`:
$\left(\int_0^R r u(r)^2 \, dr\right)^2 \le \frac{R^2}{2} \int_0^R r u(r)^4 \, dr$. -/
theorem sq_integral_mul_sq_le_half_sq_mul_integral_mul_pow_four {R : ℝ} (hR : 0 < R)
    (u : VortexSpace R) :
    (∫ r in (0 : ℝ)..R, r * (u r) ^ 2) ^ 2 ≤ (R ^ 2 / 2) * ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 := by
  set A : ℝ := ∫ r in (0 : ℝ)..R, r
  set B : ℝ := ∫ r in (0 : ℝ)..R, r * (u r) ^ 2
  set C : ℝ := ∫ r in (0 : ℝ)..R, r * (u r) ^ 4
  have hA_val : A = R ^ 2 / 2 := by dsimp only [A]; rw [integral_id]; ring
  have hnonneg : 0 ≤ ∫ r in (0 : ℝ)..R, r * (A * (u r) ^ 2 - B) ^ 2 :=
    intervalIntegral.integral_nonneg hR.le fun _ hr ↦ mul_nonneg hr.1 (sq_nonneg _)
  have hi_C := (intervalIntegrable_mul_pow_four hR u).const_mul (A ^ 2)
  have hi_B := (intervalIntegrable_mul_sq hR u).const_mul (2 * A * B)
  have hi_A := (intervalIntegrable_id_Icc hR).const_mul (B ^ 2)
  rw [show (fun r : ℝ ↦ r * (A * (u r) ^ 2 - B) ^ 2) =
      fun r : ℝ ↦ A ^ 2 * (r * (u r) ^ 4) - 2 * A * B * (r * (u r) ^ 2) + B ^ 2 * r from
      funext fun _ ↦ by ring,
    intervalIntegral.integral_add (hi_C.sub hi_B) hi_A,
    intervalIntegral.integral_sub hi_C hi_B, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnonneg
  have hdisc : 0 ≤ A * (A * C - B ^ 2) := by linarith
  have hdiff : 0 ≤ A * C - B ^ 2 := nonneg_of_mul_nonneg_right hdisc (by rw [hA_val]; positivity)
  rw [← hA_val]
  linarith

/-- Cauchy--Schwarz bound for admissible functions on `[0, R]`. -/
theorem sq_integral_mul_sq_le_half_sq_mul_integral_mul_pow_four_ofAdmissible {R : ℝ} (hR : 0 < R)
    {u : ℝ → ℝ} (hu : IsAdmissible R u) :
    (∫ r in (0 : ℝ)..R, r * (u r) ^ 2) ^ 2 ≤
      (R ^ 2 / 2) * ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 := by
  have h := sq_integral_mul_sq_le_half_sq_mul_integral_mul_pow_four hR
    (VortexSpace.ofAdmissible hR hu)
  rwa [integral_fn_ofAdmissible hR hu (fun r y ↦ r * y ^ 2),
    integral_fn_ofAdmissible hR hu (fun r y ↦ r * y ^ 4)] at h

/-! ### Mountain-pass sphere bounds `(3.11)` and `(3.13)` -/

/-- First quartic integral bound on `VortexSpace R`. -/
theorem integral_mul_pow_four_le_four_mul_integrals {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 ≤
      4 * (∫ r in (0 : ℝ)..R, r) * (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) *
        (∫ r in (0 : ℝ)..R, (u r) ^ 2 / r) := by
  set A : ℝ := ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2
  set B : ℝ := ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r
  have hA : 0 ≤ A := integral_mul_deriv_sq_nonneg hR u
  have hB : 0 ≤ B := integral_sq_div_nonneg hR u
  have hpt : ∀ r ∈ Icc 0 R, r * (u r) ^ 4 ≤ (4 * A * B) * r := fun r hr ↦ by
    have h4 : (u r) ^ 4 ≤ 4 * A * B := by
      calc (u r) ^ 4 = ((u r) ^ 2) ^ 2 := by ring
        _ ≤ (2 * Real.sqrt A * Real.sqrt B) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) (sq_le_two_mul_sqrt_global hR u hr) 2
        _ = 4 * (Real.sqrt A) ^ 2 * (Real.sqrt B) ^ 2 := by ring
        _ = 4 * A * B := by rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
    nlinarith [hr.1]
  have hint := intervalIntegral.integral_mono_on hR.le (intervalIntegrable_mul_pow_four hR u)
    ((intervalIntegrable_id_Icc hR).const_mul (4 * A * B)) hpt
  rw [intervalIntegral.integral_const_mul] at hint
  linarith

/-- Second quartic bound on `VortexSpace R`: $\int_0^R r u(r)^4 \, dr \le 2 R^2 \|u\|_H^4$. -/
theorem integral_mul_pow_four_le_two_mul_sq_norm_pow_four {R : ℝ} (hR : 0 < R)
    (u : VortexSpace R) :
    ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 ≤ 2 * R ^ 2 * ‖u‖ ^ 4 := by
  set A : ℝ := ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2
  set B : ℝ := ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r
  have hA : 0 ≤ A := integral_mul_deriv_sq_nonneg hR u
  have hB : 0 ≤ B := integral_sq_div_nonneg hR u
  have hnorm : A + B = ‖u‖ ^ 2 := (u.norm_sq_eq_add_integrals hR).symm
  have hAB : A * B ≤ ‖u‖ ^ 4 := by nlinarith
  have h4 := integral_mul_pow_four_le_four_mul_integrals hR u
  rw [show (∫ r in (0 : ℝ)..R, r) = R ^ 2 / 2 from by rw [integral_id]; ring] at h4
  nlinarith [sq_nonneg R]

/-- Mountain-pass sphere lower bound on `VortexSpace R`:
$\frac{1}{2}(\|u\|_H^2 - R^2 \|u\|_H^4) \le I_\beta(u)$ for $n \neq 0$ and $\beta \ge V_0^+$. -/
theorem saddleAction_ge_sphere {R β : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R)) (hβ : potPosMax V R ≤ β)
    (u : VortexSpace R) :
    (1 / 2 : ℝ) * (‖u‖ ^ 2 - R ^ 2 * ‖u‖ ^ 4) ≤ saddleAction R n V β u := by
  have hi1 := intervalIntegrable_mul_deriv_sq hR u
  have hi2 := intervalIntegrable_const_div_mul_sq hR u ((n : ℝ) ^ 2)
  have hi3 : IntervalIntegrable (fun r ↦ (β - V r) * r * (u r) ^ 2) volume 0 R :=
    (((continuousOn_const.sub hV).mul continuousOn_id).mul
      ((u.continuousOn_Icc hR).pow 2)).intervalIntegrable_of_Icc hR.le
  have hi4 : IntervalIntegrable (fun r ↦ (r / 2) * (u r) ^ 4) volume 0 R :=
    (show (fun r ↦ (r / 2) * (u r) ^ 4) = fun r ↦ (1 / 2 : ℝ) * (r * (u r) ^ 4) from
      funext fun _ ↦ by ring) ▸ (intervalIntegrable_mul_pow_four hR u).const_mul _
  have hsplit : saddleAction R n V β u = (1 / 2 : ℝ) *
      ((∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) +
        (n : ℝ) ^ 2 * (∫ r in (0 : ℝ)..R, (u r) ^ 2 / r) +
        (∫ r in (0 : ℝ)..R, (β - V r) * r * (u r) ^ 2) -
        (1 / 2 : ℝ) * (∫ r in (0 : ℝ)..R, r * (u r) ^ 4)) := by
    rw [saddleAction_def]; congr 1
    rw [intervalIntegral.integral_sub ((hi1.add hi2).add hi3) hi4,
      intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      integral_const_div_mul_sq, integral_half_mul_pow_four]
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    nlinarith [sq_abs (n : ℝ)]
  have hB_le := le_mul_of_one_le_left (integral_sq_div_nonneg hR u) hn_ge
  have hpot_nn : 0 ≤ ∫ r in (0 : ℝ)..R, (β - V r) * r * (u r) ^ 2 :=
    intervalIntegral.integral_nonneg hR.le fun r hr ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ((le_potPosMax hV hr).trans hβ)) hr.1) (sq_nonneg _)
  rw [hsplit, u.norm_sq_eq_add_integrals hR]
  linarith [integral_mul_pow_four_le_two_mul_sq_norm_pow_four hR u]

/-- Mountain-pass sphere barrier $\frac{1}{8 R^2} \le I_\beta(u)$ at
$\|u\|_H^2 = \frac{1}{2 R^2}$. -/
theorem saddleAction_ge_of_norm_sq_eq {R β : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R)) (hβ : potPosMax V R ≤ β)
    {u : VortexSpace R} (hu : ‖u‖ ^ 2 = 1 / (2 * R ^ 2)) :
    1 / (8 * R ^ 2) ≤ saddleAction R n V β u := by
  have hval : (1 / 2 : ℝ) * (‖u‖ ^ 2 - R ^ 2 * ‖u‖ ^ 4) = 1 / (8 * R ^ 2) := by
    rw [show ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 from by ring, hu]; field_simp [hR.ne']; ring
  linarith [saddleAction_ge_sphere hR hn hV hβ u]

/-- Mountain-pass sphere barrier $\frac{1}{8 R^2} \le I_\beta(u)$ at
$\|u\|_H = (2 R^2)^{-1/2}$. -/
theorem saddleAction_ge_of_norm_eq {R β : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R)) (hβ : potPosMax V R ≤ β)
    {u : VortexSpace R} (hu : ‖u‖ = Real.sqrt (1 / (2 * R ^ 2))) :
    1 / (8 * R ^ 2) ≤ saddleAction R n V β u :=
  saddleAction_ge_of_norm_sq_eq hR hn hV hβ (by rw [hu, Real.sq_sqrt (by positivity)])

/-! ### Virial upper bound `(2.35)` and negative $\beta$ criterion -/

/-- Virial upper bound for $\beta P(u) / (2\pi)$ on `VortexSpace R` for $\varepsilon > 0$. -/
theorem beamPower_mul_beta_le_of_virial {R ε β : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hV : ContinuousOn V (Icc 0 R)) (u : VortexSpace R)
    (hvirial : β * ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 =
      (∫ r in (0 : ℝ)..R, (r * V r * (u r) ^ 2 + r * (u r) ^ 4)) -
        ∫ r in (0 : ℝ)..R, ((n : ℝ) ^ 2 / r * (u r) ^ 2 + r * (deriv u r) ^ 2)) :
    (1 / (2 * Real.pi)) * β * beamPower R u ≤
      -(1 - ε) * (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) -
        ∫ r in (0 : ℝ)..R,
          ((n : ℝ) ^ 2 / r - (beamPower R u) ^ 2 / (4 * Real.pi ^ 2 * ε * r) - r * V r) *
            (u r) ^ 2 := by
  set P : ℝ := beamPower R u
  set K : ℝ := P ^ 2 / (4 * Real.pi ^ 2 * ε)
  have hi1 := intervalIntegrable_mul_deriv_sq hR u
  have hi2 := intervalIntegrable_const_div_mul_sq hR u ((n : ℝ) ^ 2)
  have hi3 := intervalIntegrable_mul_pot_mul_sq hR hV u
  have hi4 := intervalIntegrable_mul_pow_four hR u
  have hi5 := (show (fun r ↦ P ^ 2 / (4 * Real.pi ^ 2 * ε * r) * (u r) ^ 2) =
      fun r ↦ K / r * (u r) ^ 2 from funext fun _ ↦ by dsimp only [K]; ring) ▸
    intervalIntegrable_const_div_mul_sq hR u K
  have hlhs : (1 / (2 * Real.pi)) * β * P = β * ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 := by
    dsimp only [P]; rw [integral_mul_sq_eq_beamPower]; field_simp [Real.pi_ne_zero]
  have hrhs :
      ∫ r in (0 : ℝ)..R, ((n : ℝ) ^ 2 / r - P ^ 2 / (4 * Real.pi ^ 2 * ε * r) - r * V r) *
        (u r) ^ 2 =
      (∫ r in (0 : ℝ)..R, (n : ℝ) ^ 2 / r * (u r) ^ 2) -
        K * (∫ r in (0 : ℝ)..R, (u r) ^ 2 / r) - ∫ r in (0 : ℝ)..R, r * V r * (u r) ^ 2 := by
    rw [show (fun r ↦ ((n : ℝ) ^ 2 / r - P ^ 2 / (4 * Real.pi ^ 2 * ε * r) - r * V r) *
          (u r) ^ 2) = fun r ↦ (n : ℝ) ^ 2 / r * (u r) ^ 2 -
          P ^ 2 / (4 * Real.pi ^ 2 * ε * r) * (u r) ^ 2 - r * V r * (u r) ^ 2 from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_sub (hi2.sub hi5) hi3, intervalIntegral.integral_sub hi2 hi5]
    congr 2; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [K]; ring
  have hquart := (show (1 / ε) * (beamPower R u / (2 * Real.pi)) ^ 2 = K from by
    dsimp only [K, P]; field_simp [Real.pi_ne_zero, hε.ne']; ring) ▸
    integral_mul_pow_four_le_eps hR hε u
  rw [hvirial, intervalIntegral.integral_add hi3 hi4, intervalIntegral.integral_add hi2 hi1]
    at hlhs
  rw [hlhs, hrhs]; linarith

/-- Virial upper bound for $\beta P(u) / (2\pi)$ on admissible functions. -/
theorem beamPower_mul_beta_le_of_virial_ofAdmissible {R ε β : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hV : ContinuousOn V (Icc 0 R)) {u : ℝ → ℝ}
    (hu : IsAdmissible R u)
    (hvirial : β * ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 =
      (∫ r in (0 : ℝ)..R, (r * V r * (u r) ^ 2 + r * (u r) ^ 4)) -
        ∫ r in (0 : ℝ)..R, ((n : ℝ) ^ 2 / r * (u r) ^ 2 + r * (deriv u r) ^ 2)) :
    (1 / (2 * Real.pi)) * β * beamPower R u ≤
      -(1 - ε) * (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) -
        ∫ r in (0 : ℝ)..R,
          ((n : ℝ) ^ 2 / r - (beamPower R u) ^ 2 / (4 * Real.pi ^ 2 * ε * r) - r * V r) *
            (u r) ^ 2 := by
  have h := beamPower_mul_beta_le_of_virial hR hε hV (VortexSpace.ofAdmissible hR hu)
    (virial_ofAdmissible hR hu hvirial)
  rwa [VortexSpace.beamPower_ofAdmissible hR hu, integral_mul_deriv_sq_ofAdmissible hR hu,
    integral_fn_ofAdmissible hR hu (fun r y ↦
      ((n : ℝ) ^ 2 / r - (beamPower R u) ^ 2 / (4 * Real.pi ^ 2 * ε * r) - r * V r) * y ^ 2)]
    at h

/-- Negative propagation constant $\beta < 0$ via the virial bound on `VortexSpace R` when
$P(u) > 0$ and $\frac{P(u)^2}{4\pi^2} + r^2 V^+(r) < n^2$ on $[0, R]$. -/
theorem beta_neg_of_virial {R β : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hV : ContinuousOn V (Icc 0 R)) (u : VortexSpace R)
    (hvirial : β * ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 =
      (∫ r in (0 : ℝ)..R, (r * V r * (u r) ^ 2 + r * (u r) ^ 4)) -
        ∫ r in (0 : ℝ)..R, ((n : ℝ) ^ 2 / r * (u r) ^ 2 + r * (deriv u r) ^ 2))
    (hP : 0 < beamPower R u)
    (hn : ∀ r ∈ Icc 0 R,
      (beamPower R u) ^ 2 / (4 * Real.pi ^ 2) + r ^ 2 * potPos V r < (n : ℝ) ^ 2) :
    β < 0 := by
  set P : ℝ := beamPower R u
  set K : ℝ := P ^ 2 / (4 * Real.pi ^ 2)
  have h235 := beamPower_mul_beta_le_of_virial hR one_pos hV u hvirial
  simp only [sub_self, neg_zero, zero_mul, zero_sub, mul_one] at h235
  set φ : ℝ → ℝ := fun r ↦ (n : ℝ) ^ 2 - K - r ^ 2 * potPos V r
  have hφ_cont : ContinuousOn φ (Icc 0 R) :=
    continuousOn_const.sub ((continuousOn_pow 2).mul (continuousOn_potPos hV))
  obtain ⟨r₀, hr₀, hr₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hR.le⟩ hφ_cont
  set c : ℝ := φ r₀
  have hc_pos : 0 < c := by have := hn r₀ hr₀; dsimp only [c, φ, K, P]; linarith
  have hr22 := integral_mul_sq_le_sq_mul_integral_sq_div hR u
  rw [integral_mul_sq_eq_beamPower] at hr22
  have hint_pos := pos_of_mul_pos_right (lt_of_lt_of_le (div_pos hP (by positivity)) hr22)
    (sq_nonneg R)
  have hint_lb : c * ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r ≤
      ∫ r in (0 : ℝ)..R,
        ((n : ℝ) ^ 2 / r - P ^ 2 / (4 * Real.pi ^ 2 * r) - r * V r) * (u r) ^ 2 := by
    rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
      ← integral_const_mul]
    have hi_rhs : IntegrableOn
        (fun r ↦ ((n : ℝ) ^ 2 / r - P ^ 2 / (4 * Real.pi ^ 2 * r) - r * V r) * (u r) ^ 2)
        (Ioc 0 R) := by
      rw [show (fun r ↦ ((n : ℝ) ^ 2 / r - P ^ 2 / (4 * Real.pi ^ 2 * r) - r * V r) * (u r) ^ 2) =
          fun r ↦ ((n : ℝ) ^ 2 - K) * ((u r) ^ 2 / r) - r * V r * (u r) ^ 2 from
          funext fun _ ↦ by dsimp only [K]; ring]
      exact ((u.integrableOn_sq_div).const_mul _).sub
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
          (intervalIntegrable_mul_pot_mul_sq hR hV u))
    refine setIntegral_mono_on ((u.integrableOn_sq_div).const_mul c) hi_rhs measurableSet_Ioc
      fun r hr ↦ ?_
    have hc_le : c ≤ (n : ℝ) ^ 2 - K - r ^ 2 * V r := by
      have h1 : c ≤ φ r := hr₀_min (Ioc_subset_Icc_self hr)
      have h2 := mul_le_mul_of_nonneg_left (le_potPos V r) (sq_nonneg r)
      dsimp only [φ] at h1; linarith
    have hrew : ((n : ℝ) ^ 2 - K - r ^ 2 * V r) / r =
        (n : ℝ) ^ 2 / r - P ^ 2 / (4 * Real.pi ^ 2 * r) - r * V r := by
      dsimp only [K]; field_simp [hr.1.ne']
    have hdiv := hrew ▸ div_le_div_of_nonneg_right hc_le hr.1.le
    rw [show c * ((u r) ^ 2 / r) = (c / r) * (u r) ^ 2 from by ring]
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
  have hneg : β * ((1 / (2 * Real.pi)) * P) < 0 := by have := mul_pos hc_pos hint_pos; linarith
  exact neg_of_mul_neg_left hneg (mul_pos (by positivity) hP).le

/-- Negative $\beta$ criterion via `weightedPotPosMax V R` for admissible functions. -/
theorem beta_neg_of_virial_weightedPotPosMax {R β : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hV : ContinuousOn V (Icc 0 R)) {u : ℝ → ℝ} (hu : IsAdmissible R u)
    (hvirial : β * ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 =
      (∫ r in (0 : ℝ)..R, (r * V r * (u r) ^ 2 + r * (u r) ^ 4)) -
        ∫ r in (0 : ℝ)..R, ((n : ℝ) ^ 2 / r * (u r) ^ 2 + r * (deriv u r) ^ 2))
    (hP : 0 < beamPower R u)
    (hn : (beamPower R u) ^ 2 / (4 * Real.pi ^ 2) + weightedPotPosMax V R < (n : ℝ) ^ 2) :
    β < 0 := by
  refine beta_neg_of_virial hR hV (VortexSpace.ofAdmissible hR hu)
    (virial_ofAdmissible hR hu hvirial) ?_ fun r hr ↦ ?_
  · rwa [VortexSpace.beamPower_ofAdmissible hR hu]
  · rw [VortexSpace.beamPower_ofAdmissible hR hu]
    exact lt_of_le_of_lt (add_le_add le_rfl (mul_potPos_le_weightedPotPosMax hV hr)) hn

end Papers.arxiv_1209_1449

end

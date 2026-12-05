module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiyue Ouyang, Vincent Andrieu, and
   Bayu Jayawardhana, "On the Characterization of the Duhem Hysteresis Operator with Clockwise
   Input-Output Dynamics", arXiv:1201.2035 (v2, 2012-07-19; Systems & Control Letters, 2013,
   DOI: 10.1016/j.sysconle.2012.11.022), https://arxiv.org/abs/1201.2035v2. Original paper copyright
   (c) 2012 Ruiyue Ouyang, Vincent Andrieu, and Bayu Jayawardhana, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
   of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_1201_2035.Intersecting

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Explicit Traversing, Intersecting, and Clockwise Storage Functions for the Dahl Model

Closed-form analysis of the Dahl friction hysteresis model (`r = 1`) from Ruiyue Ouyang, Vincent
Andrieu, and Bayu Jayawardhana, *On the Characterization of the Duhem Hysteresis Operator with
Clockwise Input-Output Dynamics* (`arXiv:1201.2035v2`, Systems & Control Letters, 2013), formalized
in Lean with standard axioms (namespace `Papers.arxiv_1201_2035`): quantitative exponential
forward-invariance of $D = (-F_c, F_c) \times \mathbb{R}$, zero anhysteresis curve
$f_{\mathrm{an}} = 0$ and sign condition **(A)**, closed-form traversing curve $\omega_\Phi$,
intersecting function $\Lambda$ (with $C^1$ regularity on $D$), and clockwise storage function
$H_{\circlearrowright}$ (both the intermediate integral evaluation in terms of $u^* = \Lambda(y, u)$
and the logarithmic closed form), together with positive definiteness in $y$, explicit Fréchet
derivative, clockwise dissipativity, and clockwise input-output dynamics.

## Main declarations

* **Domain & invariance**: `dahlDomain`, `mem_dahlDomain_iff`,
  `isOpen_dahlDomain`, `sub_mul_exp_le_sub_of_isDuhemSolution_dahl`,
  `add_mul_exp_le_add_of_isDuhemSolution_dahl`, `isDuhemSolution_dahl_mem_Ioo`,
  `hasDuhemOperatorOn_dahlDomain`, `duhemOperator_dahl_mem_Ioo`.
* **Anhysteresis & condition (A)**: `isAnhysteresisFunction_dahl`,
  `isAnhysteresisFunctionOn_dahlDomain`, `hasClockwiseDirectionSign_dahl`,
  `hasClockwiseDirectionSignOn_dahlDomain`.
* **Traversing & intersecting functions**: `dahlTraversing`,
  `dahlTraversing_self`, `dahlTraversing_of_ge`, `dahlTraversing_of_le`,
  `dahlTraversing_mem_Ioo`, `traversingFunction_dahl_eq`,
  `dahlIntersecting`, `dahlIntersecting_of_nonneg`,
  `dahlIntersecting_of_neg`, `dahlIntersecting_zero`,
  `isIntersectingFunctionOn_dahlIntersecting`,
  `exists_isIntersectingFunctionOn_c1_dahl`, `contDiffOn_dahlIntersecting`.
* **Clockwise storage & dissipativity**: `dahlStorage`, `dahlStorage_of_nonneg`,
  `dahlStorage_of_neg`, `dahlStorage_zero`, `dahlStorage_eq_abs`,
  `clockwiseStorage_dahl_eq_intermediate`, `clockwiseStorage_dahl_eq`,
  `dahlStorage_nonneg`, `dahlStorage_eq_zero_iff`,
  `hasFDerivAt_dahlStorage`, `contDiff_dahlStorage`,
  `contDiffOn_dahlStorage`, `ae_deriv_dahlStorage_le_of_isDuhemSolution`,
  `dahlStorage_sub_le_integral_of_isDuhemSolution`,
  `isDuhemClockwiseOn_dahlDomain`, `isDuhemClockwise_dahl`.

## Source correspondence

* Section 3.4 (`\label{prop2}` domain $D = (-F_c, F_c) \times \mathbb{R}$) and Section 4.1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1201_2035

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### Section 1: Saturated Dahl domain and quantitative trajectory invariance -/

section DomainAndInvariance

/-- The open saturated output strip `D = (-F_c, F_c) × ℝ` for the Dahl friction model. -/
def dahlDomain (Fc : ℝ) : Set (ℝ × ℝ) := Set.Ioo (-Fc) Fc ×ˢ Set.univ
theorem dahlDomain_def (Fc : ℝ) : dahlDomain Fc = Set.Ioo (-Fc) Fc ×ˢ Set.univ := rfl

@[simp, grind =]
theorem mem_dahlDomain_iff {Fc : ℝ} {p : ℝ × ℝ} :
    p ∈ dahlDomain Fc ↔ -Fc < p.1 ∧ p.1 < Fc := by simp [dahlDomain_def]

/-- Openness of the saturated Dahl phase strip `(-F_c, F_c) × ℝ`. -/
theorem isOpen_dahlDomain (Fc : ℝ) : IsOpen (dahlDomain Fc) := isOpen_Ioo.prod isOpen_univ

private lemma pos_of_mem_dahlDomain {Fc : ℝ} {p : ℝ × ℝ} (hp : p ∈ dahlDomain Fc) : 0 < Fc := by
  obtain ⟨h1, h2⟩ := mem_dahlDomain_iff.mp hp; linarith

private lemma mul_exp_neg_integral_le_of_ae_hasDerivAt {z z' k : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hz : AbsolutelyContinuousOnInterval z 0 t) (hk : IntervalIntegrable k volume 0 t)
    (hderiv : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t),
      HasDerivAt z (z' s) s ∧ 0 ≤ z' s + k s * z s) :
    z 0 * Real.exp (-∫ s in (0 : ℝ)..t, k s) ≤ z t := by
  let K : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, k s
  let E : ℝ → ℝ := fun r ↦ Real.exp (K r)
  have hK_ac := hk.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hg_ac : AbsolutelyContinuousOnInterval (fun r ↦ z r * E r) 0 t :=
    hz.mul (hK_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt)
  have hd_nonneg : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), 0 ≤ deriv (fun r ↦ z r * E r) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv,
      hk.ae_hasDerivAt_integral] with s hs hsK hst
    have hdg : HasDerivAt (fun r ↦ z r * E r) ((z' s + k s * z s) * E s) s :=
      ((hs hst).1.mul (hsK (uIcc_of_le ht ▸ hst) 0 left_mem_uIcc).exp).congr_deriv
        (by dsimp only [E, K]; ring)
    rw [hdg.deriv]; exact mul_nonneg (hs hst).2 (Real.exp_nonneg _)
  have hint : ∫ s in (0 : ℝ)..t, (0 : ℝ) ≤ z t * E t - z 0 * E 0 := by
    rw [← hg_ac.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict ht intervalIntegrable_const
      hg_ac.intervalIntegrable_deriv hd_nonneg
  rw [intervalIntegral.integral_zero] at hint
  have hE0 : E 0 = 1 := by simp [E, K]
  dsimp only [E] at hint hE0; rw [hE0, mul_one] at hint
  have hmul := mul_le_mul_of_nonneg_right (by linarith : z 0 ≤ z t * Real.exp (K t))
    (Real.exp_nonneg (-K t))
  simpa only [K, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] using hmul

/-- Quantitative upper-barrier bound for the `r = 1` Dahl model: along any Carathéodory solution
`y` for `u ∈ AC([0, ∞))`, `(F_c - y₀) exp(-(ρ / F_c) ∫_0^t |u'(s)| ds) ≤ F_c - y(t)`. -/
theorem sub_mul_exp_le_sub_of_isDuhemSolution_dahl {ρ Fc y₀ : ℝ} {u y : ℝ → ℝ}
    (hρ : 0 < ρ) (hFc : 0 < Fc) (hu : IsACOnNonneg u)
    (hy : IsDuhemSolution (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) u y₀ y) {t : ℝ} (ht : 0 ≤ t) :
    (Fc - y₀) * Real.exp (-(ρ / Fc) * ∫ s in (0 : ℝ)..t, |deriv u s|) ≤ Fc - y t := by
  let k : ℝ → ℝ := fun s ↦ (ρ / Fc) * |deriv u s|
  have hk : IntervalIntegrable k volume 0 t :=
    (hu.intervalIntegrable_deriv le_rfl ht).norm.const_mul (ρ / Fc)
  have hz : AbsolutelyContinuousOnInterval (fun r ↦ Fc - y r) 0 t :=
    (LipschitzWith.const Fc).lipschitzOnWith.absolutelyContinuousOnInterval.sub
      (hy.isACOnNonneg t ht)
  have hle := mul_exp_neg_integral_le_of_ae_hasDerivAt
    (z' := fun s ↦ -duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (y s) (u s) (deriv u s)) ht hz hk ?_
  · rwa [hy.initial, intervalIntegral.integral_const_mul, ← neg_mul] at hle
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hy.ae_hasDerivAt]
      with s hs
    refine ⟨(hasDerivAt_const s Fc).sub hs |>.congr_deriv (zero_sub _), ?_⟩
    rw [show -duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (y s) (u s) (deriv u s) +
        k s * (Fc - y s) = -2 * ρ * min 0 (deriv u s) by
      dsimp only [k]
      rw [duhemSlope_def, dahlF1_one, dahlF2_one, ← max_zero_sub_min_zero (deriv u s)]
      field_simp [hFc.ne']; ring]
    nlinarith [min_le_left (0 : ℝ) (deriv u s)]

/-- Quantitative lower-barrier bound for the `r = 1` Dahl model: along any Carathéodory solution
`y` for `u ∈ AC([0, ∞))`, `(F_c + y₀) exp(-(ρ / F_c) ∫_0^t |u'(s)| ds) ≤ F_c + y(t)`. -/
theorem add_mul_exp_le_add_of_isDuhemSolution_dahl {ρ Fc y₀ : ℝ} {u y : ℝ → ℝ}
    (hρ : 0 < ρ) (hFc : 0 < Fc) (hu : IsACOnNonneg u)
    (hy : IsDuhemSolution (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) u y₀ y) {t : ℝ} (ht : 0 ≤ t) :
    (Fc + y₀) * Real.exp (-(ρ / Fc) * ∫ s in (0 : ℝ)..t, |deriv u s|) ≤ Fc + y t := by
  let k : ℝ → ℝ := fun s ↦ (ρ / Fc) * |deriv u s|
  have hk : IntervalIntegrable k volume 0 t :=
    (hu.intervalIntegrable_deriv le_rfl ht).norm.const_mul (ρ / Fc)
  have hz : AbsolutelyContinuousOnInterval (fun r ↦ Fc + y r) 0 t :=
    (LipschitzWith.const Fc).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hy.isACOnNonneg t ht)
  have hle := mul_exp_neg_integral_le_of_ae_hasDerivAt
    (z' := fun s ↦ duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (y s) (u s) (deriv u s)) ht hz hk ?_
  · rwa [hy.initial, intervalIntegral.integral_const_mul, ← neg_mul] at hle
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hy.ae_hasDerivAt]
      with s hs
    refine ⟨(hasDerivAt_const s Fc).add hs |>.congr_deriv (zero_add _), ?_⟩
    rw [show duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (y s) (u s) (deriv u s) +
        k s * (Fc + y s) = 2 * ρ * max 0 (deriv u s) by
      dsimp only [k]
      rw [duhemSlope_def, dahlF1_one, dahlF2_one, ← max_zero_sub_min_zero (deriv u s)]
      field_simp [hFc.ne']; ring]
    nlinarith [le_max_left (0 : ℝ) (deriv u s)]

/-- Forward invariance of `(-F_c, F_c)` for Carathéodory solutions of the `r = 1` Dahl model. -/
theorem isDuhemSolution_dahl_mem_Ioo {ρ Fc y₀ : ℝ} {u y : ℝ → ℝ}
    (hρ : 0 < ρ) (hFc : 0 < Fc) (hu : IsACOnNonneg u)
    (hy : IsDuhemSolution (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) u y₀ y)
    (hy₀_gt : -Fc < y₀) (hy₀_lt : y₀ < Fc) {t : ℝ} (ht : 0 ≤ t) :
    -Fc < y t ∧ y t < Fc := by
  have hexp : 0 < Real.exp (-(ρ / Fc) * ∫ s in (0 : ℝ)..t, |deriv u s|) := Real.exp_pos _
  have hlow := add_mul_exp_le_add_of_isDuhemSolution_dahl hρ hFc hu hy ht
  have hhigh := sub_mul_exp_le_sub_of_isDuhemSolution_dahl hρ hFc hu hy ht
  exact ⟨by linarith [mul_pos (by linarith : 0 < Fc + y₀) hexp],
    by linarith [mul_pos (by linarith : 0 < Fc - y₀) hexp]⟩

/-- Domain well-posedness of the `r = 1` Dahl Duhem operator on `(-F_c, F_c) × ℝ`. -/
theorem hasDuhemOperatorOn_dahlDomain {ρ Fc : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc) :
    HasDuhemOperatorOn (dahlDomain Fc) (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) := by
  rw [hasDuhemOperatorOn_iff]; intro u hu y₀ h0
  obtain ⟨hy₀_gt, hy₀_lt⟩ := mem_dahlDomain_iff.mp h0
  obtain ⟨y, hy⟩ :=
    (hasGlobalDuhemOperator_iff _ _).mp (hasGlobalDuhemOperator_dahl hρ hFc le_rfl) u hu y₀
  exact ⟨y, hy, fun t ht ↦
    mem_dahlDomain_iff.mpr (isDuhemSolution_dahl_mem_Ioo hρ hFc hu hy hy₀_gt hy₀_lt ht)⟩

/-- Output trajectory of the `r = 1` Dahl Duhem operator stays strictly inside `(-F_c, F_c)` for
all `t ≥ 0` whenever `u ∈ AC([0, ∞))` and `y₀ ∈ (-F_c, F_c)`. -/
theorem duhemOperator_dahl_mem_Ioo {ρ Fc y₀ : ℝ} {u : ℝ → ℝ}
    (hρ : 0 < ρ) (hFc : 0 < Fc) (hu : IsACOnNonneg u) (hy₀ : y₀ ∈ Set.Ioo (-Fc) Fc)
    {t : ℝ} (ht : 0 ≤ t) :
    -Fc < duhemOperator (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) u y₀ t ∧
      duhemOperator (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) u y₀ t < Fc :=
  isDuhemSolution_dahl_mem_Ioo hρ hFc hu
    ((hasGlobalDuhemOperator_dahl hρ hFc le_rfl).isDuhemSolution_duhemOperator hu y₀)
    hy₀.1 hy₀.2 ht

end DomainAndInvariance

/-! ### Section 2: Zero anhysteresis function and clockwise direction sign condition -/

section AnhysteresisAndSign

private lemma duhemF_dahl_one (ρ Fc : ℝ) (p : ℝ × ℝ) :
    duhemF (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) p = -(ρ * (p.1 / Fc)) := by
  rw [duhemF_def, dahlF1_one, dahlF2_one]; ring

/-- The zero function `ξ ↦ 0` is the global anhysteresis function of the `r = 1` Dahl model for
`0 < ρ` and `0 < Fc`. -/
theorem isAnhysteresisFunction_dahl {ρ Fc : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc) :
    IsAnhysteresisFunction (duhemF (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1)) (fun _ ↦ 0) := by
  rw [isAnhysteresisFunction_iff]; intro σ ξ
  rw [duhemF_dahl_one, neg_eq_zero, mul_eq_zero, div_eq_zero_iff]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ (hρ.ne' h0).elim)
    (fun h0 ↦ h0.elim id fun h0' ↦ (hFc.ne' h0').elim), fun h ↦ Or.inr (Or.inl h)⟩

/-- The zero function `ξ ↦ 0` is an anhysteresis function of the `r = 1` Dahl model on
`dahlDomain Fc` for `0 < ρ` and `0 < Fc`. -/
theorem isAnhysteresisFunctionOn_dahlDomain {ρ Fc : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc) :
    IsAnhysteresisFunctionOn (dahlDomain Fc) (duhemF (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1))
      (fun _ ↦ 0) := by
  rw [isAnhysteresisFunctionOn_iff]
  exact ⟨fun _ ↦ mem_dahlDomain_iff.mpr ⟨neg_lt_zero.mpr hFc, hFc⟩,
    fun σ ξ _ ↦ (isAnhysteresisFunction_iff _ _).mp (isAnhysteresisFunction_dahl hρ hFc) σ ξ⟩

/-- Global clockwise direction sign condition for the `r = 1` Dahl model with `fAn = 0`. -/
theorem hasClockwiseDirectionSign_dahl {ρ Fc : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc) :
    HasClockwiseDirectionSign (duhemF (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1)) (fun _ ↦ 0) := by
  rw [hasClockwiseDirectionSign_iff]; intro σ ξ; rw [duhemF_dahl_one]
  exact ⟨fun hle ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hρ.le
    (div_nonpos_of_nonpos_of_nonneg hle hFc.le)),
    fun hgt ↦ neg_neg_of_pos (mul_pos hρ (div_pos hgt hFc))⟩

/-- Clockwise direction sign condition on `dahlDomain Fc` for the `r = 1` Dahl model with
`fAn = 0`. -/
theorem hasClockwiseDirectionSignOn_dahlDomain {ρ Fc : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc) :
    HasClockwiseDirectionSignOn (dahlDomain Fc) (duhemF (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1))
      (fun _ ↦ 0) := by
  rw [hasClockwiseDirectionSignOn_iff]
  exact fun σ ξ _ ↦
    (hasClockwiseDirectionSign_iff _ _).mp (hasClockwiseDirectionSign_dahl hρ hFc) σ ξ

end AnhysteresisAndSign

/-! ### Section 3: Explicit traversing curve for the Dahl model (`r = 1`) -/

section Traversing

/-- Closed-form traversing curve `ω_Φ(τ, σ, ξ)` of the `r = 1` Dahl model. -/
noncomputable def dahlTraversing (ρ Fc τ σ ξ : ℝ) : ℝ :=
  if τ < ξ then -Fc + (σ + Fc) * Real.exp ((ρ / Fc) * (τ - ξ))
  else Fc + (σ - Fc) * Real.exp ((ρ / Fc) * (ξ - τ))

theorem dahlTraversing_def (ρ Fc τ σ ξ : ℝ) :
    dahlTraversing ρ Fc τ σ ξ =
      if τ < ξ then -Fc + (σ + Fc) * Real.exp ((ρ / Fc) * (τ - ξ))
      else Fc + (σ - Fc) * Real.exp ((ρ / Fc) * (ξ - τ)) := rfl

@[simp, grind =]
theorem dahlTraversing_self (ρ Fc σ ξ : ℝ) : dahlTraversing ρ Fc ξ σ ξ = σ := by
  simp [dahlTraversing_def]

/-- Forward-branch formula for `dahlTraversing` on the closed half-line `[ξ, ∞)`. -/
theorem dahlTraversing_of_ge (ρ Fc : ℝ) {τ σ ξ : ℝ} (h : ξ ≤ τ) :
    dahlTraversing ρ Fc τ σ ξ = Fc + (σ - Fc) * Real.exp ((ρ / Fc) * (ξ - τ)) := by
  rw [dahlTraversing_def, ite_eq_right (not_lt.mpr h)]

/-- Backward-branch formula for `dahlTraversing` on the closed half-line `(-∞, ξ]`. -/
theorem dahlTraversing_of_le (ρ Fc : ℝ) {τ σ ξ : ℝ} (h : τ ≤ ξ) :
    dahlTraversing ρ Fc τ σ ξ = -Fc + (σ + Fc) * Real.exp ((ρ / Fc) * (τ - ξ)) := by
  rcases h.eq_or_lt with rfl | hlt; · simp
  rw [dahlTraversing_def, ite_eq_left hlt]

/-- For `0 < ρ`, `0 < Fc`, and `-Fc < σ < Fc`, `dahlTraversing ρ Fc τ σ ξ` lies strictly in
`(-Fc, Fc)` for all `τ, ξ : ℝ`. -/
theorem dahlTraversing_mem_Ioo {ρ Fc σ : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc)
    (hσ_gt : -Fc < σ) (hσ_lt : σ < Fc) (τ ξ : ℝ) :
    -Fc < dahlTraversing ρ Fc τ σ ξ ∧ dahlTraversing ρ Fc τ σ ξ < Fc := by
  rcases lt_or_ge τ ξ with hlt | hge
  · rw [dahlTraversing_of_le ρ Fc hlt.le]
    have hc_pos : 0 < Real.exp ((ρ / Fc) * (τ - ξ)) := Real.exp_pos _
    have hc_le : Real.exp ((ρ / Fc) * (τ - ξ)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hρ.le hFc.le) (sub_nonpos.mpr hlt.le))
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [dahlTraversing_of_ge ρ Fc hge]
    have hc_pos : 0 < Real.exp ((ρ / Fc) * (ξ - τ)) := Real.exp_pos _
    have hc_le : Real.exp ((ρ / Fc) * (ξ - τ)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hρ.le hFc.le) (sub_nonpos.mpr hge))
    exact ⟨by nlinarith, by nlinarith⟩

private lemma traversingBranch_eq_of_global_hasDerivAt {f : ℝ × ℝ → ℝ} {x : ℝ → ℝ} {τ σ ξ : ℝ}
    (hf : ContDiff ℝ 1 f) (hx_cont : Continuous x) (hx_ξ : x ξ = σ)
    (hx_d : ∀ s, HasDerivAt x (f (x s, s)) s) :
    traversingBranch f τ σ ξ = x τ := by
  have hx_br : IsTraversingBranchOn f σ ξ (uIcc ξ τ) x := by
    rw [isTraversingBranchOn_iff]
    refine ⟨hx_cont.continuousOn, fun r _ ↦ ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hx_d s)
      ((hf.continuous.comp (hx_cont.prodMk continuous_id)).intervalIntegrable ξ r)
    linarith
  exact traversingBranch_eq_of_isTraversingBranchOn isOpen_univ hf.contDiffOn hx_br
    (fun _ _ ↦ trivial) τ right_mem_uIcc

/-- Exact identification of the Duhem `traversingFunction` of the `r = 1` Dahl model with the
closed-form curve `dahlTraversing` whenever `0 < Fc`. -/
theorem traversingFunction_dahl_eq {ρ Fc : ℝ} (hFc : 0 < Fc) (τ σ ξ : ℝ) :
    traversingFunction (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) τ σ ξ = dahlTraversing ρ Fc τ σ ξ := by
  rcases lt_or_ge τ ξ with hlt | hge
  · rw [traversingFunction_of_lt _ _ hlt, dahlTraversing_of_le ρ Fc hlt.le]
    refine traversingBranch_eq_of_global_hasDerivAt
      (x := fun s ↦ -Fc + (σ + Fc) * Real.exp ((ρ / Fc) * (s - ξ)))
      (contDiff_dahlF2 le_rfl) (by fun_prop) (by simp) fun s ↦ ?_
    refine (((((hasDerivAt_id s).sub_const ξ).const_mul (ρ / Fc)).exp.const_mul
      (σ + Fc)).const_add (-Fc)).congr_deriv ?_
    dsimp only [id]; rw [dahlF2_one]
    set E : ℝ := Real.exp ((ρ / Fc) * (s - ξ)); field_simp [hFc.ne']; ring
  · rw [traversingFunction_of_ge _ _ hge, dahlTraversing_of_ge ρ Fc hge]
    refine traversingBranch_eq_of_global_hasDerivAt
      (x := fun s ↦ Fc + (σ - Fc) * Real.exp ((ρ / Fc) * (ξ - s)))
      (contDiff_dahlF1 le_rfl) (by fun_prop) (by simp) fun s ↦ ?_
    refine ((((((hasDerivAt_const s ξ).sub (hasDerivAt_id s)).congr_deriv (zero_sub 1)).const_mul
      (ρ / Fc)).exp.const_mul (σ - Fc)).const_add Fc).congr_deriv ?_
    dsimp only [id, Pi.sub_apply]; rw [dahlF1_one]
    set E : ℝ := Real.exp ((ρ / Fc) * (ξ - s)); field_simp [hFc.ne']; ring

end Traversing

/-! ### Section 4: Explicit intersecting function and $C^1$ regularity -/

section Intersecting

/-- Closed-form intersecting function `Λ(y, u)` for the `r = 1` Dahl model with `fAn = 0`. -/
noncomputable def dahlIntersecting (ρ Fc : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ p.1 then p.2 + (Fc / ρ) * Real.log (Fc / (p.1 + Fc))
  else p.2 - (Fc / ρ) * Real.log (-Fc / (p.1 - Fc))

theorem dahlIntersecting_def (ρ Fc : ℝ) (p : ℝ × ℝ) :
    dahlIntersecting ρ Fc p =
      if 0 ≤ p.1 then p.2 + (Fc / ρ) * Real.log (Fc / (p.1 + Fc))
      else p.2 - (Fc / ρ) * Real.log (-Fc / (p.1 - Fc)) := rfl

/-- Formula for `dahlIntersecting` when `0 ≤ p.1`. -/
theorem dahlIntersecting_of_nonneg (ρ Fc : ℝ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    dahlIntersecting ρ Fc p = p.2 + (Fc / ρ) * Real.log (Fc / (p.1 + Fc)) := by
  rw [dahlIntersecting_def, ite_eq_left hp]

/-- Formula for `dahlIntersecting` when `p.1 < 0`. -/
theorem dahlIntersecting_of_neg (ρ Fc : ℝ) {p : ℝ × ℝ} (hp : p.1 < 0) :
    dahlIntersecting ρ Fc p = p.2 - (Fc / ρ) * Real.log (-Fc / (p.1 - Fc)) := by
  rw [dahlIntersecting_def, ite_eq_right (not_le.mpr hp)]

@[simp, grind =]
theorem dahlIntersecting_zero {ρ Fc ξ : ℝ} (hFc : 0 < Fc) :
    dahlIntersecting ρ Fc (0, ξ) = ξ := by
  rw [dahlIntersecting_of_nonneg ρ Fc le_rfl, zero_add, div_self hFc.ne', Real.log_one, mul_zero,
    add_zero]

/-- `dahlIntersecting ρ Fc` is an intersecting function on `dahlDomain Fc` for the `r = 1` Dahl
model when `0 < ρ` and `0 < Fc`. -/
theorem isIntersectingFunctionOn_dahlIntersecting {ρ Fc : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc) :
    IsIntersectingFunctionOn (dahlDomain Fc) (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (fun _ ↦ 0)
      (dahlIntersecting ρ Fc) := by
  have hle_nn : ∀ p : ℝ × ℝ, 0 ≤ p.1 → dahlIntersecting ρ Fc p ≤ p.2 := fun p hp ↦ by
    rw [dahlIntersecting_of_nonneg ρ Fc hp]
    have hlog : Real.log (Fc / (p.1 + Fc)) ≤ 0 :=
      Real.log_nonpos (div_nonneg hFc.le (by linarith))
        ((div_le_one (by linarith)).mpr (by linarith))
    linarith [mul_nonpos_of_nonneg_of_nonpos (div_nonneg hFc.le hρ.le) hlog]
  have hgt_neg : ∀ p : ℝ × ℝ, p.1 < 0 → p.2 < dahlIntersecting ρ Fc p := fun p hp ↦ by
    rw [dahlIntersecting_of_neg ρ Fc hp]
    have hq_pos : 0 < -Fc / (p.1 - Fc) := div_pos_of_neg_of_neg (neg_neg_of_pos hFc) (by linarith)
    have hq_lt : -Fc / (p.1 - Fc) < 1 := by
      rw [show -Fc / (p.1 - Fc) = Fc / (Fc - p.1) by rw [← neg_div_neg_eq]; ring_nf]
      exact (div_lt_one (by linarith)).mpr (by linarith)
    linarith [mul_neg_of_pos_of_neg (div_pos hFc hρ) (Real.log_neg hq_pos hq_lt)]
  rw [isIntersectingFunctionOn_iff]
  refine ⟨fun p _ ↦ ?_, fun p _ ↦ ⟨hle_nn p, hgt_neg p⟩⟩
  rcases le_or_gt 0 p.1 with hp | hp
  · rw [traversingFunction_dahl_eq hFc, dahlTraversing_of_le ρ Fc (hle_nn p hp),
      dahlIntersecting_of_nonneg ρ Fc hp]
    rw [show (ρ / Fc) * (p.2 + (Fc / ρ) * Real.log (Fc / (p.1 + Fc)) - p.2) =
      Real.log (Fc / (p.1 + Fc)) by field_simp [hρ.ne', hFc.ne']; ring,
      Real.exp_log (div_pos hFc (by linarith))]
    field_simp [(by linarith : p.1 + Fc ≠ 0)]; ring
  · rw [traversingFunction_dahl_eq hFc, dahlTraversing_of_ge ρ Fc (hgt_neg p hp).le,
      dahlIntersecting_of_neg ρ Fc hp]
    rw [show (ρ / Fc) * (p.2 - (p.2 - (Fc / ρ) * Real.log (-Fc / (p.1 - Fc)))) =
      Real.log (-Fc / (p.1 - Fc)) by field_simp [hρ.ne', hFc.ne']; ring,
      Real.exp_log (div_pos_of_neg_of_neg (neg_neg_of_pos hFc) (by linarith))]
    field_simp [(by linarith : p.1 - Fc ≠ 0)]; ring

private lemma dahl_f2_gt_half_rho {ρ Fc σ ξ : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc) (hσ : 0 < σ) :
    deriv (fun _ : ℝ ↦ (0 : ℝ)) ξ + ρ / 2 < dahlF2 ρ Fc 1 (σ, ξ) := by
  rw [deriv_const, zero_add, dahlF2_one]; linarith [mul_pos hρ (div_pos hσ hFc)]

private lemma dahl_f1_gt_half_rho {ρ Fc σ ξ : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc) (hσ : σ < 0) :
    deriv (fun _ : ℝ ↦ (0 : ℝ)) ξ + ρ / 2 < dahlF1 ρ Fc 1 (σ, ξ) := by
  rw [deriv_const, zero_add, dahlF1_one]
  linarith [mul_neg_of_pos_of_neg hρ (div_neg_of_neg_of_pos hσ hFc)]

/-- Verification of the general `C¹` intersecting-function existence theorem on `dahlDomain Fc`
for the `r = 1` Dahl model with slope separation margin `ε = ρ / 2 > 0`. -/
theorem exists_isIntersectingFunctionOn_c1_dahl {ρ Fc : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc) :
    ∃ Λ : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 Λ (dahlDomain Fc) ∧
      IsIntersectingFunctionOn (dahlDomain Fc) (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (fun _ ↦ 0) Λ ∧
      ∀ u, IsC1OnNonneg u → ∀ y₀, (y₀, u 0) ∈ dahlDomain Fc →
        IsC1OnNonneg (fun t ↦ Λ (duhemOperator (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) u y₀ t, u t)) :=
  exists_isIntersectingFunctionOn_c1 (isOpen_dahlDomain Fc) (contDiff_dahlF1 le_rfl).contDiffOn
    (contDiff_dahlF2 le_rfl).contDiffOn (hasDuhemOperatorOn_dahlDomain hρ hFc)
    (isAnhysteresisFunctionOn_dahlDomain hρ hFc) contDiff_const (half_pos hρ)
    (fun _ _ _ hgt ↦ dahl_f2_gt_half_rho hρ hFc hgt)
    (fun _ _ _ hlt ↦ dahl_f1_gt_half_rho hρ hFc hlt)

/-- `C¹` regularity of `dahlIntersecting ρ Fc` on `dahlDomain Fc` for `0 < ρ` and `0 < Fc`. -/
theorem contDiffOn_dahlIntersecting {ρ Fc : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc) :
    ContDiffOn ℝ 1 (dahlIntersecting ρ Fc) (dahlDomain Fc) := by
  obtain ⟨Λ, hΛ_cd, hΛ_inter, -⟩ := exists_isIntersectingFunctionOn_c1_dahl hρ hFc
  refine hΛ_cd.congr fun p hp ↦ ?_
  have huniq := existsUnique_intersectingPointOn_of_c1_conditions (isOpen_dahlDomain Fc)
    (contDiff_dahlF1 le_rfl).contDiffOn (contDiff_dahlF2 le_rfl).contDiffOn
    (hasDuhemOperatorOn_dahlDomain hρ hFc)
    (fun _ ↦ mem_dahlDomain_iff.mpr ⟨neg_lt_zero.mpr hFc, hFc⟩) contDiff_const (half_pos hρ)
    (fun _ _ _ hgt ↦ dahl_f2_gt_half_rho hρ hFc hgt)
    (fun _ _ _ hlt ↦ dahl_f1_gt_half_rho hρ hFc hlt) hp
  exact huniq.unique
    (((isIntersectingFunctionOn_iff _ _ _ _ _).mp
      (isIntersectingFunctionOn_dahlIntersecting hρ hFc)).1 p hp)
    (((isIntersectingFunctionOn_iff _ _ _ _ _).mp hΛ_inter).1 p hp)

end Intersecting

/-! ### Section 5: Explicit clockwise storage function and clockwise dissipativity -/

section Storage

/-- Closed-form clockwise storage function `H_↻(y, u)` for the `r = 1` Dahl model. -/
noncomputable def dahlStorage (ρ Fc : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ p.1 then (Fc ^ 2 / ρ) * Real.log (Fc / (p.1 + Fc)) + (Fc / ρ) * p.1
  else (Fc ^ 2 / ρ) * Real.log (-Fc / (p.1 - Fc)) - (Fc / ρ) * p.1

theorem dahlStorage_def (ρ Fc : ℝ) (p : ℝ × ℝ) :
    dahlStorage ρ Fc p =
      if 0 ≤ p.1 then (Fc ^ 2 / ρ) * Real.log (Fc / (p.1 + Fc)) + (Fc / ρ) * p.1
      else (Fc ^ 2 / ρ) * Real.log (-Fc / (p.1 - Fc)) - (Fc / ρ) * p.1 := rfl

/-- Formula for `dahlStorage` when `0 ≤ p.1`. -/
theorem dahlStorage_of_nonneg (ρ Fc : ℝ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    dahlStorage ρ Fc p = (Fc ^ 2 / ρ) * Real.log (Fc / (p.1 + Fc)) + (Fc / ρ) * p.1 := by
  rw [dahlStorage_def, ite_eq_left hp]

/-- Formula for `dahlStorage` when `p.1 < 0`. -/
theorem dahlStorage_of_neg (ρ Fc : ℝ) {p : ℝ × ℝ} (hp : p.1 < 0) :
    dahlStorage ρ Fc p = (Fc ^ 2 / ρ) * Real.log (-Fc / (p.1 - Fc)) - (Fc / ρ) * p.1 := by
  rw [dahlStorage_def, ite_eq_right (not_le.mpr hp)]

@[simp, grind =]
theorem dahlStorage_zero {ρ Fc ξ : ℝ} (hFc : 0 < Fc) :
    dahlStorage ρ Fc (0, ξ) = 0 := by
  rw [dahlStorage_of_nonneg ρ Fc le_rfl, zero_add, div_self hFc.ne', Real.log_one, mul_zero,
    mul_zero, add_zero]

/-- Single-branch representation of `dahlStorage` in terms of `|p.1|`. -/
theorem dahlStorage_eq_abs (ρ Fc : ℝ) (p : ℝ × ℝ) :
    dahlStorage ρ Fc p = (Fc ^ 2 / ρ) * Real.log (Fc / (Fc + |p.1|)) + (Fc / ρ) * |p.1| := by
  rcases le_or_gt 0 p.1 with h | h
  · rw [dahlStorage_of_nonneg ρ Fc h, abs_of_nonneg h, add_comm Fc p.1]
  · rw [dahlStorage_of_neg ρ Fc h, abs_of_neg h,
      show -Fc / (p.1 - Fc) = Fc / (Fc + -p.1) by rw [← neg_div_neg_eq]; ring_nf]
    ring

/-- Intermediate representation of `clockwiseStorage` for the `r = 1` Dahl model in terms of
`uStar = dahlIntersecting ρ Fc p` for `0 < ρ`, `0 < Fc`, and `p ∈ dahlDomain Fc`. -/
theorem clockwiseStorage_dahl_eq_intermediate {ρ Fc : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc)
    {p : ℝ × ℝ} (hp : p ∈ dahlDomain Fc) :
    let uStar := dahlIntersecting ρ Fc p
    clockwiseStorage (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (fun _ ↦ 0) (dahlIntersecting ρ Fc) p =
      if 0 ≤ p.1 then
        -Fc * (p.2 - uStar) + (Fc / ρ) * (p.1 + Fc) * (1 - Real.exp ((ρ / Fc) * (uStar - p.2)))
      else
        Fc * (p.2 - uStar) + (Fc / ρ) * (p.1 - Fc) * (Real.exp ((ρ / Fc) * (p.2 - uStar)) - 1) := by
  dsimp only
  set uStar : ℝ := dahlIntersecting ρ Fc p
  have hinter := ((isIntersectingFunctionOn_iff _ _ _ _ _).mp
    (isIntersectingFunctionOn_dahlIntersecting hρ hFc)).2 p hp
  rw [clockwiseStorage_def, intervalIntegral.integral_zero, zero_sub]
  rcases le_or_gt 0 p.1 with h | h
  · rw [ite_eq_left h]
    have hu_le : uStar ≤ p.2 := hinter.1 h
    have hcongr : ∫ τ in p.2..uStar, traversingFunction (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) τ p.1 p.2 =
        ∫ τ in p.2..uStar, (-Fc + (p.1 + Fc) * Real.exp ((ρ / Fc) * (τ - p.2))) :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [traversingFunction_dahl_eq hFc, dahlTraversing_of_le ρ Fc (uIcc_of_ge hu_le ▸ hτ).2]
    let A₂ : ℝ → ℝ := fun τ ↦ -Fc * τ + (Fc / ρ) * (p.1 + Fc) * Real.exp ((ρ / Fc) * (τ - p.2))
    have hA₂_d : ∀ τ, HasDerivAt A₂ (-Fc + (p.1 + Fc) * Real.exp ((ρ / Fc) * (τ - p.2))) τ :=
      fun τ ↦ (((hasDerivAt_id τ).const_mul (-Fc)).add
        ((((hasDerivAt_id τ).sub_const p.2).const_mul (ρ / Fc)).exp.const_mul
          ((Fc / ρ) * (p.1 + Fc)))).congr_deriv (by
            dsimp only [id]; set E : ℝ := Real.exp ((ρ / Fc) * (τ - p.2))
            field_simp [hρ.ne', hFc.ne'])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hA₂_d τ)
      ((by fun_prop : Continuous fun τ ↦
        -Fc + (p.1 + Fc) * Real.exp ((ρ / Fc) * (τ - p.2))).intervalIntegrable p.2 uStar)
    rw [hcongr, hftc]; dsimp only [A₂]; rw [sub_self, mul_zero, Real.exp_zero]; ring
  · rw [ite_eq_right (not_le.mpr h)]
    have hu_gt : p.2 < uStar := hinter.2 h
    have hcongr : ∫ τ in p.2..uStar, traversingFunction (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) τ p.1 p.2 =
        ∫ τ in p.2..uStar, (Fc + (p.1 - Fc) * Real.exp ((ρ / Fc) * (p.2 - τ))) :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [traversingFunction_dahl_eq hFc, dahlTraversing_of_ge ρ Fc (uIcc_of_le hu_gt.le ▸ hτ).1]
    let A₁ : ℝ → ℝ := fun τ ↦ Fc * τ - (Fc / ρ) * (p.1 - Fc) * Real.exp ((ρ / Fc) * (p.2 - τ))
    have hA₁_d : ∀ τ, HasDerivAt A₁ (Fc + (p.1 - Fc) * Real.exp ((ρ / Fc) * (p.2 - τ))) τ :=
      fun τ ↦ (((hasDerivAt_id τ).const_mul Fc).sub
        (((((hasDerivAt_const τ p.2).sub (hasDerivAt_id τ)).congr_deriv (zero_sub 1)).const_mul
          (ρ / Fc)).exp.const_mul ((Fc / ρ) * (p.1 - Fc)))).congr_deriv (by
            dsimp only [id, Pi.sub_apply]; set E : ℝ := Real.exp ((ρ / Fc) * (p.2 - τ))
            field_simp [hρ.ne', hFc.ne']; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hA₁_d τ)
      ((by fun_prop : Continuous fun τ ↦
        Fc + (p.1 - Fc) * Real.exp ((ρ / Fc) * (p.2 - τ))).intervalIntegrable p.2 uStar)
    rw [hcongr, hftc]; dsimp only [A₁]; rw [sub_self, mul_zero, Real.exp_zero]; ring

/-- Exact equality between `clockwiseStorage` for the `r = 1` Dahl model and the closed-form
storage function `dahlStorage ρ Fc` for `0 < ρ`, `0 < Fc`, and `p ∈ dahlDomain Fc`. -/
theorem clockwiseStorage_dahl_eq {ρ Fc : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc)
    {p : ℝ × ℝ} (hp : p ∈ dahlDomain Fc) :
    clockwiseStorage (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (fun _ ↦ 0) (dahlIntersecting ρ Fc) p =
      dahlStorage ρ Fc p := by
  rw [clockwiseStorage_dahl_eq_intermediate hρ hFc hp]
  rcases le_or_gt 0 p.1 with h | h
  · rw [ite_eq_left h, dahlIntersecting_of_nonneg ρ Fc h, dahlStorage_of_nonneg ρ Fc h]
    rw [show (ρ / Fc) * (p.2 + (Fc / ρ) * Real.log (Fc / (p.1 + Fc)) - p.2) =
      Real.log (Fc / (p.1 + Fc)) by field_simp [hρ.ne', hFc.ne']; ring,
      Real.exp_log (div_pos hFc (by linarith))]
    field_simp [hρ.ne', (by linarith : p.1 + Fc ≠ 0)]; ring
  · rw [ite_eq_right (not_le.mpr h), dahlIntersecting_of_neg ρ Fc h, dahlStorage_of_neg ρ Fc h]
    rw [show (ρ / Fc) * (p.2 - (p.2 - (Fc / ρ) * Real.log (-Fc / (p.1 - Fc)))) =
      Real.log (-Fc / (p.1 - Fc)) by field_simp [hρ.ne', hFc.ne']; ring,
      Real.exp_log (div_pos_of_neg_of_neg (neg_neg_of_pos hFc) (by linarith))]
    field_simp [hρ.ne', (by linarith : p.1 - Fc ≠ 0)]; ring

private lemma dahlStorage_eq_scaled {ρ Fc : ℝ} (hFc : 0 < Fc) (p : ℝ × ℝ) :
    dahlStorage ρ Fc p = (Fc ^ 2 / ρ) * (|p.1| / Fc - Real.log (1 + |p.1| / Fc)) := by
  rw [dahlStorage_eq_abs, show 1 + |p.1| / Fc = (Fc + |p.1|) / Fc by field_simp [hFc.ne'],
    show Fc / (Fc + |p.1|) = ((Fc + |p.1|) / Fc)⁻¹ by rw [inv_div], Real.log_inv]
  field_simp [hFc.ne']; ring

private lemma dahlStorage_nonneg_of_pos {ρ Fc : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc) (p : ℝ × ℝ) :
    0 ≤ dahlStorage ρ Fc p := by
  rw [dahlStorage_eq_scaled hFc]
  set r : ℝ := |p.1| / Fc
  have hr_nn : 0 ≤ r := div_nonneg (abs_nonneg _) hFc.le
  have hlog : Real.log (1 + r) ≤ r := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + r)
  exact mul_nonneg (div_nonneg (sq_nonneg Fc) hρ.le) (sub_nonneg.mpr hlog)

/-- Nonnegativity of `dahlStorage ρ Fc p` for `0 < ρ` and `p ∈ dahlDomain Fc`. -/
theorem dahlStorage_nonneg {ρ Fc : ℝ} (hρ : 0 < ρ) {p : ℝ × ℝ} (hp : p ∈ dahlDomain Fc) :
    0 ≤ dahlStorage ρ Fc p :=
  dahlStorage_nonneg_of_pos hρ (pos_of_mem_dahlDomain hp) p

/-- For `0 < ρ` and `p ∈ dahlDomain Fc`, `dahlStorage ρ Fc p = 0` if and only if `p.1 = 0`. -/
theorem dahlStorage_eq_zero_iff {ρ Fc : ℝ} (hρ : 0 < ρ) {p : ℝ × ℝ} (hp : p ∈ dahlDomain Fc) :
    dahlStorage ρ Fc p = 0 ↔ p.1 = 0 := by
  have hFc : 0 < Fc := pos_of_mem_dahlDomain hp
  refine ⟨fun h0 ↦ ?_, fun hp1 ↦ by
    rw [show p = (0, p.2) from Prod.ext hp1 rfl, dahlStorage_zero hFc]⟩
  by_contra hne; rw [dahlStorage_eq_scaled hFc] at h0
  set r : ℝ := |p.1| / Fc
  have hr_pos : 0 < r := div_pos (abs_pos.mpr hne) hFc
  have hlog_lt : Real.log (1 + r) < r := by
    simpa only [add_sub_cancel_left] using
      Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + r) (by linarith)
  linarith [mul_pos (div_pos (sq_pos_of_pos hFc) hρ) (sub_pos.mpr hlog_lt)]

private lemma sub_log_one_add_le_sq {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ r - Real.log (1 + r) ∧ r - Real.log (1 + r) ≤ r ^ 2 := by
  have h1r_pos : 0 < 1 + r := by linarith
  have hlow : Real.log (1 + r) ≤ r := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos h1r_pos
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1r_pos)
  rw [Real.log_inv] at hinv
  have hup2 : r + (1 + r)⁻¹ - 1 ≤ r ^ 2 := by
    rw [show r + (1 + r)⁻¹ - 1 = r ^ 2 / (1 + r) by field_simp [h1r_pos.ne']; ring,
      div_le_iff₀ h1r_pos]
    nlinarith [sq_nonneg r]
  exact ⟨sub_nonneg.mpr hlow, (by linarith : r - Real.log (1 + r) ≤ r + (1 + r)⁻¹ - 1).trans hup2⟩

private lemma hasDerivAt_dahlStorageAux {Fc : ℝ} (hFc : 0 < Fc) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Fc * Real.log (Fc / (Fc + |s|)) + |s|) (x / (Fc + |x|)) x := by
  let ψ : ℝ → ℝ := fun s ↦ Fc * Real.log (Fc / (Fc + |s|)) + |s|
  change HasDerivAt ψ (x / (Fc + |x|)) x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hden : 0 < Fc - x := by linarith
    have hev : ψ =ᶠ[𝓝 x] fun s ↦ Fc * (Real.log Fc - Real.log (Fc - s)) - s := by
      filter_upwards [Iio_mem_nhds hx] with s (hs : s < 0)
      dsimp only [ψ]
      rw [abs_of_neg hs, Real.log_div hFc.ne' (by linarith), sub_eq_add_neg (Fc : ℝ) s]; ring
    have hd_log : HasDerivAt (fun s ↦ Real.log (Fc - s)) ((-1) / (Fc - x)) x :=
      (((hasDerivAt_const x Fc).sub (hasDerivAt_id x)).congr_deriv (zero_sub 1)).log hden.ne'
    refine ((((hasDerivAt_const x (Real.log Fc)).sub hd_log).const_mul Fc).sub
      (hasDerivAt_id x) |>.congr_deriv ?_).congr_of_eventuallyEq hev
    rw [abs_of_neg hx, ← sub_eq_add_neg]; field_simp [hden.ne']; ring
  · rw [zero_div, hasDerivAt_iff_tendsto_slope_zero]
    have hψ0 : ψ 0 = 0 := by simp [ψ, div_self hFc.ne']
    have hψ_eq : ∀ t : ℝ, ψ t = Fc * (|t| / Fc - Real.log (1 + |t| / Fc)) := fun t ↦ by
      dsimp only [ψ]
      rw [show 1 + |t| / Fc = (Fc + |t|) / Fc by field_simp [hFc.ne'],
        show Fc / (Fc + |t|) = ((Fc + |t|) / Fc)⁻¹ by rw [inv_div], Real.log_inv]
      field_simp [hFc.ne']; ring
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t| / Fc) (fun t ↦ ?_) ?_
    · rw [zero_add, hψ0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      rcases eq_or_ne t 0 with rfl | ht; · simp
      have hbd := sub_log_one_add_le_sq (div_nonneg (abs_nonneg t) hFc.le)
      rw [hψ_eq t, abs_of_nonneg (mul_nonneg hFc.le hbd.1)]
      calc |t|⁻¹ * (Fc * (|t| / Fc - Real.log (1 + |t| / Fc)))
          ≤ |t|⁻¹ * (Fc * (|t| / Fc) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd.2 hFc.le) (by positivity)
        _ = |t| / Fc := by field_simp [(abs_pos.mpr ht).ne', hFc.ne']
    · simpa only [abs_zero, zero_div] using
        ((continuous_abs.div_const Fc).tendsto 0).mono_left nhdsWithin_le_nhds
  · have hden : 0 < Fc + x := by linarith
    have hev : ψ =ᶠ[𝓝 x] fun s ↦ Fc * (Real.log Fc - Real.log (Fc + s)) + s := by
      filter_upwards [Ioi_mem_nhds hx] with s (hs : 0 < s)
      dsimp only [ψ]; rw [abs_of_pos hs, Real.log_div hFc.ne' (by linarith)]
    have hd_log : HasDerivAt (fun s ↦ Real.log (Fc + s)) (1 / (Fc + x)) x :=
      ((hasDerivAt_id x).const_add Fc).log hden.ne'
    refine ((((hasDerivAt_const x (Real.log Fc)).sub hd_log).const_mul Fc).add
      (hasDerivAt_id x) |>.congr_deriv ?_).congr_of_eventuallyEq hev
    rw [abs_of_pos hx]; field_simp [hden.ne']; ring

private lemma hasFDerivAt_dahlStorage_of_pos {ρ Fc : ℝ} (hFc : 0 < Fc) (p : ℝ × ℝ) :
    HasFDerivAt (dahlStorage ρ Fc)
      (((Fc / ρ) * (p.1 / (Fc + |p.1|))) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
  let g : ℝ → ℝ := fun s ↦ (Fc / ρ) * (Fc * Real.log (Fc / (Fc + |s|)) + |s|)
  have hg_eq : dahlStorage ρ Fc = g ∘ Prod.fst :=
    funext fun q ↦ by dsimp only [Function.comp_apply, g]; rw [dahlStorage_eq_abs]; ring
  have hcomp := ((hasDerivAt_dahlStorageAux hFc p.1).const_mul (Fc / ρ)).comp_hasFDerivAt p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  rwa [← hg_eq] at hcomp

/-- Explicit Fréchet derivative of `dahlStorage ρ Fc` at any point `p ∈ dahlDomain Fc`. -/
theorem hasFDerivAt_dahlStorage {ρ Fc : ℝ} {p : ℝ × ℝ} (hp : p ∈ dahlDomain Fc) :
    HasFDerivAt (dahlStorage ρ Fc)
      (((Fc / ρ) * (p.1 / (Fc + |p.1|))) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
  hasFDerivAt_dahlStorage_of_pos (pos_of_mem_dahlDomain hp) p

/-- Global `C¹` smoothness of `dahlStorage ρ Fc` on `ℝ²` for `0 < Fc`. -/
theorem contDiff_dahlStorage {ρ Fc : ℝ} (hFc : 0 < Fc) :
    ContDiff ℝ 1 (dahlStorage ρ Fc) := by
  rw [contDiff_iff_contDiffAt]; intro p
  refine contDiffAt_one_iff.mpr
    ⟨fun q ↦ ((Fc / ρ) * (q.1 / (Fc + |q.1|))) • ContinuousLinearMap.fst ℝ ℝ ℝ,
      Set.univ, Filter.univ_mem, Continuous.continuousOn ?_,
      fun q _ ↦ hasFDerivAt_dahlStorage_of_pos hFc q⟩
  exact (continuous_const.mul (continuous_fst.div (continuous_const.add continuous_fst.abs)
    fun q ↦ (add_pos_of_pos_of_nonneg hFc (abs_nonneg q.1)).ne')).smul continuous_const

/-- `C¹` smoothness of `dahlStorage ρ Fc` on `dahlDomain Fc`. -/
theorem contDiffOn_dahlStorage (ρ Fc : ℝ) :
    ContDiffOn ℝ 1 (dahlStorage ρ Fc) (dahlDomain Fc) := fun _ hp ↦
  ((contDiff_dahlStorage (pos_of_mem_dahlDomain hp)).contDiffAt).contDiffWithinAt

private lemma dahl_supply_diff_nonpos {Fc : ℝ} (hFc : 0 < Fc) (σ ξ v : ℝ) :
    (Fc / 1) * (σ / (Fc + |σ|)) * duhemSlope (dahlF1 1 Fc 1) (dahlF2 1 Fc 1) σ ξ v ≤ σ * v := by
  rw [duhemSlope_def, dahlF1_one, dahlF2_one, div_one, one_mul, one_mul]; dsimp only
  have hv_eq : σ * (max 0 v + min 0 v) = σ * v := by rw [max_zero_add_min_zero]
  rcases le_or_gt 0 σ with hσ | hσ
  · have hden : 0 < Fc + σ := by linarith
    rw [abs_of_nonneg hσ]
    have hid : Fc * (σ / (Fc + σ)) * ((1 - σ / Fc) * max 0 v + (1 + σ / Fc) * min 0 v) -
        σ * (max 0 v + min 0 v) = -(2 * σ ^ 2 / (Fc + σ)) * max 0 v := by
      field_simp [hFc.ne', hden.ne']; ring
    linarith [mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg (by positivity : 0 ≤ 2 * σ ^ 2) hden.le)) (le_max_left 0 v)]
  · have hden : 0 < Fc - σ := by linarith
    rw [abs_of_neg hσ, ← sub_eq_add_neg]
    have hid : Fc * (σ / (Fc - σ)) * ((1 - σ / Fc) * max 0 v + (1 + σ / Fc) * min 0 v) -
        σ * (max 0 v + min 0 v) = (2 * σ ^ 2 / (Fc - σ)) * min 0 v := by
      field_simp [hFc.ne', hden.ne']; ring
    linarith [mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (by positivity : 0 ≤ 2 * σ ^ 2) hden.le) (min_le_left 0 v)]

/-- Almost-everywhere differential clockwise dissipation inequality `(d / dt) H_↻(y(t), u(t)) ≤
y(t) u'(t)` along any Carathéodory solution of the `r = 1` Dahl model (`0 < ρ`, `0 < Fc`). -/
theorem ae_deriv_dahlStorage_le_of_isDuhemSolution {ρ Fc y₀ : ℝ} {u y : ℝ → ℝ}
    (hρ : 0 < ρ) (hFc : 0 < Fc)
    (hy : IsDuhemSolution (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) u y₀ y) :
    ∀ᵐ t ∂volume.restrict (Set.Ici 0),
      deriv (fun s ↦ dahlStorage ρ Fc (y s, u s)) t ≤ y t * deriv u t := by
  let g : ℝ → ℝ := fun s ↦ (Fc / ρ) * (Fc * Real.log (Fc / (Fc + |s|)) + |s|)
  have hg_eq : (fun s ↦ dahlStorage ρ Fc (y s, u s)) = g ∘ y :=
    funext fun s ↦ by dsimp only [Function.comp_apply, g]; rw [dahlStorage_eq_abs]; ring
  filter_upwards [hy.ae_hasDerivAt] with t hdy
  rw [hg_eq, (((hasDerivAt_dahlStorageAux hFc (y t)).const_mul (Fc / ρ)).comp t hdy).deriv]
  have hscale : (Fc / ρ) * (y t / (Fc + |y t|)) *
      duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (y t) (u t) (deriv u t) =
      (Fc / 1) * (y t / (Fc + |y t|)) *
        duhemSlope (dahlF1 1 Fc 1) (dahlF2 1 Fc 1) (y t) (u t) (deriv u t) := by
    simp only [duhemSlope_def, dahlF1_one, dahlF2_one]; field_simp [hρ.ne']
  rw [hscale]
  exact dahl_supply_diff_nonpos hFc (y t) (u t) (deriv u t)

/-- Integral clockwise dissipation inequality for `dahlStorage ρ Fc` along any Carathéodory
solution of the `r = 1` Dahl model (`0 < ρ`, `0 < Fc`). -/
theorem dahlStorage_sub_le_integral_of_isDuhemSolution {ρ Fc y₀ : ℝ} {u y : ℝ → ℝ}
    (hρ : 0 < ρ) (hFc : 0 < Fc) (hu : IsACOnNonneg u)
    (hy : IsDuhemSolution (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) u y₀ y) {T : ℝ} (hT : 0 ≤ T) :
    dahlStorage ρ Fc (y T, u T) - dahlStorage ρ Fc (y₀, u 0) ≤
      ∫ t in (0 : ℝ)..T, y t * deriv u t := by
  have hg_ac : IsACOnNonneg (fun t ↦ dahlStorage ρ Fc (y t, u t)) :=
    hy.isACOnNonneg.comp_contDiffOn hu isOpen_univ (contDiff_dahlStorage hFc).contDiffOn
      fun _ _ ↦ trivial
  have hs_ii : ∀ S ≥ 0, IntervalIntegrable (fun t ↦ y t * deriv u t) volume 0 S := fun S hS ↦ by
    have hy_Icc : ContinuousOn y (Icc 0 S) :=
      hy.isACOnNonneg.continuousOn.mono (Icc_subset_Ici_self : Icc 0 S ⊆ Ici 0)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_Icc
    have hdu : IntegrableOn (deriv u) (Icc 0 S) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp (hu.intervalIntegrable_deriv le_rfl hS)
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr
      ((hdu.norm.mul_const (max M 0)).mono'
        ((hy_Icc.aestronglyMeasurable measurableSet_Icc).mul hdu.aestronglyMeasurable) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _)
  simpa only [hy.initial] using sub_le_integral_of_isACOnNonneg_ae_deriv_le hg_ac hs_ii
    (ae_deriv_dahlStorage_le_of_isDuhemSolution hρ hFc hy) T hT

/-- Global clockwise (CW) input-output dynamics of the `r = 1` Dahl Duhem operator for `0 < ρ` and
`0 < Fc`. -/
theorem isDuhemClockwise_dahl {ρ Fc : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc) :
    IsDuhemClockwise (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) :=
  isDuhemClockwise_of_storage (dahlStorage_nonneg_of_pos hρ hFc) fun _ hu y₀ _ hT ↦
    dahlStorage_sub_le_integral_of_isDuhemSolution hρ hFc hu
      ((hasGlobalDuhemOperator_dahl hρ hFc le_rfl).isDuhemSolution_duhemOperator hu y₀) hT

/-- Clockwise (CW) input-output dynamics of the `r = 1` Dahl Duhem operator on `dahlDomain Fc` for
`0 < ρ` and `0 < Fc`. -/
theorem isDuhemClockwiseOn_dahlDomain {ρ Fc : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc) :
    IsDuhemClockwiseOn (dahlDomain Fc) (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) :=
  isDuhemClockwiseOn_of_storage (fun _ hp ↦ dahlStorage_nonneg hρ hp)
    (fun _ hu _ h0 ↦ (hasDuhemOperatorOn_dahlDomain hρ hFc).duhemOperator_mem_of_isOpen
      (isOpen_dahlDomain Fc) (contDiff_dahlF1 le_rfl).contDiffOn
      (contDiff_dahlF2 le_rfl).contDiffOn hu h0)
    (fun _ hu y₀ _ _ hT ↦ dahlStorage_sub_le_integral_of_isDuhemSolution hρ hFc hu
      ((hasGlobalDuhemOperator_dahl hρ hFc le_rfl).isDuhemSolution_duhemOperator hu y₀) hT)

end Storage

end Papers.arxiv_1201_2035

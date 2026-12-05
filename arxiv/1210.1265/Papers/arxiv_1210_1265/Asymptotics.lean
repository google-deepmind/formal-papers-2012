module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thorsten Prustel, Martin
   Meier-Schellersheim, "Note on an integral expression for the average lifetime of the bound
   state in 2D", arXiv:1210.1265 (v1), https://arxiv.org/abs/1210.1265. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1210_1265.StieltjesMaster

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Small-`x` Asymptotics, Exact Regularized Off-Rate Integral, and Eq. `(1.1)`

This module formalizes Eq. `(2.7)` and the main theorem Eq. `(1.1)`
of Thorsten Prüstel and Martin Meier-Schellersheim, *"Note on an integral expression for the
average lifetime of the bound state in 2D"*, `arXiv:1210.1265v1`, together with a concrete
physical parameter witness verifying all hypotheses jointly.

## Main declarations

* `Papers.arxiv_1210_1265.tendsto_masterStieltjesLHS_nhdsGT_zero_atTop`,
  `Papers.arxiv_1210_1265.tendsto_masterStieltjesSubstRHS_nhdsGT_zero_atTop`: `x → 0⁺`
  divergence of Eqs. `(2.5)`–`(2.6)`.
* `Papers.arxiv_1210_1265.masterStieltjesBracket`: the normalized Bessel bracket ratio entering
  Eq. `(2.7)` (lines 1–2).
* `Papers.arxiv_1210_1265.tendsto_masterStieltjesBracket_expansion_nhdsGT_zero`:
  Eq. `(2.7)` (lines 1–2) small-`x` expansion
  `(1 - bracket h kd x) / x + (h / kd) * log (√x) → 1 / kd + (h / kd) * (ln 2 - γ)`.
* `Papers.arxiv_1210_1265.tendsto_masterStieltjesLHS_add_log_nhdsGT_zero`: Eq. `(2.7)`,
  `masterStieltjesLHS h kd x + (h^2 / kd^2) * log (√x) → (h^2 / kd^2) * (ln 2 - γ) + h / kd^2`
  as `x → 0⁺`.
* `Papers.arxiv_1210_1265.tendsto_masterStieltjesSubstRHS_add_log_nhdsGT_zero`: finite-part limit
  `masterStieltjesSubstRHS h kd x + (h^2 / kd^2) * log (√x) → regularizedOffRateIntegral h kd` as
  `x → 0⁺`.
* `Papers.arxiv_1210_1265.regularizedOffRateIntegral_eq`: exact evaluation
  `regularizedOffRateIntegral h kd = (h^2 / kd^2) * (ln 2 - γ) + h / kd^2`.
* `offRateInv_eq_mul_regularizedOffRateIntegral`: Eq. `(1.1)`, recovering `offRateInv kappaA
  kappaD D` from
  `regularizedOffRateIntegral (tildeH kappaA D) (tildeKappaD kappaD D a)`.
* `Papers.arxiv_1210_1265.physical_offRate_witness`: concrete positive-parameter witness verifying
  all convergence, divergence, Stieltjes, and exact lifetime identities jointly.

## Source correspondence

* `Integral_Pruestel.tex` (`arXiv:1210.1265v1`):
  * Eq. `(1.1)` (`\label{koff}`, L120–122) & L180:
    `regularizedOffRateIntegral_eq`, `offRateInv_eq_mul_regularizedOffRateIntegral`,
    `physical_offRate_witness`.
  * Eq. `(2.6)` divergence (L172–173):
    `tendsto_masterStieltjesLHS_nhdsGT_zero_atTop`,
    `tendsto_masterStieltjesSubstRHS_nhdsGT_zero_atTop`.
  * Eq. `(2.7)` (L176–179): `masterStieltjesBracket`,
    `tendsto_masterStieltjesBracket_expansion_nhdsGT_zero`,
    `tendsto_masterStieltjesLHS_add_log_nhdsGT_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_1210_1265

open Filter MeasureTheory Set Topology
open scoped Real

/-! ### Eq. (2.6) divergence: `x → 0⁺` blow-up of LHS and substituted RHS -/

private lemma tendsto_div_pos_atTop {l : Filter ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : Tendsto f l atTop) (hg : Tendsto g l (𝓝 c)) :
    Tendsto (fun x ↦ f x / g x) l atTop := by
  have hinv : Tendsto (fun x ↦ (g x)⁻¹) l (𝓝 c⁻¹) := hg.inv₀ hc.ne'
  have hev : ∀ᶠ x in l, c⁻¹ / 2 ≤ (g x)⁻¹ :=
    hinv.eventually (le_mem_nhds (half_lt_self (inv_pos.mpr hc)))
  have hf' : Tendsto (fun x ↦ f x * (c⁻¹ / 2)) l atTop :=
    hf.atTop_mul_const (by positivity : 0 < c⁻¹ / 2)
  refine Filter.tendsto_atTop_mono' l ?_ hf'
  have hpos : ∀ᶠ x in l, 0 ≤ f x := hf.eventually (eventually_ge_atTop 0)
  filter_upwards [hev, hpos] with x hgx hfx
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hgx hfx

/-- Divergence of the left-hand side of Eq. `(2.5)` as `x → 0⁺` for `h̃ > 0` and `κ̃_D > 0`. -/
theorem tendsto_masterStieltjesLHS_nhdsGT_zero_atTop {h kd : ℝ} (hh : 0 < h) (hkd : 0 < kd) :
    Tendsto (masterStieltjesLHS h kd) (𝓝[>] 0) atTop := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ ht ↦ Real.sqrt_pos.mpr ht⟩
  have hK0_top : Tendsto (fun r : ℝ ↦ Real.besselK 0 r) (𝓝[>] 0) atTop := by
    have hadd := PaperLib.Real.tendsto_besselK_zero_add_log_nhdsGT_zero
    have hlog : Tendsto (fun r : ℝ ↦ -Real.log (r / 2)) (𝓝[>] 0) atTop := by
      have hhalf : Tendsto (fun r : ℝ ↦ r / 2) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by simpa using ((continuous_id : Continuous fun r : ℝ ↦ r).div_const 2).tendsto 0
              |>.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun _ hr ↦ half_pos hr⟩
      exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hhalf)
    simpa using (hadd.add_atTop hlog).congr' (Eventually.of_forall fun _ ↦ by ring)
  have hratio_top : Tendsto (fun r : ℝ ↦ Real.besselK 0 r / (r * Real.besselK 1 r))
      (𝓝[>] 0) atTop :=
    tendsto_div_pos_atTop one_pos hK0_top tendsto_mul_besselK_one_nhdsGT_zero
  have hnum_top : Tendsto (fun r : ℝ ↦
      (h / kd) * (1 + h * (Real.besselK 0 r / (r * Real.besselK 1 r)))) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (div_pos hh hkd)
      (tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop hh hratio_top))
  have hr2 : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hden_lim : Tendsto (fun r : ℝ ↦
      r ^ 2 + kd + h * (r ^ 2 * Real.besselK 0 r) / (r * Real.besselK 1 r)) (𝓝[>] 0) (𝓝 kd) := by
    have hm : Tendsto (fun r : ℝ ↦ h * (r ^ 2 * Real.besselK 0 r) / (r * Real.besselK 1 r))
        (𝓝[>] 0) (𝓝 0) := by
      have hr1 : Tendsto (fun r : ℝ ↦ r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
      have h0 := ((hr1.mul tendsto_mul_besselK_zero_nhdsGT_zero).const_mul h).div
        tendsto_mul_besselK_one_nhdsGT_zero one_ne_zero
      simp only [mul_zero, zero_div] at h0
      exact h0.congr' (Eventually.of_forall fun r ↦ by
        change (h * (r * (r * Real.besselK 0 r))) / (r * Real.besselK 1 r) =
          h * (r ^ 2 * Real.besselK 0 r) / (r * Real.besselK 1 r)
        ring)
    have hsum := (hr2.add (tendsto_const_nhds (x := kd))).add hm
    simpa using hsum
  have hdiv_top := (tendsto_div_pos_atTop hkd hnum_top hden_lim).comp hsqrt
  refine hdiv_top.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [masterStieltjesLHS_eq_pos_div hh hkd hx]
  set r : ℝ := Real.sqrt x
  have hs : 0 < r := Real.sqrt_pos.mpr hx
  have hK1 := Real.besselK_pos 1 hs
  have hK0 := Real.besselK_pos 0 hs
  have hx_sq : x = r ^ 2 := (Real.sq_sqrt hx.le).symm
  have hden1 : (x + kd) * Real.besselK 1 r + h * r * Real.besselK 0 r ≠ 0 := by positivity
  have hden2 : r ^ 2 + kd + h * (r ^ 2 * Real.besselK 0 r) / (r * Real.besselK 1 r) ≠ 0 := by
    positivity
  rw [hx_sq] at hden1 ⊢
  field_simp [hs.ne', hkd.ne', hK1.ne', hden1, hden2]

/-- Divergence of the substituted Stieltjes integral Eq. `(2.6)` as `x → 0⁺` for `h̃ > 0`
and `κ̃_D > 0`. -/
theorem tendsto_masterStieltjesSubstRHS_nhdsGT_zero_atTop {h kd : ℝ} (hh : 0 < h) (hkd : 0 < kd) :
    Tendsto (masterStieltjesSubstRHS h kd) (𝓝[>] 0) atTop := by
  refine (tendsto_masterStieltjesLHS_nhdsGT_zero_atTop hh hkd).congr'
    (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  rw [masterStieltjesLHS_eq_RHS hh hkd hx, masterStieltjesRHS_eq_subst h kd x]

/-! ### Eq. (2.7): Small-argument expansion of the master Stieltjes left-hand side -/

/-- Normalized Bessel bracket ratio appearing in Eq. `(2.7)` (`Integral_Pruestel.tex`,
L176–177), satisfying `masterStieltjesLHS h kd x = (h / kd) * (1 - bracket) / x`. -/
def masterStieltjesBracket (h kd x : ℝ) : ℝ :=
  kd * Real.besselK 1 (Real.sqrt x) /
    ((x + kd) * Real.besselK 1 (Real.sqrt x) + h * Real.sqrt x * Real.besselK 0 (Real.sqrt x))

theorem masterStieltjesBracket_def (h kd x : ℝ) :
    masterStieltjesBracket h kd x =
      kd * Real.besselK 1 (Real.sqrt x) /
        ((x + kd) * Real.besselK 1 (Real.sqrt x) +
          h * Real.sqrt x * Real.besselK 0 (Real.sqrt x)) :=
  by rfl

lemma masterStieltjesLHS_eq_mul_sub_bracket (h : ℝ) {kd x : ℝ} (hkd : kd ≠ 0) (hx : x ≠ 0) :
    masterStieltjesLHS h kd x = (h / kd) * (1 - masterStieltjesBracket h kd x) / x := by
  by_cases hden : (x + kd) * Real.besselK 1 (Real.sqrt x) +
      h * Real.sqrt x * Real.besselK 0 (Real.sqrt x) = 0
  · simp [masterStieltjesLHS_apply, masterStieltjesBracket_def, hden]
    ring
  · rw [masterStieltjesLHS_apply, masterStieltjesBracket_def]
    field_simp [hx, hkd, hden]

private lemma tendsto_one_sub_mul_besselK_one_mul_log :
    Tendsto (fun r : ℝ ↦ (1 - r * Real.besselK 1 r) * Real.log r) (𝓝[>] 0) (𝓝 0) := by
  have hrlog : Tendsto (fun r : ℝ ↦ r * Real.log (1 / r)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ r * Real.log r) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one |>.congr'
        (eventually_nhdsWithin_of_forall fun r _ ↦ by rw [Real.rpow_one]; ring)
    have h1n : Tendsto (fun r : ℝ ↦ -(r * Real.log r)) (𝓝[>] 0) (𝓝 0) := by
      simpa using h1.neg
    refine h1n.congr' (eventually_nhdsWithin_of_forall fun r _ ↦ ?_)
    dsimp only
    rw [one_div, Real.log_inv]
    ring
  have hdom : Tendsto (fun r : ℝ ↦
      2 * (r * Real.log (1 / r)) ^ 2 + r ^ 2 * (r * Real.log (1 / r))) (𝓝[>] 0) (𝓝 0) := by
    have hr2 : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using ((hrlog.pow 2).const_mul 2).add (hr2.mul hrlog)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
  have hb := PaperLib.Real.one_sub_mul_besselK_one_bounds hr.1 hr.2
  have hlog_neg : Real.log r ≤ 0 := Real.log_nonpos hr.1.le (by linarith [hr.2])
  have habs_log : |Real.log r| = Real.log (1 / r) := by
    rw [abs_of_nonpos hlog_neg, one_div, Real.log_inv]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1, habs_log]
  calc (1 - r * Real.besselK 1 r) * Real.log (1 / r)
      ≤ (2 * r ^ 2 * Real.log (1 / r) + r ^ 3) * Real.log (1 / r) :=
          mul_le_mul_of_nonneg_right hb.2 (by rw [← habs_log]; exact abs_nonneg _)
    _ = 2 * (r * Real.log (1 / r)) ^ 2 + r ^ 2 * (r * Real.log (1 / r)) := by ring

private lemma tendsto_besselK_zero_div_mul_besselK_one_add_log :
    Tendsto (fun r : ℝ ↦ Real.besselK 0 r / (r * Real.besselK 1 r) + Real.log r)
      (𝓝[>] 0) (𝓝 (Real.log 2 - Real.eulerMascheroniConstant)) := by
  have hadd := PaperLib.Real.tendsto_besselK_zero_add_log_nhdsGT_zero
  have hnum : Tendsto (fun r : ℝ ↦
      (Real.besselK 0 r + Real.log (r / 2)) + Real.log 2 -
        (1 - r * Real.besselK 1 r) * Real.log r)
      (𝓝[>] 0) (𝓝 (Real.log 2 - Real.eulerMascheroniConstant)) := by
    have hlim := ((hadd.add (tendsto_const_nhds (x := Real.log 2))).sub
      tendsto_one_sub_mul_besselK_one_mul_log)
    have hval : -Real.eulerMascheroniConstant + Real.log 2 - 0 =
        Real.log 2 - Real.eulerMascheroniConstant := by ring
    rwa [hval] at hlim
  have hq := hnum.div tendsto_mul_besselK_one_nhdsGT_zero one_ne_zero
  rw [div_one] at hq
  refine hq.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_)
  dsimp only [Pi.div_apply]
  have hK1_pos := Real.besselK_pos 1 hr
  have hlog_div : Real.log (r / 2) = Real.log r - Real.log 2 := Real.log_div hr.ne' two_ne_zero
  rw [hlog_div]
  field_simp [hr.ne', hK1_pos.ne']
  ring

/-- **Eq. (2.7)**: small-`x` asymptotic extraction of the logarithmic divergence from
`masterStieltjesLHS h kd x`, giving
`masterStieltjesLHS h kd x + (h^2 / kd^2) * log (√x) → (h^2 / kd^2) * (ln 2 - γ) + h / kd^2`
as `x → 0⁺`. -/
theorem tendsto_masterStieltjesLHS_add_log_nhdsGT_zero {h kd : ℝ} (hh : 0 < h) (hkd : 0 < kd) :
    Tendsto (fun x : ℝ ↦
      masterStieltjesLHS h kd x + (h ^ 2 / kd ^ 2) * Real.log (Real.sqrt x)) (𝓝[>] 0)
      (𝓝 ((h ^ 2 / kd ^ 2) * (Real.log 2 - Real.eulerMascheroniConstant) + h / kd ^ 2)) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ ht ↦ Real.sqrt_pos.mpr ht⟩
  let D : ℝ → ℝ := fun r ↦
    1 + r ^ 2 / kd + (h / kd) * (r ^ 2 * Real.besselK 0 r / (r * Real.besselK 1 r))
  have hr2 : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hrat0 : Tendsto (fun r : ℝ ↦ r ^ 2 * Real.besselK 0 r / (r * Real.besselK 1 r))
      (𝓝[>] 0) (𝓝 0) := by
    have hr1 : Tendsto (fun r : ℝ ↦ r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
    have hq := (hr1.mul tendsto_mul_besselK_zero_nhdsGT_zero).div
      tendsto_mul_besselK_one_nhdsGT_zero one_ne_zero
    rw [mul_zero, zero_div] at hq
    refine hq.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_)
    dsimp only [Pi.div_apply]
    ring
  have hD : Tendsto D (𝓝[>] 0) (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (hr2.div_const kd)
    have h2 := h1.add (hrat0.const_mul (h / kd))
    simpa [D] using h2
  have hD_log : Tendsto (fun r : ℝ ↦ (D r - 1) * Real.log r) (𝓝[>] 0) (𝓝 0) := by
    have hrlog1 : Tendsto (fun r : ℝ ↦ r * Real.log r) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one |>.congr'
        (eventually_nhdsWithin_of_forall fun r _ ↦ by rw [Real.rpow_one]; ring)
    have hrlog2 : Tendsto (fun r : ℝ ↦ r ^ 2 * Real.log r) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_two |>.congr'
        (eventually_nhdsWithin_of_forall fun r _ ↦ by rw [Real.rpow_two]; ring)
    have hterm1 : Tendsto (fun r : ℝ ↦ r ^ 2 * Real.log r / kd) (𝓝[>] 0) (𝓝 0) := by
      simpa using hrlog2.div_const kd
    have hterm2 : Tendsto (fun r : ℝ ↦
        (h / kd) * (r * Real.log r * (r * Real.besselK 0 r)) / (r * Real.besselK 1 r))
        (𝓝[>] 0) (𝓝 0) := by
      have hm := ((hrlog1.mul tendsto_mul_besselK_zero_nhdsGT_zero).const_mul (h / kd)).div
        tendsto_mul_besselK_one_nhdsGT_zero one_ne_zero
      simp only [mul_zero, zero_div] at hm
      exact hm.congr' (Eventually.of_forall fun r ↦ by
        change (h / kd * (r * Real.log r * (r * Real.besselK 0 r))) / (r * Real.besselK 1 r) = _
        ring)
    have hsum := hterm1.add hterm2
    rw [add_zero] at hsum
    refine hsum.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_)
    dsimp [D]
    have hK1_pos := Real.besselK_pos 1 hr
    field_simp [hr.ne', hkd.ne', hK1_pos.ne']
    ring
  have hnum : Tendsto (fun r : ℝ ↦
      h / kd ^ 2 + (h ^ 2 / kd ^ 2) * (Real.besselK 0 r / (r * Real.besselK 1 r) + Real.log r) +
        (h ^ 2 / kd ^ 2) * (D r - 1) * Real.log r)
      (𝓝[>] 0)
      (𝓝 ((h ^ 2 / kd ^ 2) * (Real.log 2 - Real.eulerMascheroniConstant) + h / kd ^ 2)) := by
    have hA := (tendsto_const_nhds (x := h / kd ^ 2)).add
      (tendsto_besselK_zero_div_mul_besselK_one_add_log.const_mul (h ^ 2 / kd ^ 2))
    have hB : Tendsto (fun r : ℝ ↦ (h ^ 2 / kd ^ 2) * (D r - 1) * Real.log r) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_assoc] using hD_log.const_mul (h ^ 2 / kd ^ 2)
    have hsum := hA.add hB
    have hval : h / kd ^ 2 + h ^ 2 / kd ^ 2 * (Real.log 2 - Real.eulerMascheroniConstant) + 0 =
        (h ^ 2 / kd ^ 2) * (Real.log 2 - Real.eulerMascheroniConstant) + h / kd ^ 2 := by ring
    rwa [hval] at hsum
  have hmain_r :
      Tendsto (fun r : ℝ ↦ masterStieltjesLHS h kd (r ^ 2) + (h ^ 2 / kd ^ 2) * Real.log r)
        (𝓝[>] 0)
        (𝓝 ((h ^ 2 / kd ^ 2) * (Real.log 2 - Real.eulerMascheroniConstant) + h / kd ^ 2)) := by
    have hdiv := hnum.div hD one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_)
    dsimp only [Pi.div_apply]
    have hs_eq : Real.sqrt (r ^ 2) = r := Real.sqrt_sq hr.le
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
    have hK1_pos := Real.besselK_pos 1 hr
    have hK0_pos := Real.besselK_pos 0 hr
    have hD_pos : 0 < D r := by
      dsimp [D]
      positivity
    rw [masterStieltjesLHS_eq_pos_div hh hkd hr2_pos, hs_eq]
    dsimp [D]
    have hden1 : (r ^ 2 + kd) * Real.besselK 1 r + h * r * Real.besselK 0 r ≠ 0 := by positivity
    field_simp [hr.ne', hkd.ne', hK1_pos.ne', hden1, hD_pos.ne']
    ring
  refine (hmain_r.comp hsqrt).congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.sq_sqrt hx.le]

/-- **Eq. (2.7)** (intermediate expansion): small-`x` asymptotic expansion of the normalized
Bessel bracket `(1 - bracket h kd x) / x + (h / kd) * log (√x) → 1 / kd + (h / kd) * (ln 2 - γ)`
as `x → 0⁺`. -/
theorem tendsto_masterStieltjesBracket_expansion_nhdsGT_zero {h kd : ℝ} (hh : 0 < h)
    (hkd : 0 < kd) :
    Tendsto (fun x : ℝ ↦
      (1 - masterStieltjesBracket h kd x) / x + (h / kd) * Real.log (Real.sqrt x)) (𝓝[>] 0)
      (𝓝 (1 / kd + (h / kd) * (Real.log 2 - Real.eulerMascheroniConstant))) := by
  have hlim := (tendsto_masterStieltjesLHS_add_log_nhdsGT_zero hh hkd).const_mul (kd / h)
  have hval : kd / h * ((h ^ 2 / kd ^ 2) * (Real.log 2 - Real.eulerMascheroniConstant) +
      h / kd ^ 2) = 1 / kd + (h / kd) * (Real.log 2 - Real.eulerMascheroniConstant) := by
    field_simp [hh.ne', hkd.ne']
    ring
  rw [hval] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  rw [masterStieltjesLHS_eq_mul_sub_bracket h hkd.ne' hx.ne']
  field_simp [hh.ne', hkd.ne', hx.ne']

/-! ### Finite-part extraction from `masterStieltjesSubstRHS` and Eq. `(1.1)` -/

private lemma integral_div_sq_add_Ioo_zero_one {x : ℝ} (hx : 0 < x) :
    ∫ φ in Ioo (0 : ℝ) 1, φ / (φ ^ 2 + x) =
      Real.log (1 + x) / 2 - Real.log (Real.sqrt x) := by
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.log (t ^ 2 + x) / 2) (φ / (φ ^ 2 + x)) φ := by
    intro φ _
    have hpos : φ ^ 2 + x ≠ 0 := by positivity
    have hd := (((hasDerivAt_pow 2 φ).add_const x).log hpos).div_const 2
    refine hd.congr_deriv ?_
    field_simp [hpos]
    ring
  have hcont : ContinuousOn (fun φ : ℝ ↦ φ / (φ ^ 2 + x)) (uIcc (0 : ℝ) 1) :=
    continuousOn_id.div ((continuousOn_id.pow 2).add continuousOn_const) fun φ _ ↦ by positivity
  have hint : IntervalIntegrable (fun φ : ℝ ↦ φ / (φ ^ 2 + x)) volume 0 1 :=
    hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hftc]
  simp only [one_pow, zero_pow (by norm_num : 2 ≠ 0), zero_add]
  rw [Real.log_sqrt hx.le]

/-- Convergence of `masterStieltjesSubstRHS h kd x + (h^2 / kd^2) * log (√x)` to
`regularizedOffRateIntegral h kd` as `x → 0⁺`. -/
theorem tendsto_masterStieltjesSubstRHS_add_log_nhdsGT_zero {h kd : ℝ} (hh : 0 < h)
    (hkd : 0 < kd) :
    Tendsto (fun x : ℝ ↦
      masterStieltjesSubstRHS h kd x + (h ^ 2 / kd ^ 2) * Real.log (Real.sqrt x)) (𝓝[>] 0)
      (𝓝 (regularizedOffRateIntegral h kd)) := by
  have htail_dom := integrableOn_boundStateIntegrandF_div_Ioi_one hh kd
  have hhead_dom := integrableOn_boundStateIntegrandF_sub_div_Ioo_zero_one hh hkd
  have htail_lim :
      Tendsto (fun x : ℝ ↦ ∫ φ in Ioi (1 : ℝ), boundStateIntegrandF h kd φ * φ / (φ ^ 2 + x))
        (𝓝[>] 0) (𝓝 (∫ φ in Ioi (1 : ℝ), boundStateIntegrandF h kd φ / φ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun φ ↦ boundStateIntegrandF h kd φ / φ) ?_ ?_ htail_dom ?_
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      have hc : ContinuousOn (fun φ : ℝ ↦ boundStateIntegrandF h kd φ * φ / (φ ^ 2 + x))
          (Ioi 1) :=
        (((continuousOn_boundStateIntegrandF hh kd).mono (Ioi_subset_Ioi zero_le_one)).mul
          continuousOn_id).div ((continuousOn_id.pow 2).add continuousOn_const)
          fun _ _ ↦ by positivity
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with φ (hφ : 1 < φ)
      have hφ0 : 0 < φ := zero_lt_one.trans hφ
      have hf_pos := boundStateIntegrandF_pos hh kd hφ0
      rw [Real.norm_of_nonneg (by positivity)]
      have hle : φ ^ 2 ≤ φ ^ 2 + x := by linarith
      calc boundStateIntegrandF h kd φ * φ / (φ ^ 2 + x)
          ≤ boundStateIntegrandF h kd φ * φ / φ ^ 2 := by gcongr
        _ = boundStateIntegrandF h kd φ / φ := by field_simp [hφ0.ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with φ (hφ : 1 < φ)
      have hφ0 : 0 < φ := zero_lt_one.trans hφ
      have hden : Tendsto (fun x : ℝ ↦ φ ^ 2 + x) (𝓝[>] 0) (𝓝 (φ ^ 2)) := by
        simpa using (tendsto_const_nhds (x := φ ^ 2)).add
          ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      have hq := (tendsto_const_nhds (x := boundStateIntegrandF h kd φ * φ)).div hden
        (pow_ne_zero 2 hφ0.ne')
      have hval : boundStateIntegrandF h kd φ * φ / φ ^ 2 = boundStateIntegrandF h kd φ / φ := by
        field_simp [hφ0.ne']
      rwa [hval] at hq
  have hhead_lim :
      Tendsto (fun x : ℝ ↦
        ∫ φ in Ioo (0 : ℝ) 1,
          (boundStateIntegrandF h kd φ - boundStateZeroLimit h kd) * φ / (φ ^ 2 + x))
        (𝓝[>] 0)
        (𝓝 (∫ φ in Ioo (0 : ℝ) 1,
          (boundStateIntegrandF h kd φ - boundStateZeroLimit h kd) / φ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun φ ↦ |(boundStateIntegrandF h kd φ - boundStateZeroLimit h kd) / φ|) ?_ ?_
      hhead_dom.abs ?_
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      have hc : ContinuousOn (fun φ : ℝ ↦
          (boundStateIntegrandF h kd φ - boundStateZeroLimit h kd) * φ / (φ ^ 2 + x))
          (Ioo 0 1) :=
        ((((continuousOn_boundStateIntegrandF hh kd).mono Ioo_subset_Ioi_self).sub
          continuousOn_const).mul continuousOn_id).div
          ((continuousOn_id.pow 2).add continuousOn_const) fun _ _ ↦ by positivity
      exact hc.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ ⟨hφ0, _⟩
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hφ0,
        abs_of_pos (by positivity : 0 < φ ^ 2 + x), abs_div, abs_of_pos hφ0]
      have hratio : φ ^ 2 / (φ ^ 2 + x) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc |boundStateIntegrandF h kd φ - boundStateZeroLimit h kd| * φ / (φ ^ 2 + x)
          = (φ ^ 2 / (φ ^ 2 + x)) *
              (|boundStateIntegrandF h kd φ - boundStateZeroLimit h kd| / φ) := by
            field_simp [hφ0.ne']
        _ ≤ 1 * (|boundStateIntegrandF h kd φ - boundStateZeroLimit h kd| / φ) := by gcongr
        _ = |boundStateIntegrandF h kd φ - boundStateZeroLimit h kd| / φ := one_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ ⟨hφ0, _⟩
      have hden : Tendsto (fun x : ℝ ↦ φ ^ 2 + x) (𝓝[>] 0) (𝓝 (φ ^ 2)) := by
        simpa using (tendsto_const_nhds (x := φ ^ 2)).add
          ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      have hq := (tendsto_const_nhds (x :=
          (boundStateIntegrandF h kd φ - boundStateZeroLimit h kd) * φ)).div
        hden (pow_ne_zero 2 hφ0.ne')
      have hval : (boundStateIntegrandF h kd φ - boundStateZeroLimit h kd) * φ / φ ^ 2 =
          (boundStateIntegrandF h kd φ - boundStateZeroLimit h kd) / φ := by
        field_simp [hφ0.ne']
      rwa [hval] at hq
  have hlog1 : Tendsto (fun x : ℝ ↦ (h ^ 2 / kd ^ 2) * (Real.log (1 + x) / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ (h ^ 2 / kd ^ 2) * (Real.log (1 + x) / 2)) 0 := by
      have h1 : ContinuousAt (fun x : ℝ ↦ 1 + x) 0 := continuousAt_const.add continuousAt_id
      have h2 : ContinuousAt Real.log (1 + (0 : ℝ)) :=
        Real.continuousAt_log (by norm_num)
      exact continuousAt_const.mul ((h2.comp h1).div_const 2)
    simpa using (hc.tendsto).mono_left nhdsWithin_le_nhds
  have hsum_lim :
      Tendsto (fun x : ℝ ↦
        (∫ φ in Ioi (1 : ℝ), boundStateIntegrandF h kd φ * φ / (φ ^ 2 + x)) +
          (∫ φ in Ioo (0 : ℝ) 1,
            (boundStateIntegrandF h kd φ - boundStateZeroLimit h kd) * φ / (φ ^ 2 + x)) +
          (h ^ 2 / kd ^ 2) * (Real.log (1 + x) / 2))
        (𝓝[>] 0) (𝓝 (regularizedOffRateIntegral h kd)) := by
    rw [regularizedOffRateIntegral_def]
    simpa using (htail_lim.add hhead_lim).add hlog1
  refine hsum_lim.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  have hi_subst := integrableOn_masterStieltjesSubstRHS_integrand hh hkd hx
  have hi_F : IntegrableOn (fun φ : ℝ ↦ boundStateIntegrandF h kd φ * φ / (φ ^ 2 + x)) (Ioi 0) := by
    have hi2 := hi_subst.const_mul (4 / π ^ 2 * h ^ 2)
    refine hi2.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with φ (hφ : 0 < φ)
    rw [boundStateIntegrandF_eq_div hh kd hφ]
    have hden := tildeAlpha_sq_add_tildeBeta_sq_pos hh kd hφ
    field_simp [hφ.ne', Real.pi_ne_zero, hden.ne']
  have hsplit : (∫ φ in Ioi (0 : ℝ), boundStateIntegrandF h kd φ * φ / (φ ^ 2 + x)) =
      (∫ φ in Ioo (0 : ℝ) 1, boundStateIntegrandF h kd φ * φ / (φ ^ 2 + x)) +
        ∫ φ in Ioi (1 : ℝ), boundStateIntegrandF h kd φ * φ / (φ ^ 2 + x) := by
    have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
      Set.disjoint_left.mpr fun φ h1 h2 ↦ not_lt_of_ge h2 h1.2
    have h1 := setIntegral_union hdisj measurableSet_Ici
      (hi_F.mono_set Ioo_subset_Ioi_self)
      (hi_F.mono_set (Ici_subset_Ioi.mpr zero_lt_one))
    rw [Set.Ioo_union_Ici_eq_Ioi zero_lt_one] at h1
    rw [h1, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  have hsubst_eq : masterStieltjesSubstRHS h kd x =
      ∫ φ in Ioi (0 : ℝ), boundStateIntegrandF h kd φ * φ / (φ ^ 2 + x) := by
    rw [masterStieltjesSubstRHS_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun φ (hφ : 0 < φ) ↦ ?_
    rw [boundStateIntegrandF_eq_div hh kd hφ]
    have hden := tildeAlpha_sq_add_tildeBeta_sq_pos hh kd hφ
    field_simp [hφ.ne', Real.pi_ne_zero, hden.ne']
  have hi_Ioo : IntegrableOn (fun φ : ℝ ↦ boundStateIntegrandF h kd φ * φ / (φ ^ 2 + x))
      (Ioo 0 1) := hi_F.mono_set Ioo_subset_Ioi_self
  have hi_ker : IntegrableOn (fun φ : ℝ ↦ boundStateZeroLimit h kd * (φ / (φ ^ 2 + x)))
      (Ioo 0 1) := by
    have hc : ContinuousOn (fun φ : ℝ ↦ boundStateZeroLimit h kd * (φ / (φ ^ 2 + x)))
        (Icc 0 1) :=
      continuousOn_const.mul (continuousOn_id.div
        ((continuousOn_id.pow 2).add continuousOn_const) fun _ _ ↦ by positivity)
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hhead_split :
      (∫ φ in Ioo (0 : ℝ) 1, boundStateIntegrandF h kd φ * φ / (φ ^ 2 + x)) =
        (∫ φ in Ioo (0 : ℝ) 1,
          (boundStateIntegrandF h kd φ - boundStateZeroLimit h kd) * φ / (φ ^ 2 + x)) +
          boundStateZeroLimit h kd * (Real.log (1 + x) / 2 - Real.log (Real.sqrt x)) := by
    have hi_diff : IntegrableOn (fun φ : ℝ ↦
        boundStateIntegrandF h kd φ * φ / (φ ^ 2 + x) -
          boundStateZeroLimit h kd * (φ / (φ ^ 2 + x))) (Ioo 0 1) := hi_Ioo.sub hi_ker
    have hadd := integral_add hi_diff hi_ker
    have hdiff_eq : (∫ φ in Ioo (0 : ℝ) 1,
        (boundStateIntegrandF h kd φ * φ / (φ ^ 2 + x) -
          boundStateZeroLimit h kd * (φ / (φ ^ 2 + x)))) =
        ∫ φ in Ioo (0 : ℝ) 1,
          (boundStateIntegrandF h kd φ - boundStateZeroLimit h kd) * φ / (φ ^ 2 + x) :=
      setIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ by ring
    have hker_eq : (∫ φ in Ioo (0 : ℝ) 1, boundStateZeroLimit h kd * (φ / (φ ^ 2 + x))) =
        boundStateZeroLimit h kd * (Real.log (1 + x) / 2 - Real.log (Real.sqrt x)) := by
      rw [integral_const_mul, integral_div_sq_add_Ioo_zero_one hx]
    have hfun_eq : (∫ φ in Ioo (0 : ℝ) 1,
        (boundStateIntegrandF h kd φ * φ / (φ ^ 2 + x) -
          boundStateZeroLimit h kd * (φ / (φ ^ 2 + x)) +
          boundStateZeroLimit h kd * (φ / (φ ^ 2 + x)))) =
        ∫ φ in Ioo (0 : ℝ) 1, boundStateIntegrandF h kd φ * φ / (φ ^ 2 + x) :=
      setIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ by ring
    calc (∫ φ in Ioo (0 : ℝ) 1, boundStateIntegrandF h kd φ * φ / (φ ^ 2 + x))
        = ∫ φ in Ioo (0 : ℝ) 1,
            (boundStateIntegrandF h kd φ * φ / (φ ^ 2 + x) -
              boundStateZeroLimit h kd * (φ / (φ ^ 2 + x)) +
              boundStateZeroLimit h kd * (φ / (φ ^ 2 + x))) := hfun_eq.symm
      _ = (∫ φ in Ioo (0 : ℝ) 1,
            (boundStateIntegrandF h kd φ * φ / (φ ^ 2 + x) -
              boundStateZeroLimit h kd * (φ / (φ ^ 2 + x)))) +
            ∫ φ in Ioo (0 : ℝ) 1, boundStateZeroLimit h kd * (φ / (φ ^ 2 + x)) := hadd
      _ = (∫ φ in Ioo (0 : ℝ) 1,
            (boundStateIntegrandF h kd φ - boundStateZeroLimit h kd) * φ / (φ ^ 2 + x)) +
            boundStateZeroLimit h kd * (Real.log (1 + x) / 2 - Real.log (Real.sqrt x)) := by
          rw [hdiff_eq, hker_eq]
  dsimp only
  rw [hsubst_eq, hsplit, hhead_split, boundStateZeroLimit_apply]
  ring

/-- **Main identity**: exact closed-form value of the regularized off-rate integral
`regularizedOffRateIntegral h kd = (h^2 / kd^2) * (ln 2 - γ) + h / kd^2`
for `h > 0` and `kd > 0`. -/
theorem regularizedOffRateIntegral_eq {h kd : ℝ} (hh : 0 < h) (hkd : 0 < kd) :
    regularizedOffRateIntegral h kd =
      (h ^ 2 / kd ^ 2) * (Real.log 2 - Real.eulerMascheroniConstant) + h / kd ^ 2 := by
  have h1 := tendsto_masterStieltjesSubstRHS_add_log_nhdsGT_zero hh hkd
  have h2 := (tendsto_masterStieltjesLHS_add_log_nhdsGT_zero hh hkd).congr'
    (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ by
      rw [masterStieltjesLHS_eq_RHS hh hkd hx, masterStieltjesRHS_eq_subst h kd x])
  exact tendsto_nhds_unique h1 h2

/-- **Eq. (1.1)**: average lifetime of the 2D bound state / inverse off-rate
recovered from the regularized spectral integral Eq. `(1.2)`:
`offRateInv kappaA kappaD D = ((tildeKappaD kappaD D a)^2 / (tildeH kappaA D * kappaD)) *
  regularizedOffRateIntegral (tildeH kappaA D) (tildeKappaD kappaD D a)`. -/
theorem offRateInv_eq_mul_regularizedOffRateIntegral {kappaA kappaD D a : ℝ}
    (hA : 0 < kappaA) (hD_rate : 0 < kappaD) (hD : 0 < D) (ha : 0 < a) :
    offRateInv kappaA kappaD D =
      ((tildeKappaD kappaD D a) ^ 2 / (tildeH kappaA D * kappaD)) *
        regularizedOffRateIntegral (tildeH kappaA D) (tildeKappaD kappaD D a) := by
  have hh := tildeH_pos hA hD
  have hkd := tildeKappaD_pos hD_rate hD ha
  rw [regularizedOffRateIntegral_eq hh hkd, offRateInv_apply, tildeH_apply]
  field_simp [hA.ne', hD_rate.ne', hD.ne', ha.ne', Real.pi_ne_zero, hh.ne', hkd.ne']
  ring

/-- Joint non-vacuous physical witness at `κ_a = 2 π`, `κ_d = 1`, `D = 1`, `a = 1` (`h̃ = 1`,
`κ̃_D = 1`), showing that all convergence, divergence, master Stieltjes, and inverse off-rate
hypotheses hold simultaneously on a concrete domain configuration. -/
theorem physical_offRate_witness :
    let h := tildeH (2 * π) 1
    let kd := tildeKappaD 1 1 1
    0 < h ∧ 0 < kd ∧ h = 1 ∧ kd = 1 ∧
      IntegrableOn (fun x ↦ boundStateIntegrandF h kd x / x) (Ioi 1) ∧
      IntegrableOn (fun x ↦ (boundStateIntegrandF h kd x - boundStateZeroLimit h kd) / x)
        (Ioo 0 1) ∧
      ¬ IntegrableOn (fun x ↦ boundStateIntegrandF h kd x / x) (Ioi 0) ∧
      masterStieltjesLHS h kd 1 = masterStieltjesSubstRHS h kd 1 ∧
      regularizedOffRateIntegral h kd = (Real.log 2 - Real.eulerMascheroniConstant) + 1 ∧
      offRateInv (2 * π) 1 1 = 1 + (Real.log 2 - Real.eulerMascheroniConstant) := by
  have hh_pos : 0 < tildeH (2 * π) 1 := tildeH_pos (by positivity) zero_lt_one
  have hkd_pos : 0 < tildeKappaD 1 1 1 := tildeKappaD_pos zero_lt_one zero_lt_one zero_lt_one
  have hh1 : tildeH (2 * π) 1 = 1 := by
    rw [tildeH_apply]
    field_simp [Real.pi_ne_zero]
  have hkd1 : tildeKappaD 1 1 1 = 1 := by
    rw [tildeKappaD_apply]
    norm_num
  refine ⟨hh_pos, hkd_pos, hh1, hkd1,
    integrableOn_boundStateIntegrandF_div_Ioi_one hh_pos _,
    integrableOn_boundStateIntegrandF_sub_div_Ioo_zero_one hh_pos hkd_pos,
    not_integrableOn_boundStateIntegrandF_div_Ioi_zero hh_pos hkd_pos.ne', ?_, ?_, ?_⟩
  · exact (masterStieltjesLHS_eq_RHS hh_pos hkd_pos zero_lt_one).trans
      (masterStieltjesRHS_eq_subst _ _ 1)
  · rw [regularizedOffRateIntegral_eq hh_pos hkd_pos, hh1, hkd1]
    ring
  · rw [offRateInv_apply]
    field_simp [Real.pi_ne_zero]

end Papers.arxiv_1210_1265

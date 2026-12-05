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

public import Papers.arxiv_1201_2035.AvailableStorage

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Global Well-Posedness, Anhysteresis Curve, and Clockwise Dynamics for the Bouc–Wen Model

Global Duhem well-posedness, zero anhysteresis curve $f_{\mathrm{an}}(\xi) = 0$, clockwise
direction sign condition **(A)**, existence of a $C^1$ intersecting function, and clockwise
input-output dynamics for the general Bouc–Wen hysteresis model from Section 2.2 of Ruiyue Ouyang,
Vincent Andrieu, and Bayu Jayawardhana, *On the Characterization of the Duhem Hysteresis Operator
with Clockwise Input-Output Dynamics* (`arXiv:1201.2035v2`, Systems & Control Letters, 2013),
formalized in Lean with standard axioms in namespace `Papers.arxiv_1201_2035`.

## Main declarations

* `hasGlobalDuhemOperator_boucWen`
* `isAnhysteresisFunction_boucWen`
* `hasClockwiseDirectionSign_boucWen`
* `exists_isIntersectingFunction_c1_boucWen`
* `isDuhemClockwise_boucWen`

## Source correspondence

* Section 2.2 (`Bouc-Wen model`, Equations (13)–(14)), Section 3.3,
  and Section 3.4 (`\label{thm1}` and condition **(A)**).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1201_2035

open Filter Topology

section BoucWenProperties

private lemma duhemF_boucWen_eq (α β ζ n : ℝ) (p : ℝ × ℝ) :
    duhemF (boucWenF1 α β ζ n) (boucWenF2 α β ζ n) p = -ζ * p.1 * |p.1| ^ (n - 1) := by
  rw [duhemF_def, boucWenF1_def, boucWenF2_def]
  ring

private lemma hasDerivAt_boucWenF1 {α β ζ n : ℝ} (hn : 1 < n) (ξ σ : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun t : ℝ ↦ boucWenF1 α β ζ n (t, ξ)) d σ ∧
      (0 ≤ ζ + β → 0 ≤ ζ - β → d ≤ 0) := by
  rcases lt_trichotomy σ 0 with hσ | rfl | hσ
  · have hev : (fun t : ℝ ↦ boucWenF1 α β ζ n (t, ξ)) =ᶠ[𝓝 σ]
        fun t ↦ α + (ζ - β) * (-t) ^ n := by
      filter_upwards [Iio_mem_nhds hσ] with t (ht : t < 0)
      rw [boucWenF1_def, abs_of_neg ht]
      have hp : (-t) ^ (n - 1) * (-t) = (-t) ^ n := by
        rw [Real.rpow_sub (neg_pos.mpr ht), Real.rpow_one]; field_simp [ht.ne]
      calc α - β * (-t) ^ n - ζ * t * (-t) ^ (n - 1)
          = α - β * (-t) ^ n + ζ * ((-t) ^ (n - 1) * (-t)) := by ring
        _ = α + (ζ - β) * (-t) ^ n := by rw [hp]; ring
    have hd : HasDerivAt (fun t : ℝ ↦ α + (ζ - β) * (-t) ^ n)
        (-(ζ - β) * n * (-σ) ^ (n - 1)) σ := by
      have hpow := ((Real.hasDerivAt_rpow_const (x := -σ) (p := n)
        (Or.inl (neg_pos.mpr hσ).ne')).comp σ (hasDerivAt_neg σ)).const_mul (ζ - β)
      exact ((hasDerivAt_const σ α).add hpow).congr_deriv (by ring)
    refine ⟨-(ζ - β) * n * (-σ) ^ (n - 1), hd.congr_of_eventuallyEq hev, fun _ h2 ↦ ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h2) (by positivity))
      (Real.rpow_nonneg (neg_nonneg.mpr hσ.le) _)
  · have h0 : boucWenF1 α β ζ n (0, ξ) = α := by
      simp [boucWenF1_def, Real.zero_rpow (by linarith : n ≠ 0)]
    refine ⟨0, ?_, fun _ _ ↦ le_rfl⟩
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hev : (fun t : ℝ ↦ t⁻¹ • (boucWenF1 α β ζ n (0 + t, ξ) -
        boucWenF1 α β ζ n (0, ξ))) =ᶠ[𝓝[≠] 0]
        fun t ↦ -(β * (|t| ^ (n - 1) * Real.sign t) + ζ * |t| ^ (n - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      rw [zero_add, h0, boucWenF1_def, smul_eq_mul]
      have hp : |t| ^ n = |t| ^ (n - 1) * |t| := by
        rw [Real.rpow_sub (abs_pos.mpr ht'), Real.rpow_one]
        field_simp [(abs_pos.mpr ht').ne']
      rcases lt_or_gt_of_ne ht' with htn | htp
      · rw [hp, abs_of_neg htn, Real.sign_of_neg htn]; field_simp [htn.ne]; ring
      · rw [hp, abs_of_pos htp, Real.sign_of_pos htp]; field_simp [htp.ne']; ring
    have hpow_lim : Tendsto (fun t : ℝ ↦ |t| ^ (n - 1)) (𝓝 0) (𝓝 0) := by
      have hc0 :=
        ((Real.continuous_rpow_const (sub_nonneg.mpr hn.le)).comp continuous_abs).tendsto 0
      rw [Function.comp_apply, abs_zero, Real.zero_rpow (sub_pos.mpr hn).ne'] at hc0
      exact hc0
    have hsign_lim : Tendsto (fun t : ℝ ↦ |t| ^ (n - 1) * Real.sign t) (𝓝 0) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun t : ℝ ↦ |t| ^ (n - 1)) (fun t ↦ ?_) hpow_lim
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
      have hsg : |Real.sign t| ≤ 1 := by
        rcases Real.sign_apply_eq t with h | h | h <;> simp [h]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsg (Real.rpow_nonneg (abs_nonneg t) _)
    have hc : Tendsto
        (fun t : ℝ ↦ -(β * (|t| ^ (n - 1) * Real.sign t) + ζ * |t| ^ (n - 1)))
        (𝓝 0) (𝓝 0) := by
      simpa using ((hsign_lim.const_mul β).add (hpow_lim.const_mul ζ)).neg
    exact (hc.mono_left nhdsWithin_le_nhds).congr' hev.symm
  · have hev : (fun t : ℝ ↦ boucWenF1 α β ζ n (t, ξ)) =ᶠ[𝓝 σ]
        fun t ↦ α - (ζ + β) * t ^ n := by
      filter_upwards [Ioi_mem_nhds hσ] with t (ht : 0 < t)
      rw [boucWenF1_def, abs_of_pos ht]
      have hp : t ^ (n - 1) * t = t ^ n := by
        rw [Real.rpow_sub ht, Real.rpow_one]; field_simp [ht.ne']
      calc α - β * t ^ n - ζ * t * t ^ (n - 1)
          = α - β * t ^ n - ζ * (t ^ (n - 1) * t) := by ring
        _ = α - (ζ + β) * t ^ n := by rw [hp]; ring
    have hd : HasDerivAt (fun t : ℝ ↦ α - (ζ + β) * t ^ n)
        (-(ζ + β) * n * σ ^ (n - 1)) σ := by
      have hpow := (Real.hasDerivAt_rpow_const (x := σ) (p := n) (Or.inl hσ.ne')).const_mul (ζ + β)
      exact ((hasDerivAt_const σ α).sub hpow).congr_deriv (by ring)
    refine ⟨-(ζ + β) * n * σ ^ (n - 1), hd.congr_of_eventuallyEq hev, fun h1 _ ↦ ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h1) (by positivity))
      (Real.rpow_nonneg hσ.le _)

private lemma antitone_boucWenF1 {α β ζ n : ℝ} (hn : 1 < n) (h1 : 0 ≤ ζ + β) (h2 : 0 ≤ ζ - β)
    (ξ : ℝ) : Antitone (fun σ : ℝ ↦ boucWenF1 α β ζ n (σ, ξ)) := by
  choose d hd hle using hasDerivAt_boucWenF1 (α := α) (β := β) (ζ := ζ) hn ξ
  have hmono : Monotone (fun σ : ℝ ↦ -boucWenF1 α β ζ n (σ, ξ)) :=
    monotone_of_hasDerivAt_nonneg (fun σ ↦ (hd σ).neg) fun σ ↦ neg_nonneg.mpr (hle σ h1 h2)
  exact fun a b hab ↦ neg_le_neg_iff.mp (hmono hab)

private lemma monotone_boucWenF2 {α β ζ n : ℝ} (hn : 1 < n) (h1 : 0 ≤ ζ + β) (h2 : 0 ≤ ζ - β)
    (ξ : ℝ) : Monotone (fun σ : ℝ ↦ boucWenF2 α β ζ n (σ, ξ)) := by
  have heq : (fun σ : ℝ ↦ boucWenF2 α β ζ n (σ, ξ)) =
      fun σ : ℝ ↦ -boucWenF1 (-α) (-β) ζ n (σ, ξ) := by
    ext σ; simp only [boucWenF1_def, boucWenF2_def]; ring
  rw [heq]
  have h1' : 0 ≤ ζ + -β := by linarith
  have h2' : 0 ≤ ζ - -β := by linarith
  exact (antitone_boucWenF1 hn h1' h2' ξ).neg

/-- Global well-posedness of the Bouc–Wen Duhem operator (`1 < n`, `0 ≤ ζ + β`, `0 ≤ ζ - β`,
including the standard symmetric loop regime `β = ζ ≥ 0`). -/
theorem hasGlobalDuhemOperator_boucWen {α β ζ n : ℝ} (hn : 1 < n)
    (h1 : 0 ≤ ζ + β) (h2 : 0 ≤ ζ - β) :
    HasGlobalDuhemOperator (boucWenF1 α β ζ n) (boucWenF2 α β ζ n) := by
  refine hasGlobalDuhemOperator_of_oneSidedLipschitz (l₁ := fun _ ↦ 0) (l₂ := fun _ ↦ 0)
    (contDiff_boucWenF1 hn) (contDiff_boucWenF2 hn) continuous_const continuous_const
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) ?_ ?_
  · intro σ₁ σ₂ ξ
    simp only [zero_mul]
    have hanti := antitone_boucWenF1 (α := α) hn h1 h2 ξ
    rcases le_total σ₁ σ₂ with hle | hle
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr (hanti hle))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) (sub_nonpos.mpr (hanti hle))
  · intro σ₁ σ₂ ξ
    simp only [zero_mul, neg_zero]
    have hmono := monotone_boucWenF2 (α := α) hn h1 h2 ξ
    rcases le_total σ₁ σ₂ with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (hmono hle))
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hmono hle))

/-- The zero function `ξ ↦ 0` is the global anhysteresis function of the Bouc–Wen model for
`ζ ≠ 0`. -/
theorem isAnhysteresisFunction_boucWen {α β ζ n : ℝ} (hζ : ζ ≠ 0) :
    IsAnhysteresisFunction (duhemF (boucWenF1 α β ζ n) (boucWenF2 α β ζ n)) (fun _ ↦ 0) := by
  rw [isAnhysteresisFunction_iff]; intro σ ξ
  rw [duhemF_boucWen_eq]; dsimp only
  rw [mul_eq_zero, mul_eq_zero, neg_eq_zero]
  constructor
  · rintro ((h0 | hσ) | hp)
    · exact (hζ h0).elim
    · exact hσ
    · rcases eq_or_ne σ 0 with rfl | hne
      · rfl
      · exact ((Real.rpow_pos_of_pos (abs_pos.mpr hne) (n - 1)).ne' hp).elim
  · rintro rfl; exact Or.inl (Or.inr rfl)

/-- Global clockwise direction sign condition **(A)** for the Bouc–Wen model with `fAn = 0` when
`0 < ζ`. -/
theorem hasClockwiseDirectionSign_boucWen {α β ζ n : ℝ} (hζ : 0 < ζ) :
    HasClockwiseDirectionSign (duhemF (boucWenF1 α β ζ n) (boucWenF2 α β ζ n)) (fun _ ↦ 0) := by
  rw [hasClockwiseDirectionSign_iff]; intro σ ξ
  rw [duhemF_boucWen_eq]
  refine ⟨fun hle ↦ ?_, fun hgt ↦ ?_⟩
  · have h1 : 0 ≤ -ζ * σ := by nlinarith
    exact mul_nonneg h1 (Real.rpow_nonneg (abs_nonneg σ) _)
  · have h1 : -ζ * σ < 0 := by nlinarith
    exact mul_neg_of_neg_of_pos h1 (Real.rpow_pos_of_pos (abs_pos.mpr hgt.ne') _)

private lemma boucWenF2_gt_half_alpha {α β ζ n σ ξ : ℝ} (hα : 0 < α) (h2 : 0 ≤ ζ - β)
    (hσ : 0 < σ) :
    deriv (fun _ : ℝ ↦ (0 : ℝ)) ξ + α / 2 < boucWenF2 α β ζ n (σ, ξ) := by
  rw [deriv_const, zero_add, boucWenF2_def, abs_of_pos hσ]
  have hp : σ * σ ^ (n - 1) = σ ^ n := by
    rw [Real.rpow_sub hσ, Real.rpow_one]; field_simp [hσ.ne']
  have hrew : α - β * σ ^ n + ζ * σ * σ ^ (n - 1) = α + (ζ - β) * σ ^ n := by
    calc α - β * σ ^ n + ζ * σ * σ ^ (n - 1)
        = α - β * σ ^ n + ζ * (σ * σ ^ (n - 1)) := by ring
      _ = α + (ζ - β) * σ ^ n := by rw [hp]; ring
  rw [hrew]
  linarith [mul_nonneg h2 (Real.rpow_nonneg hσ.le n)]

private lemma boucWenF1_gt_half_alpha {α β ζ n σ ξ : ℝ} (hα : 0 < α) (h2 : 0 ≤ ζ - β)
    (hσ : σ < 0) :
    deriv (fun _ : ℝ ↦ (0 : ℝ)) ξ + α / 2 < boucWenF1 α β ζ n (σ, ξ) := by
  rw [deriv_const, zero_add, boucWenF1_def, abs_of_neg hσ]
  have hp : (-σ) ^ (n - 1) * (-σ) = (-σ) ^ n := by
    rw [Real.rpow_sub (neg_pos.mpr hσ), Real.rpow_one]; field_simp [hσ.ne']
    exact mul_div_cancel_left₀ _ hσ.ne
  have hrew : α - β * (-σ) ^ n - ζ * σ * (-σ) ^ (n - 1) = α + (ζ - β) * (-σ) ^ n := by
    calc α - β * (-σ) ^ n - ζ * σ * (-σ) ^ (n - 1)
        = α - β * (-σ) ^ n + ζ * ((-σ) ^ (n - 1) * (-σ)) := by ring
      _ = α + (ζ - β) * (-σ) ^ n := by rw [hp]; ring
  rw [hrew]
  linarith [mul_nonneg h2 (Real.rpow_nonneg (neg_nonneg.mpr hσ.le) n)]

/-- Existence of a global $C^1$ intersecting function for the Bouc–Wen model with `fAn = 0` when
`1 < n`, `0 < α`, `0 < ζ`, `0 ≤ ζ + β`, and `0 ≤ ζ - β` (covering the benchmark parameter choice
`α = 1`, `β = 1`, `ζ = 1`, `n = 3`). -/
theorem exists_isIntersectingFunction_c1_boucWen {α β ζ n : ℝ} (hn : 1 < n) (hα : 0 < α)
    (hζ : 0 < ζ) (h1 : 0 ≤ ζ + β) (h2 : 0 ≤ ζ - β) :
    ∃ Λ : ℝ × ℝ → ℝ, ContDiff ℝ 1 Λ ∧
      IsIntersectingFunction (boucWenF1 α β ζ n) (boucWenF2 α β ζ n) (fun _ ↦ 0) Λ ∧
      ∀ u, IsC1OnNonneg u → ∀ y₀,
        IsC1OnNonneg (fun t ↦
          Λ (duhemOperator (boucWenF1 α β ζ n) (boucWenF2 α β ζ n) u y₀ t, u t)) :=
  exists_isIntersectingFunction_c1 (contDiff_boucWenF1 hn) (contDiff_boucWenF2 hn)
    (hasGlobalDuhemOperator_boucWen hn h1 h2) (isAnhysteresisFunction_boucWen hζ.ne')
    contDiff_const (half_pos hα)
    (fun _ _ hgt ↦ boucWenF2_gt_half_alpha hα h2 hgt)
    (fun _ _ hlt ↦ boucWenF1_gt_half_alpha hα h2 hlt)

/-- Global clockwise (CW) input-output dynamics of the Bouc–Wen hysteresis operator when `1 < n`,
`0 < α`, `0 < ζ`, `0 ≤ ζ + β`, and `0 ≤ ζ - β` (covering `α = 1`, `β = 1`, `ζ = 1`, `n = 3`). -/
theorem isDuhemClockwise_boucWen {α β ζ n : ℝ} (hn : 1 < n) (hα : 0 < α)
    (hζ : 0 < ζ) (h1 : 0 ≤ ζ + β) (h2 : 0 ≤ ζ - β) :
    IsDuhemClockwise (boucWenF1 α β ζ n) (boucWenF2 α β ζ n) :=
  isDuhemClockwise_of_c1_conditions (contDiff_boucWenF1 hn) (contDiff_boucWenF2 hn)
    (hasGlobalDuhemOperator_boucWen hn h1 h2) (isAnhysteresisFunction_boucWen hζ.ne')
    contDiff_const monotone_const rfl (hasClockwiseDirectionSign_boucWen hζ) (half_pos hα)
    (fun _ _ hgt ↦ boucWenF2_gt_half_alpha hα h2 hgt)
    (fun _ _ hlt ↦ boucWenF1_gt_half_alpha hα h2 hlt)

end BoucWenProperties

end Papers.arxiv_1201_2035

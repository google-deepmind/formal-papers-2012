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

public import Papers.arxiv_1201_2035.Dahl
public import Papers.arxiv_1201_2035.MainResult

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Nonnegativity, Clockwise Input-Output Dynamics, and Available Storage

Sharp nonnegativity characterization of the clockwise storage function $H_{\circlearrowright}$,
clockwise input-output dynamics under integral/sector/monotonicity hypotheses, the counterexample
showing $f_{\mathrm{an}}(0) = 0$ alone is insufficient, and the available-storage characterization
when $f_{\mathrm{an}} = 0$ (together with concrete specializations to the saturated Dahl friction
model on $(-F_c, F_c) \times \mathbb{R}$) from Ruiyue Ouyang, Vincent Andrieu, and Bayu
Jayawardhana, *On the Characterization of the Duhem Hysteresis Operator with Clockwise Input-Output
Dynamics* (`arXiv:1201.2035v2`, Systems & Control Letters, 2013), formalized in Lean with standard
axioms in namespace `Papers.arxiv_1201_2035`.

## Main declarations

* **Sharp nonnegativity & clockwise I/O dynamics**:
  `traversingFunction_ge_anhysteresis_of_le_on`,
  `traversingFunction_le_anhysteresis_of_lt_on`,
  `integral_anhysteresis_sub_traversingFunction_nonneg_on`,
  `clockwiseStorage_nonneg_on_iff_integral_anhysteresis_nonneg`,
  `clockwiseStorage_nonneg_iff_integral_anhysteresis_nonneg`,
  `clockwiseStorage_nonneg_on_of_sector`,
  `clockwiseStorage_nonneg_on_of_monotone`,
  `isDuhemClockwiseOn_of_integral_anhysteresis_nonneg`,
  `isDuhemClockwiseOn_of_sector`, `isDuhemClockwiseOn_of_monotone`,
  `clockwiseStorage_nonneg_of_integral_anhysteresis_nonneg`,
  `clockwiseStorage_nonneg_of_sector`, `clockwiseStorage_nonneg_of_monotone`,
  `isDuhemClockwise_of_integral_anhysteresis_nonneg`,
  `isDuhemClockwise_of_sector`, `isDuhemClockwise_of_monotone`,
  `isDuhemClockwise_of_c1_conditions`, `isDuhemClockwise_expDuhem`.
* **Non-sector counterexample**: `nonSectorCounterexampleF1`,
  `nonSectorCounterexampleF2`, `nonSectorCounterexampleLambda`,
  `not_clockwiseStorage_nonneg_and_not_isDuhemClockwise_of_fAn_zero_only`.
* **Available storage when $f_{\mathrm{an}} = 0$ & Dahl specializations**:
  `isGreatest_availableStorageOn`,
  `clockwiseStorage_eq_sSup_availableStorageOn`,
  `isGreatest_availableStorage`,
  `clockwiseStorage_eq_sSup_availableStorage`,
  `isGreatest_fixedHorizonStorageOn`,
  `clockwiseStorage_eq_sSup_fixedHorizonStorageOn`,
  `isGreatest_fixedHorizonStorage`,
  `clockwiseStorage_eq_sSup_fixedHorizonStorage`,
  `isGreatest_availableStorageOn_dahl`,
  `dahlStorage_eq_sSup_availableStorageOn`,
  `hasDerivWithinAt_Ici_dahlStorage_le`.

## Source correspondence

* Section 3.4 (Proposition 1) and Appendix B.

## Formalization Notes

* In `arXiv:1201.2035v2`, `\label{thm1}` and `\label{prop2}` assume only $f_{\mathrm{an}}(0) = 0$
  for $H_{\circlearrowright} \geq 0$ and clockwise I/O, whereas Appendix B
  invokes the sector $[0, \infty)$ condition $\tau f_{\mathrm{an}}(\tau) \geq 0$. Without a sector
  or integral nonnegativity hypothesis, $f_{\mathrm{an}}(0) = 0$ alone is insufficient: see
  `not_clockwiseStorage_nonneg_and_not_isDuhemClockwise_of_fAn_zero_only` and
  `clockwiseStorage_nonneg_iff_integral_anhysteresis_nonneg`.
-/

@[expose] public section

namespace Papers.arxiv_1201_2035

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### Section 1: Sharp nonnegativity, clockwise dynamics, and non-sector counterexample -/

section NonnegativityAndClockwise

private lemma not_exists_pos_of_integral_zero_of_nonneg
    {φ : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hcont : ContinuousOn φ (Icc 0 T))
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ φ t) (hint : ∫ t in (0 : ℝ)..T, φ t = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (hpos : 0 < φ t₀) : False := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hcont t₀ ht₀).eventually (Ioi_mem_nhds hpos))
  let a : ℝ := max 0 (t₀ - δ / 2); let b : ℝ := min T (t₀ + δ / 2)
  have hab : a < b := max_lt (lt_min hT (by linarith [ht₀.1]))
    (lt_min (by linarith [ht₀.2]) (by linarith))
  have ha0 : 0 ≤ a := le_max_left 0 _; have hbT : b ≤ T := min_le_left T _
  have hii_0a : IntervalIntegrable φ volume 0 a :=
    (hcont.mono (uIcc_of_le ha0 ▸ Icc_subset_Icc_right (hab.le.trans hbT))).intervalIntegrable
  have hii_ab : IntervalIntegrable φ volume a b :=
    (hcont.mono (uIcc_of_le hab.le ▸ Icc_subset_Icc ha0 hbT)).intervalIntegrable
  have hii_bT : IntervalIntegrable φ volume b T :=
    (hcont.mono (uIcc_of_le hbT ▸ Icc_subset_Icc_left (ha0.trans hab.le))).intervalIntegrable
  have h0a : 0 ≤ ∫ t in (0 : ℝ)..a, φ t :=
    intervalIntegral.integral_nonneg ha0 fun t ht ↦ hnn t ⟨ht.1, ht.2.trans (hab.le.trans hbT)⟩
  have hbT_nn : 0 ≤ ∫ t in b..T, φ t :=
    intervalIntegral.integral_nonneg hbT fun t ht ↦ hnn t ⟨(ha0.trans hab.le).trans ht.1, ht.2⟩
  have hab_pos : 0 < ∫ t in a..b, φ t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hii_ab (fun t ht ↦ hδ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, le_max_right 0 (t₀ - δ / 2)],
        by linarith [ht.2, min_le_right T (t₀ + δ / 2)]⟩,
      ⟨ha0.trans ht.1.le, ht.2.le.trans hbT⟩⟩) hab
  linarith [intervalIntegral.integral_add_adjacent_intervals hii_0a hii_ab,
    intervalIntegral.integral_add_adjacent_intervals (hii_0a.trans hii_ab) hii_bT]

private lemma linear_ramp_dissipation_zero
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {σ ξ c T : ℝ} (hp : (σ, ξ) ∈ D) (hT_pos : 0 < T) (hc_eq : ξ + c * T = Λ (σ, ξ))
    (hy_eq : ∀ t ≥ 0, duhemOperator f₁ f₂ (fun r ↦ ξ + c * r) σ t =
      traversingFunction f₁ f₂ (ξ + c * t) σ ξ) :
    let u : ℝ → ℝ := fun r ↦ ξ + c * r
    let y : ℝ → ℝ := duhemOperator f₁ f₂ u σ
    let g' : ℝ → ℝ := fun t ↦ fderiv ℝ (clockwiseStorage f₁ f₂ fAn Λ) (y t, u t)
      (duhemSlope f₁ f₂ (y t) (u t) c, c)
    ContinuousOn (fun t ↦ y t * c - g' t) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ y t * c - g' t) ∧
      ∫ t in (0 : ℝ)..T, (y t * c - g' t) = 0 := by
  intro u y g'
  have hu_c1 : IsC1OnNonneg u :=
    (isC1OnNonneg_iff u).mpr (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  have hu0 : (σ, u 0) ∈ D := by simpa [u] using hp
  have hy_mem := hop.duhemOperator_mem_of_isOpen hD hf₁ hf₂ hu_c1.isACOnNonneg hu0
  have hy_sol := hop.isDuhemSolution_duhemOperator hu_c1.isACOnNonneg hu0
  have hy_c1 := hy_sol.isC1OnNonneg hu_c1 hf₁.continuousOn hf₂.continuousOn hy_mem
  have hH_cd := contDiffOn_clockwiseStorage hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd
  have hu_d : ∀ t, HasDerivAt u c t :=
    fun t ↦ (((hasDerivAt_id t).const_mul c).const_add ξ).congr_deriv (mul_one c)
  let g : ℝ → ℝ := fun t ↦ clockwiseStorage f₁ f₂ fAn Λ (y t, u t)
  have hg_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hyd := hy_sol.hasDerivAt hu_c1 hf₁.continuousOn hf₂.continuousOn hy_mem ht.1
    rw [(hu_d t).deriv] at hyd
    exact HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (y s, u s)) t
      (((hH_cd.contDiffAt (hD.mem_nhds (hy_mem t ht.1.le))).differentiableAt
        one_ne_zero).hasFDerivAt) (hyd.prodMk (hu_d t))
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    ((isC1OnNonneg_clockwiseStorage_on hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hu_c1
      hu0).continuousOn).mono Icc_subset_Ici_self
  have hp_on : ContinuousOn (fun s ↦ (y s, u s)) (Icc 0 T) :=
    (hy_c1.continuousOn.prodMk hu_c1.continuousOn).mono Icc_subset_Ici_self
  have hslope_c : ContinuousOn (fun s ↦ duhemSlope f₁ f₂ (y s) (u s) c) (Icc 0 T) :=
    ((hf₁.continuousOn.comp hp_on fun s hs ↦ hy_mem s hs.1).mul continuousOn_const).add
      ((hf₂.continuousOn.comp hp_on fun s hs ↦ hy_mem s hs.1).mul continuousOn_const)
  have hg'_cont : ContinuousOn g' (Icc 0 T) := fun t ht ↦
    (ContinuousAt.comp_continuousWithinAt (f := fun s ↦ (y s, u s))
      ((hH_cd.contDiffAt (hD.mem_nhds (hy_mem t ht.1))).continuousAt_fderiv one_ne_zero)
      (hp_on t ht)).clm_apply ((hslope_c.prodMk continuousOn_const) t ht)
  have hg_ftc : ∫ t in (0 : ℝ)..T, g' t = g T - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT_pos.le hg_cont hg_deriv
      (uIcc_of_le hT_pos.le ▸ hg'_cont).intervalIntegrable
  have hgT : g T = ∫ r in (0 : ℝ)..Λ (σ, ξ), fAn r := by
    have hyT : y T = fAn (Λ (σ, ξ)) := by
      dsimp only [y, u]; rw [hy_eq T hT_pos.le, hc_eq]
      exact ((isIntersectingFunctionOn_iff D f₁ f₂ fAn Λ).mp hΛ).1 (σ, ξ) hp
    dsimp only [g, u]; rw [hc_eq, hyT]
    exact clockwiseStorage_anhysteresis_on hD hΛ hΛ_cd.continuousOn
      (((isAnhysteresisFunctionOn_iff D _ fAn).mp hAn).1 (Λ (σ, ξ)))
  have hg0 : g 0 = (∫ r in (0 : ℝ)..Λ (σ, ξ), fAn r) -
      ∫ r in ξ..Λ (σ, ξ), traversingFunction f₁ f₂ r σ ξ := by
    dsimp only [g, y, u]; rw [duhemOperator_zero, mul_zero, add_zero, clockwiseStorage_apply]
  have hy_int :
      ∫ t in (0 : ℝ)..T, y t * c = ∫ r in ξ..Λ (σ, ξ), traversingFunction f₁ f₂ r σ ξ := by
    have hcongr : ∫ t in (0 : ℝ)..T, y t * c =
        c • ∫ t in (0 : ℝ)..T, traversingFunction f₁ f₂ (ξ + c * t) σ ξ := by
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t ht ↦ by
        dsimp only [y, u]; rw [hy_eq t (uIcc_of_le hT_pos.le ▸ ht).1, mul_comm]
    rw [hcongr, intervalIntegral.smul_integral_comp_add_mul
      (fun r ↦ traversingFunction f₁ f₂ r σ ξ) c ξ, mul_zero, add_zero, hc_eq]
  refine ⟨((hy_c1.continuousOn.mono Icc_subset_Ici_self).mul continuousOn_const).sub hg'_cont,
    fun t ht ↦ sub_nonneg.mpr (fderiv_clockwiseStorage_duhemSlope_le_on
      hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd (hy_mem t ht.1) c), ?_⟩
  have hii_yc : IntervalIntegrable (fun t ↦ y t * c) volume 0 T :=
    (((hy_c1.continuousOn.mono (uIcc_of_le hT_pos.le ▸ Icc_subset_Ici_self)).mul
      continuousOn_const)).intervalIntegrable
  rw [intervalIntegral.integral_sub hii_yc (uIcc_of_le hT_pos.le ▸ hg'_cont).intervalIntegrable,
    hy_int, hg_ftc, hgT, hg0]
  ring

/-- **Traversing-above-anhysteresis bound for `fAn ξ ≤ σ`.** -/
theorem traversingFunction_ge_anhysteresis_of_le_on
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {σ ξ : ℝ} (hp : (σ, ξ) ∈ D) (hσ : fAn ξ ≤ σ) {τ : ℝ} (hτ : τ ∈ Icc (Λ (σ, ξ)) ξ) :
    fAn τ ≤ traversingFunction f₁ f₂ τ σ ξ := by
  by_contra! hlt
  let T : ℝ := ξ - Λ (σ, ξ)
  have hT_nn : 0 ≤ T := sub_nonneg.mpr (((isIntersectingFunctionOn_iff D f₁ f₂ fAn Λ).mp hΛ).2
    (σ, ξ) hp |>.1 hσ)
  have hT_pos : 0 < T := lt_of_le_of_ne hT_nn fun h0 ↦ by
    have hτ_eq : τ = ξ := le_antisymm hτ.2 (by linarith [hτ.1])
    rw [hτ_eq, traversingFunction_self] at hlt; linarith
  let u : ℝ → ℝ := fun r ↦ ξ + (-1) * r
  have hu_c1 : IsC1OnNonneg u :=
    (isC1OnNonneg_iff u).mpr (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  have hu0 : (σ, u 0) ∈ D := by simpa [u] using hp
  have hy_eq : ∀ t ≥ 0, duhemOperator f₁ f₂ u σ t = traversingFunction f₁ f₂ (u t) σ ξ := by
    intro t ht
    simpa [u] using duhemOperator_eq_traversingFunction_of_antitoneOn
      hD hf₁ hf₂ hop hu0 hu_c1.isACOnNonneg (fun _ _ _ _ hab ↦ by dsimp only [u]; linarith) t ht
  obtain ⟨hφ_c, hφ_nn, hφ_int⟩ := linear_ramp_dissipation_zero hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd
    hp hT_pos (c := -1) (by dsimp only [T]; ring) hy_eq
  have ht₀ : ξ - τ ∈ Icc 0 T := ⟨by linarith [hτ.2], by dsimp only [T]; linarith [hτ.1]⟩
  have hy_mem := hop.duhemOperator_mem_of_isOpen hD hf₁ hf₂ hu_c1.isACOnNonneg hu0 (ξ - τ) ht₀.1
  have hu_τ : u (ξ - τ) = τ := by dsimp only [u]; ring
  have hy_τ : duhemOperator f₁ f₂ u σ (ξ - τ) = traversingFunction f₁ f₂ τ σ ξ := by
    rw [hy_eq (ξ - τ) ht₀.1, hu_τ]
  have hlt_p : (duhemOperator f₁ f₂ u σ (ξ - τ), u (ξ - τ)).1 <
      fAn (duhemOperator f₁ f₂ u σ (ξ - τ), u (ξ - τ)).2 := by rwa [hy_τ, hu_τ]
  have hstrict := fderiv_clockwiseStorage_duhemSlope_lt_of_lt_neg_on
    hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hy_mem hlt_p (by norm_num : (-1 : ℝ) < 0)
  exact not_exists_pos_of_integral_zero_of_nonneg hT_pos hφ_c hφ_nn hφ_int ht₀ (by linarith)

/-- **Traversing-below-anhysteresis bound for `σ < fAn ξ`.** -/
theorem traversingFunction_le_anhysteresis_of_lt_on
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {σ ξ : ℝ} (hp : (σ, ξ) ∈ D) (hσ : σ < fAn ξ) {τ : ℝ} (hτ : τ ∈ Icc ξ (Λ (σ, ξ))) :
    traversingFunction f₁ f₂ τ σ ξ ≤ fAn τ := by
  by_contra! hgt
  let T : ℝ := Λ (σ, ξ) - ξ
  have hT_pos : 0 < T := sub_pos.mpr (((isIntersectingFunctionOn_iff D f₁ f₂ fAn Λ).mp hΛ).2
    (σ, ξ) hp |>.2 hσ)
  let u : ℝ → ℝ := fun r ↦ ξ + 1 * r
  have hu_c1 : IsC1OnNonneg u :=
    (isC1OnNonneg_iff u).mpr (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  have hu0 : (σ, u 0) ∈ D := by simpa [u] using hp
  have hy_eq : ∀ t ≥ 0, duhemOperator f₁ f₂ u σ t = traversingFunction f₁ f₂ (u t) σ ξ := by
    intro t ht
    simpa [u] using duhemOperator_eq_traversingFunction_of_monotoneOn
      hD hf₁ hf₂ hop hu0 hu_c1.isACOnNonneg (fun _ _ _ _ hab ↦ by dsimp only [u]; linarith) t ht
  obtain ⟨hφ_c, hφ_nn, hφ_int⟩ := linear_ramp_dissipation_zero hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd
    hp hT_pos (c := 1) (by dsimp only [T]; ring) hy_eq
  have ht₀ : τ - ξ ∈ Icc 0 T := ⟨by linarith [hτ.1], by dsimp only [T]; linarith [hτ.2]⟩
  have hy_mem := hop.duhemOperator_mem_of_isOpen hD hf₁ hf₂ hu_c1.isACOnNonneg hu0 (τ - ξ) ht₀.1
  have hu_τ : u (τ - ξ) = τ := by dsimp only [u]; ring
  have hy_τ : duhemOperator f₁ f₂ u σ (τ - ξ) = traversingFunction f₁ f₂ τ σ ξ := by
    rw [hy_eq (τ - ξ) ht₀.1, hu_τ]
  have hgt_p : fAn (duhemOperator f₁ f₂ u σ (τ - ξ), u (τ - ξ)).2 <
      (duhemOperator f₁ f₂ u σ (τ - ξ), u (τ - ξ)).1 := by rwa [hy_τ, hu_τ]
  have hstrict := fderiv_clockwiseStorage_duhemSlope_lt_of_gt_pos_on
    hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hy_mem hgt_p zero_lt_one
  exact not_exists_pos_of_integral_zero_of_nonneg hT_pos hφ_c hφ_nn hφ_int ht₀ (by linarith)

/-- **Unconditional nonnegativity of `∫ τ in ξ..Λ(σ, ξ), (fAn τ - ω_Φ(τ, σ, ξ))`.** -/
theorem integral_anhysteresis_sub_traversingFunction_nonneg_on
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {σ ξ : ℝ} (hp : (σ, ξ) ∈ D) :
    0 ≤ ∫ τ in ξ..Λ (σ, ξ), (fAn τ - traversingFunction f₁ f₂ τ σ ξ) := by
  have hΛ_iff := (isIntersectingFunctionOn_iff D f₁ f₂ fAn Λ).mp hΛ
  rcases le_or_gt (fAn ξ) σ with hσ | hσ
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg ((hΛ_iff.2 (σ, ξ) hp).1 hσ) fun τ hτ ↦ ?_
    linarith [traversingFunction_ge_anhysteresis_of_le_on
      hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hp hσ hτ]
  · refine intervalIntegral.integral_nonneg (((hΛ_iff.2 (σ, ξ) hp).2 hσ).le) fun τ hτ ↦
      sub_nonneg.mpr ?_
    exact traversingFunction_le_anhysteresis_of_lt_on hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hp hσ hτ

/-- **Sharp characterization of nonnegativity of `clockwiseStorage` on an open domain `D`.** -/
theorem clockwiseStorage_nonneg_on_iff_integral_anhysteresis_nonneg
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D) :
    (∀ p ∈ D, 0 ≤ clockwiseStorage f₁ f₂ fAn Λ p) ↔ ∀ ξ : ℝ, 0 ≤ ∫ τ in (0 : ℝ)..ξ, fAn τ := by
  have hfAn : Continuous fAn := hAn.continuous_of_hasClockwiseDirectionSignOn hD
    (contDiffOn_duhemF_and_duhemG_iff.mpr ⟨hf₁, hf₂⟩).1.continuousOn hsign
  refine ⟨fun hnn ξ ↦ ?_, fun hint p hp ↦ ?_⟩
  · have hmem : (fAn ξ, ξ) ∈ D := ((isAnhysteresisFunctionOn_iff D _ fAn).mp hAn).1 ξ
    rw [← clockwiseStorage_anhysteresis_on hD hΛ hΛ_cd.continuousOn hmem]; exact hnn _ hmem
  · rw [clockwiseStorage_eq_integral_add_integral hD hf₁ hf₂ hop hfAn hp]
    exact add_nonneg (hint p.2) (integral_anhysteresis_sub_traversingFunction_nonneg_on
      hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd (by simpa only [Prod.mk.eta] using hp))

/-- **Sharp characterization of global nonnegativity of `clockwiseStorage` on $\mathbb{R}^2$.** -/
theorem clockwiseStorage_nonneg_iff_integral_anhysteresis_nonneg
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cd : ContDiff ℝ 1 Λ) :
    (∀ p, 0 ≤ clockwiseStorage f₁ f₂ fAn Λ p) ↔ ∀ ξ : ℝ, 0 ≤ ∫ τ in (0 : ℝ)..ξ, fAn τ := by
  simpa using clockwiseStorage_nonneg_on_iff_integral_anhysteresis_nonneg isOpen_univ
    hf₁.contDiffOn hf₂.contDiffOn ((hasDuhemOperatorOn_univ_iff f₁ f₂).mpr hop)
    ((isAnhysteresisFunctionOn_univ_iff _ fAn).mpr hAn)
    ((hasClockwiseDirectionSignOn_univ_iff _ fAn).mpr hsign)
    ((isIntersectingFunctionOn_univ_iff f₁ f₂ fAn Λ).mpr hΛ) hΛ_cd.contDiffOn

private lemma integral_nonneg_of_sector {fAn : ℝ → ℝ}
    (hsec : ∀ τ : ℝ, 0 ≤ τ * fAn τ) (ξ : ℝ) : 0 ≤ ∫ τ in (0 : ℝ)..ξ, fAn τ := by
  rcases le_or_gt 0 ξ with hξ | hξ
  · rw [intervalIntegral.integral_of_le hξ]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact nonneg_of_mul_nonneg_right (hsec τ) hτ.1
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg,
      intervalIntegral.integral_of_le hξ.le]
    refine integral_nonneg_of_ae (ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    exact nonneg_of_mul_nonneg_right (by linarith [hsec τ] : 0 ≤ (-τ) * (-fAn τ)) (neg_pos.mpr hτ.2)

private lemma sector_of_monotone {fAn : ℝ → ℝ} (hmono : Monotone fAn) (h0 : fAn 0 = 0) (τ : ℝ) :
    0 ≤ τ * fAn τ :=
  (le_total 0 τ).elim (fun hτ ↦ mul_nonneg hτ (h0 ▸ hmono hτ))
    (fun hτ ↦ mul_nonneg_of_nonpos_of_nonpos hτ (h0 ▸ hmono hτ))

/-- Nonnegativity of `clockwiseStorage` on `D` under `∀ τ, 0 ≤ τ * fAn τ`. -/
theorem clockwiseStorage_nonneg_on_of_sector
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    (hsec : ∀ τ : ℝ, 0 ≤ τ * fAn τ) {p : ℝ × ℝ} (hp : p ∈ D) :
    0 ≤ clockwiseStorage f₁ f₂ fAn Λ p :=
  (clockwiseStorage_nonneg_on_iff_integral_anhysteresis_nonneg
    hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd).mpr (integral_nonneg_of_sector hsec) p hp

/-- Nonnegativity of `clockwiseStorage` on `D` when `fAn` is monotone and `fAn 0 = 0`. -/
theorem clockwiseStorage_nonneg_on_of_monotone
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    (hmono : Monotone fAn) (h0 : fAn 0 = 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    0 ≤ clockwiseStorage f₁ f₂ fAn Λ p :=
  clockwiseStorage_nonneg_on_of_sector hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd
    (sector_of_monotone hmono h0) hp

/-- **Clockwise input-output dynamics on `D` under `∀ ξ, 0 ≤ ∫ τ in 0..ξ, fAn τ`.** -/
theorem isDuhemClockwiseOn_of_integral_anhysteresis_nonneg
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    (hint : ∀ ξ : ℝ, 0 ≤ ∫ τ in (0 : ℝ)..ξ, fAn τ) : IsDuhemClockwiseOn D f₁ f₂ :=
  isDuhemClockwiseOn_of_storage
    ((clockwiseStorage_nonneg_on_iff_integral_anhysteresis_nonneg
      hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd).mpr hint)
    (fun _ hu _ hy₀ ↦ hop.duhemOperator_mem_of_isOpen hD hf₁ hf₂ hu hy₀)
    (fun _ hu _ hy₀ _ hT ↦ clockwiseStorage_sub_le_integral_on
      hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hu hy₀ hT)

/-- **Clockwise input-output dynamics on `D` under `∀ τ, 0 ≤ τ * fAn τ`.** -/
theorem isDuhemClockwiseOn_of_sector
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    (hsec : ∀ τ : ℝ, 0 ≤ τ * fAn τ) : IsDuhemClockwiseOn D f₁ f₂ :=
  isDuhemClockwiseOn_of_integral_anhysteresis_nonneg hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd
    (integral_nonneg_of_sector hsec)

/-- **Clockwise input-output dynamics on `D` when `fAn` is monotone and `fAn 0 = 0`.** -/
theorem isDuhemClockwiseOn_of_monotone
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    (hmono : Monotone fAn) (h0 : fAn 0 = 0) : IsDuhemClockwiseOn D f₁ f₂ :=
  isDuhemClockwiseOn_of_sector hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd (sector_of_monotone hmono h0)

/-- Global nonnegativity of `clockwiseStorage` under `∀ ξ, 0 ≤ ∫ τ in 0..ξ, fAn τ`. -/
theorem clockwiseStorage_nonneg_of_integral_anhysteresis_nonneg
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cd : ContDiff ℝ 1 Λ)
    (hint : ∀ ξ : ℝ, 0 ≤ ∫ τ in (0 : ℝ)..ξ, fAn τ) (p : ℝ × ℝ) :
    0 ≤ clockwiseStorage f₁ f₂ fAn Λ p :=
  (clockwiseStorage_nonneg_iff_integral_anhysteresis_nonneg
    hf₁ hf₂ hop hAn hsign hΛ hΛ_cd).mpr hint p

/-- Global nonnegativity of `clockwiseStorage` under `∀ τ, 0 ≤ τ * fAn τ`. -/
theorem clockwiseStorage_nonneg_of_sector
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cd : ContDiff ℝ 1 Λ)
    (hsec : ∀ τ : ℝ, 0 ≤ τ * fAn τ) (p : ℝ × ℝ) : 0 ≤ clockwiseStorage f₁ f₂ fAn Λ p :=
  clockwiseStorage_nonneg_of_integral_anhysteresis_nonneg hf₁ hf₂ hop hAn hsign hΛ hΛ_cd
    (integral_nonneg_of_sector hsec) p

/-- Global nonnegativity of `clockwiseStorage` when `fAn` is monotone and `fAn 0 = 0`. -/
theorem clockwiseStorage_nonneg_of_monotone
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cd : ContDiff ℝ 1 Λ)
    (hmono : Monotone fAn) (h0 : fAn 0 = 0) (p : ℝ × ℝ) : 0 ≤ clockwiseStorage f₁ f₂ fAn Λ p :=
  clockwiseStorage_nonneg_of_sector hf₁ hf₂ hop hAn hsign hΛ hΛ_cd (sector_of_monotone hmono h0) p

/-- **Global clockwise input-output dynamics under `∀ ξ, 0 ≤ ∫ τ in 0..ξ, fAn τ`.** -/
theorem isDuhemClockwise_of_integral_anhysteresis_nonneg
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cd : ContDiff ℝ 1 Λ)
    (hint : ∀ ξ : ℝ, 0 ≤ ∫ τ in (0 : ℝ)..ξ, fAn τ) : IsDuhemClockwise f₁ f₂ :=
  isDuhemClockwise_of_storage
    (clockwiseStorage_nonneg_of_integral_anhysteresis_nonneg hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hint)
    (fun _ hu y₀ _ hT ↦ clockwiseStorage_sub_le_integral hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hu y₀ hT)

/-- **Global clockwise input-output dynamics under `∀ τ, 0 ≤ τ * fAn τ`.** -/
theorem isDuhemClockwise_of_sector
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cd : ContDiff ℝ 1 Λ)
    (hsec : ∀ τ : ℝ, 0 ≤ τ * fAn τ) : IsDuhemClockwise f₁ f₂ :=
  isDuhemClockwise_of_integral_anhysteresis_nonneg hf₁ hf₂ hop hAn hsign hΛ hΛ_cd
    (integral_nonneg_of_sector hsec)

/-- **Global clockwise input-output dynamics when `fAn` is monotone and `fAn 0 = 0`.** -/
theorem isDuhemClockwise_of_monotone
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cd : ContDiff ℝ 1 Λ)
    (hmono : Monotone fAn) (h0 : fAn 0 = 0) : IsDuhemClockwise f₁ f₂ :=
  isDuhemClockwise_of_sector hf₁ hf₂ hop hAn hsign hΛ hΛ_cd (sector_of_monotone hmono h0)

/-- **Combined $C^1$ slope-separation sufficiency for global clockwise Duhem dynamics.** -/
theorem isDuhemClockwise_of_c1_conditions
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {ε : ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn) (hfAn : ContDiff ℝ 1 fAn)
    (hmono : Monotone fAn) (h0 : fAn 0 = 0)
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn) (hε : 0 < ε)
    (h₂ : ∀ σ ξ, fAn ξ < σ → deriv fAn ξ + ε < f₂ (σ, ξ))
    (h₁ : ∀ σ ξ, σ < fAn ξ → deriv fAn ξ + ε < f₁ (σ, ξ)) : IsDuhemClockwise f₁ f₂ := by
  obtain ⟨Λ, hΛ_cd, hΛ, _⟩ := exists_isIntersectingFunction_c1 hf₁ hf₂ hop hAn hfAn hε h₂ h₁
  exact isDuhemClockwise_of_monotone hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hmono h0

/-- **Clockwise input-output dynamics of the exponential Duhem benchmark model.** -/
theorem isDuhemClockwise_expDuhem : IsDuhemClockwise expDuhemF1 expDuhemF2 := by
  obtain ⟨Λ, hΛ_cd, hΛ, _⟩ := exists_isIntersectingFunction_c1_expDuhem
  refine isDuhemClockwise_of_monotone contDiff_expDuhemF1 contDiff_expDuhemF2
    hasGlobalDuhemOperator_expDuhem isAnhysteresisFunction_expDuhem
    hasClockwiseDirectionSign_expDuhem hΛ hΛ_cd strictMono_expDuhemAnhysteresis.monotone ?_
  rw [expDuhemAnhysteresis_def, mul_zero]

/-! #### Standing-assumption counterexample when `fAn 0 = 0` holds without sector `[0, ∞)` -/

/-- First slope field `f₁(σ, ξ) = 1 - (σ + ξ)` of the non-sector counterexample. -/
def nonSectorCounterexampleF1 (p : ℝ × ℝ) : ℝ := 1 - (p.1 + p.2)

/-- Second slope field `f₂(σ, ξ) = 1 + (σ + ξ)` of the non-sector counterexample. -/
def nonSectorCounterexampleF2 (p : ℝ × ℝ) : ℝ := 1 + (p.1 + p.2)

/-- Closed-form intersecting function for `(nonSectorCounterexampleF1, nonSectorCounterexampleF2)`
with `fAn(ξ) = -ξ`. -/
noncomputable def nonSectorCounterexampleLambda (p : ℝ × ℝ) : ℝ :=
  if -p.2 ≤ p.1 then p.2 - Real.log (1 + (p.1 + p.2) / 2)
  else p.2 + Real.log (1 - (p.1 + p.2) / 2)

theorem nonSectorCounterexampleF1_def (p : ℝ × ℝ) :
    nonSectorCounterexampleF1 p = 1 - (p.1 + p.2) := rfl

theorem nonSectorCounterexampleF2_def (p : ℝ × ℝ) :
    nonSectorCounterexampleF2 p = 1 + (p.1 + p.2) := rfl

theorem nonSectorCounterexampleLambda_def (p : ℝ × ℝ) :
    nonSectorCounterexampleLambda p =
      if -p.2 ≤ p.1 then p.2 - Real.log (1 + (p.1 + p.2) / 2)
      else p.2 + Real.log (1 - (p.1 + p.2) / 2) := rfl

private lemma contDiff_nonSectorF1 : ContDiff ℝ 1 nonSectorCounterexampleF1 :=
  contDiff_const.sub (contDiff_fst.add contDiff_snd)

private lemma contDiff_nonSectorF2 : ContDiff ℝ 1 nonSectorCounterexampleF2 :=
  contDiff_const.add (contDiff_fst.add contDiff_snd)

private lemma hasGlobalDuhemOperator_nonSector :
    HasGlobalDuhemOperator nonSectorCounterexampleF1 nonSectorCounterexampleF2 :=
  hasGlobalDuhemOperator_of_oneSidedLipschitz (l₁ := fun _ ↦ 1) (l₂ := fun _ ↦ 1)
    contDiff_nonSectorF1 contDiff_nonSectorF2 continuous_const continuous_const
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
    (fun _ _ _ ↦ by simp only [nonSectorCounterexampleF1_def]; nlinarith)
    (fun _ _ _ ↦ by simp only [nonSectorCounterexampleF2_def]; nlinarith)

private lemma isAnhysteresisFunction_nonSector :
    IsAnhysteresisFunction (duhemF nonSectorCounterexampleF1 nonSectorCounterexampleF2)
      (fun ξ ↦ -ξ) := by
  rw [isAnhysteresisFunction_iff]; intro σ ξ
  rw [duhemF_def, nonSectorCounterexampleF1_def, nonSectorCounterexampleF2_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma hasClockwiseDirectionSign_nonSector :
    HasClockwiseDirectionSign (duhemF nonSectorCounterexampleF1 nonSectorCounterexampleF2)
      (fun ξ ↦ -ξ) := by
  rw [hasClockwiseDirectionSign_iff]; intro σ ξ
  rw [duhemF_def, nonSectorCounterexampleF1_def, nonSectorCounterexampleF2_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma traversingFunction_nonSectorLambda (σ ξ : ℝ) :
    traversingFunction nonSectorCounterexampleF1 nonSectorCounterexampleF2
      (nonSectorCounterexampleLambda (σ, ξ)) σ ξ = -nonSectorCounterexampleLambda (σ, ξ) := by
  by_cases hle : -ξ ≤ σ
  · have hlog_nn : 0 ≤ Real.log (1 + (σ + ξ) / 2) := Real.log_nonneg (by linarith)
    let τ : ℝ := ξ - Real.log (1 + (σ + ξ) / 2)
    have hΛ_eq : nonSectorCounterexampleLambda (σ, ξ) = τ := ite_eq_left hle
    let x₂ : ℝ → ℝ := fun s ↦ -s - 2 + (2 + σ + ξ) * Real.exp (s - ξ)
    have hx₂_d : ∀ s, HasDerivAt x₂ (nonSectorCounterexampleF2 (x₂ s, s)) s := fun s ↦
      ((((hasDerivAt_id s).neg.sub_const 2).add
        (((hasDerivAt_id s).sub_const ξ).exp.const_mul (2 + σ + ξ)))).congr_deriv
        (by dsimp only [nonSectorCounterexampleF2, x₂, id]; ring)
    have hx₂_c : Continuous x₂ := by fun_prop
    have hx₂_br : IsTraversingBranchOn nonSectorCounterexampleF2 σ ξ (uIcc ξ τ) x₂ :=
      ⟨hx₂_c.continuousOn, fun r _ ↦ by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hx₂_d s)
          ((Continuous.comp (f := fun s : ℝ ↦ (x₂ s, s)) contDiff_nonSectorF2.continuous
            (hx₂_c.prodMk continuous_id)).intervalIntegrable ξ r)
        have hx₂_0 : x₂ ξ = σ := by dsimp only [x₂]; rw [sub_self, Real.exp_zero]; ring
        linarith⟩
    rw [hΛ_eq, traversingFunction_of_le _ _ (by dsimp only [τ]; linarith),
      traversingBranch_eq_of_isTraversingBranchOn isOpen_univ contDiff_nonSectorF2.contDiffOn
        hx₂_br (fun _ _ ↦ trivial) τ right_mem_uIcc]
    dsimp only [x₂, τ]
    rw [show ξ - Real.log (1 + (σ + ξ) / 2) - ξ = -Real.log (1 + (σ + ξ) / 2) by ring,
      Real.exp_neg, Real.exp_log (by linarith),
      show (1 + (σ + ξ) / 2)⁻¹ = 2 / (2 + σ + ξ) by field_simp; ring,
      mul_div_cancel₀ _ (by linarith : 2 + σ + ξ ≠ 0)]
    ring
  · have hlt : σ < -ξ := not_le.mp hle
    have hlog_pos : 0 < Real.log (1 - (σ + ξ) / 2) := Real.log_pos (by linarith)
    let τ : ℝ := ξ + Real.log (1 - (σ + ξ) / 2)
    have hΛ_eq : nonSectorCounterexampleLambda (σ, ξ) = τ := ite_eq_right hle
    let x₁ : ℝ → ℝ := fun s ↦ -s + 2 - (2 - (σ + ξ)) * Real.exp (ξ - s)
    have hx₁_d : ∀ s, HasDerivAt x₁ (nonSectorCounterexampleF1 (x₁ s, s)) s := fun s ↦
      ((((hasDerivAt_id s).neg.add_const 2).sub
        (((hasDerivAt_id s).const_sub ξ).exp.const_mul (2 - (σ + ξ))))).congr_deriv
        (by dsimp only [nonSectorCounterexampleF1, x₁, id]; ring)
    have hx₁_c : Continuous x₁ := by fun_prop
    have hx₁_br : IsTraversingBranchOn nonSectorCounterexampleF1 σ ξ (uIcc ξ τ) x₁ :=
      ⟨hx₁_c.continuousOn, fun r _ ↦ by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hx₁_d s)
          ((Continuous.comp (f := fun s : ℝ ↦ (x₁ s, s)) contDiff_nonSectorF1.continuous
            (hx₁_c.prodMk continuous_id)).intervalIntegrable ξ r)
        have hx₁_0 : x₁ ξ = σ := by dsimp only [x₁]; rw [sub_self, Real.exp_zero]; ring
        linarith⟩
    rw [hΛ_eq, traversingFunction_of_ge _ _ (by dsimp only [τ]; linarith),
      traversingBranch_eq_of_isTraversingBranchOn isOpen_univ contDiff_nonSectorF1.contDiffOn
        hx₁_br (fun _ _ ↦ trivial) τ right_mem_uIcc]
    dsimp only [x₁, τ]
    rw [show ξ - (ξ + Real.log (1 - (σ + ξ) / 2)) = -Real.log (1 - (σ + ξ) / 2) by ring,
      Real.exp_neg, Real.exp_log (by linarith),
      show (1 - (σ + ξ) / 2)⁻¹ = 2 / (2 - (σ + ξ)) by field_simp,
      mul_div_cancel₀ _ (by linarith : 2 - (σ + ξ) ≠ 0)]
    ring

/-- **Counterexample showing `fAn 0 = 0` alone is insufficient for `H_↻ ≥ 0` or clockwise I/O.** -/
theorem not_clockwiseStorage_nonneg_and_not_isDuhemClockwise_of_fAn_zero_only :
    ContDiff ℝ 1 nonSectorCounterexampleF1 ∧
    ContDiff ℝ 1 nonSectorCounterexampleF2 ∧
    ContDiff ℝ 1 (duhemF nonSectorCounterexampleF1 nonSectorCounterexampleF2) ∧
    ContDiff ℝ 1 (duhemG nonSectorCounterexampleF1 nonSectorCounterexampleF2) ∧
    HasGlobalDuhemOperator nonSectorCounterexampleF1 nonSectorCounterexampleF2 ∧
    IsAnhysteresisFunction (duhemF nonSectorCounterexampleF1 nonSectorCounterexampleF2)
      (fun ξ ↦ -ξ) ∧
    (fun ξ : ℝ ↦ -ξ) 0 = 0 ∧
    HasClockwiseDirectionSign (duhemF nonSectorCounterexampleF1 nonSectorCounterexampleF2)
      (fun ξ ↦ -ξ) ∧
    ContDiff ℝ 1 nonSectorCounterexampleLambda ∧
    IsIntersectingFunction nonSectorCounterexampleF1 nonSectorCounterexampleF2
      (fun ξ ↦ -ξ) nonSectorCounterexampleLambda ∧
    clockwiseStorage nonSectorCounterexampleF1 nonSectorCounterexampleF2
      (fun ξ ↦ -ξ) nonSectorCounterexampleLambda (-1, 1) = -1 / 2 ∧
    ¬ (∀ p, 0 ≤ clockwiseStorage nonSectorCounterexampleF1 nonSectorCounterexampleF2
      (fun ξ ↦ -ξ) nonSectorCounterexampleLambda p) ∧
    ¬ IsDuhemClockwise nonSectorCounterexampleF1 nonSectorCounterexampleF2 := by
  obtain ⟨hF_cd, hG_cd⟩ := contDiff_duhemF_and_duhemG_iff.mpr
    ⟨contDiff_nonSectorF1, contDiff_nonSectorF2⟩
  have hfAn_cd : ContDiff ℝ 1 (fun ξ : ℝ ↦ -ξ) := contDiff_id.neg
  have hderiv_neg : ∀ ξ : ℝ, deriv (fun r : ℝ ↦ -r) ξ = -1 := fun ξ ↦ (hasDerivAt_id ξ).neg.deriv
  have h₂_sep : ∀ σ ξ, -ξ < σ → deriv (fun r : ℝ ↦ -r) ξ + 1 <
      nonSectorCounterexampleF2 (σ, ξ) := fun σ ξ h ↦ by
    rw [hderiv_neg ξ, nonSectorCounterexampleF2_def]; linarith
  have h₁_sep : ∀ σ ξ, σ < -ξ → deriv (fun r : ℝ ↦ -r) ξ + 1 <
      nonSectorCounterexampleF1 (σ, ξ) := fun σ ξ h ↦ by
    rw [hderiv_neg ξ, nonSectorCounterexampleF1_def]; linarith
  obtain ⟨Λ₀, hΛ₀_cd, hΛ₀_int, _⟩ := exists_isIntersectingFunction_c1
    contDiff_nonSectorF1 contDiff_nonSectorF2 hasGlobalDuhemOperator_nonSector
    isAnhysteresisFunction_nonSector hfAn_cd zero_lt_one h₂_sep h₁_sep
  have hΛ_eq : nonSectorCounterexampleLambda = Λ₀ := by
    ext ⟨σ, ξ⟩
    exact (existsUnique_intersectingPoint_of_c1_conditions contDiff_nonSectorF1
      contDiff_nonSectorF2 hasGlobalDuhemOperator_nonSector hfAn_cd zero_lt_one h₂_sep h₁_sep σ
      ξ).unique (traversingFunction_nonSectorLambda σ ξ)
      (((isIntersectingFunction_iff _ _ _ _).mp hΛ₀_int).1 σ ξ)
  have hΛ_cd : ContDiff ℝ 1 nonSectorCounterexampleLambda := hΛ_eq ▸ hΛ₀_cd
  have hΛ_int : IsIntersectingFunction nonSectorCounterexampleF1 nonSectorCounterexampleF2
      (fun ξ ↦ -ξ) nonSectorCounterexampleLambda := hΛ_eq ▸ hΛ₀_int
  have hH_val : clockwiseStorage nonSectorCounterexampleF1 nonSectorCounterexampleF2
      (fun ξ ↦ -ξ) nonSectorCounterexampleLambda (-1, 1) = -1 / 2 := by
    have hcurve := clockwiseStorage_anhysteresis hΛ_int hΛ_cd.continuous 1
    have hftc : ∫ τ in (0 : ℝ)..1, (-τ) = -1 / 2 := by
      have hd : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ ↦ -(r ^ 2 / 2)) (-τ) τ :=
        fun τ _ ↦ (((hasDerivAt_pow 2 τ).div_const 2).neg).congr_deriv (by ring)
      have hii : IntervalIntegrable (fun τ : ℝ ↦ -τ) volume 0 1 :=
        continuous_id.neg.intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii]; norm_num
    simpa only [hftc] using hcurve
  refine ⟨contDiff_nonSectorF1, contDiff_nonSectorF2, hF_cd, hG_cd,
    hasGlobalDuhemOperator_nonSector, isAnhysteresisFunction_nonSector, neg_zero,
    hasClockwiseDirectionSign_nonSector, hΛ_cd, hΛ_int, hH_val,
    fun hnn ↦ by linarith [hnn (-1, 1)], ?_⟩
  intro hcw
  have hu_c1 : IsC1OnNonneg (id : ℝ → ℝ) := (isC1OnNonneg_iff id).mpr contDiff_id.contDiffOn
  let y_sol : ℝ → ℝ := fun t ↦ -t + 2 - 2 * Real.exp (-t)
  have hy_d : ∀ t : ℝ, HasDerivAt y_sol (duhemSlope nonSectorCounterexampleF1
      nonSectorCounterexampleF2 (y_sol t) (id t) (deriv (id : ℝ → ℝ) t)) t := fun t ↦ by
    have hd : HasDerivAt y_sol (-1 - 2 * (Real.exp (-t) * -1)) t :=
      (((hasDerivAt_id t).neg.add_const 2).sub
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg |>.const_mul 2))
    refine hd.congr_deriv ?_
    rw [deriv_id, duhemSlope_of_nonneg _ _ _ _ zero_le_one, nonSectorCounterexampleF1_def]
    dsimp only [y_sol, id]; ring
  have hy_c1 : IsC1OnNonneg y_sol := (isC1OnNonneg_iff y_sol).mpr
    ((contDiff_id.neg.add contDiff_const).sub
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_id.neg))).contDiffOn
  have hy_eq : EqOn y_sol (duhemOperator nonSectorCounterexampleF1 nonSectorCounterexampleF2 id 0)
      (Set.Ici 0) :=
    eqOn_duhemOperator_of_isDuhemSolution isOpen_univ contDiff_nonSectorF1.contDiffOn
      contDiff_nonSectorF2.contDiffOn hu_c1.isACOnNonneg
      ⟨hy_c1.isACOnNonneg, by simp [y_sol], Eventually.of_forall hy_d⟩ (fun _ _ ↦ trivial)
  obtain ⟨C, hC⟩ := bot_lt_liminf_ereal_iff_exists_eventually_le.mp
    (((isClockwiseOn_iff _ _).mp ((isDuhemClockwise_iff _ _).mp hcw 0)) id hu_c1.isACOnNonneg)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hC
  let T : ℝ := max (max T₀ 6) (6 - C)
  have hT_ge₀ : T₀ ≤ T := (le_max_left T₀ 6).trans (le_max_left _ _)
  have hT_ge6 : 6 ≤ T := (le_max_right T₀ 6).trans (le_max_left _ _)
  have hT_geC : 6 - C ≤ T := le_max_right _ _
  have hT_nn : 0 ≤ T := by linarith
  have hC_le := hT₀ T hT_ge₀
  have h1 : IntervalIntegrable
      (fun t ↦ duhemOperator nonSectorCounterexampleF1 nonSectorCounterexampleF2 id 0 t *
        deriv (id : ℝ → ℝ) t) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT_nn]
    have hy_c : ContinuousOn
        (duhemOperator nonSectorCounterexampleF1 nonSectorCounterexampleF2 id 0) (Icc 0 T) :=
      (hy_c1.isACOnNonneg.continuousOn.congr fun _ ht ↦ (hy_eq ht).symm).mono Icc_subset_Ici_self
    have hdu : IntegrableOn (deriv (id : ℝ → ℝ)) (Icc 0 T) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT_nn).mp
        (hu_c1.isACOnNonneg.intervalIntegrable_deriv le_rfl hT_nn)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_c
    refine (hdu.norm.const_mul (max M 0)).mono'
      ((hy_c.aestronglyMeasurable measurableSet_Icc).mul hdu.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _)
  have h2 : IntervalIntegrable (fun t : ℝ ↦ 2 - t) volume 0 T :=
    (continuous_const.sub continuous_id).intervalIntegrable 0 T
  have hmono := intervalIntegral.integral_mono_on hT_nn h1 h2 fun t ht ↦ by
    rw [← hy_eq ht.1, deriv_id, mul_one]; dsimp only [y_sol]; linarith [Real.exp_pos (-t)]
  have hrhs : ∫ t in (0 : ℝ)..T, (2 - t) = 2 * T - T ^ 2 / 2 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun r : ℝ ↦ 2 * r - r ^ 2 / 2) (2 - t) t :=
      fun t _ ↦ (((hasDerivAt_id t).const_mul 2).sub
        ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd h2]; ring
  nlinarith

end NonnegativityAndClockwise

/-! ### Section 2: Available storage when `fAn = 0` -/

section AvailableStorage

private lemma clampedRamp_properties {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) {y₀ u₀ T : ℝ} (hp₀ : (y₀, u₀) ∈ D) (hT : 0 < T) :
    let u : ℝ → ℝ := fun t ↦ u₀ + (min t T / T) * (Λ (y₀, u₀) - u₀)
    IsACOnNonneg u ∧ u 0 = u₀ ∧
      -(∫ τ in (0 : ℝ)..T, duhemOperator f₁ f₂ u y₀ τ * deriv u τ) =
        clockwiseStorage f₁ f₂ (fun _ ↦ 0) Λ (y₀, u₀) := by
  intro u
  let c : ℝ := (Λ (y₀, u₀) - u₀) / T
  have hu_eq : ∀ t : ℝ, u t = u₀ + c * min t T := fun t ↦ by dsimp only [u, c]; ring
  have hu_lip : LipschitzWith (Real.nnabs c + 1) u := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [hu_eq x, hu_eq y, Real.dist_eq, show u₀ + c * min x T - (u₀ + c * min y T) =
      c * (min x T - min y T) by ring, abs_mul, ← Real.dist_eq]
    have hmin_lip : dist (min x T) (min y T) ≤ dist x y := by
      simpa using (LipschitzWith.id.min (LipschitzWith.const T)).dist_le_mul x y
    have hc_le : |c| ≤ (Real.nnabs c + 1 : NNReal) := by simp [NNReal.coe_add, Real.coe_nnabs]
    exact (mul_le_mul_of_nonneg_left hmin_lip (abs_nonneg c)).trans
      (mul_le_mul_of_nonneg_right hc_le dist_nonneg)
  have hu_ac : IsACOnNonneg u :=
    (isACOnNonneg_iff u).mpr fun _ _ ↦ hu_lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hu0 : u 0 = u₀ := by dsimp only [u]; rw [min_eq_left hT.le, zero_div, zero_mul, add_zero]
  have hp₀' : (y₀, u 0) ∈ D := hu0.symm ▸ hp₀
  have hy_tr : ∀ t ≥ 0, duhemOperator f₁ f₂ u y₀ t = traversingFunction f₁ f₂ (u t) y₀ u₀ := by
    have hmin_mono : Monotone (fun t : ℝ ↦ min t T) := fun _ _ hab ↦ min_le_min_right T hab
    rcases le_total 0 c with hc | hc
    · have hmono : MonotoneOn u (Set.Ici 0) := fun a _ b _ hab ↦ by
        rw [hu_eq a, hu_eq b]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hmin_mono hab) hc) u₀
      exact fun t ht ↦ by simpa only [hu0] using
        duhemOperator_eq_traversingFunction_of_monotoneOn hD hf₁ hf₂ hop hp₀' hu_ac hmono t ht
    · have hanti : AntitoneOn u (Set.Ici 0) := fun a _ b _ hab ↦ by
        rw [hu_eq a, hu_eq b]
        exact add_le_add_right (mul_le_mul_of_nonpos_left (hmin_mono hab) hc) u₀
      exact fun t ht ↦ by simpa only [hu0] using
        duhemOperator_eq_traversingFunction_of_antitoneOn hD hf₁ hf₂ hop hp₀' hu_ac hanti t ht
  have hae : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 T →
      duhemOperator f₁ f₂ u y₀ τ * deriv u τ = c * traversingFunction f₁ f₂ (u₀ + c * τ) y₀ u₀ := by
    rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc]
    refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hev : u =ᶠ[𝓝 τ] fun s ↦ u₀ + c * s := by
      filter_upwards [Iio_mem_nhds hτ.2] with s hs; rw [hu_eq s, min_eq_left (mem_Iio.mp hs).le]
    have hd : HasDerivAt u c τ :=
      (((hasDerivAt_id τ).const_mul c).const_add u₀ |>.congr_deriv
        (mul_one c)).congr_of_eventuallyEq hev
    rw [hy_tr τ hτ.1.le, hu_eq τ, min_eq_left hτ.2.le, hd.deriv, mul_comm]
  refine ⟨hu_ac, hu0, ?_⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_add_mul (fun r ↦ traversingFunction f₁ f₂ r y₀ u₀) c u₀]
  have hend : u₀ + c * T = Λ (y₀, u₀) := by dsimp only [c]; field_simp [hT.ne']; ring
  rw [mul_zero, add_zero, hend, clockwiseStorage_apply, intervalIntegral.integral_zero, zero_sub]

/-- **Attained available storage on an open domain `D` when `fAn = 0`.** -/
theorem isGreatest_availableStorageOn
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂)
    (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) (fun _ ↦ 0))
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) (fun _ ↦ 0))
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ (fun _ ↦ 0) Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {y₀ u₀ : ℝ} (hp₀ : (y₀, u₀) ∈ D) :
    IsGreatest
      { -(∫ τ in (0 : ℝ)..T, duhemOperator f₁ f₂ u y₀ τ * deriv u τ) |
        (u : ℝ → ℝ) (_ : IsACOnNonneg u) (_ : u 0 = u₀) (T : ℝ) (_ : 0 ≤ T) }
      (clockwiseStorage f₁ f₂ (fun _ ↦ 0) Λ (y₀, u₀)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hu_ac, hu0, hval⟩ := clampedRamp_properties (Λ := Λ) hD hf₁ hf₂ hop hp₀ zero_lt_one
    exact ⟨_, hu_ac, hu0, 1, zero_le_one, hval⟩
  · rintro _ ⟨u, hu_ac, rfl, T, hT, rfl⟩
    linarith [clockwiseStorage_sub_le_integral_on hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hu_ac hp₀ hT,
      clockwiseStorage_nonneg_on_of_sector hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd (fun _ ↦ by simp)
        (hop.duhemOperator_mem_of_isOpen hD hf₁ hf₂ hu_ac hp₀ T hT)]

/-- **Available storage identity `H_↻(y₀, u₀) = sSup ...` on `D` when `fAn = 0`.** -/
theorem clockwiseStorage_eq_sSup_availableStorageOn
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂)
    (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) (fun _ ↦ 0))
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) (fun _ ↦ 0))
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ (fun _ ↦ 0) Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {y₀ u₀ : ℝ} (hp₀ : (y₀, u₀) ∈ D) :
    clockwiseStorage f₁ f₂ (fun _ ↦ 0) Λ (y₀, u₀) =
      sSup { -(∫ τ in (0 : ℝ)..T, duhemOperator f₁ f₂ u y₀ τ * deriv u τ) |
        (u : ℝ → ℝ) (_ : IsACOnNonneg u) (_ : u 0 = u₀) (T : ℝ) (_ : 0 ≤ T) } :=
  (isGreatest_availableStorageOn hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hp₀).csSup_eq.symm

/-- **Attained fixed-horizon available storage at any `T > 0` on `D` when `fAn = 0`.** -/
theorem isGreatest_fixedHorizonStorageOn
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂)
    (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) (fun _ ↦ 0))
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) (fun _ ↦ 0))
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ (fun _ ↦ 0) Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {y₀ u₀ T : ℝ} (hp₀ : (y₀, u₀) ∈ D) (hT : 0 < T) :
    IsGreatest
      { -(∫ τ in (0 : ℝ)..T, duhemOperator f₁ f₂ u y₀ τ * deriv u τ) |
        (u : ℝ → ℝ) (_ : IsACOnNonneg u) (_ : u 0 = u₀) }
      (clockwiseStorage f₁ f₂ (fun _ ↦ 0) Λ (y₀, u₀)) := by
  refine ⟨?_, fun _ ⟨u, hu_ac, hu0, hEq⟩ ↦ hEq ▸
    (isGreatest_availableStorageOn hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hp₀).2
      ⟨u, hu_ac, hu0, T, hT.le, rfl⟩⟩
  obtain ⟨hu_ac, hu0, hval⟩ := clampedRamp_properties (Λ := Λ) hD hf₁ hf₂ hop hp₀ hT
  exact ⟨_, hu_ac, hu0, hval⟩

/-- **Fixed-horizon available storage identity `H_↻(y₀, u₀) = sSup ...` at any `T > 0` on `D` when
`fAn = 0`.** -/
theorem clockwiseStorage_eq_sSup_fixedHorizonStorageOn
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂)
    (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) (fun _ ↦ 0))
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) (fun _ ↦ 0))
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ (fun _ ↦ 0) Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {y₀ u₀ T : ℝ} (hp₀ : (y₀, u₀) ∈ D) (hT : 0 < T) :
    clockwiseStorage f₁ f₂ (fun _ ↦ 0) Λ (y₀, u₀) =
      sSup { -(∫ τ in (0 : ℝ)..T, duhemOperator f₁ f₂ u y₀ τ * deriv u τ) |
        (u : ℝ → ℝ) (_ : IsACOnNonneg u) (_ : u 0 = u₀) } :=
  (isGreatest_fixedHorizonStorageOn hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hp₀ hT).csSup_eq.symm

/-- **Global attained available storage on $\mathbb{R}^2$ when `fAn = 0`.** -/
theorem isGreatest_availableStorage
    {f₁ f₂ : ℝ × ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) (fun _ ↦ 0))
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) (fun _ ↦ 0))
    (hΛ : IsIntersectingFunction f₁ f₂ (fun _ ↦ 0) Λ) (hΛ_cd : ContDiff ℝ 1 Λ) (y₀ u₀ : ℝ) :
    IsGreatest
      { -(∫ τ in (0 : ℝ)..T, duhemOperator f₁ f₂ u y₀ τ * deriv u τ) |
        (u : ℝ → ℝ) (_ : IsACOnNonneg u) (_ : u 0 = u₀) (T : ℝ) (_ : 0 ≤ T) }
      (clockwiseStorage f₁ f₂ (fun _ ↦ 0) Λ (y₀, u₀)) :=
  isGreatest_availableStorageOn isOpen_univ hf₁.contDiffOn hf₂.contDiffOn
    ((hasDuhemOperatorOn_univ_iff f₁ f₂).mpr hop)
    ((isAnhysteresisFunctionOn_univ_iff _ _).mpr hAn)
    ((hasClockwiseDirectionSignOn_univ_iff _ _).mpr hsign)
    ((isIntersectingFunctionOn_univ_iff _ _ _ _).mpr hΛ) hΛ_cd.contDiffOn trivial

/-- **Global available storage identity `H_↻(y₀, u₀) = sSup ...` when `fAn = 0`.** -/
theorem clockwiseStorage_eq_sSup_availableStorage
    {f₁ f₂ : ℝ × ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) (fun _ ↦ 0))
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) (fun _ ↦ 0))
    (hΛ : IsIntersectingFunction f₁ f₂ (fun _ ↦ 0) Λ) (hΛ_cd : ContDiff ℝ 1 Λ) (y₀ u₀ : ℝ) :
    clockwiseStorage f₁ f₂ (fun _ ↦ 0) Λ (y₀, u₀) =
      sSup { -(∫ τ in (0 : ℝ)..T, duhemOperator f₁ f₂ u y₀ τ * deriv u τ) |
        (u : ℝ → ℝ) (_ : IsACOnNonneg u) (_ : u 0 = u₀) (T : ℝ) (_ : 0 ≤ T) } :=
  (isGreatest_availableStorage hf₁ hf₂ hop hAn hsign hΛ hΛ_cd y₀ u₀).csSup_eq.symm

/-- **Global attained fixed-horizon available storage at any `T > 0` when `fAn = 0`.** -/
theorem isGreatest_fixedHorizonStorage
    {f₁ f₂ : ℝ × ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) (fun _ ↦ 0))
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) (fun _ ↦ 0))
    (hΛ : IsIntersectingFunction f₁ f₂ (fun _ ↦ 0) Λ) (hΛ_cd : ContDiff ℝ 1 Λ)
    (y₀ u₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    IsGreatest
      { -(∫ τ in (0 : ℝ)..T, duhemOperator f₁ f₂ u y₀ τ * deriv u τ) |
        (u : ℝ → ℝ) (_ : IsACOnNonneg u) (_ : u 0 = u₀) }
      (clockwiseStorage f₁ f₂ (fun _ ↦ 0) Λ (y₀, u₀)) :=
  isGreatest_fixedHorizonStorageOn isOpen_univ hf₁.contDiffOn hf₂.contDiffOn
    ((hasDuhemOperatorOn_univ_iff f₁ f₂).mpr hop)
    ((isAnhysteresisFunctionOn_univ_iff _ _).mpr hAn)
    ((hasClockwiseDirectionSignOn_univ_iff _ _).mpr hsign)
    ((isIntersectingFunctionOn_univ_iff _ _ _ _).mpr hΛ) hΛ_cd.contDiffOn trivial hT

/-- **Global fixed-horizon available storage identity `H_↻(y₀, u₀) = sSup ...` at any `T > 0` when
`fAn = 0`.** -/
theorem clockwiseStorage_eq_sSup_fixedHorizonStorage
    {f₁ f₂ : ℝ × ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) (fun _ ↦ 0))
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) (fun _ ↦ 0))
    (hΛ : IsIntersectingFunction f₁ f₂ (fun _ ↦ 0) Λ) (hΛ_cd : ContDiff ℝ 1 Λ)
    (y₀ u₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    clockwiseStorage f₁ f₂ (fun _ ↦ 0) Λ (y₀, u₀) =
      sSup { -(∫ τ in (0 : ℝ)..T, duhemOperator f₁ f₂ u y₀ τ * deriv u τ) |
        (u : ℝ → ℝ) (_ : IsACOnNonneg u) (_ : u 0 = u₀) } :=
  (isGreatest_fixedHorizonStorage hf₁ hf₂ hop hAn hsign hΛ hΛ_cd y₀ u₀ hT).csSup_eq.symm

end AvailableStorage

/-! ### Section 3: Specializations to the saturated Dahl friction model (`r = 1`) -/

section DahlAvailableStorage

/-- **Attained available storage of the `r = 1` Dahl friction operator on `(-F_c, F_c) × ℝ`.**
For `0 < ρ`, `0 < Fc`, and `(y₀, u₀) ∈ dahlDomain Fc`, the closed-form logarithmic storage
`dahlStorage ρ Fc (y₀, u₀)` is the attained maximum extracted work `-∫_0^T y(τ) u'(τ) dτ` over all
inputs `u ∈ AC([0, ∞))` with `u(0) = u₀` and horizons `T ≥ 0`. -/
theorem isGreatest_availableStorageOn_dahl {ρ Fc y₀ u₀ : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc)
    (hp₀ : (y₀, u₀) ∈ dahlDomain Fc) :
    IsGreatest
      { -(∫ τ in (0 : ℝ)..T,
          duhemOperator (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) u y₀ τ * deriv u τ) |
        (u : ℝ → ℝ) (_ : IsACOnNonneg u) (_ : u 0 = u₀) (T : ℝ) (_ : 0 ≤ T) }
      (dahlStorage ρ Fc (y₀, u₀)) :=
  clockwiseStorage_dahl_eq hρ hFc hp₀ ▸ isGreatest_availableStorageOn (isOpen_dahlDomain Fc)
    (contDiff_dahlF1 le_rfl).contDiffOn (contDiff_dahlF2 le_rfl).contDiffOn
    (hasDuhemOperatorOn_dahlDomain hρ hFc) (isAnhysteresisFunctionOn_dahlDomain hρ hFc)
    (hasClockwiseDirectionSignOn_dahlDomain hρ hFc)
    (isIntersectingFunctionOn_dahlIntersecting hρ hFc) (contDiffOn_dahlIntersecting hρ hFc) hp₀

/-- **Available-storage supremum identity for the `r = 1` Dahl friction operator on
`(-F_c, F_c) × ℝ`.** -/
theorem dahlStorage_eq_sSup_availableStorageOn {ρ Fc y₀ u₀ : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc)
    (hp₀ : (y₀, u₀) ∈ dahlDomain Fc) :
    dahlStorage ρ Fc (y₀, u₀) =
      sSup { -(∫ τ in (0 : ℝ)..T,
          duhemOperator (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) u y₀ τ * deriv u τ) |
        (u : ℝ → ℝ) (_ : IsACOnNonneg u) (_ : u 0 = u₀) (T : ℝ) (_ : 0 ≤ T) } :=
  (isGreatest_availableStorageOn_dahl hρ hFc hp₀).csSup_eq.symm

/-- **Pointwise right-differentiability and dissipation of `dahlStorage` along `C¹` inputs on
`(-F_c, F_c) × ℝ` via the domain-restricted clockwise storage theorem.** -/
theorem hasDerivWithinAt_Ici_dahlStorage_le {ρ Fc : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc)
    {u : ℝ → ℝ} (hu : IsC1OnNonneg u) {y₀ : ℝ} (hy₀ : (y₀, u 0) ∈ dahlDomain Fc)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ d, HasDerivWithinAt
        (fun s ↦ dahlStorage ρ Fc (duhemOperator (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) u y₀ s, u s))
        d (Set.Ici t) t ∧
      d ≤ duhemOperator (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) u y₀ t * derivWithin u (Set.Ici 0) t := by
  obtain ⟨d, hd, hle⟩ := hasDerivWithinAt_Ici_clockwiseStorage_le_on (isOpen_dahlDomain Fc)
    (contDiff_dahlF1 le_rfl).contDiffOn (contDiff_dahlF2 le_rfl).contDiffOn
    (hasDuhemOperatorOn_dahlDomain hρ hFc) (isAnhysteresisFunctionOn_dahlDomain hρ hFc)
    (hasClockwiseDirectionSignOn_dahlDomain hρ hFc)
    (isIntersectingFunctionOn_dahlIntersecting hρ hFc) (contDiffOn_dahlIntersecting hρ hFc)
    hu hy₀ ht
  have hmem := (hasDuhemOperatorOn_dahlDomain hρ hFc).duhemOperator_mem_of_isOpen
    (isOpen_dahlDomain Fc) (contDiff_dahlF1 le_rfl).contDiffOn (contDiff_dahlF2 le_rfl).contDiffOn
    hu.isACOnNonneg hy₀
  exact ⟨d, hd.congr (fun s hs ↦ (clockwiseStorage_dahl_eq hρ hFc (hmem s (ht.trans hs))).symm)
    (clockwiseStorage_dahl_eq hρ hFc (hmem t ht)).symm, hle⟩

end DahlAvailableStorage

end Papers.arxiv_1201_2035

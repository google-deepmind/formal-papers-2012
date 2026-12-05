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

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Clockwise Duhem Storage Regularity and Directional Dissipativity

Joint $C^1$ regularity, exact directional dissipation, and almost-everywhere and one-sided
differentiability along Duhem trajectories of the clockwise storage function $H_{\circlearrowright}$
from Ruiyue Ouyang, Vincent Andrieu, and Bayu Jayawardhana, *On the Characterization of the Duhem
Hysteresis Operator with Clockwise Input-Output Dynamics* (`arXiv:1201.2035v2`, Systems & Control
Letters, 2013), formalized in Lean with standard axioms in `Papers.arxiv_1201_2035`. Because
inputs in the Carathéodory formulation belong to $AC([0, \infty))$, both almost-everywhere /
integral dissipation for $u \in AC([0, \infty))$ and everywhere right- and left-sided dissipation
for $u \in C^1([0, \infty))$ are established explicitly.

## Main declarations

* **Regularity of $(F, G)$ vs $(f_1, f_2)$ & automatic continuity of $f_{\mathrm{an}}$**:
  `contDiffOn_duhemF_and_duhemG_iff`, `contDiff_duhemF_and_duhemG_iff`,
  `IsAnhysteresisFunctionOn.continuous_of_hasClockwiseDirectionSignOn`,
  `IsAnhysteresisFunction.continuous_of_hasClockwiseDirectionSign`,
  `IsIntersectingFunctionOn.apply_anhysteresis`,
  `IsIntersectingFunction.apply_anhysteresis`,
  `clockwiseStorage_anhysteresis_on`, `clockwiseStorage_anhysteresis`,
  `clockwiseStorage_eq_integral_add_integral`.
* **Joint $C^1$ regularity & directional dissipation of $H_{\circlearrowright}$**:
  `contDiffOn_clockwiseStorage`, `contDiff_clockwiseStorage`,
  `fderiv_clockwiseStorage_duhemSlope_le_on`,
  `fderiv_clockwiseStorage_duhemSlope_eq_of_nonpos_on`,
  `fderiv_clockwiseStorage_duhemSlope_eq_of_nonneg_on`,
  `fderiv_clockwiseStorage_duhemSlope_lt_of_gt_pos_on`,
  `fderiv_clockwiseStorage_duhemSlope_lt_of_lt_neg_on`,
  `fderiv_clockwiseStorage_duhemSlope_le`.
* **Dissipativity along Duhem trajectories**:
  `hasDerivWithinAt_clockwiseStorage_le_on`,
  `isACOnNonneg_clockwiseStorage_on`, `ae_hasDerivAt_clockwiseStorage_le_on`,
  `clockwiseStorage_sub_le_integral_on`, `isC1OnNonneg_clockwiseStorage_on`,
  `hasDerivWithinAt_Ici_clockwiseStorage_le_on`,
  `hasDerivWithinAt_Iic_clockwiseStorage_le_on`,
  `isACOnNonneg_clockwiseStorage`, `ae_hasDerivAt_clockwiseStorage_le`,
  `clockwiseStorage_sub_le_integral`, `clockwiseStorage_dissipative_of_duhemFG`,
  `isC1OnNonneg_clockwiseStorage`, `hasDerivWithinAt_Ici_clockwiseStorage_le`,
  `hasDerivWithinAt_Iic_clockwiseStorage_le`,
  `tendsto_left_slope_clockwiseStorage_le`.

## Source correspondence

* Section 3.4 (`\label{storage_cw}`, Remark 1) and Appendix B.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1201_2035

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### Section 1: Regularity of `(F, G)` vs `(f₁, f₂)` and automatic continuity of `fAn` -/

section RegularityAndAnhysteresis

/-- On `D ⊆ ℝ²`, `duhemF f₁ f₂` and `duhemG f₁ f₂` are `C¹` iff `f₁` and `f₂` are `C¹`. -/
theorem contDiffOn_duhemF_and_duhemG_iff {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} :
    ContDiffOn ℝ 1 (duhemF f₁ f₂) D ∧ ContDiffOn ℝ 1 (duhemG f₁ f₂) D ↔
      ContDiffOn ℝ 1 f₁ D ∧ ContDiffOn ℝ 1 f₂ D :=
  ⟨fun ⟨hF, hG⟩ ↦ ⟨(hF.add hG).congr fun p _ ↦ (duhemF_add_duhemG f₁ f₂ p).symm,
      (hF.neg.add hG).congr fun p _ ↦ (neg_duhemF_add_duhemG f₁ f₂ p).symm⟩,
    fun ⟨hf₁, hf₂⟩ ↦ ⟨((hf₁.sub hf₂).div_const 2).congr fun p _ ↦ duhemF_def f₁ f₂ p,
      ((hf₁.add hf₂).div_const 2).congr fun p _ ↦ duhemG_def f₁ f₂ p⟩⟩

/-- Globally on `ℝ²`, `duhemF f₁ f₂` and `duhemG f₁ f₂` are `C¹` iff `f₁` and `f₂` are `C¹`. -/
theorem contDiff_duhemF_and_duhemG_iff {f₁ f₂ : ℝ × ℝ → ℝ} :
    ContDiff ℝ 1 (duhemF f₁ f₂) ∧ ContDiff ℝ 1 (duhemG f₁ f₂) ↔
      ContDiff ℝ 1 f₁ ∧ ContDiff ℝ 1 f₂ := by
  simp only [← contDiffOn_univ]; exact contDiffOn_duhemF_and_duhemG_iff

/-- **Automatic continuity of the anhysteresis function on an open domain.** -/
theorem IsAnhysteresisFunctionOn.continuous_of_hasClockwiseDirectionSignOn
    {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ}
    (hD : IsOpen D) (hF : ContinuousOn F D) (hAn : IsAnhysteresisFunctionOn D F fAn)
    (hsign : HasClockwiseDirectionSignOn D F fAn) : Continuous fAn := by
  rw [isAnhysteresisFunctionOn_iff] at hAn; rw [hasClockwiseDirectionSignOn_iff] at hsign
  rw [continuous_iff_continuousAt]; intro ξ₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hD (fAn ξ₀, ξ₀) (hAn.1 ξ₀)
  let η : ℝ := min (ε / 2) (r / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hr_pos)
  have hη_lt_ε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hη_lt_r : η < r := (min_le_right _ _).trans_lt (half_lt_self hr_pos)
  let σp : ℝ := fAn ξ₀ + η; let σm : ℝ := fAn ξ₀ - η
  have hpD : (σp, ξ₀) ∈ D := hr_ball (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simpa [σp, abs_of_pos hη_pos, hr_pos] using hη_lt_r)
  have hmD : (σm, ξ₀) ∈ D := hr_ball (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have habs : |σm - fAn ξ₀| = η := by simp [σm, abs_of_pos hη_pos]
    simpa [habs, hr_pos] using hη_lt_r)
  have hFp_neg : F (σp, ξ₀) < 0 := (hsign σp ξ₀ hpD).2 (by simp [σp, hη_pos])
  have hFm_pos : 0 < F (σm, ξ₀) := lt_of_le_of_ne ((hsign σm ξ₀ hmD).1 (by simp [σm, hη_pos.le]))
    fun h0 ↦ by linarith [(hAn.2 σm ξ₀ hmD).mp h0.symm, show σm = fAn ξ₀ - η from rfl]
  have hcp : ContinuousAt (fun ξ : ℝ ↦ F (σp, ξ)) ξ₀ :=
    (hF.continuousAt (hD.mem_nhds hpD)).comp (continuousAt_const.prodMk continuousAt_id)
  have hcm : ContinuousAt (fun ξ : ℝ ↦ F (σm, ξ)) ξ₀ :=
    (hF.continuousAt (hD.mem_nhds hmD)).comp (continuousAt_const.prodMk continuousAt_id)
  have hev : ∀ᶠ ξ : ℝ in 𝓝 ξ₀,
      (σp, ξ) ∈ D ∧ F (σp, ξ) < 0 ∧ (σm, ξ) ∈ D ∧ 0 < F (σm, ξ) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually (hD.mem_nhds hpD),
      hcp.eventually (Iio_mem_nhds hFp_neg),
      (continuousAt_const.prodMk continuousAt_id).eventually (hD.mem_nhds hmD),
      hcm.eventually (Ioi_mem_nhds hFm_pos)] with ξ h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
  obtain ⟨hpξD, hFpξ, hmξD, hFmξ⟩ := hδ hξ
  have hup : fAn ξ < σp := by by_contra! hge; linarith [(hsign σp ξ hpξD).1 hge]
  have hlo : σm ≤ fAn ξ := by by_contra! hlt; linarith [(hsign σm ξ hmξD).2 hlt]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [show σm = fAn ξ₀ - η from rfl], by linarith [show σp = fAn ξ₀ + η from rfl]⟩

/-- **Automatic continuity of a global anhysteresis function.** -/
theorem IsAnhysteresisFunction.continuous_of_hasClockwiseDirectionSign
    {F : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} (hF : Continuous F) (hAn : IsAnhysteresisFunction F fAn)
    (hsign : HasClockwiseDirectionSign F fAn) : Continuous fAn :=
  ((isAnhysteresisFunctionOn_univ_iff F fAn).mpr hAn).continuous_of_hasClockwiseDirectionSignOn
    isOpen_univ hF.continuousOn ((hasClockwiseDirectionSignOn_univ_iff F fAn).mpr hsign)

/-- Along the anhysteresis curve inside `D`, any continuous intersecting function satisfies
`Λ (fAn ξ, ξ) = ξ`. -/
theorem IsIntersectingFunctionOn.apply_anhysteresis
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cont : ContinuousOn Λ D)
    {ξ : ℝ} (hmem : (fAn ξ, ξ) ∈ D) : Λ (fAn ξ, ξ) = ξ := by
  rw [isIntersectingFunctionOn_iff] at hΛ
  have hc : ContinuousAt (fun σ : ℝ ↦ Λ (σ, ξ)) (fAn ξ) :=
    ContinuousAt.comp (f := fun σ : ℝ ↦ (σ, ξ))
      (hΛ_cont.continuousAt (hD.mem_nhds hmem)) (continuousAt_id.prodMk continuousAt_const)
  refine le_antisymm ((hΛ.2 (fAn ξ, ξ) hmem).1 le_rfl)
    (ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (fAn ξ)))) ?_)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      ((continuousAt_id.prodMk continuousAt_const).eventually (hD.mem_nhds hmem)),
    self_mem_nhdsWithin] with σ hσD hσ_lt using ((hΛ.2 (σ, ξ) hσD).2 hσ_lt).le

/-- Along a global anhysteresis curve, any continuous intersecting function satisfies
`Λ (fAn ξ, ξ) = ξ`. -/
theorem IsIntersectingFunction.apply_anhysteresis
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cont : Continuous Λ) (ξ : ℝ) :
    Λ (fAn ξ, ξ) = ξ :=
  ((isIntersectingFunctionOn_univ_iff f₁ f₂ fAn Λ).mpr hΛ).apply_anhysteresis
    isOpen_univ hΛ_cont.continuousOn trivial

/-- Evaluation of `clockwiseStorage` on the anhysteresis curve inside `D`. -/
theorem clockwiseStorage_anhysteresis_on
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cont : ContinuousOn Λ D)
    {ξ : ℝ} (hmem : (fAn ξ, ξ) ∈ D) :
    clockwiseStorage f₁ f₂ fAn Λ (fAn ξ, ξ) = ∫ τ in (0 : ℝ)..ξ, fAn τ := by
  rw [clockwiseStorage_apply, hΛ.apply_anhysteresis hD hΛ_cont hmem,
    intervalIntegral.integral_same, sub_zero]

/-- Evaluation of `clockwiseStorage` on a global anhysteresis curve. -/
theorem clockwiseStorage_anhysteresis
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cont : Continuous Λ) (ξ : ℝ) :
    clockwiseStorage f₁ f₂ fAn Λ (fAn ξ, ξ) = ∫ τ in (0 : ℝ)..ξ, fAn τ :=
  clockwiseStorage_anhysteresis_on isOpen_univ
    ((isIntersectingFunctionOn_univ_iff f₁ f₂ fAn Λ).mpr hΛ) hΛ_cont.continuousOn trivial

end RegularityAndAnhysteresis

/-! ### Section 2: Joint $C^1$ regularity and directional dissipation of `clockwiseStorage` -/

section ClockwiseStorageSmoothness

private noncomputable def branchFDerivTerm
    (f : ℝ × ℝ → ℝ) (Λ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  let I := -∫ τ in p.2..Λ p, deriv (fun s ↦ traversingBranch f τ s p.2) p.1
  I • ContinuousLinearMap.fst ℝ ℝ ℝ + (p.1 - f p * I) • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma branchFDerivTerm_apply (f : ℝ × ℝ → ℝ) (Λ : ℝ × ℝ → ℝ) (p v : ℝ × ℝ) :
    branchFDerivTerm f Λ p v =
      (-∫ τ in p.2..Λ p, deriv (fun s ↦ traversingBranch f τ s p.2) p.1) * v.1 +
        (p.1 - f p * (-∫ τ in p.2..Λ p, deriv (fun s ↦ traversingBranch f τ s p.2) p.1)) * v.2 :=
  rfl

private noncomputable def clockwiseStorageFDeriv
    (f₁ f₂ : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) (Λ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  @ite _ (fAn p.2 < p.1) (Classical.propDecidable _) (branchFDerivTerm f₂ Λ p)
    (@ite _ (p.1 < fAn p.2) (Classical.propDecidable _) (branchFDerivTerm f₁ Λ p)
      (p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- Splitting `clockwiseStorage` into the anhysteresis integral from `0` to `p.2` plus the
loop integral from `p.2` to `Λ p` along a continuous `fAn`. -/
theorem clockwiseStorage_eq_integral_add_integral
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hfAn : Continuous fAn) {p : ℝ × ℝ} (hp : p ∈ D) :
    clockwiseStorage f₁ f₂ fAn Λ p = (∫ τ in (0 : ℝ)..p.2, fAn τ) +
      ∫ τ in p.2..Λ p, (fAn τ - traversingFunction f₁ f₂ τ p.1 p.2) := by
  rw [clockwiseStorage_def, ← intervalIntegral.integral_add_adjacent_intervals
    (hfAn.intervalIntegrable 0 p.2) (hfAn.intervalIntegrable p.2 (Λ p)),
    intervalIntegral.integral_sub (hfAn.intervalIntegrable p.2 (Λ p))
      ((continuous_traversingFunction hD hf₁ hf₂ hop hp).intervalIntegrable p.2 (Λ p))]
  ring

private lemma hasDerivAt_integral_continuous {fAn : ℝ → ℝ} (hfAn : Continuous fAn) (x : ℝ) :
    HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..r, fAn τ) (fAn x) x :=
  intervalIntegral.integral_hasDerivAt_right (hfAn.intervalIntegrable 0 x)
    hfAn.stronglyMeasurable.stronglyMeasurableAtFilter hfAn.continuousAt

private lemma fderiv_traversingBranch_apply {f : ℝ × ℝ → ℝ} {τ σ ξ : ℝ}
    (hW : ContDiffAt ℝ 1 (fun r : ℝ × ℝ × ℝ ↦ traversingBranch f r.1 r.2.1 r.2.2) (τ, σ, ξ))
    (hdτ : HasDerivAt (fun s ↦ traversingBranch f s σ ξ) (f (traversingBranch f τ σ ξ, τ)) τ)
    (hdξ : deriv (fun r ↦ traversingBranch f τ σ r) ξ =
      -f (σ, ξ) * deriv (fun r ↦ traversingBranch f τ r ξ) σ) (a b c : ℝ) :
    fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ traversingBranch f r.1 r.2.1 r.2.2) (τ, σ, ξ) (a, b, c) =
      f (traversingBranch f τ σ ξ, τ) * a +
        deriv (fun r ↦ traversingBranch f τ r ξ) σ * (b - f (σ, ξ) * c) := by
  let W : ℝ × ℝ × ℝ → ℝ := fun r ↦ traversingBranch f r.1 r.2.1 r.2.2
  have hW_fd := (hW.differentiableAt one_ne_zero).hasFDerivAt
  set M := fderiv ℝ W (τ, σ, ξ)
  have hM₁ : M (1, 0, 0) = f (traversingBranch f τ σ ξ, τ) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, σ, ξ)) τ hW_fd
      ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ (σ, ξ)))).unique hdτ
  have hM₂ : M (0, 1, 0) = deriv (fun r ↦ traversingBranch f τ r ξ) σ :=
    (HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ ↦ (τ, r, ξ)) σ hW_fd
      ((hasDerivAt_const σ τ).prodMk ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ ξ)))).deriv.symm
  have hM₃ : M (0, 0, 1) = -f (σ, ξ) * deriv (fun r ↦ traversingBranch f τ r ξ) σ :=
    hdξ ▸ (HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ ↦ (τ, σ, r)) ξ hW_fd
      ((hasDerivAt_const ξ τ).prodMk ((hasDerivAt_const ξ σ).prodMk (hasDerivAt_id ξ)))).deriv.symm
  have hdecomp : ((a, b, c) : ℝ × ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      b • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hdecomp, M.map_add, M.map_add, M.map_smul, M.map_smul, M.map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, hM₁, hM₂, hM₃]; ring

private lemma deriv_traversingBranch_sigma_eq_fderiv {f : ℝ × ℝ → ℝ} {τ σ ξ : ℝ}
    (hW : ContDiffAt ℝ 1 (fun r : ℝ × ℝ × ℝ ↦ traversingBranch f r.1 r.2.1 r.2.2) (τ, σ, ξ)) :
    deriv (fun s ↦ traversingBranch f τ s ξ) σ =
      fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ traversingBranch f r.1 r.2.1 r.2.2) (τ, σ, ξ) (0, 1, 0) :=
  (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (τ, s, ξ)) σ
    (hW.differentiableAt one_ne_zero).hasFDerivAt
    ((hasDerivAt_const σ τ).prodMk ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ ξ)))).deriv

private lemma continuousOn_deriv_traversingBranch_sigma {f : ℝ × ℝ → ℝ} {σ ξ a b : ℝ}
    (hW : ∀ τ ∈ uIcc a b,
      ContDiffAt ℝ 1 (fun r : ℝ × ℝ × ℝ ↦ traversingBranch f r.1 r.2.1 r.2.2) (τ, σ, ξ)) :
    ContinuousOn (fun τ ↦ deriv (fun s ↦ traversingBranch f τ s ξ) σ) (uIcc a b) := by
  let W : ℝ × ℝ × ℝ → ℝ := fun r ↦ traversingBranch f r.1 r.2.1 r.2.2
  refine ContinuousOn.congr (f := fun τ ↦ fderiv ℝ W (τ, σ, ξ) ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
    (fun τ hτ ↦ ?_) (fun τ hτ ↦ deriv_traversingBranch_sigma_eq_fderiv (hW τ hτ))
  exact (ContinuousAt.comp (f := fun s : ℝ ↦ (s, σ, ξ))
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ), (0 : ℝ))).continuous.continuousAt.comp
      ((hW τ hτ).continuousAt_fderiv one_ne_zero)) (by fun_prop)).continuousWithinAt

private lemma hasFDerivAt_and_contDiffAt_clockwiseStorage_branch
    {D U : Set (ℝ × ℝ)} {f f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : IsOpen D) (hU : IsOpen U) (hUD : U ⊆ D) (hpU : p ∈ U)
    (hf : ContinuousOn f D) (hfAn : Continuous fAn) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    (hbr_cd : ∀ q ∈ U, ∀ τ ∈ uIcc q.2 (Λ q),
      ContDiffAt ℝ 1 (fun r : ℝ × ℝ × ℝ ↦ traversingBranch f r.1 r.2.1 r.2.2) (τ, q.1, q.2))
    (hbr_mem : ∀ τ ∈ uIcc p.2 (Λ p), (traversingBranch f τ p.1 p.2, τ) ∈ D)
    (heq_tr : ∀ q ∈ U, ∀ τ ∈ uIcc q.2 (Λ q),
      traversingFunction f₁ f₂ τ q.1 q.2 = traversingBranch f τ q.1 q.2)
    (hdτ : ∀ τ ∈ uIcc p.2 (Λ p),
      HasDerivAt (fun s ↦ traversingBranch f s p.1 p.2) (f (traversingBranch f τ p.1 p.2, τ)) τ)
    (hdξ : ∀ τ ∈ uIcc p.2 (Λ p), deriv (fun r ↦ traversingBranch f τ p.1 r) p.2 =
      -f p * deriv (fun r ↦ traversingBranch f τ r p.2) p.1)
    (hroot : traversingBranch f (Λ p) p.1 p.2 = fAn (Λ p)) :
    ContDiffAt ℝ 1 (clockwiseStorage f₁ f₂ fAn Λ) p ∧
    HasFDerivAt (clockwiseStorage f₁ f₂ fAn Λ) (branchFDerivTerm f Λ p) p := by
  let W : ℝ × ℝ × ℝ → ℝ := fun r ↦ traversingBranch f r.1 r.2.1 r.2.2
  let Δ : ℝ × ℝ → ℝ := fun q ↦ Λ q - q.2
  let γ : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun x ↦ (x.1.2 + Δ x.1 * x.2, x.1.1, x.1.2)
  let Φ : (ℝ × ℝ) → ℝ → ℝ := fun q u ↦ W (γ (q, u))
  have hτ_mem : ∀ q, ∀ u ∈ uIcc (0 : ℝ) 1, q.2 + Δ q * u ∈ uIcc q.2 (Λ q) := fun q u hu ↦ by
    rw [uIcc_of_le zero_le_one] at hu
    rcases le_total q.2 (Λ q) with hle | hle
    · rw [uIcc_of_le hle]; exact ⟨by nlinarith [hu.1], by dsimp only [Δ]; nlinarith [hu.2]⟩
    · rw [uIcc_of_ge hle]; exact ⟨by dsimp only [Δ]; nlinarith [hu.2], by nlinarith [hu.1]⟩
  have hγ_cd : ∀ q ∈ U, ∀ u : ℝ, ContDiffAt ℝ 1 γ (q, u) := fun q hq u ↦ by
    have hΛ_at := (hΛ_cd.contDiffAt (hD.mem_nhds (hUD hq))).comp (q, u) contDiffAt_fst
    exact (contDiffAt_fst.snd.add ((hΛ_at.sub contDiffAt_fst.snd).mul contDiffAt_snd)).prodMk
      (contDiffAt_fst.fst.prodMk contDiffAt_fst.snd)
  have hΦ_on : ContDiffOn ℝ 1 (Function.uncurry Φ) (U ×ˢ uIcc (0 : ℝ) 1) := fun x hx ↦
    (ContDiffAt.comp (g := W) (f := γ) x
      (hbr_cd x.1 hx.1 _ (hτ_mem x.1 x.2 hx.2)) (hγ_cd x.1 hx.1 x.2)).contDiffWithinAt
  let J : ℝ × ℝ → ℝ := fun q ↦ ∫ u in (0 : ℝ)..1, Φ q u
  have hJ_cd : ContDiffOn ℝ 1 J U := hΦ_on.parametric_intervalIntegral hU
  have hJ_fd : HasFDerivAt J (∫ u in (0 : ℝ)..1, fderiv ℝ (fun q ↦ Φ q u) p) p :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn (hU.mem_nhds hpU) hΦ_on
  have hP_cd : ContDiff ℝ 1 (fun r ↦ ∫ τ in (0 : ℝ)..r, fAn τ) :=
    contDiff_one_iff_fderiv.mpr
      ⟨fun r ↦ (hasDerivAt_integral_continuous hfAn r).hasFDerivAt.differentiableAt,
        Continuous.congr (hfAn.smul (continuous_const (y := ContinuousLinearMap.id ℝ ℝ))) fun r ↦ by
          rw [((hasDerivAt_integral_continuous hfAn r).hasFDerivAt).fderiv]; ext; simp⟩
  let A : ℝ × ℝ → ℝ := fun q ↦ ∫ τ in (0 : ℝ)..Λ q, fAn τ
  have heq_U : EqOn (clockwiseStorage f₁ f₂ fAn Λ) (fun q ↦ A q - Δ q * J q) U := fun q hq ↦ by
    dsimp only [A, J, Φ, W, γ]; rw [clockwiseStorage_def]; congr 1
    rw [intervalIntegral.integral_congr (heq_tr q hq), ← smul_eq_mul,
      intervalIntegral.smul_integral_comp_add_mul (fun s ↦ traversingBranch f s q.1 q.2) (Δ q) q.2]
    simp [Δ]
  have hH_cd_at : ContDiffAt ℝ 1 (clockwiseStorage f₁ f₂ fAn Λ) p :=
    (((hP_cd.comp_contDiffOn (hΛ_cd.mono hUD)).sub
      (((hΛ_cd.mono hUD).sub contDiffOn_snd).mul hJ_cd)).contDiffAt
        (hU.mem_nhds hpU)).congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hpU) heq_U)
  refine ⟨hH_cd_at, ?_⟩
  have hΛ_fd : HasFDerivAt Λ (fderiv ℝ Λ p) p :=
    ((hΛ_cd.contDiffAt (hD.mem_nhds (hUD hpU))).differentiableAt one_ne_zero).hasFDerivAt
  have hA_fd : HasFDerivAt A (fAn (Λ p) • fderiv ℝ Λ p) p :=
    HasDerivAt.comp_hasFDerivAt (f := Λ) p (hasDerivAt_integral_continuous hfAn (Λ p)) hΛ_fd
  have hΔ_fd : HasFDerivAt Δ (fderiv ℝ Λ p - ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hΛ_fd.sub (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have hH_fd₀ := (hA_fd.sub (hΔ_fd.mul hJ_fd)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU.mem_nhds hpU) heq_U)
  refine hH_fd₀.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  let Δ' : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ Λ p - ContinuousLinearMap.snd ℝ ℝ ℝ
  let τ : ℝ → ℝ := fun u ↦ p.2 + Δ p * u
  let w : ℝ → ℝ := fun s ↦ traversingBranch f s p.1 p.2
  let S : ℝ → ℝ := fun s ↦ deriv (fun r ↦ traversingBranch f s r p.2) p.1
  have hτ_cont : Continuous τ := by fun_prop
  have hw_cont : ContinuousOn w (uIcc p.2 (Λ p)) :=
    fun s hs ↦ (hdτ s hs).continuousAt.continuousWithinAt
  have hfw_cont : ContinuousOn (fun s ↦ f (w s, s)) (uIcc p.2 (Λ p)) :=
    hf.comp (hw_cont.prodMk continuousOn_id) hbr_mem
  have hS_cont : ContinuousOn S (uIcc p.2 (Λ p)) :=
    continuousOn_deriv_traversingBranch_sigma (hbr_cd p hpU)
  have hΦ'_clm : ∀ u ∈ uIcc (0 : ℝ) 1, fderiv ℝ (fun q ↦ Φ q u) p =
      f (w (τ u), τ u) • (ContinuousLinearMap.snd ℝ ℝ ℝ + u • Δ') +
        S (τ u) • (ContinuousLinearMap.fst ℝ ℝ ℝ - f p • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    intro u hu
    have hτu := hτ_mem p u hu
    have hW_fd := ((hbr_cd p hpU _ hτu).differentiableAt one_ne_zero).hasFDerivAt
    have hin_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.2 + Δ q * u, q.1, q.2))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ + u • Δ').prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).add (hΔ_fd.mul_const u)).prodMk
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).prodMk
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)))
    have hcomp_fd : HasFDerivAt (fun q ↦ Φ q u) ((fderiv ℝ W (τ u, p.1, p.2)).comp _) p :=
      HasFDerivAt.comp (g := W) (f := fun q : ℝ × ℝ ↦ (q.2 + Δ q * u, q.1, q.2)) p hW_fd hin_fd
    refine ContinuousLinearMap.ext fun z ↦ ?_
    rw [hcomp_fd.fderiv, ContinuousLinearMap.comp_apply]
    exact fderiv_traversingBranch_apply (hbr_cd p hpU _ hτu) (hdτ _ hτu) (hdξ _ hτu)
      (z.2 + u * Δ' z) z.1 z.2
  have hΦ'_ii : IntervalIntegrable (fun u ↦ fderiv ℝ (fun q ↦ Φ q u) p) volume 0 1 :=
    (ContinuousOn.congr (((hfw_cont.comp hτ_cont.continuousOn (hτ_mem p)).smul
        (continuousOn_const.add (continuousOn_id.smul continuousOn_const))).add
      ((hS_cont.comp hτ_cont.continuousOn (hτ_mem p)).smul continuousOn_const))
        hΦ'_clm).intervalIntegrable
  have happly_int : (∫ u in (0 : ℝ)..1, fderiv ℝ (fun q ↦ Φ q u) p) v =
      ∫ u in (0 : ℝ)..1, (f (w (τ u), τ u) * (v.2 + u * Δ' v) + S (τ u) * (v.1 - f p * v.2)) := by
    have hcomm := (ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm hΦ'_ii
    change (∫ u in (0 : ℝ)..1, (fderiv ℝ (fun q ↦ Φ q u) p) v) =
      (∫ u in (0 : ℝ)..1, fderiv ℝ (fun q ↦ Φ q u) p) v at hcomm
    rw [← hcomm]
    exact intervalIntegral.integral_congr fun u hu ↦ by rw [hΦ'_clm u hu]; rfl
  let ψ : ℝ → ℝ := fun u ↦ (v.2 + u * Δ' v) * w (τ u)
  let ψ' : ℝ → ℝ := fun u ↦ Δ' v * w (τ u) + (v.2 + u * Δ' v) * (f (w (τ u), τ u) * Δ p)
  let g₂ : ℝ → ℝ := fun u ↦ (v.1 - f p * v.2) * (Δ p * S (τ u))
  have hψ_deriv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' u) u := fun u hu ↦
    (((hasDerivAt_id u).mul_const (Δ' v)).const_add v.2 |>.congr_deriv (one_mul _)).mul
      ((hdτ (τ u) (hτ_mem p u hu)).comp u
        (((hasDerivAt_id u).const_mul (Δ p)).const_add p.2 |>.congr_deriv (mul_one _)))
  have hψ'_ii : IntervalIntegrable ψ' volume 0 1 :=
    ((continuousOn_const.mul (hw_cont.comp hτ_cont.continuousOn (hτ_mem p))).add
      ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).mul
        ((hfw_cont.comp hτ_cont.continuousOn (hτ_mem p)).mul
          continuousOn_const))).intervalIntegrable
  have hg₂_ii : IntervalIntegrable g₂ volume 0 1 :=
    (continuousOn_const.mul
      (continuousOn_const.mul (hS_cont.comp hτ_cont.continuousOn (hτ_mem p)))).intervalIntegrable
  have hψ_int : ∫ u in (0 : ℝ)..1, ψ' u = fderiv ℝ Λ p v * fAn (Λ p) - v.2 * p.1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hψ'_ii]
    have hτ1 : τ 1 = Λ p := by dsimp only [τ, Δ]; ring
    have hτ0 : τ 0 = p.2 := by dsimp only [τ]; ring
    dsimp only [ψ, w]; rw [hτ1, hroot, hτ0, traversingBranch_self]
    change (v.2 + 1 * (fderiv ℝ Λ p v - v.2)) * fAn (Λ p) -
      (v.2 + 0 * (fderiv ℝ Λ p v - v.2)) * p.1 = _
    ring
  have hg₂_int : ∫ u in (0 : ℝ)..1, g₂ u = (v.1 - f p * v.2) * ∫ s in p.2..Λ p, S s := by
    dsimp only [g₂, τ]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← smul_eq_mul (a := Δ p), intervalIntegral.smul_integral_comp_add_mul S (Δ p) p.2]
    simp [Δ]
  have hJ_ii : IntervalIntegrable (fun u ↦ w (τ u)) volume 0 1 :=
    (hw_cont.comp hτ_cont.continuousOn (hτ_mem p)).intervalIntegrable
  have hsum_ii : IntervalIntegrable
      (fun u ↦ f (w (τ u), τ u) * (v.2 + u * Δ' v) + S (τ u) * (v.1 - f p * v.2)) volume 0 1 :=
    (((hfw_cont.comp hτ_cont.continuousOn (hτ_mem p)).mul
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const))).add
      ((hS_cont.comp hτ_cont.continuousOn (hτ_mem p)).mul continuousOn_const)).intervalIntegrable
  have hB_val : Δ p * ((∫ u in (0 : ℝ)..1, fderiv ℝ (fun q ↦ Φ q u) p) v) + J p * Δ' v =
      (fderiv ℝ Λ p v * fAn (Λ p) - v.2 * p.1) + (v.1 - f p * v.2) * ∫ s in p.2..Λ p, S s := by
    rw [happly_int, ← intervalIntegral.integral_const_mul]
    change (∫ u in (0 : ℝ)..1,
        Δ p * (f (w (τ u), τ u) * (v.2 + u * Δ' v) + S (τ u) * (v.1 - f p * v.2))) +
      (∫ u in (0 : ℝ)..1, w (τ u)) * Δ' v = _
    rw [← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add (hsum_ii.const_mul (Δ p)) (hJ_ii.mul_const (Δ' v)),
      show (fun u ↦ Δ p * (f (w (τ u), τ u) * (v.2 + u * Δ' v) + S (τ u) * (v.1 - f p * v.2)) +
          w (τ u) * Δ' v) = fun u ↦ ψ' u + g₂ u from funext fun u ↦ by dsimp only [ψ', g₂]; ring,
      intervalIntegral.integral_add hψ'_ii hg₂_ii, hψ_int, hg₂_int]
  rw [branchFDerivTerm_apply]
  change fAn (Λ p) * fderiv ℝ Λ p v -
    (Δ p * ((∫ u in (0 : ℝ)..1, fderiv ℝ (fun q ↦ Φ q u) p) v) + J p * Δ' v) = _
  rw [hB_val]; dsimp only [S]; ring

private lemma tendsto_branch_integral_zero_at_curve
    {f : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ} {ξ₀ : ℝ}
    (hW_cd : ContDiffAt ℝ 1 (fun r : ℝ × ℝ × ℝ ↦ traversingBranch f r.1 r.2.1 r.2.2)
      (ξ₀, fAn ξ₀, ξ₀))
    (hΛ_tend : Tendsto Λ (𝓝 (fAn ξ₀, ξ₀)) (𝓝 ξ₀)) :
    Tendsto (fun p : ℝ × ℝ ↦ -∫ τ in p.2..Λ p, deriv (fun s ↦ traversingBranch f τ s p.2) p.1)
      (𝓝 (fAn ξ₀, ξ₀)) (𝓝 0) := by
  let p₀ : ℝ × ℝ := (fAn ξ₀, ξ₀)
  let W : ℝ × ℝ × ℝ → ℝ := fun r ↦ traversingBranch f r.1 r.2.1 r.2.2
  obtain ⟨r, hr_pos, hr_cd⟩ := Metric.mem_nhds_iff.mp (hW_cd.eventually (by simp))
  let K : Set (ℝ × ℝ × ℝ) := Metric.closedBall (ξ₀, fAn ξ₀, ξ₀) (r / 2)
  have hK_sub : K ⊆ Metric.ball (ξ₀, fAn ξ₀, ξ₀) r :=
    Metric.closedBall_subset_ball (half_lt_self hr_pos)
  have hK_cont : ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ deriv (fun s ↦ W (x.1, s, x.2.2)) x.2.1) K :=
    ContinuousOn.congr (f := fun x ↦ fderiv ℝ W x ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
      (fun x hx ↦ ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ),
        (0 : ℝ))).continuous.continuousAt.comp
        ((hr_cd (hK_sub hx)).continuousAt_fderiv one_ne_zero)).continuousWithinAt)
      (fun x hx ↦ deriv_traversingBranch_sigma_eq_fderiv (hr_cd (hK_sub hx)))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (ξ₀, fAn ξ₀, ξ₀) (r / 2)).exists_bound_of_continuousOn
    hK_cont
  have hB_tend : Tendsto (fun p : ℝ × ℝ ↦ max M 0 * |Λ p - p.2|) (𝓝 p₀) (𝓝 0) := by
    simpa only [sub_self, abs_zero, mul_zero] using
      tendsto_const_nhds.mul ((hΛ_tend.sub continuousAt_snd.tendsto).abs)
  have ht0 : Tendsto (fun p : ℝ × ℝ ↦ |Λ p - ξ₀|) (𝓝 p₀) (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hΛ_tend.sub (tendsto_const_nhds (x := ξ₀))).abs
  refine squeeze_zero_norm' ?_ hB_tend
  filter_upwards [Metric.ball_mem_nhds p₀ (half_pos hr_pos),
    ht0.eventually (Iic_mem_nhds (half_pos hr_pos))] with p hp_ball hp_Λ
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp_ball
  rw [norm_neg]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
  have hτ_cc := uIoc_subset_uIcc hτ
  have hp1 : |p.1 - fAn ξ₀| ≤ r / 2 := ((le_max_left _ _).trans_lt hp_ball).le
  have hp2 : |p.2 - ξ₀| ≤ r / 2 := ((le_max_right _ _).trans_lt hp_ball).le
  have hτ_le : |τ - ξ₀| ≤ r / 2 := by
    rcases le_total p.2 (Λ p) with hle | hle
    · rw [uIcc_of_le hle] at hτ_cc; rw [abs_le] at hp2 hp_Λ ⊢
      exact ⟨by linarith [hτ_cc.1], by linarith [hτ_cc.2]⟩
    · rw [uIcc_of_ge hle] at hτ_cc; rw [abs_le] at hp2 hp_Λ ⊢
      exact ⟨by linarith [hτ_cc.1], by linarith [hτ_cc.2]⟩
  refine (hM (τ, p.1, p.2) ?_).trans (le_max_left M 0)
  rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le hτ_le (max_le hp1 hp2)

private lemma continuousAt_clockwiseStorageFDeriv_curve
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ} {ξ₀ : ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D) :
    ContinuousAt (clockwiseStorageFDeriv f₁ f₂ fAn Λ) (fAn ξ₀, ξ₀) := by
  let p₀ : ℝ × ℝ := (fAn ξ₀, ξ₀)
  have hp₀ : p₀ ∈ D := ((isAnhysteresisFunctionOn_iff D _ fAn).mp hAn).1 ξ₀
  have hΛ_tend : Tendsto Λ (𝓝 p₀) (𝓝 ξ₀) :=
    (hΛ.apply_anhysteresis hD hΛ_cd.continuousOn hp₀) ▸
      (hΛ_cd.continuousOn.continuousAt (hD.mem_nhds hp₀)).tendsto
  have hI₂ := tendsto_branch_integral_zero_at_curve
    (contDiffAt_traversingBranch_f2_of_le hD hf₁ hf₂ hop hp₀ le_rfl) hΛ_tend
  have hI₁ := tendsto_branch_integral_zero_at_curve
    (contDiffAt_traversingBranch_f1_of_ge hD hf₁ hf₂ hop hp₀ le_rfl) hΛ_tend
  have ht₂ : Tendsto (branchFDerivTerm f₂ Λ) (𝓝 p₀)
      (𝓝 (p₀.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    have ht := (hI₂.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      ((continuousAt_fst.tendsto.sub
        ((hf₂.continuousOn.continuousAt (hD.mem_nhds hp₀)).tendsto.mul hI₂)).smul_const
        (ContinuousLinearMap.snd ℝ ℝ ℝ))
    simp only [zero_smul, mul_zero, sub_zero, zero_add] at ht; exact ht
  have ht₁ : Tendsto (branchFDerivTerm f₁ Λ) (𝓝 p₀)
      (𝓝 (p₀.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    have ht := (hI₁.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      ((continuousAt_fst.tendsto.sub
        ((hf₁.continuousOn.continuousAt (hD.mem_nhds hp₀)).tendsto.mul hI₁)).smul_const
        (ContinuousLinearMap.snd ℝ ℝ ℝ))
    simp only [zero_smul, mul_zero, sub_zero, zero_add] at ht; exact ht
  have hp₀_val : clockwiseStorageFDeriv f₁ f₂ fAn Λ p₀ = p₀.1 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    simp [clockwiseStorageFDeriv, p₀]
  rw [ContinuousAt, hp₀_val, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ht₂ ε hε, Metric.tendsto_nhds.mp ht₁ ε hε,
    Metric.tendsto_nhds.mp (continuousAt_fst.tendsto.smul_const
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) ε hε] with p h₂ h₁ h₀
  dsimp only [clockwiseStorageFDeriv]; split_ifs <;> assumption

private lemma hasFDerivAt_clockwiseStorage_curve
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ} {ξ₀ : ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hfAn : Continuous fAn) (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ)
    (hΛ_cd : ContDiffOn ℝ 1 Λ D) :
    HasFDerivAt (clockwiseStorage f₁ f₂ fAn Λ)
      (clockwiseStorageFDeriv f₁ f₂ fAn Λ (fAn ξ₀, ξ₀)) (fAn ξ₀, ξ₀) := by
  let p₀ : ℝ × ℝ := (fAn ξ₀, ξ₀)
  have hp₀ : p₀ ∈ D := ((isAnhysteresisFunctionOn_iff D _ fAn).mp hAn).1 ξ₀
  have hΛ_p₀ : Λ p₀ = ξ₀ := hΛ.apply_anhysteresis hD hΛ_cd.continuousOn hp₀
  have hp₀_val : clockwiseStorageFDeriv f₁ f₂ fAn Λ p₀ = p₀.1 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    simp [clockwiseStorageFDeriv, p₀]
  rw [hp₀_val]
  have h₁ : HasFDerivAt (fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..p.2, fAn τ)
      (p₀.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ :=
    (HasDerivAt.comp_hasFDerivAt (f := Prod.snd) p₀ (hasDerivAt_integral_continuous hfAn ξ₀)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p₀))).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [p₀])
  let R : ℝ × ℝ → ℝ := fun p ↦ ∫ τ in p.2..Λ p, (fAn τ - traversingFunction f₁ f₂ τ p.1 p.2)
  have hR₀ : R p₀ = 0 := by simp [R, p₀, hΛ_p₀]
  have hR_o : R =o[𝓝 p₀] fun p ↦ p - p₀ := by
    obtain ⟨K, UΛ, hUΛ, hLipΛ⟩ := (hΛ_cd.contDiffAt (hD.mem_nhds hp₀)).exists_lipschitzOnWith
    rw [Asymptotics.isLittleO_iff]; intro c hc
    let η : ℝ := c / ((K : ℝ) + 1)
    have hη_pos : 0 < η := div_pos hc (by positivity)
    let Ψ : ℝ × ℝ × ℝ → ℝ := fun r ↦ fAn r.1 - traversingFunction f₁ f₂ r.1 r.2.1 r.2.2
    have hΨ_cont : ContinuousAt Ψ (ξ₀, fAn ξ₀, ξ₀) :=
      (hfAn.continuousAt.comp continuousAt_fst).sub
        (continuousAt_traversingFunction hD hf₁ hf₂ hop hp₀ ξ₀)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hΨ_cont η hη_pos
    have hΛ_tend : Tendsto Λ (𝓝 p₀) (𝓝 ξ₀) :=
      hΛ_p₀ ▸ (hΛ_cd.continuousOn.continuousAt (hD.mem_nhds hp₀)).tendsto
    have ht0 : Tendsto (fun p : ℝ × ℝ ↦ |Λ p - ξ₀|) (𝓝 p₀) (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hΛ_tend.sub (tendsto_const_nhds (x := ξ₀))).abs
    filter_upwards [hUΛ, Metric.ball_mem_nhds p₀ hδ_pos, ht0.eventually (Iio_mem_nhds hδ_pos)]
      with p hpUΛ hp_ball hp_Λ
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp_ball
    have hΨ_le : ∀ τ ∈ uIoc p.2 (Λ p), ‖Ψ (τ, p.1, p.2)‖ ≤ η := fun τ hτ ↦ by
      have hτ_cc := uIoc_subset_uIcc hτ
      have hp2_lt : |p.2 - ξ₀| < δ := (le_max_right _ _).trans_lt hp_ball
      have hτ_lt : |τ - ξ₀| < δ := by
        rcases le_total p.2 (Λ p) with hle | hle
        · rw [uIcc_of_le hle] at hτ_cc; rw [abs_lt] at hp2_lt hp_Λ ⊢
          exact ⟨by linarith [hτ_cc.1], by linarith [hτ_cc.2]⟩
        · rw [uIcc_of_ge hle] at hτ_cc; rw [abs_lt] at hp2_lt hp_Λ ⊢
          exact ⟨by linarith [hτ_cc.1], by linarith [hτ_cc.2]⟩
      have hdist : dist (τ, p.1, p.2) (ξ₀, fAn ξ₀, ξ₀) < δ := by
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt hτ_lt hp_ball
      have hlt := hδ hdist
      rw [show Ψ (ξ₀, fAn ξ₀, ξ₀) = 0 by simp [Ψ], dist_zero_right] at hlt
      exact hlt.le
    have hnorm_R : ‖R p‖ ≤ η * |Λ p - p.2| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hΨ_le
    have hΔ_le : |Λ p - p.2| ≤ ((K : ℝ) + 1) * ‖p - p₀‖ := by
      have hlip := hLipΛ.dist_le_mul p hpUΛ p₀ (mem_of_mem_nhds hUΛ)
      rw [hΛ_p₀, Real.dist_eq, dist_eq_norm] at hlip
      have hp2_le : |p.2 - ξ₀| ≤ ‖p - p₀‖ := by
        simpa [p₀, Real.norm_eq_abs] using norm_snd_le (p - p₀)
      have htri : |Λ p - p.2| ≤ |Λ p - ξ₀| + |p.2 - ξ₀| := by
        rw [show Λ p - p.2 = (Λ p - ξ₀) - (p.2 - ξ₀) by ring]; exact abs_sub _ _
      nlinarith
    calc ‖R p‖ ≤ η * |Λ p - p.2| := hnorm_R
      _ ≤ η * (((K : ℝ) + 1) * ‖p - p₀‖) := mul_le_mul_of_nonneg_left hΔ_le hη_pos.le
      _ = c * ‖p - p₀‖ := by dsimp only [η]; field_simp
  have h₂ : HasFDerivAt R (0 : ℝ × ℝ →L[ℝ] ℝ) p₀ := by
    rw [hasFDerivAt_iff_isLittleO]; simpa [hR₀] using hR_o
  have hsum : HasFDerivAt (clockwiseStorage f₁ f₂ fAn Λ)
      (p₀.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ :=
    ((h₁.add h₂).congr_fderiv (add_zero _)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hD.mem_nhds hp₀) fun p hpD ↦
        clockwiseStorage_eq_integral_add_integral hD hf₁ hf₂ hop hfAn hpD)
  exact hsum

private lemma hasFDerivAt_clockwiseStorage_on
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D) :
    (∀ p ∈ D, HasFDerivAt (clockwiseStorage f₁ f₂ fAn Λ)
      (clockwiseStorageFDeriv f₁ f₂ fAn Λ p) p) ∧
    ContinuousOn (clockwiseStorageFDeriv f₁ f₂ fAn Λ) D := by
  have hfAn : Continuous fAn := hAn.continuous_of_hasClockwiseDirectionSignOn hD
    (contDiffOn_duhemF_and_duhemG_iff.mpr ⟨hf₁, hf₂⟩).1.continuousOn hsign
  have hΛ_iff := (isIntersectingFunctionOn_iff D f₁ f₂ fAn Λ).mp hΛ
  let Upos : Set (ℝ × ℝ) := D ∩ {q | fAn q.2 < q.1}
  let Uneg : Set (ℝ × ℝ) := D ∩ {q | q.1 < fAn q.2}
  have hUpos_open : IsOpen Upos := hD.inter (isOpen_lt (hfAn.comp continuous_snd) continuous_fst)
  have hUneg_open : IsOpen Uneg := hD.inter (isOpen_lt continuous_fst (hfAn.comp continuous_snd))
  have hUpos_le : ∀ q ∈ Upos, Λ q ≤ q.2 := fun q hq ↦ (hΛ_iff.2 q hq.1).1 hq.2.le
  have hUneg_ge : ∀ q ∈ Uneg, q.2 ≤ Λ q := fun q hq ↦ ((hΛ_iff.2 q hq.1).2 hq.2).le
  have hbr_pos : ∀ p ∈ Upos, ContDiffAt ℝ 1 (clockwiseStorage f₁ f₂ fAn Λ) p ∧
      HasFDerivAt (clockwiseStorage f₁ f₂ fAn Λ) (branchFDerivTerm f₂ Λ p) p := fun p hp ↦
    hasFDerivAt_and_contDiffAt_clockwiseStorage_branch hD hUpos_open inter_subset_left hp
      hf₂.continuousOn hfAn hΛ_cd
      (fun q hq _ hτ ↦ contDiffAt_traversingBranch_f2_of_le hD hf₁ hf₂ hop hq.1
        (uIcc_of_ge (hUpos_le q hq) ▸ hτ).2)
      (fun _ hτ ↦ traversingBranch_mem_of_le hD hf₁ hf₂ hop hp.1
        (uIcc_of_ge (hUpos_le p hp) ▸ hτ).2)
      (fun q hq _ hτ ↦ traversingFunction_of_le f₁ f₂ (uIcc_of_ge (hUpos_le q hq) ▸ hτ).2)
      (fun _ hτ ↦ hasDerivAt_traversingBranch_f2_tau_of_le hD hf₁ hf₂ hop hp.1
        (uIcc_of_ge (hUpos_le p hp) ▸ hτ).2)
      (fun _ hτ ↦ deriv_traversingBranch_f2_xi_eq_of_le hD hf₁ hf₂ hop hp.1
        (uIcc_of_ge (hUpos_le p hp) ▸ hτ).2)
      (by rw [← traversingFunction_of_le f₁ f₂ (hUpos_le p hp)]; exact hΛ_iff.1 p hp.1)
  have hbr_neg : ∀ p ∈ Uneg, ContDiffAt ℝ 1 (clockwiseStorage f₁ f₂ fAn Λ) p ∧
      HasFDerivAt (clockwiseStorage f₁ f₂ fAn Λ) (branchFDerivTerm f₁ Λ p) p := fun p hp ↦
    hasFDerivAt_and_contDiffAt_clockwiseStorage_branch hD hUneg_open inter_subset_left hp
      hf₁.continuousOn hfAn hΛ_cd
      (fun q hq _ hτ ↦ contDiffAt_traversingBranch_f1_of_ge hD hf₁ hf₂ hop hq.1
        (uIcc_of_le (hUneg_ge q hq) ▸ hτ).1)
      (fun _ hτ ↦ traversingBranch_mem_of_ge hD hf₁ hf₂ hop hp.1
        (uIcc_of_le (hUneg_ge p hp) ▸ hτ).1)
      (fun q hq _ hτ ↦ traversingFunction_of_ge f₁ f₂ (uIcc_of_le (hUneg_ge q hq) ▸ hτ).1)
      (fun _ hτ ↦ hasDerivAt_traversingBranch_f1_tau_of_ge hD hf₁ hf₂ hop hp.1
        (uIcc_of_le (hUneg_ge p hp) ▸ hτ).1)
      (fun _ hτ ↦ deriv_traversingBranch_f1_xi_eq_of_ge hD hf₁ hf₂ hop hp.1
        (uIcc_of_le (hUneg_ge p hp) ▸ hτ).1)
      (by rw [← traversingFunction_of_ge f₁ f₂ (hUneg_ge p hp)]; exact hΛ_iff.1 p hp.1)
  have hfd_all : ∀ p ∈ D,
      HasFDerivAt (clockwiseStorage f₁ f₂ fAn Λ) (clockwiseStorageFDeriv f₁ f₂ fAn Λ p) p := by
    intro p hp
    rcases lt_trichotomy (fAn p.2) p.1 with hgt | heq | hlt
    · rw [show clockwiseStorageFDeriv f₁ f₂ fAn Λ p = branchFDerivTerm f₂ Λ p from ite_eq_left hgt]
      exact (hbr_pos p ⟨hp, hgt⟩).2
    · rw [show p = (fAn p.2, p.2) from Prod.ext heq.symm rfl]
      exact hasFDerivAt_clockwiseStorage_curve hD hf₁ hf₂ hop hAn hfAn hΛ hΛ_cd
    · have hval : clockwiseStorageFDeriv f₁ f₂ fAn Λ p = branchFDerivTerm f₁ Λ p := by
        dsimp only [clockwiseStorageFDeriv]; rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt]
      rw [hval]; exact (hbr_neg p ⟨hp, hlt⟩).2
  refine ⟨hfd_all, fun p hp ↦ ContinuousAt.continuousWithinAt ?_⟩
  rcases lt_trichotomy (fAn p.2) p.1 with hgt | heq | hlt
  · refine (((hbr_pos p ⟨hp, hgt⟩).1.continuousAt_fderiv one_ne_zero).congr ?_)
    filter_upwards [hUpos_open.mem_nhds ⟨hp, hgt⟩] with q hq using (hfd_all q hq.1).fderiv
  · rw [show p = (fAn p.2, p.2) from Prod.ext heq.symm rfl]
    exact continuousAt_clockwiseStorageFDeriv_curve hD hf₁ hf₂ hop hAn hΛ hΛ_cd
  · refine (((hbr_neg p ⟨hp, hlt⟩).1.continuousAt_fderiv one_ne_zero).congr ?_)
    filter_upwards [hUneg_open.mem_nhds ⟨hp, hlt⟩] with q hq using (hfd_all q hq.1).fderiv

/-- **Joint $C^1$ regularity of `clockwiseStorage` on an open domain `D`.** -/
theorem contDiffOn_clockwiseStorage
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D) :
    ContDiffOn ℝ 1 (clockwiseStorage f₁ f₂ fAn Λ) D := by
  obtain ⟨hfd, hcont⟩ := hasFDerivAt_clockwiseStorage_on hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd
  exact fun p hp ↦ (contDiffAt_one_iff.mpr
    ⟨clockwiseStorageFDeriv f₁ f₂ fAn Λ, D, hD.mem_nhds hp, hcont, hfd⟩).contDiffWithinAt

/-- **Global $C^1$ regularity of `clockwiseStorage` on $\mathbb{R}^2$.** -/
theorem contDiff_clockwiseStorage
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cd : ContDiff ℝ 1 Λ) :
    ContDiff ℝ 1 (clockwiseStorage f₁ f₂ fAn Λ) :=
  contDiffOn_univ.mp (contDiffOn_clockwiseStorage isOpen_univ hf₁.contDiffOn hf₂.contDiffOn
    ((hasDuhemOperatorOn_univ_iff f₁ f₂).mpr hop)
    ((isAnhysteresisFunctionOn_univ_iff _ fAn).mpr hAn)
    ((hasClockwiseDirectionSignOn_univ_iff _ fAn).mpr hsign)
    ((isIntersectingFunctionOn_univ_iff f₁ f₂ fAn Λ).mpr hΛ) hΛ_cd.contDiffOn)

private lemma fderiv_clockwiseStorage_eq_on
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    fderiv ℝ (clockwiseStorage f₁ f₂ fAn Λ) p = clockwiseStorageFDeriv f₁ f₂ fAn Λ p :=
  ((hasFDerivAt_clockwiseStorage_on hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd).1 p hp).fderiv

/-- **Exact directional conservation above or on the anhysteresis curve for `v ≤ 0`.** -/
theorem fderiv_clockwiseStorage_duhemSlope_eq_of_nonpos_on
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hσ : fAn p.2 ≤ p.1) {v : ℝ} (hv : v ≤ 0) :
    fderiv ℝ (clockwiseStorage f₁ f₂ fAn Λ) p (duhemSlope f₁ f₂ p.1 p.2 v, v) = p.1 * v := by
  rw [fderiv_clockwiseStorage_eq_on hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hp,
    duhemSlope_of_nonpos f₁ f₂ p.1 p.2 hv]
  rcases hσ.eq_or_lt with heq | hgt
  · rw [show clockwiseStorageFDeriv f₁ f₂ fAn Λ p = p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ by
      simp [clockwiseStorageFDeriv, heq]]
    simp
  · rw [show clockwiseStorageFDeriv f₁ f₂ fAn Λ p = branchFDerivTerm f₂ Λ p from ite_eq_left hgt,
      branchFDerivTerm_apply]
    simp only [Prod.mk.eta]; ring

/-- **Exact directional conservation below or on the anhysteresis curve for `0 ≤ v`.** -/
theorem fderiv_clockwiseStorage_duhemSlope_eq_of_nonneg_on
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hσ : p.1 ≤ fAn p.2) {v : ℝ} (hv : 0 ≤ v) :
    fderiv ℝ (clockwiseStorage f₁ f₂ fAn Λ) p (duhemSlope f₁ f₂ p.1 p.2 v, v) = p.1 * v := by
  rw [fderiv_clockwiseStorage_eq_on hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hp,
    duhemSlope_of_nonneg f₁ f₂ p.1 p.2 hv]
  rcases hσ.eq_or_lt with heq | hlt
  · rw [show clockwiseStorageFDeriv f₁ f₂ fAn Λ p = p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ by
      simp [clockwiseStorageFDeriv, heq]]
    simp
  · have hval : clockwiseStorageFDeriv f₁ f₂ fAn Λ p = branchFDerivTerm f₁ Λ p := by
      dsimp only [clockwiseStorageFDeriv]; rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt]
    rw [hval, branchFDerivTerm_apply]; simp only [Prod.mk.eta]; ring

/-- **Strict directional dissipation strictly above the anhysteresis curve for `0 < v`.** -/
theorem fderiv_clockwiseStorage_duhemSlope_lt_of_gt_pos_on
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hgt : fAn p.2 < p.1) {v : ℝ} (hv : 0 < v) :
    fderiv ℝ (clockwiseStorage f₁ f₂ fAn Λ) p (duhemSlope f₁ f₂ p.1 p.2 v, v) < p.1 * v := by
  rw [fderiv_clockwiseStorage_eq_on hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hp,
    duhemSlope_of_nonneg f₁ f₂ p.1 p.2 hv.le,
    show clockwiseStorageFDeriv f₁ f₂ fAn Λ p = branchFDerivTerm f₂ Λ p from ite_eq_left hgt,
    branchFDerivTerm_apply]
  have hΛ_iff := (isIntersectingFunctionOn_iff D f₁ f₂ fAn Λ).mp hΛ
  have hΛ_le : Λ p ≤ p.2 := (hΛ_iff.2 p hp).1 hgt.le
  have hΛ_lt : Λ p < p.2 := lt_of_le_of_ne hΛ_le fun hEq ↦ by
    have hr := hΛ_iff.1 p hp; rw [hEq, traversingFunction_self] at hr; linarith
  have hI_pos : 0 < ∫ τ in Λ p..p.2, deriv (fun s ↦ traversingBranch f₂ τ s p.2) p.1 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (continuousOn_deriv_traversingBranch_sigma fun _ hτ ↦
        contDiffAt_traversingBranch_f2_of_le hD hf₁ hf₂ hop hp
          (uIcc_of_le hΛ_le ▸ hτ).2).intervalIntegrable
      (fun _ hτ ↦ deriv_traversingBranch_f2_sigma_pos_of_le hD hf₁ hf₂ hop hp hτ.2.le) hΛ_lt
  have hf_lt : f₁ p < f₂ p := by simpa only [Prod.mk.eta] using hsign.f1_lt_f2 hp hgt
  simp only [intervalIntegral.integral_symm (Λ p) p.2, neg_neg, Prod.mk.eta]
  linarith [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hI_pos (sub_neg.mpr hf_lt)) hv]

/-- **Strict directional dissipation strictly below the anhysteresis curve for `v < 0`.** -/
theorem fderiv_clockwiseStorage_duhemSlope_lt_of_lt_neg_on
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hlt : p.1 < fAn p.2) {v : ℝ} (hv : v < 0) :
    fderiv ℝ (clockwiseStorage f₁ f₂ fAn Λ) p (duhemSlope f₁ f₂ p.1 p.2 v, v) < p.1 * v := by
  have hval : clockwiseStorageFDeriv f₁ f₂ fAn Λ p = branchFDerivTerm f₁ Λ p := by
    dsimp only [clockwiseStorageFDeriv]; rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt]
  rw [fderiv_clockwiseStorage_eq_on hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hp,
    duhemSlope_of_nonpos f₁ f₂ p.1 p.2 hv.le, hval, branchFDerivTerm_apply]
  have hΛ_gt : p.2 < Λ p := (((isIntersectingFunctionOn_iff D f₁ f₂ fAn Λ).mp hΛ).2 p hp).2 hlt
  have hI_pos : 0 < ∫ τ in p.2..Λ p, deriv (fun s ↦ traversingBranch f₁ τ s p.2) p.1 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (continuousOn_deriv_traversingBranch_sigma fun _ hτ ↦
        contDiffAt_traversingBranch_f1_of_ge hD hf₁ hf₂ hop hp
          (uIcc_of_le hΛ_gt.le ▸ hτ).1).intervalIntegrable
      (fun _ hτ ↦ deriv_traversingBranch_f1_sigma_pos_of_ge hD hf₁ hf₂ hop hp hτ.1.le) hΛ_gt
  have hf_le : f₂ p ≤ f₁ p := by simpa only [Prod.mk.eta] using hsign.f2_le_f1 hp hlt.le
  have hf_lt : f₂ p < f₁ p := lt_of_le_of_ne hf_le fun hEq ↦ by
    have hF0 : duhemF f₁ f₂ p = 0 := by rw [duhemF_def, hEq, sub_self, zero_div]
    linarith [(((isAnhysteresisFunctionOn_iff D _ fAn).mp hAn).2 p.1 p.2
      (by simpa only [Prod.mk.eta] using hp)).mp (by simpa only [Prod.mk.eta] using hF0)]
  simp only [Prod.mk.eta]
  linarith [mul_neg_of_pos_of_neg (mul_pos hI_pos (sub_pos.mpr hf_lt)) hv]

/-- **Pointwise directional dissipation inequality on an open domain `D`.** -/
theorem fderiv_clockwiseStorage_duhemSlope_le_on
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {p : ℝ × ℝ} (hp : p ∈ D) (v : ℝ) :
    fderiv ℝ (clockwiseStorage f₁ f₂ fAn Λ) p (duhemSlope f₁ f₂ p.1 p.2 v, v) ≤ p.1 * v := by
  rcases le_or_gt (fAn p.2) p.1 with hge | hlt
  · rcases le_or_gt v 0 with hv | hv
    · exact (fderiv_clockwiseStorage_duhemSlope_eq_of_nonpos_on
        hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hp hge hv).le
    · exact hge.eq_or_lt.elim
        (fun heq ↦ (fderiv_clockwiseStorage_duhemSlope_eq_of_nonneg_on
          hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hp heq.ge hv.le).le)
        (fun hgt ↦ (fderiv_clockwiseStorage_duhemSlope_lt_of_gt_pos_on
          hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hp hgt hv).le)
  · rcases le_or_gt 0 v with hv | hv
    · exact (fderiv_clockwiseStorage_duhemSlope_eq_of_nonneg_on
        hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hp hlt.le hv).le
    · exact (fderiv_clockwiseStorage_duhemSlope_lt_of_lt_neg_on
        hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hp hlt hv).le

/-- **Global pointwise directional dissipation inequality on $\mathbb{R}^2$.** -/
theorem fderiv_clockwiseStorage_duhemSlope_le
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cd : ContDiff ℝ 1 Λ) (p : ℝ × ℝ) (v : ℝ) :
    fderiv ℝ (clockwiseStorage f₁ f₂ fAn Λ) p (duhemSlope f₁ f₂ p.1 p.2 v, v) ≤ p.1 * v :=
  fderiv_clockwiseStorage_duhemSlope_le_on isOpen_univ hf₁.contDiffOn hf₂.contDiffOn
    ((hasDuhemOperatorOn_univ_iff f₁ f₂).mpr hop)
    ((isAnhysteresisFunctionOn_univ_iff _ fAn).mpr hAn)
    ((hasClockwiseDirectionSignOn_univ_iff _ fAn).mpr hsign)
    ((isIntersectingFunctionOn_univ_iff f₁ f₂ fAn Λ).mpr hΛ) hΛ_cd.contDiffOn trivial v

end ClockwiseStorageSmoothness

/-! ### Section 3: Dissipativity and differentiability along Duhem trajectories -/

section TrajectoryDissipativity

private lemma intervalIntegrable_continuousOn_mul_deriv
    {y u : ℝ → ℝ} (hy : ContinuousOn y (Set.Ici 0)) (hu : IsACOnNonneg u) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t ↦ y t * deriv u t) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  have hy_c : ContinuousOn y (Icc 0 T) := hy.mono Icc_subset_Ici_self
  have hdu : IntegrableOn (deriv u) (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (hu.intervalIntegrable_deriv le_rfl hT)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_c
  refine (hdu.norm.const_mul (max M 0)).mono'
    ((hy_c.aestronglyMeasurable measurableSet_Icc).mul hdu.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _)

/-- **Pointwise one-sided differentiability and dissipation of `clockwiseStorage` along any
one-sided differentiable curve with Duhem velocity.** -/
theorem hasDerivWithinAt_clockwiseStorage_le_on
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {u y : ℝ → ℝ} {s : Set ℝ} {t du : ℝ} (hmem : (y t, u t) ∈ D)
    (hu_d : HasDerivWithinAt u du s t)
    (hy_d : HasDerivWithinAt y (duhemSlope f₁ f₂ (y t) (u t) du) s t) :
    ∃ d, HasDerivWithinAt (fun r ↦ clockwiseStorage f₁ f₂ fAn Λ (y r, u r)) d s t ∧
      d ≤ y t * du :=
  ⟨_, HasFDerivAt.comp_hasDerivWithinAt (f := fun r ↦ (y r, u r)) t
      ((((contDiffOn_clockwiseStorage hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd).contDiffAt
        (hD.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt) (hy_d.prodMk hu_d),
    fderiv_clockwiseStorage_duhemSlope_le_on hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hmem du⟩

/-- **Absolute continuity of `t ↦ H_↻(y(t), u(t))` on `[0, ∞)` (domain form).** -/
theorem isACOnNonneg_clockwiseStorage_on
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {u : ℝ → ℝ} (hu : IsACOnNonneg u) {y₀ : ℝ} (hy₀ : (y₀, u 0) ∈ D) :
    IsACOnNonneg (fun t ↦ clockwiseStorage f₁ f₂ fAn Λ (duhemOperator f₁ f₂ u y₀ t, u t)) :=
  (hop.isDuhemSolution_duhemOperator hu hy₀).isACOnNonneg.comp_contDiffOn hu hD
    (contDiffOn_clockwiseStorage hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd)
    (hop.duhemOperator_mem_of_isOpen hD hf₁ hf₂ hu hy₀)

/-- **Almost-everywhere differentiability and dissipation along `u ∈ AC([0, ∞))` (domain form).** -/
theorem ae_hasDerivAt_clockwiseStorage_le_on
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {u : ℝ → ℝ} (hu : IsACOnNonneg u) {y₀ : ℝ} (hy₀ : (y₀, u 0) ∈ D) :
    ∀ᵐ t ∂volume.restrict (Set.Ici 0),
      ∃ d, HasDerivAt
          (fun s ↦ clockwiseStorage f₁ f₂ fAn Λ (duhemOperator f₁ f₂ u y₀ s, u s)) d t ∧
        d ≤ duhemOperator f₁ f₂ u y₀ t * deriv u t := by
  have hy_mem := hop.duhemOperator_mem_of_isOpen hD hf₁ hf₂ hu hy₀
  have hH_cd := contDiffOn_clockwiseStorage hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd
  filter_upwards [hu.ae_hasDerivAt, (hop.isDuhemSolution_duhemOperator hu hy₀).ae_hasDerivAt,
    ae_restrict_mem measurableSet_Ici] with t hu_d hy_d ht
  exact ⟨_, HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (duhemOperator f₁ f₂ u y₀ s, u s)) t
      (((hH_cd.contDiffAt (hD.mem_nhds (hy_mem t ht))).differentiableAt one_ne_zero).hasFDerivAt)
      (hy_d.prodMk hu_d),
    fderiv_clockwiseStorage_duhemSlope_le_on hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd
      (hy_mem t ht) (deriv u t)⟩

/-- **Integral dissipation inequality on `[0, T]` along `u ∈ AC([0, ∞))` (domain form).** -/
theorem clockwiseStorage_sub_le_integral_on
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {u : ℝ → ℝ} (hu : IsACOnNonneg u) {y₀ : ℝ} (hy₀ : (y₀, u 0) ∈ D) {T : ℝ} (hT : 0 ≤ T) :
    clockwiseStorage f₁ f₂ fAn Λ (duhemOperator f₁ f₂ u y₀ T, u T) -
      clockwiseStorage f₁ f₂ fAn Λ (y₀, u 0) ≤
        ∫ t in (0 : ℝ)..T, duhemOperator f₁ f₂ u y₀ t * deriv u t := by
  have hd_ae : ∀ᵐ t ∂volume.restrict (Set.Ici 0),
      deriv (fun s ↦ clockwiseStorage f₁ f₂ fAn Λ (duhemOperator f₁ f₂ u y₀ s, u s)) t ≤
        duhemOperator f₁ f₂ u y₀ t * deriv u t := by
    filter_upwards [ae_hasDerivAt_clockwiseStorage_le_on
      hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hu hy₀] with t ⟨d, hd, hle⟩
    rwa [hd.deriv]
  simpa only [duhemOperator_zero] using sub_le_integral_of_isACOnNonneg_ae_deriv_le
    (isACOnNonneg_clockwiseStorage_on hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hu hy₀)
    (fun S hS ↦ intervalIntegrable_continuousOn_mul_deriv
      (hop.isDuhemSolution_duhemOperator hu hy₀).isACOnNonneg.continuousOn hu hS) hd_ae T hT

/-- **$C^1([0, \infty))$ regularity of `t ↦ H_↻(y(t), u(t))` when `u ∈ C^1([0, ∞))` (domain
form).** -/
theorem isC1OnNonneg_clockwiseStorage_on
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {u : ℝ → ℝ} (hu : IsC1OnNonneg u) {y₀ : ℝ} (hy₀ : (y₀, u 0) ∈ D) :
    IsC1OnNonneg (fun t ↦ clockwiseStorage f₁ f₂ fAn Λ (duhemOperator f₁ f₂ u y₀ t, u t)) := by
  have hy_mem := hop.duhemOperator_mem_of_isOpen hD hf₁ hf₂ hu.isACOnNonneg hy₀
  have hy_c1 := (hop.isDuhemSolution_duhemOperator hu.isACOnNonneg hy₀).isC1OnNonneg hu
    hf₁.continuousOn hf₂.continuousOn hy_mem
  rw [isC1OnNonneg_iff] at hu hy_c1 ⊢
  exact (contDiffOn_clockwiseStorage hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd).comp
    (hy_c1.prodMk hu) hy_mem

/-- **Pointwise right-differentiability and dissipation at every `t ≥ 0` when `u ∈ C^1([0, ∞))`
(domain form).** -/
theorem hasDerivWithinAt_Ici_clockwiseStorage_le_on
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {u : ℝ → ℝ} (hu : IsC1OnNonneg u) {y₀ : ℝ} (hy₀ : (y₀, u 0) ∈ D) {t : ℝ} (ht : 0 ≤ t) :
    ∃ d, HasDerivWithinAt
        (fun s ↦ clockwiseStorage f₁ f₂ fAn Λ (duhemOperator f₁ f₂ u y₀ s, u s)) d (Set.Ici t) t ∧
      d ≤ duhemOperator f₁ f₂ u y₀ t * derivWithin u (Set.Ici 0) t := by
  have hy_mem := hop.duhemOperator_mem_of_isOpen hD hf₁ hf₂ hu.isACOnNonneg hy₀
  exact hasDerivWithinAt_clockwiseStorage_le_on hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd (hy_mem t ht)
    (hu.hasDerivWithinAt_Ici ht) ((hop.isDuhemSolution_duhemOperator hu.isACOnNonneg
      hy₀).hasDerivWithinAt_Ici hu hf₁.continuousOn hf₂.continuousOn hy_mem ht)

/-- **Pointwise left-differentiability and dissipation at every `t > 0` when `u ∈ C^1([0, ∞))`
(domain form).** -/
theorem hasDerivWithinAt_Iic_clockwiseStorage_le_on
    {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSignOn D (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunctionOn D f₁ f₂ fAn Λ) (hΛ_cd : ContDiffOn ℝ 1 Λ D)
    {u : ℝ → ℝ} (hu : IsC1OnNonneg u) {y₀ : ℝ} (hy₀ : (y₀, u 0) ∈ D) {t : ℝ} (ht : 0 < t) :
    ∃ d, HasDerivWithinAt
        (fun s ↦ clockwiseStorage f₁ f₂ fAn Λ (duhemOperator f₁ f₂ u y₀ s, u s)) d (Set.Iic t) t ∧
      d ≤ duhemOperator f₁ f₂ u y₀ t * deriv u t := by
  have hy_mem := hop.duhemOperator_mem_of_isOpen hD hf₁ hf₂ hu.isACOnNonneg hy₀
  exact hasDerivWithinAt_clockwiseStorage_le_on hD hf₁ hf₂ hop hAn hsign hΛ hΛ_cd (hy_mem t ht.le)
    (hu.hasDerivWithinAt_Iic ht) ((hop.isDuhemSolution_duhemOperator hu.isACOnNonneg
      hy₀).hasDerivWithinAt_Iic hu hf₁.continuousOn hf₂.continuousOn hy_mem ht)

/-- **Global absolute continuity of `t ↦ H_↻(y(t), u(t))` on `[0, ∞)`.** -/
theorem isACOnNonneg_clockwiseStorage
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cd : ContDiff ℝ 1 Λ)
    {u : ℝ → ℝ} (hu : IsACOnNonneg u) (y₀ : ℝ) :
    IsACOnNonneg (fun t ↦ clockwiseStorage f₁ f₂ fAn Λ (duhemOperator f₁ f₂ u y₀ t, u t)) :=
  isACOnNonneg_clockwiseStorage_on isOpen_univ hf₁.contDiffOn hf₂.contDiffOn
    ((hasDuhemOperatorOn_univ_iff f₁ f₂).mpr hop)
    ((isAnhysteresisFunctionOn_univ_iff _ fAn).mpr hAn)
    ((hasClockwiseDirectionSignOn_univ_iff _ fAn).mpr hsign)
    ((isIntersectingFunctionOn_univ_iff f₁ f₂ fAn Λ).mpr hΛ) hΛ_cd.contDiffOn hu trivial

/-- **Global almost-everywhere differentiability and dissipation along `u ∈ AC([0, ∞))`.** -/
theorem ae_hasDerivAt_clockwiseStorage_le
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cd : ContDiff ℝ 1 Λ)
    {u : ℝ → ℝ} (hu : IsACOnNonneg u) (y₀ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Set.Ici 0),
      ∃ d, HasDerivAt
          (fun s ↦ clockwiseStorage f₁ f₂ fAn Λ (duhemOperator f₁ f₂ u y₀ s, u s)) d t ∧
        d ≤ duhemOperator f₁ f₂ u y₀ t * deriv u t :=
  ae_hasDerivAt_clockwiseStorage_le_on isOpen_univ hf₁.contDiffOn hf₂.contDiffOn
    ((hasDuhemOperatorOn_univ_iff f₁ f₂).mpr hop)
    ((isAnhysteresisFunctionOn_univ_iff _ fAn).mpr hAn)
    ((hasClockwiseDirectionSignOn_univ_iff _ fAn).mpr hsign)
    ((isIntersectingFunctionOn_univ_iff f₁ f₂ fAn Λ).mpr hΛ) hΛ_cd.contDiffOn hu trivial

/-- **Global integral dissipation inequality on `[0, T]` along `u ∈ AC([0, ∞))`.** -/
theorem clockwiseStorage_sub_le_integral
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cd : ContDiff ℝ 1 Λ)
    {u : ℝ → ℝ} (hu : IsACOnNonneg u) (y₀ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    clockwiseStorage f₁ f₂ fAn Λ (duhemOperator f₁ f₂ u y₀ T, u T) -
      clockwiseStorage f₁ f₂ fAn Λ (y₀, u 0) ≤
        ∫ t in (0 : ℝ)..T, duhemOperator f₁ f₂ u y₀ t * deriv u t :=
  clockwiseStorage_sub_le_integral_on isOpen_univ hf₁.contDiffOn hf₂.contDiffOn
    ((hasDuhemOperatorOn_univ_iff f₁ f₂).mpr hop)
    ((isAnhysteresisFunctionOn_univ_iff _ fAn).mpr hAn)
    ((hasClockwiseDirectionSignOn_univ_iff _ fAn).mpr hsign)
    ((isIntersectingFunctionOn_univ_iff f₁ f₂ fAn Λ).mpr hΛ) hΛ_cd.contDiffOn hu trivial hT

/-- **Global dissipativity of `clockwiseStorage` formulated in terms of `C¹` regularity of
`(duhemF f₁ f₂, duhemG f₁ f₂)`.** -/
theorem clockwiseStorage_dissipative_of_duhemFG
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 1 (duhemF f₁ f₂)) (hG : ContDiff ℝ 1 (duhemG f₁ f₂))
    (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cd : ContDiff ℝ 1 Λ)
    {u : ℝ → ℝ} (hu : IsACOnNonneg u) (y₀ : ℝ) :
    IsACOnNonneg (fun t ↦ clockwiseStorage f₁ f₂ fAn Λ (duhemOperator f₁ f₂ u y₀ t, u t)) ∧
    (∀ᵐ t ∂volume.restrict (Set.Ici 0),
      ∃ d, HasDerivAt
          (fun s ↦ clockwiseStorage f₁ f₂ fAn Λ (duhemOperator f₁ f₂ u y₀ s, u s)) d t ∧
        d ≤ duhemOperator f₁ f₂ u y₀ t * deriv u t) ∧
    ∀ T ≥ 0, clockwiseStorage f₁ f₂ fAn Λ (duhemOperator f₁ f₂ u y₀ T, u T) -
      clockwiseStorage f₁ f₂ fAn Λ (y₀, u 0) ≤
        ∫ t in (0 : ℝ)..T, duhemOperator f₁ f₂ u y₀ t * deriv u t := by
  obtain ⟨hf₁, hf₂⟩ := contDiff_duhemF_and_duhemG_iff.mp ⟨hF, hG⟩
  exact ⟨isACOnNonneg_clockwiseStorage hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hu y₀,
    ae_hasDerivAt_clockwiseStorage_le hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hu y₀,
    fun _ hT ↦ clockwiseStorage_sub_le_integral hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hu y₀ hT⟩

/-- **Global $C^1([0, \infty))$ regularity of `t ↦ H_↻(y(t), u(t))` when `u ∈ C^1([0, ∞))`.** -/
theorem isC1OnNonneg_clockwiseStorage
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cd : ContDiff ℝ 1 Λ)
    {u : ℝ → ℝ} (hu : IsC1OnNonneg u) (y₀ : ℝ) :
    IsC1OnNonneg (fun t ↦ clockwiseStorage f₁ f₂ fAn Λ (duhemOperator f₁ f₂ u y₀ t, u t)) :=
  isC1OnNonneg_clockwiseStorage_on isOpen_univ hf₁.contDiffOn hf₂.contDiffOn
    ((hasDuhemOperatorOn_univ_iff f₁ f₂).mpr hop)
    ((isAnhysteresisFunctionOn_univ_iff _ fAn).mpr hAn)
    ((hasClockwiseDirectionSignOn_univ_iff _ fAn).mpr hsign)
    ((isIntersectingFunctionOn_univ_iff f₁ f₂ fAn Λ).mpr hΛ) hΛ_cd.contDiffOn hu trivial

/-- **Global pointwise right-differentiability and dissipation at every `t ≥ 0` when
`u ∈ C^1([0, ∞))`.** -/
theorem hasDerivWithinAt_Ici_clockwiseStorage_le
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cd : ContDiff ℝ 1 Λ)
    {u : ℝ → ℝ} (hu : IsC1OnNonneg u) (y₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ d, HasDerivWithinAt
        (fun s ↦ clockwiseStorage f₁ f₂ fAn Λ (duhemOperator f₁ f₂ u y₀ s, u s)) d (Set.Ici t) t ∧
      d ≤ duhemOperator f₁ f₂ u y₀ t * derivWithin u (Set.Ici 0) t :=
  hasDerivWithinAt_Ici_clockwiseStorage_le_on isOpen_univ hf₁.contDiffOn hf₂.contDiffOn
    ((hasDuhemOperatorOn_univ_iff f₁ f₂).mpr hop)
    ((isAnhysteresisFunctionOn_univ_iff _ fAn).mpr hAn)
    ((hasClockwiseDirectionSignOn_univ_iff _ fAn).mpr hsign)
    ((isIntersectingFunctionOn_univ_iff f₁ f₂ fAn Λ).mpr hΛ) hΛ_cd.contDiffOn hu trivial ht

/-- **Global pointwise left-differentiability and dissipation at every `t > 0` when
`u ∈ C^1([0, ∞))`.** -/
theorem hasDerivWithinAt_Iic_clockwiseStorage_le
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cd : ContDiff ℝ 1 Λ)
    {u : ℝ → ℝ} (hu : IsC1OnNonneg u) (y₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ d, HasDerivWithinAt
        (fun s ↦ clockwiseStorage f₁ f₂ fAn Λ (duhemOperator f₁ f₂ u y₀ s, u s)) d (Set.Iic t) t ∧
      d ≤ duhemOperator f₁ f₂ u y₀ t * deriv u t :=
  hasDerivWithinAt_Iic_clockwiseStorage_le_on isOpen_univ hf₁.contDiffOn hf₂.contDiffOn
    ((hasDuhemOperatorOn_univ_iff f₁ f₂).mpr hop)
    ((isAnhysteresisFunctionOn_univ_iff _ fAn).mpr hAn)
    ((hasClockwiseDirectionSignOn_univ_iff _ fAn).mpr hsign)
    ((isIntersectingFunctionOn_univ_iff f₁ f₂ fAn Λ).mpr hΛ) hΛ_cd.contDiffOn hu trivial ht

/-- **Left-hand difference-quotient dissipation limit at every `t > 0` when `u ∈ C^1([0, ∞))`.** -/
theorem tendsto_left_slope_clockwiseStorage_le
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn)
    (hsign : HasClockwiseDirectionSign (duhemF f₁ f₂) fAn)
    (hΛ : IsIntersectingFunction f₁ f₂ fAn Λ) (hΛ_cd : ContDiff ℝ 1 Λ)
    {u : ℝ → ℝ} (hu : IsC1OnNonneg u) (y₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ d, Tendsto (fun h ↦
        (clockwiseStorage f₁ f₂ fAn Λ (duhemOperator f₁ f₂ u y₀ (t + h), u (t + h)) -
          clockwiseStorage f₁ f₂ fAn Λ (duhemOperator f₁ f₂ u y₀ t, u t)) / h)
      (𝓝[Set.Iio 0] 0) (𝓝 d) ∧ d ≤ duhemOperator f₁ f₂ u y₀ t * deriv u t := by
  obtain ⟨d, hd, hle⟩ :=
    hasDerivWithinAt_Iic_clockwiseStorage_le hf₁ hf₂ hop hAn hsign hΛ hΛ_cd hu y₀ ht
  exact ⟨d, hasDerivWithinAt_Iic_iff_tendsto_neg.mp hd, hle⟩

end TrajectoryDissipativity

end Papers.arxiv_1201_2035

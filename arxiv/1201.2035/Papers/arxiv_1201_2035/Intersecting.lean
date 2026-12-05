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

public import Papers.arxiv_1201_2035.Traversing

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Intersecting Function Existence, Smoothness, and Exponential Benchmark

Sufficient conditions for the existence, global uniqueness, and $C^1$ regularity of the
intersecting function $\Lambda$ between the Duhem traversing function $\omega_\Phi$ and the
anhysteresis curve $f_{\mathrm{an}}$, together with a counterexample to the un-swapped branch
inequalities and the exponential benchmark model from Ruiyue Ouyang, Vincent Andrieu, and
Bayu Jayawardhana, *On the Characterization of the Duhem Hysteresis Operator with Clockwise
Input-Output Dynamics* (`arXiv:1201.2035v2`, Systems & Control Letters, 2013), formalized in Lean
with standard axioms in namespace `Papers.arxiv_1201_2035`.

## Main declarations

* **Intersecting-point uniqueness & $C^1$ intersecting-function existence**:
  `existsUnique_intersectingPointOn_of_c1_conditions`,
  `existsUnique_intersectingPoint_of_c1_conditions`,
  `exists_isIntersectingFunctionOn_c1`,
  `exists_isIntersectingFunction_c1`.
* **Counterexample to un-swapped branch inequalities**:
  `swappedCounterexampleF1`, `swappedCounterexampleF2`,
  `not_exists_intersectingFunction_of_swapped_slopes`.
* **Exponential Duhem benchmark model**:
  `expDuhemF1`, `expDuhemF2`, `expDuhemAnhysteresis`,
  `contDiff_expDuhemF1`, `contDiff_expDuhemF2`,
  `contDiff_expDuhemAnhysteresis`, `strictMono_expDuhemAnhysteresis`,
  `hasGlobalDuhemOperator_expDuhem`, `isAnhysteresisFunction_expDuhem`,
  `hasClockwiseDirectionSign_expDuhem`,
  `exists_isIntersectingFunction_c1_expDuhem`,
  `expDuhem_not_anhysteresis_at_rounded`.

## Source correspondence

* Section 3.3 and Appendix A.

## Formalization Notes

* In `arXiv:1201.2035v2`, Equations (17)–(18) (`\label{eq_ass_Lambda_1}`–`\label{eq_ass_Lambda_2}`)
  swap $f_1$ and $f_2$ relative to the proof in Appendix A, where
  $\partial_\tau \omega_\Phi = f_2$ on $A_0 = \{\sigma > f_{\mathrm{an}}(\xi),\, \tau < \xi\}$ and
  $\partial_\tau \omega_\Phi = f_1$ on $A_1 = \{\sigma < f_{\mathrm{an}}(\xi),\, \tau > \xi\}$, as
  well as relative to Example 1. Under the un-swapped inequalities,
  `not_exists_intersectingFunction_of_swapped_slopes` exhibits $C^1$ slopes $f_1, f_2$
  generating a globally well-posed Duhem operator with strictly increasing $C^1$ anhysteresis
  function $f_{\mathrm{an}}(\xi) = \xi$ such that $\omega_\Phi(\tau, 1, 0) \neq
  f_{\mathrm{an}}(\tau)$ for every $\tau \in \mathbb{R}$.
  `exists_isIntersectingFunction_c1` establishes the statement with the branch conditions
  aligned with Appendix A and Example 1.
* In Example 1, $f_{\mathrm{an}}(\xi) = 0.83\,\xi$ is written as a two-decimal
  rounding of the exact anhysteresis line $f_{\mathrm{an}}(\xi) = (5 / 6)\,\xi$ solving
  $f_1(\sigma, \xi) = f_2(\sigma, \xi)$; see `isAnhysteresisFunction_expDuhem` and
  `expDuhem_not_anhysteresis_at_rounded`.
-/

@[expose] public section

namespace Papers.arxiv_1201_2035

open Filter Set
open scoped ContDiff Topology

/-! ### Section 1: Existence, uniqueness, and $C^1$ regularity of the intersecting function -/

section IntersectingHelpers

private lemma deriv_fAn_add_eps_le_f2 {D : Set (ℝ × ℝ)} {f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {ε : ℝ}
    (hD : IsOpen D) (hf₂ : ContinuousOn f₂ D) (hAn_mem : ∀ ξ, (fAn ξ, ξ) ∈ D)
    (h₂ : ∀ σ ξ, (σ, ξ) ∈ D → fAn ξ < σ → deriv fAn ξ + ε < f₂ (σ, ξ)) (τ : ℝ) :
    deriv fAn τ + ε ≤ f₂ (fAn τ, τ) := by
  have hc : ContinuousAt (fun σ : ℝ ↦ f₂ (σ, τ)) (fAn τ) :=
    ContinuousAt.comp (f := fun σ : ℝ ↦ (σ, τ))
      (hf₂.continuousAt (hD.mem_nhds (hAn_mem τ))) (continuousAt_id.prodMk continuousAt_const)
  have hmem : ∀ᶠ σ : ℝ in 𝓝 (fAn τ), (σ, τ) ∈ D :=
    (continuousAt_id.prodMk continuousAt_const).eventually (hD.mem_nhds (hAn_mem τ))
  refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (fAn τ)))) ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hmem, self_mem_nhdsWithin]
    with σ hσD hσ_gt
  exact (h₂ σ τ hσD hσ_gt).le

private lemma deriv_fAn_add_eps_le_f1 {D : Set (ℝ × ℝ)} {f₁ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {ε : ℝ}
    (hD : IsOpen D) (hf₁ : ContinuousOn f₁ D) (hAn_mem : ∀ ξ, (fAn ξ, ξ) ∈ D)
    (h₁ : ∀ σ ξ, (σ, ξ) ∈ D → σ < fAn ξ → deriv fAn ξ + ε < f₁ (σ, ξ)) (τ : ℝ) :
    deriv fAn τ + ε ≤ f₁ (fAn τ, τ) := by
  have hc : ContinuousAt (fun σ : ℝ ↦ f₁ (σ, τ)) (fAn τ) :=
    ContinuousAt.comp (f := fun σ : ℝ ↦ (σ, τ))
      (hf₁.continuousAt (hD.mem_nhds (hAn_mem τ))) (continuousAt_id.prodMk continuousAt_const)
  have hmem : ∀ᶠ σ : ℝ in 𝓝 (fAn τ), (σ, τ) ∈ D :=
    (continuousAt_id.prodMk continuousAt_const).eventually (hD.mem_nhds (hAn_mem τ))
  refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (fAn τ)))) ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hmem, self_mem_nhdsWithin]
    with σ hσD hσ_lt
  exact (h₁ σ τ hσD hσ_lt).le

private lemma false_of_lt_roots {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hright : ∀ r, φ r = 0 → ∃ d > 0, HasDerivWithinAt φ d (Set.Ici r) r)
    (hleft : ∀ r, φ r = 0 → ∃ d > 0, HasDerivWithinAt φ d (Set.Iic r) r)
    {a b : ℝ} (hab : a < b) (ha : φ a = 0) (hb : φ b = 0) : False := by
  obtain ⟨dR, hdR_pos, hdR⟩ := hright a ha
  have hevR : ∀ᶠ h in 𝓝[Set.Ioi 0] (0 : ℝ), 0 < h ∧ h < b - a ∧ 0 < (φ (a + h) - φ a) / h := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (sub_pos.mpr hab)),
      (hasDerivWithinAt_Ici_iff_tendsto_pos.mp hdR).eventually (Ioi_mem_nhds hdR_pos)]
      with h h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨h₁, hh₁_pos, hh₁_lt, hh₁_q⟩ := hevR.exists
  set x₀ : ℝ := a + h₁
  have hx₀b : x₀ < b := by linarith
  have hφx₀ : 0 < φ x₀ := by
    have hnum : 0 < φ x₀ - φ a := (div_pos_iff_of_pos_right hh₁_pos).mp hh₁_q
    linarith
  let S : Set ℝ := Set.Icc x₀ b ∩ {x | φ x ≤ 0}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hcont continuous_const)
  have hS_ne : S.Nonempty := ⟨b, ⟨hx₀b.le, le_rfl⟩, hb.le⟩
  have hS_bdd : BddBelow S := ⟨x₀, fun _ hx ↦ hx.1.1⟩
  set c : ℝ := sInf S
  have hcS : c ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hx₀c : x₀ < c := lt_of_le_of_ne hcS.1.1 fun hEq ↦ by
    have hle : φ x₀ ≤ 0 := hEq ▸ hcS.2
    linarith
  have hc0 : φ c = 0 := by
    refine le_antisymm hcS.2 (not_lt.mp fun hlt ↦ ?_)
    obtain ⟨y, hyIcc, hy0⟩ :=
      intermediate_value_Icc' hx₀c.le hcont.continuousOn ⟨hlt.le, hφx₀.le⟩
    have hy_lt : y < c := lt_of_le_of_ne hyIcc.2 fun hEq ↦ by linarith [hEq ▸ hy0]
    exact not_le_of_gt hy_lt (csInf_le hS_bdd ⟨⟨hyIcc.1, hyIcc.2.trans hcS.1.2⟩, hy0.le⟩)
  obtain ⟨dL, hdL_pos, hdL⟩ := hleft c hc0
  have hevL : ∀ᶠ h in 𝓝[Set.Iio 0] (0 : ℝ), h < 0 ∧ x₀ - c < h ∧ 0 < (φ (c + h) - φ c) / h := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (sub_neg.mpr hx₀c)),
      (hasDerivWithinAt_Iic_iff_tendsto_neg.mp hdL).eventually (Ioi_mem_nhds hdL_pos)]
      with h h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨h₂, hh₂_neg, hh₂_gt, hh₂_q⟩ := hevL.exists
  have hφ_pos : 0 < φ (c + h₂) := by
    by_contra hle
    push Not at hle
    have hm : c + h₂ ∈ S := ⟨⟨by linarith, by linarith [hcS.1.2]⟩, hle⟩
    linarith [csInf_le hS_bdd hm]
  have hq_neg : (φ (c + h₂) - φ c) / h₂ < 0 :=
    div_neg_of_pos_of_neg (by linarith) hh₂_neg
  linarith

private lemma eq_of_roots_of_pos_oneSided_deriv {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hright : ∀ r, φ r = 0 → ∃ d > 0, HasDerivWithinAt φ d (Set.Ici r) r)
    (hleft : ∀ r, φ r = 0 → ∃ d > 0, HasDerivWithinAt φ d (Set.Iic r) r)
    {a b : ℝ} (ha : φ a = 0) (hb : φ b = 0) : a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (false_of_lt_roots hcont hright hleft hab ha hb).elim
  · rfl
  · exact (false_of_lt_roots hcont hright hleft hba hb ha).elim

private lemma isInvertible_of_apply_one_ne_zero {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · ext
    rw [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      L.map_smul, smul_eq_mul, inv_mul_cancel₀ hL]
  · ext
    rw [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, inv_mul_cancel₀ hL]

private lemma contDiffAt_one_of_paste {W : Set (ℝ × ℝ)} {g g₁ g₂ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    {p₀ : ℝ × ℝ} (hW : IsOpen W) (hp₀ : p₀ ∈ W) (hφ : Continuous φ)
    (hg₁ : ContDiffOn ℝ 1 g₁ W) (hg₂ : ContDiffOn ℝ 1 g₂ W)
    (heq₂ : ∀ p ∈ W, φ p.2 ≤ p.1 → g p = g₂ p)
    (heq₁ : ∀ p ∈ W, p.1 ≤ φ p.2 → g p = g₁ p)
    (hfd_eq : ∀ p ∈ W, p.1 = φ p.2 → fderiv ℝ g₁ p = fderiv ℝ g₂ p) :
    ContDiffAt ℝ 1 g p₀ := by
  classical
  let g' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p ↦ if φ p.2 ≤ p.1 then fderiv ℝ g₂ p else fderiv ℝ g₁ p
  have hg₁_at : ∀ p ∈ W, ContDiffAt ℝ 1 g₁ p := fun p hp ↦ hg₁.contDiffAt (hW.mem_nhds hp)
  have hg₂_at : ∀ p ∈ W, ContDiffAt ℝ 1 g₂ p := fun p hp ↦ hg₂.contDiffAt (hW.mem_nhds hp)
  have hopen_gt : IsOpen {p : ℝ × ℝ | φ p.2 < p.1} :=
    isOpen_lt (hφ.comp continuous_snd) continuous_fst
  have hopen_lt : IsOpen {p : ℝ × ℝ | p.1 < φ p.2} :=
    isOpen_lt continuous_fst (hφ.comp continuous_snd)
  have hg'_cont : ContinuousOn g' W := by
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_trichotomy (φ p.2) p.1 with hlt | heq | hgt
    · refine ((hg₂_at p hp).continuousAt_fderiv one_ne_zero).congr ?_
      filter_upwards [hopen_gt.mem_nhds hlt] with q hq
      exact (ite_eq_left (le_of_lt hq)).symm
    · have hc₁ := (hg₁_at p hp).continuousAt_fderiv one_ne_zero
      have hc₂ := (hg₂_at p hp).continuousAt_fderiv one_ne_zero
      rw [Metric.continuousAt_iff] at hc₁ hc₂ ⊢
      intro δ hδ
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := hc₁ δ hδ
      obtain ⟨r₂, hr₂_pos, hr₂⟩ := hc₂ δ hδ
      refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun q hq ↦ ?_⟩
      have hp_eq : g' p = fderiv ℝ g₂ p := ite_eq_left heq.le
      rw [hp_eq]
      dsimp only [g']
      split_ifs with hle
      · exact hr₂ (hq.trans_le (min_le_right _ _))
      · rw [← hfd_eq p hp heq.symm]
        exact hr₁ (hq.trans_le (min_le_left _ _))
    · refine ((hg₁_at p hp).continuousAt_fderiv one_ne_zero).congr ?_
      filter_upwards [hopen_lt.mem_nhds hgt] with q hq
      exact (ite_eq_right (not_le.mpr hq)).symm
  have hg_fd : ∀ p ∈ W, HasFDerivAt g (g' p) p := by
    intro p hp
    rcases lt_trichotomy (φ p.2) p.1 with hlt | heq | hgt
    · rw [show g' p = fderiv ℝ g₂ p from ite_eq_left hlt.le]
      refine (((hg₂_at p hp).differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [hW.mem_nhds hp, hopen_gt.mem_nhds hlt] with q hqW hq
      exact heq₂ q hqW (le_of_lt hq)
    · have hgp₂ : g p = g₂ p := heq₂ p hp heq.le
      have hgp₁ : g p = g₁ p := heq₁ p hp heq.ge
      have hg'p : g' p = fderiv ℝ g₂ p := ite_eq_left heq.le
      have hd₂ : HasFDerivAt g₂ (g' p) p :=
        hg'p ▸ ((hg₂_at p hp).differentiableAt one_ne_zero).hasFDerivAt
      have hd₁ : HasFDerivAt g₁ (g' p) p := by
        rw [hg'p, ← hfd_eq p hp heq.symm]
        exact ((hg₁_at p hp).differentiableAt one_ne_zero).hasFDerivAt
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [hW.mem_nhds hp,
        Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hd₁) hc,
        Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hd₂) hc] with q hqW hq₁ hq₂
      rcases le_total (φ q.2) q.1 with hle | hle
      · rwa [heq₂ q hqW hle, hgp₂]
      · rwa [heq₁ q hqW hle, hgp₁]
    · rw [show g' p = fderiv ℝ g₁ p from ite_eq_right (not_le.mpr hgt)]
      refine (((hg₁_at p hp).differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [hW.mem_nhds hp, hopen_lt.mem_nhds hgt] with q hqW hq
      exact heq₁ q hqW (le_of_lt hq)
  exact contDiffAt_one_iff.mpr ⟨g', W, hW.mem_nhds hp₀, hg'_cont, hg_fd⟩

private lemma branch_psi_contDiffAt_and_inr {f_slope : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {σ₀ ξ₀ τ₀ : ℝ}
    (hcd : ContDiffAt ℝ 1 (fun r : ℝ × ℝ × ℝ ↦ traversingBranch f_slope r.1 r.2.1 r.2.2)
      (τ₀, σ₀, ξ₀))
    (hdτ : HasDerivAt (fun τ ↦ traversingBranch f_slope τ σ₀ ξ₀)
      (f_slope (traversingBranch f_slope τ₀ σ₀ ξ₀, τ₀)) τ₀)
    (hfAn : ContDiff ℝ 1 fAn) :
    ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ traversingBranch f_slope q.2 q.1.1 q.1.2 - fAn q.2)
      ((σ₀, ξ₀), τ₀) ∧
    (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ traversingBranch f_slope q.2 q.1.1 q.1.2 - fAn q.2)
      ((σ₀, ξ₀), τ₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) 1 =
      f_slope (traversingBranch f_slope τ₀ σ₀ ξ₀, τ₀) - deriv fAn τ₀ := by
  let Ψ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ traversingBranch f_slope q.2 q.1.1 q.1.2 - fAn q.2
  have hΨ_cd : ContDiffAt ℝ 1 Ψ ((σ₀, ξ₀), τ₀) :=
    (ContDiffAt.comp (g := fun r : ℝ × ℝ × ℝ ↦ traversingBranch f_slope r.1 r.2.1 r.2.2)
      ((σ₀, ξ₀), τ₀) hcd (contDiffAt_snd.prodMk contDiffAt_fst)).sub
      (ContDiffAt.comp (g := fAn) ((σ₀, ξ₀), τ₀) hfAn.contDiffAt contDiffAt_snd)
  refine ⟨hΨ_cd, ?_⟩
  have hΨ_fd := (hΨ_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hin : HasDerivAt (fun τ : ℝ ↦ ((σ₀, ξ₀), τ)) (0, 1) τ₀ :=
    (hasDerivAt_const τ₀ (σ₀, ξ₀)).prodMk (hasDerivAt_id τ₀)
  have hd_comp := HasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ ↦ ((σ₀, ξ₀), τ)) τ₀ hΨ_fd hin
  have hd_rhs : HasDerivAt (Ψ ∘ fun τ : ℝ ↦ ((σ₀, ξ₀), τ))
      (f_slope (traversingBranch f_slope τ₀ σ₀ ξ₀, τ₀) - deriv fAn τ₀) τ₀ :=
    hdτ.sub (hfAn.differentiable one_ne_zero τ₀).hasDerivAt
  simpa only [Ψ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
    hd_comp.unique hd_rhs

private lemma exists_gt_root_and_bound_of_hasDerivAt {φ φ' : ℝ → ℝ} {a ε : ℝ}
    (hε : 0 < ε) (hneg : φ a < 0) (hd : ∀ s ≥ a, HasDerivAt φ (φ' s) s)
    (hgt : ∀ s ≥ a, φ s < 0 → ε < φ' s)
    (huniq : ∀ r₁ ≥ a, ∀ r₂ ≥ a, φ r₁ = 0 → φ r₂ = 0 → r₁ = r₂) :
    ∃ τ > a, φ τ = 0 ∧ τ - a ≤ -φ a / ε := by
  have hcont : ContinuousOn φ (Set.Ici a) := fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt
  have hex : ∃ τ ≥ a, φ τ = 0 := by
    by_contra hno; push Not at hno
    have hneg_all : ∀ s ≥ a, φ s < 0 := fun s hs ↦ by
      by_contra hge; push Not at hge
      obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc hs (hcont.mono Icc_subset_Ici_self)
        ⟨hneg.le, (lt_of_le_of_ne hge (Ne.symm (hno s hs))).le⟩
      exact hno r hrIcc.1 hr0
    let τ₁ : ℝ := a + (1 - φ a) / ε
    have hτ₁_gt : a < τ₁ := lt_add_of_pos_right a (div_pos (by linarith) hε)
    obtain ⟨c, hcIoo, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hτ₁_gt
      (hcont.mono Icc_subset_Ici_self) fun s hs ↦ hd s hs.1.le
    have hmvt : ε * (τ₁ - a) < φ τ₁ - φ a := (lt_div_iff₀ (sub_pos.mpr hτ₁_gt)).mp
      (hc_eq ▸ hgt c hcIoo.1.le (hneg_all c hcIoo.1.le))
    have hmul : ε * (τ₁ - a) = 1 - φ a := by dsimp only [τ₁]; field_simp [hε.ne']; ring
    linarith [hneg_all τ₁ hτ₁_gt.le]
  obtain ⟨τ, hτ_ge, hτ0⟩ := hex
  have hτ_gt : a < τ := lt_of_le_of_ne hτ_ge fun hEq ↦ by linarith [hEq ▸ hτ0]
  obtain ⟨c, hcIoo, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hτ_gt
    (hcont.mono Icc_subset_Ici_self) fun s hs ↦ hd s hs.1.le
  have hc_neg : φ c < 0 := by
    by_contra hge; push Not at hge
    obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc hcIoo.1.le (hcont.mono Icc_subset_Ici_self)
      ⟨hneg.le, hge⟩
    linarith [huniq r hrIcc.1 τ hτ_ge hr0 hτ0, hcIoo.2, hrIcc.2]
  have hmvt : ε * (τ - a) ≤ φ τ - φ a := (le_div_iff₀ (sub_pos.mpr hτ_gt)).mp
    (hc_eq ▸ (hgt c hcIoo.1.le hc_neg).le)
  exact ⟨τ, hτ_gt, hτ0, (le_div_iff₀ hε).mpr (by linarith)⟩

end IntersectingHelpers

section DomainInternal

variable {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {ε : ℝ}
  (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
  (hop : HasDuhemOperatorOn D f₁ f₂) (hAn_mem : ∀ ξ, (fAn ξ, ξ) ∈ D)
  (hfAn : ContDiff ℝ 1 fAn) (hε : 0 < ε)
  (h₂ : ∀ σ ξ, (σ, ξ) ∈ D → fAn ξ < σ → deriv fAn ξ + ε < f₂ (σ, ξ))
  (h₁ : ∀ σ ξ, (σ, ξ) ∈ D → σ < fAn ξ → deriv fAn ξ + ε < f₁ (σ, ξ))
include hD hf₁ hf₂ hop hAn_mem hfAn hε h₂ h₁

private lemma root_unique_on {σ ξ a b : ℝ} (hp : (σ, ξ) ∈ D)
    (ha : traversingFunction f₁ f₂ a σ ξ = fAn a)
    (hb : traversingFunction f₁ f₂ b σ ξ = fAn b) : a = b := by
  have hf₂_le := deriv_fAn_add_eps_le_f2 hD hf₂.continuousOn hAn_mem h₂
  have hf₁_le := deriv_fAn_add_eps_le_f1 hD hf₁.continuousOn hAn_mem h₁
  let φ : ℝ → ℝ := fun τ ↦ traversingFunction f₁ f₂ τ σ ξ - fAn τ
  have hφ_cont : Continuous φ :=
    (continuous_traversingFunction hD hf₁ hf₂ hop hp).sub hfAn.continuous
  have hfAn_d : ∀ τ, HasDerivAt fAn (deriv fAn τ) τ :=
    fun τ ↦ (hfAn.differentiable one_ne_zero τ).hasDerivAt
  refine eq_of_roots_of_pos_oneSided_deriv hφ_cont (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    (sub_eq_zero.mpr ha) (sub_eq_zero.mpr hb)
  · have htr : traversingFunction f₁ f₂ r σ ξ = fAn r := sub_eq_zero.mp hr
    rcases lt_or_ge r ξ with hlt | hge
    · refine ⟨f₂ (fAn r, r) - deriv fAn r, by linarith [hf₂_le r], ?_⟩
      have hd := (hasDerivAt_traversingFunction_of_lt hD hf₁ hf₂ hop hp hlt).sub (hfAn_d r)
      rw [htr] at hd
      exact hd.hasDerivWithinAt
    · refine ⟨f₁ (fAn r, r) - deriv fAn r, by linarith [hf₁_le r], ?_⟩
      have hd := ((hasDerivWithinAt_traversingFunction_Ici hD hf₁ hf₂ hop hp hge).mono
        (Ici_subset_Ici.mpr hge)).sub (hfAn_d r).hasDerivWithinAt
      rwa [htr] at hd
  · have htr : traversingFunction f₁ f₂ r σ ξ = fAn r := sub_eq_zero.mp hr
    rcases le_or_gt r ξ with hle | hgt
    · refine ⟨f₂ (fAn r, r) - deriv fAn r, by linarith [hf₂_le r], ?_⟩
      have hd := ((hasDerivWithinAt_traversingFunction_Iic hD hf₁ hf₂ hop hp hle).mono
        (Iic_subset_Iic.mpr hle)).sub (hfAn_d r).hasDerivWithinAt
      rwa [htr] at hd
    · refine ⟨f₁ (fAn r, r) - deriv fAn r, by linarith [hf₁_le r], ?_⟩
      have hd := (hasDerivAt_traversingFunction_of_gt hD hf₁ hf₂ hop hp hgt).sub (hfAn_d r)
      rw [htr] at hd
      exact hd.hasDerivWithinAt

private lemma exists_lt_root_and_bound_on {σ ξ : ℝ} (hp : (σ, ξ) ∈ D) (hgt : fAn ξ < σ) :
    ∃ τ < ξ, traversingFunction f₁ f₂ τ σ ξ = fAn τ ∧ ξ - τ ≤ (σ - fAn ξ) / ε := by
  let φ : ℝ → ℝ := fun s ↦ fAn (-s) - traversingBranch f₂ (-s) σ ξ
  have hneg : φ (-ξ) < 0 := by dsimp only [φ]; rw [neg_neg, traversingBranch_self]; linarith
  have hd : ∀ s ≥ -ξ, HasDerivAt φ (f₂ (traversingBranch f₂ (-s) σ ξ, -s) - deriv fAn (-s)) s :=
    fun s hs ↦ ((((hfAn.differentiable one_ne_zero (-s)).hasDerivAt).sub
      (hasDerivAt_traversingBranch_f2_tau_of_le hD hf₁ hf₂ hop hp (by linarith))).comp s
      (hasDerivAt_neg s)).congr_deriv (by ring)
  obtain ⟨s₀, hs₀_gt, hs₀_0, hs₀_bd⟩ := exists_gt_root_and_bound_of_hasDerivAt hε hneg hd
    (fun s hs hφs ↦ by
      have hm := traversingBranch_mem_of_le hD hf₁ hf₂ hop hp (by linarith : -s ≤ ξ)
      linarith [h₂ (traversingBranch f₂ (-s) σ ξ) (-s) hm (by dsimp only [φ] at hφs; linarith)])
    (fun r₁ hr₁ r₂ hr₂ h₁_0 h₂_0 ↦ neg_inj.mp (root_unique_on hD hf₁ hf₂ hop hAn_mem hfAn hε h₂ h₁
      hp (by rw [traversingFunction_of_le f₁ f₂ (by linarith)]; linarith [h₁_0])
      (by rw [traversingFunction_of_le f₁ f₂ (by linarith)]; linarith [h₂_0])))
  refine ⟨-s₀, by linarith, ?_, ?_⟩
  · rw [traversingFunction_of_lt f₁ f₂ (by linarith)]
    dsimp only [φ] at hs₀_0; linarith
  · dsimp only [φ] at hs₀_bd
    rw [neg_neg, traversingBranch_self, neg_sub] at hs₀_bd
    linarith

private lemma exists_gt_root_and_bound_on {σ ξ : ℝ} (hp : (σ, ξ) ∈ D) (hlt : σ < fAn ξ) :
    ∃ τ > ξ, traversingFunction f₁ f₂ τ σ ξ = fAn τ ∧ τ - ξ ≤ (fAn ξ - σ) / ε := by
  let φ : ℝ → ℝ := fun s ↦ traversingBranch f₁ s σ ξ - fAn s
  have hneg : φ ξ < 0 := by dsimp only [φ]; rw [traversingBranch_self]; linarith
  have hd : ∀ s ≥ ξ, HasDerivAt φ (f₁ (traversingBranch f₁ s σ ξ, s) - deriv fAn s) s :=
    fun s hs ↦ (hasDerivAt_traversingBranch_f1_tau_of_ge hD hf₁ hf₂ hop hp hs).sub
      (hfAn.differentiable one_ne_zero s).hasDerivAt
  obtain ⟨τ, hτ_gt, hτ0, hτ_bd⟩ := exists_gt_root_and_bound_of_hasDerivAt hε hneg hd
    (fun s hs hφs ↦ by
      have hm := traversingBranch_mem_of_ge hD hf₁ hf₂ hop hp hs
      linarith [h₁ (traversingBranch f₁ s σ ξ) s hm (by dsimp only [φ] at hφs; linarith)])
    (fun r₁ hr₁ r₂ hr₂ h₁_0 h₂_0 ↦ root_unique_on hD hf₁ hf₂ hop hAn_mem hfAn hε h₂ h₁ hp
      (by rw [traversingFunction_of_ge f₁ f₂ hr₁]; exact sub_eq_zero.mp h₁_0)
      (by rw [traversingFunction_of_ge f₁ f₂ hr₂]; exact sub_eq_zero.mp h₂_0))
  refine ⟨τ, hτ_gt, ?_, ?_⟩
  · rw [traversingFunction_of_ge f₁ f₂ hτ_gt.le]; exact sub_eq_zero.mp hτ0
  · dsimp only [φ] at hτ_bd
    rw [traversingBranch_self, show -(σ - fAn ξ) = fAn ξ - σ by ring] at hτ_bd
    exact hτ_bd

private lemma existsUnique_and_bounds_on {σ ξ : ℝ} (hp : (σ, ξ) ∈ D) :
    (∃! τ : ℝ, traversingFunction f₁ f₂ τ σ ξ = fAn τ) ∧
    ∀ τ, traversingFunction f₁ f₂ τ σ ξ = fAn τ →
      (fAn ξ ≤ σ → τ ≤ ξ) ∧ (σ < fAn ξ → ξ < τ) ∧ |τ - ξ| ≤ |σ - fAn ξ| / ε := by
  have huniq : ∀ a b, traversingFunction f₁ f₂ a σ ξ = fAn a →
      traversingFunction f₁ f₂ b σ ξ = fAn b → a = b :=
    fun a b ha hb ↦ root_unique_on hD hf₁ hf₂ hop hAn_mem hfAn hε h₂ h₁ hp ha hb
  rcases lt_trichotomy (fAn ξ) σ with hgt | heq | hlt
  · obtain ⟨τ₀, hτ₀_lt, hτ₀_root, hτ₀_bd⟩ :=
      exists_lt_root_and_bound_on hD hf₁ hf₂ hop hAn_mem hfAn hε h₂ h₁ hp hgt
    refine ⟨⟨τ₀, hτ₀_root, fun y hy ↦ huniq y τ₀ hy hτ₀_root⟩, fun τ hτ ↦ ?_⟩
    rw [huniq τ τ₀ hτ hτ₀_root]
    refine ⟨fun _ ↦ hτ₀_lt.le, fun h ↦ (not_lt_of_gt hgt h).elim, ?_⟩
    rw [abs_of_neg (sub_neg.mpr hτ₀_lt), neg_sub, abs_of_pos (sub_pos.mpr hgt)]
    exact hτ₀_bd
  · have hself : traversingFunction f₁ f₂ ξ σ ξ = fAn ξ := by
      rw [traversingFunction_self, heq]
    refine ⟨⟨ξ, hself, fun y hy ↦ huniq y ξ hy hself⟩, fun τ hτ ↦ ?_⟩
    rw [huniq τ ξ hτ hself, sub_self, abs_zero, ← heq, sub_self, abs_zero, zero_div]
    exact ⟨fun _ ↦ le_rfl, fun h ↦ (lt_irrefl _ h).elim, le_rfl⟩
  · obtain ⟨τ₀, hτ₀_gt, hτ₀_root, hτ₀_bd⟩ :=
      exists_gt_root_and_bound_on hD hf₁ hf₂ hop hAn_mem hfAn hε h₂ h₁ hp hlt
    refine ⟨⟨τ₀, hτ₀_root, fun y hy ↦ huniq y τ₀ hy hτ₀_root⟩, fun τ hτ ↦ ?_⟩
    rw [huniq τ τ₀ hτ hτ₀_root]
    refine ⟨fun h ↦ (not_le_of_gt hlt h).elim, fun _ ↦ hτ₀_gt, ?_⟩
    rw [abs_of_pos (sub_pos.mpr hτ₀_gt), abs_of_neg (sub_neg.mpr hlt), neg_sub]
    exact hτ₀_bd

end DomainInternal

section SmoothnessHelpers

private lemma psi_contDiffAt_and_invertible {f : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {ε σ₀ ξ₀ τ₀ : ℝ}
    (hcd : ContDiffAt ℝ 1 (fun r : ℝ × ℝ × ℝ ↦ traversingBranch f r.1 r.2.1 r.2.2) (τ₀, σ₀, ξ₀))
    (hdτ : HasDerivAt (fun τ ↦ traversingBranch f τ σ₀ ξ₀)
      (f (traversingBranch f τ₀ σ₀ ξ₀, τ₀)) τ₀)
    (hfAn : ContDiff ℝ 1 fAn) (hε : 0 < ε)
    (hroot : traversingBranch f τ₀ σ₀ ξ₀ = fAn τ₀)
    (hle : deriv fAn τ₀ + ε ≤ f (fAn τ₀, τ₀)) :
    ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ traversingBranch f q.2 q.1.1 q.1.2 - fAn q.2)
      ((σ₀, ξ₀), τ₀) ∧
    (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ traversingBranch f q.2 q.1.1 q.1.2 - fAn q.2)
      ((σ₀, ξ₀), τ₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
  have ⟨hΨ_cd, hinr⟩ := branch_psi_contDiffAt_and_inr hcd hdτ hfAn
  refine ⟨hΨ_cd, isInvertible_of_apply_one_ne_zero ?_⟩
  rw [hinr, hroot]
  linarith

private lemma fderiv_implicit_at_curve {f : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {ξ : ℝ}
    (hcd : ContDiffAt ℝ 1 (fun r : ℝ × ℝ × ℝ ↦ traversingBranch f r.1 r.2.1 r.2.2)
      (ξ, fAn ξ, ξ))
    (hdτ : HasDerivAt (fun τ ↦ traversingBranch f τ (fAn ξ) ξ)
      (f (traversingBranch f ξ (fAn ξ) ξ, ξ)) ξ)
    (hdξ : deriv (fun s ↦ traversingBranch f ξ (fAn ξ) s) ξ =
      -f (fAn ξ, ξ) * deriv (fun s ↦ traversingBranch f ξ s ξ) (fAn ξ))
    (hfAn : ContDiff ℝ 1 fAn) (hne : f (fAn ξ, ξ) - deriv fAn ξ ≠ 0)
    (hg_diff : DifferentiableAt ℝ g (fAn ξ, ξ)) (hg_self : g (fAn ξ, ξ) = ξ)
    (hg_zero : (fun q : ℝ × ℝ ↦ traversingBranch f (g q) q.1 q.2 - fAn (g q)) =ᶠ[𝓝 (fAn ξ, ξ)]
      fun _ ↦ 0)
    (v : ℝ × ℝ) :
    fderiv ℝ g (fAn ξ, ξ) v =
      (f (fAn ξ, ξ) * v.2 - v.1) / (f (fAn ξ, ξ) - deriv fAn ξ) := by
  let Ψ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ traversingBranch f q.2 q.1.1 q.1.2 - fAn q.2
  let p₀ : ℝ × ℝ := (fAn ξ, ξ)
  let u₀ : (ℝ × ℝ) × ℝ := (p₀, ξ)
  have ⟨hΨ_cd, hinr⟩ := branch_psi_contDiffAt_and_inr hcd hdτ hfAn
  have hΨ_fd : HasFDerivAt Ψ (fderiv ℝ Ψ u₀) u₀ := (hΨ_cd.differentiableAt one_ne_zero).hasFDerivAt
  set M := fderiv ℝ Ψ u₀
  have hM₃ : M (0, 1) = f (fAn ξ, ξ) - deriv fAn ξ := by
    have h := hinr
    rw [traversingBranch_self] at h
    simpa only [Ψ, p₀, u₀, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using h
  have hM₁ : M ((1, 0), 0) = 1 := by
    have hin₁ : HasDerivAt (fun s : ℝ ↦ ((s, ξ), ξ)) ((1, 0), 0) (fAn ξ) :=
      ((hasDerivAt_id (fAn ξ)).prodMk (hasDerivAt_const (fAn ξ) ξ)).prodMk
        (hasDerivAt_const (fAn ξ) ξ)
    have hd₁ : HasDerivAt (Ψ ∘ fun s : ℝ ↦ ((s, ξ), ξ)) 1 (fAn ξ) := by
      have heq : (Ψ ∘ fun s : ℝ ↦ ((s, ξ), ξ)) = fun s ↦ s - fAn ξ :=
        funext fun s ↦ by dsimp only [Function.comp_apply, Ψ]; rw [traversingBranch_self]
      rw [heq]
      exact (hasDerivAt_id (fAn ξ)).sub_const (fAn ξ)
    exact (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ ((s, ξ), ξ)) (fAn ξ) hΨ_fd hin₁).unique
      hd₁
  have hM₂ : M ((0, 1), 0) = -f (fAn ξ, ξ) := by
    have hin₂ : HasDerivAt (fun s : ℝ ↦ ((fAn ξ, s), ξ)) ((0, 1), 0) ξ :=
      ((hasDerivAt_const ξ (fAn ξ)).prodMk (hasDerivAt_id ξ)).prodMk (hasDerivAt_const ξ ξ)
    have hd_comp :=
      (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ ((fAn ξ, s), ξ)) ξ hΨ_fd hin₂).deriv
    change deriv (fun s : ℝ ↦ traversingBranch f ξ (fAn ξ) s - fAn ξ) ξ = M ((0, 1), 0) at hd_comp
    rw [deriv_sub_const, hdξ,
      show (fun s : ℝ ↦ traversingBranch f ξ s ξ) = id from
        funext fun s ↦ traversingBranch_self f s ξ,
      deriv_id, mul_one] at hd_comp
    exact hd_comp.symm
  have hΨ_fd' : HasFDerivAt Ψ M (p₀, g p₀) := by rwa [hg_self]
  have hcomp_fd : HasFDerivAt (Ψ ∘ fun q : ℝ × ℝ ↦ (q, g q))
      (M.comp ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (fderiv ℝ g p₀))) p₀ :=
    HasFDerivAt.comp (f := fun q : ℝ × ℝ ↦ (q, g q)) p₀ hΨ_fd'
      ((hasFDerivAt_id p₀).prodMk hg_diff.hasFDerivAt)
  have hzero_ev : (Ψ ∘ fun q : ℝ × ℝ ↦ (q, g q)) =ᶠ[𝓝 p₀] fun _ ↦ 0 := hg_zero
  have hzero_fd : HasFDerivAt (Ψ ∘ fun q : ℝ × ℝ ↦ (q, g q)) 0 p₀ :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p₀).congr_of_eventuallyEq hzero_ev
  have hval0 : M (v, fderiv ℝ g p₀ v) = 0 := by
    have heq_clm := hcomp_fd.unique hzero_fd
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] using
      DFunLike.congr_fun heq_clm v
  have hdecomp : ((v, fderiv ℝ g p₀ v) : (ℝ × ℝ) × ℝ) =
      v.1 • (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) + v.2 • (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) +
      (fderiv ℝ g p₀ v) • ((0 : ℝ × ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hdecomp, M.map_add, M.map_add, M.map_smul, M.map_smul, M.map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, hM₁, hM₂, hM₃] at hval0
  rw [eq_div_iff hne]
  linarith

private lemma exists_open_implicit_branch {Ψ : (ℝ × ℝ) × ℝ → ℝ} {q₀ : ℝ × ℝ} {ξ₀ : ℝ}
    (hΨ_cd : ContDiffAt ℝ 1 Ψ (q₀, ξ₀))
    (hi : (fderiv ℝ Ψ (q₀, ξ₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ q₀ ∈ U ∧
      ContDiffOn ℝ 1 (hΨ_cd.implicitFunction one_ne_zero hi) U := by
  obtain ⟨S, hS_sub, hS_open, hqS⟩ := mem_nhds_iff.mp (hΨ_cd.eventually (by simp))
  have hΨ_on : ContDiffOn ℝ 1 Ψ S := fun u hu ↦ (hS_sub hu).contDiffWithinAt
  exact ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hΨ_on hS_open hqS one_ne_zero hi

private lemma contDiffAt_intersecting_curve {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ}
    {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ} {ε ξ₀ : ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn)
    (hfAn : ContDiff ℝ 1 fAn) (hε : 0 < ε)
    (hf₂_le : ∀ τ, deriv fAn τ + ε ≤ f₂ (fAn τ, τ))
    (hf₁_le : ∀ τ, deriv fAn τ + ε ≤ f₁ (fAn τ, τ))
    (hΛ_root : ∀ p ∈ D, traversingFunction f₁ f₂ (Λ p) p.1 p.2 = fAn (Λ p))
    (hΛ_props : ∀ p ∈ D, (fAn p.2 ≤ p.1 → Λ p ≤ p.2) ∧ (p.1 < fAn p.2 → p.2 < Λ p) ∧
      |Λ p - p.2| ≤ |p.1 - fAn p.2| / ε)
    (hΛ_self : ∀ ξ, Λ (fAn ξ, ξ) = ξ) :
    ContDiffAt ℝ 1 Λ (fAn ξ₀, ξ₀) := by
  let q₀ : ℝ × ℝ := (fAn ξ₀, ξ₀)
  have hp₀ : q₀ ∈ D := ((isAnhysteresisFunctionOn_iff D _ fAn).mp hAn).1 ξ₀
  let Ψ₂ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ traversingBranch f₂ q.2 q.1.1 q.1.2 - fAn q.2
  let Ψ₁ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ traversingBranch f₁ q.2 q.1.1 q.1.2 - fAn q.2
  have htend_Λ : Tendsto Λ (𝓝 q₀) (𝓝 ξ₀) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let B : ℝ × ℝ → ℝ := fun p ↦ |p.1 - fAn p.2| / ε + |p.2 - ξ₀|
    have hB_cont : Continuous B :=
      (((continuous_fst.sub (hfAn.continuous.comp continuous_snd)).abs).div_const ε).add
        (continuous_snd.sub continuous_const).abs
    have hB0 : B q₀ = 0 := by simp [B, q₀]
    filter_upwards [hD.mem_nhds hp₀,
      hB_cont.continuousAt.eventually (hB0 ▸ Iio_mem_nhds hδ)] with p hpD hpB
    rw [Real.dist_eq]
    have htri : |Λ p - ξ₀| ≤ |Λ p - p.2| + |p.2 - ξ₀| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (Λ p - p.2) (p.2 - ξ₀)
    exact (htri.trans (add_le_add (hΛ_props p hpD).2.2 le_rfl)).trans_lt hpB
  have htend_pair : Tendsto (fun p : ℝ × ℝ ↦ (p, Λ p)) (𝓝 q₀) (𝓝 (q₀, ξ₀)) :=
    continuousAt_id.tendsto.prodMk_nhds htend_Λ
  have ⟨hΨ₂_cd, hi₂⟩ := psi_contDiffAt_and_invertible
    (contDiffAt_traversingBranch_f2_of_le hD hf₁ hf₂ hop hp₀ le_rfl)
    (hasDerivAt_traversingBranch_f2_tau_of_le hD hf₁ hf₂ hop hp₀ le_rfl)
    hfAn hε (traversingBranch_self f₂ (fAn ξ₀) ξ₀) (hf₂_le ξ₀)
  have ⟨hΨ₁_cd, hi₁⟩ := psi_contDiffAt_and_invertible
    (contDiffAt_traversingBranch_f1_of_ge hD hf₁ hf₂ hop hp₀ le_rfl)
    (hasDerivAt_traversingBranch_f1_tau_of_ge hD hf₁ hf₂ hop hp₀ le_rfl)
    hfAn hε (traversingBranch_self f₁ (fAn ξ₀) ξ₀) (hf₁_le ξ₀)
  obtain ⟨U₂, hU₂_open, hq₀U₂, hΛ₂_on⟩ := exists_open_implicit_branch hΨ₂_cd hi₂
  obtain ⟨U₁, hU₁_open, hq₀U₁, hΛ₁_on⟩ := exists_open_implicit_branch hΨ₁_cd hi₁
  let Λ₂ := hΨ₂_cd.implicitFunction one_ne_zero hi₂
  let Λ₁ := hΨ₁_cd.implicitFunction one_ne_zero hi₁
  have hΨ₂_0 : Ψ₂ (q₀, ξ₀) = 0 := by dsimp only [Ψ₂, q₀]; rw [traversingBranch_self, sub_self]
  have hΨ₁_0 : Ψ₁ (q₀, ξ₀) = 0 := by dsimp only [Ψ₁, q₀]; rw [traversingBranch_self, sub_self]
  have hev_all : ∀ᶠ p : ℝ × ℝ in 𝓝 q₀,
      p ∈ D ∧ p ∈ U₁ ∧ p ∈ U₂ ∧ Ψ₂ (p, Λ₂ p) = 0 ∧ Ψ₁ (p, Λ₁ p) = 0 ∧
      (Ψ₂ (p, Λ p) = 0 ↔ Λ₂ p = Λ p) ∧ (Ψ₁ (p, Λ p) = 0 ↔ Λ₁ p = Λ p) := by
    filter_upwards [hD.mem_nhds hp₀, hU₁_open.mem_nhds hq₀U₁, hU₂_open.mem_nhds hq₀U₂,
      hΨ₂_cd.eventually_apply_implicitFunction one_ne_zero hi₂,
      hΨ₁_cd.eventually_apply_implicitFunction one_ne_zero hi₁,
      htend_pair.eventually (hΨ₂_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hi₂),
      htend_pair.eventually (hΨ₁_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hi₁)]
      with p h1 h2 h3 h4 h5 h6 h7
    change Ψ₂ (p, Λ₂ p) = Ψ₂ (q₀, ξ₀) at h4
    change Ψ₁ (p, Λ₁ p) = Ψ₁ (q₀, ξ₀) at h5
    change Ψ₂ (p, Λ p) = Ψ₂ (q₀, ξ₀) ↔ Λ₂ p = Λ p at h6
    change Ψ₁ (p, Λ p) = Ψ₁ (q₀, ξ₀) ↔ Λ₁ p = Λ p at h7
    rw [hΨ₂_0] at h4 h6
    rw [hΨ₁_0] at h5 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨W, hW_sub, hW_open, hq₀W⟩ := mem_nhds_iff.mp hev_all
  have heq₂_W : ∀ p ∈ W, fAn p.2 ≤ p.1 → Λ p = Λ₂ p := fun p hpW hle ↦ by
    obtain ⟨hpD, -, -, -, -, hiff₂, -⟩ := hW_sub hpW
    have hz : Ψ₂ (p, Λ p) = 0 := by
      dsimp only [Ψ₂]
      rw [← traversingFunction_of_le f₁ f₂ ((hΛ_props p hpD).1 hle), hΛ_root p hpD, sub_self]
    exact (hiff₂.mp hz).symm
  have heq₁_W : ∀ p ∈ W, p.1 ≤ fAn p.2 → Λ p = Λ₁ p := fun p hpW hle ↦ by
    obtain ⟨hpD, -, -, -, -, -, hiff₁⟩ := hW_sub hpW
    have hΛ_ge : p.2 ≤ Λ p := hle.lt_or_eq.elim (fun h ↦ ((hΛ_props p hpD).2.1 h).le)
      fun h ↦ by rw [show p = (fAn p.2, p.2) from Prod.ext h rfl, hΛ_self]
    have hz : Ψ₁ (p, Λ p) = 0 := by
      dsimp only [Ψ₁]
      rw [← traversingFunction_of_ge f₁ f₂ hΛ_ge, hΛ_root p hpD, sub_self]
    exact (hiff₁.mp hz).symm
  refine contDiffAt_one_of_paste hW_open hq₀W hfAn.continuous
    (hΛ₁_on.mono fun p hpW ↦ (hW_sub hpW).2.1) (hΛ₂_on.mono fun p hpW ↦ (hW_sub hpW).2.2.1)
    heq₂_W heq₁_W fun p hpW hp_curve ↦ ?_
  set ξ : ℝ := p.2
  rw [show p = (fAn ξ, ξ) from Prod.ext hp_curve rfl] at hpW ⊢
  have hpD : (fAn ξ, ξ) ∈ D := (hW_sub hpW).1
  have hΛ₁_diff : DifferentiableAt ℝ Λ₁ (fAn ξ, ξ) :=
    (hΛ₁_on.contDiffAt (hU₁_open.mem_nhds (hW_sub hpW).2.1)).differentiableAt one_ne_zero
  have hΛ₂_diff : DifferentiableAt ℝ Λ₂ (fAn ξ, ξ) :=
    (hΛ₂_on.contDiffAt (hU₂_open.mem_nhds (hW_sub hpW).2.2.1)).differentiableAt one_ne_zero
  have hΛ₁_ξ : Λ₁ (fAn ξ, ξ) = ξ := by rw [← heq₁_W (fAn ξ, ξ) hpW le_rfl, hΛ_self]
  have hΛ₂_ξ : Λ₂ (fAn ξ, ξ) = ξ := by rw [← heq₂_W (fAn ξ, ξ) hpW le_rfl, hΛ_self]
  have hΛ₁_z : (fun q : ℝ × ℝ ↦ Ψ₁ (q, Λ₁ q)) =ᶠ[𝓝 (fAn ξ, ξ)] fun _ ↦ 0 := by
    filter_upwards [hW_open.mem_nhds hpW] with q hqW using (hW_sub hqW).2.2.2.2.1
  have hΛ₂_z : (fun q : ℝ × ℝ ↦ Ψ₂ (q, Λ₂ q)) =ᶠ[𝓝 (fAn ξ, ξ)] fun _ ↦ 0 := by
    filter_upwards [hW_open.mem_nhds hpW] with q hqW using (hW_sub hqW).2.2.2.1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [fderiv_implicit_at_curve (contDiffAt_traversingBranch_f1_of_ge hD hf₁ hf₂ hop hpD le_rfl)
      (hasDerivAt_traversingBranch_f1_tau_of_ge hD hf₁ hf₂ hop hpD le_rfl)
      (deriv_traversingBranch_f1_xi_eq_of_ge hD hf₁ hf₂ hop hpD le_rfl)
      hfAn (by linarith [hf₁_le ξ]) hΛ₁_diff hΛ₁_ξ hΛ₁_z v,
    fderiv_implicit_at_curve (contDiffAt_traversingBranch_f2_of_le hD hf₁ hf₂ hop hpD le_rfl)
      (hasDerivAt_traversingBranch_f2_tau_of_le hD hf₁ hf₂ hop hpD le_rfl)
      (deriv_traversingBranch_f2_xi_eq_of_le hD hf₁ hf₂ hop hpD le_rfl)
      hfAn (by linarith [hf₂_le ξ]) hΛ₂_diff hΛ₂_ξ hΛ₂_z v, hAn.f1_eq_f2 ξ]

private lemma contDiffAt_intersecting_off_curve {D : Set (ℝ × ℝ)} {f f₁ f₂ : ℝ × ℝ → ℝ}
    {fAn : ℝ → ℝ} {Λ : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ} {ε : ℝ}
    (hD : IsOpen D) (hp₀ : p₀ ∈ D) (hfAn : ContDiff ℝ 1 fAn) (hε : 0 < ε)
    (hcd : ContDiffAt ℝ 1 (fun r : ℝ × ℝ × ℝ ↦ traversingBranch f r.1 r.2.1 r.2.2)
      (Λ p₀, p₀.1, p₀.2))
    (hdτ : HasDerivAt (fun τ ↦ traversingBranch f τ p₀.1 p₀.2)
      (f (traversingBranch f (Λ p₀) p₀.1 p₀.2, Λ p₀)) (Λ p₀))
    (hbr_root : traversingBranch f (Λ p₀) p₀.1 p₀.2 = fAn (Λ p₀))
    (hf_le : deriv fAn (Λ p₀) + ε ≤ f (fAn (Λ p₀), Λ p₀))
    (hΛ_unique : ∀ p ∈ D, ∀ τ, traversingFunction f₁ f₂ τ p.1 p.2 = fAn τ → τ = Λ p)
    (hev_side : ∀ {g : ℝ × ℝ → ℝ}, ContinuousAt g p₀ → g p₀ = Λ p₀ → ∀ᶠ p : ℝ × ℝ in 𝓝 p₀,
      traversingBranch f (g p) p.1 p.2 = traversingFunction f₁ f₂ (g p) p.1 p.2) :
    ContDiffAt ℝ 1 Λ p₀ := by
  let Ψ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ traversingBranch f q.2 q.1.1 q.1.2 - fAn q.2
  have ⟨hΨ_cd, hi⟩ := psi_contDiffAt_and_invertible hcd hdτ hfAn hε hbr_root hf_le
  let Λᵢ := hΨ_cd.implicitFunction one_ne_zero hi
  have hΛᵢ_cd : ContDiffAt ℝ 1 Λᵢ p₀ := hΨ_cd.contDiffAt_implicitFunction one_ne_zero hi
  have hΨ_zero : Ψ (p₀, Λ p₀) = 0 := sub_eq_zero.mpr hbr_root
  refine hΛᵢ_cd.congr_of_eventuallyEq ?_
  filter_upwards [hD.mem_nhds hp₀,
    hev_side hΛᵢ_cd.continuousAt (hΨ_cd.implicitFunction_apply_self one_ne_zero hi),
    hΨ_cd.eventually_apply_implicitFunction one_ne_zero hi] with p hpD hp_tr hp_eq
  change Ψ (p, Λᵢ p) = Ψ (p₀, Λ p₀) at hp_eq
  rw [hΨ_zero] at hp_eq
  exact (hΛ_unique p hpD (Λᵢ p) (hp_tr.symm.trans (sub_eq_zero.mp hp_eq))).symm

end SmoothnessHelpers

/-- **Pointwise existence and global uniqueness of the intersecting point on an open domain.**
Under the $C^1$ Duhem traversing hypotheses on an open domain $D \subseteq \mathbb{R}^2$ containing
the anhysteresis curve, for each $(\sigma, \xi) \in D$ there exists a *unique* $\tau \in \mathbb{R}$
solving $\omega_\Phi(\tau, \sigma, \xi) = f_{\mathrm{an}}(\tau)$. -/
theorem existsUnique_intersectingPointOn_of_c1_conditions {D : Set (ℝ × ℝ)}
    {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {ε : ℝ}
    (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
    (hop : HasDuhemOperatorOn D f₁ f₂) (hAn_mem : ∀ ξ, (fAn ξ, ξ) ∈ D)
    (hfAn : ContDiff ℝ 1 fAn) (hε : 0 < ε)
    (h₂ : ∀ σ ξ, (σ, ξ) ∈ D → fAn ξ < σ → deriv fAn ξ + ε < f₂ (σ, ξ))
    (h₁ : ∀ σ ξ, (σ, ξ) ∈ D → σ < fAn ξ → deriv fAn ξ + ε < f₁ (σ, ξ))
    {σ ξ : ℝ} (hp : (σ, ξ) ∈ D) :
    ∃! τ : ℝ, traversingFunction f₁ f₂ τ σ ξ = fAn τ :=
  (existsUnique_and_bounds_on hD hf₁ hf₂ hop hAn_mem hfAn hε h₂ h₁ hp).1

/-- **Pointwise existence and global uniqueness of the intersecting point on $\mathbb{R}^2$.**
Under global $C^1$ regularity of $f_1, f_2, f_{\mathrm{an}}$, global Duhem well-posedness, and the
uniform slope separation bounds $f_2(\sigma, \xi) > f_{\mathrm{an}}'(\xi) + \varepsilon$ above the
curve and $f_1(\sigma, \xi) > f_{\mathrm{an}}'(\xi) + \varepsilon$ below the curve, for every
$(\sigma, \xi) \in \mathbb{R}^2$ there is a unique $\tau \in \mathbb{R}$ solving
$\omega_\Phi(\tau, \sigma, \xi) = f_{\mathrm{an}}(\tau)$. -/
theorem existsUnique_intersectingPoint_of_c1_conditions {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ}
    {ε : ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (hop : HasGlobalDuhemOperator f₁ f₂) (hfAn : ContDiff ℝ 1 fAn) (hε : 0 < ε)
    (h₂ : ∀ σ ξ, fAn ξ < σ → deriv fAn ξ + ε < f₂ (σ, ξ))
    (h₁ : ∀ σ ξ, σ < fAn ξ → deriv fAn ξ + ε < f₁ (σ, ξ)) (σ ξ : ℝ) :
    ∃! τ : ℝ, traversingFunction f₁ f₂ τ σ ξ = fAn τ :=
  existsUnique_intersectingPointOn_of_c1_conditions isOpen_univ hf₁.contDiffOn hf₂.contDiffOn
    ((hasDuhemOperatorOn_univ_iff f₁ f₂).mpr hop) (fun _ ↦ trivial) hfAn hε
    (fun s x _ ↦ h₂ s x) (fun s x _ ↦ h₁ s x) trivial

/-- **Existence and $C^1$ regularity of the intersecting function on an open domain.**
If $f_1, f_2$ are $C^1$ on an open domain $D \subseteq \mathbb{R}^2$ supporting a Duhem operator,
$f_{\mathrm{an}} \in C^1(\mathbb{R})$ is an anhysteresis function on $D$, and there exists
$\varepsilon > 0$ such that $f_2(\sigma, \xi) > f_{\mathrm{an}}'(\xi) + \varepsilon$ whenever
$(\sigma, \xi) \in D$ with $\sigma > f_{\mathrm{an}}(\xi)$ and
$f_1(\sigma, \xi) > f_{\mathrm{an}}'(\xi) + \varepsilon$ whenever $(\sigma, \xi) \in D$ with
$\sigma < f_{\mathrm{an}}(\xi)$, then there exists $\Lambda : \mathbb{R}^2 \to \mathbb{R}$ which is
$C^1$ on $D$, satisfies `IsIntersectingFunctionOn D f₁ f₂ fAn Λ`, and yields a $C^1([0, \infty))$
composite $t \mapsto \Lambda(\Phi(u, y_0)(t), u(t))$ along every $u \in C^1([0, \infty))$ with
$(y_0, u(0)) \in D$. -/
theorem exists_isIntersectingFunctionOn_c1 {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ}
    {fAn : ℝ → ℝ} {ε : ℝ} (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D)
    (hf₂ : ContDiffOn ℝ 1 f₂ D) (hop : HasDuhemOperatorOn D f₁ f₂)
    (hAn : IsAnhysteresisFunctionOn D (duhemF f₁ f₂) fAn) (hfAn : ContDiff ℝ 1 fAn)
    (hε : 0 < ε) (h₂ : ∀ σ ξ, (σ, ξ) ∈ D → fAn ξ < σ → deriv fAn ξ + ε < f₂ (σ, ξ))
    (h₁ : ∀ σ ξ, (σ, ξ) ∈ D → σ < fAn ξ → deriv fAn ξ + ε < f₁ (σ, ξ)) :
    ∃ Λ : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 Λ D ∧ IsIntersectingFunctionOn D f₁ f₂ fAn Λ ∧
      ∀ u, IsC1OnNonneg u → ∀ y₀, (y₀, u 0) ∈ D →
        IsC1OnNonneg (fun t ↦ Λ (duhemOperator f₁ f₂ u y₀ t, u t)) := by
  classical
  have hAn_mem : ∀ ξ, (fAn ξ, ξ) ∈ D := ((isAnhysteresisFunctionOn_iff D _ fAn).mp hAn).1
  have hf₂_le := deriv_fAn_add_eps_le_f2 hD hf₂.continuousOn hAn_mem h₂
  have hf₁_le := deriv_fAn_add_eps_le_f1 hD hf₁.continuousOn hAn_mem h₁
  have hex_all : ∀ p : ℝ × ℝ, p ∈ D →
      (∃! τ : ℝ, traversingFunction f₁ f₂ τ p.1 p.2 = fAn τ) ∧
      ∀ τ, traversingFunction f₁ f₂ τ p.1 p.2 = fAn τ →
        (fAn p.2 ≤ p.1 → τ ≤ p.2) ∧ (p.1 < fAn p.2 → p.2 < τ) ∧
        |τ - p.2| ≤ |p.1 - fAn p.2| / ε :=
    fun p hp ↦ existsUnique_and_bounds_on hD hf₁ hf₂ hop hAn_mem hfAn hε h₂ h₁ hp
  let Λ : ℝ × ℝ → ℝ := fun p ↦
    if hp : p ∈ D then (hex_all p hp).1.choose else p.2
  have hΛ_root : ∀ p ∈ D, traversingFunction f₁ f₂ (Λ p) p.1 p.2 = fAn (Λ p) := fun p hp ↦ by
    dsimp only [Λ]; rw [dite_eq_left hp]; exact (hex_all p hp).1.choose_spec.1
  have hΛ_unique : ∀ p ∈ D, ∀ τ, traversingFunction f₁ f₂ τ p.1 p.2 = fAn τ → τ = Λ p :=
    fun p hp τ hτ ↦ by
      dsimp only [Λ]; rw [dite_eq_left hp]; exact (hex_all p hp).1.choose_spec.2 τ hτ
  have hΛ_props : ∀ p ∈ D, (fAn p.2 ≤ p.1 → Λ p ≤ p.2) ∧ (p.1 < fAn p.2 → p.2 < Λ p) ∧
      |Λ p - p.2| ≤ |p.1 - fAn p.2| / ε :=
    fun p hp ↦ (hex_all p hp).2 (Λ p) (hΛ_root p hp)
  have hΛ_self : ∀ ξ, Λ (fAn ξ, ξ) = ξ := fun ξ ↦
    (hΛ_unique (fAn ξ, ξ) (hAn_mem ξ) ξ (traversingFunction_self f₁ f₂ (fAn ξ) ξ)).symm
  have hΛ_inter : IsIntersectingFunctionOn D f₁ f₂ fAn Λ :=
    (isIntersectingFunctionOn_iff D f₁ f₂ fAn Λ).mpr
      ⟨hΛ_root, fun p hp ↦ ⟨(hΛ_props p hp).1, (hΛ_props p hp).2.1⟩⟩
  have hΛ_cd : ContDiffOn ℝ 1 Λ D := by
    intro p₀ hp₀
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_trichotomy (fAn p₀.2) p₀.1 with hgt | heq | hlt
    · have hΛ_lt : Λ p₀ < p₀.2 := lt_of_le_of_ne ((hΛ_props p₀ hp₀).1 hgt.le) fun hEq ↦ by
        have hr := hΛ_root p₀ hp₀; rw [hEq, traversingFunction_self] at hr; linarith
      refine contDiffAt_intersecting_off_curve hD hp₀ hfAn hε
        (contDiffAt_traversingBranch_f2_of_le hD hf₁ hf₂ hop hp₀ hΛ_lt.le)
        (hasDerivAt_traversingBranch_f2_tau_of_le hD hf₁ hf₂ hop hp₀ hΛ_lt.le)
        (by rw [← traversingFunction_of_lt f₁ f₂ hΛ_lt]; exact hΛ_root p₀ hp₀)
        (hf₂_le (Λ p₀)) hΛ_unique fun hc hself ↦ ?_
      exact (((continuousAt_snd.sub hc).eventually
        (Ioi_mem_nhds (sub_pos.mpr (hself ▸ hΛ_lt)))).mono fun p hp ↦
        (traversingFunction_of_lt f₁ f₂ (sub_pos.mp hp)).symm)
    · rw [show p₀ = (fAn p₀.2, p₀.2) from Prod.ext heq.symm rfl]
      exact contDiffAt_intersecting_curve hD hf₁ hf₂ hop hAn hfAn hε hf₂_le hf₁_le
        hΛ_root hΛ_props hΛ_self
    · have hΛ_gt : p₀.2 < Λ p₀ := (hΛ_props p₀ hp₀).2.1 hlt
      refine contDiffAt_intersecting_off_curve hD hp₀ hfAn hε
        (contDiffAt_traversingBranch_f1_of_ge hD hf₁ hf₂ hop hp₀ hΛ_gt.le)
        (hasDerivAt_traversingBranch_f1_tau_of_ge hD hf₁ hf₂ hop hp₀ hΛ_gt.le)
        (by rw [← traversingFunction_of_ge f₁ f₂ hΛ_gt.le]; exact hΛ_root p₀ hp₀)
        (hf₁_le (Λ p₀)) hΛ_unique fun hc hself ↦ ?_
      exact (((hc.sub continuousAt_snd).eventually
        (Ioi_mem_nhds (sub_pos.mpr (hself ▸ hΛ_gt)))).mono fun p hp ↦
        (traversingFunction_of_ge f₁ f₂ (sub_pos.mp hp).le).symm)
  refine ⟨Λ, hΛ_cd, hΛ_inter, fun u hu y₀ hy₀ ↦ ?_⟩
  have hy_sol := hop.isDuhemSolution_duhemOperator hu.isACOnNonneg hy₀
  have hy_mem := hop.duhemOperator_mem_of_isOpen hD hf₁ hf₂ hu.isACOnNonneg hy₀
  have hy_c1 : IsC1OnNonneg (duhemOperator f₁ f₂ u y₀) :=
    hy_sol.isC1OnNonneg hu hf₁.continuousOn hf₂.continuousOn hy_mem
  rw [isC1OnNonneg_iff] at hu hy_c1 ⊢
  exact hΛ_cd.comp (hy_c1.prodMk hu) hy_mem

/-- **Existence and $C^1$ regularity of the global intersecting function on $\mathbb{R}^2$.**
Assume $f_1, f_2 : \mathbb{R}^2 \to \mathbb{R}$ are $C^1$ and generate a globally well-posed Duhem
operator, $f_{\mathrm{an}} \in C^1(\mathbb{R})$ is an anhysteresis function for $(f_1, f_2)$, and
there exists $\varepsilon > 0$ such that $f_2(\sigma, \xi) > f_{\mathrm{an}}'(\xi) + \varepsilon$
whenever $\sigma > f_{\mathrm{an}}(\xi)$ and $f_1(\sigma, \xi) >
f_{\mathrm{an}}'(\xi) + \varepsilon$ whenever $\sigma < f_{\mathrm{an}}(\xi)$. Then there exists an
intersecting function $\Lambda \in C^1(\mathbb{R}^2, \mathbb{R})$ such that along every
$u \in C^1([0, \infty))$ and initial value $y_0 \in \mathbb{R}$, the composite
$t \mapsto \Lambda(\Phi(u, y_0)(t), u(t))$ belongs to $C^1([0, \infty))$. -/
theorem exists_isIntersectingFunction_c1 {f₁ f₂ : ℝ × ℝ → ℝ} {fAn : ℝ → ℝ} {ε : ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (hop : HasGlobalDuhemOperator f₁ f₂)
    (hAn : IsAnhysteresisFunction (duhemF f₁ f₂) fAn) (hfAn : ContDiff ℝ 1 fAn) (hε : 0 < ε)
    (h₂ : ∀ σ ξ, fAn ξ < σ → deriv fAn ξ + ε < f₂ (σ, ξ))
    (h₁ : ∀ σ ξ, σ < fAn ξ → deriv fAn ξ + ε < f₁ (σ, ξ)) :
    ∃ Λ : ℝ × ℝ → ℝ, ContDiff ℝ 1 Λ ∧ IsIntersectingFunction f₁ f₂ fAn Λ ∧
      ∀ u, IsC1OnNonneg u → ∀ y₀, IsC1OnNonneg (fun t ↦ Λ (duhemOperator f₁ f₂ u y₀ t, u t)) := by
  obtain ⟨Λ, hΛ_cd, hΛ_inter, hΛ_comp⟩ := exists_isIntersectingFunctionOn_c1 isOpen_univ
    hf₁.contDiffOn hf₂.contDiffOn ((hasDuhemOperatorOn_univ_iff f₁ f₂).mpr hop)
    ((isAnhysteresisFunctionOn_univ_iff _ fAn).mpr hAn) hfAn hε
    (fun σ ξ _ ↦ h₂ σ ξ) (fun σ ξ _ ↦ h₁ σ ξ)
  exact ⟨Λ, contDiffOn_univ.mp hΛ_cd,
    (isIntersectingFunctionOn_univ_iff f₁ f₂ fAn Λ).mp hΛ_inter,
    fun u hu y₀ ↦ hΛ_comp u hu y₀ trivial⟩

/-! ### Section 2: Counterexample to the un-swapped branch inequalities -/

section SwappedCounterexample

/-- First slope field `f₁(σ, ξ) = 2 + σ - ξ` in the counterexample to the un-swapped branch
inequalities. -/
def swappedCounterexampleF1 (p : ℝ × ℝ) : ℝ := 2 + p.1 - p.2

/-- Second slope field `f₂(σ, ξ) = 2 - (σ - ξ)` in the counterexample to the un-swapped branch
inequalities. -/
def swappedCounterexampleF2 (p : ℝ × ℝ) : ℝ := 2 - (p.1 - p.2)

theorem swappedCounterexampleF1_def (p : ℝ × ℝ) : swappedCounterexampleF1 p = 2 + p.1 - p.2 := rfl
theorem swappedCounterexampleF2_def (p : ℝ × ℝ) :
    swappedCounterexampleF2 p = 2 - (p.1 - p.2) := rfl

private lemma contDiff_swappedCounterexampleF1 : ContDiff ℝ 1 swappedCounterexampleF1 :=
  (contDiff_const.add contDiff_fst).sub contDiff_snd

private lemma contDiff_swappedCounterexampleF2 : ContDiff ℝ 1 swappedCounterexampleF2 :=
  contDiff_const.sub (contDiff_fst.sub contDiff_snd)

private lemma hasGlobalDuhemOperator_swappedCounterexample :
    HasGlobalDuhemOperator swappedCounterexampleF1 swappedCounterexampleF2 := by
  refine hasGlobalDuhemOperator_of_oneSidedLipschitz (l₁ := fun _ ↦ 1) (l₂ := fun _ ↦ 1)
    contDiff_swappedCounterexampleF1 contDiff_swappedCounterexampleF2
    continuous_const continuous_const (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) ?_ ?_
  · intro σ₁ σ₂ ξ
    simp only [swappedCounterexampleF1_def]
    nlinarith
  · intro σ₁ σ₂ ξ
    simp only [swappedCounterexampleF2_def]
    nlinarith

private lemma traversingFunction_swappedCounterexample_ne_id (τ : ℝ) :
    traversingFunction swappedCounterexampleF1 swappedCounterexampleF2 τ 1 0 ≠ id τ := by
  rcases le_total τ 0 with hle | hge
  · let x₂ : ℝ → ℝ := fun s ↦ s + 1
    have hx₂_br : IsTraversingBranchOn swappedCounterexampleF2 1 0 (uIcc 0 τ) x₂ := by
      rw [isTraversingBranchOn_iff]
      refine ⟨(continuous_id.add continuous_const).continuousOn, fun r _ ↦ ?_⟩
      have hconst : ∀ s, swappedCounterexampleF2 (x₂ s, s) = 1 := fun s ↦ by
        dsimp only [swappedCounterexampleF2, x₂]; ring
      simp only [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, x₂]
      ring
    have hval := traversingBranch_eq_of_isTraversingBranchOn isOpen_univ
      contDiff_swappedCounterexampleF2.contDiffOn hx₂_br (fun _ _ ↦ trivial) τ right_mem_uIcc
    rw [traversingFunction_of_le _ _ hle, hval]
    dsimp only [x₂, id]
    linarith
  · let x₁ : ℝ → ℝ := fun s ↦ s + 2 * Real.exp s - 1
    have hx₁_d : ∀ s, HasDerivAt x₁ (swappedCounterexampleF1 (x₁ s, s)) s := fun s ↦ by
      have hd := ((hasDerivAt_id s).add ((Real.hasDerivAt_exp s).const_mul 2)).sub_const 1
      refine hd.congr_deriv ?_
      dsimp only [swappedCounterexampleF1, x₁]
      ring
    have hx₁_cont : Continuous x₁ := by fun_prop
    have hx₁_br : IsTraversingBranchOn swappedCounterexampleF1 1 0 (uIcc 0 τ) x₁ := by
      rw [isTraversingBranchOn_iff]
      refine ⟨hx₁_cont.continuousOn, fun r _ ↦ ?_⟩
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hx₁_d s)
        ((Continuous.comp (f := fun s : ℝ ↦ (x₁ s, s)) contDiff_swappedCounterexampleF1.continuous
          (hx₁_cont.prodMk continuous_id)).intervalIntegrable 0 r)
      have hx₁_0 : x₁ 0 = 1 := by dsimp only [x₁]; rw [Real.exp_zero]; norm_num
      linarith
    have hval := traversingBranch_eq_of_isTraversingBranchOn isOpen_univ
      contDiff_swappedCounterexampleF1.contDiffOn hx₁_br (fun _ _ ↦ trivial) τ right_mem_uIcc
    rw [traversingFunction_of_ge _ _ hge, hval]
    dsimp only [x₁, id]
    linarith [Real.one_le_exp hge]

/-- **Counterexample to the un-swapped branch inequalities.**
The affine $C^1$ slopes `swappedCounterexampleF1` and `swappedCounterexampleF2` generate a globally
well-posed Duhem operator with strictly increasing $C^1$ anhysteresis function $f_{\mathrm{an}} =
\mathrm{id}$ and satisfy the un-swapped inequalities $f_1(\sigma, \xi) > f_{\mathrm{an}}'(\xi) +
1/2$ for $\sigma > f_{\mathrm{an}}(\xi)$ and $f_2(\sigma, \xi) > f_{\mathrm{an}}'(\xi) + 1/2$ for
$\sigma < f_{\mathrm{an}}(\xi)$, yet from $(\sigma, \xi) = (1, 0)$ the traversing curve satisfies
$\omega_\Phi(\tau, 1, 0) \neq \tau$ for all $\tau \in \mathbb{R}$, so no intersecting function
exists. -/
theorem not_exists_intersectingFunction_of_swapped_slopes :
    ContDiff ℝ 1 swappedCounterexampleF1 ∧
    ContDiff ℝ 1 swappedCounterexampleF2 ∧
    HasGlobalDuhemOperator swappedCounterexampleF1 swappedCounterexampleF2 ∧
    IsAnhysteresisFunction (duhemF swappedCounterexampleF1 swappedCounterexampleF2) id ∧
    StrictMono (id : ℝ → ℝ) ∧
    ContDiff ℝ 1 (id : ℝ → ℝ) ∧
    (0 : ℝ) < 1 / 2 ∧
    (∀ σ ξ, id ξ < σ → deriv (id : ℝ → ℝ) ξ + 1 / 2 < swappedCounterexampleF1 (σ, ξ)) ∧
    (∀ σ ξ, σ < id ξ → deriv (id : ℝ → ℝ) ξ + 1 / 2 < swappedCounterexampleF2 (σ, ξ)) ∧
    (∀ τ : ℝ,
      traversingFunction swappedCounterexampleF1 swappedCounterexampleF2 τ 1 0 ≠ id τ) ∧
    (¬ ∃ Λ : ℝ × ℝ → ℝ, ∀ σ ξ,
      traversingFunction swappedCounterexampleF1 swappedCounterexampleF2 (Λ (σ, ξ)) σ ξ =
        id (Λ (σ, ξ))) ∧
    ¬ ∃ Λ : ℝ × ℝ → ℝ,
      IsIntersectingFunction swappedCounterexampleF1 swappedCounterexampleF2 id Λ := by
  refine ⟨contDiff_swappedCounterexampleF1, contDiff_swappedCounterexampleF2,
    hasGlobalDuhemOperator_swappedCounterexample, ?_, strictMono_id, contDiff_id, by norm_num,
    ?_, ?_, traversingFunction_swappedCounterexample_ne_id, ?_, ?_⟩
  · rw [isAnhysteresisFunction_iff]
    intro σ ξ
    rw [duhemF_def, swappedCounterexampleF1_def, swappedCounterexampleF2_def, id_eq]
    constructor <;> intro h <;> linarith
  · intro σ ξ hgt
    rw [id_eq] at hgt
    rw [deriv_id, swappedCounterexampleF1_def]
    linarith
  · intro σ ξ hlt
    rw [id_eq] at hlt
    rw [deriv_id, swappedCounterexampleF2_def]
    linarith
  · rintro ⟨Λ, hΛ⟩
    exact traversingFunction_swappedCounterexample_ne_id (Λ (1, 0)) (hΛ 1 0)
  · rintro ⟨Λ, hΛ⟩
    exact traversingFunction_swappedCounterexample_ne_id (Λ (1, 0))
      (((isIntersectingFunction_iff _ _ _ _).mp hΛ).1 1 0)

end SwappedCounterexample

/-! ### Section 3: Exponential Duhem benchmark model -/

section ExponentialBenchmark

/-- First slope field `f₁(σ, ξ) = exp(0.5 (-1.2 σ + ξ)) + 0.83` of the exponential Duhem benchmark
model. -/
noncomputable def expDuhemF1 (p : ℝ × ℝ) : ℝ := Real.exp (0.5 * (-1.2 * p.1 + p.2)) + 0.83

/-- Second slope field `f₂(σ, ξ) = exp(0.5 (1.2 σ - ξ)) + 0.83` of the exponential Duhem benchmark
model. -/
noncomputable def expDuhemF2 (p : ℝ × ℝ) : ℝ := Real.exp (0.5 * (1.2 * p.1 - p.2)) + 0.83

/-- Exact anhysteresis function `fAn(ξ) = (5 / 6) ξ` of the exponential Duhem benchmark model. -/
noncomputable def expDuhemAnhysteresis (ξ : ℝ) : ℝ := (5 / 6 : ℝ) * ξ

theorem expDuhemF1_def (p : ℝ × ℝ) :
    expDuhemF1 p = Real.exp (0.5 * (-1.2 * p.1 + p.2)) + 0.83 := rfl

theorem expDuhemF2_def (p : ℝ × ℝ) :
    expDuhemF2 p = Real.exp (0.5 * (1.2 * p.1 - p.2)) + 0.83 := rfl

theorem expDuhemAnhysteresis_def (ξ : ℝ) : expDuhemAnhysteresis ξ = (5 / 6 : ℝ) * ξ := rfl

/-- `C¹` regularity of `expDuhemF1`. -/
theorem contDiff_expDuhemF1 : ContDiff ℝ 1 expDuhemF1 :=
  (Real.contDiff_exp.comp
    (contDiff_const.mul ((contDiff_const.mul contDiff_fst).add contDiff_snd))).add contDiff_const

/-- `C¹` regularity of `expDuhemF2`. -/
theorem contDiff_expDuhemF2 : ContDiff ℝ 1 expDuhemF2 :=
  (Real.contDiff_exp.comp
    (contDiff_const.mul ((contDiff_const.mul contDiff_fst).sub contDiff_snd))).add contDiff_const

/-- `C¹` regularity of `expDuhemAnhysteresis`. -/
theorem contDiff_expDuhemAnhysteresis : ContDiff ℝ 1 expDuhemAnhysteresis :=
  contDiff_const.mul contDiff_id

/-- Strict monotonicity of `expDuhemAnhysteresis`. -/
theorem strictMono_expDuhemAnhysteresis : StrictMono expDuhemAnhysteresis :=
  fun _ _ h ↦ mul_lt_mul_of_pos_left h (by norm_num)

/-- Global well-posedness of the exponential Duhem benchmark operator. -/
theorem hasGlobalDuhemOperator_expDuhem : HasGlobalDuhemOperator expDuhemF1 expDuhemF2 := by
  refine hasGlobalDuhemOperator_of_oneSidedLipschitz (l₁ := fun _ ↦ 0) (l₂ := fun _ ↦ 0)
    contDiff_expDuhemF1 contDiff_expDuhemF2 continuous_const continuous_const
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) ?_ ?_
  · intro σ₁ σ₂ ξ
    simp only [zero_mul]
    have hanti : Antitone (fun σ : ℝ ↦ expDuhemF1 (σ, ξ)) := fun a b hab ↦ by
      simp only [expDuhemF1_def]
      linarith [Real.exp_le_exp.mpr (by linarith : 0.5 * (-1.2 * b + ξ) ≤ 0.5 * (-1.2 * a + ξ))]
    rcases le_total σ₁ σ₂ with hle | hle
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr (hanti hle))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) (sub_nonpos.mpr (hanti hle))
  · intro σ₁ σ₂ ξ
    simp only [zero_mul, neg_zero]
    have hmono : Monotone (fun σ : ℝ ↦ expDuhemF2 (σ, ξ)) := fun a b hab ↦ by
      simp only [expDuhemF2_def]
      linarith [Real.exp_le_exp.mpr (by linarith : 0.5 * (1.2 * a - ξ) ≤ 0.5 * (1.2 * b - ξ))]
    rcases le_total σ₁ σ₂ with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (hmono hle))
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hmono hle))

/-- `expDuhemAnhysteresis` (`fAn(ξ) = (5 / 6) ξ`) is the exact anhysteresis function of the
exponential Duhem benchmark model. -/
theorem isAnhysteresisFunction_expDuhem :
    IsAnhysteresisFunction (duhemF expDuhemF1 expDuhemF2) expDuhemAnhysteresis := by
  rw [isAnhysteresisFunction_iff]
  intro σ ξ
  rw [duhemF_def, expDuhemF1_def, expDuhemF2_def, expDuhemAnhysteresis_def]
  constructor
  · intro h
    have hexp : Real.exp (0.5 * (-1.2 * σ + ξ)) = Real.exp (0.5 * (1.2 * σ - ξ)) := by linarith
    linarith [Real.exp_injective hexp]
  · rintro rfl
    have harg : 0.5 * (-1.2 * ((5 / 6 : ℝ) * ξ) + ξ) =
        0.5 * (1.2 * ((5 / 6 : ℝ) * ξ) - ξ) := by ring
    rw [harg]
    ring

/-- The exponential Duhem benchmark model satisfies the clockwise direction sign condition
with respect to `expDuhemAnhysteresis`. -/
theorem hasClockwiseDirectionSign_expDuhem :
    HasClockwiseDirectionSign (duhemF expDuhemF1 expDuhemF2) expDuhemAnhysteresis := by
  rw [hasClockwiseDirectionSign_iff]
  intro σ ξ
  rw [duhemF_def, expDuhemF1_def, expDuhemF2_def, expDuhemAnhysteresis_def]
  refine ⟨fun hle ↦ ?_, fun hgt ↦ ?_⟩
  · have hexp := Real.exp_le_exp.mpr (by linarith : 0.5 * (1.2 * σ - ξ) ≤ 0.5 * (-1.2 * σ + ξ))
    linarith
  · have hexp := Real.exp_lt_exp.mpr (by linarith : 0.5 * (-1.2 * σ + ξ) < 0.5 * (1.2 * σ - ξ))
    linarith

/-- Existence of a $C^1$ intersecting function for the exponential Duhem benchmark model. -/
theorem exists_isIntersectingFunction_c1_expDuhem :
    ∃ Λ : ℝ × ℝ → ℝ, ContDiff ℝ 1 Λ ∧
      IsIntersectingFunction expDuhemF1 expDuhemF2 expDuhemAnhysteresis Λ ∧
      ∀ u, IsC1OnNonneg u → ∀ y₀,
        IsC1OnNonneg (fun t ↦ Λ (duhemOperator expDuhemF1 expDuhemF2 u y₀ t, u t)) := by
  have hderiv : ∀ ξ, deriv expDuhemAnhysteresis ξ = 5 / 6 := fun ξ ↦ by
    have hd : HasDerivAt expDuhemAnhysteresis (5 / 6 * 1) ξ :=
      (hasDerivAt_id ξ).const_mul (5 / 6 : ℝ)
    simpa only [mul_one] using hd.deriv
  refine exists_isIntersectingFunction_c1 contDiff_expDuhemF1 contDiff_expDuhemF2
    hasGlobalDuhemOperator_expDuhem isAnhysteresisFunction_expDuhem
    contDiff_expDuhemAnhysteresis (ε := 1 / 2) (by norm_num) ?_ ?_
  · intro σ ξ hgt
    rw [hderiv ξ, expDuhemF2_def]
    rw [expDuhemAnhysteresis_def] at hgt
    have hexp : 1 < Real.exp (0.5 * (1.2 * σ - ξ)) := Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  · intro σ ξ hlt
    rw [hderiv ξ, expDuhemF1_def]
    rw [expDuhemAnhysteresis_def] at hlt
    have hexp : 1 < Real.exp (0.5 * (-1.2 * σ + ξ)) := Real.one_lt_exp_iff.mpr (by linarith)
    linarith

/-- The two-decimal rounded line `ξ ↦ 0.83 * ξ` is not an exact anhysteresis function of the
exponential Duhem benchmark model. -/
theorem expDuhem_not_anhysteresis_at_rounded :
    ¬ IsAnhysteresisFunction (duhemF expDuhemF1 expDuhemF2) (fun ξ ↦ 0.83 * ξ) := by
  intro h
  have heq := h.f1_eq_f2 1
  rw [expDuhemF1_def, expDuhemF2_def] at heq
  have hexp : Real.exp (0.5 * (-1.2 * (0.83 * 1) + 1)) =
      Real.exp (0.5 * (1.2 * (0.83 * 1) - 1)) := by linarith
  have hlin := Real.exp_injective hexp
  norm_num at hlin

end ExponentialBenchmark

end Papers.arxiv_1201_2035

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

public import Papers.arxiv_1201_2035.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.LocalFlow
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Traversing Curves, Joint $C^1$ Regularity, Intersecting Functions, and Clockwise Storage

Theory of the Duhem traversing branches and concatenated traversing function $\omega_\Phi$,
uniqueness and representation via the Duhem operator on open $C^1$ domains, joint $C^1$
differentiability and exact partial derivatives of traversing branches, representation of Duhem
trajectories under monotone and antitone absolutely continuous inputs, intersecting function
predicates, and the clockwise storage function $H_{\circlearrowright}$ from Ruiyue Ouyang,
Vincent Andrieu, and Bayu Jayawardhana, *On the Characterization of the Duhem Hysteresis Operator
with Clockwise Input-Output Dynamics* (`arXiv:1201.2035v2`, Systems & Control Letters, 2013),
formalized in Lean with standard axioms in namespace `Papers.arxiv_1201_2035`.

## Main declarations

* **Traversing branches & traversing function**: `IsTraversingBranchOn`,
  `traversingBranch`, `traversingFunction`,
  `eqOn_uIcc_of_isTraversingBranchOn`,
  `traversingBranch_eq_of_isTraversingBranchOn`,
  `isTraversingBranchOn_traversingBranch_of_exists`,
  `traversingBranch_cocycle_of_isTraversingBranchOn`.
* **Joint $C^1$ smoothness & partial derivatives**:
  `eventually_isTraversingBranchOn_traversingBranch`,
  `contDiffAt_traversingBranch`, `hasDerivAt_traversingBranch_tau`,
  `deriv_traversingBranch_sigma_pos`, `deriv_traversingBranch_xi_eq`.
* **Duhem operator connection, ODE equations & monotone/antitone AC inputs**:
  `traversingBranch_eq_duhemOperator_of_ge`,
  `traversingFunction_eq_duhemOperator_of_ge`,
  `traversingFunction_sub_eq_integral_of_ge`,
  `hasDerivWithinAt_traversingFunction_Ici`,
  `hasDerivAt_traversingFunction_of_gt`,
  `traversingBranch_eq_duhemOperator_of_le`,
  `traversingFunction_eq_duhemOperator_of_le`,
  `traversingFunction_sub_eq_integral_of_le`,
  `hasDerivWithinAt_traversingFunction_Iic`,
  `hasDerivAt_traversingFunction_of_lt`,
  `continuous_traversingFunction`, `continuousAt_traversingFunction`,
  `contDiffAt_traversingFunction_of_gt`, `contDiffAt_traversingFunction_of_lt`,
  `traversingFunction_cocycle_of_ge`, `traversingFunction_cocycle_of_le`,
  `isDuhemSolution_traversingFunction_of_monotoneOn`,
  `duhemOperator_eq_traversingFunction_of_monotoneOn`,
  `isDuhemSolution_traversingFunction_of_antitoneOn`,
  `duhemOperator_eq_traversingFunction_of_antitoneOn`.
* **Intersecting functions & clockwise storage**: `IsIntersectingFunctionOn`,
  `IsIntersectingFunction`, `clockwiseStorage`.

## Source correspondence

* Section 3.2 (`\label{wcurve}` and monotone/antitone input remark), Section 3.3 (intersecting
  function definition), Section 3.4, and Appendix A (`C^1` regularity of
  $\omega_\Phi$ via smooth dependence on initial conditions).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1201_2035

open Filter MeasureTheory Set
open scoped NNReal Topology

/-! ### Section 1: Traversing branches, traversing function, and uniqueness -/

section TraversingDefs

/-- Integral curve predicate for a traversing branch of slope `f` from `(σ, ξ)` on `I ⊆ ℝ`. -/
def IsTraversingBranchOn (f : ℝ × ℝ → ℝ) (σ ξ : ℝ) (I : Set ℝ) (x : ℝ → ℝ) : Prop :=
  ContinuousOn x I ∧ ∀ τ ∈ I, x τ - σ = ∫ s in ξ..τ, f (x s, s)

theorem isTraversingBranchOn_def (f : ℝ × ℝ → ℝ) (σ ξ : ℝ) (I : Set ℝ) (x : ℝ → ℝ) :
    IsTraversingBranchOn f σ ξ I x =
      (ContinuousOn x I ∧ ∀ τ ∈ I, x τ - σ = ∫ s in ξ..τ, f (x s, s)) := rfl

@[simp, grind =]
theorem isTraversingBranchOn_iff (f : ℝ × ℝ → ℝ) (σ ξ : ℝ) (I : Set ℝ) (x : ℝ → ℝ) :
    IsTraversingBranchOn f σ ξ I x ↔
      ContinuousOn x I ∧ ∀ τ ∈ I, x τ - σ = ∫ s in ξ..τ, f (x s, s) := Iff.rfl

/-- Continuity of a traversing branch on `I`. -/
theorem IsTraversingBranchOn.continuousOn {f : ℝ × ℝ → ℝ} {σ ξ : ℝ} {I : Set ℝ} {x : ℝ → ℝ}
    (hx : IsTraversingBranchOn f σ ξ I x) : ContinuousOn x I := hx.1

/-- Integral equation for a traversing branch on `I`. -/
theorem IsTraversingBranchOn.sub_eq_integral {f : ℝ × ℝ → ℝ} {σ ξ : ℝ} {I : Set ℝ} {x : ℝ → ℝ}
    (hx : IsTraversingBranchOn f σ ξ I x) {τ : ℝ} (hτ : τ ∈ I) :
    x τ - σ = ∫ s in ξ..τ, f (x s, s) := hx.2 τ hτ

/-- A traversing branch on `I` takes the value `σ` at `ξ` whenever `ξ ∈ I`. -/
theorem IsTraversingBranchOn.apply_self {f : ℝ × ℝ → ℝ} {σ ξ : ℝ} {I : Set ℝ} {x : ℝ → ℝ}
    (hx : IsTraversingBranchOn f σ ξ I x) (hξ : ξ ∈ I) : x ξ = σ := by
  have h := hx.sub_eq_integral hξ; rw [intervalIntegral.integral_same] at h; exact sub_eq_zero.mp h

/-- Monotonicity of `IsTraversingBranchOn` when shrinking the domain `I`. -/
theorem IsTraversingBranchOn.mono {f : ℝ × ℝ → ℝ} {σ ξ : ℝ} {I J : Set ℝ} {x : ℝ → ℝ}
    (hx : IsTraversingBranchOn f σ ξ I x) (hJI : J ⊆ I) : IsTraversingBranchOn f σ ξ J x :=
  ⟨hx.1.mono hJI, fun τ hτ ↦ hx.2 τ (hJI hτ)⟩

/-- Canonical traversing branch `ω(τ, σ, ξ)` for a slope field `f`, selecting the value at `τ` of a
solution on `uIcc ξ τ` when one exists (guarded to equal `σ` at `τ = ξ`) and `σ` otherwise. -/
noncomputable def traversingBranch (f : ℝ × ℝ → ℝ) (τ σ ξ : ℝ) : ℝ :=
  @dite _ (∃ x, IsTraversingBranchOn f σ ξ (uIcc ξ τ) x) (Classical.propDecidable _)
    (fun h ↦ @ite _ (τ = ξ) (Classical.propDecidable _) σ (Classical.choose h τ)) (fun _ ↦ σ)

theorem traversingBranch_def (f : ℝ × ℝ → ℝ) (τ σ ξ : ℝ) :
    traversingBranch f τ σ ξ =
      @dite _ (∃ x, IsTraversingBranchOn f σ ξ (uIcc ξ τ) x) (Classical.propDecidable _)
        (fun h ↦ @ite _ (τ = ξ) (Classical.propDecidable _) σ (Classical.choose h τ))
        (fun _ ↦ σ) := rfl

@[simp, grind =]
theorem traversingBranch_self (f : ℝ × ℝ → ℝ) (σ ξ : ℝ) : traversingBranch f ξ σ ξ = σ := by
  rw [traversingBranch_def]; split_ifs <;> simp_all

private lemma traversingBranch_eq_choose_of_exists {f : ℝ × ℝ → ℝ} {τ σ ξ : ℝ}
    (hex : ∃ x, IsTraversingBranchOn f σ ξ (uIcc ξ τ) x) :
    traversingBranch f τ σ ξ = Classical.choose hex τ := by
  rw [traversingBranch_def, dite_eq_left hex]
  split_ifs with hτ
  · subst hτ; exact ((Classical.choose_spec hex).apply_self left_mem_uIcc).symm
  · rfl

/-- The Duhem traversing function `ω_Φ(τ, σ, ξ)`, concatenating `ω_{Φ,2}` on `(-∞, ξ)` and `ω_{Φ,1}`
on `[ξ, ∞)`. -/
noncomputable def traversingFunction (f₁ f₂ : ℝ × ℝ → ℝ) (τ σ ξ : ℝ) : ℝ :=
  if τ < ξ then traversingBranch f₂ τ σ ξ else traversingBranch f₁ τ σ ξ

theorem traversingFunction_def (f₁ f₂ : ℝ × ℝ → ℝ) (τ σ ξ : ℝ) :
    traversingFunction f₁ f₂ τ σ ξ =
      if τ < ξ then traversingBranch f₂ τ σ ξ else traversingBranch f₁ τ σ ξ := rfl

@[simp, grind =]
theorem traversingFunction_self (f₁ f₂ : ℝ × ℝ → ℝ) (σ ξ : ℝ) :
    traversingFunction f₁ f₂ ξ σ ξ = σ := by simp [traversingFunction_def]

/-- For `τ < ξ`, `traversingFunction` agrees with the `f₂` traversing branch. -/
theorem traversingFunction_of_lt (f₁ f₂ : ℝ × ℝ → ℝ) {τ σ ξ : ℝ} (h : τ < ξ) :
    traversingFunction f₁ f₂ τ σ ξ = traversingBranch f₂ τ σ ξ := ite_eq_left h

/-- For `τ ≤ ξ`, `traversingFunction` agrees with the `f₂` traversing branch. -/
theorem traversingFunction_of_le (f₁ f₂ : ℝ × ℝ → ℝ) {τ σ ξ : ℝ} (h : τ ≤ ξ) :
    traversingFunction f₁ f₂ τ σ ξ = traversingBranch f₂ τ σ ξ := by
  rcases h.eq_or_lt with rfl | hlt; · simp
  exact ite_eq_left hlt

/-- For `ξ ≤ τ`, `traversingFunction` agrees with the `f₁` traversing branch. -/
theorem traversingFunction_of_ge (f₁ f₂ : ℝ × ℝ → ℝ) {τ σ ξ : ℝ} (h : ξ ≤ τ) :
    traversingFunction f₁ f₂ τ σ ξ = traversingBranch f₁ τ σ ξ := ite_eq_right (not_lt.mpr h)

end TraversingDefs

section Uniqueness

private lemma isTraversingBranchOn_neg {f : ℝ × ℝ → ℝ} {σ ξ τ : ℝ} {x : ℝ → ℝ}
    (hx : IsTraversingBranchOn f σ ξ (uIcc ξ τ) x) :
    IsTraversingBranchOn (fun p ↦ -f (p.1, -p.2)) σ (-ξ) (uIcc (-ξ) (-τ)) (fun s ↦ x (-s)) := by
  have hmaps : MapsTo Neg.neg (uIcc (-ξ) (-τ)) (uIcc ξ τ) := fun s hs ↦ by
    rcases le_total ξ τ with hle | hle
    · rw [uIcc_of_ge (neg_le_neg hle)] at hs; rw [uIcc_of_le hle]
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · rw [uIcc_of_le (neg_le_neg hle)] at hs; rw [uIcc_of_ge hle]
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨hx.1.comp continuous_neg.continuousOn hmaps, fun s hs ↦ ?_⟩
  rw [hx.2 (-s) (hmaps hs), intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_neg (fun r ↦ f (x r, r)), neg_neg,
    intervalIntegral.integral_symm]

private lemma eqOn_Icc_of_isTraversingBranchOn_ge {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {σ ξ τ : ℝ} {x₁ x₂ : ℝ → ℝ} (hle_ξτ : ξ ≤ τ) (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D)
    (hx₁ : IsTraversingBranchOn f σ ξ (Icc ξ τ) x₁) (hmem : ∀ s ∈ Icc ξ τ, (x₁ s, s) ∈ D)
    (hx₂ : IsTraversingBranchOn f σ ξ (Icc ξ τ) x₂) : EqOn x₁ x₂ (Icc ξ τ) := by
  intro T hT; by_contra hne
  have hinit₁ := hx₁.apply_self (left_mem_Icc.mpr hle_ξτ)
  have hinit₂ := hx₂.apply_self (left_mem_Icc.mpr hle_ξτ)
  let A : Set ℝ := {t ∈ Icc ξ T | ∀ s ∈ Icc ξ t, x₁ s = x₂ s}
  have hA_ne : A.Nonempty := ⟨ξ, ⟨le_rfl, hT.1⟩, fun s hs ↦ by
    rw [le_antisymm hs.2 hs.1, hinit₁, hinit₂]⟩
  have hA_bdd : BddAbove A := ⟨T, fun _ ht ↦ ht.1.2⟩
  set t₀ : ℝ := sSup A
  have ht₀ : t₀ ∈ Icc ξ T := ⟨hA_ne.some_mem.1.1.trans (le_csSup hA_bdd hA_ne.some_mem),
    csSup_le hA_ne fun _ ht ↦ ht.1.2⟩
  have hlt : ∀ s ∈ Ico ξ t₀, x₁ s = x₂ s := fun s hs ↦
    let ⟨_, haA, hsa⟩ := exists_lt_of_lt_csSup hA_ne hs.2; haA.2 s ⟨hs.1, hsa.le⟩
  have ht₀_b : t₀ ∈ Icc ξ τ := ⟨ht₀.1, ht₀.2.trans hT.2⟩
  have ht₀_eq : x₁ t₀ = x₂ t₀ := by
    rcases ht₀.1.eq_or_lt with h0 | hpos
    · rw [← h0, hinit₁, hinit₂]
    · have hc : ContinuousWithinAt (fun s ↦ x₁ s - x₂ s) (Iio t₀) t₀ :=
        ((hx₁.1.sub hx₂.1) t₀ ht₀_b).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
          ⟨Ioo ξ (τ + 1), isOpen_Ioo, ⟨hpos, by linarith [ht₀_b.2]⟩,
            fun s hs ↦ ⟨hs.1.1.le, hs.2.le.trans ht₀_b.2⟩⟩)
      have hev : (fun s ↦ x₁ s - x₂ s) =ᶠ[𝓝[Iio t₀] t₀] 0 := by
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [Ioi_mem_nhds hpos] with s hs_gt hs_lt
        exact sub_eq_zero.mpr (hlt s ⟨hs_gt.le, hs_lt⟩)
      exact sub_eq_zero.mp (tendsto_nhds_unique hc (tendsto_const_nhds.congr' hev.symm))
  have hle : ∀ s ∈ Icc ξ t₀, x₁ s = x₂ s := fun s hs ↦
    hs.2.eq_or_lt.elim (fun h ↦ h ▸ ht₀_eq) (fun h ↦ hlt s ⟨hs.1, h⟩)
  have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀.2 fun hEq ↦ hne (hle T ⟨hT.1, hEq.symm.le⟩)
  obtain ⟨K, U, hU, hLip⟩ :=
    (hf.contDiffAt (hD.mem_nhds (hmem t₀ ht₀_b))).exists_lipschitzOnWith
  have hc₁ : ContinuousWithinAt (fun s ↦ (x₁ s, s)) (Icc ξ τ) t₀ :=
    hx₁.1.prodMk continuousOn_id t₀ ht₀_b
  have hc₂ : ContinuousWithinAt (fun s ↦ (x₂ s, s)) (Icc ξ τ) t₀ :=
    hx₂.1.prodMk continuousOn_id t₀ ht₀_b
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp
    (inter_mem (hc₁ hU) (hc₂ (by dsimp only; rwa [← ht₀_eq])))
  let δ : ℝ := min (min (ε / 2) (T - t₀)) (1 / (2 * ((K : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hε_pos) (sub_pos.mpr ht₀_lt)) (by positivity)
  have hδ_T : t₀ + δ ≤ T := by
    linarith [min_le_left (min (ε / 2) (T - t₀)) (1 / (2 * ((K : ℝ) + 1))),
      min_le_right (ε / 2) (T - t₀)]
  have hsub_b : ∀ s ∈ Icc t₀ (t₀ + δ), s ∈ Metric.ball t₀ ε ∩ Icc ξ τ := fun s hs ↦
    ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, min_le_left (min (ε / 2) (T - t₀)) (1 / (2 * ((K : ℝ) + 1))),
          min_le_left (ε / 2) (T - t₀)],
     ht₀.1.trans hs.1, hs.2.trans (hδ_T.trans hT.2)⟩
  have hg₁_cont : ContinuousOn (fun r ↦ f (x₁ r, r)) (Icc ξ (t₀ + δ)) :=
    hf.continuousOn.comp ((hx₁.1.prodMk continuousOn_id).mono
      (Icc_subset_Icc_right (hδ_T.trans hT.2)))
      fun r hr ↦ hmem r ⟨hr.1, hr.2.trans (hδ_T.trans hT.2)⟩
  have hg₂_cont : ContinuousOn (fun r ↦ f (x₂ r, r)) (Icc ξ (t₀ + δ)) := by
    rw [← Icc_union_Icc_eq_Icc ht₀.1 (by linarith : t₀ ≤ t₀ + δ)]
    refine ((hg₁_cont.mono (Icc_subset_Icc_right (by linarith))).congr
      fun r hr ↦ congrArg (fun z ↦ f (z, r)) (hle r hr).symm).union_of_isClosed
      ?_ isClosed_Icc isClosed_Icc
    exact hLip.continuousOn.comp ((hx₂.1.prodMk continuousOn_id).mono
      fun r hr ↦ (hsub_b r hr).2) fun r hr ↦ (hε (hsub_b r hr)).2
  have hdiff_int : ∀ s ∈ Icc t₀ (t₀ + δ),
      x₁ s - x₂ s = ∫ r in t₀..s, (f (x₁ r, r) - f (x₂ r, r)) := fun s hs ↦ by
    have hi₁a : IntervalIntegrable (fun r ↦ f (x₁ r, r)) volume ξ t₀ := (hg₁_cont.mono (by
      rw [uIcc_of_le ht₀.1]; exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
    have hi₁b : IntervalIntegrable (fun r ↦ f (x₁ r, r)) volume t₀ s := (hg₁_cont.mono (by
      rw [uIcc_of_le hs.1]; exact Icc_subset_Icc ht₀.1 hs.2)).intervalIntegrable
    have hi₂a : IntervalIntegrable (fun r ↦ f (x₂ r, r)) volume ξ t₀ := (hg₂_cont.mono (by
      rw [uIcc_of_le ht₀.1]; exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
    have hi₂b : IntervalIntegrable (fun r ↦ f (x₂ r, r)) volume t₀ s := (hg₂_cont.mono (by
      rw [uIcc_of_le hs.1]; exact Icc_subset_Icc ht₀.1 hs.2)).intervalIntegrable
    linarith [intervalIntegral.integral_add_adjacent_intervals hi₁a hi₁b,
      intervalIntegral.integral_add_adjacent_intervals hi₂a hi₂b,
      intervalIntegral.integral_sub hi₁b hi₂b,
      hx₁.2 s (hsub_b s hs).2, hx₁.2 t₀ ht₀_b, hx₂.2 s (hsub_b s hs).2, hx₂.2 t₀ ht₀_b]
  obtain ⟨sm, hsm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith))
    (((hx₁.1.sub hx₂.1).mono fun s hs ↦ (hsub_b s hs).2).abs)
  have hM_bound : |x₁ sm - x₂ sm| ≤ (1 / 2) * |x₁ sm - x₂ sm| := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun r ↦ f (x₁ r, r) - f (x₂ r, r)) (C := (K : ℝ) * |x₁ sm - x₂ sm|)
      (a := t₀) (b := sm) fun r hr ↦ by
        rw [uIoc_of_le hsm.1] at hr
        have hrb : r ∈ Icc t₀ (t₀ + δ) := ⟨hr.1.le, hr.2.trans hsm.2⟩
        have hlip := hLip.dist_le_mul (x₁ r, r) (hε (hsub_b r hrb)).1
          (x₂ r, r) (hε (hsub_b r hrb)).2
        rw [Real.dist_eq, show dist (x₁ r, r) (x₂ r, r) = |x₁ r - x₂ r| by
          simp [Prod.dist_eq, Real.dist_eq]] at hlip
        rw [Real.norm_eq_abs]
        exact hlip.trans (mul_le_mul_of_nonneg_left (hmax hrb) (NNReal.coe_nonneg K))
    rw [← hdiff_int sm hsm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsm.1)] at hnorm
    have hKδ : (K : ℝ) * (sm - t₀) ≤ 1 / 2 := calc
      (K : ℝ) * (sm - t₀) ≤ ((K : ℝ) + 1) * δ :=
        mul_le_mul (by linarith) (by linarith [hsm.2]) (sub_nonneg.mpr hsm.1) (by positivity)
      _ ≤ ((K : ℝ) + 1) * (1 / (2 * ((K : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 1 / 2 := by field_simp
    nlinarith [abs_nonneg (x₁ sm - x₂ sm)]
  have hM0 : |x₁ sm - x₂ sm| = 0 := le_antisymm (by linarith) (abs_nonneg _)
  have heq_loc : EqOn x₁ x₂ (Icc t₀ (t₀ + δ)) := fun s hs ↦
    sub_eq_zero.mp (abs_nonpos_iff.mp (hM0 ▸ hmax hs))
  have hmemA : t₀ + δ ∈ A := ⟨⟨by linarith [ht₀.1], hδ_T⟩, fun s hs ↦
    (le_total s t₀).elim (fun h ↦ hle s ⟨hs.1, h⟩) (fun h ↦ heq_loc ⟨h, hs.2⟩)⟩
  linarith [le_csSup hA_bdd hmemA]

/-- **Uniqueness of traversing branches on an open `C¹` domain.**
If `f` is `C¹` on an open set `D ⊆ ℝ²`, `x₁` is a traversing branch on `uIcc ξ τ` staying in `D`,
and `x₂` is any traversing branch on `uIcc ξ τ` (not assumed to stay in `D`), then `x₁ = x₂` on
`uIcc ξ τ`. -/
theorem eqOn_uIcc_of_isTraversingBranchOn {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {σ ξ τ : ℝ} {x₁ x₂ : ℝ → ℝ} (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D)
    (hx₁ : IsTraversingBranchOn f σ ξ (uIcc ξ τ) x₁) (hmem : ∀ s ∈ uIcc ξ τ, (x₁ s, s) ∈ D)
    (hx₂ : IsTraversingBranchOn f σ ξ (uIcc ξ τ) x₂) : EqOn x₁ x₂ (uIcc ξ τ) := by
  rcases le_total ξ τ with hle | hle
  · rw [uIcc_of_le hle] at hx₁ hmem hx₂ ⊢
    exact eqOn_Icc_of_isTraversingBranchOn_ge hle hD hf hx₁ hmem hx₂
  · intro s hs
    have hle' : -ξ ≤ -τ := neg_le_neg hle
    have hD' : IsOpen {p : ℝ × ℝ | (p.1, -p.2) ∈ D} :=
      hD.preimage (continuous_fst.prodMk continuous_snd.neg)
    have hf' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ -f (p.1, -p.2)) {p | (p.1, -p.2) ∈ D} :=
      (hf.comp (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn fun _ hp ↦ hp).neg
    have hy₁ := isTraversingBranchOn_neg hx₁; have hy₂ := isTraversingBranchOn_neg hx₂
    rw [uIcc_of_le hle'] at hy₁ hy₂
    have heq := eqOn_Icc_of_isTraversingBranchOn_ge hle' hD' hf' hy₁
      (fun r hr ↦ hmem (-r) (by
        rw [uIcc_of_ge hle]; exact ⟨by linarith [hr.2], by linarith [hr.1]⟩)) hy₂
    rw [uIcc_of_ge hle] at hs
    simpa only [neg_neg] using heq (x := -s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- Any traversing branch staying in an open `C¹` domain `D` on `uIcc ξ τ` agrees pointwise with
`traversingBranch f · σ ξ` across `uIcc ξ τ`. -/
theorem traversingBranch_eq_of_isTraversingBranchOn {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {σ ξ τ : ℝ} {x₁ : ℝ → ℝ} (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D)
    (hx₁ : IsTraversingBranchOn f σ ξ (uIcc ξ τ) x₁) (hmem : ∀ s ∈ uIcc ξ τ, (x₁ s, s) ∈ D) :
    ∀ s ∈ uIcc ξ τ, traversingBranch f s σ ξ = x₁ s := by
  intro s hs
  have hsub : uIcc ξ s ⊆ uIcc ξ τ := uIcc_subset_uIcc left_mem_uIcc hs
  have hex : ∃ x, IsTraversingBranchOn f σ ξ (uIcc ξ s) x := ⟨x₁, hx₁.mono hsub⟩
  rw [traversingBranch_eq_choose_of_exists hex]
  exact (eqOn_uIcc_of_isTraversingBranchOn hD hf (hx₁.mono hsub)
    (fun r hr ↦ hmem r (hsub hr)) (Classical.choose_spec hex) right_mem_uIcc).symm

/-- When a traversing branch staying in an open `C¹` domain `D` exists on `uIcc ξ τ`, the canonical
map `s ↦ traversingBranch f s σ ξ` is itself a traversing branch on `uIcc ξ τ` staying in `D`. -/
theorem isTraversingBranchOn_traversingBranch_of_exists {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {σ ξ τ : ℝ} {x₁ : ℝ → ℝ} (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D)
    (hx₁ : IsTraversingBranchOn f σ ξ (uIcc ξ τ) x₁) (hmem : ∀ s ∈ uIcc ξ τ, (x₁ s, s) ∈ D) :
    IsTraversingBranchOn f σ ξ (uIcc ξ τ) (fun s ↦ traversingBranch f s σ ξ) ∧
      ∀ s ∈ uIcc ξ τ, (traversingBranch f s σ ξ, s) ∈ D := by
  have heq := traversingBranch_eq_of_isTraversingBranchOn hD hf hx₁ hmem
  refine ⟨⟨hx₁.1.congr heq, fun s hs ↦ ?_⟩, fun s hs ↦ heq s hs ▸ hmem s hs⟩
  dsimp only; rw [heq s hs, hx₁.2 s hs]
  exact intervalIntegral.integral_congr fun r hr ↦ by
    rw [heq r (uIcc_subset_uIcc left_mem_uIcc hs hr)]

private lemma isTraversingBranchOn_recenter_Icc {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {σ ξ a b m : ℝ} {x : ℝ → ℝ} (hf : ContinuousOn f D)
    (hx : IsTraversingBranchOn f σ ξ (Icc a b) x) (hmem : ∀ s ∈ Icc a b, (x s, s) ∈ D)
    (hξ : ξ ∈ Icc a b) (hm : m ∈ Icc a b) : IsTraversingBranchOn f (x m) m (Icc a b) x := by
  have hg : ContinuousOn (fun u ↦ f (x u, u)) (Icc a b) :=
    hf.comp (hx.1.prodMk continuousOn_id) hmem
  refine ⟨hx.1, fun s hs ↦ ?_⟩
  have h1 : IntervalIntegrable (fun u ↦ f (x u, u)) volume ξ m :=
    (hg.mono (uIcc_subset_Icc hξ hm)).intervalIntegrable
  have h2 : IntervalIntegrable (fun u ↦ f (x u, u)) volume m s :=
    (hg.mono (uIcc_subset_Icc hm hs)).intervalIntegrable
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2, hx.2 s hs, hx.2 m hm]

/-- **Semigroup / cocycle law along any traversing branch in an open `C¹` domain.** -/
theorem traversingBranch_cocycle_of_isTraversingBranchOn {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {σ ξ τ s : ℝ} {x : ℝ → ℝ} (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D)
    (hx : IsTraversingBranchOn f σ ξ (uIcc ξ τ) x) (hmem : ∀ r ∈ uIcc ξ τ, (x r, r) ∈ D)
    (hs : s ∈ uIcc ξ τ) :
    traversingBranch f τ (traversingBranch f s σ ξ) s = traversingBranch f τ σ ξ := by
  have heq := traversingBranch_eq_of_isTraversingBranchOn hD hf hx hmem
  rw [heq s hs, heq τ right_mem_uIcc]
  have hrec := isTraversingBranchOn_recenter_Icc (a := min ξ τ) (b := max ξ τ)
    hf.continuousOn hx hmem left_mem_uIcc hs
  have hsub : uIcc s τ ⊆ uIcc ξ τ := uIcc_subset_uIcc hs right_mem_uIcc
  exact traversingBranch_eq_of_isTraversingBranchOn hD hf (hrec.mono hsub)
    (fun r hr ↦ hmem r (hsub hr)) τ right_mem_uIcc

end Uniqueness

/-! ### Section 2: Joint $C^1$ smoothness and exact partial derivatives of `traversingBranch` -/

section SmoothnessAndPartials

private def HasLocalTraversingBranch (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ × ℝ) : Prop :=
  ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ traversingBranch f p.1 p.2.1 p.2.2) p₀ ∧
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 p₀,
      IsTraversingBranchOn f p.2.1 p.2.2 (uIcc p.2.2 p.1)
        (fun s ↦ traversingBranch f s p.2.1 p.2.2) ∧
      ∀ s ∈ uIcc p.2.2 p.1, (traversingBranch f s p.2.1 p.2.2, s) ∈ D

private lemma Icc_union_of_inter_mem {a₁ b₁ a₂ b₂ m : ℝ}
    (hm₁ : m ∈ Icc a₁ b₁) (hm₂ : m ∈ Icc a₂ b₂) :
    Icc a₁ b₁ ∪ Icc a₂ b₂ = Icc (min a₁ a₂) (max b₁ b₂) := by
  ext x; simp only [mem_union, mem_Icc]
  refine ⟨?_, fun ⟨hmin, hmax⟩ ↦ ?_⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨min_le_of_left_le h1, le_max_of_le_left h2⟩
    · exact ⟨min_le_of_right_le h1, le_max_of_le_right h2⟩
  · rcases le_total x m with hxm | hmx
    · rcases min_cases a₁ a₂ with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact Or.inl ⟨heq ▸ hmin, hxm.trans hm₁.2⟩
      · exact Or.inr ⟨heq ▸ hmin, hxm.trans hm₂.2⟩
    · rcases max_cases b₁ b₂ with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact Or.inl ⟨hm₁.1.trans hmx, heq ▸ hmax⟩
      · exact Or.inr ⟨hm₂.1.trans hmx, heq ▸ hmax⟩

private lemma exists_localFlow_traversingBranch {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D) {σs ss : ℝ} (hps : (σs, ss) ∈ D) :
    ∃ (Φ : (ℝ × ℝ) → ℝ → ℝ × ℝ) (δ : ℝ), 0 < δ ∧
      (∀ z ∈ Metric.ball (σs, ss) δ, ∀ t ∈ Metric.ball (0 : ℝ) δ,
        ContDiffAt ℝ 1 (fun w : (ℝ × ℝ) × ℝ ↦ Φ w.1 w.2) (z, t)) ∧
      (∀ σ ξ, (σ, ξ) ∈ Metric.ball (σs, ss) δ → ∀ τ, |τ - ξ| < δ →
        traversingBranch f τ σ ξ = (Φ (σ, ξ) (τ - ξ)).1 ∧
        IsTraversingBranchOn f σ ξ (uIcc ξ τ) (fun s ↦ (Φ (σ, ξ) (s - ξ)).1) ∧
        ∀ s ∈ uIcc ξ τ, ((Φ (σ, ξ) (s - ξ)).1, s) ∈ D) := by
  let V : ℝ × ℝ → ℝ × ℝ := fun z ↦ (f z, 1)
  have hV : ContDiffOn ℝ ((0 : ℕ∞) + 1) V D := by exact_mod_cast hf.prodMk contDiffOn_const
  obtain ⟨Φ, hΦ_cd, hΦ_zero, -, hΦ_deriv⟩ :=
    ODE.exists_contDiffAt_localFlow V hV (hD.mem_nhds hps)
  have hΦ_cd1 : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ Φ q.1 q.2) ((σs, ss), 0) := by
    exact_mod_cast hΦ_cd
  have hΦ_mem : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((σs, ss), 0), Φ q.1 q.2 ∈ D :=
    hΦ_cd1.continuousAt (by simpa only [hΦ_zero] using hD.mem_nhds hps)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    ((hΦ_cd1.eventually (by simp)).and (hΦ_deriv.and hΦ_mem))
  refine ⟨Φ, δ, hδ_pos, fun z hz t ht ↦ (hδ (Metric.mem_ball.mpr ?_)).1, ?_⟩
  · rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hz) (Metric.mem_ball.mp ht)
  · intro σ ξ hσξ τ hτξ
    have hball : ∀ t : ℝ, |t| < δ → ((σ, ξ), t) ∈ Metric.ball ((σs, ss), (0 : ℝ)) δ := fun t ht ↦ by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hσξ) (by simpa [Real.dist_eq] using ht)
    have h2_eq : ∀ t : ℝ, |t| < δ → (Φ (σ, ξ) t).2 = ξ + t := fun t ht ↦ by
      have hderiv0 : ∀ r ∈ uIcc 0 t, HasDerivAt (fun u ↦ (Φ (σ, ξ) u).2 - (ξ + u)) 0 r := by
        intro r hr
        have hr_lt : |r| < δ := by
          rcases le_total 0 t with h0 | h0
          · rw [uIcc_of_le h0] at hr; rw [abs_of_nonneg hr.1]
            exact hr.2.trans_lt (by rwa [abs_of_nonneg h0] at ht)
          · rw [uIcc_of_ge h0] at hr; rw [abs_of_nonpos hr.2]
            exact (neg_le_neg hr.1).trans_lt (by rwa [abs_of_nonpos h0] at ht)
        have hd2 : HasDerivAt (fun u ↦ (Φ (σ, ξ) u).2) 1 r := by
          simpa [V] using (hδ (hball r hr_lt)).2.1.hasFDerivAt.snd.hasDerivAt
        exact (hd2.sub ((hasDerivAt_id r).const_add ξ)).congr_deriv (sub_self 1)
      have hint0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv0 intervalIntegrable_const
      simp only [intervalIntegral.integral_zero, hΦ_zero, add_zero, sub_self, sub_zero] at hint0
      linarith
    let x : ℝ → ℝ := fun s ↦ (Φ (σ, ξ) (s - ξ)).1
    have hsub_lt : ∀ s ∈ uIcc ξ τ, |s - ξ| < δ := fun s hs ↦ by
      rcases le_total ξ τ with hle | hle
      · rw [uIcc_of_le hle] at hs; rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
        exact (sub_le_sub_right hs.2 ξ).trans_lt
          (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hτξ)
      · rw [uIcc_of_ge hle] at hs; rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
        exact (sub_le_sub_left hs.1 ξ).trans_lt
          (by rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hτξ)
    have hx_pair : ∀ s, |s - ξ| < δ → Φ (σ, ξ) (s - ξ) = (x s, s) := fun s hs ↦
      Prod.ext rfl (by rw [h2_eq (s - ξ) hs]; ring)
    have hx_deriv : ∀ s, |s - ξ| < δ → HasDerivAt x (f (x s, s)) s := fun s hs ↦ by
      have hd1 : HasDerivAt (fun u ↦ (Φ (σ, ξ) u).1) (f (Φ (σ, ξ) (s - ξ))) (s - ξ) := by
        simpa [V] using (hδ (hball (s - ξ) hs)).2.1.hasFDerivAt.fst.hasDerivAt
      rw [hx_pair s hs] at hd1
      exact (hd1.comp s ((hasDerivAt_id s).sub_const ξ)).congr_deriv (mul_one _)
    have hx_mem : ∀ s ∈ uIcc ξ τ, (x s, s) ∈ D := fun s hs ↦ by
      rw [← hx_pair s (hsub_lt s hs)]; exact (hδ (hball (s - ξ) (hsub_lt s hs))).2.2
    have hx_cont : ContinuousOn x (uIcc ξ τ) :=
      fun s hs ↦ (hx_deriv s (hsub_lt s hs)).continuousAt.continuousWithinAt
    have hx_br : IsTraversingBranchOn f σ ξ (uIcc ξ τ) x := ⟨hx_cont, fun s hs ↦ by
      have hsub_s := uIcc_subset_uIcc left_mem_uIcc hs
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr ↦ hx_deriv r (hsub_lt r (hsub_s hr)))
        (hf.continuousOn.comp ((hx_cont.mono hsub_s).prodMk continuousOn_id)
          fun r hr ↦ hx_mem r (hsub_s hr)).intervalIntegrable
      have hx0 : x ξ = σ := by simp [x, hΦ_zero]
      linarith⟩
    exact ⟨traversingBranch_eq_of_isTraversingBranchOn hD hf hx_br hx_mem τ right_mem_uIcc,
      hx_br, hx_mem⟩

private lemma hasLocalTraversingBranch_self {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D) {σ₀ ξ₀ : ℝ} (hp₀ : (σ₀, ξ₀) ∈ D) :
    HasLocalTraversingBranch D f (ξ₀, σ₀, ξ₀) := by
  obtain ⟨Φ, δ, hδ_pos, hΦ_cd, hΦ_eq⟩ := exists_localFlow_traversingBranch hD hf hp₀
  let U : Set (ℝ × ℝ × ℝ) := {p | p.2 ∈ Metric.ball (σ₀, ξ₀) δ ∧ |p.1 - p.2.2| < δ}
  have hU_open : IsOpen U := (Metric.isOpen_ball.preimage continuous_snd).inter
    (isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ |p.1 - p.2.2|) continuous_const)
  have hpU : (ξ₀, σ₀, ξ₀) ∈ U := ⟨Metric.mem_ball_self hδ_pos, by simp [hδ_pos]⟩
  have hin : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ (p.2, p.1 - p.2.2)) (ξ₀, σ₀, ξ₀) :=
    contDiffAt_snd.prodMk (contDiffAt_fst.sub contDiffAt_snd.snd)
  have hout : ContDiffAt ℝ 1 (fun w : (ℝ × ℝ) × ℝ ↦ Φ w.1 w.2) ((σ₀, ξ₀), ξ₀ - ξ₀) := by
    rw [sub_self]
    exact hΦ_cd (σ₀, ξ₀) (Metric.mem_ball_self hδ_pos) 0 (Metric.mem_ball_self hδ_pos)
  have hmap_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ (Φ p.2 (p.1 - p.2.2)).1) (ξ₀, σ₀, ξ₀) :=
    (ContDiffAt.comp (g := fun w : (ℝ × ℝ) × ℝ ↦ Φ w.1 w.2) (ξ₀, σ₀, ξ₀) hout hin).fst
  refine ⟨hmap_cd.congr_of_eventuallyEq ?_, ?_⟩ <;>
    filter_upwards [hU_open.mem_nhds hpU] with p hp
  · exact (hΦ_eq p.2.1 p.2.2 hp.1 p.1 hp.2).1
  · exact isTraversingBranchOn_traversingBranch_of_exists hD hf
      (hΦ_eq p.2.1 p.2.2 hp.1 p.1 hp.2).2.1 (hΦ_eq p.2.1 p.2.2 hp.1 p.1 hp.2).2.2

private lemma hasLocalTraversingBranch_step {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D) {σs ss : ℝ} (hps : (σs, ss) ∈ D) :
    ∃ δ > 0, ∀ {m τ₁ σ₀ ξ₀ : ℝ}, HasLocalTraversingBranch D f (m, σ₀, ξ₀) →
      |traversingBranch f m σ₀ ξ₀ - σs| < δ / 2 → |m - ss| < δ / 4 → |τ₁ - ss| < δ / 4 →
      HasLocalTraversingBranch D f (τ₁, σ₀, ξ₀) := by
  obtain ⟨Φ, δ, hδ_pos, hΦ_cd, hΦ_eq⟩ := exists_localFlow_traversingBranch hD hf hps
  refine ⟨δ, hδ_pos, fun {m τ₁ σ₀ ξ₀} hm_loc hσ_lt hm_lt hτ₁_lt ↦ ?_⟩
  let K : Set ℝ := Icc (ss - δ / 3) (ss + δ / 3)
  have hm_K : m ∈ K := by rw [abs_lt] at hm_lt; exact ⟨by linarith, by linarith⟩
  have hτ₁_nhds : Ioo (ss - δ / 3) (ss + δ / 3) ∈ 𝓝 τ₁ := by
    rw [abs_lt] at hτ₁_lt; exact Ioo_mem_nhds (by linarith) (by linarith)
  have hm_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ traversingBranch f m q.1 q.2) (σ₀, ξ₀) :=
    hm_loc.1.comp (σ₀, ξ₀) (contDiffAt_const.prodMk contDiffAt_id)
  have hW₁ : ∀ᶠ q : ℝ × ℝ in 𝓝 (σ₀, ξ₀), |traversingBranch f m q.1 q.2 - σs| < δ / 2 :=
    ((hm_cd.continuousAt.sub continuousAt_const).abs) (gt_mem_nhds hσ_lt)
  have hW₂ : ∀ᶠ q : ℝ × ℝ in 𝓝 (σ₀, ξ₀),
      IsTraversingBranchOn f q.1 q.2 (uIcc q.2 m) (fun s ↦ traversingBranch f s q.1 q.2) ∧
      ∀ s ∈ uIcc q.2 m, (traversingBranch f s q.1 q.2, s) ∈ D :=
    (continuousAt_const.prodMk continuousAt_id :
      ContinuousAt (fun q : ℝ × ℝ ↦ (m, q)) (σ₀, ξ₀)).eventually hm_loc.2
  have hball_m : ∀ {σ' : ℝ}, |σ' - σs| < δ / 2 → (σ', m) ∈ Metric.ball (σs, ss) δ := fun hσ' ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (by linarith) (by linarith)
  have hsub_K : ∀ s ∈ K, |s - m| < δ := fun s hs ↦ by
    rw [abs_lt] at hm_lt ⊢; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hglue : ∀ q : ℝ × ℝ, |traversingBranch f m q.1 q.2 - σs| < δ / 2 →
      (IsTraversingBranchOn f q.1 q.2 (uIcc q.2 m) (fun s ↦ traversingBranch f s q.1 q.2) ∧
        ∀ s ∈ uIcc q.2 m, (traversingBranch f s q.1 q.2, s) ∈ D) →
      ∀ τ ∈ Ioo (ss - δ / 3) (ss + δ / 3),
        traversingBranch f τ q.1 q.2 = (Φ (traversingBranch f m q.1 q.2, m) (τ - m)).1 ∧
        IsTraversingBranchOn f q.1 q.2 (uIcc q.2 τ) (fun s ↦ traversingBranch f s q.1 q.2) ∧
        ∀ s ∈ uIcc q.2 τ, (traversingBranch f s q.1 q.2, s) ∈ D := by
    intro ⟨σ, ξ⟩ hσm ⟨hx₁_br, hx₁_mem⟩ τ hτ
    set σm : ℝ := traversingBranch f m σ ξ
    let x₁ : ℝ → ℝ := fun s ↦ traversingBranch f s σ ξ
    let x₂ : ℝ → ℝ := fun s ↦ (Φ (σm, m) (s - m)).1
    have hbm : (σm, m) ∈ Metric.ball (σs, ss) δ := hball_m hσm
    have hx₂_K : IsTraversingBranchOn f σm m K x₂ ∧ ∀ s ∈ K, (x₂ s, s) ∈ D := by
      have hleft := hΦ_eq σm m hbm (ss - δ / 3) (hsub_K _ (left_mem_Icc.mpr (by linarith)))
      have hright := hΦ_eq σm m hbm (ss + δ / 3) (hsub_K _ (right_mem_Icc.mpr (by linarith)))
      refine ⟨⟨?_, fun s hs ↦ (hΦ_eq σm m hbm s (hsub_K s hs)).2.1.2 s right_mem_uIcc⟩,
        fun s hs ↦ (hΦ_eq σm m hbm s (hsub_K s hs)).2.2 s right_mem_uIcc⟩
      have hK_eq : uIcc m (ss - δ / 3) ∪ uIcc m (ss + δ / 3) = K := by
        rw [uIcc_of_ge hm_K.1, uIcc_of_le hm_K.2]; exact Icc_union_Icc_eq_Icc hm_K.1 hm_K.2
      rw [← hK_eq]; exact hleft.2.1.1.union_of_isClosed hright.2.1.1 isClosed_uIcc isClosed_uIcc
    have heq_inter : ∀ s ∈ uIcc ξ m ∩ K, x₁ s = x₂ s := fun s ⟨hs₁, hs₂⟩ ↦ by
      have hrec := isTraversingBranchOn_recenter_Icc (a := min ξ m) (b := max ξ m)
        hf.continuousOn hx₁_br hx₁_mem left_mem_uIcc right_mem_uIcc
      have hsub₁ := uIcc_subset_uIcc right_mem_uIcc hs₁
      exact eqOn_uIcc_of_isTraversingBranchOn hD hf (hrec.mono hsub₁)
        (fun r hr ↦ hx₁_mem r (hsub₁ hr)) (hx₂_K.1.mono (uIcc_subset_Icc hm_K hs₂)) right_mem_uIcc
    classical
    let J : Set ℝ := Icc (min (min ξ m) (ss - δ / 3)) (max (max ξ m) (ss + δ / 3))
    have hJ_eq : uIcc ξ m ∪ K = J := Icc_union_of_inter_mem right_mem_uIcc hm_K
    let X : ℝ → ℝ := fun s ↦ if s ∈ K then x₂ s else x₁ s
    have hX_K : EqOn X x₂ K := fun s hs ↦ ite_eq_left hs
    have hX_1 : EqOn X x₁ (uIcc ξ m) := fun s hs ↦ by
      dsimp only [X]; split_ifs with hsK; · exact (heq_inter s ⟨hs, hsK⟩).symm
      · rfl
    have hX_cont : ContinuousOn X J := by
      rw [← hJ_eq]; exact (hx₁_br.1.congr hX_1).union_of_isClosed (hx₂_K.1.1.congr hX_K)
        isClosed_uIcc isClosed_Icc
    have hX_mem : ∀ s ∈ J, (X s, s) ∈ D := by
      rw [← hJ_eq]; rintro s (hs | hs)
      · rw [hX_1 hs]; exact hx₁_mem s hs
      · rw [hX_K hs]; exact hx₂_K.2 s hs
    have hg_cont : ContinuousOn (fun u ↦ f (X u, u)) J :=
      hf.continuousOn.comp (hX_cont.prodMk continuousOn_id) hX_mem
    have hξ_J : ξ ∈ J := by rw [← hJ_eq]; exact Or.inl left_mem_uIcc
    have hm_J : m ∈ J := by rw [← hJ_eq]; exact Or.inr hm_K
    have hX_br_J : IsTraversingBranchOn f σ ξ J X := ⟨hX_cont, fun s hs ↦ by
      have hs_or : s ∈ uIcc ξ m ∪ K := by rwa [hJ_eq]
      rcases hs_or with hs₁ | hs₂
      · rw [hX_1 hs₁, hx₁_br.2 s hs₁]
        exact intervalIntegral.integral_congr fun r hr ↦ by
          rw [hX_1 (uIcc_subset_uIcc left_mem_uIcc hs₁ hr)]
      · have hi₁ : IntervalIntegrable (fun u ↦ f (X u, u)) volume ξ m :=
          (hg_cont.mono (uIcc_subset_Icc hξ_J hm_J)).intervalIntegrable
        have hi₂ : IntervalIntegrable (fun u ↦ f (X u, u)) volume m s :=
          (hg_cont.mono (uIcc_subset_Icc hm_J hs)).intervalIntegrable
        have hc₁ : ∫ u in ξ..m, f (X u, u) = ∫ u in ξ..m, f (x₁ u, u) :=
          intervalIntegral.integral_congr fun r hr ↦ by rw [hX_1 hr]
        have hc₂ : ∫ u in m..s, f (X u, u) = ∫ u in m..s, f (x₂ u, u) :=
          intervalIntegral.integral_congr fun r hr ↦ by
            rw [hX_K (uIcc_subset_Icc hm_K hs₂ hr)]
        rw [hX_K hs₂]
        linarith [intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
          hx₁_br.2 m right_mem_uIcc, hx₂_K.1.2 s hs₂]⟩
    have hτ_K : τ ∈ K := Ioo_subset_Icc_self hτ
    have hτ_J : τ ∈ J := by rw [← hJ_eq]; exact Or.inr hτ_K
    have hsub_J : uIcc ξ τ ⊆ J := uIcc_subset_Icc hξ_J hτ_J
    have hX_τ := isTraversingBranchOn_traversingBranch_of_exists hD hf
      (hX_br_J.mono hsub_J) (fun r hr ↦ hX_mem r (hsub_J hr))
    have hval := traversingBranch_eq_of_isTraversingBranchOn hD hf
      (hX_br_J.mono hsub_J) (fun r hr ↦ hX_mem r (hsub_J hr)) τ right_mem_uIcc
    rw [hX_K hτ_K] at hval; exact ⟨hval, hX_τ.1, hX_τ.2⟩
  have hev_prod : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (τ₁, σ₀, ξ₀),
      p.1 ∈ Ioo (ss - δ / 3) (ss + δ / 3) ∧
      |traversingBranch f m p.2.1 p.2.2 - σs| < δ / 2 ∧
      (IsTraversingBranchOn f p.2.1 p.2.2 (uIcc p.2.2 m)
        (fun s ↦ traversingBranch f s p.2.1 p.2.2) ∧
        ∀ s ∈ uIcc p.2.2 m, (traversingBranch f s p.2.1 p.2.2, s) ∈ D) :=
    prod_mem_nhds hτ₁_nhds (hW₁.and hW₂)
  have hin : ContDiffAt ℝ 1
      (fun p : ℝ × ℝ × ℝ ↦ ((traversingBranch f m p.2.1 p.2.2, m), p.1 - m)) (τ₁, σ₀, ξ₀) :=
    ((hm_cd.comp (τ₁, σ₀, ξ₀) contDiffAt_snd).prodMk contDiffAt_const).prodMk
      (contDiffAt_fst.sub contDiffAt_const)
  have hτ₁_m : τ₁ - m ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hsub_K τ₁ (by rw [abs_lt] at hτ₁_lt; exact ⟨by linarith, by linarith⟩)
  have hmap_cd : ContDiffAt ℝ 1
      (fun p : ℝ × ℝ × ℝ ↦ (Φ (traversingBranch f m p.2.1 p.2.2, m) (p.1 - m)).1) (τ₁, σ₀, ξ₀) :=
    (ContDiffAt.comp (g := fun w : (ℝ × ℝ) × ℝ ↦ Φ w.1 w.2) (τ₁, σ₀, ξ₀)
      (hΦ_cd (traversingBranch f m σ₀ ξ₀, m) (hball_m hσ_lt) (τ₁ - m) hτ₁_m) hin).fst
  refine ⟨hmap_cd.congr_of_eventuallyEq ?_, ?_⟩ <;>
    filter_upwards [hev_prod] with p ⟨h1, h2, h3⟩
  · exact (hglue p.2 h2 h3 p.1 h1).1
  · exact ⟨(hglue p.2 h2 h3 p.1 h1).2.1, (hglue p.2 h2 h3 p.1 h1).2.2⟩

private lemma hasLocalTraversingBranch_of_isTraversingBranchOn {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {σ₀ ξ₀ τ₀ : ℝ} {x₀ : ℝ → ℝ} (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D)
    (hx₀ : IsTraversingBranchOn f σ₀ ξ₀ (uIcc ξ₀ τ₀) x₀)
    (hmem₀ : ∀ s ∈ uIcc ξ₀ τ₀, (x₀ s, s) ∈ D) :
    HasLocalTraversingBranch D f (τ₀, σ₀, ξ₀) := by
  have heq₀ := traversingBranch_eq_of_isTraversingBranchOn hD hf hx₀ hmem₀
  let γ : Icc (0 : ℝ) 1 → ℝ := fun r ↦ ξ₀ + (r : ℝ) * (τ₀ - ξ₀)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_subtype_val.mul continuous_const)
  have hγ_mem : ∀ r : Icc (0 : ℝ) 1, γ r ∈ uIcc ξ₀ τ₀ := fun r ↦ by
    rcases le_total ξ₀ τ₀ with hle | hle
    · rw [uIcc_of_le hle]; exact ⟨by nlinarith [r.2.1], by nlinarith [r.2.2]⟩
    · rw [uIcc_of_ge hle]; exact ⟨by nlinarith [r.2.2], by nlinarith [r.2.1]⟩
  let S : Set (Icc (0 : ℝ) 1) := {r | HasLocalTraversingBranch D f (γ r, σ₀, ξ₀)}
  let r₀ : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have h0 : r₀ ∈ S := by
    change HasLocalTraversingBranch D f (ξ₀ + (0 : ℝ) * (τ₀ - ξ₀), σ₀, ξ₀)
    rw [zero_mul, add_zero]
    exact hasLocalTraversingBranch_self hD hf
      (hx₀.apply_self left_mem_uIcc ▸ hmem₀ ξ₀ left_mem_uIcc)
  have hopen : IsOpen S := isOpen_iff_mem_nhds.mpr fun r hr ↦ by
    obtain ⟨δ, hδ_pos, hstep⟩ := hasLocalTraversingBranch_step hD hf (hmem₀ (γ r) (hγ_mem r))
    have hmem_nhds : {r' : Icc (0 : ℝ) 1 | |γ r' - γ r| < δ / 4} ∈ 𝓝 r :=
      (isOpen_lt (hγ_cont.sub continuous_const).abs continuous_const).mem_nhds
        (by change |γ r - γ r| < δ / 4; rw [sub_self, abs_zero]; positivity)
    filter_upwards [hmem_nhds] with r' hr'
    refine hstep hr ?_ (by simp [hδ_pos]) hr'
    rw [heq₀ (γ r) (hγ_mem r), sub_self, abs_zero]; positivity
  have hclosed : IsClosed S := isClosed_of_closure_subset fun rs hrs ↦ by
    obtain ⟨δ, hδ_pos, hstep⟩ := hasLocalTraversingBranch_step hD hf (hmem₀ (γ rs) (hγ_mem rs))
    have hxγ_cont : Continuous (fun r : Icc (0 : ℝ) 1 ↦ x₀ (γ r)) :=
      hx₀.1.comp_continuous hγ_cont hγ_mem
    have hnhds : {r : Icc (0 : ℝ) 1 |
        |x₀ (γ r) - x₀ (γ rs)| < δ / 2 ∧ |γ r - γ rs| < δ / 4} ∈ 𝓝 rs :=
      ((isOpen_lt (hxγ_cont.sub continuous_const).abs continuous_const).inter
        (isOpen_lt (hγ_cont.sub continuous_const).abs continuous_const)).mem_nhds
        ⟨by change |x₀ (γ rs) - x₀ (γ rs)| < δ / 2; rw [sub_self, abs_zero]; positivity,
         by change |γ rs - γ rs| < δ / 4; rw [sub_self, abs_zero]; positivity⟩
    obtain ⟨r, hr1, hr2⟩ := (mem_closure_iff_nhds').mp hrs _ hnhds
    refine hstep r.property ?_ hr2 (by simp [hδ_pos])
    rw [heq₀ (γ r) (hγ_mem r)]; exact hr1
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace ⟨nonempty_Icc.mpr zero_le_one, isPreconnected_Icc⟩
  have hSuniv : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨r₀, h0⟩
  have h1 : (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1) ∈ S := hSuniv ▸ Set.mem_univ _
  simpa [S, γ] using h1

/-- **Local persistence of traversing branches.**
If `x₀` is a traversing branch on `uIcc ξ₀ τ₀` staying in an open `C¹` domain `D`, then for all
`(τ, σ, ξ)` near `(τ₀, σ₀, ξ₀)`, `s ↦ traversingBranch f s σ ξ` is a traversing branch in `D`. -/
theorem eventually_isTraversingBranchOn_traversingBranch {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {σ₀ ξ₀ τ₀ : ℝ} {x₀ : ℝ → ℝ} (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D)
    (hx₀ : IsTraversingBranchOn f σ₀ ξ₀ (uIcc ξ₀ τ₀) x₀)
    (hmem₀ : ∀ s ∈ uIcc ξ₀ τ₀, (x₀ s, s) ∈ D) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (τ₀, σ₀, ξ₀),
      IsTraversingBranchOn f p.2.1 p.2.2 (uIcc p.2.2 p.1)
        (fun s ↦ traversingBranch f s p.2.1 p.2.2) ∧
      ∀ s ∈ uIcc p.2.2 p.1, (traversingBranch f s p.2.1 p.2.2, s) ∈ D :=
  (hasLocalTraversingBranch_of_isTraversingBranchOn hD hf hx₀ hmem₀).2

/-- **Joint `C¹` smoothness of `traversingBranch`.**
If `f` is `C¹` on an open set `D ⊆ ℝ²` and a traversing branch from `(σ₀, ξ₀)` to `τ₀` stays in
`D`, then `(τ, σ, ξ) ↦ traversingBranch f τ σ ξ` is jointly `C¹` at `(τ₀, σ₀, ξ₀)`. -/
theorem contDiffAt_traversingBranch {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {σ₀ ξ₀ τ₀ : ℝ} {x₀ : ℝ → ℝ} (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D)
    (hx₀ : IsTraversingBranchOn f σ₀ ξ₀ (uIcc ξ₀ τ₀) x₀)
    (hmem₀ : ∀ s ∈ uIcc ξ₀ τ₀, (x₀ s, s) ∈ D) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ traversingBranch f p.1 p.2.1 p.2.2) (τ₀, σ₀, ξ₀) :=
  (hasLocalTraversingBranch_of_isTraversingBranchOn hD hf hx₀ hmem₀).1

/-- **Partial derivative of `traversingBranch` with respect to `τ`.** -/
theorem hasDerivAt_traversingBranch_tau {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {σ₀ ξ₀ τ₀ : ℝ} {x₀ : ℝ → ℝ} (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D)
    (hx₀ : IsTraversingBranchOn f σ₀ ξ₀ (uIcc ξ₀ τ₀) x₀)
    (hmem₀ : ∀ s ∈ uIcc ξ₀ τ₀, (x₀ s, s) ∈ D) :
    HasDerivAt (fun τ ↦ traversingBranch f τ σ₀ ξ₀)
      (f (traversingBranch f τ₀ σ₀ ξ₀, τ₀)) τ₀ := by
  let w : ℝ → ℝ := fun s ↦ traversingBranch f s σ₀ ξ₀
  have hcin : ContinuousAt (fun τ : ℝ ↦ (τ, σ₀, ξ₀)) τ₀ := by fun_prop
  have hw_cd : ContDiffAt ℝ 1 w τ₀ := (contDiffAt_traversingBranch hD hf hx₀ hmem₀).comp τ₀
    (contDiffAt_id.prodMk contDiffAt_const)
  have hev :=
    (hcin.eventually (eventually_isTraversingBranchOn_traversingBranch hD hf hx₀ hmem₀)).and
      ((hw_cd.eventually (by simp)).mono fun _ hs ↦ hs.continuousAt)
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp hev
  set δ : ℝ := ε / 2 with hδ_def
  have hδ_pos : 0 < δ := half_pos hε_pos
  have hball_Icc : ∀ s ∈ Icc (τ₀ - δ) (τ₀ + δ), s ∈ Metric.ball τ₀ ε := fun s ⟨hs₁, hs₂⟩ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hw_cont : ContinuousOn w (Icc (τ₀ - δ) (τ₀ + δ)) :=
    fun s hs ↦ (hε (hball_Icc s hs)).2.continuousWithinAt
  have hg_cont : ContinuousOn (fun s ↦ f (w s, s)) (Icc (τ₀ - δ) (τ₀ + δ)) :=
    hf.continuousOn.comp (hw_cont.prodMk continuousOn_id)
      fun s hs ↦ (hε (hball_Icc s hs)).1.2 s right_mem_uIcc
  have h₀_b : τ₀ ∈ Metric.ball τ₀ ε := Metric.mem_ball_self hε_pos
  have hint_eq : ∀ τ ∈ Ioo (τ₀ - δ) (τ₀ + δ), w τ = w τ₀ + ∫ s in τ₀..τ, f (w s, s) := by
    intro τ hτ
    have hτ_b := hball_Icc τ (Ioo_subset_Icc_self hτ)
    have hi₁ : IntervalIntegrable (fun s ↦ f (w s, s)) volume ξ₀ τ₀ :=
      (hf.continuousOn.comp ((hε h₀_b).1.1.1.prodMk continuousOn_id)
        (hε h₀_b).1.2).intervalIntegrable
    have hi₂ : IntervalIntegrable (fun s ↦ f (w s, s)) volume τ₀ τ :=
      (hg_cont.mono (uIcc_subset_Icc ⟨by linarith, by linarith⟩
        (Ioo_subset_Icc_self hτ))).intervalIntegrable
    linarith [intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
      (hε hτ_b).1.1.2 τ right_mem_uIcc, (hε h₀_b).1.1.2 τ₀ right_mem_uIcc]
  have hτ₀_in : Icc (τ₀ - δ) (τ₀ + δ) ∈ 𝓝 τ₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hii₀ : IntervalIntegrable (fun s ↦ f (w s, s)) volume τ₀ τ₀ :=
    (hg_cont.mono (uIcc_subset_Icc ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ f (w s, s)) (𝓝 τ₀) volume :=
    (hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ₀
      ⟨by linarith, by linarith⟩
  exact ((intervalIntegral.integral_hasDerivAt_right hii₀ hmeas
    (hg_cont.continuousAt hτ₀_in)).const_add (w τ₀)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hint_eq)

/-- **Strict positivity of the initial-state sensitivity `∂_σ ω(τ₀, σ₀, ξ₀) > 0`.** -/
theorem deriv_traversingBranch_sigma_pos {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {σ₀ ξ₀ τ₀ : ℝ} {x₀ : ℝ → ℝ} (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D)
    (hx₀ : IsTraversingBranchOn f σ₀ ξ₀ (uIcc ξ₀ τ₀) x₀)
    (hmem₀ : ∀ s ∈ uIcc ξ₀ τ₀, (x₀ s, s) ∈ D) :
    0 < deriv (fun σ ↦ traversingBranch f τ₀ σ ξ₀) σ₀ := by
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ traversingBranch f p.1 p.2.1 p.2.2
  let g : ℝ → ℝ := fun s ↦ deriv (fun σ ↦ traversingBranch f s σ ξ₀) σ₀
  have hs_cd : ∀ s ∈ uIcc ξ₀ τ₀, ContDiffAt ℝ 1 F (s, σ₀, ξ₀) := fun s hs ↦
    contDiffAt_traversingBranch hD hf (hx₀.mono (uIcc_subset_uIcc left_mem_uIcc hs))
      fun r hr ↦ hmem₀ r (uIcc_subset_uIcc left_mem_uIcc hs hr)
  have hg_fderiv : ∀ s ∈ uIcc ξ₀ τ₀, g s = fderiv ℝ F (s, σ₀, ξ₀) (0, 1, 0) := fun s hs ↦ by
    have hd_in : HasDerivAt (fun σ : ℝ ↦ (s, σ, ξ₀)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) σ₀ :=
      HasDerivAt.prodMk (hasDerivAt_const σ₀ s)
        (HasDerivAt.prodMk (hasDerivAt_id σ₀) (hasDerivAt_const σ₀ ξ₀))
    exact (((hs_cd s hs).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt σ₀ hd_in).deriv
  have hg_cont : ContinuousOn g (uIcc ξ₀ τ₀) := by
    refine ContinuousOn.congr (f := fun s ↦ fderiv ℝ F (s, σ₀, ξ₀) (0, 1, 0)) ?_ hg_fderiv
    intro s hs
    have hcf := (hs_cd s hs).continuousAt_fderiv one_ne_zero
    have heval : ContinuousAt (fun p ↦ fderiv ℝ F p (0, 1, 0)) (s, σ₀, ξ₀) :=
      ContinuousAt.comp
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ), (0 : ℝ))).continuous.continuousAt hcf
    have hin : ContinuousAt (fun r : ℝ ↦ (r, σ₀, ξ₀)) s := by fun_prop
    exact (ContinuousAt.comp (f := fun r : ℝ ↦ (r, σ₀, ξ₀)) heval hin).continuousWithinAt
  have hg_ne : ∀ s ∈ uIcc ξ₀ τ₀, g s ≠ 0 := fun s hs ↦ by
    have hsub_s := uIcc_subset_uIcc left_mem_uIcc hs
    have hx₀_rev : IsTraversingBranchOn f (x₀ s) s (uIcc s ξ₀) x₀ :=
      (isTraversingBranchOn_recenter_Icc (a := min ξ₀ τ₀) (b := max ξ₀ τ₀)
        hf.continuousOn hx₀ hmem₀ left_mem_uIcc hs).mono (uIcc_subset_uIcc hs left_mem_uIcc)
    have hmem_rev : ∀ r ∈ uIcc s ξ₀, (x₀ r, r) ∈ D :=
      fun r hr ↦ hmem₀ r (uIcc_subset_uIcc hs left_mem_uIcc hr)
    have hinv_ev : (fun σ ↦ traversingBranch f ξ₀ (traversingBranch f s σ ξ₀) s) =ᶠ[𝓝 σ₀] id := by
      have hc : ContinuousAt (fun σ : ℝ ↦ (s, σ, ξ₀)) σ₀ := by fun_prop
      filter_upwards [hc.eventually (eventually_isTraversingBranchOn_traversingBranch hD hf
        (hx₀.mono hsub_s) fun r hr ↦ hmem₀ r (hsub_s hr))] with σ ⟨hbr, hmem_σ⟩
      have hrec_σ : IsTraversingBranchOn f (traversingBranch f s σ ξ₀) s (uIcc ξ₀ s)
          (fun r ↦ traversingBranch f r σ ξ₀) :=
        isTraversingBranchOn_recenter_Icc (a := min ξ₀ s) (b := max ξ₀ s)
          hf.continuousOn hbr hmem_σ left_mem_uIcc right_mem_uIcc
      rw [uIcc_comm] at hrec_σ hmem_σ
      rw [traversingBranch_eq_of_isTraversingBranchOn hD hf hrec_σ hmem_σ ξ₀ right_mem_uIcc,
        hbr.apply_self left_mem_uIcc, id_eq]
    have hx₀s_eq := traversingBranch_eq_of_isTraversingBranchOn hD hf hx₀ hmem₀ s hs
    have hd_out : DifferentiableAt ℝ (fun σ' ↦ traversingBranch f ξ₀ σ' s)
        (traversingBranch f s σ₀ ξ₀) := by
      rw [hx₀s_eq]
      exact ((contDiffAt_traversingBranch hD hf hx₀_rev hmem_rev).comp (x₀ s)
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt
        one_ne_zero
    have hd_in : DifferentiableAt ℝ (fun σ ↦ traversingBranch f s σ ξ₀) σ₀ :=
      ((hs_cd s hs).comp σ₀ (contDiffAt_const.prodMk
        (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt one_ne_zero
    have hcomp_deriv := deriv_comp σ₀ hd_out hd_in
    have hid : deriv (fun σ ↦ traversingBranch f ξ₀ (traversingBranch f s σ ξ₀) s) σ₀ = 1 := by
      rw [hinv_ev.deriv_eq, deriv_id]
    intro hzero
    change deriv (fun σ ↦ traversingBranch f s σ ξ₀) σ₀ = 0 at hzero
    rw [Function.comp_def, hzero, mul_zero] at hcomp_deriv
    linarith
  have hg_ξ : g ξ₀ = 1 := by simp only [g, traversingBranch_self, deriv_id'']
  by_contra hnot_pos
  have hg_neg : g τ₀ < 0 := lt_of_le_of_ne (not_lt.mp hnot_pos) (hg_ne τ₀ right_mem_uIcc)
  obtain ⟨s, hs, hgs⟩ := intermediate_value_uIcc hg_cont
    (by rw [uIcc_of_ge (by linarith : g τ₀ ≤ g ξ₀)]; exact ⟨hg_neg.le, by linarith⟩ :
      (0 : ℝ) ∈ uIcc (g ξ₀) (g τ₀))
  exact hg_ne s hs hgs

/-- **Kolmogorov / backward-base-point identity for `traversingBranch`.** -/
theorem deriv_traversingBranch_xi_eq {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {σ₀ ξ₀ τ₀ : ℝ} {x₀ : ℝ → ℝ} (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D)
    (hx₀ : IsTraversingBranchOn f σ₀ ξ₀ (uIcc ξ₀ τ₀) x₀)
    (hmem₀ : ∀ s ∈ uIcc ξ₀ τ₀, (x₀ s, s) ∈ D) :
    deriv (fun ξ ↦ traversingBranch f τ₀ σ₀ ξ) ξ₀ =
      -f (σ₀, ξ₀) * deriv (fun σ ↦ traversingBranch f τ₀ σ ξ₀) σ₀ := by
  let w : ℝ → ℝ := fun s ↦ traversingBranch f s σ₀ ξ₀
  have hw_ξ₀ : w ξ₀ = σ₀ := traversingBranch_self f σ₀ ξ₀
  have hp₀ : (σ₀, ξ₀) ∈ D := hx₀.apply_self left_mem_uIcc ▸ hmem₀ ξ₀ left_mem_uIcc
  have hw_self_cd : ContDiffAt ℝ 1 w ξ₀ := (hasLocalTraversingBranch_self hD hf hp₀).1.comp ξ₀
    (contDiffAt_id.prodMk contDiffAt_const)
  have hcin : ContinuousAt (fun ξ : ℝ ↦ (ξ, σ₀, ξ₀)) ξ₀ := by fun_prop
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp
    ((hcin.eventually (hasLocalTraversingBranch_self hD hf hp₀).2).and
      ((hw_self_cd.eventually (by simp)).mono fun _ hs ↦ hs.continuousAt))
  set δ : ℝ := ε / 2 with hδ_def
  have hδ_pos : 0 < δ := half_pos hε_pos
  have hw_τ₀ := isTraversingBranchOn_traversingBranch_of_exists hD hf hx₀ hmem₀
  have hconst_ev : (fun ξ ↦ traversingBranch f τ₀ (w ξ) ξ) =ᶠ[𝓝 ξ₀] fun _ ↦ w τ₀ := by
    let K : Set ℝ := Icc (ξ₀ - δ) (ξ₀ + δ)
    have hbK : ∀ s ∈ K, s ∈ Metric.ball ξ₀ ε := fun s ⟨hs₁, hs₂⟩ ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    have hw_K_cont : ContinuousOn w K := fun s hs ↦ (hε (hbK s hs)).2.continuousWithinAt
    let J : Set ℝ := Icc (min (min ξ₀ τ₀) (ξ₀ - δ)) (max (max ξ₀ τ₀) (ξ₀ + δ))
    have hJ_eq : uIcc ξ₀ τ₀ ∪ K = J :=
      Icc_union_of_inter_mem left_mem_uIcc ⟨by linarith, by linarith⟩
    have hw_J_br : IsTraversingBranchOn f σ₀ ξ₀ J w := ⟨by
      rw [← hJ_eq]; exact hw_τ₀.1.1.union_of_isClosed hw_K_cont isClosed_uIcc isClosed_Icc,
      fun s hs ↦ by
        have hs_or : s ∈ uIcc ξ₀ τ₀ ∪ K := by rwa [hJ_eq]
        exact hs_or.elim (hw_τ₀.1.2 s) fun hsK ↦ (hε (hbK s hsK)).1.1.2 s right_mem_uIcc⟩
    have hw_J_mem : ∀ s ∈ J, (w s, s) ∈ D := fun s hs ↦ by
      have hs_or : s ∈ uIcc ξ₀ τ₀ ∪ K := by rwa [hJ_eq]
      exact hs_or.elim (hw_τ₀.2 s) fun hsK ↦ (hε (hbK s hsK)).1.2 s right_mem_uIcc
    have hξ₀_J : ξ₀ ∈ J := by rw [← hJ_eq]; exact Or.inl left_mem_uIcc
    have hτ₀_J : τ₀ ∈ J := by rw [← hJ_eq]; exact Or.inl right_mem_uIcc
    filter_upwards [Ioo_mem_nhds (by linarith : ξ₀ - δ < ξ₀) (by linarith : ξ₀ < ξ₀ + δ)]
      with ξ hξ
    have hξ_J : ξ ∈ J := by rw [← hJ_eq]; exact Or.inr (Ioo_subset_Icc_self hξ)
    have hrec := isTraversingBranchOn_recenter_Icc hf.continuousOn hw_J_br hw_J_mem hξ₀_J hξ_J
    have hsub := uIcc_subset_Icc hξ_J hτ₀_J
    exact traversingBranch_eq_of_isTraversingBranchOn hD hf (hrec.mono hsub)
      (fun r hr ↦ hw_J_mem r (hsub hr)) τ₀ right_mem_uIcc
  let G : ℝ × ℝ → ℝ := fun q ↦ traversingBranch f τ₀ q.1 q.2
  have hG_fd := (((contDiffAt_traversingBranch hD hf hx₀ hmem₀).comp (σ₀, ξ₀)
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero).hasFDerivAt
  set L := fderiv ℝ G (σ₀, ξ₀)
  have hL₁ : L (1, 0) = deriv (fun σ ↦ traversingBranch f τ₀ σ ξ₀) σ₀ :=
    (hG_fd.comp_hasDerivAt σ₀
      (HasDerivAt.prodMk (hasDerivAt_id σ₀) (hasDerivAt_const σ₀ ξ₀))).deriv.symm
  have hL₂ : L (0, 1) = deriv (fun ξ ↦ traversingBranch f τ₀ σ₀ ξ) ξ₀ :=
    (hG_fd.comp_hasDerivAt ξ₀
      (HasDerivAt.prodMk (hasDerivAt_const ξ₀ σ₀) (hasDerivAt_id ξ₀))).deriv.symm
  have hdw : HasDerivAt w (f (σ₀, ξ₀)) ξ₀ := by
    have hd := hasDerivAt_traversingBranch_tau hD hf
      (hx₀.mono (by simp : uIcc ξ₀ ξ₀ ⊆ uIcc ξ₀ τ₀))
      fun s hs ↦ hmem₀ s (by simp only [uIcc_self, mem_singleton_iff] at hs; subst hs
                             exact left_mem_uIcc)
    rwa [traversingBranch_self] at hd
  have hG_fd' : HasFDerivAt G L (w ξ₀, ξ₀) := by rwa [hw_ξ₀]
  have hpair : HasDerivAt (fun ξ ↦ (w ξ, ξ)) (f (σ₀, ξ₀), 1) ξ₀ :=
    HasDerivAt.prodMk hdw (hasDerivAt_id ξ₀)
  have hd_comp : HasDerivAt (fun ξ ↦ G (w ξ, ξ)) (L (f (σ₀, ξ₀), 1)) ξ₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun ξ ↦ (w ξ, ξ)) ξ₀ hG_fd' hpair
  have hzero : L (f (σ₀, ξ₀), 1) = 0 := by
    have hd0 := hd_comp.deriv; rw [hconst_ev.deriv_eq, deriv_const] at hd0; exact hd0.symm
  have hlin : L (f (σ₀, ξ₀), 1) = f (σ₀, ξ₀) * L (1, 0) + L (0, 1) := by
    rw [show ((f (σ₀, ξ₀), (1 : ℝ)) : ℝ × ℝ) =
        f (σ₀, ξ₀) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      L.map_add, L.map_smul, smul_eq_mul]
  rw [hlin, hL₁, hL₂] at hzero; linarith

end SmoothnessAndPartials

/-! ### Section 3: Connection to `duhemOperator`, ODE properties, and monotone/antitone AC inputs -/

section DuhemConnection

private lemma isC1OnNonneg_const_add (ξ : ℝ) : IsC1OnNonneg (fun t ↦ ξ + t) :=
  (isC1OnNonneg_iff _).mpr (contDiff_const.add contDiff_id).contDiffOn

private lemma isC1OnNonneg_const_sub (ξ : ℝ) : IsC1OnNonneg (fun t ↦ ξ - t) :=
  (isC1OnNonneg_iff _).mpr (contDiff_const.sub contDiff_id).contDiffOn

private lemma ae_pos_restrict_Ici_zero : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ici (0 : ℝ)), 0 < t := by
  rw [ae_restrict_iff' measurableSet_Ici]
  have hne : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton 0)
  filter_upwards [hne] with t ht h0 using lt_of_le_of_ne h0 (Ne.symm ht)

variable {D : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ}
  (hD : IsOpen D) (hf₁ : ContDiffOn ℝ 1 f₁ D) (hf₂ : ContDiffOn ℝ 1 f₂ D)
  (hop : HasDuhemOperatorOn D f₁ f₂)
include hD hf₁ hf₂ hop

private lemma isTraversingBranchOn_duhemOperator_add {σ ξ τ : ℝ} (hp : (σ, ξ) ∈ D) (h : ξ ≤ τ) :
    IsTraversingBranchOn f₁ σ ξ (uIcc ξ τ)
      (fun s ↦ duhemOperator f₁ f₂ (fun t ↦ ξ + t) σ (s - ξ)) ∧
    ∀ s ∈ uIcc ξ τ, (duhemOperator f₁ f₂ (fun t ↦ ξ + t) σ (s - ξ), s) ∈ D := by
  let u : ℝ → ℝ := fun t ↦ ξ + t
  have hu := isC1OnNonneg_const_add ξ
  have hp0 : (σ, u 0) ∈ D := by simpa [u] using hp
  have hz_sol := hop.isDuhemSolution_duhemOperator hu.isACOnNonneg hp0
  have hz_mem := hop.duhemOperator_mem_of_isOpen hD hf₁ hf₂ hu.isACOnNonneg hp0
  have hx_mem : ∀ s ∈ uIcc ξ τ, (duhemOperator f₁ f₂ u σ (s - ξ), s) ∈ D := fun s hs ↦ by
    rw [uIcc_of_le h] at hs; simpa [u] using hz_mem (s - ξ) (sub_nonneg.mpr hs.1)
  refine ⟨⟨hz_sol.isACOnNonneg.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
    fun s hs ↦ sub_nonneg.mpr ((uIcc_of_le h ▸ hs).1), fun s hs ↦ ?_⟩, hx_mem⟩
  rw [uIcc_of_le h] at hs
  have hint := (isDuhemSolution_iff_eq_add_intervalIntegral hu.isACOnNonneg hf₁.continuousOn
    hf₂.continuousOn hz_sol.isACOnNonneg.continuousOn hz_mem).mp hz_sol (s - ξ)
    (sub_nonneg.mpr hs.1)
  have hdu : ∀ r, deriv u r = 1 := fun r ↦ ((hasDerivAt_id r).const_add ξ).deriv
  have hslope : ∀ r, duhemSlope f₁ f₂ (duhemOperator f₁ f₂ u σ r) (u r) (deriv u r) =
      f₁ (duhemOperator f₁ f₂ u σ r, ξ + r) := fun r ↦ by
    rw [hdu r, duhemSlope_of_nonneg _ _ _ _ zero_le_one, mul_one]
  change duhemOperator f₁ f₂ u σ (s - ξ) - σ = ∫ r in ξ..s, f₁ (duhemOperator f₁ f₂ u σ (r - ξ), r)
  rw [hint, add_sub_cancel_left, intervalIntegral.integral_congr fun r _ ↦ hslope r]
  have hcomp := intervalIntegral.integral_comp_sub_right
    (fun r ↦ f₁ (duhemOperator f₁ f₂ u σ r, ξ + r)) ξ (a := ξ) (b := s)
  rw [sub_self] at hcomp; rw [← hcomp]
  exact intervalIntegral.integral_congr fun r _ ↦ by ring_nf

private lemma isTraversingBranchOn_duhemOperator_sub {σ ξ τ : ℝ} (hp : (σ, ξ) ∈ D) (h : τ ≤ ξ) :
    IsTraversingBranchOn f₂ σ ξ (uIcc ξ τ)
      (fun s ↦ duhemOperator f₁ f₂ (fun t ↦ ξ - t) σ (ξ - s)) ∧
    ∀ s ∈ uIcc ξ τ, (duhemOperator f₁ f₂ (fun t ↦ ξ - t) σ (ξ - s), s) ∈ D := by
  let u : ℝ → ℝ := fun t ↦ ξ - t
  have hu := isC1OnNonneg_const_sub ξ
  have hp0 : (σ, u 0) ∈ D := by simpa [u] using hp
  have hz_sol := hop.isDuhemSolution_duhemOperator hu.isACOnNonneg hp0
  have hz_mem := hop.duhemOperator_mem_of_isOpen hD hf₁ hf₂ hu.isACOnNonneg hp0
  have hx_mem : ∀ s ∈ uIcc ξ τ, (duhemOperator f₁ f₂ u σ (ξ - s), s) ∈ D := fun s hs ↦ by
    rw [uIcc_of_ge h] at hs; simpa [u] using hz_mem (ξ - s) (sub_nonneg.mpr hs.2)
  refine ⟨⟨hz_sol.isACOnNonneg.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
    fun s hs ↦ sub_nonneg.mpr ((uIcc_of_ge h ▸ hs).2), fun s hs ↦ ?_⟩, hx_mem⟩
  rw [uIcc_of_ge h] at hs
  have hint := (isDuhemSolution_iff_eq_add_intervalIntegral hu.isACOnNonneg hf₁.continuousOn
    hf₂.continuousOn hz_sol.isACOnNonneg.continuousOn hz_mem).mp hz_sol (ξ - s)
    (sub_nonneg.mpr hs.2)
  have hdu : ∀ r, deriv u r = -1 := fun r ↦
    (((hasDerivAt_const r ξ).sub (hasDerivAt_id r)).congr_deriv (zero_sub 1)).deriv
  have hslope : ∀ r, duhemSlope f₁ f₂ (duhemOperator f₁ f₂ u σ r) (u r) (deriv u r) =
      -f₂ (duhemOperator f₁ f₂ u σ r, ξ - r) := fun r ↦ by
    rw [hdu r, duhemSlope_of_nonpos _ _ _ _ (by norm_num : (-1 : ℝ) ≤ 0), mul_neg_one]
  change duhemOperator f₁ f₂ u σ (ξ - s) - σ = ∫ r in ξ..s, f₂ (duhemOperator f₁ f₂ u σ (ξ - r), r)
  rw [hint, add_sub_cancel_left, intervalIntegral.integral_congr fun r _ ↦ hslope r,
    intervalIntegral.integral_neg]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun r ↦ f₂ (duhemOperator f₁ f₂ u σ r, ξ - r)) ξ (a := s) (b := ξ)
  rw [sub_self] at hcomp; rw [← hcomp, intervalIntegral.integral_symm, neg_neg]
  exact intervalIntegral.integral_congr fun r _ ↦ by ring_nf

/-- `s ↦ traversingBranch f₁ s σ ξ` solves the `f₁` traversing equation in `D` for `ξ ≤ τ`. -/
theorem isTraversingBranchOn_traversingBranch_of_ge {σ ξ τ : ℝ} (hp : (σ, ξ) ∈ D) (h : ξ ≤ τ) :
    IsTraversingBranchOn f₁ σ ξ (uIcc ξ τ) (fun s ↦ traversingBranch f₁ s σ ξ) ∧
      ∀ s ∈ uIcc ξ τ, (traversingBranch f₁ s σ ξ, s) ∈ D :=
  let ⟨hbr, hmem⟩ := isTraversingBranchOn_duhemOperator_add hD hf₁ hf₂ hop hp h
  isTraversingBranchOn_traversingBranch_of_exists hD hf₁ hbr hmem

/-- Representation of the forward traversing branch via `duhemOperator` for `ξ ≤ τ`. -/
theorem traversingBranch_eq_duhemOperator_of_ge {σ ξ τ : ℝ} (hp : (σ, ξ) ∈ D) (h : ξ ≤ τ) :
    traversingBranch f₁ τ σ ξ = duhemOperator f₁ f₂ (fun t ↦ ξ + t) σ (τ - ξ) :=
  let ⟨hbr, hmem⟩ := isTraversingBranchOn_duhemOperator_add hD hf₁ hf₂ hop hp h
  traversingBranch_eq_of_isTraversingBranchOn hD hf₁ hbr hmem τ right_mem_uIcc

/-- Representation of `traversingFunction` via `duhemOperator` for `ξ ≤ τ`. -/
theorem traversingFunction_eq_duhemOperator_of_ge {σ ξ τ : ℝ} (hp : (σ, ξ) ∈ D) (h : ξ ≤ τ) :
    traversingFunction f₁ f₂ τ σ ξ = duhemOperator f₁ f₂ (fun t ↦ ξ + t) σ (τ - ξ) := by
  rw [traversingFunction_of_ge f₁ f₂ h]
  exact traversingBranch_eq_duhemOperator_of_ge hD hf₁ hf₂ hop hp h

/-- Forward traversing branch stays in `D` for `ξ ≤ τ`. -/
theorem traversingBranch_mem_of_ge {σ ξ τ : ℝ} (hp : (σ, ξ) ∈ D) (h : ξ ≤ τ) :
    (traversingBranch f₁ τ σ ξ, τ) ∈ D :=
  (isTraversingBranchOn_traversingBranch_of_ge hD hf₁ hf₂ hop hp h).2 τ right_mem_uIcc

/-- Forward `traversingFunction` stays in `D` for `ξ ≤ τ`. -/
theorem traversingFunction_mem_of_ge {σ ξ τ : ℝ} (hp : (σ, ξ) ∈ D) (h : ξ ≤ τ) :
    (traversingFunction f₁ f₂ τ σ ξ, τ) ∈ D := by
  rw [traversingFunction_of_ge f₁ f₂ h]; exact traversingBranch_mem_of_ge hD hf₁ hf₂ hop hp h

/-- Integral equation for `traversingFunction` on `[ξ, ∞)`. -/
theorem traversingFunction_sub_eq_integral_of_ge {σ ξ τ : ℝ} (hp : (σ, ξ) ∈ D) (h : ξ ≤ τ) :
    traversingFunction f₁ f₂ τ σ ξ - σ =
      ∫ s in ξ..τ, f₁ (traversingFunction f₁ f₂ s σ ξ, s) := by
  rw [traversingFunction_of_ge f₁ f₂ h,
    (isTraversingBranchOn_traversingBranch_of_ge hD hf₁ hf₂ hop hp h).1.2 τ right_mem_uIcc]
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [traversingFunction_of_ge f₁ f₂ (uIcc_of_le h ▸ hs).1]

/-- `s ↦ traversingBranch f₂ s σ ξ` solves the `f₂` traversing equation in `D` for `τ ≤ ξ`. -/
theorem isTraversingBranchOn_traversingBranch_of_le {σ ξ τ : ℝ} (hp : (σ, ξ) ∈ D) (h : τ ≤ ξ) :
    IsTraversingBranchOn f₂ σ ξ (uIcc ξ τ) (fun s ↦ traversingBranch f₂ s σ ξ) ∧
      ∀ s ∈ uIcc ξ τ, (traversingBranch f₂ s σ ξ, s) ∈ D :=
  let ⟨hbr, hmem⟩ := isTraversingBranchOn_duhemOperator_sub hD hf₁ hf₂ hop hp h
  isTraversingBranchOn_traversingBranch_of_exists hD hf₂ hbr hmem

/-- Representation of the backward traversing branch via `duhemOperator` for `τ ≤ ξ`. -/
theorem traversingBranch_eq_duhemOperator_of_le {σ ξ τ : ℝ} (hp : (σ, ξ) ∈ D) (h : τ ≤ ξ) :
    traversingBranch f₂ τ σ ξ = duhemOperator f₁ f₂ (fun t ↦ ξ - t) σ (ξ - τ) :=
  let ⟨hbr, hmem⟩ := isTraversingBranchOn_duhemOperator_sub hD hf₁ hf₂ hop hp h
  traversingBranch_eq_of_isTraversingBranchOn hD hf₂ hbr hmem τ right_mem_uIcc

/-- Representation of `traversingFunction` via `duhemOperator` for `τ ≤ ξ`. -/
theorem traversingFunction_eq_duhemOperator_of_le {σ ξ τ : ℝ} (hp : (σ, ξ) ∈ D) (h : τ ≤ ξ) :
    traversingFunction f₁ f₂ τ σ ξ = duhemOperator f₁ f₂ (fun t ↦ ξ - t) σ (ξ - τ) := by
  rw [traversingFunction_of_le f₁ f₂ h]
  exact traversingBranch_eq_duhemOperator_of_le hD hf₁ hf₂ hop hp h

/-- Backward traversing branch stays in `D` for `τ ≤ ξ`. -/
theorem traversingBranch_mem_of_le {σ ξ τ : ℝ} (hp : (σ, ξ) ∈ D) (h : τ ≤ ξ) :
    (traversingBranch f₂ τ σ ξ, τ) ∈ D :=
  (isTraversingBranchOn_traversingBranch_of_le hD hf₁ hf₂ hop hp h).2 τ right_mem_uIcc

/-- Backward `traversingFunction` stays in `D` for `τ ≤ ξ`. -/
theorem traversingFunction_mem_of_le {σ ξ τ : ℝ} (hp : (σ, ξ) ∈ D) (h : τ ≤ ξ) :
    (traversingFunction f₁ f₂ τ σ ξ, τ) ∈ D := by
  rw [traversingFunction_of_le f₁ f₂ h]; exact traversingBranch_mem_of_le hD hf₁ hf₂ hop hp h

/-- `(traversingFunction f₁ f₂ τ σ ξ, τ)` stays in `D` for all `τ : ℝ` when `(σ, ξ) ∈ D`. -/
theorem traversingFunction_mem {σ ξ : ℝ} (hp : (σ, ξ) ∈ D) (τ : ℝ) :
    (traversingFunction f₁ f₂ τ σ ξ, τ) ∈ D :=
  (le_total ξ τ).elim (traversingFunction_mem_of_ge hD hf₁ hf₂ hop hp)
    (traversingFunction_mem_of_le hD hf₁ hf₂ hop hp)

/-- Integral equation for `traversingFunction` on `(-∞, ξ]`. -/
theorem traversingFunction_sub_eq_integral_of_le {σ ξ τ : ℝ} (hp : (σ, ξ) ∈ D) (h : τ ≤ ξ) :
    traversingFunction f₁ f₂ τ σ ξ - σ =
      ∫ s in ξ..τ, f₂ (traversingFunction f₁ f₂ s σ ξ, s) := by
  rw [traversingFunction_of_le f₁ f₂ h,
    (isTraversingBranchOn_traversingBranch_of_le hD hf₁ hf₂ hop hp h).1.2 τ right_mem_uIcc]
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [traversingFunction_of_le f₁ f₂ (uIcc_of_ge h ▸ hs).2]

/-- Joint `C¹` smoothness of `traversingBranch f₁` at `(τ₀, σ₀, ξ₀)` for `ξ₀ ≤ τ₀`. -/
theorem contDiffAt_traversingBranch_f1_of_ge {σ₀ ξ₀ τ₀ : ℝ} (hp : (σ₀, ξ₀) ∈ D) (h : ξ₀ ≤ τ₀) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ traversingBranch f₁ p.1 p.2.1 p.2.2) (τ₀, σ₀, ξ₀) :=
  let ⟨hbr, hmem⟩ := isTraversingBranchOn_traversingBranch_of_ge hD hf₁ hf₂ hop hp h
  contDiffAt_traversingBranch hD hf₁ hbr hmem

/-- Partial `τ`-derivative of `traversingBranch f₁` for `ξ₀ ≤ τ₀`. -/
theorem hasDerivAt_traversingBranch_f1_tau_of_ge {σ₀ ξ₀ τ₀ : ℝ} (hp : (σ₀, ξ₀) ∈ D) (h : ξ₀ ≤ τ₀) :
    HasDerivAt (fun τ ↦ traversingBranch f₁ τ σ₀ ξ₀)
      (f₁ (traversingBranch f₁ τ₀ σ₀ ξ₀, τ₀)) τ₀ :=
  let ⟨hbr, hmem⟩ := isTraversingBranchOn_traversingBranch_of_ge hD hf₁ hf₂ hop hp h
  hasDerivAt_traversingBranch_tau hD hf₁ hbr hmem

/-- Strict positivity `∂_σ (traversingBranch f₁) > 0` for `ξ₀ ≤ τ₀`. -/
theorem deriv_traversingBranch_f1_sigma_pos_of_ge {σ₀ ξ₀ τ₀ : ℝ} (hp : (σ₀, ξ₀) ∈ D) (h : ξ₀ ≤ τ₀) :
    0 < deriv (fun σ ↦ traversingBranch f₁ τ₀ σ ξ₀) σ₀ :=
  let ⟨hbr, hmem⟩ := isTraversingBranchOn_traversingBranch_of_ge hD hf₁ hf₂ hop hp h
  deriv_traversingBranch_sigma_pos hD hf₁ hbr hmem

/-- Kolmogorov identity for `∂_ξ (traversingBranch f₁)` when `ξ₀ ≤ τ₀`. -/
theorem deriv_traversingBranch_f1_xi_eq_of_ge {σ₀ ξ₀ τ₀ : ℝ} (hp : (σ₀, ξ₀) ∈ D) (h : ξ₀ ≤ τ₀) :
    deriv (fun ξ ↦ traversingBranch f₁ τ₀ σ₀ ξ) ξ₀ =
      -f₁ (σ₀, ξ₀) * deriv (fun σ ↦ traversingBranch f₁ τ₀ σ ξ₀) σ₀ :=
  let ⟨hbr, hmem⟩ := isTraversingBranchOn_traversingBranch_of_ge hD hf₁ hf₂ hop hp h
  deriv_traversingBranch_xi_eq hD hf₁ hbr hmem

/-- Joint `C¹` smoothness of `traversingBranch f₂` at `(τ₀, σ₀, ξ₀)` for `τ₀ ≤ ξ₀`. -/
theorem contDiffAt_traversingBranch_f2_of_le {σ₀ ξ₀ τ₀ : ℝ} (hp : (σ₀, ξ₀) ∈ D) (h : τ₀ ≤ ξ₀) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ traversingBranch f₂ p.1 p.2.1 p.2.2) (τ₀, σ₀, ξ₀) :=
  let ⟨hbr, hmem⟩ := isTraversingBranchOn_traversingBranch_of_le hD hf₁ hf₂ hop hp h
  contDiffAt_traversingBranch hD hf₂ hbr hmem

/-- Partial `τ`-derivative of `traversingBranch f₂` for `τ₀ ≤ ξ₀`. -/
theorem hasDerivAt_traversingBranch_f2_tau_of_le {σ₀ ξ₀ τ₀ : ℝ} (hp : (σ₀, ξ₀) ∈ D) (h : τ₀ ≤ ξ₀) :
    HasDerivAt (fun τ ↦ traversingBranch f₂ τ σ₀ ξ₀)
      (f₂ (traversingBranch f₂ τ₀ σ₀ ξ₀, τ₀)) τ₀ :=
  let ⟨hbr, hmem⟩ := isTraversingBranchOn_traversingBranch_of_le hD hf₁ hf₂ hop hp h
  hasDerivAt_traversingBranch_tau hD hf₂ hbr hmem

/-- Strict positivity `∂_σ (traversingBranch f₂) > 0` for `τ₀ ≤ ξ₀`. -/
theorem deriv_traversingBranch_f2_sigma_pos_of_le {σ₀ ξ₀ τ₀ : ℝ} (hp : (σ₀, ξ₀) ∈ D) (h : τ₀ ≤ ξ₀) :
    0 < deriv (fun σ ↦ traversingBranch f₂ τ₀ σ ξ₀) σ₀ :=
  let ⟨hbr, hmem⟩ := isTraversingBranchOn_traversingBranch_of_le hD hf₁ hf₂ hop hp h
  deriv_traversingBranch_sigma_pos hD hf₂ hbr hmem

/-- Kolmogorov identity for `∂_ξ (traversingBranch f₂)` when `τ₀ ≤ ξ₀`. -/
theorem deriv_traversingBranch_f2_xi_eq_of_le {σ₀ ξ₀ τ₀ : ℝ} (hp : (σ₀, ξ₀) ∈ D) (h : τ₀ ≤ ξ₀) :
    deriv (fun ξ ↦ traversingBranch f₂ τ₀ σ₀ ξ) ξ₀ =
      -f₂ (σ₀, ξ₀) * deriv (fun σ ↦ traversingBranch f₂ τ₀ σ ξ₀) σ₀ :=
  let ⟨hbr, hmem⟩ := isTraversingBranchOn_traversingBranch_of_le hD hf₁ hf₂ hop hp h
  deriv_traversingBranch_xi_eq hD hf₂ hbr hmem

/-- Joint `C¹` smoothness of `traversingFunction` on the strict forward region `ξ₀ < τ₀`. -/
theorem contDiffAt_traversingFunction_of_gt {σ₀ ξ₀ τ₀ : ℝ} (hp : (σ₀, ξ₀) ∈ D) (h : ξ₀ < τ₀) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ traversingFunction f₁ f₂ p.1 p.2.1 p.2.2)
      (τ₀, σ₀, ξ₀) := by
  refine (contDiffAt_traversingBranch_f1_of_ge hD hf₁ hf₂ hop hp h.le).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_snd.snd continuous_fst).mem_nhds h] with p hp_lt
  exact traversingFunction_of_ge f₁ f₂ (le_of_lt hp_lt)

/-- Joint `C¹` smoothness of `traversingFunction` on the strict backward region `τ₀ < ξ₀`. -/
theorem contDiffAt_traversingFunction_of_lt {σ₀ ξ₀ τ₀ : ℝ} (hp : (σ₀, ξ₀) ∈ D) (h : τ₀ < ξ₀) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ traversingFunction f₁ f₂ p.1 p.2.1 p.2.2)
      (τ₀, σ₀, ξ₀) := by
  refine (contDiffAt_traversingBranch_f2_of_le hD hf₁ hf₂ hop hp h.le).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_fst continuous_snd.snd).mem_nhds h] with p hp_lt
  exact traversingFunction_of_lt f₁ f₂ hp_lt

/-- Right-side derivative of `traversingFunction` within `[ξ, ∞)` at any `τ ≥ ξ`. -/
theorem hasDerivWithinAt_traversingFunction_Ici {σ ξ τ : ℝ} (hp : (σ, ξ) ∈ D) (h : ξ ≤ τ) :
    HasDerivWithinAt (fun s ↦ traversingFunction f₁ f₂ s σ ξ)
      (f₁ (traversingFunction f₁ f₂ τ σ ξ, τ)) (Set.Ici ξ) τ := by
  rw [traversingFunction_of_ge f₁ f₂ h]
  exact ((hasDerivAt_traversingBranch_f1_tau_of_ge hD hf₁ hf₂ hop hp h).hasDerivWithinAt).congr
    (fun s hs ↦ traversingFunction_of_ge f₁ f₂ hs) (traversingFunction_of_ge f₁ f₂ h)

/-- Differentiability of `traversingFunction` at every `τ > ξ`. -/
theorem hasDerivAt_traversingFunction_of_gt {σ ξ τ : ℝ} (hp : (σ, ξ) ∈ D) (h : ξ < τ) :
    HasDerivAt (fun s ↦ traversingFunction f₁ f₂ s σ ξ)
      (f₁ (traversingFunction f₁ f₂ τ σ ξ, τ)) τ :=
  (hasDerivWithinAt_traversingFunction_Ici hD hf₁ hf₂ hop hp h.le).hasDerivAt (Ici_mem_nhds h)

/-- Left-side derivative of `traversingFunction` within `(-∞, ξ]` at any `τ ≤ ξ`. -/
theorem hasDerivWithinAt_traversingFunction_Iic {σ ξ τ : ℝ} (hp : (σ, ξ) ∈ D) (h : τ ≤ ξ) :
    HasDerivWithinAt (fun s ↦ traversingFunction f₁ f₂ s σ ξ)
      (f₂ (traversingFunction f₁ f₂ τ σ ξ, τ)) (Set.Iic ξ) τ := by
  rw [traversingFunction_of_le f₁ f₂ h]
  exact ((hasDerivAt_traversingBranch_f2_tau_of_le hD hf₁ hf₂ hop hp h).hasDerivWithinAt).congr
    (fun s hs ↦ traversingFunction_of_le f₁ f₂ hs) (traversingFunction_of_le f₁ f₂ h)

/-- Differentiability of `traversingFunction` at every `τ < ξ`. -/
theorem hasDerivAt_traversingFunction_of_lt {σ ξ τ : ℝ} (hp : (σ, ξ) ∈ D) (h : τ < ξ) :
    HasDerivAt (fun s ↦ traversingFunction f₁ f₂ s σ ξ)
      (f₂ (traversingFunction f₁ f₂ τ σ ξ, τ)) τ :=
  (hasDerivWithinAt_traversingFunction_Iic hD hf₁ hf₂ hop hp h.le).hasDerivAt (Iic_mem_nhds h)

/-- Joint continuity of `(τ, σ, ξ) ↦ traversingFunction f₁ f₂ τ σ ξ` whenever `(σ₀, ξ₀) ∈ D`. -/
theorem continuousAt_traversingFunction {σ₀ ξ₀ : ℝ} (hp : (σ₀, ξ₀) ∈ D) (τ₀ : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ traversingFunction f₁ f₂ p.1 p.2.1 p.2.2)
      (τ₀, σ₀, ξ₀) := by
  rcases lt_trichotomy τ₀ ξ₀ with hlt | rfl | hgt
  · exact (contDiffAt_traversingFunction_of_lt hD hf₁ hf₂ hop hp hlt).continuousAt
  · have hc₁ := (contDiffAt_traversingBranch_f1_of_ge hD hf₁ hf₂ hop hp le_rfl).continuousAt
    have hc₂ := (contDiffAt_traversingBranch_f2_of_le hD hf₁ hf₂ hop hp le_rfl).continuousAt
    rw [Metric.continuousAt_iff] at hc₁ hc₂ ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hc₁ ε hε
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hc₂ ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun p hp_dist ↦ ?_⟩
    simp only [traversingFunction_self, traversingBranch_self] at hδ₁ hδ₂ ⊢
    rcases lt_or_ge p.1 p.2.2 with hlt | hge
    · rw [traversingFunction_of_lt f₁ f₂ hlt]; exact hδ₂ (hp_dist.trans_le (min_le_right _ _))
    · rw [traversingFunction_of_ge f₁ f₂ hge]; exact hδ₁ (hp_dist.trans_le (min_le_left _ _))
  · exact (contDiffAt_traversingFunction_of_gt hD hf₁ hf₂ hop hp hgt).continuousAt

/-- Continuity of `τ ↦ traversingFunction f₁ f₂ τ σ ξ` on all of `ℝ` when `(σ, ξ) ∈ D`. -/
theorem continuous_traversingFunction {σ ξ : ℝ} (hp : (σ, ξ) ∈ D) :
    Continuous (fun τ ↦ traversingFunction f₁ f₂ τ σ ξ) :=
  continuous_iff_continuousAt.mpr fun τ ↦
    ContinuousAt.comp (f := fun s : ℝ ↦ (s, σ, ξ))
      (continuousAt_traversingFunction hD hf₁ hf₂ hop hp τ) (by fun_prop)

/-- Forward semigroup / cocycle law for `traversingBranch f₁` when `ξ ≤ s ≤ τ`. -/
theorem traversingBranch_f1_cocycle_of_ge {σ ξ s τ : ℝ} (hp : (σ, ξ) ∈ D)
    (hξs : ξ ≤ s) (hsτ : s ≤ τ) :
    traversingBranch f₁ τ (traversingBranch f₁ s σ ξ) s = traversingBranch f₁ τ σ ξ :=
  let ⟨hbr, hmem⟩ := isTraversingBranchOn_traversingBranch_of_ge hD hf₁ hf₂ hop hp (hξs.trans hsτ)
  traversingBranch_cocycle_of_isTraversingBranchOn hD hf₁ hbr hmem
    (by rw [uIcc_of_le (hξs.trans hsτ)]; exact ⟨hξs, hsτ⟩)

/-- Forward semigroup / cocycle law for `traversingFunction` when `ξ ≤ s ≤ τ`. -/
theorem traversingFunction_cocycle_of_ge {σ ξ s τ : ℝ} (hp : (σ, ξ) ∈ D)
    (hξs : ξ ≤ s) (hsτ : s ≤ τ) :
    traversingFunction f₁ f₂ τ (traversingFunction f₁ f₂ s σ ξ) s =
      traversingFunction f₁ f₂ τ σ ξ := by
  rw [traversingFunction_of_ge f₁ f₂ hξs, traversingFunction_of_ge f₁ f₂ hsτ,
    traversingFunction_of_ge f₁ f₂ (hξs.trans hsτ)]
  exact traversingBranch_f1_cocycle_of_ge hD hf₁ hf₂ hop hp hξs hsτ

/-- Backward semigroup / cocycle law for `traversingBranch f₂` when `τ ≤ s ≤ ξ`. -/
theorem traversingBranch_f2_cocycle_of_le {σ ξ s τ : ℝ} (hp : (σ, ξ) ∈ D)
    (hτs : τ ≤ s) (hsξ : s ≤ ξ) :
    traversingBranch f₂ τ (traversingBranch f₂ s σ ξ) s = traversingBranch f₂ τ σ ξ :=
  let ⟨hbr, hmem⟩ := isTraversingBranchOn_traversingBranch_of_le hD hf₁ hf₂ hop hp (hτs.trans hsξ)
  traversingBranch_cocycle_of_isTraversingBranchOn hD hf₂ hbr hmem
    (by rw [uIcc_of_ge (hτs.trans hsξ)]; exact ⟨hτs, hsξ⟩)

/-- Backward semigroup / cocycle law for `traversingFunction` when `τ ≤ s ≤ ξ`. -/
theorem traversingFunction_cocycle_of_le {σ ξ s τ : ℝ} (hp : (σ, ξ) ∈ D)
    (hτs : τ ≤ s) (hsξ : s ≤ ξ) :
    traversingFunction f₁ f₂ τ (traversingFunction f₁ f₂ s σ ξ) s =
      traversingFunction f₁ f₂ τ σ ξ := by
  rw [traversingFunction_of_le f₁ f₂ hsξ, traversingFunction_of_le f₁ f₂ hτs,
    traversingFunction_of_le f₁ f₂ (hτs.trans hsξ)]
  exact traversingBranch_f2_cocycle_of_le hD hf₁ hf₂ hop hp hτs hsξ

/-- For a monotone input `u ∈ AC([0, ∞))` with `(y₀, u 0) ∈ D`, the trajectory
`t ↦ traversingFunction f₁ f₂ (u t) y₀ (u 0)` is a Carathéodory solution of the Duhem ODE. -/
theorem isDuhemSolution_traversingFunction_of_monotoneOn {u : ℝ → ℝ} {y₀ : ℝ}
    (hp : (y₀, u 0) ∈ D) (hu : IsACOnNonneg u) (hmono : MonotoneOn u (Set.Ici 0)) :
    IsDuhemSolution f₁ f₂ u y₀ (fun t ↦ traversingFunction f₁ f₂ (u t) y₀ (u 0)) := by
  let b₁ : ℝ → ℝ := fun τ ↦ traversingBranch f₁ τ y₀ (u 0)
  have hb₁_eq : ∀ t ≥ 0, traversingFunction f₁ f₂ (u t) y₀ (u 0) = b₁ (u t) := fun t ht ↦
    traversingFunction_of_ge f₁ f₂ (hmono le_rfl ht ht)
  have hac : IsACOnNonneg (fun t ↦ traversingFunction f₁ f₂ (u t) y₀ (u 0)) :=
    (isACOnNonneg_iff _).mpr fun T hT ↦
      (((isACOnNonneg_iff u).mp hu T hT).comp_of_contDiffAt (φ := b₁) fun _ ⟨t, ht, htu⟩ ↦ by
        rw [uIcc_of_le hT] at ht
        exact htu ▸ (contDiffAt_traversingBranch_f1_of_ge hD hf₁ hf₂ hop hp
          (hmono le_rfl ht.1 ht.1)).comp (u t) (contDiffAt_id.prodMk contDiffAt_const)).congr
        fun t ht ↦ by dsimp only [Function.comp_apply]; exact (hb₁_eq t (uIcc_of_le hT ▸ ht).1).symm
  rw [isDuhemSolution_iff]
  refine ⟨hac, traversingFunction_self f₁ f₂ y₀ (u 0), ?_⟩
  filter_upwards [hu.ae_hasDerivAt, ae_pos_restrict_Ici_zero] with t hdu ht_pos
  have hdu_nn : 0 ≤ deriv u t :=
    ge_of_tendsto (hasDerivWithinAt_Ici_iff_tendsto_pos.mp hdu.hasDerivWithinAt)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun h hh ↦ by
        have hh_pos : 0 < h := hh
        exact div_nonneg (sub_nonneg.mpr (hmono (show 0 ≤ t from ht_pos.le)
          (show 0 ≤ t + h by linarith) (by linarith))) hh_pos.le)
  have hb₁_d : HasDerivAt b₁ (f₁ (b₁ (u t), u t)) (u t) :=
    hasDerivAt_traversingBranch_f1_tau_of_ge hD hf₁ hf₂ hop hp (hmono le_rfl ht_pos.le ht_pos.le)
  have hev : (fun s ↦ traversingFunction f₁ f₂ (u s) y₀ (u 0)) =ᶠ[𝓝 t] fun s ↦ b₁ (u s) := by
    filter_upwards [Ioi_mem_nhds ht_pos] with s hs using hb₁_eq s (mem_Ioi.mp hs).le
  refine ((hb₁_d.comp t hdu).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hb₁_eq t ht_pos.le, duhemSlope_of_nonneg _ _ _ _ hdu_nn]

/-- For a monotone input `u ∈ AC([0, ∞))` with `(y₀, u 0) ∈ D`, the Duhem operator trajectory
equals `t ↦ traversingFunction f₁ f₂ (u t) y₀ (u 0)` on `[0, ∞)`. -/
theorem duhemOperator_eq_traversingFunction_of_monotoneOn {u : ℝ → ℝ} {y₀ : ℝ}
    (hp : (y₀, u 0) ∈ D) (hu : IsACOnNonneg u) (hmono : MonotoneOn u (Set.Ici 0)) :
    ∀ t ≥ 0, duhemOperator f₁ f₂ u y₀ t = traversingFunction f₁ f₂ (u t) y₀ (u 0) :=
  fun _ ht ↦ (eqOn_duhemOperator_of_isDuhemSolution hD hf₁ hf₂ hu
    (isDuhemSolution_traversingFunction_of_monotoneOn hD hf₁ hf₂ hop hp hu hmono)
    (fun s _ ↦ traversingFunction_mem hD hf₁ hf₂ hop hp (u s)) ht).symm

/-- For an antitone input `u ∈ AC([0, ∞))` with `(y₀, u 0) ∈ D`, the trajectory
`t ↦ traversingFunction f₁ f₂ (u t) y₀ (u 0)` is a Carathéodory solution of the Duhem ODE. -/
theorem isDuhemSolution_traversingFunction_of_antitoneOn {u : ℝ → ℝ} {y₀ : ℝ}
    (hp : (y₀, u 0) ∈ D) (hu : IsACOnNonneg u) (hanti : AntitoneOn u (Set.Ici 0)) :
    IsDuhemSolution f₁ f₂ u y₀ (fun t ↦ traversingFunction f₁ f₂ (u t) y₀ (u 0)) := by
  let b₂ : ℝ → ℝ := fun τ ↦ traversingBranch f₂ τ y₀ (u 0)
  have hb₂_eq : ∀ t ≥ 0, traversingFunction f₁ f₂ (u t) y₀ (u 0) = b₂ (u t) := fun t ht ↦
    traversingFunction_of_le f₁ f₂ (hanti le_rfl ht ht)
  have hac : IsACOnNonneg (fun t ↦ traversingFunction f₁ f₂ (u t) y₀ (u 0)) :=
    (isACOnNonneg_iff _).mpr fun T hT ↦
      (((isACOnNonneg_iff u).mp hu T hT).comp_of_contDiffAt (φ := b₂) fun _ ⟨t, ht, htu⟩ ↦ by
        rw [uIcc_of_le hT] at ht
        exact htu ▸ (contDiffAt_traversingBranch_f2_of_le hD hf₁ hf₂ hop hp
          (hanti le_rfl ht.1 ht.1)).comp (u t) (contDiffAt_id.prodMk contDiffAt_const)).congr
        fun t ht ↦ by dsimp only [Function.comp_apply]; exact (hb₂_eq t (uIcc_of_le hT ▸ ht).1).symm
  rw [isDuhemSolution_iff]
  refine ⟨hac, traversingFunction_self f₁ f₂ y₀ (u 0), ?_⟩
  filter_upwards [hu.ae_hasDerivAt, ae_pos_restrict_Ici_zero] with t hdu ht_pos
  have hdu_np : deriv u t ≤ 0 :=
    le_of_tendsto (hasDerivWithinAt_Ici_iff_tendsto_pos.mp hdu.hasDerivWithinAt)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun h hh ↦ by
        have hh_pos : 0 < h := hh
        exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hanti (show 0 ≤ t from ht_pos.le)
            (show 0 ≤ t + h by linarith) (by linarith))) hh_pos.le)
  have hb₂_d : HasDerivAt b₂ (f₂ (b₂ (u t), u t)) (u t) :=
    hasDerivAt_traversingBranch_f2_tau_of_le hD hf₁ hf₂ hop hp (hanti le_rfl ht_pos.le ht_pos.le)
  have hev : (fun s ↦ traversingFunction f₁ f₂ (u s) y₀ (u 0)) =ᶠ[𝓝 t] fun s ↦ b₂ (u s) := by
    filter_upwards [Ioi_mem_nhds ht_pos] with s hs using hb₂_eq s (mem_Ioi.mp hs).le
  refine ((hb₂_d.comp t hdu).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hb₂_eq t ht_pos.le, duhemSlope_of_nonpos _ _ _ _ hdu_np]

/-- For an antitone input `u ∈ AC([0, ∞))` with `(y₀, u 0) ∈ D`, the Duhem operator trajectory
equals `t ↦ traversingFunction f₁ f₂ (u t) y₀ (u 0)` on `[0, ∞)`. -/
theorem duhemOperator_eq_traversingFunction_of_antitoneOn {u : ℝ → ℝ} {y₀ : ℝ}
    (hp : (y₀, u 0) ∈ D) (hu : IsACOnNonneg u) (hanti : AntitoneOn u (Set.Ici 0)) :
    ∀ t ≥ 0, duhemOperator f₁ f₂ u y₀ t = traversingFunction f₁ f₂ (u t) y₀ (u 0) :=
  fun _ ht ↦ (eqOn_duhemOperator_of_isDuhemSolution hD hf₁ hf₂ hu
    (isDuhemSolution_traversingFunction_of_antitoneOn hD hf₁ hf₂ hop hp hu hanti)
    (fun s _ ↦ traversingFunction_mem hD hf₁ hf₂ hop hp (u s)) ht).symm

end DuhemConnection

/-! ### Section 4: Intersecting function predicates and clockwise storage function -/

section IntersectingAndStorage

/-- Intersecting function predicate on `D ⊆ ℝ²` for `ω_Φ` and anhysteresis function `fAn`. -/
def IsIntersectingFunctionOn (D : Set (ℝ × ℝ)) (f₁ f₂ : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ)
    (Λ : ℝ × ℝ → ℝ) : Prop :=
  (∀ p ∈ D, traversingFunction f₁ f₂ (Λ p) p.1 p.2 = fAn (Λ p)) ∧
    (∀ p ∈ D, (fAn p.2 ≤ p.1 → Λ p ≤ p.2) ∧ (p.1 < fAn p.2 → p.2 < Λ p))

theorem isIntersectingFunctionOn_def (D : Set (ℝ × ℝ)) (f₁ f₂ : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ)
    (Λ : ℝ × ℝ → ℝ) :
    IsIntersectingFunctionOn D f₁ f₂ fAn Λ =
      ((∀ p ∈ D, traversingFunction f₁ f₂ (Λ p) p.1 p.2 = fAn (Λ p)) ∧
        (∀ p ∈ D, (fAn p.2 ≤ p.1 → Λ p ≤ p.2) ∧ (p.1 < fAn p.2 → p.2 < Λ p))) := rfl

@[simp, grind =]
theorem isIntersectingFunctionOn_iff (D : Set (ℝ × ℝ)) (f₁ f₂ : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ)
    (Λ : ℝ × ℝ → ℝ) :
    IsIntersectingFunctionOn D f₁ f₂ fAn Λ ↔
      (∀ p ∈ D, traversingFunction f₁ f₂ (Λ p) p.1 p.2 = fAn (Λ p)) ∧
        (∀ p ∈ D, (fAn p.2 ≤ p.1 → Λ p ≤ p.2) ∧ (p.1 < fAn p.2 → p.2 < Λ p)) := Iff.rfl

/-- Global intersecting function predicate on `ℝ²` for `ω_Φ` and anhysteresis function `fAn`. -/
def IsIntersectingFunction (f₁ f₂ : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) (Λ : ℝ × ℝ → ℝ) : Prop :=
  (∀ σ ξ, traversingFunction f₁ f₂ (Λ (σ, ξ)) σ ξ = fAn (Λ (σ, ξ))) ∧
    (∀ σ ξ, (fAn ξ ≤ σ → Λ (σ, ξ) ≤ ξ) ∧ (σ < fAn ξ → ξ < Λ (σ, ξ)))

theorem isIntersectingFunction_def (f₁ f₂ : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) (Λ : ℝ × ℝ → ℝ) :
    IsIntersectingFunction f₁ f₂ fAn Λ =
      ((∀ σ ξ, traversingFunction f₁ f₂ (Λ (σ, ξ)) σ ξ = fAn (Λ (σ, ξ))) ∧
        (∀ σ ξ, (fAn ξ ≤ σ → Λ (σ, ξ) ≤ ξ) ∧ (σ < fAn ξ → ξ < Λ (σ, ξ)))) := rfl

@[simp, grind =]
theorem isIntersectingFunction_iff (f₁ f₂ : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) (Λ : ℝ × ℝ → ℝ) :
    IsIntersectingFunction f₁ f₂ fAn Λ ↔
      (∀ σ ξ, traversingFunction f₁ f₂ (Λ (σ, ξ)) σ ξ = fAn (Λ (σ, ξ))) ∧
        (∀ σ ξ, (fAn ξ ≤ σ → Λ (σ, ξ) ≤ ξ) ∧ (σ < fAn ξ → ξ < Λ (σ, ξ))) := Iff.rfl

/-- Domain intersecting function on `Set.univ` is equivalent to a global intersecting function. -/
theorem isIntersectingFunctionOn_univ_iff
    (f₁ f₂ : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) (Λ : ℝ × ℝ → ℝ) :
    IsIntersectingFunctionOn Set.univ f₁ f₂ fAn Λ ↔ IsIntersectingFunction f₁ f₂ fAn Λ := by
  simp [IsIntersectingFunctionOn, IsIntersectingFunction, Prod.forall]

/-- The clockwise Duhem storage function `H_↻(σ, ξ) = ∫_0^{Λ(σ, ξ)} fAn(τ) dτ -
∫_ξ^{Λ(σ, ξ)} ω_Φ(τ, σ, ξ) dτ`. -/
noncomputable def clockwiseStorage (f₁ f₂ : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) (Λ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  (∫ τ in (0 : ℝ)..Λ p, fAn τ) - ∫ τ in p.2..Λ p, traversingFunction f₁ f₂ τ p.1 p.2

theorem clockwiseStorage_def (f₁ f₂ : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) (Λ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    clockwiseStorage f₁ f₂ fAn Λ p =
      (∫ τ in (0 : ℝ)..Λ p, fAn τ) - ∫ τ in p.2..Λ p, traversingFunction f₁ f₂ τ p.1 p.2 := rfl

@[simp, grind =]
theorem clockwiseStorage_apply
    (f₁ f₂ : ℝ × ℝ → ℝ) (fAn : ℝ → ℝ) (Λ : ℝ × ℝ → ℝ) (σ ξ : ℝ) :
    clockwiseStorage f₁ f₂ fAn Λ (σ, ξ) =
      (∫ τ in (0 : ℝ)..Λ (σ, ξ), fAn τ) -
        ∫ τ in ξ..Λ (σ, ξ), traversingFunction f₁ f₂ τ σ ξ := rfl

end IntersectingAndStorage

end Papers.arxiv_1201_2035

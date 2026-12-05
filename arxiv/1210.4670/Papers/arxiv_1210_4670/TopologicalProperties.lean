module

/- Source paper attribution (adapted work):
   Creators/Authors: Shanwen Hu and Yifeng Xue.
   Title: Completeness of $n$--tuple of projections in $C^*$--algebras.
   Source: https://arxiv.org/abs/1210.4670 (arXiv:1210.4670v1, 2012-10-17).
   Copyright: Copyright (c) 2012 Shanwen Hu and Yifeng Xue, retained under CC BY 3.0.
   License: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
   https://creativecommons.org/licenses/by/3.0/ and
   https://creativecommons.org/licenses/by/3.0/legalcode.
   Disclaimer of warranties: Distributed without warranties (Sections 5--6 of CC BY 3.0).
   Modifications: This Lean 4 module is an AI-generated formalization adapted from the source.
   Non-endorsement: Provided without endorsement by the original authors or arXiv. -/

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Papers.arxiv_1210_4670.Perturbations
public import Papers.arxiv_1210_4670.ProjectionEquivalence

import PaperLib.Analysis.CStarAlgebra.ProjectionHomotopy
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Section 4 (Part II): Topological Properties of $\mathbf{PC}_n(\mathcal{A})$

This module formalizes Proposition 4.5 from Section 4 of Shanwen Hu and Yifeng
Xue, *Completeness of $n$--tuple of projections in $C^*$--algebras* (`arXiv:1210.4670v1`,
`main.tex`):

1. **Openness of $\mathbf{PI}_n(\mathcal{A})$ in $\mathbf{P}_n(\mathcal{A})$**
   (`Papers.arxiv_1210_4670.isOpen_invertibleSumSet_in_projectionTupleSet`):
   since $P \mapsto \sum_{i=1}^n P_i$ is continuous and $\mathrm{GL}(\mathcal{A})$ is open in
   $\mathcal{A}$, $\mathbf{PI}_n(\mathcal{A})$ is open in $\mathbf{P}_n(\mathcal{A})$.
2. **Clopenness of $\mathbf{PC}_n(\mathcal{A})$ in $\mathbf{PI}_n(\mathcal{A})$**
   (`Papers.arxiv_1210_4670.isClopen_completeProjectionSet_in_invertibleSumSet`):
   the continuous functional $F(P) = \sum_{i < j} (n - 1)\|A\|^2\|A^{-1}\|\|P_i A^{-1} P_j\|$
   satisfies $\mathbf{PC}_n(\mathcal{A}) = F^{-1}((-1, 1)) = F^{-1}(\{0\})$ inside
   $\mathbf{PI}_n(\mathcal{A})$.
3. **Strong deformation retraction onto $\mathbf{PO}_n(\mathcal{A})$**
   (`Papers.arxiv_1210_4670.orthogRetraction`,
   `Papers.arxiv_1210_4670.orthogDeformHomotopy`, and
   `exists_strongDeformationRetraction_completeProjectionSet_orthogonalResolutionSet`):
   the retraction $r(P) = (A^{-1/2} P_1 A^{-1/2}, \dots, A^{-1/2} P_n A^{-1/2})$ and the
   continuous homotopy $H_i(P, t) = \omega(A^{-t/2} P_i A^{t/2})$ strongly deformation retract
   $\mathbf{PC}_n(\mathcal{A})$ onto $\mathbf{PO}_n(\mathcal{A})$.
4. **Local path-connectedness and path-connected components**
   (`Papers.arxiv_1210_4670.instLocallyPathConnectedSpaceCompleteProjectionSet`,
   `Papers.arxiv_1210_4670.locallyConnectedSpace_completeProjectionSet`,
   `Papers.arxiv_1210_4670.connectedComponent_eq_pathComponent_completeProjectionSet`,
   `Papers.arxiv_1210_4670.isPathConnected_connectedComponent_completeProjectionSet`):
   using spectral-gap projections of linear interpolations $(1 - t)P_i + t R_i$ inside
   perturbation balls, $\mathbf{PC}_n(\mathcal{A})$ is locally path-connected (hence locally
   connected), and its connected components coincide with its path-connected components.
5. **Connected-component characterization via $\mathrm{GL}_0(\mathcal{A})$**
   (`Papers.arxiv_1210_4670.connectedComponent_eq_iff_isTupleHomotopic`,
   `Papers.arxiv_1210_4670.connectedComponent_eq_iff_exists_mem_connectedComponent_one`,
   `Papers.arxiv_1210_4670.connectedComponent_eq_iff_exists_mem_connectedComponent_one'`):
   two tuples $P, P' \in \mathbf{PC}_n(\mathcal{A})$ lie in the same connected component if and only
   if there exists $D \in \mathrm{GL}_0(\mathcal{A})$ (`D ∈ connectedComponent (1 : Aˣ)`) such that
   $P_i = D^* P'_i D$ for all $i$.

## Main declarations

- `Papers.arxiv_1210_4670.isOpen_invertibleSumSet_in_projectionTupleSet`
- `Papers.arxiv_1210_4670.isClopen_completeProjectionSet_in_invertibleSumSet`
- `Papers.arxiv_1210_4670.orthogRetraction`, `Papers.arxiv_1210_4670.orthogDeformHomotopy`,
  and `exists_strongDeformationRetraction_completeProjectionSet_orthogonalResolutionSet`
- `Papers.arxiv_1210_4670.instLocallyPathConnectedSpaceCompleteProjectionSet`,
  `Papers.arxiv_1210_4670.locallyConnectedSpace_completeProjectionSet`,
  `Papers.arxiv_1210_4670.connectedComponent_eq_pathComponent_completeProjectionSet`,
  `Papers.arxiv_1210_4670.isPathConnected_connectedComponent_completeProjectionSet`
- `Papers.arxiv_1210_4670.connectedComponent_eq_iff_isTupleHomotopic`,
  `Papers.arxiv_1210_4670.connectedComponent_eq_iff_exists_mem_connectedComponent_one`,
  `Papers.arxiv_1210_4670.connectedComponent_eq_iff_exists_mem_connectedComponent_one'`

## Source correspondence

- `main.tex`:
  - Proposition 4.5(1) (`\label{prop5a}`, lines 885, 893–895):
    `Papers.arxiv_1210_4670.isOpen_invertibleSumSet_in_projectionTupleSet`.
  - Proposition 4.5(2) (`\label{prop5a}`, lines 886, 897–903):
    `Papers.arxiv_1210_4670.isClopen_completeProjectionSet_in_invertibleSumSet`.
  - Proposition 4.5(3) (`\label{prop5a}`, lines 887, 905–923):
    `Papers.arxiv_1210_4670.orthogRetraction`, `Papers.arxiv_1210_4670.orthogDeformHomotopy`,
    and `exists_strongDeformationRetraction_completeProjectionSet_orthogonalResolutionSet`.
  - Proposition 4.5(4) (`\label{prop5a}`, lines 888, 925–935):
    `Papers.arxiv_1210_4670.instLocallyPathConnectedSpaceCompleteProjectionSet`,
    `Papers.arxiv_1210_4670.locallyConnectedSpace_completeProjectionSet`,
    `Papers.arxiv_1210_4670.connectedComponent_eq_pathComponent_completeProjectionSet`,
    `Papers.arxiv_1210_4670.isPathConnected_connectedComponent_completeProjectionSet`.
  - Proposition 4.5(5) (`\label{prop5a}`, lines 889–890, 937–956):
    `Papers.arxiv_1210_4670.connectedComponent_eq_iff_isTupleHomotopic`,
    `Papers.arxiv_1210_4670.connectedComponent_eq_iff_exists_mem_connectedComponent_one`,
    `Papers.arxiv_1210_4670.connectedComponent_eq_iff_exists_mem_connectedComponent_one'`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1210_4670

open CStarAlgebra Filter Topology
open scoped CStarAlgebra ComplexOrder unitInterval

/-! ### Helper Lemmas on Norm Continuity, Joint Functional Calculus, and Units -/

section TopologicalHelpers

private lemma continuous_sum_apply_subtype {n : ℕ} {A : Type*} [Ring A] [TopologicalSpace A]
    [ContinuousAdd A] {S : Set (Fin n → A)} :
    Continuous fun P : S ↦ ∑ i : Fin n, (P : Fin n → A) i :=
  continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).comp continuous_subtype_val

private lemma continuous_ringInverse_sum {n : ℕ} {A : Type*} [NormedRing A]
    [HasSummableGeomSeries A] {S : Set (Fin n → A)}
    (hunit : ∀ P : S, IsUnit (∑ i : Fin n, (P : Fin n → A) i)) :
    Continuous fun P : S ↦ Ring.inverse (∑ i : Fin n, (P : Fin n → A) i) := by
  rw [continuous_iff_continuousAt]
  intro P
  have hinv : ContinuousAt Ring.inverse ((hunit P).unit : A) :=
    NormedRing.inverse_continuousAt (hunit P).unit
  rw [IsUnit.unit_spec] at hinv
  have hsum : ContinuousAt (fun Q : S ↦ ∑ i : Fin n, (Q : Fin n → A) i) P :=
    (continuous_sum_apply_subtype (n := n) (A := A)).continuousAt
  exact ContinuousAt.comp (f := fun Q : S ↦ ∑ i : Fin n, (Q : Fin n → A) i) hinv hsum

private lemma isSelfAdjoint_inv_of_isSelfAdjoint {A : Type*} [Ring A] [StarRing A]
    {u : Aˣ} (hu : IsSelfAdjoint (u : A)) : IsSelfAdjoint (↑u⁻¹ : A) := by
  rw [IsSelfAdjoint]
  have h1 : star (↑u⁻¹ : A) * (u : A) = 1 := by
    have hs := congrArg star u.mul_inv
    rwa [star_mul, hu.star_eq, star_one] at hs
  calc star (↑u⁻¹ : A) = (star (↑u⁻¹ : A) * (u : A)) * (↑u⁻¹ : A) := by
        rw [mul_assoc, u.mul_inv, mul_one]
    _ = (↑u⁻¹ : A) := by rw [h1, one_mul]

private lemma norm_le_one_of_isStarProjection_top {A : Type*} [CStarAlgebra A] {p : A}
    (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  have hsq : ‖p‖ ^ 2 = ‖p‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  nlinarith [norm_nonneg p]

private lemma spectrum_pos_unit_subset_Icc {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] {x : A} (hx_nn : 0 ≤ x) {u : Aˣ} (hu : (u : A) = x)
    {M_inv M_norm : ℝ} (hinv : ‖(↑u⁻¹ : A)‖ < M_inv) (hnorm : ‖x‖ ≤ M_norm) :
    spectrum ℝ x ⊆ Set.Icc M_inv⁻¹ M_norm := by
  have hsp : IsStrictlyPositive x := IsStrictlyPositive.iff_of_unital.mpr ⟨hx_nn, hu ▸ u.isUnit⟩
  intro r hr
  have hr_pos : 0 < r := hsp.spectrum_pos hr
  have hr_upper : r ≤ M_norm := by
    have hn : ‖r‖ ≤ ‖x‖ := spectrum.norm_le_norm_of_mem hr
    rw [Real.norm_eq_abs, abs_of_pos hr_pos] at hn
    exact hn.trans hnorm
  have hr_inv_mem : r⁻¹ ∈ spectrum ℝ (↑u⁻¹ : A) := by
    rw [spectrum.mem_iff] at hr ⊢
    intro hinv_unit
    apply hr
    have hfac : algebraMap ℝ A r - x =
        -(algebraMap ℝ A r * (u : A)) * (algebraMap ℝ A r⁻¹ - (↑u⁻¹ : A)) := by
      have h1 : algebraMap ℝ A r * (u : A) * algebraMap ℝ A r⁻¹ = (u : A) := by
        rw [mul_assoc, (Algebra.commutes r⁻¹ (u : A)).symm, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ hr_pos.ne', map_one, one_mul]
      have h2 : algebraMap ℝ A r * (u : A) * (↑u⁻¹ : A) = algebraMap ℝ A r := by
        rw [mul_assoc, u.mul_inv, mul_one]
      calc algebraMap ℝ A r - x
          = algebraMap ℝ A r - (u : A) := by rw [hu]
        _ = -((algebraMap ℝ A r * (u : A)) * algebraMap ℝ A r⁻¹) +
              (algebraMap ℝ A r * (u : A)) * (↑u⁻¹ : A) := by rw [h1, h2]; abel
        _ = -(algebraMap ℝ A r * (u : A)) * (algebraMap ℝ A r⁻¹ - (↑u⁻¹ : A)) := by
              rw [neg_mul, mul_sub, neg_sub]
              abel
    have hr_u : IsUnit (algebraMap ℝ A r) :=
      (isUnit_iff_ne_zero.mpr hr_pos.ne').map (algebraMap ℝ A)
    have hpre : IsUnit (-(algebraMap ℝ A r * (u : A))) := (hr_u.mul u.isUnit).neg
    exact hfac ▸ hpre.mul hinv_unit
  have hr_inv_norm : r⁻¹ ≤ ‖(↑u⁻¹ : A)‖ := by
    have hle := spectrum.norm_le_norm_of_mem hr_inv_mem
    rwa [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)] at hle
  have hr_lower : M_inv⁻¹ ≤ r := by
    calc M_inv⁻¹ ≤ ‖(↑u⁻¹ : A)‖⁻¹ := inv_anti₀ (Units.norm_pos u⁻¹) hinv.le
      _ ≤ (r⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hr_pos) hr_inv_norm
      _ = r := inv_inv r
  exact ⟨hr_lower, hr_upper⟩

private lemma continuous_sum_rpow_joint {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} {P : X → Fin n → A} (hP_cont : Continuous P)
    (hP_proj : ∀ x i, IsStarProjection (P x i)) (hP_unit : ∀ x, IsUnit (∑ i, P x i))
    {s : Y → ℝ} (hs : Continuous s) :
    Continuous fun p : X × Y ↦ (∑ i : Fin n, P p.1 i) ^ s p.2 := by
  by_cases hnt : Nontrivial A
  · rw [continuous_iff_continuousAt]
    intro ⟨x₀, y₀⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let S : X → A := fun x ↦ ∑ i : Fin n, P x i
    have hS_cont : Continuous S := continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).comp hP_cont
    have hS_nn : ∀ x, 0 ≤ S x := fun x ↦ Finset.sum_nonneg fun i _ ↦ (hP_proj x i).nonneg
    have hS_norm_le : ∀ x, ‖S x‖ ≤ (n : ℝ) := fun x ↦ calc
      ‖S x‖ ≤ ∑ i : Fin n, ‖P x i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ norm_le_one_of_isStarProjection_top (hP_proj x i)
      _ = (n : ℝ) := by simp
    have hinv_cont : Continuous fun x ↦ Ring.inverse (S x) := by
      rw [continuous_iff_continuousAt]
      intro x
      have h1 : ContinuousAt Ring.inverse (S x) := by
        have h := NormedRing.inverse_continuousAt (hP_unit x).unit
        rwa [IsUnit.unit_spec] at h
      exact h1.comp (hS_cont.continuousAt (x := x))
    let u₀ : Aˣ := (hP_unit x₀).unit
    let M : ℝ := 2 * ‖(↑u₀⁻¹ : A)‖ + 1
    have hM_lt : ‖(↑u₀⁻¹ : A)‖ < M := by
      have := norm_nonneg (↑u₀⁻¹ : A)
      dsimp only [M]; linarith
    have hM_pos : 0 < M := (norm_nonneg (↑u₀⁻¹ : A)).trans_lt hM_lt
    let U : Set X := {x : X | ‖Ring.inverse (S x)‖ < M}
    have hU_open : IsOpen U := isOpen_lt (hinv_cont.norm) continuous_const
    have hx₀_U : x₀ ∈ U := by
      change ‖Ring.inverse (S x₀)‖ < M
      have heq : Ring.inverse (S x₀) = (↑u₀⁻¹ : A) := by
        change Ring.inverse (∑ i : Fin n, P x₀ i) = (↑u₀⁻¹ : A)
        rw [← IsUnit.unit_spec (hP_unit x₀), Ring.inverse_unit]
      rwa [heq]
    have hspec_U : ∀ x : U, spectrum ℝ (S x.1) ⊆ Set.Icc M⁻¹ (n : ℝ) := fun x ↦ by
      have hux_norm : ‖(↑(hP_unit x.1).unit⁻¹ : A)‖ < M := by
        have hxU : ‖Ring.inverse (S x.1)‖ < M := x.2
        change ‖Ring.inverse (∑ i : Fin n, P x.1 i)‖ < M at hxU
        rwa [← IsUnit.unit_spec (hP_unit x.1), Ring.inverse_unit] at hxU
      exact spectrum_pos_unit_subset_Icc (hS_nn x.1) (IsUnit.unit_spec (hP_unit x.1))
        hux_norm (hS_norm_le x.1)
    let J : Set ℝ := Set.Icc M⁻¹ (n : ℝ)
    let I_s : Set ℝ := Set.Icc (s y₀ - 1) (s y₀ + 1)
    let K : Set (ℝ × ℝ) := I_s ×ˢ J
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hpow_cont : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 ^ q.1) K :=
      ContinuousOn.rpow continuousOn_snd continuousOn_fst fun q hq ↦
        Or.inl (lt_of_lt_of_le (inv_pos.mpr hM_pos) hq.2.1).ne'
    have huc := hK_comp.uniformContinuousOn_of_continuous hpow_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 4) (by positivity)
    have hcont_at_x0 : ContinuousAt (fun x : U ↦ (S x.1) ^ s y₀) ⟨x₀, hx₀_U⟩ := by
      have hfun : (fun x : U ↦ (S x.1) ^ s y₀) = fun x : U ↦ cfc (fun r : ℝ ↦ r ^ s y₀) (S x.1) :=
        funext fun x ↦ CFC.rpow_eq_cfc_real (hS_nn x.1)
      have hc : Continuous fun x : U ↦ cfc (fun r : ℝ ↦ r ^ s y₀) (S x.1) := by
        refine Continuous.cfc' isCompact_Icc (fun r : ℝ ↦ r ^ s y₀)
          (hS_cont.comp continuous_subtype_val) hspec_U ?_ (fun x ↦ (hS_nn x.1).isSelfAdjoint)
        exact ContinuousOn.rpow_const continuousOn_id fun r hr ↦
          Or.inl (lt_of_lt_of_le (inv_pos.mpr hM_pos) hr.1).ne'
      rw [hfun]
      exact hc.continuousAt
    have hV_sub : ∀ᶠ x : U in 𝓝 ⟨x₀, hx₀_U⟩, ‖(S x.1) ^ s y₀ - (S x₀) ^ s y₀‖ < ε / 2 := by
      have h1 := Metric.tendsto_nhds.mp hcont_at_x0 (ε / 2) (half_pos hε)
      simpa only [dist_eq_norm] using h1
    obtain ⟨V₀, hV₀_sub, hV₀_open, hx₀_V₀⟩ := eventually_nhds_iff.mp hV_sub
    let V : Set X := Subtype.val '' V₀
    have hV_open : IsOpen V := hU_open.isOpenEmbedding_subtypeVal.isOpenMap V₀ hV₀_open
    have hx₀_V : x₀ ∈ V := ⟨⟨x₀, hx₀_U⟩, hx₀_V₀, rfl⟩
    have hW_sub : ∀ᶠ y in 𝓝 y₀, |s y - s y₀| < min δ 1 := by
      have h1 := Metric.tendsto_nhds.mp (hs.continuousAt (x := y₀)) (min δ 1)
        (lt_min hδ_pos zero_lt_one)
      simpa only [Real.dist_eq] using h1
    obtain ⟨W, hW_sub, hW_open, hy₀_W⟩ := eventually_nhds_iff.mp hW_sub
    have hVW_nhds : V ×ˢ W ∈ 𝓝 (x₀, y₀) := (hV_open.prod hW_open).mem_nhds ⟨hx₀_V, hy₀_W⟩
    filter_upwards [hVW_nhds] with ⟨x, y⟩ ⟨⟨⟨x', hx'U⟩, hx'V₀, hx'eq⟩, hyW⟩
    change x' = x at hx'eq
    subst hx'eq
    have hx_bound : ‖(S x') ^ s y₀ - (S x₀) ^ s y₀‖ < ε / 2 := hV₀_sub ⟨x', hx'U⟩ hx'V₀
    have hy_bound : |s y - s y₀| < min δ 1 := hW_sub y hyW
    have hsy_mem : s y ∈ I_s := ⟨by linarith [(abs_lt.mp hy_bound).1, min_le_right δ 1],
      by linarith [(abs_lt.mp hy_bound).2, min_le_right δ 1]⟩
    have hsy0_mem : s y₀ ∈ I_s := ⟨by linarith, by linarith⟩
    have hsub_cfc : (S x') ^ s y - (S x') ^ s y₀ =
        cfc (fun r : ℝ ↦ r ^ s y - r ^ s y₀) (S x') := by
      have hc1 : ContinuousOn (fun r : ℝ ↦ r ^ s y) (spectrum ℝ (S x')) :=
        ContinuousOn.rpow_const continuousOn_id fun r hr ↦
          Or.inl (lt_of_lt_of_le (inv_pos.mpr hM_pos) (hspec_U ⟨x', hx'U⟩ hr).1).ne'
      have hc0 : ContinuousOn (fun r : ℝ ↦ r ^ s y₀) (spectrum ℝ (S x')) :=
        ContinuousOn.rpow_const continuousOn_id fun r hr ↦
          Or.inl (lt_of_lt_of_le (inv_pos.mpr hM_pos) (hspec_U ⟨x', hx'U⟩ hr).1).ne'
      rw [CFC.rpow_eq_cfc_real (hS_nn x'), CFC.rpow_eq_cfc_real (hS_nn x'),
        ← cfc_sub _ _ (S x') hc1 hc0]
    have hy_unif : ‖(S x') ^ s y - (S x') ^ s y₀‖ ≤ ε / 4 := by
      rw [hsub_cfc]
      refine norm_cfc_le (by positivity) fun r hr ↦ ?_
      have hrJ : r ∈ J := hspec_U ⟨x', hx'U⟩ hr
      have hdist : dist (s y, r) (s y₀, r) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
        exact (Real.dist_eq _ _ ▸ hy_bound).trans_le (min_le_left δ 1)
      have hlt := hδ (s y, r) ⟨hsy_mem, hrJ⟩ (s y₀, r) ⟨hsy0_mem, hrJ⟩ hdist
      simpa only [Real.dist_eq, Real.norm_eq_abs] using hlt.le
    rw [dist_eq_norm]
    calc ‖(S x') ^ s y - (S x₀) ^ s y₀‖
        = ‖((S x') ^ s y - (S x') ^ s y₀) + ((S x') ^ s y₀ - (S x₀) ^ s y₀)‖ := by abel_nf
      _ ≤ ‖(S x') ^ s y - (S x') ^ s y₀‖ + ‖(S x') ^ s y₀ - (S x₀) ^ s y₀‖ := norm_add_le _ _
      _ < ε / 4 + ε / 2 := add_lt_add_of_le_of_lt hy_unif hx_bound
      _ < ε := by linarith
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    rw [continuous_iff_continuousAt]
    intro p₀
    rw [ContinuousAt, show (fun p : X × Y ↦ (∑ i : Fin n, P p.1 i) ^ s p.2) =
        fun _ ↦ (∑ i : Fin n, P p₀.1 i) ^ s p₀.2 from funext fun _ ↦ Subsingleton.elim _ _]
    exact tendsto_const_nhds

private lemma continuous_rpow_neg_half_on_unitInterval {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {E : unitInterval → A} (hE_cont : Continuous E)
    (hE_nn : ∀ t, 0 ≤ E t) (hE_unit : ∀ t, IsUnit (E t)) :
    Continuous fun t : unitInterval ↦ E t ^ (-(1 / 2 : ℝ)) := by
  by_cases hnt : Nontrivial A
  · have hinv_cont : Continuous fun t : unitInterval ↦ Ring.inverse (E t) := by
      rw [continuous_iff_continuousAt]
      intro t
      have h1 : ContinuousAt Ring.inverse ((hE_unit t).unit : A) :=
        NormedRing.inverse_continuousAt (hE_unit t).unit
      rw [IsUnit.unit_spec] at h1
      exact h1.comp (hE_cont.continuousAt (x := t))
    have hcomp_I : IsCompact (Set.univ : Set unitInterval) := isCompact_univ
    obtain ⟨t₁, _, ht₁_max⟩ := hcomp_I.exists_isMaxOn Set.univ_nonempty
      hE_cont.norm.continuousOn
    obtain ⟨t₂, _, ht₂_max⟩ := hcomp_I.exists_isMaxOn Set.univ_nonempty
      hinv_cont.norm.continuousOn
    let M_norm : ℝ := ‖E t₁‖ + 1
    let M_inv : ℝ := ‖Ring.inverse (E t₂)‖ + 1
    have hM_inv_pos : 0 < M_inv := by
      have := norm_nonneg (Ring.inverse (E t₂))
      dsimp only [M_inv]; linarith
    have hspec : ∀ t : unitInterval, spectrum ℝ (E t) ⊆ Set.Icc M_inv⁻¹ M_norm := fun t ↦ by
      have hnorm : ‖E t‖ ≤ M_norm :=
        (ht₁_max (Set.mem_univ t)).trans (by dsimp only [M_norm]; linarith)
      have hinv : ‖(↑(hE_unit t).unit⁻¹ : A)‖ < M_inv := by
        have hle : ‖Ring.inverse (E t)‖ ≤ ‖Ring.inverse (E t₂)‖ := ht₂_max (Set.mem_univ t)
        rw [← IsUnit.unit_spec (hE_unit t), Ring.inverse_unit] at hle
        dsimp only [M_inv]; linarith
      exact spectrum_pos_unit_subset_Icc (hE_nn t) (IsUnit.unit_spec (hE_unit t)) hinv hnorm
    have hfun : (fun t : unitInterval ↦ E t ^ (-(1 / 2 : ℝ))) =
        fun t ↦ cfc (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) (E t) :=
      funext fun t ↦ CFC.rpow_eq_cfc_real (hE_nn t)
    rw [hfun]
    refine Continuous.cfc' isCompact_Icc (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) hE_cont hspec ?_
      (fun t ↦ (hE_nn t).isSelfAdjoint)
    exact ContinuousOn.rpow_const continuousOn_id fun r hr ↦
      Or.inl (lt_of_lt_of_le (inv_pos.mpr hM_inv_pos) hr.1).ne'
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    rw [show (fun t : unitInterval ↦ E t ^ (-(1 / 2 : ℝ))) =
        fun _ ↦ E 0 ^ (-(1 / 2 : ℝ)) from funext fun _ ↦ Subsingleton.elim _ _]
    exact continuous_const

private lemma continuous_kaplanskyOrthogonalize_comp_top {A X : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [TopologicalSpace X] {e : X → A} (he : Continuous e) :
    Continuous fun x ↦ kaplanskyOrthogonalize (e x) := by
  have hcoe : (fun x ↦ kaplanskyOrthogonalize (e x)) =
      fun x ↦ e x * star (e x) * Ring.inverse (kaplanskyWeight (e x)) := by
    ext1 x
    rw [kaplanskyOrthogonalize_def, ← Ring.inverse_unit (kaplanskyWeightUnit (e x)),
      coe_kaplanskyWeightUnit]
  rw [hcoe]
  refine (he.mul he.star).mul ?_
  rw [continuous_iff_continuousAt]
  intro x
  have hw_cont : Continuous fun y ↦ kaplanskyWeight (e y) := by
    have heq : (fun y ↦ kaplanskyWeight (e y)) =
        fun y ↦ 1 + star (e y - star (e y)) * (e y - star (e y)) := by
      ext1 y; exact kaplanskyWeight_def (e y)
    rw [heq]
    exact continuous_const.add ((he.sub he.star).star.mul (he.sub he.star))
  have hinv_at : ContinuousAt Ring.inverse (kaplanskyWeight (e x)) := by
    rw [← coe_kaplanskyWeightUnit (e x)]
    exact NormedRing.inverse_continuousAt (kaplanskyWeightUnit (e x))
  exact hinv_at.comp (f := fun y ↦ kaplanskyWeight (e y)) (x := x) hw_cont.continuousAt

private lemma nearProjection_eq_self_of_isStarProjection {A : Type*} [CStarAlgebra A]
    {p : A} (hp : IsStarProjection p) : nearProjection p = p := by
  rw [nearProjection_def]
  have hcont : ContinuousOn ((Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ)) (spectrum ℝ p) := by
    classical
    rw [← Set.piecewise_eq_indicator]
    refine ContinuousOn.piecewise (fun x hx ↦ ?_) continuousOn_const continuousOn_const
    have hx_half : x = 1 / 2 := Set.mem_singleton_iff.mp (frontier_Ioi (a := (1 / 2 : ℝ)) ▸ hx.2)
    have hpoly : p ^ 2 - p = cfc (fun t : ℝ ↦ t ^ 2 - t) p := by
      rw [cfc_sub (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ t) p
          (continuousOn_id.pow 2) continuousOn_id,
        cfc_pow_id (R := ℝ) p 2 hp.isSelfAdjoint, cfc_id' ℝ p hp.isSelfAdjoint]
    have hspec : (1 / 2 : ℝ) ^ 2 - 1 / 2 ∈ spectrum ℝ (p ^ 2 - p) := by
      rw [hpoly, cfc_map_spectrum (fun t : ℝ ↦ t ^ 2 - t) p hp.isSelfAdjoint]
      exact ⟨1 / 2, hx_half ▸ hx.1, rfl⟩
    have hzero : p ^ 2 - p = 0 := by rw [sq, hp.isIdempotentElem.eq, sub_self]
    rw [hzero] at hspec
    have hnt : Nontrivial A := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      simp at hspec
    have h0 : (1 / 2 : ℝ) ^ 2 - 1 / 2 = 0 := by simpa using hspec
    norm_num at h0
  nth_rw 2 [← cfc_id' ℝ p hp.isSelfAdjoint]
  refine cfc_congr fun t ht ↦ ?_
  have hpoly : p ^ 2 - p = cfc (fun x : ℝ ↦ x ^ 2 - x) p := by
    rw [cfc_sub (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ x) p
        (continuousOn_id.pow 2) continuousOn_id,
      cfc_pow_id (R := ℝ) p 2 hp.isSelfAdjoint, cfc_id' ℝ p hp.isSelfAdjoint]
  have hspec : t ^ 2 - t ∈ spectrum ℝ (p ^ 2 - p) := by
    rw [hpoly, cfc_map_spectrum (fun x : ℝ ↦ x ^ 2 - x) p hp.isSelfAdjoint]
    exact ⟨t, ht, rfl⟩
  have hzero : p ^ 2 - p = 0 := by rw [sq, hp.isIdempotentElem.eq, sub_self]
  rw [hzero] at hspec
  have ht01 : t = 0 ∨ t = 1 := by
    by_cases hnt : Nontrivial A
    · have h0 : t ^ 2 - t = 0 := by simpa using hspec
      rcases mul_eq_zero.mp (show t * (t - 1) = 0 by linear_combination h0) with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
      simp at ht
  rcases ht01 with rfl | rfl
  · simp
  · simp; norm_num

private lemma isNontrivialProjection_of_norm_sub_lt_one_top {A : Type*} [CStarAlgebra A]
    {p q : A} (hp : IsNontrivialProjection p) (hq : IsStarProjection q) (hpq : ‖p - q‖ < 1) :
    IsNontrivialProjection q := by
  refine ⟨hq, fun hq0 ↦ ?_, fun hq1 ↦ ?_⟩
  · rw [hq0, sub_zero] at hpq
    have hsq : ‖p‖ ^ 2 = ‖p‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, hp.1.isSelfAdjoint.star_eq,
        hp.1.isIdempotentElem.eq]
    have hnorm1 : ‖p‖ = 1 :=
      mul_left_cancel₀ (norm_ne_zero_iff.mpr hp.ne_zero) (by simpa [sq] using hsq)
    linarith
  · rw [hq1] at hpq
    have hp1 : IsNontrivialProjection (1 - p) := hp.one_sub
    have hnorm1 : ‖1 - p‖ = 1 := by
      have hsq : ‖1 - p‖ ^ 2 = ‖1 - p‖ := by
        rw [sq, ← CStarRing.norm_star_mul_self, hp1.1.isSelfAdjoint.star_eq,
          hp1.1.isIdempotentElem.eq]
      exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hp1.ne_zero) (by simpa [sq] using hsq)
    rw [norm_sub_rev] at hpq
    linarith

private lemma joined_one_units_of_mem_connectedComponent {A : Type*} [CStarAlgebra A]
    {D : Aˣ} (hD : D ∈ connectedComponent (1 : Aˣ)) : Joined (1 : Aˣ) D := by
  have hloc : LocallyPathConnectedSpace Aˣ := by
    rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
    intro x U hU hxU
    have hU_img : IsOpen ((Units.val : Aˣ → A) '' U) :=
      Units.isOpenMap_val U hU
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_img (x : A) ⟨x, hxU, rfl⟩
    let V : Set Aˣ := (Units.val : Aˣ → A) ⁻¹' Metric.ball (x : A) r
    have hV_open : IsOpen V := Metric.isOpen_ball.preimage Units.isOpenEmbedding_val.continuous
    have hxV : x ∈ V := by simp [V, Metric.mem_ball_self hr_pos]
    refine Filter.mem_of_superset (hV_open.mem_nhds hxV) fun y hy ↦ ?_
    have hy_ball : (y : A) ∈ Metric.ball (x : A) r := hy
    have hconv : Convex ℝ (Metric.ball (x : A) r) := convex_ball (x : A) r
    let γ_A : unitInterval → A := fun t ↦ (1 - (t : ℝ)) • (x : A) + (t : ℝ) • (y : A)
    have hγ_mem : ∀ t : unitInterval, γ_A t ∈ Metric.ball (x : A) r := fun t ↦
      hconv (Metric.mem_ball_self hr_pos) hy_ball (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
    have hγ_U : ∀ t : unitInterval, ∃ z ∈ U, (z : A) = γ_A t := fun t ↦ hr_ball (hγ_mem t)
    choose z hzU hz_eq using hγ_U
    have hz_cont : Continuous z := by
      rw [Units.isOpenEmbedding_val.toIsEmbedding.continuous_iff]
      change Continuous fun t : unitInterval ↦ (z t : A)
      have hfun : (fun t : unitInterval ↦ (z t : A)) = γ_A := funext hz_eq
      rw [hfun]
      exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    refine ⟨{
      toFun := z
      continuous_toFun := hz_cont
      source' := Units.ext (by rw [hz_eq 0]; simp [γ_A])
      target' := Units.ext (by rw [hz_eq 1]; simp [γ_A]) }, fun t ↦ hzU t⟩
  rw [← pathComponent_eq_connectedComponent] at hD
  exact mem_pathComponent_iff.mp hD

private lemma isUnit_and_conj_of_unitary_conj {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n : ℕ} {P Q : completeProjectionSet n A} (u : Fin n → unitary A)
    (hu : ∀ i, (u i : A) * (P : Fin n → A) i * star (u i : A) = (Q : Fin n → A) i) :
    let X : A := ∑ i : Fin n, (P : Fin n → A) i * star (u i : A) * (Q : Fin n → A) i
    let D : A := (↑P.2.sumUnit⁻¹ : A) * X
    IsUnit D ∧ ∀ i : Fin n, (Q : Fin n → A) i = star D * (P : Fin n → A) i * D := by
  intro X D
  have hP : IsComplete (P : Fin n → A) := P.2
  have hQ : IsComplete (Q : Fin n → A) := Q.2
  let A₀ : A := ∑ i, (P : Fin n → A) i
  let A₁ : A := ∑ i, (Q : Fin n → A) i
  have hA₀_nn : 0 ≤ A₀ := Finset.sum_nonneg fun i _ ↦ (hP.1.isStarProjection i).nonneg
  have hA₁_nn : 0 ≤ A₁ := Finset.sum_nonneg fun i _ ↦ (hQ.1.isStarProjection i).nonneg
  let h₀ : A := A₀ ^ (-(1 / 2 : ℝ))
  let h₁ : A := A₁ ^ (-(1 / 2 : ℝ))
  let s₀ : A := CFC.sqrt A₀
  let s₁ : A := CFC.sqrt A₁
  obtain ⟨hs₀_h₀, hh₀_s₀⟩ := sqrt_mul_rpow_neg_half hA₀_nn hP.hasInvertibleSum.2
  obtain ⟨hs₁_h₁, hh₁_s₁⟩ := sqrt_mul_rpow_neg_half hA₁_nn hQ.hasInvertibleSum.2
  have hs₀_sq : s₀ * s₀ = A₀ := CFC.sqrt_mul_sqrt_self A₀ hA₀_nn
  have hs₁_sq : s₁ * s₁ = A₁ := CFC.sqrt_mul_sqrt_self A₁ hA₁_nn
  have hh₀_sq : h₀ * h₀ = (↑hP.sumUnit⁻¹ : A) := by
    have hu_nn : 0 ≤ (hP.sumUnit : A) := hP.coe_sumUnit ▸ hA₀_nn
    calc h₀ * h₀ = (hP.sumUnit : A) ^ (-(1 / 2 : ℝ)) * (hP.sumUnit : A) ^ (-(1 / 2 : ℝ)) := by
          dsimp only [h₀]; rw [hP.coe_sumUnit]
      _ = (hP.sumUnit : A) ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) := (CFC.rpow_add hP.sumUnit.isUnit).symm
      _ = (hP.sumUnit : A) ^ (-1 : ℝ) := by norm_num
      _ = (↑hP.sumUnit⁻¹ : A) := CFC.rpow_neg_one_eq_inv hP.sumUnit hu_nn
  have hh₁_sq : h₁ * h₁ = (↑hQ.sumUnit⁻¹ : A) := by
    have hu_nn : 0 ≤ (hQ.sumUnit : A) := hQ.coe_sumUnit ▸ hA₁_nn
    calc h₁ * h₁ = (hQ.sumUnit : A) ^ (-(1 / 2 : ℝ)) * (hQ.sumUnit : A) ^ (-(1 / 2 : ℝ)) := by
          dsimp only [h₁]; rw [hQ.coe_sumUnit]
      _ = (hQ.sumUnit : A) ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) := (CFC.rpow_add hQ.sumUnit.isUnit).symm
      _ = (hQ.sumUnit : A) ^ (-1 : ℝ) := by norm_num
      _ = (↑hQ.sumUnit⁻¹ : A) := CFC.rpow_neg_one_eq_inv hQ.sumUnit hu_nn
  have hh₀_sa : IsSelfAdjoint h₀ := CFC.rpow_nonneg.isSelfAdjoint
  have hh₁_sa : IsSelfAdjoint h₁ := CFC.rpow_nonneg.isSelfAdjoint
  let V : Fin n → A := fun i ↦ (u i : A) * (P : Fin n → A) i
  have hVP (i : Fin n) : V i * (P : Fin n → A) i = V i := by
    dsimp only [V]; rw [mul_assoc, (hP.1.isStarProjection i).isIdempotentElem.eq]
  have hQV (i : Fin n) : (Q : Fin n → A) i * V i = V i := by
    dsimp only [V]; rw [← hu i]
    calc ((u i : A) * (P : Fin n → A) i * star (u i : A)) * ((u i : A) * (P : Fin n → A) i)
        = (u i : A) * ((P : Fin n → A) i * (star (u i : A) * (u i : A)) * (P : Fin n → A) i) := by
            simp only [mul_assoc]
      _ = (u i : A) * (P : Fin n → A) i := by
            rw [Unitary.coe_star_mul_self, mul_one, (hP.1.isStarProjection i).isIdempotentElem.eq]
  have hVsV (i : Fin n) : star (V i) * V i = (P : Fin n → A) i := by
    dsimp only [V]; rw [star_mul, (hP.1.isStarProjection i).isSelfAdjoint.star_eq]
    calc (P : Fin n → A) i * star (u i : A) * ((u i : A) * (P : Fin n → A) i)
        = (P : Fin n → A) i * (star (u i : A) * (u i : A)) * (P : Fin n → A) i := by
            simp only [mul_assoc]
      _ = (P : Fin n → A) i := by
            rw [Unitary.coe_star_mul_self, mul_one, (hP.1.isStarProjection i).isIdempotentElem.eq]
  have hVVs (i : Fin n) : V i * star (V i) = (Q : Fin n → A) i := by
    dsimp only [V]; rw [star_mul, (hP.1.isStarProjection i).isSelfAdjoint.star_eq]
    calc (u i : A) * (P : Fin n → A) i * ((P : Fin n → A) i * star (u i : A))
        = (u i : A) * ((P : Fin n → A) i * (P : Fin n → A) i) * star (u i : A) := by
            simp only [mul_assoc]
      _ = (Q : Fin n → A) i := by rw [(hP.1.isStarProjection i).isIdempotentElem.eq, hu i]
  have hPVs (i : Fin n) : (P : Fin n → A) i * star (V i) = star (V i) := by
    have hs := congrArg star (hVP i)
    rwa [star_mul, (hP.1.isStarProjection i).isSelfAdjoint.star_eq] at hs
  have hVsQ (i : Fin n) : star (V i) * (Q : Fin n → A) i = star (V i) := by
    have hs := congrArg star (hQV i)
    rwa [star_mul, (hQ.1.isStarProjection i).isSelfAdjoint.star_eq] at hs
  have hX_eq : X = ∑ i : Fin n, (P : Fin n → A) i * star (V i) * (Q : Fin n → A) i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc (P : Fin n → A) i * star (u i : A) * (Q : Fin n → A) i
        = ((P : Fin n → A) i * (P : Fin n → A) i) * star (u i : A) * (Q : Fin n → A) i := by
            rw [(hP.1.isStarProjection i).isIdempotentElem.eq]
      _ = (P : Fin n → A) i * star (V i) * (Q : Fin n → A) i := by
            dsimp only [V]; rw [star_mul, (hP.1.isStarProjection i).isSelfAdjoint.star_eq]
            simp only [mul_assoc]
  have hX_star : star X = ∑ i : Fin n, (Q : Fin n → A) i * V i * (P : Fin n → A) i := by
    rw [hX_eq, star_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc star ((P : Fin n → A) i * star (V i) * (Q : Fin n → A) i)
        = star ((Q : Fin n → A) i) * star ((P : Fin n → A) i * star (V i)) := star_mul _ _
      _ = (Q : Fin n → A) i * (V i * (P : Fin n → A) i) := by
            rw [(hQ.1.isStarProjection i).isSelfAdjoint.star_eq, star_mul, star_star,
              (hP.1.isStarProjection i).isSelfAdjoint.star_eq]
      _ = (Q : Fin n → A) i * V i * (P : Fin n → A) i := (mul_assoc _ _ _).symm
  let W : A := h₀ * X * h₁
  have hW_star_mul : star W * W = 1 := by
    have hmid : star X * (↑hP.sumUnit⁻¹ : A) * X = A₁ := by
      rw [hX_star, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hX_eq, Finset.mul_sum, Finset.sum_eq_single i]
      · calc (Q : Fin n → A) i * V i * (P : Fin n → A) i * (↑hP.sumUnit⁻¹ : A) *
              ((P : Fin n → A) i * star (V i) * (Q : Fin n → A) i)
            = ((Q : Fin n → A) i * V i) * ((P : Fin n → A) i * (↑hP.sumUnit⁻¹ : A) *
                (P : Fin n → A) i) * (star (V i) * (Q : Fin n → A) i) := by simp only [mul_assoc]
          _ = V i * (P : Fin n → A) i * star (V i) := by
                rw [hP.mul_inv_sum_mul_self hP.coe_sumUnit i, hQV i, hVsQ i]
          _ = (Q : Fin n → A) i := by rw [hVP i, hVVs i]
      · intro j _ hji
        calc (Q : Fin n → A) i * V i * (P : Fin n → A) i * (↑hP.sumUnit⁻¹ : A) *
              ((P : Fin n → A) j * star (V j) * (Q : Fin n → A) j)
            = (Q : Fin n → A) i * V i * ((P : Fin n → A) i * (↑hP.sumUnit⁻¹ : A) *
                (P : Fin n → A) j) * star (V j) * (Q : Fin n → A) j := by simp only [mul_assoc]
          _ = 0 := by rw [hP.mul_inv_sum_mul_of_ne hP.coe_sumUnit hji.symm,
              mul_zero, zero_mul, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    calc star W * W
        = h₁ * (star X * (h₀ * h₀) * X) * h₁ := by
            dsimp only [W]; rw [star_mul, star_mul, hh₀_sa.star_eq, hh₁_sa.star_eq]
            simp only [mul_assoc]
      _ = (h₁ * s₁) * (s₁ * h₁) := by rw [hh₀_sq, hmid, ← hs₁_sq]; simp only [mul_assoc]
      _ = 1 := by rw [hh₁_s₁, hs₁_h₁, mul_one]
  have hW_mul_star : W * star W = 1 := by
    have hmid : X * (↑hQ.sumUnit⁻¹ : A) * star X = A₀ := by
      rw [hX_star]
      nth_rw 1 [hX_eq]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · calc (P : Fin n → A) i * star (V i) * (Q : Fin n → A) i * (↑hQ.sumUnit⁻¹ : A) *
              ((Q : Fin n → A) i * V i * (P : Fin n → A) i)
            = ((P : Fin n → A) i * star (V i)) * ((Q : Fin n → A) i * (↑hQ.sumUnit⁻¹ : A) *
                (Q : Fin n → A) i) * (V i * (P : Fin n → A) i) := by simp only [mul_assoc]
          _ = star (V i) * (Q : Fin n → A) i * V i := by
                rw [hQ.mul_inv_sum_mul_self hQ.coe_sumUnit i, hPVs i, hVP i]
          _ = (P : Fin n → A) i := by rw [hVsQ i, hVsV i]
      · intro j _ hji
        calc (P : Fin n → A) i * star (V i) * (Q : Fin n → A) i * (↑hQ.sumUnit⁻¹ : A) *
              ((Q : Fin n → A) j * V j * (P : Fin n → A) j)
            = (P : Fin n → A) i * star (V i) * ((Q : Fin n → A) i * (↑hQ.sumUnit⁻¹ : A) *
                (Q : Fin n → A) j) * V j * (P : Fin n → A) j := by simp only [mul_assoc]
          _ = 0 := by rw [hQ.mul_inv_sum_mul_of_ne hQ.coe_sumUnit hji.symm,
              mul_zero, zero_mul, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    calc W * star W
        = h₀ * (X * (h₁ * h₁) * star X) * h₀ := by
            dsimp only [W]; rw [star_mul, star_mul, hh₀_sa.star_eq, hh₁_sa.star_eq]
            simp only [mul_assoc]
      _ = (h₀ * s₀) * (s₀ * h₀) := by rw [hh₁_sq, hmid, ← hs₀_sq]; simp only [mul_assoc]
      _ = 1 := by rw [hh₀_s₀, hs₀_h₀, mul_one]
  have hD_eq : D = h₀ * W * s₁ := by
    dsimp only [D, W]
    calc (↑hP.sumUnit⁻¹ : A) * X
        = (h₀ * h₀) * X * (h₁ * s₁) := by rw [hh₀_sq, hh₁_s₁, mul_one]
      _ = h₀ * (h₀ * X * h₁) * s₁ := by simp only [mul_assoc]
  have hD_unit : IsUnit D := hD_eq ▸
    ((isUnit_iff_exists.mpr ⟨s₀, hh₀_s₀, hs₀_h₀⟩).mul
      (isUnit_iff_exists.mpr ⟨star W, hW_mul_star, hW_star_mul⟩)).mul
      (isUnit_iff_exists.mpr ⟨h₁, hs₁_h₁, hh₁_s₁⟩)
  have hinv_sa : IsSelfAdjoint (↑hP.sumUnit⁻¹ : A) :=
    (CFC.inv_nonneg_of_nonneg hP.sumUnit (hP.coe_sumUnit ▸ hA₀_nn)).isSelfAdjoint
  refine ⟨hD_unit, fun i ↦ ?_⟩
  dsimp only [D]
  rw [star_mul, hinv_sa.star_eq, hX_star]
  have hL : (∑ k : Fin n, (Q : Fin n → A) k * V k * (P : Fin n → A) k) *
      (↑hP.sumUnit⁻¹ : A) * (P : Fin n → A) i = (Q : Fin n → A) i * V i * (P : Fin n → A) i := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_eq_single i]
    · calc (Q : Fin n → A) i * V i * (P : Fin n → A) i * (↑hP.sumUnit⁻¹ : A) *
            (P : Fin n → A) i
          = ((Q : Fin n → A) i * V i) * ((P : Fin n → A) i * (↑hP.sumUnit⁻¹ : A) *
              (P : Fin n → A) i) := by simp only [mul_assoc]
        _ = (Q : Fin n → A) i * V i * (P : Fin n → A) i := by
              rw [hP.mul_inv_sum_mul_self hP.coe_sumUnit i]
    · intro k _ hki
      calc (Q : Fin n → A) k * V k * (P : Fin n → A) k * (↑hP.sumUnit⁻¹ : A) * (P : Fin n → A) i
          = ((Q : Fin n → A) k * V k) * ((P : Fin n → A) k * (↑hP.sumUnit⁻¹ : A) *
              (P : Fin n → A) i) := by simp only [mul_assoc]
        _ = 0 := by rw [hP.mul_inv_sum_mul_of_ne hP.coe_sumUnit hki, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  symm
  calc ((∑ k : Fin n, (Q : Fin n → A) k * V k * (P : Fin n → A) k) * (↑hP.sumUnit⁻¹ : A)) *
        (P : Fin n → A) i * ((↑hP.sumUnit⁻¹ : A) * X)
      = ((Q : Fin n → A) i * V i * (P : Fin n → A) i) * ((↑hP.sumUnit⁻¹ : A) * X) := by
          rw [← hL]
    _ = ∑ j : Fin n, (Q : Fin n → A) i * V i *
          ((P : Fin n → A) i * (↑hP.sumUnit⁻¹ : A) * (P : Fin n → A) j) *
          star (V j) * (Q : Fin n → A) j := by
          rw [hX_eq, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by simp only [mul_assoc]
    _ = (Q : Fin n → A) i * V i * (P : Fin n → A) i * star (V i) * (Q : Fin n → A) i := by
          rw [Finset.sum_eq_single i]
          · rw [hP.mul_inv_sum_mul_self hP.coe_sumUnit i]
          · intro j _ hji
            rw [hP.mul_inv_sum_mul_of_ne hP.coe_sumUnit hji.symm, mul_zero, zero_mul, zero_mul]
          · intro hi; exact absurd (Finset.mem_univ i) hi
    _ = V i * (P : Fin n → A) i * star (V i) := by
          calc (Q : Fin n → A) i * V i * (P : Fin n → A) i * star (V i) * (Q : Fin n → A) i
              = ((Q : Fin n → A) i * V i) * (P : Fin n → A) i *
                  (star (V i) * (Q : Fin n → A) i) := by simp only [mul_assoc]
            _ = V i * (P : Fin n → A) i * star (V i) := by rw [hQV i, hVsQ i]
    _ = (Q : Fin n → A) i := by rw [hVP i, hVVs i]

end TopologicalHelpers

/-! ### Proposition 4.5: Topological Properties of $\mathbf{PC}_n(\mathcal{A})$
-/

section Proposition4_5

/-- **Proposition 4.5(1)**: $\mathbf{PI}_n(\mathcal{A})$ is open in
$\mathbf{P}_n(\mathcal{A})$. -/
theorem isOpen_invertibleSumSet_in_projectionTupleSet (n : ℕ) (A : Type*) [CStarAlgebra A] :
    IsOpen {P : projectionTupleSet n A | (P : Fin n → A) ∈ invertibleSumSet n A} := by
  have hpre : {P : projectionTupleSet n A | (P : Fin n → A) ∈ invertibleSumSet n A} =
      (fun P : projectionTupleSet n A ↦ ∑ i : Fin n, (P : Fin n → A) i) ⁻¹'
        {x : A | IsUnit x} := by
    ext P
    simp only [Set.mem_ofPred_eq, mem_invertibleSumSet_iff, hasInvertibleSum_iff,
      Set.mem_preimage]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨P.2, h⟩⟩
  rw [hpre]
  exact Units.isOpen.preimage continuous_sum_apply_subtype

/-- **Proposition 4.5(2)**: $\mathbf{PC}_n(\mathcal{A})$ is a clopen subset of
$\mathbf{PI}_n(\mathcal{A})$. -/
theorem isClopen_completeProjectionSet_in_invertibleSumSet (n : ℕ) (A : Type*) [CStarAlgebra A] :
    IsClopen {P : invertibleSumSet n A | (P : Fin n → A) ∈ completeProjectionSet n A} := by
  classical
  let S : invertibleSumSet n A → A := fun P ↦ ∑ i : Fin n, (P : Fin n → A) i
  let Sinv : invertibleSumSet n A → A := fun P ↦ Ring.inverse (S P)
  let F : invertibleSumSet n A → ℝ := fun P ↦
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
      ((n : ℝ) - 1) * ‖S P‖ ^ 2 * ‖Sinv P‖ * ‖(P : Fin n → A) i * Sinv P * (P : Fin n → A) j‖
  have hS_cont : Continuous S := continuous_sum_apply_subtype
  have hSinv_cont : Continuous Sinv :=
    continuous_ringInverse_sum fun P ↦ P.2.2
  have hF_cont : Continuous F := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    have hPi_cont : Continuous fun P : invertibleSumSet n A ↦ (P : Fin n → A) i :=
      (continuous_apply i).comp continuous_subtype_val
    have hPj_cont : Continuous fun P : invertibleSumSet n A ↦ (P : Fin n → A) j :=
      (continuous_apply j).comp continuous_subtype_val
    exact ((continuous_const.mul (hS_cont.norm.pow 2)).mul hSinv_cont.norm).mul
      ((hPi_cont.mul hSinv_cont).mul hPj_cont).norm
  have hF_mem_Ioo : {P : invertibleSumSet n A | (P : Fin n → A) ∈ completeProjectionSet n A} =
      F ⁻¹' Set.Ioo (-1) 1 := by
    ext P
    simp only [Set.mem_ofPred_eq, mem_completeProjectionSet_iff, Set.mem_preimage, Set.mem_Ioo]
    constructor
    · intro hcomp
      have hF0 : F P = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.mem_filter.mp hj).2.ne
        let u : Aˣ := hcomp.hasInvertibleSum.2.unit
        have hu_eq : (u : A) = S P := IsUnit.unit_spec hcomp.hasInvertibleSum.2
        have hSinv_eq : Sinv P = (↑u⁻¹ : A) := by
          dsimp only [Sinv]; rw [← hu_eq, Ring.inverse_unit]
        rw [hSinv_eq, hcomp.mul_inv_sum_mul_of_ne hu_eq hij, norm_zero, mul_zero]
      rw [hF0]
      exact ⟨by norm_num, by norm_num⟩
    · rintro ⟨_, hF_lt⟩
      have : Nontrivial A := P.2.1.nontrivial
      let u : Aˣ := P.2.2.unit
      have hu_eq : (u : A) = S P := IsUnit.unit_spec P.2.2
      have hSinv_eq : Sinv P = (↑u⁻¹ : A) := by
        dsimp only [Sinv]; rw [← hu_eq, Ring.inverse_unit]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast P.2.1.two_le
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hu_pos : 0 < ‖(u : A)‖ := Units.norm_pos u
      have huinv_pos : 0 < ‖(↑u⁻¹ : A)‖ := Units.norm_pos u⁻¹
      have hden_pos : 0 < ((n : ℝ) - 1) * ‖(↑u⁻¹ : A)‖ * ‖(u : A)‖ ^ 2 := by positivity
      have hS_sa : IsSelfAdjoint (u : A) := by
        rw [hu_eq, IsSelfAdjoint, star_sum]
        exact Finset.sum_congr rfl fun k _ ↦ (P.2.1.isStarProjection k).isSelfAdjoint.star_eq
      have hSinv_sa : IsSelfAdjoint (↑u⁻¹ : A) := isSelfAdjoint_inv_of_isSelfAdjoint hS_sa
      refine (isComplete_iff_exists_unit_sum_and_norm_mul_inv_mul_lt P.2.1).mpr ⟨u, hu_eq, ?_⟩
      intro i j hij
      have hterm_lt : ∀ a b : Fin n, a < b →
          ((n : ℝ) - 1) * ‖(u : A)‖ ^ 2 * ‖(↑u⁻¹ : A)‖ *
            ‖(P : Fin n → A) a * (↑u⁻¹ : A) * (P : Fin n → A) b‖ < 1 := fun a b hab ↦ by
        have hnonneg : ∀ k : Fin n,
            0 ≤ ((n : ℝ) - 1) * ‖S P‖ ^ 2 * ‖Sinv P‖ *
              ‖(P : Fin n → A) a * Sinv P * (P : Fin n → A) k‖ := fun _ ↦ by positivity
        have hle_inner : ((n : ℝ) - 1) * ‖S P‖ ^ 2 * ‖Sinv P‖ *
            ‖(P : Fin n → A) a * Sinv P * (P : Fin n → A) b‖ ≤
            ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a < k),
              ((n : ℝ) - 1) * ‖S P‖ ^ 2 * ‖Sinv P‖ *
                ‖(P : Fin n → A) a * Sinv P * (P : Fin n → A) k‖ :=
          Finset.single_le_sum (fun k _ ↦ hnonneg k)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩)
        have hle_outer : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a < k),
            ((n : ℝ) - 1) * ‖S P‖ ^ 2 * ‖Sinv P‖ *
              ‖(P : Fin n → A) a * Sinv P * (P : Fin n → A) k‖ ≤ F P := by
          refine Finset.single_le_sum (f := fun c : Fin n ↦
            ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ c < k),
              ((n : ℝ) - 1) * ‖S P‖ ^ 2 * ‖Sinv P‖ *
                ‖(P : Fin n → A) c * Sinv P * (P : Fin n → A) k‖) (fun c _ ↦
              Finset.sum_nonneg fun k _ ↦ by
                have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast P.2.1.two_le
                have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
                positivity) (Finset.mem_univ a)
        have hle_FP := (hle_inner.trans hle_outer).trans_lt hF_lt
        rwa [← hu_eq, hSinv_eq] at hle_FP
      have hprod_lt : ‖(P : Fin n → A) i * (↑u⁻¹ : A) * (P : Fin n → A) j‖ *
          (((n : ℝ) - 1) * ‖(↑u⁻¹ : A)‖ * ‖(u : A)‖ ^ 2) < 1 := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · calc ‖(P : Fin n → A) i * (↑u⁻¹ : A) * (P : Fin n → A) j‖ *
                (((n : ℝ) - 1) * ‖(↑u⁻¹ : A)‖ * ‖(u : A)‖ ^ 2)
              = ((n : ℝ) - 1) * ‖(u : A)‖ ^ 2 * ‖(↑u⁻¹ : A)‖ *
                  ‖(P : Fin n → A) i * (↑u⁻¹ : A) * (P : Fin n → A) j‖ := by ring
            _ < 1 := hterm_lt i j hlt
        · have hstar : star ((P : Fin n → A) j * (↑u⁻¹ : A) * (P : Fin n → A) i) =
              (P : Fin n → A) i * (↑u⁻¹ : A) * (P : Fin n → A) j := by
            rw [star_mul, star_mul, (P.2.1.isStarProjection i).isSelfAdjoint.star_eq,
              hSinv_sa.star_eq, (P.2.1.isStarProjection j).isSelfAdjoint.star_eq, mul_assoc]
          rw [← hstar, norm_star]
          calc ‖(P : Fin n → A) j * (↑u⁻¹ : A) * (P : Fin n → A) i‖ *
                (((n : ℝ) - 1) * ‖(↑u⁻¹ : A)‖ * ‖(u : A)‖ ^ 2)
              = ((n : ℝ) - 1) * ‖(u : A)‖ ^ 2 * ‖(↑u⁻¹ : A)‖ *
                  ‖(P : Fin n → A) j * (↑u⁻¹ : A) * (P : Fin n → A) i‖ := by ring
            _ < 1 := hterm_lt j i hgt
      have hdiv : ‖(P : Fin n → A) i * (↑u⁻¹ : A) * (P : Fin n → A) j‖ <
          1 / (((n : ℝ) - 1) * ‖(↑u⁻¹ : A)‖ * ‖(u : A)‖ ^ 2) :=
        (lt_div_iff₀ hden_pos).mpr hprod_lt
      rwa [one_div] at hdiv
  have hF_mem_zero : {P : invertibleSumSet n A | (P : Fin n → A) ∈ completeProjectionSet n A} =
      F ⁻¹' {0} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hcomp ↦ ?_, fun hF0 ↦
      (Set.ext_iff.mp hF_mem_Ioo P).mpr (by simp only [Set.mem_preimage, hF0]; norm_num)⟩
    rw [mem_completeProjectionSet_iff] at hcomp
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_filter.mp hj).2.ne
    let u : Aˣ := hcomp.hasInvertibleSum.2.unit
    have hu_eq : (u : A) = S P := IsUnit.unit_spec hcomp.hasInvertibleSum.2
    have hSinv_eq : Sinv P = (↑u⁻¹ : A) := by
      dsimp only [Sinv]; rw [← hu_eq, Ring.inverse_unit]
    rw [hSinv_eq, hcomp.mul_inv_sum_mul_of_ne hu_eq hij, norm_zero, mul_zero]
  exact ⟨hF_mem_zero ▸ isClosed_singleton.preimage hF_cont,
    hF_mem_Ioo ▸ isOpen_Ioo.preimage hF_cont⟩

section DeformationRetract

/-- Each slice $H(P, t) = \big(\omega(A^{-t/2} P_i A^{t/2})\big)_{i=1}^n$ along the deformation
retraction lies in $\mathbf{PC}_n(\mathcal{A})$. -/
lemma isComplete_orthogDeformFun {n : ℕ} {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A]
    (P : completeProjectionSet n A) (t : unitInterval) :
    IsComplete (fun i : Fin n ↦ kaplanskyOrthogonalize
      ((∑ j, (P : Fin n → A) j) ^ (-(t : ℝ) / 2) * (P : Fin n → A) i *
        (∑ j, (P : Fin n → A) j) ^ ((t : ℝ) / 2))) := by
  let S : A := ∑ j, (P : Fin n → A) j
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ (P.2.1.isStarProjection j).nonneg
  have hS_unit : IsUnit S := P.2.hasInvertibleSum.2
  let C_neg : A := S ^ (-(t : ℝ) / 2)
  let C_pos : A := S ^ ((t : ℝ) / 2)
  have hmul1 : C_neg * C_pos = 1 := by
    dsimp only [C_neg, C_pos]
    rw [← CFC.rpow_add hS_unit, show -(t : ℝ) / 2 + (t : ℝ) / 2 = 0 by ring, CFC.rpow_zero S hS_nn]
  have hmul2 : C_pos * C_neg = 1 := by
    dsimp only [C_neg, C_pos]
    rw [← CFC.rpow_add hS_unit, show (t : ℝ) / 2 + -(t : ℝ) / 2 = 0 by ring, CFC.rpow_zero S hS_nn]
  let Q : Fin n → A := fun i ↦ C_neg * (P : Fin n → A) i * C_pos
  have hQ_idem (i : Fin n) : IsIdempotentElem (Q i) := by
    rw [IsIdempotentElem]
    dsimp only [Q]
    calc (C_neg * (P : Fin n → A) i * C_pos) * (C_neg * (P : Fin n → A) i * C_pos)
        = C_neg * ((P : Fin n → A) i * (C_pos * C_neg) * (P : Fin n → A) i) * C_pos := by
            simp only [mul_assoc]
      _ = C_neg * (P : Fin n → A) i * C_pos := by
            rw [hmul2, mul_one, (P.2.1.isStarProjection i).isIdempotentElem.eq]
  have hP_proj (i : Fin n) : IsStarProjection (kaplanskyOrthogonalize (Q i)) :=
    isStarProjection_kaplanskyOrthogonalize (hQ_idem i)
  have hPQ (i : Fin n) : kaplanskyOrthogonalize (Q i) * Q i = Q i :=
    kaplanskyOrthogonalize_mul_self (hQ_idem i)
  have hQP (i : Fin n) : Q i * kaplanskyOrthogonalize (Q i) = kaplanskyOrthogonalize (Q i) :=
    mul_kaplanskyOrthogonalize (hQ_idem i)
  have hnt : IsProjectionTuple (fun i ↦ kaplanskyOrthogonalize (Q i)) := by
    refine ⟨P.2.1.two_le, fun i ↦ ⟨hP_proj i, fun h0 ↦ P.2.1.ne_zero i ?_,
      fun h1 ↦ P.2.1.ne_one i ?_⟩⟩
    · have h0' : kaplanskyOrthogonalize (Q i) = 0 := h0
      have hQ0 : Q i = 0 := by rw [← hPQ i, h0', zero_mul]
      calc (P : Fin n → A) i
          = C_pos * Q i * C_neg := by
              dsimp only [Q]; simp only [mul_assoc, hmul2, mul_one]
              rw [← mul_assoc C_pos, hmul2, one_mul]
        _ = 0 := by rw [hQ0, mul_zero, zero_mul]
    · have h1' : kaplanskyOrthogonalize (Q i) = 1 := h1
      have hQ1 : Q i = 1 := by have := hQP i; rwa [h1', mul_one] at this
      calc (P : Fin n → A) i
          = C_pos * Q i * C_neg := by
              dsimp only [Q]; simp only [mul_assoc, hmul2, mul_one]
              rw [← mul_assoc C_pos, hmul2, one_mul]
        _ = 1 := by rw [hQ1, mul_one, hmul2]
  let ut : Aˣ := ⟨C_neg, C_pos, hmul1, hmul2⟩
  have h_ideal (i : Fin n) : rightIdealSubmodule (kaplanskyOrthogonalize (Q i)) =
      (rightIdealSubmodule ((P : Fin n → A) i)).map (LinearMap.mul ℂ A (ut : A)) := by
    rw [rightIdealSubmodule_eq_of_mul_eq (hPQ i) (hQP i), map_mul_rightIdealSubmodule]
    ext x
    simp only [mem_rightIdealSubmodule_iff]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨C_pos * y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨C_neg * y, ?_⟩⟩
    · simpa only [ut, Q, mul_assoc] using hy
    · calc Q i * (C_neg * y)
          = C_neg * (P : Fin n → A) i * ((C_pos * C_neg) * y) := by
              dsimp only [Q]; simp only [mul_assoc]
        _ = (ut : A) * (P : Fin n → A) i * y := by rw [hmul2, one_mul]
        _ = x := hy
  exact ⟨hnt, isDirectSumDecomposition_of_unit_mul P.2.2 ut h_ideal⟩

/-- The canonical continuous retraction $r \colon \mathbf{PC}_n(\mathcal{A}) \to
\mathbf{PO}_n(\mathcal{A})$ sending $(P_1, \dots, P_n)$ to
$(A^{-1/2} P_1 A^{-1/2}, \dots, A^{-1/2} P_n A^{-1/2})$ where $A = \sum_{i=1}^n P_i$. -/
noncomputable def orthogRetraction (n : ℕ) (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    C(completeProjectionSet n A, orthogonalResolutionSet n A) where
  toFun P := ⟨P.2.completeOrthogProj, P.2.isOrthogonalResolution_completeOrthogProj.1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    have hcont_pow : Continuous fun P : completeProjectionSet n A ↦
        (∑ j : Fin n, (P : Fin n → A) j) ^ (-(1 / 2 : ℝ)) := by
      have hjoint := continuous_sum_rpow_joint (X := completeProjectionSet n A) (Y := unitInterval)
        continuous_subtype_val (fun P j ↦ P.2.1.isStarProjection j)
        (fun P ↦ P.2.hasInvertibleSum.2) (s := fun _ ↦ -(1 / 2 : ℝ)) continuous_const
      exact hjoint.comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ ↦ (0 : unitInterval)))
    have hPi : Continuous fun P : completeProjectionSet n A ↦ (P : Fin n → A) i :=
      (continuous_apply i).comp continuous_subtype_val
    have heq : (fun P : completeProjectionSet n A ↦ P.2.completeOrthogProj i) =
        fun (P : completeProjectionSet n A) ↦
          (∑ j : Fin n, (P : Fin n → A) j) ^ (-(1 / 2 : ℝ)) * (P : Fin n → A) i *
            (∑ j : Fin n, (P : Fin n → A) j) ^ (-(1 / 2 : ℝ)) := by
      funext P; exact P.2.completeOrthogProj_def i
    rw [heq]
    exact (hcont_pow.mul hPi).mul hcont_pow

/-- Definitional unfolding of `orthogRetraction`. -/
theorem orthogRetraction_def (n : ℕ) (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (P : completeProjectionSet n A) :
    (orthogRetraction n A P : Fin n → A) = P.2.completeOrthogProj := rfl

/-- Coordinate evaluation formula for `orthogRetraction`. -/
@[simp, grind =]
theorem orthogRetraction_apply {n : ℕ} {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (P : completeProjectionSet n A) (i : Fin n) :
    (orthogRetraction n A P : Fin n → A) i = P.2.completeOrthogProj i := rfl

/-- `orthogRetraction` fixes every orthogonal resolution in $\mathbf{PO}_n(\mathcal{A})$. -/
theorem orthogRetraction_eq_self {n : ℕ} {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {P : completeProjectionSet n A}
    (hP : (P : Fin n → A) ∈ orthogonalResolutionSet n A) :
    (orthogRetraction n A P : Fin n → A) = (P : Fin n → A) := by
  ext i
  rw [orthogRetraction_apply, P.2.completeOrthogProj_def, hP.2.1, CFC.one_rpow, one_mul, mul_one]

/-- The strong deformation retraction homotopy $H \colon \mathbf{PC}_n(\mathcal{A}) \times [0, 1]
\to \mathbf{PC}_n(\mathcal{A})$ defined by
$H_i(P, t) = \omega(A^{-t/2} P_i A^{t/2}) =
A^{-t/2} P_i A^{t/2}(A^{-t/2} P_i A^{t/2} + A^{t/2} P_i A^{-t/2} - 1)^{-1}$. -/
noncomputable def orthogDeformHomotopy (n : ℕ) (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    C(completeProjectionSet n A × unitInterval, completeProjectionSet n A) where
  toFun p := ⟨fun i ↦ kaplanskyOrthogonalize
    ((∑ j, (p.1 : Fin n → A) j) ^ (-(p.2 : ℝ) / 2) * (p.1 : Fin n → A) i *
      (∑ j, (p.1 : Fin n → A) j) ^ ((p.2 : ℝ) / 2)), isComplete_orthogDeformFun p.1 p.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    have hneg_cont : Continuous fun p : completeProjectionSet n A × unitInterval ↦
        (∑ j : Fin n, (p.1 : Fin n → A) j) ^ (-(p.2 : ℝ) / 2) :=
      continuous_sum_rpow_joint continuous_subtype_val (fun P j ↦ P.2.1.isStarProjection j)
        (fun P ↦ P.2.hasInvertibleSum.2) (continuous_subtype_val.neg.div_const 2)
    have hpos_cont : Continuous fun p : completeProjectionSet n A × unitInterval ↦
        (∑ j : Fin n, (p.1 : Fin n → A) j) ^ ((p.2 : ℝ) / 2) :=
      continuous_sum_rpow_joint continuous_subtype_val (fun P j ↦ P.2.1.isStarProjection j)
        (fun P ↦ P.2.hasInvertibleSum.2) (continuous_subtype_val.div_const 2)
    have hPi_cont : Continuous fun p : completeProjectionSet n A × unitInterval ↦
        (p.1 : Fin n → A) i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    exact continuous_kaplanskyOrthogonalize_comp_top ((hneg_cont.mul hPi_cont).mul hpos_cont)

/-- Definitional unfolding of `orthogDeformHomotopy`. -/
theorem orthogDeformHomotopy_def (n : ℕ) (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (P : completeProjectionSet n A) (t : unitInterval)
    (i : Fin n) :
    (orthogDeformHomotopy n A (P, t) : Fin n → A) i =
      kaplanskyOrthogonalize
        ((∑ j, (P : Fin n → A) j) ^ (-(t : ℝ) / 2) * (P : Fin n → A) i *
          (∑ j, (P : Fin n → A) j) ^ ((t : ℝ) / 2)) := rfl

/-- At $t = 0$, `orthogDeformHomotopy` equals the identity on $\mathbf{PC}_n(\mathcal{A})$. -/
@[simp, grind =]
theorem orthogDeformHomotopy_zero {n : ℕ} {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (P : completeProjectionSet n A) :
    orthogDeformHomotopy n A (P, 0) = P := by
  ext i
  have hS_nn : 0 ≤ ∑ j, (P : Fin n → A) j :=
    Finset.sum_nonneg fun j _ ↦ (P.2.1.isStarProjection j).nonneg
  rw [orthogDeformHomotopy_def]
  simp only [Set.Icc.coe_zero, neg_zero, zero_div, CFC.rpow_zero _ hS_nn, one_mul, mul_one]
  exact kaplanskyOrthogonalize_eq_self (P.2.1.isStarProjection i)

/-- At $t = 1$, `orthogDeformHomotopy` equals `orthogRetraction`. -/
@[simp, grind =]
theorem orthogDeformHomotopy_one {n : ℕ} {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (P : completeProjectionSet n A) :
    (orthogDeformHomotopy n A (P, 1) : Fin n → A) = (orthogRetraction n A P : Fin n → A) := by
  ext i
  let S : A := ∑ j, (P : Fin n → A) j
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ (P.2.1.isStarProjection j).nonneg
  have hS_unit : IsUnit S := P.2.hasInvertibleSum.2
  let C : A := S ^ (-(1 / 2 : ℝ))
  let S_half : A := S ^ (1 / 2 : ℝ)
  have hShalf_C : S_half * C = 1 := by
    dsimp only [C, S_half]; rw [← CFC.rpow_add hS_unit, add_neg_cancel, CFC.rpow_zero S hS_nn]
  have hC_sq : C * C = (↑P.2.sumUnit⁻¹ : A) := by
    have hS_eq : S = (P.2.sumUnit : A) := P.2.coe_sumUnit.symm
    dsimp only [C]
    rw [← CFC.rpow_add hS_unit, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, hS_eq]
    exact CFC.rpow_neg_one_eq_inv P.2.sumUnit (hS_eq ▸ hS_nn)
  let Q₁ : A := C * (P : Fin n → A) i * S_half
  let R : A := (orthogRetraction n A P : Fin n → A) i
  have hR_eq : R = C * (P : Fin n → A) i * C := by
    dsimp only [R]; rw [orthogRetraction_apply, P.2.completeOrthogProj_def]
  have hQR : Q₁ * R = R := by
    rw [hR_eq]; dsimp only [Q₁]; simp only [mul_assoc]
    rw [← mul_assoc S_half, hShalf_C, one_mul, ← mul_assoc ((P : Fin n → A) i),
      (P.2.1.isStarProjection i).isIdempotentElem.eq]
  have hRQ : R * Q₁ = Q₁ := by
    rw [hR_eq]; dsimp only [Q₁]
    calc (C * (P : Fin n → A) i * C) * (C * (P : Fin n → A) i * S_half)
        = C * ((P : Fin n → A) i * (C * C) * (P : Fin n → A) i) * S_half := by
            simp only [mul_assoc]
      _ = Q₁ := by rw [hC_sq, P.2.mul_inv_sum_mul_self P.2.coe_sumUnit i]
  rw [orthogDeformHomotopy_def,
    show (∑ j, (P : Fin n → A) j) ^ (-((1 : unitInterval) : ℝ) / 2) * (P : Fin n → A) i *
      (∑ j, (P : Fin n → A) j) ^ (((1 : unitInterval) : ℝ) / 2) = Q₁ by
        simp only [Set.Icc.coe_one, neg_div]; rfl]
  exact (eq_kaplanskyOrthogonalize_of_mul_eq
    (P.2.isOrthogonalResolution_completeOrthogProj.1.1.isStarProjection i) hQR hRQ).symm

/-- `orthogDeformHomotopy` fixes every orthogonal resolution in $\mathbf{PO}_n(\mathcal{A})$ for
all $t \in [0, 1]$. -/
theorem orthogDeformHomotopy_of_mem_orthogonalResolutionSet {n : ℕ} {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {P : completeProjectionSet n A}
    (hP : (P : Fin n → A) ∈ orthogonalResolutionSet n A) (t : unitInterval) :
    orthogDeformHomotopy n A (P, t) = P := by
  ext i
  rw [orthogDeformHomotopy_def, hP.2.1, CFC.one_rpow, CFC.one_rpow, one_mul, mul_one]
  exact kaplanskyOrthogonalize_eq_self (P.2.1.isStarProjection i)

/-- **Proposition 4.5(3)**: $\mathbf{PO}_n(\mathcal{A})$ is a strong
deformation retract of $\mathbf{PC}_n(\mathcal{A})$. -/
theorem exists_strongDeformationRetraction_completeProjectionSet_orthogonalResolutionSet
    (n : ℕ) (A : Type*) [CStarAlgebra A] :
    ∃ (r : C(completeProjectionSet n A, orthogonalResolutionSet n A))
      (H : C(completeProjectionSet n A × unitInterval, completeProjectionSet n A)),
      (∀ P : completeProjectionSet n A,
        (P : Fin n → A) ∈ orthogonalResolutionSet n A → (r P : Fin n → A) = (P : Fin n → A)) ∧
      (∀ P : completeProjectionSet n A, H (P, 0) = P) ∧
      (∀ P : completeProjectionSet n A, (H (P, 1) : Fin n → A) = (r P : Fin n → A)) ∧
      (∀ P : completeProjectionSet n A,
        (P : Fin n → A) ∈ orthogonalResolutionSet n A → ∀ t : unitInterval, H (P, t) = P) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact ⟨orthogRetraction n A, orthogDeformHomotopy n A,
    fun _ hP ↦ orthogRetraction_eq_self hP, fun P ↦ orthogDeformHomotopy_zero P,
    fun P ↦ orthogDeformHomotopy_one P,
    fun _ hP t ↦ orthogDeformHomotopy_of_mem_orthogonalResolutionSet hP t⟩

end DeformationRetract

section LocalPathConnected

/-- **Proposition 4.5(4a)**: $\mathbf{PC}_n(\mathcal{A})$ is locally
path-connected. -/
instance instLocallyPathConnectedSpaceCompleteProjectionSet (n : ℕ) (A : Type*)
    [CStarAlgebra A] : LocallyPathConnectedSpace (completeProjectionSet n A) := by
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro P U hU hPU
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.isOpen_iff.mp hU P hPU
  let δ₂ : ℝ := (4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) * ‖(↑P.2.sumUnit⁻¹ : A)‖ ^ 2 *
    ((n : ℝ) * ‖(↑P.2.sumUnit⁻¹ : A)‖ + 1))⁻¹
  have : Nontrivial A := P.2.1.nontrivial
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast P.2.1.two_le
  have hinv_pos : 0 < ‖(↑P.2.sumUnit⁻¹ : A)‖ := Units.norm_pos P.2.sumUnit⁻¹
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hδ₂_pos : 0 < δ₂ := by dsimp only [δ₂]; positivity
  let δ : ℝ := min (min δ₁ δ₂) 1
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_le_δ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_δ₂ : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  let δ' : ℝ := δ / 3
  have hδ'_pos : 0 < δ' := by positivity
  refine Filter.mem_of_superset (Metric.ball_mem_nhds P hδ'_pos) fun R hR ↦ ?_
  have hPR : ∀ i : Fin n, ‖(P : Fin n → A) i - (R : Fin n → A) i‖ < δ' := fun i ↦ by
    have hdist : dist ((P : Fin n → A) i) ((R : Fin n → A) i) ≤ dist P R := by
      have hi : dist ((P : Fin n → A) i) ((R : Fin n → A) i) ≤
          dist (P : Fin n → A) (R : Fin n → A) :=
        dist_le_pi_dist (P : Fin n → A) (R : Fin n → A) i
      simpa only [Subtype.dist_eq] using hi
    rw [dist_eq_norm] at hdist
    exact hdist.trans_lt (dist_comm P R ▸ Metric.mem_ball.mp hR)
  let a : Fin n → unitInterval → A := fun i t ↦
    ((1 - (t : ℝ) : ℝ) : ℂ) • (P : Fin n → A) i + ((t : ℝ) : ℂ) • (R : Fin n → A) i
  have ha_sa (i : Fin n) (t : unitInterval) : IsSelfAdjoint (a i t) := by
    dsimp only [a]
    rw [IsSelfAdjoint, star_add, star_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, (P.2.1.isStarProjection i).isSelfAdjoint.star_eq,
      (R.2.1.isStarProjection i).isSelfAdjoint.star_eq]
  have ha_sq_sub (i : Fin n) (t : unitInterval) :
      a i t ^ 2 - a i t = -(((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) •
        ((P : Fin n → A) i - (R : Fin n → A) i) ^ 2 := by
    let p : A := (P : Fin n → A) i
    let r : A := (R : Fin n → A) i
    have hp2 : p * p = p := (P.2.1.isStarProjection i).isIdempotentElem.eq
    have hr2 : r * r = r := (R.2.1.isStarProjection i).isIdempotentElem.eq
    let c₁ : ℂ := ((1 - (t : ℝ) : ℝ) : ℂ)
    let c₂ : ℂ := ((t : ℝ) : ℂ)
    have hc1m1 : c₁ - 1 = -c₂ := by dsimp only [c₁, c₂]; push_cast; ring
    have hc2m1 : c₂ - 1 = -c₁ := by dsimp only [c₁, c₂]; push_cast; ring
    have hcr : ((((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ)) = c₂ * c₁ := by
      dsimp only [c₁, c₂]; push_cast; ring
    dsimp only [a]
    rw [hcr]
    change (c₁ • p + c₂ • r) ^ 2 - (c₁ • p + c₂ • r) = -(c₂ * c₁) • (p - r) ^ 2
    rw [sq, sq]
    calc (c₁ • p + c₂ • r) * (c₁ • p + c₂ • r) - (c₁ • p + c₂ • r)
        = (c₁ * c₁ - c₁) • p + (c₂ * c₂ - c₂) • r + (c₁ * c₂) • (p * r + r * p) := by
            simp only [add_mul, mul_add, smul_mul_smul_comm, hp2, hr2, smul_add]; module
      _ = -(c₂ * c₁) • (p + r - p * r - r * p) := by
            rw [show c₁ * c₁ - c₁ = -(c₂ * c₁) by linear_combination c₁ * hc1m1,
              show c₂ * c₂ - c₂ = -(c₂ * c₁) by linear_combination c₂ * hc2m1,
              show c₁ * c₂ = -(-(c₂ * c₁)) by ring]
            simp only [neg_smul, smul_sub, smul_add]; abel
      _ = -(c₂ * c₁) • ((p - r) * (p - r)) := by congr 1; noncomm_ring [hp2, hr2]
  have ha_near (i : Fin n) (t : unitInterval) : ‖a i t ^ 2 - a i t‖ < 1 / 4 * δ' ^ 2 := by
    rw [ha_sq_sub, neg_smul, norm_neg, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2))]
    have ht14 : (t : ℝ) * (1 - (t : ℝ)) ≤ 1 / 4 := by nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]
    have hsq_lt : ‖((P : Fin n → A) i - (R : Fin n → A) i) ^ 2‖ < δ' ^ 2 :=
      (norm_pow_le _ 2).trans_lt (sq_lt_sq'
        (by linarith [norm_nonneg ((P : Fin n → A) i - (R : Fin n → A) i)]) (hPR i))
    calc (t : ℝ) * (1 - (t : ℝ)) * ‖((P : Fin n → A) i - (R : Fin n → A) i) ^ 2‖
        ≤ (1 / 4) * ‖((P : Fin n → A) i - (R : Fin n → A) i) ^ 2‖ :=
            mul_le_mul_of_nonneg_right ht14 (norm_nonneg _)
      _ < (1 / 4) * δ' ^ 2 := mul_lt_mul_of_pos_left hsq_lt (by norm_num)
  have ha_near_quarter (i : Fin n) (t : unitInterval) : ‖a i t ^ 2 - a i t‖ < 1 / 36 := by
    have hle : δ' ≤ 1 / 3 := by dsimp only [δ']; linarith
    have hsq : δ' ^ 2 ≤ 1 / 9 := by nlinarith
    linarith [ha_near i t]
  have ha_spec (i : Fin n) (t : unitInterval) :
      spectrum ℝ (a i t) ⊆ Set.Icc (-1 : ℝ) (1 / 4) ∪ Set.Icc (3 / 4) 1 := by
    intro x hx
    have hnorm_a : ‖a i t‖ ≤ 1 := by
      dsimp only [a]
      calc ‖((1 - (t : ℝ) : ℝ) : ℂ) • (P : Fin n → A) i + ((t : ℝ) : ℂ) • (R : Fin n → A) i‖
          ≤ (1 - (t : ℝ)) * ‖(P : Fin n → A) i‖ + (t : ℝ) * ‖(R : Fin n → A) i‖ := by
              refine (norm_add_le _ _).trans_eq ?_
              rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), Real.norm_of_nonneg t.2.1]
        _ ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := by
              gcongr
              · exact sub_nonneg.mpr t.2.2
              · exact norm_le_one_of_isStarProjection_top (P.2.1.isStarProjection i)
              · exact t.2.1
              · exact norm_le_one_of_isStarProjection_top (R.2.1.isStarProjection i)
        _ = 1 := by ring
    have hx_abs : |x| ≤ 1 :=
      (Real.norm_eq_abs x ▸ spectrum.norm_le_norm_of_mem hx).trans hnorm_a
    have hsq_gap : |x ^ 2 - x| < 1 / 36 := by
      have hpoly : a i t ^ 2 - a i t = cfc (fun r : ℝ ↦ r ^ 2 - r) (a i t) := by
        rw [cfc_sub (fun r : ℝ ↦ r ^ 2) (fun r : ℝ ↦ r) (a i t)
            (continuousOn_id.pow 2) continuousOn_id,
          cfc_pow_id (R := ℝ) (a i t) 2 (ha_sa i t), cfc_id' ℝ (a i t) (ha_sa i t)]
      have hle := norm_apply_le_norm_cfc (fun r : ℝ ↦ r ^ 2 - r) (a i t) hx
        ((continuousOn_id.pow 2).sub continuousOn_id) (ha_sa i t)
      rw [← hpoly, Real.norm_eq_abs] at hle
      exact hle.trans_lt (ha_near_quarter i t)
    have hhalf : (1 / 4 : ℝ) < |x - 1 / 2| := by
      have hgt : (1 / 16 : ℝ) < (x - 1 / 2) ^ 2 := by linarith [(abs_lt.mp hsq_gap).1]
      rw [← sq_abs] at hgt; nlinarith [abs_nonneg (x - 1 / 2)]
    rcases lt_or_ge x (1 / 2) with hlt | hge
    · left; rw [abs_of_neg (by linarith)] at hhalf; exact ⟨(abs_le.mp hx_abs).1, by linarith⟩
    · right; rw [abs_of_nonneg (by linarith)] at hhalf; exact ⟨by linarith, (abs_le.mp hx_abs).2⟩
  let f : unitInterval → Fin n → A := fun t i ↦ nearProjection (a i t)
  have hf_cont : Continuous f := by
    refine continuous_pi fun i ↦ ?_
    have hs_comp : IsCompact (Set.Icc (-1 : ℝ) (1 / 4) ∪ Set.Icc (3 / 4) 1) :=
      isCompact_Icc.union isCompact_Icc
    have ha_cont : Continuous (a i) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul
        continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)
    have hind_cont : ContinuousOn ((Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ))
        (Set.Icc (-1 : ℝ) (1 / 4) ∪ Set.Icc (3 / 4) 1) := by
      classical
      rw [← Set.piecewise_eq_indicator]
      refine ContinuousOn.piecewise (fun x hx ↦ ?_) continuousOn_const continuousOn_const
      have hx_half : x = 1 / 2 := Set.mem_singleton_iff.mp (frontier_Ioi (a := (1 / 2 : ℝ)) ▸ hx.2)
      rcases hx.1 with ⟨_, hx2⟩ | ⟨hx1, _⟩ <;> linarith
    exact Continuous.cfc' hs_comp _ ha_cont (ha_spec i) hind_cont (fun t ↦ ha_sa i t)
  have hf_dist (t : unitInterval) (i : Fin n) : ‖(P : Fin n → A) i - f t i‖ < δ := by
    have hPa : ‖(P : Fin n → A) i - a i t‖ < δ' := by
      have heq : (P : Fin n → A) i - a i t =
          ((t : ℝ) : ℂ) • ((P : Fin n → A) i - (R : Fin n → A) i) := by
        dsimp only [a]; rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
        abel
      rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt (hPR i)
    have haf : ‖f t i - a i t‖ ≤ 1 / 2 * δ' ^ 2 := by
      have h1 := norm_nearProjection_sub_le (ha_sa i t) (by linarith [ha_near_quarter i t])
      linarith [ha_near i t]
    have htri : ‖(P : Fin n → A) i - f t i‖ ≤ ‖(P : Fin n → A) i - a i t‖ + ‖f t i - a i t‖ := by
      simpa only [sub_sub_sub_cancel_right] using
        norm_sub_le ((P : Fin n → A) i - a i t) (f t i - a i t)
    have hδ'2 : 1 / 2 * δ' ^ 2 ≤ δ' := by
      have hle : δ' ≤ 1 / 3 := by dsimp only [δ']; linarith
      nlinarith
    have h3 : 2 * δ' < δ := by dsimp only [δ']; linarith
    linarith
  let γ : Path P R :=
    { toFun := fun t ↦ ⟨f t, IsComplete.isComplete_of_norm_sub_lt P.2
        ⟨P.2.1.two_le, fun i ↦ isNontrivialProjection_of_norm_sub_lt_one_top
          (P.2.1.isNontrivialProjection i) (isStarProjection_nearProjection (a i t))
          ((hf_dist t i).trans_le hδ_le1)⟩
        fun i ↦ (hf_dist t i).trans_le hδ_le_δ₂⟩
      continuous_toFun := hf_cont.subtype_mk _
      source' := Subtype.ext <| funext fun i ↦ by
        dsimp only [f, a]; simp only [Set.Icc.coe_zero, sub_zero, Complex.ofReal_one, one_smul,
          Complex.ofReal_zero, zero_smul, add_zero]
        exact nearProjection_eq_self_of_isStarProjection (P.2.1.isStarProjection i)
      target' := Subtype.ext <| funext fun i ↦ by
        dsimp only [f, a]; simp only [Set.Icc.coe_one, sub_self, Complex.ofReal_zero, zero_smul,
          Complex.ofReal_one, one_smul, zero_add]
        exact nearProjection_eq_self_of_isStarProjection (R.2.1.isStarProjection i) }
  refine ⟨γ, fun t ↦ hδ₁_ball ?_⟩
  rw [Metric.mem_ball, dist_comm, Subtype.dist_eq, dist_pi_lt_iff hδ₁_pos]
  intro i; rw [dist_eq_norm]; exact (hf_dist t i).trans_le hδ_le_δ₁

/-- **Proposition 4.5(4b)**: $\mathbf{PC}_n(\mathcal{A})$ is locally
connected. -/
theorem locallyConnectedSpace_completeProjectionSet (n : ℕ) (A : Type*) [CStarAlgebra A] :
    LocallyConnectedSpace (completeProjectionSet n A) :=
  inferInstance

/-- **Proposition 4.5(4c)**: every connected component of
$\mathbf{PC}_n(\mathcal{A})$ coincides with its path component. -/
theorem connectedComponent_eq_pathComponent_completeProjectionSet {n : ℕ} {A : Type*}
    [CStarAlgebra A] (P : completeProjectionSet n A) :
    connectedComponent P = pathComponent P :=
  (pathComponent_eq_connectedComponent P).symm

/-- **Proposition 4.5(4d)**: every connected component of
$\mathbf{PC}_n(\mathcal{A})$ is path-connected. -/
theorem isPathConnected_connectedComponent_completeProjectionSet {n : ℕ} {A : Type*}
    [CStarAlgebra A] (P : completeProjectionSet n A) :
    IsPathConnected (connectedComponent P) := by
  rw [connectedComponent_eq_pathComponent_completeProjectionSet]
  exact isPathConnected_pathComponent

end LocalPathConnected

section ConnectedComponentCharacterization

/-- Equivalence between lying in the same connected component of $\mathbf{PC}_n(\mathcal{A})$
and being homotopically equivalent (`IsTupleHomotopic`). -/
theorem connectedComponent_eq_iff_isTupleHomotopic {n : ℕ} {A : Type*} [CStarAlgebra A]
    (P P' : completeProjectionSet n A) :
    connectedComponent P = connectedComponent P' ↔ IsTupleHomotopic (P : Fin n → A) P' := by
  rw [connectedComponent_eq_iff_joined, isTupleHomotopic_iff_joined]
  exact ⟨fun h ↦ ⟨P.2, P'.2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- **Proposition 4.5(5)** (`\label{prop5a}`, forward conjugation convention):
two completeSpace projection tuples $P, P' \in \mathbf{PC}_n(\mathcal{A})$ lie in the same connected
component of $\mathbf{PC}_n(\mathcal{A})$ if and only if there exists
$D \in \mathrm{GL}_0(\mathcal{A})$ (`D ∈ connectedComponent (1 : Aˣ)`) such that
$P'_i = D^* P_i D$ for all $i$. -/
theorem connectedComponent_eq_iff_exists_mem_connectedComponent_one {n : ℕ} {A : Type*}
    [CStarAlgebra A] (P P' : completeProjectionSet n A) :
    connectedComponent P = connectedComponent P' ↔
      ∃ D ∈ connectedComponent (1 : Aˣ),
        ∀ i : Fin n, (P' : Fin n → A) i = star (D : A) * (P : Fin n → A) i * (D : A) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  constructor
  · intro hconn
    obtain ⟨F, hF0, hF1⟩ := (connectedComponent_eq_iff_isTupleHomotopic P P').mp hconn
    have hex : ∀ i : Fin n, ∃ U : C(unitInterval, unitary A), U 0 = 1 ∧ ∀ t : unitInterval,
        (U t : A) * (P : Fin n → A) i * star (U t : A) = (F t : Fin n → A) i := fun i ↦ by
      let fi : C(unitInterval, A) := ⟨fun t ↦ (F t : Fin n → A) i,
        (continuous_apply i).comp (continuous_subtype_val.comp F.continuous)⟩
      obtain ⟨U, hU0, hU⟩ := exists_continuous_unitary_path_of_projection_path fi
        (fun t ↦ (F t).2.1.isStarProjection i)
      refine ⟨U, hU0, fun t ↦ ?_⟩
      have hfi0 : fi 0 = (P : Fin n → A) i := by change (F 0 : Fin n → A) i = _; rw [hF0]
      have hfit : fi t = (F t : Fin n → A) i := rfl
      have ht' := hU t
      rwa [hfi0, hfit] at ht'
    choose U hU0 hU_conj using hex
    let X : unitInterval → A := fun t ↦
      ∑ i : Fin n, (P : Fin n → A) i * star (U i t : A) * (F t : Fin n → A) i
    let D_val : unitInterval → A := fun t ↦ (↑P.2.sumUnit⁻¹ : A) * X t
    have hprop : ∀ t : unitInterval, IsUnit (D_val t) ∧
        ∀ i : Fin n, (F t : Fin n → A) i = star (D_val t) * (P : Fin n → A) i * D_val t :=
      fun t ↦ isUnit_and_conj_of_unitary_conj (P := P) (Q := F t) (fun i ↦ U i t)
        (fun i ↦ hU_conj i t)
    have hX_cont : Continuous X := by
      refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
      have hUi_cont : Continuous fun t : unitInterval ↦ (U i t : A) :=
        continuous_subtype_val.comp (U i).continuous
      have hFi_cont : Continuous fun t : unitInterval ↦ (F t : Fin n → A) i :=
        (continuous_apply i).comp (continuous_subtype_val.comp F.continuous)
      exact (continuous_const.mul hUi_cont.star).mul hFi_cont
    let D_path : unitInterval → Aˣ := fun t ↦ (hprop t).1.unit
    have hD_path_cont : Continuous D_path := by
      rw [Units.isOpenEmbedding_val.toIsEmbedding.continuous_iff]
      change Continuous fun t : unitInterval ↦ (D_path t : A)
      rw [show (fun t : unitInterval ↦ (D_path t : A)) = D_val from
        funext fun t ↦ IsUnit.unit_spec (hprop t).1]
      exact continuous_const.mul hX_cont
    have hD_path_0 : D_path 0 = 1 := by
      apply Units.ext; rw [IsUnit.unit_spec]; dsimp only [D_val, X]
      have hX0 : (∑ i : Fin n, (P : Fin n → A) i * star (U i 0 : A) * (F 0 : Fin n → A) i) =
          (P.2.sumUnit : A) := by
        rw [P.2.coe_sumUnit]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hUi0 : (U i 0 : A) = 1 := by rw [hU0 i]; rfl
        rw [hUi0, star_one, mul_one, hF0, (P.2.1.isStarProjection i).isIdempotentElem.eq]
      rw [hX0, P.2.sumUnit.inv_mul, Units.val_one]
    refine ⟨D_path 1, pathComponent_subset_component (1 : Aˣ)
        ⟨{ toFun := D_path, continuous_toFun := hD_path_cont,
           source' := hD_path_0, target' := rfl }⟩, fun i ↦ ?_⟩
    have h1 := (hprop 1).2 i
    rwa [hF1, ← IsUnit.unit_spec (hprop 1).1] at h1
  · rintro ⟨D, hD_conn, hP'eq⟩
    obtain ⟨γ⟩ := joined_one_units_of_mem_connectedComponent hD_conn
    let E_path : unitInterval → A := fun t ↦ (γ t : A) * star (γ t : A)
    have hE_cont : Continuous E_path :=
      (Units.isOpenEmbedding_val.continuous.comp γ.continuous).mul
        (Units.isOpenEmbedding_val.continuous.comp γ.continuous).star
    have hE_nn (t : unitInterval) : 0 ≤ E_path t := mul_star_self_nonneg (γ t : A)
    have hE_unit (t : unitInterval) : IsUnit (E_path t) := (γ t).isUnit.mul (γ t).isUnit.star
    have hE_neg_cont : Continuous fun t : unitInterval ↦ E_path t ^ (-(1 / 2 : ℝ)) :=
      continuous_rpow_neg_half_on_unitInterval hE_cont hE_nn hE_unit
    let U_val : unitInterval → A := fun t ↦ E_path t ^ (-(1 / 2 : ℝ)) * (γ t : A)
    have hU_mem (t : unitInterval) : U_val t ∈ unitary A := by
      let hEt : A := E_path t ^ (-(1 / 2 : ℝ))
      let sEt : A := CFC.sqrt (E_path t)
      obtain ⟨hsE_hE, hhE_sE⟩ := sqrt_mul_rpow_neg_half (hE_nn t) (hE_unit t)
      have hsE_sq : sEt * sEt = E_path t := CFC.sqrt_mul_sqrt_self (E_path t) (hE_nn t)
      have hhE_sa : IsSelfAdjoint hEt := CFC.rpow_nonneg.isSelfAdjoint
      have hmul_star : U_val t * star (U_val t) = 1 := by
        dsimp only [U_val]; change (hEt * (γ t : A)) * star (hEt * (γ t : A)) = 1
        rw [star_mul, hhE_sa.star_eq]
        calc (hEt * (γ t : A)) * (star (γ t : A) * hEt)
            = hEt * E_path t * hEt := by dsimp only [E_path]; simp only [mul_assoc]
          _ = (hEt * sEt) * (sEt * hEt) := by rw [← hsE_sq]; simp only [mul_assoc]
          _ = 1 := by rw [hhE_sE, hsE_hE, mul_one]
      have hU_unit : IsUnit (U_val t) :=
        ((hE_unit t).cfcRpow (-(1 / 2 : ℝ)) (hE_nn t)).mul (γ t).isUnit
      have hstar_mul : star (U_val t) * U_val t = 1 := by
        obtain ⟨uU, huU⟩ := hU_unit
        have hinv : star (U_val t) = (↑uU⁻¹ : A) := calc
          star (U_val t) = ((↑uU⁻¹ : A) * (uU : A)) * star (U_val t) := by rw [uU.inv_mul, one_mul]
          _ = (↑uU⁻¹ : A) * (U_val t * star (U_val t)) := by rw [huU, mul_assoc]
          _ = (↑uU⁻¹ : A) := by rw [hmul_star, mul_one]
        rw [hinv, ← huU, uU.inv_mul]
      exact Unitary.mem_iff.mpr ⟨hstar_mul, hmul_star⟩
    let U_path : unitInterval → unitary A := fun t ↦ ⟨U_val t, hU_mem t⟩
    have hU_cont : Continuous U_path :=
      Continuous.subtype_mk (hE_neg_cont.mul
        (Units.isOpenEmbedding_val.continuous.comp γ.continuous)) _
    have hU0 : U_path 0 = 1 := by
      apply Subtype.ext; change E_path 0 ^ (-(1 / 2 : ℝ)) * (γ 0 : A) = 1
      have hE0 : E_path 0 = 1 := by
        dsimp only [E_path]; rw [γ.source, Units.val_one, star_one, mul_one]
      rw [hE0, CFC.one_rpow, γ.source, Units.val_one, mul_one]
    let u_path : unitInterval → unitary A := fun t ↦ star (U_path t)
    let u : unitary A := u_path 1
    let S : Fin n → A := fun i ↦ (u : A) * (P : Fin n → A) i * star (u : A)
    have hS_comp : IsComplete S := P.2.unitary_conj u
    have hPS_hom : IsTupleHomotopic (P : Fin n → A) S := by
      have hu_cont_val : Continuous fun t : unitInterval ↦ (u_path t : A) :=
        (continuous_subtype_val.comp hU_cont).star
      refine ⟨⟨fun t ↦ ⟨fun i ↦ (u_path t : A) * (P : Fin n → A) i * star (u_path t : A),
        P.2.unitary_conj (u_path t)⟩, Continuous.subtype_mk
          (continuous_pi fun i ↦ (hu_cont_val.mul continuous_const).mul hu_cont_val.star) _⟩,
        ?_, ?_⟩
      · ext i; change (u_path 0 : A) * (P : Fin n → A) i * star (u_path 0 : A) = (P : Fin n → A) i
        have hu0 : u_path 0 = 1 := by dsimp only [u_path]; rw [hU0, star_one]
        rw [hu0, OneMemClass.coe_one, star_one, one_mul, mul_one]
      · ext i; rfl
    let E : A := (D : A) * star (D : A)
    have hE_eq : E = E_path 1 := by dsimp only [E, E_path]; rw [γ.target]
    have hE_nn' : 0 ≤ E := mul_star_self_nonneg (D : A)
    have hE_unit' : IsUnit E := D.isUnit.mul D.isUnit.star
    let sE : A := CFC.sqrt E
    let hE : A := E ^ (-(1 / 2 : ℝ))
    obtain ⟨hsE_hE, hhE_sE⟩ := sqrt_mul_rpow_neg_half hE_nn' hE_unit'
    have hsE_sq : sE * sE = E := CFC.sqrt_mul_sqrt_self E hE_nn'
    have hC_nn : 0 ≤ (u : A) * sE * star (u : A) :=
      star_right_conjugate_nonneg (CFC.sqrt_nonneg E) (u : A)
    have hC_unit : IsUnit ((u : A) * sE * star (u : A)) :=
      ((isUnit_iff_exists.mpr ⟨star (u : A), u.2.2, u.2.1⟩).mul
        (isUnit_iff_exists.mpr ⟨hE, hsE_hE, hhE_sE⟩)).mul
        (isUnit_iff_exists.mpr ⟨star (u : A), u.2.2, u.2.1⟩).star
    let C : A := (u : A) * sE * star (u : A)
    have hPDD (i : Fin n) : (P : Fin n → A) i * E * (P : Fin n → A) i = (P : Fin n → A) i := by
      have hconj : star (D : A) * ((P : Fin n → A) i * E * (P : Fin n → A) i) * (D : A) =
          star (D : A) * (P : Fin n → A) i * (D : A) := by
        have hidem : (star (D : A) * (P : Fin n → A) i * (D : A)) *
            (star (D : A) * (P : Fin n → A) i * (D : A)) =
            star (D : A) * (P : Fin n → A) i * (D : A) := by
          rw [← hP'eq i, (P'.2.1.isStarProjection i).isIdempotentElem.eq]
        dsimp only [E]; simpa only [mul_assoc] using hidem
      have hLs : star (↑D⁻¹ : A) * star (D : A) = 1 := by rw [← star_mul, D.mul_inv, star_one]
      have h1 := congrArg (fun z : A ↦ star (↑D⁻¹ : A) * z * (↑D⁻¹ : A)) hconj
      calc (P : Fin n → A) i * E * (P : Fin n → A) i
          = star (↑D⁻¹ : A) * (star (D : A) * ((P : Fin n → A) i * E * (P : Fin n → A) i) *
              (D : A)) * (↑D⁻¹ : A) := by
              simp only [mul_assoc]
              rw [← mul_assoc (star (↑D⁻¹ : A)), hLs, one_mul, D.mul_inv, mul_one]
        _ = star (↑D⁻¹ : A) * (star (D : A) * (P : Fin n → A) i * (D : A)) * (↑D⁻¹ : A) := h1
        _ = (P : Fin n → A) i := by
              simp only [mul_assoc]
              rw [← mul_assoc (star (↑D⁻¹ : A)), hLs, one_mul, D.mul_inv, mul_one]
    have hSCS (i : Fin n) : S i * C ^ 2 * S i = S i := by
      have hC_sq : C ^ 2 = (u : A) * E * star (u : A) := by
        rw [sq]; dsimp only [C]
        calc ((u : A) * sE * star (u : A)) * ((u : A) * sE * star (u : A))
            = (u : A) * sE * (star (u : A) * (u : A)) * sE * star (u : A) := by
                simp only [mul_assoc]
          _ = (u : A) * E * star (u : A) := by
                rw [Unitary.coe_star_mul_self, mul_one, mul_assoc (u : A) sE sE, hsE_sq]
      rw [hC_sq]; dsimp only [S]
      calc ((u : A) * (P : Fin n → A) i * star (u : A)) * ((u : A) * E * star (u : A)) *
            ((u : A) * (P : Fin n → A) i * star (u : A))
          = (u : A) * ((P : Fin n → A) i * (star (u : A) * (u : A)) * E *
              (star (u : A) * (u : A)) * (P : Fin n → A) i) * star (u : A) := by
              simp only [mul_assoc]
        _ = (u : A) * (P : Fin n → A) i * star (u : A) := by
              rw [Unitary.coe_star_mul_self, mul_one, mul_one, hPDD i]
    have hCSC : (fun i : Fin n ↦ C * S i * C) = (P' : Fin n → A) := by
      ext1 i
      have hsE_ustar : sE * star (u : A) = (D : A) := by
        have hustar : star (u : A) = U_val 1 := by
          dsimp only [u, u_path, U_path]; rw [Unitary.coe_star, star_star]
        rw [hustar]; dsimp only [U_val, hE_eq]
        rw [γ.target, ← hE_eq, ← mul_assoc, hsE_hE, one_mul]
      have hu_sE : (u : A) * sE = star (D : A) := by
        have hs := congrArg star hsE_ustar
        rwa [star_mul, star_star, (CFC.sqrt_nonneg E).isSelfAdjoint.star_eq] at hs
      calc C * S i * C
          = (u : A) * sE * (star (u : A) * (u : A)) * (P : Fin n → A) i *
              (star (u : A) * (u : A)) * sE * star (u : A) := by
              dsimp only [C, S]; simp only [mul_assoc]
        _ = ((u : A) * sE) * (P : Fin n → A) i * (sE * star (u : A)) := by
              rw [Unitary.coe_star_mul_self, mul_one, mul_one]; simp only [mul_assoc]
        _ = (P' : Fin n → A) i := by rw [hu_sE, hsE_ustar, hP'eq i]
    have hSP'_hom := (hS_comp.congruence_isComplete_and_isTupleHomotopic hC_nn hC_unit hSCS).2
    rw [hCSC] at hSP'_hom
    exact (connectedComponent_eq_iff_isTupleHomotopic P P').mpr (hPS_hom.trans hSP'_hom)

/-- **Proposition 4.5(5)** (`\label{prop5a}`, symmetric source convention):
two completeSpace projection tuples $P, P' \in \mathbf{PC}_n(\mathcal{A})$ lie in the same connected
component of $\mathbf{PC}_n(\mathcal{A})$ if and only if there exists
$D \in \mathrm{GL}_0(\mathcal{A})$ (`D ∈ connectedComponent (1 : Aˣ)`) such that
$P_i = D^* P'_i D$ for all $i$. -/
theorem connectedComponent_eq_iff_exists_mem_connectedComponent_one' {n : ℕ} {A : Type*}
    [CStarAlgebra A] (P P' : completeProjectionSet n A) :
    connectedComponent P = connectedComponent P' ↔
      ∃ D ∈ connectedComponent (1 : Aˣ),
        ∀ i : Fin n, (P : Fin n → A) i = star (D : A) * (P' : Fin n → A) i * (D : A) := by
  rw [eq_comm]
  exact connectedComponent_eq_iff_exists_mem_connectedComponent_one P' P

end ConnectedComponentCharacterization

end Proposition4_5

end Papers.arxiv_1210_4670

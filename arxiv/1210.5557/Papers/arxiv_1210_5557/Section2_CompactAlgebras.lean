module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafa Espínola, Miguel Lacruz, "Applications
   of fixed point theorems in the theory of invariant subspaces", arXiv:1210.5557,
   https://arxiv.org/abs/1210.5557. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1210_5557.Section1_Introduction

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Section 2: Invariant Subspaces for Algebras Containing Compact Operators

Formalization of Section 2 (`\label{compact}`, lines 206–255) of Rafa Espínola and Miguel Lacruz,
*Applications of fixed point theorems in the theory of invariant subspaces* (`arXiv:1210.5557`).

## Main declarations

* `Papers.arxiv_1210_5557.mazur_isCompact_closure_convexHull`: Mazur's compactness theorem for
  closed convex hulls of compact sets in complete normed spaces.
* `Papers.arxiv_1210_5557.proposition_key` (`Prop \ref{key}`): fixed-point theorem via Mazur's
  theorem and Schauder's fixed-point theorem for continuous maps `Φ : C → E` with relatively
  compact image inside a nonempty closed convex set `C`.
* `Papers.arxiv_1210_5557.theorem_main` and `Papers.arxiv_1210_5557.theorem_main_nonzero`
  (`Thm \ref{main}`): Lomonosov's lemma proved directly via the paper's partition-of-unity
  construction (`αᵢ`, `βᵢ`, `Φ`) and `proposition_key`.
* `Papers.arxiv_1210_5557.corollary_lomonosov` (`Cor`, line 252): Lomonosov's hyperinvariant
  subspace theorem for non-scalar operators commuting with a nonzero compact operator.
* `Papers.arxiv_1210_5557.section2_compact_witness`: positive non-vacuity witness on
  `lp (fun _ : ℕ ↦ ℂ) 2`.

## Source correspondence

Corresponds to `espinola_lacruz.tex`, Section 2 (`\label{compact}`,
lines 206–255). Routine nonemptiness of `C` is made explicit in `proposition_key`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_1210_5557

section CompactAlgebras

/-- **Mazur's theorem**: in a complete real normed space, the closed convex hull
`closure (convexHull ℝ Q)` of a compact set `Q` is compact and convex. -/
theorem mazur_isCompact_closure_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Q : Set E} (hQ : IsCompact Q) :
    IsCompact (closure (convexHull ℝ Q)) ∧ Convex ℝ (closure (convexHull ℝ Q)) := by
  have htb : TotallyBounded (closure (convexHull ℝ Q)) :=
    hQ.totallyBounded.convexHull.closure
  have hcpt : IsCompact (closure (convexHull ℝ Q)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, isClosed_closure.isComplete⟩
  exact ⟨hcpt, (convex_convexHull ℝ Q).closure⟩

/-- **Proposition (`\ref{key}`, Pearcy–Shields Proposition 1)**: if `E` is a real Banach space,
`C ⊆ E` is a nonempty closed convex set, and `Φ : C → E` is continuous on `C` with `Φ '' C` a
relatively compact subset of `C` (`IsCompact (closure (Φ '' C))` and `closure (Φ '' C) ⊆ C`), then
`Φ` has a fixed point `x₀ ∈ C`.

Note: nonemptiness of `C` is an explicit routine formalization hypothesis. -/
theorem proposition_key {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {C : Set E} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hne : C.Nonempty)
    {Φ : E → E} (hΦ_cont : ContinuousOn Φ C) (hΦ_cpt : IsCompact (closure (Φ '' C)))
    (hΦ_sub : closure (Φ '' C) ⊆ C) :
    ∃ x₀ ∈ C, Φ x₀ = x₀ := by
  let Q : Set E := closure (Φ '' C)
  obtain ⟨hK_cpt, hK_conv⟩ := mazur_isCompact_closure_convexHull hΦ_cpt
  let K : Set E := closure (convexHull ℝ Q)
  have hQ_sub : Q ⊆ C := hΦ_sub
  have hK_sub : K ⊆ C :=
    closure_minimal (convexHull_min hQ_sub hC_conv) hC_closed
  have hK_ne : K.Nonempty := by
    obtain ⟨c, hc⟩ := hne
    exact ⟨Φ c, subset_closure (subset_convexHull ℝ Q (subset_closure ⟨c, hc, rfl⟩))⟩
  have hΦ_maps : MapsTo Φ K K := fun x hx ↦
    subset_closure (subset_convexHull ℝ Q (subset_closure ⟨x, hK_sub hx, rfl⟩))
  have hΦK_cpt : IsCompact (closure (Φ '' K)) :=
    hK_cpt.of_isClosed_subset isClosed_closure
      (closure_minimal hΦ_maps.image_subset isClosed_closure)
  obtain ⟨x₀, hx₀K, hfix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    isClosed_closure hK_conv hK_ne (hΦ_cont.mono hK_sub) hΦ_maps hΦK_cpt
  exact ⟨x₀, hK_sub hx₀K, hfix.eq⟩

/-- **Theorem (`\ref{main}`, explicit nonzero form)**: on a complex Banach space `E`, if `ℛ` is
a transitive unital subalgebra of `E →L[ℂ] E` and `K` is a nonzero compact operator, then there
exist `R ∈ ℛ` and a nonzero vector `x₁ : E` such that `R (K x₁) = x₁`. -/
theorem theorem_main_nonzero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {ℛ : Subalgebra ℂ (E →L[ℂ] E)} (hℛ : IsTransitiveAlgebra ℛ)
    {K : E →L[ℂ] E} (hK : IsCompactOperator K) (hK0 : K ≠ 0) :
    ∃ R ∈ ℛ, ∃ x₁ : E, x₁ ≠ 0 ∧ R (K x₁) = x₁ := by
  classical
  have hK_pos : 0 < ‖K‖ := norm_pos_iff.mpr hK0
  let invNorm : ℂ := ((‖K‖⁻¹ : ℝ) : ℂ)
  let K₁ : E →L[ℂ] E := invNorm • K
  have hK₁_norm : ‖K₁‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hK_pos.le),
      inv_mul_cancel₀ hK_pos.ne']
  have hK₁_comp : IsCompactOperator K₁ := hK.smul invNorm
  have hex : ∃ u : E, 1 < ‖K₁ u‖ := by
    have hK₁_ne : K₁ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hK₁_norm
      norm_num at hK₁_norm
    have hex0 : ∃ v : E, K₁ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hK₁_ne (ContinuousLinearMap.ext fun v ↦ by simpa using h v)
    obtain ⟨v, hv⟩ := hex0
    have hv_pos : 0 < ‖K₁ v‖ := norm_pos_iff.mpr hv
    refine ⟨(((2 / ‖K₁ v‖ : ℝ) : ℂ) • v), ?_⟩
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hv_pos.ne']
    norm_num
  obtain ⟨x₀, hx₀_gt⟩ := hex
  have hx₀_norm_gt : 1 < ‖x₀‖ := by
    calc (1 : ℝ) < ‖K₁ x₀‖ := hx₀_gt
      _ ≤ ‖K₁‖ * ‖x₀‖ := K₁.le_opNorm x₀
      _ = ‖x₀‖ := by rw [hK₁_norm, one_mul]
  let B : Set E := Metric.closedBall x₀ 1
  have hB_ne : B.Nonempty := ⟨x₀, Metric.mem_closedBall_self zero_le_one⟩
  have hB_ne_zero : ∀ y ∈ B, y ≠ 0 := fun y hy hy0 ↦ by
    subst hy0
    have hd : ‖x₀‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_left] using hy
    linarith
  let Cset : Set E := closure (K₁ '' B)
  have hC_cpt : IsCompact Cset :=
    hK₁_comp.isCompact_closure_image_of_bounded (f := K₁.toLinearMap) isBounded_closedBall
  have hC_ge : ∀ y ∈ Cset, ‖K₁ x₀‖ - 1 ≤ ‖y‖ := by
    have hsub : K₁ '' B ⊆ {y : E | ‖K₁ x₀‖ - 1 ≤ ‖y‖} := by
      rintro _ ⟨y, hy, rfl⟩
      have hy_dist : ‖y - x₀‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hy
      have hdiff : ‖K₁ y - K₁ x₀‖ ≤ 1 := by
        calc ‖K₁ y - K₁ x₀‖ = ‖K₁ (y - x₀)‖ := by rw [map_sub]
          _ ≤ ‖K₁‖ * ‖y - x₀‖ := K₁.le_opNorm _
          _ ≤ 1 * 1 := by rw [hK₁_norm]; gcongr
          _ = 1 := one_mul 1
      have htri : ‖K₁ x₀‖ - ‖K₁ y‖ ≤ ‖K₁ y - K₁ x₀‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le _ _
      change ‖K₁ x₀‖ - 1 ≤ ‖K₁ y‖
      linarith
    exact closure_minimal hsub (isClosed_le continuous_const continuous_norm)
  have h0_not_C : (0 : E) ∉ Cset := fun h0 ↦ by
    have h1 := hC_ge 0 h0
    rw [norm_zero] at h1
    linarith
  let G : ℛ → Set E := fun R ↦ (R : E →L[ℂ] E) ⁻¹' Metric.ball x₀ 1
  have hG_open : ∀ R : ℛ, IsOpen (G R) := fun R ↦
    Metric.isOpen_ball.preimage (R : E →L[ℂ] E).continuous
  have hC_cover : Cset ⊆ ⋃ R : ℛ, G R := by
    intro y hy
    have hy0 : y ≠ 0 := fun h0 ↦ h0_not_C (h0 ▸ hy)
    have hdense : Dense {z : E | ∃ R ∈ ℛ, R y = z} :=
      (isTransitiveAlgebra_iff_dense_orbit ℛ).1 hℛ y hy0
    obtain ⟨z, ⟨R, hR, hRy⟩, hz⟩ := hdense.exists_mem_open Metric.isOpen_ball
      ⟨x₀, Metric.mem_ball_self zero_lt_one⟩
    refine Set.mem_iUnion.mpr ⟨⟨R, hR⟩, ?_⟩
    simpa [G, hRy] using hz
  obtain ⟨s, hs⟩ := hC_cpt.elim_finite_subcover G hG_open hC_cover
  let α : ℛ → E → ℝ := fun R y ↦ max 0 (1 - ‖(R : E →L[ℂ] E) y - x₀‖)
  have hα_nonneg : ∀ R y, 0 ≤ α R y := fun _ _ ↦ le_max_left _ _
  have hσ_pos : ∀ y ∈ Cset, 0 < ∑ R ∈ s, α R y := by
    intro y hy
    obtain ⟨R, hRs, hyR⟩ := Set.mem_iUnion₂.mp (hs hy)
    have hdist : ‖(R : E →L[ℂ] E) y - x₀‖ < 1 := by
      simpa [G, Metric.mem_ball, dist_eq_norm] using hyR
    exact Finset.sum_pos' (fun S _ ↦ hα_nonneg S y) ⟨R, hRs, lt_max_of_lt_right (sub_pos.mpr hdist)⟩
  let β : ℛ → E → ℝ := fun R y ↦ α R y / ∑ S ∈ s, α S y
  let Φ : E → E := fun x ↦ ∑ R ∈ s, (β R (K₁ x) : ℂ) • ((R : E →L[ℂ] E) (K₁ x))
  have hK₁_maps : MapsTo K₁ B Cset := fun x hx ↦ subset_closure ⟨x, hx, rfl⟩
  have hΦ_cont : ContinuousOn Φ B := by
    have hcont_C : ContinuousOn (fun y ↦ ∑ R ∈ s, (β R y : ℂ) • ((R : E →L[ℂ] E) y)) Cset := by
      unfold β α
      fun_prop (disch := intro y hy; exact (hσ_pos y hy).ne')
    exact hcont_C.comp K₁.continuous.continuousOn hK₁_maps
  have hΦ_maps : MapsTo Φ B B := by
    intro x hx
    have hKx : K₁ x ∈ Cset := hK₁_maps hx
    have hσ : 0 < ∑ S ∈ s, α S (K₁ x) := hσ_pos (K₁ x) hKx
    have hsum1 : ∑ R ∈ s, β R (K₁ x) = 1 := by
      simp only [β, ← Finset.sum_div, div_self hσ.ne']
    have hsum1C : ∑ R ∈ s, (β R (K₁ x) : ℂ) = 1 := by exact_mod_cast hsum1
    have hsub : Φ x - x₀ =
        ∑ R ∈ s, (β R (K₁ x) : ℂ) • ((R : E →L[ℂ] E) (K₁ x) - x₀) := by
      simp only [Φ, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1C, one_smul]
    rw [show Φ x ∈ B ↔ ‖Φ x - x₀‖ ≤ 1 from by simp [B, Metric.mem_closedBall, dist_eq_norm]]
    rw [hsub]
    calc ‖∑ R ∈ s, (β R (K₁ x) : ℂ) • ((R : E →L[ℂ] E) (K₁ x) - x₀)‖
        ≤ ∑ R ∈ s, ‖(β R (K₁ x) : ℂ) • ((R : E →L[ℂ] E) (K₁ x) - x₀)‖ := norm_sum_le _ _
      _ ≤ ∑ R ∈ s, β R (K₁ x) := by
          refine Finset.sum_le_sum fun R _ ↦ ?_
          have hnn : 0 ≤ β R (K₁ x) := div_nonneg (hα_nonneg R (K₁ x)) hσ.le
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hnn]
          by_cases hα0 : α R (K₁ x) = 0
          · simp [β, hα0]
          · have hα_pos : 0 < α R (K₁ x) := lt_of_le_of_ne (hα_nonneg R (K₁ x)) (Ne.symm hα0)
            have hlt : ‖(R : E →L[ℂ] E) (K₁ x) - x₀‖ < 1 := by
              have hpos : 0 < 1 - ‖(R : E →L[ℂ] E) (K₁ x) - x₀‖ := by
                rcases max_cases (0 : ℝ) (1 - ‖(R : E →L[ℂ] E) (K₁ x) - x₀‖) with
                  ⟨h, _⟩ | ⟨h, _⟩
                · exfalso; linarith
                · linarith
              linarith
            exact mul_le_of_le_one_right hnn hlt.le
      _ = 1 := hsum1
  let : NormedSpace ℝ E := .restrictScalars ℝ ℂ E
  let U : Set E := ⋃ R ∈ s, closure (((R : E →L[ℂ] E).comp K₁) '' B)
  have hU_cpt : IsCompact U := by
    refine s.isCompact_biUnion fun R _ ↦ ?_
    exact (hK₁_comp.clm_comp (R : E →L[ℂ] E)).isCompact_closure_image_of_bounded
      (f := ((R : E →L[ℂ] E).comp K₁).toLinearMap) isBounded_closedBall
  obtain ⟨hQ_cpt, _⟩ := mazur_isCompact_closure_convexHull hU_cpt
  let Q : Set E := closure (convexHull ℝ U)
  have hΦ_sub_Q : Φ '' B ⊆ Q := by
    rintro _ ⟨x, hx, rfl⟩
    have hKx : K₁ x ∈ Cset := hK₁_maps hx
    have hσ : 0 < ∑ S ∈ s, α S (K₁ x) := hσ_pos (K₁ x) hKx
    have hsum1 : ∑ R ∈ s, β R (K₁ x) = 1 := by
      simp only [β, ← Finset.sum_div, div_self hσ.ne']
    have hΦ_real : Φ x = ∑ R ∈ s, β R (K₁ x) • ((R : E →L[ℂ] E) (K₁ x)) := by
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      rw [← Complex.coe_algebraMap, algebraMap_smul]
    rw [hΦ_real]
    refine subset_closure ((convex_convexHull ℝ U).sum_mem
      (fun R _ ↦ div_nonneg (hα_nonneg R (K₁ x)) hσ.le) hsum1 fun R hRs ↦ ?_)
    refine subset_convexHull ℝ U ?_
    exact Set.mem_biUnion hRs (subset_closure ⟨x, hx, rfl⟩)
  have hΦ_clos_sub : closure (Φ '' B) ⊆ B :=
    closure_minimal (image_subset_iff.2 hΦ_maps) isClosed_closedBall
  have hΦ_cpt : IsCompact (closure (Φ '' B)) :=
    hQ_cpt.of_isClosed_subset isClosed_closure (closure_minimal hΦ_sub_Q isClosed_closure)
  obtain ⟨x₁, hx₁B, hfix⟩ :=
    proposition_key isClosed_closedBall (convex_closedBall x₀ 1) hB_ne hΦ_cont hΦ_cpt hΦ_clos_sub
  let R : E →L[ℂ] E := ∑ R₀ ∈ s, (β R₀ (K₁ x₁) : ℂ) • (R₀ : E →L[ℂ] E)
  let R_scaled : E →L[ℂ] E := invNorm • R
  have hR_mem : R ∈ ℛ := ℛ.sum_mem fun R₀ _ ↦ ℛ.smul_mem R₀.2 _
  have hR_scaled_mem : R_scaled ∈ ℛ := ℛ.smul_mem hR_mem _
  refine ⟨R_scaled, hR_scaled_mem, x₁, hB_ne_zero x₁ hx₁B, ?_⟩
  calc R_scaled (K x₁) = invNorm • R (K x₁) := rfl
    _ = R (invNorm • K x₁) := (map_smul R invNorm (K x₁)).symm
    _ = R (K₁ x₁) := rfl
    _ = Φ x₁ := by simp [R, Φ]
    _ = x₁ := hfix

/-- **Theorem (`\ref{main}`, Pearcy–Shields Theorem 2)**: if `ℛ` is a transitive unital subalgebra
of `E →L[ℂ] E` and `K` is a nonzero compact operator on a complex Banach space `E`, then there
exist `R ∈ ℛ` and `x₁ : E` such that `R (K x₁) = x₁`. -/
theorem theorem_main {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {ℛ : Subalgebra ℂ (E →L[ℂ] E)} (hℛ : IsTransitiveAlgebra ℛ)
    {K : E →L[ℂ] E} (hK : IsCompactOperator K) (hK0 : K ≠ 0) :
    ∃ R ∈ ℛ, ∃ x₁ : E, R (K x₁) = x₁ := by
  obtain ⟨R, hR, x₁, _, hfix⟩ := theorem_main_nonzero hℛ hK hK0
  exact ⟨R, hR, x₁, hfix⟩

/-- **Corollary (Lomonosov 1973, Pearcy–Shields Theorem 3)**: every non-scalar bounded linear
operator `T` on a complex Banach space `E` that commutes with a nonzero compact operator `K` admits
a nontrivial (proper nonzero) closed hyperinvariant subspace. -/
theorem corollary_lomonosov {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T K : E →L[ℂ] E} (hT : ∀ c : ℂ, T ≠ c • ContinuousLinearMap.id ℂ E)
    (hK : IsCompactOperator K) (hK0 : K ≠ 0) (hcomm : Commute T K) :
    ∃ M : Submodule ℂ E, IsHyperinvariantSubspace T M ∧ M ≠ ⊥ ∧ M ≠ ⊤ := by
  by_contra hno
  push Not at hno
  let ℛ : Subalgebra ℂ (E →L[ℂ] E) := commutant ({T} : Set (E →L[ℂ] E))
  have hℛ : IsTransitiveAlgebra ℛ := by
    intro M hM
    by_contra hne
    push Not at hne
    exact hne.2 (hno M hM hne.1)
  obtain ⟨R, hR_mem, x₁, hx₁_ne, hRK⟩ := theorem_main_nonzero hℛ hK hK0
  let L : E →L[ℂ] E := R.comp K
  have hL_comp : IsCompactOperator L := hK.clm_comp R
  have hRT : Commute R T := by
    rw [mem_commutant_iff] at hR_mem
    exact (hR_mem T rfl).symm
  have hLT : Commute T L := hRT.symm.mul_right hcomm
  let F : Submodule ℂ E := LinearMap.ker (L - ContinuousLinearMap.id ℂ E).toLinearMap
  have hF_closed : IsClosed (F : Set E) := by
    have heq : (F : Set E) = (L - ContinuousLinearMap.id ℂ E) ⁻¹' {0} := by
      ext x
      simp [F]
    rw [heq]
    exact isClosed_singleton.preimage (L - ContinuousLinearMap.id ℂ E).continuous
  have hF_eq : ∀ v ∈ F, L v = v := fun v hv ↦ by
    have : L v - v = 0 := by simpa [F] using hv
    exact sub_eq_zero.mp this
  have hx₁_mem : x₁ ∈ F := by
    change (L - ContinuousLinearMap.id ℂ E) x₁ = 0
    simp [L, hRK]
  have : Nontrivial F := ⟨⟨⟨x₁, hx₁_mem⟩, 0, fun h ↦ hx₁_ne (congrArg Subtype.val h)⟩⟩
  have hF_invL : ∀ v ∈ F, L.toLinearMap v ∈ F := fun v hv ↦ by
    change L v ∈ F
    rwa [hF_eq v hv]
  have hL_restr_id : (L.toLinearMap.restrict hF_invL : F → F) = _root_.id := by
    ext v
    exact hF_eq v v.2
  have hId_comp : IsCompactOperator (_root_.id : F → F) := by
    rw [← hL_restr_id]
    exact hL_comp.restrict hF_invL hF_closed
  have : FiniteDimensional ℂ F := FiniteDimensional.of_isCompactOperator_id hId_comp
  have hF_invT : ∀ v ∈ F, T.toLinearMap v ∈ F := fun v hv ↦ by
    change (L - ContinuousLinearMap.id ℂ E) (T v) = 0
    have hLTv : L (T v) = T (L v) := (DFunLike.congr_fun hLT.eq v).symm
    simp [hLTv, hF_eq v hv]
  let T_F : Module.End ℂ F := T.toLinearMap.restrict hF_invT
  obtain ⟨μ, hμ⟩ := T_F.exists_eigenvalue
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_ne : (v : E) ≠ 0 := fun h ↦ hv.2 (Subtype.ext h)
  have hTv : T v = μ • (v : E) := congrArg Subtype.val hv.apply_eq_smul
  let M : Submodule ℂ E := LinearMap.ker (T - μ • ContinuousLinearMap.id ℂ E).toLinearMap
  have hM_closed : IsClosed (M : Set E) := by
    have heq : (M : Set E) = (T - μ • ContinuousLinearMap.id ℂ E) ⁻¹' {0} := by
      ext x
      simp [M]
    rw [heq]
    exact isClosed_singleton.preimage (T - μ • ContinuousLinearMap.id ℂ E).continuous
  have hM_ne_bot : M ≠ ⊥ := by
    intro hbot
    have hvM : (v : E) ∈ M := by
      change (T - μ • ContinuousLinearMap.id ℂ E) v = 0
      simp [hTv]
    rw [hbot, Submodule.mem_bot] at hvM
    exact hv_ne hvM
  have hM_ne_top : M ≠ ⊤ := by
    intro htop
    apply hT μ
    ext x
    have hxM : x ∈ M := by simp [htop]
    have hx0 : T x - μ • x = 0 := by simpa [M] using hxM
    exact sub_eq_zero.mp hx0
  have hM_hyper : IsHyperinvariantSubspace T M := by
    rw [isHyperinvariantSubspace_iff]
    refine ⟨hM_closed, fun S hST ↦ ?_⟩
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro x hx
    have hTx : T x = μ • x := sub_eq_zero.mp (by simpa [M] using hx)
    change (T - μ • ContinuousLinearMap.id ℂ E) (S x) = 0
    have hTSx : T (S x) = S (T x) := (DFunLike.congr_fun hST.eq x).symm
    simp [hTSx, hTx]
  exact hM_ne_top (hno M hM_hyper hM_ne_bot)

end CompactAlgebras

section Witness

/-- Positive non-vacuity witness for Section 2 on `lp (fun _ : ℕ ↦ ℂ) 2`: the compact diagonal
operator `T eₙ = 2⁻ⁿ eₙ` is non-scalar, nonzero, and compact, and satisfies all hypotheses of
`corollary_lomonosov` with `K = T`. -/
theorem section2_compact_witness :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      (∀ c : ℂ, T ≠ c • ContinuousLinearMap.id ℂ _) ∧
      IsCompactOperator T ∧ T ≠ 0 ∧ Commute T T ∧
      ∃ M : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2),
        IsHyperinvariantSubspace T M ∧ M ≠ ⊥ ∧ M ≠ ⊤ := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let c : ℕ → NNReal := fun n ↦ ⟨(2⁻¹ : ℝ) ^ n, by positivity⟩
  have hc_anti : Antitone c := fun _ _ hmn ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  let d : lp (fun _ : ℕ ↦ ℂ) ∞ := lp.ofAntitone ℂ hc_anti
  let T : H →L[ℂ] H := lp.diagonalCLM (p := 2) d
  have hd_tendsto : Tendsto (fun i ↦ ‖d i‖) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    have hnorm : (fun i : ℕ ↦ ‖d i‖) = fun i : ℕ ↦ (2⁻¹ : ℝ) ^ i := by
      ext i
      rw [lp.norm_ofAntitone_apply]
      rfl
    rw [hnorm]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hT_comp : IsCompactOperator T := lp.isCompactOperator_diagonalCLM d hd_tendsto
  have hT_ne : T ≠ 0 := by
    intro h0
    have h00 : T (lp.single 2 0 1) 0 = 0 := by rw [h0]; simp
    have hval : T (lp.single 2 0 1) 0 = 1 := by
      rw [show T = lp.diagonalCLM (p := 2) d from rfl, lp.diagonalCLM_apply]
      dsimp [d]
      rw [lp.ofAntitone_apply, show (c 0 : ℝ) = (2⁻¹ : ℝ) ^ 0 from rfl]
      simp
    rw [hval] at h00
    norm_num at h00
  have hT_nonscalar : ∀ a : ℂ, T ≠ a • ContinuousLinearMap.id ℂ H := by
    intro a ha
    have hv0 : T (lp.single 2 0 1) 0 = 1 := by
      rw [show T = lp.diagonalCLM (p := 2) d from rfl, lp.diagonalCLM_apply]
      dsimp [d]
      rw [lp.ofAntitone_apply, show (c 0 : ℝ) = (2⁻¹ : ℝ) ^ 0 from rfl]
      simp
    have hv1 : T (lp.single 2 1 1) 1 = (2⁻¹ : ℂ) := by
      rw [show T = lp.diagonalCLM (p := 2) d from rfl, lp.diagonalCLM_apply]
      dsimp [d]
      rw [lp.ofAntitone_apply, show (c 1 : ℝ) = (2⁻¹ : ℝ) ^ 1 from rfl]
      simp
    have h0 : (1 : ℂ) = a := by
      have h := congrArg (fun S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
        S (lp.single 2 0 1) 0) ha
      have hrhs : (a • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
          (lp.single 2 0 1) 0 = a := by simp
      rw [hv0, hrhs] at h
      exact h
    have h1 : (2⁻¹ : ℂ) = a := by
      have h := congrArg (fun S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
        S (lp.single 2 1 1) 1) ha
      have hrhs : (a • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
          (lp.single 2 1 1) 1 = a := by simp
      rw [hv1, hrhs] at h
      exact h
    rw [← h0] at h1
    norm_num at h1
  exact ⟨T, hT_nonscalar, hT_comp, hT_ne, Commute.refl T,
    corollary_lomonosov hT_nonscalar hT_comp hT_ne (Commute.refl T)⟩

end Witness

end Papers.arxiv_1210_5557

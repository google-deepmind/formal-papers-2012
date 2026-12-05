module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vissarion Fisikopoulos, Luis Peñaranda,
   "Faster Geometric Algorithms via Dynamic Determinant Computation", arXiv:1206.7067,
   https://arxiv.org/abs/1206.7067, DOI: https://doi.org/10.1016/j.comgeo.2015.12.001. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Papers.arxiv_1206_7067.GeometryDefs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polytope Boundary H-Representation from Triangulations

This module establishes the simplex facet functional API, finite hyperplane-avoidance lemma,
and the triangulation H-representation theorem (`mem_convexHull_of_forall_boundary_nonneg`)
used in the geometric correctness proof of Algorithm 1 (`AlgBB`, Beneath-and-Beyond).
-/

public section

namespace Papers.arxiv_1206_7067

open Set Finset
open scoped Matrix

/-! ## 1. Affine Combination Helpers & Simplex Facet Functionals -/

section Helpers

/-- Evaluation of an affine map on an affine combination `∑ w_i p_i` (`∑ w_i = 1`). -/
theorem affineMap_sum_smul {d : ℕ} {ι : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (s : Finset ι)
    (w : ι → ℝ) (p : ι → EuclideanSpace ℝ (Fin d)) (hw : ∑ i ∈ s, w i = 1) :
    ℓ (∑ i ∈ s, w i • p i) = ∑ i ∈ s, w i * ℓ (p i) := by
  have hdec : ∀ x : EuclideanSpace ℝ (Fin d), ℓ x = ℓ.linear x + ℓ 0 := fun x ↦ by
    have := ℓ.map_vadd (0 : EuclideanSpace ℝ (Fin d)) x
    simpa [vadd_eq_add] using this
  rw [hdec, map_sum]
  simp only [map_smul, smul_eq_mul]
  calc
    (∑ i ∈ s, w i * ℓ.linear (p i)) + ℓ 0
        = (∑ i ∈ s, w i * ℓ.linear (p i)) + (∑ i ∈ s, w i) * ℓ 0 := by rw [hw, one_mul]
    _ = ∑ i ∈ s, w i * (ℓ.linear (p i) + ℓ 0) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i ∈ s, w i * ℓ (p i) := Finset.sum_congr rfl fun i _ ↦ by rw [← hdec]

/-- Linear interpolation formula for an affine functional `ℓ`:
`ℓ ((1 - t) • p + t • q) = (1 - t) * ℓ p + t * ℓ q`. -/
theorem affineMap_line {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (p q : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ℓ ((1 - t) • p + t • q) = (1 - t) * ℓ p + t * ℓ q := by
  have h := affineMap_sum_smul ℓ (Finset.univ : Finset (Fin 2)) ![1 - t, t] ![p, q]
    (by simp [Fin.sum_univ_two])
  simpa [Fin.sum_univ_two] using h

/-- Uniform barycenter `|S|⁻¹ ∑_{v ∈ S} v` of a finite pointset `S ⊂ ℝ^d`. -/
noncomputable def finsetBarycenter {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ v ∈ S, (S.card : ℝ)⁻¹ • v

/-- Scaling the barycenter of a nonempty finite set `S` by `|S|` recovers the vertex sum. -/
theorem card_smul_finsetBarycenter {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hSne : S.Nonempty) :
    (S.card : ℝ) • finsetBarycenter S = ∑ v ∈ S, v := by
  have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hSne.card_pos)
  simp only [finsetBarycenter, Finset.smul_sum, smul_smul, mul_inv_cancel₀ hpos, one_smul]

/-- The barycenter of any nonempty finite set `S` lies in `conv(S)`. -/
theorem finsetBarycenter_mem_convexHull {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hSne : S.Nonempty) :
    finsetBarycenter S ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hsum1 : ∑ _v ∈ S, (S.card : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, mul_inv_cancel₀ (ne_of_gt hpos)]
  have hcm : S.centerMass (fun _ ↦ (S.card : ℝ)⁻¹) id = finsetBarycenter S := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
    rfl
  rw [← hcm]
  exact Finset.centerMass_id_mem_convexHull S (fun _ _ ↦ inv_nonneg.mpr (le_of_lt hpos))
    (by linarith)

/-- Evaluation of an affine functional at `finsetBarycenter S` (when `S` is nonempty). -/
theorem affineMap_finsetBarycenter {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hSne : S.Nonempty) :
    ℓ (finsetBarycenter S) = ∑ v ∈ S, (S.card : ℝ)⁻¹ * ℓ v := by
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hsum1 : ∑ _v ∈ S, (S.card : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, mul_inv_cancel₀ (ne_of_gt hpos)]
  exact affineMap_sum_smul ℓ S (fun _ ↦ (S.card : ℝ)⁻¹) id hsum1

/-- Inward-pointing affine functional for facet `i` of a `d`-simplex `C`: positive on `C i` and
zero on `{C j | j ≠ i}`. -/
noncomputable def simplexFacetFunctional {d : ℕ} (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
  orientationDet C • orientationAffineMap C i

/-- `simplexFacetFunctional C i x = det(A_{C[i ↦ x]}) * det(A_C)`. -/
theorem simplexFacetFunctional_apply {d : ℕ} (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    simplexFacetFunctional C i x = orientationDet (Function.update C i x) * orientationDet C := by
  have h : simplexFacetFunctional C i x = orientationDet C * orientationAffineMap C i x := rfl
  rw [h, orientationAffineMap_apply, mul_comm]

/-- `simplexFacetFunctional C i (C i) = det(A_C)² > 0` for any `d`-simplex `C`. -/
theorem simplexFacetFunctional_self_pos {d : ℕ}
    {C : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hC : AffineIndependent ℝ C)
    (i : Fin (d + 1)) :
    0 < simplexFacetFunctional C i (C i) := by
  rw [simplexFacetFunctional_apply, orientationDet_update_self]
  have hdet : orientationDet C ≠ 0 := (affineIndependent_iff_orientationDet_ne_zero C).mp hC
  exact mul_self_pos.mpr hdet

/-- `simplexFacetFunctional C i (C j) = 0` for `j ≠ i`. -/
theorem simplexFacetFunctional_other {d : ℕ} (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    {i j : Fin (d + 1)} (hij : j ≠ i) :
    simplexFacetFunctional C i (C j) = 0 := by
  rw [simplexFacetFunctional_apply, orientationDet_update_eq_zero_of_ne C hij, zero_mul]

/-- The linear part of `simplexFacetFunctional C i` is nonzero for any `d`-simplex `C` (`d ≥ 1`). -/
theorem simplexFacetFunctional_linear_ne_zero {d : ℕ} (hd : 1 ≤ d)
    {C : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hC : AffineIndependent ℝ C)
    (i : Fin (d + 1)) :
    (simplexFacetFunctional C i).linear ≠ 0 := by
  intro hzero
  have hex : ∃ j : Fin (d + 1), j ≠ i := by
    by_cases hi : i = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h; rw [hi] at h
      have hval : (1 : ℕ) = 0 := congrArg Fin.val h
      omega
    · exact ⟨⟨0, by omega⟩, Ne.symm hi⟩
  rcases hex with ⟨j, hji⟩
  have hv := (simplexFacetFunctional C i).map_vadd (C j) (C i - C j)
  rw [hzero, LinearMap.zero_apply, vadd_eq_add, vadd_eq_add, zero_add, sub_add_cancel,
    simplexFacetFunctional_other C hji] at hv
  linarith [simplexFacetFunctional_self_pos hC i]

/-- A finite set of at most `m + 1` points has vector span of dimension at most `m`. -/
private theorem finrank_vectorSpan_le_of_card_le {d m : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) (hcard : S.card ≤ m + 1) :
    Module.finrank ℝ (vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ≤ m := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · rw [Finset.coe_empty, vectorSpan_empty, finrank_bot]
    exact Nat.zero_le _
  · have hle : vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ≤
        Submodule.span ℝ
          ((S.erase v₀).image (fun v ↦ v - v₀) : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hsub : ∀ p ∈ S, p - v₀ ∈
          Submodule.span ℝ ((S.erase v₀).image (fun v ↦ v - v₀) : Set _) := by
        intro p hp
        by_cases hpv : p = v₀
        · subst hpv; simp
        · exact Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hpv, hp⟩, rfl⟩))
      change x -ᵥ y ∈ _
      have heq : x -ᵥ y = (x - v₀) - (y - v₀) := by simp [vsub_eq_sub]
      rw [heq]
      exact Submodule.sub_mem _ (hsub x hx) (hsub y hy)
    calc
      Module.finrank ℝ (vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
          ≤ Module.finrank ℝ (Submodule.span ℝ
              ((S.erase v₀).image (fun v ↦ v - v₀) : Set (EuclideanSpace ℝ (Fin d)))) :=
            Submodule.finrank_mono hle
      _ ≤ ((S.erase v₀).image (fun v ↦ v - v₀)).card := by
            have h := finrank_span_le_card (R := ℝ)
              (((S.erase v₀).image (fun v ↦ v - v₀)) : Set (EuclideanSpace ℝ (Fin d)))
            simpa [Finset.erase_eq] using h
      _ ≤ (S.erase v₀).card := Finset.card_image_le
      _ = S.card - 1 := Finset.card_erase_of_mem hv₀
      _ ≤ m := by omega

/-- A finite union of proper affine subspaces of `ℝ^d` cannot cover a nonempty open ball. -/
theorem exists_mem_ball_notMem_biUnion_proper_affine {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (Hs : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))))
    (hproper : ∀ H ∈ Hs, H ≠ ⊤) :
    ∃ p ∈ Metric.ball c r, ∀ H ∈ Hs, p ∉ H := by
  classical
  induction Hs using Finset.induction_on generalizing c r with
  | empty => exact ⟨c, Metric.mem_ball_self hr, by simp⟩
  | @insert H S hH ih =>
    have hH_ne : H ≠ ⊤ := hproper H (Finset.mem_insert_self H S)
    have hH_not_ball : ¬ Metric.ball c r ⊆ (H : Set (EuclideanSpace ℝ (Fin d))) := by
      intro hsub
      apply hH_ne
      rw [eq_top_iff]
      intro y _
      by_cases hyc : y = c
      · exact hyc ▸ hsub (Metric.mem_ball_self hr)
      · have hdist : 0 < ‖y - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyc)
        let t : ℝ := r / (2 * ‖y - c‖)
        have ht_pos : 0 < t := by positivity
        let z : EuclideanSpace ℝ (Fin d) := c + t • (y - c)
        have hz_ball : z ∈ Metric.ball c r := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub_eq : z - c = t • (y - c) := by simp [z]
          rw [hsub_eq, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hmul : t * ‖y - c‖ = r / 2 := by
            simp only [t]; field_simp [ne_of_gt hdist]
          linarith
        have hcH : c ∈ H := hsub (Metric.mem_ball_self hr)
        have hzH : z ∈ H := hsub hz_ball
        have hvec : z -ᵥ c ∈ H.direction := AffineSubspace.vsub_mem_direction hzH hcH
        have hv2 : t⁻¹ • (z -ᵥ c) ∈ H.direction := H.direction.smul_mem t⁻¹ hvec
        have heq : t⁻¹ • (z -ᵥ c) = y -ᵥ c := by
          simp only [vsub_eq_sub, z, add_sub_cancel_left, smul_smul,
            inv_mul_cancel₀ (ne_of_gt ht_pos), one_smul]
        rw [heq] at hv2
        have := AffineSubspace.vadd_mem_of_mem_direction hv2 hcH
        simpa [vadd_eq_add, vsub_eq_sub] using this
    have hex : ∃ p₁ ∈ Metric.ball c r, p₁ ∉ H := Set.not_subset.mp hH_not_ball
    rcases hex with ⟨p₁, hp₁_ball, hp₁_notH⟩
    have hH_closed : IsClosed (H : Set (EuclideanSpace ℝ (Fin d))) :=
      H.isClosed_of_finiteDimensional
    have hopen : IsOpen (Metric.ball c r ∩ (H : Set (EuclideanSpace ℝ (Fin d)))ᶜ) :=
      Metric.isOpen_ball.inter hH_closed.isOpen_compl
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
      Metric.isOpen_iff.mp hopen p₁ ⟨hp₁_ball, hp₁_notH⟩
    obtain ⟨p, hp_ball₁, hp_notS⟩ :=
      ih p₁ hr₁_pos (fun K hK ↦ hproper K (Finset.mem_insert_of_mem hK))
    have hp_inter := hr₁_sub hp_ball₁
    refine ⟨p, hp_inter.1, fun K hK ↦ ?_⟩
    rcases Finset.mem_insert.mp hK with rfl | hKS
    · exact hp_inter.2
    · exact hp_notS K hKS

/-- Any `d`-simplex `C` has a point (its barycenter) with an open ball contained in `conv(C)`. -/
theorem exists_ball_subset_simplex {d : ℕ}
    {C : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hC : AffineIndependent ℝ C) :
    let p₀ : EuclideanSpace ℝ (Fin d) :=
      ∑ i : Fin (d + 1), ((d + 1 : ℝ)⁻¹) • C i
    ∃ r > 0, Metric.ball p₀ r ⊆ convexHull ℝ (Set.range C) := by
  intro p₀
  have hpos_card : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hsum1 : ∑ _i : Fin (d + 1), ((d + 1 : ℝ)⁻¹) = 1 := by
    simp [Finset.sum_const, Finset.card_univ, mul_inv_cancel₀ (ne_of_gt hpos_card)]
  have hp₀_pos : ∀ i : Fin (d + 1), 0 < simplexFacetFunctional C i p₀ := by
    intro i
    rw [affineMap_sum_smul _ _ _ _ hsum1, Finset.sum_eq_single i]
    · exact mul_pos (inv_pos.mpr hpos_card) (simplexFacetFunctional_self_pos hC i)
    · intro j _ hji
      rw [simplexFacetFunctional_other C hji, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hcont : ∀ i : Fin (d + 1), Continuous (simplexFacetFunctional C i) := fun i ↦
    AffineMap.continuous_of_finiteDimensional _
  have hopen : IsOpen (⋂ i : Fin (d + 1), {x | 0 < simplexFacetFunctional C i x}) :=
    isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (hcont i)
  have hp₀_mem : p₀ ∈ ⋂ i : Fin (d + 1), {x | 0 < simplexFacetFunctional C i x} :=
    Set.mem_iInter.mpr hp₀_pos
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen p₀ hp₀_mem
  refine ⟨r, hr_pos, fun x hx ↦ ?_⟩
  rw [mem_convexHull_simplex_iff_orientationDet_mul_nonneg hC]
  intro i
  rw [← simplexFacetFunctional_apply]
  exact le_of_lt (Set.mem_iInter.mp (hr_sub hx) i)

/-- If a facet `F` is shared by two adjacent simplices `C₁, C₂` of a triangulation, then any
point in the relative interior of `F` lies in the topological interior of
`conv(C₁) ∪ conv(C₂)`. -/
private theorem mem_interior_union_adjacent_simplices {d : ℕ}
    {C₁ C₂ : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hC₁ : AffineIndependent ℝ C₁) (hC₂ : AffineIndependent ℝ C₂)
    {i₁ i₂ : Fin (d + 1)}
    (hF_eq : C₁ '' {j | j ≠ i₁} = C₂ '' {j | j ≠ i₂})
    (hinter : convexHull ℝ (Set.range C₁) ∩ convexHull ℝ (Set.range C₂) =
      convexHull ℝ (C₁ '' {j | j ≠ i₁}))
    {z : EuclideanSpace ℝ (Fin d)}
    (hz₁_zero : simplexFacetFunctional C₁ i₁ z = 0)
    (hz₁_pos : ∀ j : Fin (d + 1), j ≠ i₁ → 0 < simplexFacetFunctional C₁ j z) :
    ∃ ε > 0, Metric.ball z ε ⊆ convexHull ℝ (Set.range C₁) ∪ convexHull ℝ (Set.range C₂) := by
  have hvan₂ : ∀ j : Fin (d + 1), j ≠ i₁ → simplexFacetFunctional C₂ i₂ (C₁ j) = 0 := by
    intro j hj
    have hmem : C₁ j ∈ C₂ '' {k | k ≠ i₂} := by
      rw [← hF_eq]; exact ⟨j, hj, rfl⟩
    rcases hmem with ⟨k, hk, hEq⟩
    rw [← hEq]
    exact simplexFacetFunctional_other C₂ hk
  have hprop : ∀ x, simplexFacetFunctional C₂ i₂ x =
      (simplexFacetFunctional C₂ i₂ (C₁ i₁) / orientationDet C₁) *
        orientationAffineMap C₁ i₁ x :=
    affineMap_eq_smul_orientationAffineMap hC₁ i₁ (simplexFacetFunctional C₂ i₂) hvan₂
  have hdet₁ : orientationDet C₁ ≠ 0 := (affineIndependent_iff_orientationDet_ne_zero C₁).mp hC₁
  have hdet₁_sq : 0 < orientationDet C₁ ^ 2 := sq_pos_of_ne_zero hdet₁
  have hscale_all : ∀ x, simplexFacetFunctional C₂ i₂ x =
      (simplexFacetFunctional C₂ i₂ (C₁ i₁) / orientationDet C₁ ^ 2) *
        simplexFacetFunctional C₁ i₁ x := fun x ↦ by
    rw [hprop x, simplexFacetFunctional_apply C₁ i₁ x, orientationAffineMap_apply]
    field_simp [hdet₁]
  have hopp : simplexFacetFunctional C₂ i₂ (C₁ i₁) < 0 := by
    by_contra hge
    push Not at hge
    have hne0 : simplexFacetFunctional C₂ i₂ (C₁ i₁) ≠ 0 := by
      intro h0
      have hall0 : ∀ x, simplexFacetFunctional C₂ i₂ x = 0 := fun x ↦ by
        rw [hprop x, h0, zero_div, zero_mul]
      linarith [hall0 (C₂ i₂), simplexFacetFunctional_self_pos hC₂ i₂]
    have hpos : 0 < simplexFacetFunctional C₂ i₂ (C₁ i₁) := lt_of_le_of_ne hge (Ne.symm hne0)
    have hpos_C₂ : 0 < simplexFacetFunctional C₁ i₁ (C₂ i₂) := by
      have h := hscale_all (C₂ i₂)
      have hc_pos : 0 < simplexFacetFunctional C₂ i₂ (C₁ i₁) / orientationDet C₁ ^ 2 :=
        div_pos hpos hdet₁_sq
      have h2 := simplexFacetFunctional_self_pos hC₂ i₂
      nlinarith
    have hz_in_F : z ∈ convexHull ℝ (C₁ '' {j | j ≠ i₁}) := by
      obtain ⟨hw1, hw_comb⟩ := barycentric_coords_eq_orientationDet_div hC₁ z
      set w := fun j ↦ orientationDet (Function.update C₁ j z) / orientationDet C₁
      have hwi : w i₁ = 0 := by
        have hmul0 : orientationDet (Function.update C₁ i₁ z) * orientationDet C₁ = 0 := by
          rw [← simplexFacetFunctional_apply]; exact hz₁_zero
        have h0 : orientationDet (Function.update C₁ i₁ z) = 0 :=
          (mul_eq_zero.mp hmul0).resolve_right hdet₁
        simp [w, h0]
      have hw0 : ∀ j, 0 ≤ w j := fun j ↦ by
        have hmul : 0 ≤ orientationDet (Function.update C₁ j z) * orientationDet C₁ := by
          rw [← simplexFacetFunctional_apply]
          by_cases hj : j = i₁
          · subst hj; linarith
          · exact le_of_lt (hz₁_pos j hj)
        have heq : w j = (orientationDet (Function.update C₁ j z) * orientationDet C₁) /
            orientationDet C₁ ^ 2 := by
          simp only [w]; field_simp [hdet₁]
        rw [heq]; exact div_nonneg hmul (le_of_lt hdet₁_sq)
      let S := Finset.univ.filter (· ≠ i₁)
      have hS1 : ∑ j ∈ S, w j = 1 := by
        rw [← hw1]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
        have hji : j = i₁ := by simpa [S] using hj
        subst hji; exact hwi
      have hScomb : ∑ j ∈ S, w j • C₁ j = z := by
        rw [← hw_comb]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
        have hji : j = i₁ := by simpa [S] using hj
        subst hji; simp [hwi]
      have hcm : S.centerMass w C₁ = z := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hS1]; exact hScomb
      rw [← hcm]
      exact Finset.centerMass_mem_convexHull S (fun j _ ↦ hw0 j) (by linarith)
        (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩)
    have hz_in_C₂ : z ∈ convexHull ℝ (Set.range C₂) := by
      rw [hF_eq] at hz_in_F
      exact convexHull_mono (Set.image_subset_range _ _) hz_in_F
    have hcont_line : ∀ j : Fin (d + 1), j ≠ i₁ →
        Continuous (fun t : ℝ ↦ simplexFacetFunctional C₁ j ((1 - t) • z + t • C₂ i₂)) := by
      intro j _
      have : (fun t : ℝ ↦ simplexFacetFunctional C₁ j ((1 - t) • z + t • C₂ i₂)) =
          fun t : ℝ ↦ (1 - t) * simplexFacetFunctional C₁ j z +
            t * simplexFacetFunctional C₁ j (C₂ i₂) :=
        funext fun t ↦ affineMap_line _ _ _ t
      rw [this]; fun_prop
    have hopen_zero : IsOpen (⋂ (j : {j : Fin (d + 1) // j ≠ i₁}),
        {t : ℝ | 0 < simplexFacetFunctional C₁ j.1 ((1 - t) • z + t • C₂ i₂)}) :=
      isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (hcont_line j.1 j.2)
    have hzero_mem : (0 : ℝ) ∈ ⋂ (j : {j : Fin (d + 1) // j ≠ i₁}),
        {t : ℝ | 0 < simplexFacetFunctional C₁ j.1 ((1 - t) • z + t • C₂ i₂)} :=
      Set.mem_iInter.mpr fun j ↦ by simpa using hz₁_pos j.1 j.2
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_zero 0 hzero_mem
    let t : ℝ := min (δ / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let y : EuclideanSpace ℝ (Fin d) := (1 - t) • z + t • C₂ i₂
    have hy_C₂ : y ∈ convexHull ℝ (Set.range C₂) :=
      (convex_convexHull ℝ _) hz_in_C₂ (subset_convexHull ℝ _ (Set.mem_range_self i₂))
        (by linarith) (le_of_lt ht_pos) (by ring)
    have hy_C₁ : y ∈ convexHull ℝ (Set.range C₁) := by
      rw [mem_convexHull_simplex_iff_orientationDet_mul_nonneg hC₁]
      intro j
      rw [← simplexFacetFunctional_apply]
      by_cases hj : j = i₁
      · subst hj
        rw [affineMap_line, hz₁_zero, mul_zero, zero_add]
        exact le_of_lt (mul_pos ht_pos hpos_C₂)
      · exact le_of_lt (Set.mem_iInter.mp (hδ_sub ht_ball) ⟨j, hj⟩)
    have hy_F : y ∈ convexHull ℝ (C₁ '' {j | j ≠ i₁}) := by
      rw [← hinter]; exact ⟨hy_C₁, hy_C₂⟩
    have hy_zero : simplexFacetFunctional C₁ i₁ y = 0 := by
      classical
      have hset : C₁ '' {j | j ≠ i₁} = ↑((Finset.univ.filter (· ≠ i₁)).image C₁) := by
        ext x; simp
      rw [hset, Finset.mem_convexHull] at hy_F
      rcases hy_F with ⟨w, _, hw1, hcm⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
      rw [← hcm, affineMap_sum_smul _ _ _ _ hw1]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      simp only [id_eq]
      rw [simplexFacetFunctional_other C₁ (Finset.mem_filter.mp hj).2, mul_zero]
    have hy_pos : 0 < simplexFacetFunctional C₁ i₁ y := by
      rw [affineMap_line, hz₁_zero, mul_zero, zero_add]
      exact mul_pos ht_pos hpos_C₂
    linarith
  have hz₂_pos : ∀ j : Fin (d + 1), j ≠ i₂ → 0 < simplexFacetFunctional C₂ j z := by
    obtain ⟨hw1, hw_comb⟩ := barycentric_coords_eq_orientationDet_div hC₁ z
    set w := fun k ↦ orientationDet (Function.update C₁ k z) / orientationDet C₁
    have hwi : w i₁ = 0 := by
      have hmul0 : orientationDet (Function.update C₁ i₁ z) * orientationDet C₁ = 0 := by
        rw [← simplexFacetFunctional_apply]; exact hz₁_zero
      have h0 : orientationDet (Function.update C₁ i₁ z) = 0 :=
        (mul_eq_zero.mp hmul0).resolve_right hdet₁
      simp [w, h0]
    have hw_pos : ∀ k : Fin (d + 1), k ≠ i₁ → 0 < w k := fun k hk ↦ by
      have hmul : 0 < orientationDet (Function.update C₁ k z) * orientationDet C₁ := by
        rw [← simplexFacetFunctional_apply]; exact hz₁_pos k hk
      have heq : w k = (orientationDet (Function.update C₁ k z) * orientationDet C₁) /
          orientationDet C₁ ^ 2 := by
        simp only [w]; field_simp [hdet₁]
      rw [heq]; exact div_pos hmul hdet₁_sq
    have hex_bij : ∀ k : Fin (d + 1), k ≠ i₁ → ∃ j : Fin (d + 1), j ≠ i₂ ∧ C₁ k = C₂ j := by
      intro k hk
      have hmem : C₁ k ∈ C₂ '' {j | j ≠ i₂} := by rw [← hF_eq]; exact ⟨k, hk, rfl⟩
      rcases hmem with ⟨j, hj, hEq⟩
      exact ⟨j, hj, hEq.symm⟩
    have hex_bij' : ∀ j : Fin (d + 1), j ≠ i₂ → ∃ k : Fin (d + 1), k ≠ i₁ ∧ C₂ j = C₁ k := by
      intro j hj
      have hmem : C₂ j ∈ C₁ '' {k | k ≠ i₁} := by rw [hF_eq]; exact ⟨j, hj, rfl⟩
      rcases hmem with ⟨k, hk, hEq⟩
      exact ⟨k, hk, hEq.symm⟩
    intro j hj
    rcases hex_bij' j hj with ⟨k, hk, hEq⟩
    have hval := congrArg (simplexFacetFunctional C₂ j) hw_comb
    rw [affineMap_sum_smul _ _ _ _ hw1] at hval
    rw [← hval, Finset.sum_eq_single k]
    · rw [← hEq]
      exact mul_pos (hw_pos k hk) (simplexFacetFunctional_self_pos hC₂ j)
    · intro l _ hlk
      by_cases hli : l = i₁
      · subst hli
        have hl0 : orientationDet (Function.update C₁ l z) / orientationDet C₁ = 0 := hwi
        rw [hl0, zero_mul]
      · rcases hex_bij l hli with ⟨m, hm, hlm⟩
        have hmj : m ≠ j := by
          intro hmj; subst hmj
          have : C₁ l = C₁ k := hlm.trans hEq
          exact hlk (hC₁.injective this)
        rw [hlm, simplexFacetFunctional_other C₂ hmj, mul_zero]
    · intro hk_mem; exact (hk_mem (Finset.mem_univ k)).elim
  have hopen : IsOpen
      ((⋂ (j : {j : Fin (d + 1) // j ≠ i₁}), {x | 0 < simplexFacetFunctional C₁ j.1 x}) ∩
       (⋂ (j : {j : Fin (d + 1) // j ≠ i₂}), {x | 0 < simplexFacetFunctional C₂ j.1 x})) := by
    refine (isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
      (AffineMap.continuous_of_finiteDimensional _)).inter
      (isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
        (AffineMap.continuous_of_finiteDimensional _))
  have hz_open : z ∈
      (⋂ (j : {j : Fin (d + 1) // j ≠ i₁}), {x | 0 < simplexFacetFunctional C₁ j.1 x}) ∩
      (⋂ (j : {j : Fin (d + 1) // j ≠ i₂}), {x | 0 < simplexFacetFunctional C₂ j.1 x}) :=
    ⟨Set.mem_iInter.mpr fun j ↦ hz₁_pos j.1 j.2, Set.mem_iInter.mpr fun j ↦ hz₂_pos j.1 j.2⟩
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen z hz_open
  refine ⟨ε, hε_pos, fun x hx ↦ ?_⟩
  have hx_open := hε_sub hx
  by_cases hsign : 0 ≤ simplexFacetFunctional C₁ i₁ x
  · left
    rw [mem_convexHull_simplex_iff_orientationDet_mul_nonneg hC₁]
    intro j
    rw [← simplexFacetFunctional_apply]
    by_cases hj : j = i₁
    · subst hj; exact hsign
    · exact le_of_lt (Set.mem_iInter.mp hx_open.1 ⟨j, hj⟩)
  · right
    push Not at hsign
    rw [mem_convexHull_simplex_iff_orientationDet_mul_nonneg hC₂]
    intro j
    rw [← simplexFacetFunctional_apply]
    rcases eq_or_ne j i₂ with rfl | hj
    · rw [hscale_all x]
      have hneg_coeff : simplexFacetFunctional C₂ j (C₁ i₁) / orientationDet C₁ ^ 2 < 0 :=
        div_neg_of_neg_of_pos hopp hdet₁_sq
      exact le_of_lt (mul_pos_of_neg_of_neg hneg_coeff hsign)
    · exact le_of_lt (Set.mem_iInter.mp hx_open.2 ⟨j, hj⟩)

end Helpers

/-! ## 2. H-Representation of a Triangulated Polytope -/

section HRepresentation

/-- **Triangulation H-Representation Theorem**:
Let `T` be a nonempty triangulation of `S ⊂ ℝ^d` (`d ≥ 1`) with boundary facets `Q`, such that:
1. Every facet `F ∈ Q` carries an inward-pointing supporting functional `φ F` with `φ F ≥ 0`
   on `conv(S)` and `{x ∈ conv(S) | φ F x = 0} = conv(F)`.
2. Every `(d - 1)`-face `F` of any cell `C ∈ T.cells` either belongs to `Q` or belongs to at
   least two distinct cells `C₁, C₂ ∈ T.cells`.

Then `conv(S)` equals the closed H-polytope `{x | ∀ F ∈ Q, 0 ≤ φ F x}`. -/
theorem mem_convexHull_of_forall_boundary_nonneg {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} (T : Triangulation S) (hTne : T.cells.Nonempty)
    (Q : Finset (Finset (EuclideanSpace ℝ (Fin d))))
    (φ : Finset (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ))
    (hQ_supp : ∀ F ∈ Q, IsSupportingHyperplane (convexHull ℝ (S : Set _)) (φ F) ∧
      convexHull ℝ (F : Set _) = {x ∈ convexHull ℝ (S : Set _) | φ F x = 0})
    (hinterior : ∀ C ∈ T.cells, ∀ F ∈ cellFacets C,
      F ∈ Q ∨ ∃ C₂ ∈ T.cells, C₂ ≠ C ∧ F ∈ cellFacets C₂)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ F ∈ Q, 0 ≤ φ F x) :
    x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  by_contra hx_notMem
  obtain ⟨C₀, hC₀⟩ := hTne
  have e₀ : Fin (d + 1) ≃ C₀ :=
    (Fintype.equivFinOfCardEq (by simpa using T.card_eq C₀ hC₀)).symm
  let f₀ : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ (e₀ i).1
  have hf₀_ind : AffineIndependent ℝ f₀ := (T.indep C₀ hC₀).comp_embedding e₀.toEmbedding
  have hf₀_range : Set.range f₀ = (C₀ : Set (EuclideanSpace ℝ (Fin d))) := by
    ext y
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e₀ i).2, fun hy ↦ ⟨e₀.symm ⟨y, hy⟩, by simp [f₀]⟩⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := exists_ball_subset_simplex hf₀_ind
  set p_c := ∑ i : Fin (d + 1), ((d + 1 : ℝ)⁻¹) • f₀ i
  let allFacets : Finset (Finset (EuclideanSpace ℝ (Fin d))) := triangulationFacets T
  let allRidges : Finset (Finset (EuclideanSpace ℝ (Fin d))) :=
    T.cells.biUnion (fun C ↦ C.powersetCard (d - 1))
  let badFaces : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :=
    allFacets.image (fun F : Finset (EuclideanSpace ℝ (Fin d)) ↦
      affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) ∪
    allRidges.image (fun R : Finset (EuclideanSpace ℝ (Fin d)) ↦
      affineSpan ℝ (insert x (R : Set (EuclideanSpace ℝ (Fin d)))))
  have hbad_proper : ∀ H ∈ badFaces, H ≠ ⊤ := by
    intro H hH
    rcases Finset.mem_union.mp hH with hF | hR
    · rcases Finset.mem_image.mp hF with ⟨F, hF_mem, rfl⟩
      have hcard : F.card = d := by
        rcases mem_triangulationFacets_iff.mp hF_mem with ⟨C, _, hFC⟩
        exact (mem_cellFacets_iff.mp hFC).2
      intro htop
      have hfin : Module.finrank ℝ (vectorSpan ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) = d := by
        rw [← direction_affineSpan, htop, AffineSubspace.direction_top,
          finrank_top, finrank_euclideanSpace_fin]
      have hle := finrank_vectorSpan_le_of_card_le F (m := d - 1) (by omega)
      omega
    · rcases Finset.mem_image.mp hR with ⟨R, hR_mem, rfl⟩
      have hcard : R.card = d - 1 := by
        rcases Finset.mem_biUnion.mp hR_mem with ⟨C, _, hRC⟩
        exact (Finset.mem_powersetCard.mp hRC).2
      intro htop
      let R' : Finset (EuclideanSpace ℝ (Fin d)) := insert x R
      have hfin : Module.finrank ℝ (vectorSpan ℝ (R' : Set (EuclideanSpace ℝ (Fin d)))) = d := by
        have hcoe : (R' : Set (EuclideanSpace ℝ (Fin d))) =
            insert x (R : Set (EuclideanSpace ℝ (Fin d))) := Finset.coe_insert x R
        rw [hcoe, ← direction_affineSpan, htop, AffineSubspace.direction_top,
          finrank_top, finrank_euclideanSpace_fin]
      have hR'card : R'.card ≤ d - 1 + 1 := by
        have h1 : R'.card ≤ R.card + 1 := Finset.card_insert_le x R
        omega
      have hle := finrank_vectorSpan_le_of_card_le R' (m := d - 1) hR'card
      omega
  obtain ⟨p₀, hp₀_ball, hp₀_avoid⟩ := exists_mem_ball_notMem_biUnion_proper_affine p_c hr₀_pos
    badFaces hbad_proper
  have hp₀_in_S : p₀ ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    have h1 : p₀ ∈ convexHull ℝ (C₀ : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [← hf₀_range]; exact hr₀_sub hp₀_ball
    exact convexHull_mono (by exact_mod_cast T.subset_points C₀ hC₀) h1
  have hp₀_ball_S :
      ∃ r₁ > 0, Metric.ball p₀ r₁ ⊆ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball p₀ hp₀_ball
    refine ⟨r₁, hr₁_pos, fun y hy ↦ ?_⟩
    have h1 : y ∈ convexHull ℝ (C₀ : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [← hf₀_range]; exact hr₀_sub (hr₁_sub hy)
    exact convexHull_mono (by exact_mod_cast T.subset_points C₀ hC₀) h1
  have hp₀_pos : ∀ F ∈ Q, 0 < φ F p₀ := by
    intro F hF
    have hge : 0 ≤ φ F p₀ := (hQ_supp F hF).1.nonneg_of_mem hp₀_in_S
    refine lt_of_le_of_ne hge ?_
    intro h0
    rcases hp₀_ball_S with ⟨r₁, hr₁_pos, hr₁_sub⟩
    have hlin0 : (φ F).linear = 0 := by
      ext v
      by_cases hv : v = 0
      · simp [hv]
      · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let s : ℝ := r₁ / (2 * ‖v‖)
        have hs : 0 < s := by positivity
        have hplus : p₀ + s • v ∈ Metric.ball p₀ r₁ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt hs)]
          have : s * ‖v‖ = r₁ / 2 := by simp only [s]; field_simp [ne_of_gt hnorm]
          linarith
        have hminus : p₀ + (-s) • v ∈ Metric.ball p₀ r₁ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_neg, abs_of_pos hs]
          have : s * ‖v‖ = r₁ / 2 := by simp only [s]; field_simp [ne_of_gt hnorm]
          linarith
        have hp1 : 0 ≤ φ F (p₀ + s • v) := (hQ_supp F hF).1.nonneg_of_mem (hr₁_sub hplus)
        have hp2 : 0 ≤ φ F (p₀ + (-s) • v) := (hQ_supp F hF).1.nonneg_of_mem (hr₁_sub hminus)
        have hv1 : φ F (p₀ + s • v) = s * (φ F).linear v := by
          have := (φ F).map_vadd p₀ (s • v)
          rw [vadd_eq_add, vadd_eq_add, ← h0, add_zero, map_smul, smul_eq_mul, add_comm] at this
          exact this
        have hv2 : φ F (p₀ + (-s) • v) = -s * (φ F).linear v := by
          have := (φ F).map_vadd p₀ ((-s) • v)
          rw [vadd_eq_add, vadd_eq_add, ← h0, add_zero, map_smul, smul_eq_mul, add_comm] at this
          exact this
        have : (φ F).linear v = 0 := by nlinarith
        simpa using this
    exact (hQ_supp F hF).1.linear_ne_zero hlin0
  let seg : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • p₀ + t • x
  have hseg_cont : Continuous seg := by unfold seg; fun_prop
  let I : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | seg t ∈ convexHull ℝ (S : Set _)}
  have hI_compact : IsCompact I :=
    isCompact_Icc.inter_right ((S.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage hseg_cont)
  have hI_nonempty : I.Nonempty := ⟨0, ⟨⟨le_refl 0, by norm_num⟩, by simpa [seg] using hp₀_in_S⟩⟩
  obtain ⟨tstar, htstar_mem, htstar_max⟩ := hI_compact.exists_isMaxOn hI_nonempty continuousOn_id
  have htstar_pos : 0 < tstar := by
    rcases hp₀_ball_S with ⟨r₁, hr₁_pos, hr₁_sub⟩
    have hopen_seg : IsOpen (seg ⁻¹' Metric.ball p₀ r₁) := Metric.isOpen_ball.preimage hseg_cont
    have h0_mem : (0 : ℝ) ∈ seg ⁻¹' Metric.ball p₀ r₁ := by
      simp [seg, Metric.mem_ball_self hr₁_pos]
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_seg 0 h0_mem
    let t₁ := min (δ / 2) (1 / 2)
    have ht₁_pos : 0 < t₁ := lt_min (by linarith) (by norm_num)
    have ht₁_I : t₁ ∈ I := by
      refine ⟨⟨le_of_lt ht₁_pos, (min_le_right _ _).trans (by norm_num)⟩, hr₁_sub (hδ_sub ?_)⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact lt_of_lt_of_le ht₁_pos (htstar_max ht₁_I)
  have htstar_lt1 : tstar < 1 := by
    refine lt_of_le_of_ne htstar_mem.1.2 ?_
    intro h1
    have hseg1 : seg tstar = x := by simp [seg, h1]
    exact hx_notMem (hseg1 ▸ htstar_mem.2)
  set z := seg tstar
  have hz_union : z ∈ ⋃ C ∈ T.cells, convexHull ℝ (C : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [T.union_eq]; exact htstar_mem.2
  rcases Set.mem_iUnion₂.mp hz_union with ⟨C₁, hC₁, hz_C₁⟩
  have e₁ : Fin (d + 1) ≃ C₁ :=
    (Fintype.equivFinOfCardEq (by simpa using T.card_eq C₁ hC₁)).symm
  let f₁ : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ (e₁ i).1
  have hf₁_ind : AffineIndependent ℝ f₁ := (T.indep C₁ hC₁).comp_embedding e₁.toEmbedding
  have hf₁_range : Set.range f₁ = (C₁ : Set (EuclideanSpace ℝ (Fin d))) := by
    ext y
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e₁ i).2, fun hy ↦ ⟨e₁.symm ⟨y, hy⟩, by simp [f₁]⟩⟩
  have hz_f₁ : z ∈ convexHull ℝ (Set.range f₁) := by rwa [hf₁_range]
  have hge_f₁ : ∀ i : Fin (d + 1), 0 ≤ simplexFacetFunctional f₁ i z := by
    intro i
    rw [simplexFacetFunctional_apply]
    exact (mem_convexHull_simplex_iff_orientationDet_mul_nonneg hf₁_ind z).mp hz_f₁ i
  have hex_zero : ∃ i₁ : Fin (d + 1), simplexFacetFunctional f₁ i₁ z = 0 := by
    by_contra hall_pos
    push Not at hall_pos
    have hpos : ∀ i : Fin (d + 1), 0 < simplexFacetFunctional f₁ i z := fun i ↦
      lt_of_le_of_ne (hge_f₁ i) (Ne.symm (hall_pos i))
    have hopen : IsOpen (⋂ i : Fin (d + 1), {y | 0 < simplexFacetFunctional f₁ i y}) :=
      isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const (AffineMap.continuous_of_finiteDimensional _)
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen z (Set.mem_iInter.mpr hpos)
    have hopen_t : IsOpen (seg ⁻¹' Metric.ball z ε) := Metric.isOpen_ball.preimage hseg_cont
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_t tstar
      (Metric.mem_ball_self hε_pos)
    let t₂ := min (tstar + δ / 2) 1
    have ht₂_gt : tstar < t₂ := lt_min (by linarith) htstar_lt1
    have ht₂_ball : t₂ ∈ Metric.ball tstar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₂_gt)]
      have : t₂ ≤ tstar + δ / 2 := min_le_left _ _
      linarith
    have hseg₂_C₁ : seg t₂ ∈ convexHull ℝ (Set.range f₁) := by
      rw [mem_convexHull_simplex_iff_orientationDet_mul_nonneg hf₁_ind]
      intro i
      rw [← simplexFacetFunctional_apply]
      exact le_of_lt (Set.mem_iInter.mp (hε_sub (hδ_sub ht₂_ball)) i)
    have hseg₂_S : seg t₂ ∈ convexHull ℝ (S : Set _) := by
      rw [hf₁_range] at hseg₂_C₁
      exact convexHull_mono (by exact_mod_cast T.subset_points C₁ hC₁) hseg₂_C₁
    have ht₂_I : t₂ ∈ I := ⟨⟨le_of_lt (htstar_pos.trans ht₂_gt), min_le_right _ _⟩, hseg₂_S⟩
    have hle : t₂ ≤ tstar := htstar_max ht₂_I
    linarith
  rcases hex_zero with ⟨i₁, hi₁_zero⟩
  have hpos_other : ∀ j : Fin (d + 1), j ≠ i₁ → 0 < simplexFacetFunctional f₁ j z := by
    intro j hji
    refine lt_of_le_of_ne (hge_f₁ j) ?_
    intro hj_zero
    let R : Finset (EuclideanSpace ℝ (Fin d)) := (C₁.erase (f₁ i₁)).erase (f₁ j)
    have hR_sub : R ⊆ C₁ := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hne_ij : f₁ j ≠ f₁ i₁ := fun h ↦ hji (hf₁_ind.injective h)
    have hR_card : R.card = d - 1 := by
      have h1 : f₁ i₁ ∈ C₁ := (e₁ i₁).2
      have h2 : f₁ j ∈ C₁.erase (f₁ i₁) := Finset.mem_erase.mpr ⟨hne_ij, (e₁ j).2⟩
      rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, T.card_eq C₁ hC₁]
      omega
    have hR_mem : R ∈ allRidges :=
      Finset.mem_biUnion.mpr ⟨C₁, hC₁, Finset.mem_powersetCard.mpr ⟨hR_sub, hR_card⟩⟩
    have hz_affR : z ∈ affineSpan ℝ (R : Set (EuclideanSpace ℝ (Fin d))) := by
      have hdet₁ : orientationDet f₁ ≠ 0 :=
        (affineIndependent_iff_orientationDet_ne_zero f₁).mp hf₁_ind
      obtain ⟨hw1, hw_comb⟩ := barycentric_coords_eq_orientationDet_div hf₁_ind z
      set w := fun k ↦ orientationDet (Function.update f₁ k z) / orientationDet f₁
      have hwi : w i₁ = 0 := by
        have h0 : orientationDet (Function.update f₁ i₁ z) * orientationDet f₁ = 0 := by
          rw [← simplexFacetFunctional_apply]; exact hi₁_zero
        simp [w, (mul_eq_zero.mp h0).resolve_right hdet₁]
      have hwj : w j = 0 := by
        have h0 : orientationDet (Function.update f₁ j z) * orientationDet f₁ = 0 := by
          rw [← simplexFacetFunctional_apply]; exact hj_zero.symm
        simp [w, (mul_eq_zero.mp h0).resolve_right hdet₁]
      let K : Finset (Fin (d + 1)) := Finset.univ.filter (fun k ↦ k ≠ i₁ ∧ k ≠ j)
      have hK1 : ∑ k ∈ K, w k = 1 := by
        rw [← hw1]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
        have hcases : k = i₁ ∨ k = j := by
          by_contra h; push Not at h; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        rcases hcases with rfl | rfl
        · exact hwi
        · exact hwj
      have hKcomb : ∑ k ∈ K, w k • f₁ k = z := by
        rw [← hw_comb]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
        have hcases : k = i₁ ∨ k = j := by
          by_contra h; push Not at h; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        rcases hcases with rfl | rfl
        · simp [hwi]
        · simp [hwj]
      have hK_pos : ∀ k ∈ K, 0 ≤ w k := fun k _ ↦ by
        have hdet₁_sq : 0 < orientationDet f₁ ^ 2 := sq_pos_of_ne_zero hdet₁
        have hmul : 0 ≤ orientationDet (Function.update f₁ k z) * orientationDet f₁ := by
          rw [← simplexFacetFunctional_apply]; exact hge_f₁ k
        have heq : w k = (orientationDet (Function.update f₁ k z) * orientationDet f₁) /
            orientationDet f₁ ^ 2 := by
          simp only [w]; field_simp [hdet₁]
        rw [heq]; exact div_nonneg hmul (le_of_lt hdet₁_sq)
      have hz_convR : z ∈ convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin d))) := by
        have hcm : K.centerMass w f₁ = z := by
          rw [Finset.centerMass_eq_of_sum_1 _ _ hK1]; exact hKcomb
        rw [← hcm]
        refine Finset.centerMass_mem_convexHull K hK_pos (by linarith) fun k hk ↦ ?_
        rcases (Finset.mem_filter.mp hk).2 with ⟨hki, hkj⟩
        refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h ↦ hkj (hf₁_ind.injective h),
          Finset.mem_erase.mpr ⟨fun h ↦ hki (hf₁_ind.injective h), (e₁ k).2⟩⟩)
      exact convexHull_subset_affineSpan (𝕜 := ℝ) _ hz_convR
    let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
      affineSpan ℝ (insert x (R : Set (EuclideanSpace ℝ (Fin d))))
    have hzH : z ∈ H := affineSpan_mono ℝ (Set.subset_insert x _) hz_affR
    have hxH : x ∈ H := subset_affineSpan ℝ _ (Set.mem_insert x _)
    have hp₀H : p₀ ∈ H := by
      have h1t : (1 - tstar) ≠ 0 := sub_ne_zero.mpr (ne_of_gt htstar_lt1)
      have hdir : z -ᵥ x ∈ H.direction := AffineSubspace.vsub_mem_direction hzH hxH
      have hdir2 : (1 - tstar)⁻¹ • (z -ᵥ x) ∈ H.direction := H.direction.smul_mem _ hdir
      have heq : (1 - tstar)⁻¹ • (z -ᵥ x) +ᵥ x = p₀ := by
        have hz_def : z = (1 - tstar) • p₀ + tstar • x := rfl
        rw [vadd_eq_add, vsub_eq_sub, hz_def]
        have hsub : (1 - tstar) • p₀ + tstar • x - x = (1 - tstar) • (p₀ - x) := by
          ext k; simp; ring
        rw [hsub, smul_smul, inv_mul_cancel₀ h1t, one_smul, sub_add_cancel]
      rw [← heq]
      exact AffineSubspace.vadd_mem_of_mem_direction hdir2 hxH
    have hH_bad : H ∈ badFaces :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨R, hR_mem, rfl⟩)
    exact hp₀_avoid H hH_bad hp₀H
  let F : Finset (EuclideanSpace ℝ (Fin d)) := C₁.erase (f₁ i₁)
  have hF_cell : F ∈ cellFacets C₁ := by
    rw [mem_cellFacets_iff]
    refine ⟨Finset.erase_subset _ _, ?_⟩
    rw [Finset.card_erase_of_mem (e₁ i₁).2, T.card_eq C₁ hC₁]
    omega
  have hF_eq₁ : (F : Set (EuclideanSpace ℝ (Fin d))) = f₁ '' {k | k ≠ i₁} := by
    ext y
    simp only [F, Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hyC, hyne⟩
      refine ⟨e₁.symm ⟨y, hyC⟩, ?_, by simp [f₁]⟩
      intro heq
      apply hyne
      have : (⟨y, hyC⟩ : C₁) = e₁ i₁ := by rw [← heq, Equiv.apply_symm_apply]
      exact congrArg Subtype.val this
    · rintro ⟨k, hki, rfl⟩
      exact ⟨(e₁ k).2, fun h ↦ hki (hf₁_ind.injective h)⟩
  rcases hinterior C₁ hC₁ F hF_cell with hFQ | ⟨C₂, hC₂, hC₂_ne, hFC₂⟩
  · have hz_F : z ∈ convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [hF_eq₁]
      have hdet₁ : orientationDet f₁ ≠ 0 :=
        (affineIndependent_iff_orientationDet_ne_zero f₁).mp hf₁_ind
      have hdet₁_sq : 0 < orientationDet f₁ ^ 2 := sq_pos_of_ne_zero hdet₁
      obtain ⟨hw1, hw_comb⟩ := barycentric_coords_eq_orientationDet_div hf₁_ind z
      set w := fun k ↦ orientationDet (Function.update f₁ k z) / orientationDet f₁
      have hwi : w i₁ = 0 := by
        have h0 : orientationDet (Function.update f₁ i₁ z) * orientationDet f₁ = 0 := by
          rw [← simplexFacetFunctional_apply]; exact hi₁_zero
        simp [w, (mul_eq_zero.mp h0).resolve_right hdet₁]
      have hw0 : ∀ k, 0 ≤ w k := fun k ↦ by
        have hmul : 0 ≤ orientationDet (Function.update f₁ k z) * orientationDet f₁ := by
          rw [← simplexFacetFunctional_apply]; exact hge_f₁ k
        have heq : w k = (orientationDet (Function.update f₁ k z) * orientationDet f₁) /
            orientationDet f₁ ^ 2 := by
          simp only [w]; field_simp [hdet₁]
        rw [heq]; exact div_nonneg hmul (le_of_lt hdet₁_sq)
      let K := Finset.univ.filter (· ≠ i₁)
      have hK1 : ∑ k ∈ K, w k = 1 := by
        rw [← hw1]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
        have : k = i₁ := by simpa [K] using hk
        subst this; exact hwi
      have hKcomb : ∑ k ∈ K, w k • f₁ k = z := by
        rw [← hw_comb]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
        have : k = i₁ := by simpa [K] using hk
        subst this; simp [hwi]
      have hcm : K.centerMass w f₁ = z := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hK1]; exact hKcomb
      rw [← hcm]
      exact Finset.centerMass_mem_convexHull K (fun k _ ↦ hw0 k) (by linarith)
        (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2, rfl⟩)
    have hz_phi0 : φ F z = 0 := by
      rw [(hQ_supp F hFQ).2] at hz_F
      exact hz_F.2
    have hz_phi_pos : 0 < φ F z := by
      rw [show z = (1 - tstar) • p₀ + tstar • x from rfl, affineMap_line]
      have hp := hp₀_pos F hFQ
      have hxp := hx F hFQ
      have h1t : 0 < 1 - tstar := sub_pos.mpr htstar_lt1
      nlinarith
    linarith
  · have e₂ : Fin (d + 1) ≃ C₂ :=
      (Fintype.equivFinOfCardEq (by simpa using T.card_eq C₂ hC₂)).symm
    let f₂ : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ (e₂ i).1
    have hf₂_ind : AffineIndependent ℝ f₂ := (T.indep C₂ hC₂).comp_embedding e₂.toEmbedding
    have hf₂_range : Set.range f₂ = (C₂ : Set (EuclideanSpace ℝ (Fin d))) := by
      ext y
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e₂ i).2, fun hy ↦ ⟨e₂.symm ⟨y, hy⟩, by simp [f₂]⟩⟩
    have hFC₂_sub : F ⊆ C₂ := (mem_cellFacets_iff.mp hFC₂).1
    have hFC₂_card : F.card = d := (mem_cellFacets_iff.mp hFC₂).2
    have hdiff_card : (C₂ \ F).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFC₂_sub, T.card_eq C₂ hC₂, hFC₂_card]
      omega
    obtain ⟨u₂, hu₂_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hu₂_mem : u₂ ∈ C₂ \ F := by rw [hu₂_eq]; exact Finset.mem_singleton_self u₂
    have hu₂_C₂ : u₂ ∈ C₂ := (Finset.mem_sdiff.mp hu₂_mem).1
    let i₂ : Fin (d + 1) := e₂.symm ⟨u₂, hu₂_C₂⟩
    have hf₂_i₂ : f₂ i₂ = u₂ := by simp [f₂, i₂]
    have hF_eq₂ : (F : Set (EuclideanSpace ℝ (Fin d))) = f₂ '' {k | k ≠ i₂} := by
      ext y
      simp only [Finset.mem_coe, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · intro hyF
        refine ⟨e₂.symm ⟨y, hFC₂_sub hyF⟩, ?_, by simp [f₂]⟩
        intro heq
        have hyu : y = u₂ := by
          have : (⟨y, hFC₂_sub hyF⟩ : C₂) = e₂ i₂ := by rw [← heq, Equiv.apply_symm_apply]
          exact (congrArg Subtype.val this).trans hf₂_i₂
        exact (Finset.mem_sdiff.mp hu₂_mem).2 (hyu ▸ hyF)
      · rintro ⟨k, hki, rfl⟩
        by_contra hnotF
        have hmem : f₂ k ∈ C₂ \ F := Finset.mem_sdiff.mpr ⟨(e₂ k).2, hnotF⟩
        rw [hu₂_eq, Finset.mem_singleton] at hmem
        exact hki (hf₂_ind.injective (hmem.trans hf₂_i₂.symm))
    have hC₁C₂_inter : C₁ ∩ C₂ = F := by
      refine Finset.Subset.antisymm ?_ (Finset.subset_inter (Finset.erase_subset _ _) hFC₂_sub)
      intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hy₁, hy₂⟩
      by_contra hnotF
      have hmem : y ∈ C₂ \ F := Finset.mem_sdiff.mpr ⟨hy₂, hnotF⟩
      rw [hu₂_eq, Finset.mem_singleton] at hmem
      have hsub : C₂ ⊆ C₁ := by
        intro w hw
        by_cases hwF : w ∈ F
        · exact Finset.erase_subset _ _ hwF
        · have hwm : w ∈ C₂ \ F := Finset.mem_sdiff.mpr ⟨hw, hwF⟩
          rw [hu₂_eq, Finset.mem_singleton] at hwm
          exact hwm ▸ hmem ▸ hy₁
      exact hC₂_ne (Finset.eq_of_subset_of_card_le hsub
        (by rw [T.card_eq C₁ hC₁, T.card_eq C₂ hC₂]))
    have hinter_eq : convexHull ℝ (Set.range f₁) ∩ convexHull ℝ (Set.range f₂) =
        convexHull ℝ (f₁ '' {k | k ≠ i₁}) := by
      rw [hf₁_range, hf₂_range, T.inter_eq C₁ hC₁ C₂ hC₂, hC₁C₂_inter, hF_eq₁]
    obtain ⟨ε, hε_pos, hε_sub⟩ := mem_interior_union_adjacent_simplices hf₁_ind hf₂_ind
      (hF_eq₁.symm.trans hF_eq₂) hinter_eq hi₁_zero hpos_other
    have hopen_t : IsOpen (seg ⁻¹' Metric.ball z ε) := Metric.isOpen_ball.preimage hseg_cont
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_t tstar
      (Metric.mem_ball_self hε_pos)
    let t₂ := min (tstar + δ / 2) 1
    have ht₂_gt : tstar < t₂ := lt_min (by linarith) htstar_lt1
    have ht₂_ball : t₂ ∈ Metric.ball tstar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₂_gt)]
      have : t₂ ≤ tstar + δ / 2 := min_le_left _ _
      linarith
    have hseg₂_S : seg t₂ ∈ convexHull ℝ (S : Set _) := by
      rcases hε_sub (hδ_sub ht₂_ball) with h1 | h2
      · rw [hf₁_range] at h1
        exact convexHull_mono (by exact_mod_cast T.subset_points C₁ hC₁) h1
      · rw [hf₂_range] at h2
        exact convexHull_mono (by exact_mod_cast T.subset_points C₂ hC₂) h2
    have ht₂_I : t₂ ∈ I := ⟨⟨le_of_lt (htstar_pos.trans ht₂_gt), min_le_right _ _⟩, hseg₂_S⟩
    have hle : t₂ ≤ tstar := htstar_max ht₂_I
    linarith

end HRepresentation

end Papers.arxiv_1206_7067

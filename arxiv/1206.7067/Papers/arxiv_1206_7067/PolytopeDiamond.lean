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
public import Papers.arxiv_1206_7067.PolytopeHRep
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ridge-Diamond Property for Full-Dimensional Simplicial Polytopes

This module proves the **diamond / two-facets-per-ridge property**
(`card_facets_containing_ridge_eq_two`): in any full-dimensional simplicial `d`-polytope
`conv(S)` (`d ≥ 1`) in general position whose facets `Q` cut out `conv(S)`, every `(d - 2)`-ridge
`R` (`|R| = d - 1`) of a facet `F₀ ∈ Q` is contained in **exactly two** facets of `Q`.
-/

public section

namespace Papers.arxiv_1206_7067

open Set Finset
open scoped Matrix

/-- Under general position, if a `d`-element subset `F ⊆ S` is supported by a hyperplane
`{x | φ x = 0}`, then every vertex `v ∈ S` with `φ v = 0` belongs to `F`. -/
theorem mem_facet_of_generalPosition_of_eq_zero {d : ℕ}
    {S F : Finset (EuclideanSpace ℝ (Fin d))} (hgp : IsGeneralPosition S)
    (hFS : F ⊆ S) (hFcard : F.card = d)
    {φ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ} (hφ_lin : φ.linear ≠ 0)
    (hφF : ∀ y ∈ F, φ y = 0) {v : EuclideanSpace ℝ (Fin d)} (hvS : v ∈ S) (hφv : φ v = 0) :
    v ∈ F := by
  classical
  by_contra hvF
  let C : Finset (EuclideanSpace ℝ (Fin d)) := insert v F
  have hCS : C ⊆ S := Finset.insert_subset_iff.mpr ⟨hvS, hFS⟩
  have hCcard : C.card = d + 1 := by rw [Finset.card_insert_of_notMem hvF, hFcard]
  have hCind : AffineIndependent ℝ ((↑) : C → EuclideanSpace ℝ (Fin d)) :=
    (isGeneralPosition_iff_subset_card S).mp hgp C hCS hCcard
  have e : Fin (d + 1) ≃ C := (Fintype.equivFinOfCardEq (by simpa using hCcard)).symm
  let f : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ (e i).1
  have hf_ind : AffineIndependent ℝ f := hCind.comp_embedding e.toEmbedding
  have hφ_all : ∀ x : EuclideanSpace ℝ (Fin d), φ x = 0 := by
    intro x
    obtain ⟨hw1, hw_comb⟩ := barycentric_coords_eq_orientationDet_div hf_ind x
    rw [← hw_comb, affineMap_sum_smul _ _ _ _ hw1]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : f i ∈ insert v F := (e i).2
    rcases Finset.mem_insert.mp hi with hvi | hFi
    · rw [hvi, hφv, mul_zero]
    · rw [hφF _ hFi, mul_zero]
  apply hφ_lin
  ext x
  have h := φ.map_vadd (0 : EuclideanSpace ℝ (Fin d)) x
  rw [vadd_eq_add, vadd_eq_add, add_zero, hφ_all x, hφ_all 0, add_zero] at h
  simpa using h.symm

/-- For a full-dimensional simplex `C₀ ⊆ S` (`|C₀| = d + 1`) in general position, its barycenter
satisfies `φ (finsetBarycenter C₀) > 0` for every supporting hyperplane `φ` of `conv(S)`. -/
theorem supporting_pos_at_simplex_barycenter {d : ℕ}
    {S C₀ : Finset (EuclideanSpace ℝ (Fin d))} (hgp : IsGeneralPosition S)
    (hC₀S : C₀ ⊆ S) (hC₀card : C₀.card = d + 1)
    {φ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}
    (hsupp : IsSupportingHyperplane (convexHull ℝ (S : Set _)) φ) :
    0 < φ (finsetBarycenter C₀) := by
  classical
  have hne : C₀.Nonempty := Finset.card_pos.mp (by omega)
  have hu₀_mem : finsetBarycenter C₀ ∈ convexHull ℝ (S : Set _) :=
    convexHull_mono (by exact_mod_cast hC₀S) (finsetBarycenter_mem_convexHull hne)
  have hge : 0 ≤ φ (finsetBarycenter C₀) := hsupp.nonneg_of_mem hu₀_mem
  refine lt_of_le_of_ne hge ?_
  intro h0
  have hcard_pos : (0 : ℝ) < (C₀.card : ℝ) := by rw [hC₀card]; positivity
  rw [affineMap_finsetBarycenter φ hne] at h0
  have hzero_all : ∀ v ∈ C₀, φ v = 0 := by
    intro v hv
    have hnonneg : ∀ y ∈ C₀, 0 ≤ (C₀.card : ℝ)⁻¹ * φ y := fun y hy ↦
      mul_nonneg (inv_nonneg.mpr (le_of_lt hcard_pos))
        (hsupp.nonneg_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hC₀S hy))))
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0.symm v hv
    exact (mul_eq_zero.mp hterm).resolve_left (inv_ne_zero (ne_of_gt hcard_pos))
  have hC₀ind : AffineIndependent ℝ ((↑) : C₀ → EuclideanSpace ℝ (Fin d)) :=
    (isGeneralPosition_iff_subset_card S).mp hgp C₀ hC₀S hC₀card
  have e : Fin (d + 1) ≃ C₀ := (Fintype.equivFinOfCardEq (by simpa using hC₀card)).symm
  let f : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ (e i).1
  have hf_ind : AffineIndependent ℝ f := hC₀ind.comp_embedding e.toEmbedding
  have hφ_all : ∀ x : EuclideanSpace ℝ (Fin d), φ x = 0 := by
    intro x
    obtain ⟨hw1, hw_comb⟩ := barycentric_coords_eq_orientationDet_div hf_ind x
    rw [← hw_comb, affineMap_sum_smul _ _ _ _ hw1]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hzero_all (f i) (e i).2, mul_zero]
  apply hsupp.linear_ne_zero
  ext x
  have h := φ.map_vadd (0 : EuclideanSpace ℝ (Fin d)) x
  rw [vadd_eq_add, vadd_eq_add, add_zero, hφ_all x, hφ_all 0, add_zero] at h
  simpa using h.symm

/-- **Diamond / Two-Facets-Per-Ridge Theorem**:
Let `S ⊂ ℝ^d` (`d ≥ 1`) be a finite pointset in general position containing at least `d + 1`
points, and let `Q` be a set of `d`-element facets cutting out `conv(S)` via supporting
hyperplanes `φ`. Then every `(d - 1)`-element ridge `R ⊆ F₀` (`F₀ ∈ Q`) is contained in
**exactly two** facets of `Q`. -/
theorem card_facets_containing_ridge_eq_two {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hgp : IsGeneralPosition S)
    (hS_card : d + 1 ≤ S.card)
    (Q : Finset (Finset (EuclideanSpace ℝ (Fin d))))
    (φ : Finset (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ))
    (hQ_sub : ∀ F ∈ Q, F ⊆ S ∧ F.card = d)
    (hQ_supp : ∀ F ∈ Q, IsSupportingHyperplane (convexHull ℝ (S : Set _)) (φ F) ∧
      convexHull ℝ (F : Set _) = {x ∈ convexHull ℝ (S : Set _) | φ F x = 0})
    (hQ_hrep : ∀ x : EuclideanSpace ℝ (Fin d),
      x ∈ convexHull ℝ (S : Set _) ↔ ∀ F ∈ Q, 0 ≤ φ F x)
    {F₀ R : Finset (EuclideanSpace ℝ (Fin d))} (hF₀ : F₀ ∈ Q)
    (hRF₀ : R ⊆ F₀) (hRcard : R.card = d - 1) :
    (Q.filter (fun F ↦ R ⊆ F)).card = 2 := by
  classical
  obtain ⟨C₀, hC₀S, hC₀card⟩ := Finset.exists_subset_card_eq hS_card
  set Q_R : Finset (Finset (EuclideanSpace ℝ (Fin d))) := Q.filter (fun F ↦ R ⊆ F)
  have hF₀_QR : F₀ ∈ Q_R := Finset.mem_filter.mpr ⟨hF₀, hRF₀⟩
  have hφ_van : ∀ F ∈ Q, ∀ v ∈ F, φ F v = 0 := by
    intro F hF v hv
    have hv_mem : v ∈ convexHull ℝ (F : Set _) := subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
    rw [(hQ_supp F hF).2] at hv_mem
    exact hv_mem.2
  have hφ_pos_off : ∀ F ∈ Q, ∀ v ∈ S, v ∉ F → 0 < φ F v := by
    intro F hF v hvS hvF
    have hge : 0 ≤ φ F v :=
      (hQ_supp F hF).1.nonneg_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.mpr hvS))
    refine lt_of_le_of_ne hge ?_
    intro h0
    exact hvF (mem_facet_of_generalPosition_of_eq_zero hgp (hQ_sub F hF).1 (hQ_sub F hF).2
      (hQ_supp F hF).1.linear_ne_zero (hφ_van F hF) hvS h0.symm)
  -- Split `d = 1` vs `d ≥ 2`.
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hRempty : R = ∅ := Finset.card_eq_zero.mp hRcard
    have hQR_eq : Q_R = Q := by
      ext F; simp [Q_R, hRempty]
    rw [hQR_eq]
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let coord : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ p ⟨0, by omega⟩
    have hcoord_inj : Function.Injective coord := by
      intro x y h
      ext k
      have hk : k = ⟨0, by omega⟩ := Fin.eq_zero k
      simpa [coord, hk] using h
    obtain ⟨vmin, hvmin_S, hvmin_le⟩ := Finset.exists_min_image S coord hSne
    obtain ⟨vmax, hvmax_S, hvmax_ge⟩ := Finset.exists_max_image S coord hSne
    have hvmin_lt_vmax : coord vmin < coord vmax := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hne_c : coord a ≠ coord b := fun h ↦ hab (hcoord_inj h)
      have ha_ge := hvmin_le a ha
      have ha_le := hvmax_ge a ha
      have hb_ge := hvmin_le b hb
      have hb_le := hvmax_ge b hb
      rcases lt_or_gt_of_ne hne_c with h | h <;> linarith
    have hvmin_ne_vmax : vmin ≠ vmax := fun h ↦ ne_of_lt hvmin_lt_vmax (congrArg coord h)
    have hQ_sub_pair : Q ⊆ {{vmin}, {vmax}} := by
      intro F hF
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hQ_sub F hF).2
      have hvS : v ∈ S := (hQ_sub {v} hF).1 (Finset.mem_singleton_self v)
      have hmin_le := hvmin_le v hvS
      have hmax_ge := hvmax_ge v hvS
      by_cases h1 : v = vmin
      · subst h1; simp
      · by_cases h2 : v = vmax
        · subst h2; simp
        · exfalso
          have hlt1 : coord vmin < coord v :=
            lt_of_le_of_ne hmin_le (fun h ↦ h1 (hcoord_inj h.symm))
          have hlt2 : coord v < coord vmax :=
            lt_of_le_of_ne hmax_ge (fun h ↦ h2 (hcoord_inj h))
          let t : ℝ := (coord v - coord vmin) / (coord vmax - coord vmin)
          have ht0 : 0 < t := div_pos (by linarith) (by linarith)
          have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          have hv_eq : v = (1 - t) • vmin + t • vmax := by
            apply hcoord_inj
            have hdenom : vmax.ofLp ⟨0, by omega⟩ - vmin.ofLp ⟨0, by omega⟩ ≠ 0 :=
              ne_of_gt (sub_pos.mpr hvmin_lt_vmax)
            simp only [coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
            field_simp [hdenom]
            ring
          have hφv0 : φ {v} ((1 - t) • vmin + t • vmax) = 0 := by
            rw [← hv_eq]
            exact hφ_van {v} hF v (Finset.mem_singleton_self v)
          rw [affineMap_line] at hφv0
          have hpos1 : 0 < φ {v} vmin := hφ_pos_off {v} hF vmin hvmin_S (by simpa using Ne.symm h1)
          have hpos2 : 0 < φ {v} vmax := hφ_pos_off {v} hF vmax hvmax_S (by simpa using Ne.symm h2)
          nlinarith
    have hsum_coord : ∀ (w : EuclideanSpace ℝ (Fin 1) → ℝ),
        coord (∑ p ∈ S, w p • p) = ∑ p ∈ S, w p * coord p := by
      intro w
      change (∑ p ∈ S, w p • p) ⟨0, by omega⟩ = ∑ p ∈ S, w p * p ⟨0, by omega⟩
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    have hvmin_mem : {vmin} ∈ Q := by
      by_contra hnot
      let y : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • vmin - vmax
      have hy_notS : y ∉ convexHull ℝ (S : Set _) := by
        intro hy
        rw [Finset.mem_convexHull] at hy
        rcases hy with ⟨w, hw0, hw1, hcm⟩
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
        simp only [id_eq] at hcm
        have hcy : coord y = ∑ p ∈ S, w p * coord p := by
          rw [← hcm, hsum_coord]
        have hge : coord vmin ≤ ∑ p ∈ S, w p * coord p := by
          calc
            coord vmin = (∑ p ∈ S, w p) * coord vmin := by rw [hw1, one_mul]
            _ = ∑ p ∈ S, w p * coord vmin := Finset.sum_mul _ _ _
            _ ≤ ∑ p ∈ S, w p * coord p :=
                Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hvmin_le p hp) (hw0 p hp)
        have hcy_lt : coord y < coord vmin := by
          simp only [coord, y, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          linarith
        linarith
      have hy_hrep : ∀ F ∈ Q, 0 ≤ φ F y := by
        intro F hF
        have hF_eq : F = {vmax} := by
          rcases Finset.mem_insert.mp (hQ_sub_pair hF) with rfl | h
          · exact (hnot hF).elim
          · exact Finset.mem_singleton.mp h
        subst hF_eq
        have hy_line : y = (1 - (-1 : ℝ)) • vmin + (-1 : ℝ) • vmax := by
          ext k; simp [y]; ring
        rw [hy_line, affineMap_line, hφ_van {vmax} hF vmax (Finset.mem_singleton_self vmax)]
        have hpos := hφ_pos_off {vmax} hF vmin hvmin_S (by simpa using hvmin_ne_vmax)
        linarith
      exact hy_notS ((hQ_hrep y).mpr hy_hrep)
    have hvmax_mem : {vmax} ∈ Q := by
      by_contra hnot
      let y : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • vmax - vmin
      have hy_notS : y ∉ convexHull ℝ (S : Set _) := by
        intro hy
        rw [Finset.mem_convexHull] at hy
        rcases hy with ⟨w, hw0, hw1, hcm⟩
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
        simp only [id_eq] at hcm
        have hcy : coord y = ∑ p ∈ S, w p * coord p := by
          rw [← hcm, hsum_coord]
        have hle : ∑ p ∈ S, w p * coord p ≤ coord vmax := by
          calc
            ∑ p ∈ S, w p * coord p ≤ ∑ p ∈ S, w p * coord vmax :=
                Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hvmax_ge p hp) (hw0 p hp)
            _ = (∑ p ∈ S, w p) * coord vmax := (Finset.sum_mul _ _ _).symm
            _ = coord vmax := by rw [hw1, one_mul]
        have hcy_gt : coord vmax < coord y := by
          simp only [coord, y, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          linarith
        linarith
      have hy_hrep : ∀ F ∈ Q, 0 ≤ φ F y := by
        intro F hF
        have hF_eq : F = {vmin} := by
          rcases Finset.mem_insert.mp (hQ_sub_pair hF) with h | h
          · exact h
          · rw [Finset.mem_singleton.mp h] at hF; exact (hnot hF).elim
        subst hF_eq
        have hy_line : y = (1 - (-1 : ℝ)) • vmax + (-1 : ℝ) • vmin := by
          ext k; simp [y]; ring
        rw [hy_line, affineMap_line, hφ_van {vmin} hF vmin (Finset.mem_singleton_self vmin)]
        have hpos := hφ_pos_off {vmin} hF vmax hvmax_S (by simpa using hvmin_ne_vmax.symm)
        linarith
      exact hy_notS ((hQ_hrep y).mpr hy_hrep)
    have hQ_eq : Q = {{vmin}, {vmax}} :=
      Finset.Subset.antisymm hQ_sub_pair (by
        intro F hF
        rcases Finset.mem_insert.mp hF with rfl | h
        · exact hvmin_mem
        · rw [Finset.mem_singleton.mp h]; exact hvmax_mem)
    rw [hQ_eq, Finset.card_pair]
    intro h
    exact hvmin_ne_vmax (Finset.singleton_injective h)
  · -- Case `d ≥ 2`: `R.card = d - 1 ≥ 1`
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    have hRcard_pos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr hRne.card_pos
    let m : EuclideanSpace ℝ (Fin d) := finsetBarycenter R
    let u₀ : EuclideanSpace ℝ (Fin d) := finsetBarycenter C₀
    have hm_affR : m ∈ affineSpan ℝ (R : Set (EuclideanSpace ℝ (Fin d))) :=
      convexHull_subset_affineSpan (𝕜 := ℝ) _ (finsetBarycenter_mem_convexHull hRne)
    have hφm_zero : ∀ F ∈ Q_R, φ F m = 0 := by
      intro F hF
      rcases Finset.mem_filter.mp hF with ⟨hFQ, hRF⟩
      rw [affineMap_finsetBarycenter (φ F) hRne]
      exact Finset.sum_eq_zero fun r hr ↦ by rw [hφ_van F hFQ r (hRF hr), mul_zero]
    have hφm_pos : ∀ F ∈ Q, F ∉ Q_R → 0 < φ F m := by
      intro F hFQ hnotQR
      have hnotSub : ¬ R ⊆ F := fun hsub ↦ hnotQR (Finset.mem_filter.mpr ⟨hFQ, hsub⟩)
      obtain ⟨r₀, hr₀R, hr₀notF⟩ := Finset.not_subset.mp hnotSub
      rw [affineMap_finsetBarycenter (φ F) hRne]
      have hRS : R ⊆ S := hRF₀.trans (hQ_sub F₀ hF₀).1
      have hnonneg : ∀ r ∈ R, 0 ≤ (R.card : ℝ)⁻¹ * φ F r := fun r hr ↦
        mul_nonneg (inv_nonneg.mpr (le_of_lt hRcard_pos))
          ((hQ_supp F hFQ).1.nonneg_of_mem
            (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hRS hr))))
      have hpos_r₀ : 0 < (R.card : ℝ)⁻¹ * φ F r₀ :=
        mul_pos (inv_pos.mpr hRcard_pos) (hφ_pos_off F hFQ r₀ (hRS hr₀R) hr₀notF)
      exact Finset.sum_pos' hnonneg ⟨r₀, hr₀R, hpos_r₀⟩
    have hφu₀_pos : ∀ F ∈ Q, 0 < φ F u₀ := fun F hF ↦
      supporting_pos_at_simplex_barycenter hgp hC₀S hC₀card (hQ_supp F hF).1
    let V_R : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      vectorSpan ℝ (R : Set (EuclideanSpace ℝ (Fin d)))
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := V_R ⊔ Submodule.span ℝ {u₀ - m}
    have hF_ind_of_mem : ∀ F ∈ Q,
        AffineIndependent ℝ ((↑) : F → EuclideanSpace ℝ (Fin d)) := by
      intro F hFQ
      have hne_sdiff : (S \ F).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr (hQ_sub F hFQ).1,
          (hQ_sub F hFQ).2]
        omega
      obtain ⟨x₀, hx₀⟩ := hne_sdiff
      let C₁ := insert x₀ F
      have hC₁S : C₁ ⊆ S :=
        Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hx₀).1, (hQ_sub F hFQ).1⟩
      have hC₁card : C₁.card = d + 1 := by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx₀).2, (hQ_sub F hFQ).2]
      have hC₁ind := (isGeneralPosition_iff_subset_card S).mp hgp C₁ hC₁S hC₁card
      let emb : F ↪ C₁ := ⟨fun p ↦ ⟨p.1, Finset.mem_insert_of_mem p.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : C₁ → _) h)⟩
      exact hC₁ind.comp_embedding emb
    have hR_ind : AffineIndependent ℝ ((↑) : R → EuclideanSpace ℝ (Fin d)) := by
      let emb : R ↪ F₀ := ⟨fun p ↦ ⟨p.1, hRF₀ p.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : F₀ → _) h)⟩
      exact (hF_ind_of_mem F₀ hF₀).comp_embedding emb
    have hfin_VR : Module.finrank ℝ V_R = d - 2 := by
      have hcardR : Fintype.card R = (d - 2) + 1 := by
        simp only [Fintype.card_coe, hRcard]; omega
      have hrange : Set.range ((↑) : R → EuclideanSpace ℝ (Fin d)) = (R : Set _) :=
        Subtype.range_coe
      have h1 := (affineIndependent_iff_finrank_vectorSpan_eq ℝ
        ((↑) : R → EuclideanSpace ℝ (Fin d)) hcardR).mp hR_ind
      have hV : V_R = vectorSpan ℝ (Set.range ((↑) : R → EuclideanSpace ℝ (Fin d))) := by
        dsimp only [V_R]; rw [hrange]
      rw [hV]
      exact h1
    have hφ_lin_VR : ∀ F ∈ Q_R, ∀ v ∈ V_R, (φ F).linear v = 0 := by
      intro F hF v hv
      have hFQ : F ∈ Q := (Finset.mem_filter.mp hF).1
      have hRF : R ⊆ F := (Finset.mem_filter.mp hF).2
      have hle : vectorSpan ℝ (R : Set (EuclideanSpace ℝ (Fin d))) ≤
          LinearMap.ker (φ F).linear := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        change (φ F).linear (x -ᵥ y) = 0
        have hmap := (φ F).map_vadd y (x -ᵥ y)
        rw [vsub_vadd, vadd_eq_add, hφ_van F hFQ x (hRF hx), hφ_van F hFQ y (hRF hy),
          add_zero] at hmap
        exact hmap.symm
      exact hle hv
    have hu₀m_notVR : u₀ - m ∉ V_R := by
      intro hmem
      have h0 := hφ_lin_VR F₀ hF₀_QR (u₀ - m) hmem
      have hmap := (φ F₀).map_vadd m (u₀ - m)
      rw [vadd_eq_add, vadd_eq_add, sub_add_cancel, h0, zero_add, hφm_zero F₀ hF₀_QR] at hmap
      linarith [hφu₀_pos F₀ hF₀]
    have hfin_W : Module.finrank ℝ W = d - 1 := by
      have hdisj : Disjoint V_R (Submodule.span ℝ {u₀ - m}) := by
        rw [Submodule.disjoint_span_singleton]
        intro ha
        exact (hu₀m_notVR ha).elim
      have hspan1 : Module.finrank ℝ (Submodule.span ℝ {u₀ - m}) = 1 :=
        finrank_span_singleton (fun h ↦ hu₀m_notVR (h.symm ▸ V_R.zero_mem))
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq V_R (Submodule.span ℝ {u₀ - m})
      rw [hdisj.eq_bot, finrank_bot, add_zero, hfin_VR, hspan1] at hadd
      change Module.finrank ℝ W = d - 2 + 1 at hadd
      omega
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank ℝ W = d := by
        rw [htop, finrank_top, finrank_euclideanSpace_fin]
      omega
    obtain ⟨w, hw_notW⟩ : ∃ w : EuclideanSpace ℝ (Fin d), w ∉ W := by
      by_contra hall; push Not at hall
      exact hW_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
    have hW_sup_w_top : W ⊔ Submodule.span ℝ {w} = ⊤ := by
      have hdisj : Disjoint W (Submodule.span ℝ {w}) := by
        rw [Submodule.disjoint_span_singleton]
        intro ha
        exact (hw_notW ha).elim
      have hspan1 : Module.finrank ℝ (Submodule.span ℝ {w}) = 1 :=
        finrank_span_singleton (fun h ↦ hw_notW (h.symm ▸ W.zero_mem))
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {w})
      rw [hdisj.eq_bot, finrank_bot, add_zero, hfin_W, hspan1] at hadd
      exact Submodule.eq_top_of_finrank_eq (by rw [finrank_euclideanSpace_fin]; omega)
    have hdecomp : ∀ z : EuclideanSpace ℝ (Fin d),
        ∃ r ∈ V_R, ∃ a b : ℝ, z = r + a • (u₀ - m) + b • w := by
      intro z
      have hz : z ∈ W ⊔ Submodule.span ℝ {w} := by rw [hW_sup_w_top]; trivial
      rcases Submodule.mem_sup.mp hz with ⟨y, hyW, bw, hbw, rfl⟩
      rcases Submodule.mem_sup.mp hyW with ⟨r, hrV, au, hau, rfl⟩
      rcases Submodule.mem_span_singleton.mp hau with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hbw with ⟨b, rfl⟩
      exact ⟨r, hrV, a, b, rfl⟩
    let α : Finset (EuclideanSpace ℝ (Fin d)) → ℝ := fun F ↦ (φ F).linear w / φ F u₀
    have hφ_u₀m : ∀ F ∈ Q_R, (φ F).linear (u₀ - m) = φ F u₀ := by
      intro F hF
      have hmap := (φ F).map_vadd m (u₀ - m)
      rw [vadd_eq_add, vadd_eq_add, sub_add_cancel, hφm_zero F hF, add_zero] at hmap
      exact hmap.symm
    -- Step A: `Q_R.card ≤ 2` via strict extremality of `α F` on `Q_R`.
    have hstrict_ext : ∀ F ∈ Q_R,
        (∀ F' ∈ Q_R, F' ≠ F → α F < α F') ∨ (∀ F' ∈ Q_R, F' ≠ F → α F' < α F) := by
      intro F hF
      have hFQ : F ∈ Q := (Finset.mem_filter.mp hF).1
      have hRF : R ⊆ F := (Finset.mem_filter.mp hF).2
      have hFne : F.Nonempty := Finset.card_pos.mp (by rw [(hQ_sub F hFQ).2]; omega)
      have hFcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
      let cF : EuclideanSpace ℝ (Fin d) := finsetBarycenter F
      have hφ_cF_zero : φ F cF = 0 := by
        rw [affineMap_finsetBarycenter (φ F) hFne]
        exact Finset.sum_eq_zero fun v hv ↦ by rw [hφ_van F hFQ v hv, mul_zero]
      have hφ_cF_pos : ∀ F' ∈ Q_R, F' ≠ F → 0 < φ F' cF := by
        intro F' hF' hne
        have hF'Q : F' ∈ Q := (Finset.mem_filter.mp hF').1
        have hnotSub : ¬ F ⊆ F' := fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub
          (by rw [(hQ_sub F hFQ).2, (hQ_sub F' hF'Q).2])).symm
        obtain ⟨v₀, hv₀F, hv₀notF'⟩ := Finset.not_subset.mp hnotSub
        rw [affineMap_finsetBarycenter (φ F') hFne]
        have hnonneg : ∀ v ∈ F, 0 ≤ (F.card : ℝ)⁻¹ * φ F' v := fun v hv ↦
          mul_nonneg (inv_nonneg.mpr (le_of_lt hFcard_pos))
            ((hQ_supp F' hF'Q).1.nonneg_of_mem
              (subset_convexHull ℝ _ (Finset.mem_coe.mpr ((hQ_sub F hFQ).1 hv))))
        exact Finset.sum_pos' hnonneg ⟨v₀, hv₀F,
          mul_pos (inv_pos.mpr hFcard_pos)
            (hφ_pos_off F' hF'Q v₀ ((hQ_sub F hFQ).1 hv₀F) hv₀notF')⟩
      obtain ⟨r, hrV, a, b, hcm_eq⟩ := hdecomp (cF - m)
      have heval_cF : ∀ F' ∈ Q_R, φ F' cF = φ F' u₀ * (a + b * α F') := by
        intro F' hF'
        have hF'Q := (Finset.mem_filter.mp hF').1
        have hmap := (φ F').map_vadd m (cF - m)
        rw [vadd_eq_add, vadd_eq_add, sub_add_cancel, hφm_zero F' hF', add_zero] at hmap
        rw [hmap, hcm_eq, map_add, map_add, map_smul, map_smul,
          hφ_lin_VR F' hF' r hrV, zero_add, hφ_u₀m F' hF', smul_eq_mul, smul_eq_mul]
        have hu := ne_of_gt (hφu₀_pos F' hF'Q)
        simp only [α]
        field_simp [hu]
      have hab0 : a + b * α F = 0 := by
        have h := heval_cF F hF
        rw [hφ_cF_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt (hφu₀_pos F hFQ))
      have hb_ne : b ≠ 0 := by
        intro hb0
        have ha0 : a = 0 := by
          rw [hb0, zero_mul, add_zero] at hab0
          exact hab0
        have hcF_m_VR : cF - m ∈ V_R := by
          rw [hcm_eq, ha0, hb0, zero_smul, zero_smul, add_zero, add_zero]
          exact hrV
        have hdiff_card : (F \ R).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRF, (hQ_sub F hFQ).2, hRcard]; omega
        obtain ⟨vF, hvF_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have hvF_mem : vF ∈ F \ R := by rw [hvF_eq]; exact Finset.mem_singleton_self vF
        have hF_ind := hF_ind_of_mem F hFQ
        have hvF_affR : vF ∈ affineSpan ℝ (R : Set (EuclideanSpace ℝ (Fin d))) := by
          have hsum_F : ∑ v ∈ F, v = vF + ∑ r ∈ R, r := by
            have hF_ins : F = insert vF R := by
              ext y
              by_cases hyR : y ∈ R
              · simp [hyR, hRF hyR]
              · simp only [Finset.mem_insert, hyR, or_false]
                constructor
                · intro hyF
                  have : y ∈ F \ R := Finset.mem_sdiff.mpr ⟨hyF, hyR⟩
                  rw [hvF_eq, Finset.mem_singleton] at this; exact this
                · rintro rfl; exact (Finset.mem_sdiff.mp hvF_mem).1
            rw [hF_ins, Finset.sum_insert (Finset.mem_sdiff.mp hvF_mem).2]
          have hveq : vF = (d : ℝ) • (cF - m) + m := by
            have hFcard_r : (F.card : ℝ) = d := by exact_mod_cast (hQ_sub F hFQ).2
            have hRcard_r : (R.card : ℝ) = (d : ℝ) - 1 := by
              rw [hRcard, Nat.cast_sub hd, Nat.cast_one]
            have hcF_sum : (d : ℝ) • cF = vF + ∑ r ∈ R, r := by
              rw [← hFcard_r, card_smul_finsetBarycenter hFne, hsum_F]
            have hm_sum : ((d : ℝ) - 1) • m = ∑ r ∈ R, r := by
              rw [← hRcard_r, card_smul_finsetBarycenter hRne]
            rw [smul_sub, hcF_sum, ← hm_sum, sub_smul, one_smul]
            abel
          have hdir : (d : ℝ) • (cF - m) ∈
              (affineSpan ℝ (R : Set (EuclideanSpace ℝ (Fin d)))).direction := by
            rw [direction_affineSpan]
            exact V_R.smul_mem (d : ℝ) hcF_m_VR
          rw [hveq]
          exact AffineSubspace.vadd_mem_of_mem_direction hdir hm_affR
        have hnot : vF ∉ affineSpan ℝ (R : Set (EuclideanSpace ℝ (Fin d))) := by
          have hvF_F : vF ∈ F := (Finset.mem_sdiff.mp hvF_mem).1
          have hsub : (R : Set (EuclideanSpace ℝ (Fin d))) ⊆
              ((↑) : F → EuclideanSpace ℝ (Fin d)) '' (Set.univ \ {⟨vF, hvF_F⟩}) := by
            intro y hy
            refine ⟨⟨y, hRF hy⟩, ⟨trivial, fun h ↦ (Finset.mem_sdiff.mp hvF_mem).2 ?_⟩, rfl⟩
            have hy_eq : y = vF := congrArg Subtype.val (Set.mem_singleton_iff.mp h)
            exact hy_eq ▸ hy
          intro hmem
          have hmem2 := affineSpan_mono ℝ hsub hmem
          exact hF_ind.notMem_affineSpan_sdiff (⟨vF, hvF_F⟩ : F) Set.univ hmem2
        exact hnot hvF_affR
      rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
      · right
        intro F' hF' hne
        have hpos := hφ_cF_pos F' hF' hne
        rw [heval_cF F' hF'] at hpos
        have h1 : 0 < a + b * α F' :=
          (mul_pos_iff_of_pos_left (hφu₀_pos F' (Finset.mem_filter.mp hF').1)).mp hpos
        nlinarith
      · left
        intro F' hF' hne
        have hpos := hφ_cF_pos F' hF' hne
        rw [heval_cF F' hF'] at hpos
        have h1 : 0 < a + b * α F' :=
          (mul_pos_iff_of_pos_left (hφu₀_pos F' (Finset.mem_filter.mp hF').1)).mp hpos
        nlinarith
    have hcard_le_two : Q_R.card ≤ 2 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨F₁, hF₁⟩ := Finset.card_pos.mp (by omega : 0 < Q_R.card)
      obtain ⟨F₂, hF₂_er⟩ :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hF₁]; omega : 0 < (Q_R.erase F₁).card)
      have hF₂ : F₂ ∈ Q_R := Finset.mem_of_mem_erase hF₂_er
      have h12 : F₂ ≠ F₁ := (Finset.mem_erase.mp hF₂_er).1
      obtain ⟨F₃, hF₃_er⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hF₂_er, Finset.card_erase_of_mem hF₁]; omega
        : 0 < ((Q_R.erase F₁).erase F₂).card)
      have h32 : F₃ ≠ F₂ := (Finset.mem_erase.mp hF₃_er).1
      have hF₃_er1 : F₃ ∈ Q_R.erase F₁ := Finset.mem_of_mem_erase hF₃_er
      have h31 : F₃ ≠ F₁ := (Finset.mem_erase.mp hF₃_er1).1
      have hF₃ : F₃ ∈ Q_R := Finset.mem_of_mem_erase hF₃_er1
      rcases hstrict_ext F₁ hF₁ with hmin1 | hmax1
      · rcases hstrict_ext F₂ hF₂ with hmin2 | hmax2
        · linarith [hmin1 F₂ hF₂ h12, hmin2 F₁ hF₁ h12.symm]
        · rcases hstrict_ext F₃ hF₃ with hmin3 | hmax3
          · linarith [hmin1 F₃ hF₃ h31, hmin3 F₁ hF₁ h31.symm]
          · linarith [hmax2 F₃ hF₃ h32, hmax3 F₂ hF₂ h32.symm]
      · rcases hstrict_ext F₂ hF₂ with hmin2 | hmax2
        · rcases hstrict_ext F₃ hF₃ with hmin3 | hmax3
          · linarith [hmin2 F₃ hF₃ h32, hmin3 F₂ hF₂ h32.symm]
          · linarith [hmax1 F₃ hF₃ h31, hmax3 F₁ hF₁ h31.symm]
        · linarith [hmax1 F₂ hF₂ h12, hmax2 F₁ hF₁ h12.symm]
    -- Step B: `2 ≤ Q_R.card` — if `Q_R = {F₀}`, moving along `m ± s • w'` stays in `conv(F₀)`!
    have hcard_ge_two : 2 ≤ Q_R.card := by
      by_contra hlt
      push Not at hlt
      have hQR_eq_single : Q_R = {F₀} := by
        have h1 : Q_R.card = 1 := by
          have hpos : 1 ≤ Q_R.card := Finset.card_pos.mpr ⟨F₀, hF₀_QR⟩
          omega
        obtain ⟨G, hG⟩ := Finset.card_eq_one.mp h1
        have hmem : F₀ ∈ ({G} : Finset _) := hG ▸ hF₀_QR
        rw [← Finset.mem_singleton.mp hmem] at hG
        exact hG
      let w' : EuclideanSpace ℝ (Fin d) := w - α F₀ • (u₀ - m)
      have hφ₀_w' : (φ F₀).linear w' = 0 := by
        simp only [w', map_sub, map_smul, smul_eq_mul, hφ_u₀m F₀ hF₀_QR, α]
        have hu := ne_of_gt (hφu₀_pos F₀ hF₀)
        field_simp [hu]
        ring
      have hφ₀_line : ∀ s : ℝ, φ F₀ (m + s • w') = 0 := fun s ↦ by
        have hmap := (φ F₀).map_vadd m (s • w')
        rw [vadd_eq_add, vadd_eq_add, map_smul, hφ₀_w', smul_zero, zero_add,
          hφm_zero F₀ hF₀_QR, add_comm] at hmap
        exact hmap
      have hopen_s : IsOpen (⋂ (F : Q.erase F₀), {s : ℝ | 0 < φ F.1 (m + s • w')}) := by
        refine isOpen_iInter_of_finite fun F ↦ isOpen_lt continuous_const ?_
        have hcont_line : Continuous (fun s : ℝ ↦ m + s • w') := by fun_prop
        exact (AffineMap.continuous_of_finiteDimensional (φ F.1)).comp hcont_line
      have h0_mem : (0 : ℝ) ∈ ⋂ (F : Q.erase F₀), {s : ℝ | 0 < φ F.1 (m + s • w')} := by
        refine Set.mem_iInter.mpr fun F ↦ ?_
        simp only [Set.mem_ofPred_eq, zero_smul, add_zero]
        refine hφm_pos F.1 (Finset.mem_of_mem_erase F.2) ?_
        rw [hQR_eq_single, Finset.mem_singleton]
        exact (Finset.mem_erase.mp F.2).1
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_s 0 h0_mem
      set s : ℝ := δ / 2
      have hs_pos : 0 < s := by simp only [s]; linarith
      have hs_lt : s < δ := by simp only [s]; linarith
      have hplus_F₀ : m + s • w' ∈ convexHull ℝ (F₀ : Set _) := by
        rw [(hQ_supp F₀ hF₀).2]
        refine ⟨(hQ_hrep _).mpr fun F hFQ ↦ ?_, hφ₀_line s⟩
        by_cases hFF₀ : F = F₀
        · subst hFF₀; rw [hφ₀_line s]
        · have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs_lt
          exact le_of_lt (Set.mem_iInter.mp (hδ_sub hs_ball) ⟨F, Finset.mem_erase.mpr ⟨hFF₀, hFQ⟩⟩)
      have hminus_F₀ : m + (-s) • w' ∈ convexHull ℝ (F₀ : Set _) := by
        rw [(hQ_supp F₀ hF₀).2]
        refine ⟨(hQ_hrep _).mpr fun F hFQ ↦ ?_, hφ₀_line (-s)⟩
        by_cases hFF₀ : F = F₀
        · subst hFF₀; rw [hφ₀_line (-s)]
        · have hs_ball : -s ∈ Metric.ball (0 : ℝ) δ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hs_pos]; exact hs_lt
          exact le_of_lt (Set.mem_iInter.mp (hδ_sub hs_ball) ⟨F, Finset.mem_erase.mpr ⟨hFF₀, hFQ⟩⟩)
      have hdiff_card : (F₀ \ R).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRF₀, (hQ_sub F₀ hF₀).2, hRcard]; omega
      obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hv₀_mem : v₀ ∈ F₀ \ R := by rw [hv₀_eq]; exact Finset.mem_singleton_self v₀
      have hv₀_F₀ : v₀ ∈ F₀ := (Finset.mem_sdiff.mp hv₀_mem).1
      have hu₀_notF₀ : u₀ ∉ F₀ := fun h ↦ by
        linarith [hφ_van F₀ hF₀ u₀ h, hφu₀_pos F₀ hF₀]
      let D : Finset (EuclideanSpace ℝ (Fin d)) := insert u₀ F₀
      have hDcard : D.card = d + 1 := by
        rw [Finset.card_insert_of_notMem hu₀_notF₀, (hQ_sub F₀ hF₀).2]
      have hDind : AffineIndependent ℝ ((↑) : D → EuclideanSpace ℝ (Fin d)) := by
        have hF₀_ind := hF_ind_of_mem F₀ hF₀
        rw [affineIndependent_iff]
        intro t wt hwt1 hwt2
        have hu₀_zero : ∀ p ∈ t, p.1 = u₀ → wt p = 0 := by
          intro p hp hpu
          have hval : ∑ q ∈ t, wt q * φ F₀ q.1 = 0 := by
            have hdec : ∀ x, φ F₀ x = (φ F₀).linear x + φ F₀ 0 := fun x ↦ by
              simpa [vadd_eq_add] using (φ F₀).map_vadd (0 : EuclideanSpace ℝ (Fin d)) x
            calc
              ∑ q ∈ t, wt q * φ F₀ q.1
                  = ∑ q ∈ t, wt q * ((φ F₀).linear q.1 + φ F₀ 0) :=
                    Finset.sum_congr rfl fun q _ ↦ by rw [hdec]
              _ = (φ F₀).linear (∑ q ∈ t, wt q • q.1) + (∑ q ∈ t, wt q) * φ F₀ 0 := by
                    simp_rw [mul_add, Finset.sum_add_distrib, map_sum, map_smul, smul_eq_mul,
                      Finset.sum_mul]
              _ = 0 := by rw [hwt2, hwt1, map_zero, zero_mul, add_zero]
          rw [Finset.sum_eq_single p] at hval
          · rw [hpu] at hval
            exact (mul_eq_zero.mp hval).resolve_right (ne_of_gt (hφu₀_pos F₀ hF₀))
          · intro q _ hqp
            have hqF₀ : q.1 ∈ F₀ := by
              rcases Finset.mem_insert.mp q.2 with hqu | hqF
              · exact (hqp (Subtype.ext (hqu.trans hpu.symm))).elim
              · exact hqF
            rw [hφ_van F₀ hF₀ q.1 hqF₀, mul_zero]
          · intro hnp; exact (hnp hp).elim
        let tFilt : Finset D := t.filter (fun p ↦ p.1 ≠ u₀)
        let fMap : {x : D // x ∈ tFilt} ↪ F₀ :=
          ⟨fun p ↦ ⟨p.1.1, by
            rcases Finset.mem_insert.mp p.1.2 with h | h
            · exact ((Finset.mem_filter.mp p.2).2 h).elim
            · exact h⟩,
           fun _ _ h ↦ Subtype.ext (Subtype.ext
             (congrArg (Subtype.val : F₀ → EuclideanSpace ℝ (Fin d)) h))⟩
        let t' : Finset F₀ := tFilt.attach.map fMap
        let wt' : F₀ → ℝ := fun q ↦ wt ⟨q.1, Finset.mem_insert_of_mem q.2⟩
        have ht'_sum : ∑ q ∈ t', wt' q = 0 := by
          rw [← hwt1]
          have hfilt : ∑ p ∈ tFilt, wt p = ∑ p ∈ t, wt p := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnf ↦ ?_
            have hpu : p.1 = u₀ := by simpa [tFilt, hp] using hnf
            exact hu₀_zero p hp hpu
          rw [← hfilt, Finset.sum_map]
          exact Finset.sum_attach tFilt wt
        have ht'_comb : ∑ q ∈ t', wt' q • (q : EuclideanSpace ℝ (Fin d)) = 0 := by
          rw [← hwt2]
          have hfilt : ∑ p ∈ tFilt, wt p • (p : EuclideanSpace ℝ (Fin d)) =
              ∑ p ∈ t, wt p • (p : EuclideanSpace ℝ (Fin d)) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnf ↦ ?_
            have hpu : p.1 = u₀ := by simpa [tFilt, hp] using hnf
            rw [hu₀_zero p hp hpu, zero_smul]
          rw [← hfilt, Finset.sum_map]
          exact Finset.sum_attach tFilt (fun p ↦ wt p • (p : EuclideanSpace ℝ (Fin d)))
        intro p hp
        by_cases hpu : p.1 = u₀
        · exact hu₀_zero p hp hpu
        · have hpF₀ : p.1 ∈ F₀ := (Finset.mem_insert.mp p.2).resolve_left hpu
          have hp' : (⟨p.1, hpF₀⟩ : F₀) ∈ t' := by
            refine Finset.mem_map.mpr ⟨⟨p, Finset.mem_filter.mpr ⟨hp, hpu⟩⟩,
              Finset.mem_attach _ _, rfl⟩
          exact (affineIndependent_iff.mp hF₀_ind) t' wt' ht'_sum ht'_comb ⟨p.1, hpF₀⟩ hp'
      have eD : Fin (d + 1) ≃ D := (Fintype.equivFinOfCardEq (by simpa using hDcard)).symm
      let fD : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ (eD i).1
      have hfD_ind : AffineIndependent ℝ fD := hDind.comp_embedding eD.toEmbedding
      let iv₀ : Fin (d + 1) := eD.symm ⟨v₀, Finset.mem_insert_of_mem hv₀_F₀⟩
      let ψ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ := simplexFacetFunctional fD iv₀
      have hψ_v₀ : 0 < ψ v₀ := by
        have h : fD iv₀ = v₀ := by simp [fD, iv₀]
        rw [← h]; exact simplexFacetFunctional_self_pos hfD_ind iv₀
      have hψ_other : ∀ y ∈ D, y ≠ v₀ → ψ y = 0 := by
        intro y hy hyne
        let iy : Fin (d + 1) := eD.symm ⟨y, hy⟩
        have hiy_ne : iy ≠ iv₀ := fun h ↦ hyne (by
          have : (⟨y, hy⟩ : D) = ⟨v₀, Finset.mem_insert_of_mem hv₀_F₀⟩ := by
            simpa [iy, iv₀] using congrArg eD h
          exact congrArg Subtype.val this)
        have hfiy : fD iy = y := by simp [fD, iy]
        rw [← hfiy]; exact simplexFacetFunctional_other fD hiy_ne
      have hψ_R : ∀ r ∈ R, ψ r = 0 := fun r hr ↦
        hψ_other r (Finset.mem_insert_of_mem (hRF₀ hr))
          (fun h ↦ (Finset.mem_sdiff.mp hv₀_mem).2 (h ▸ hr))
      have hψ_u₀ : ψ u₀ = 0 :=
        hψ_other u₀ (Finset.mem_insert_self u₀ F₀) (fun h ↦ hu₀_notF₀ (h ▸ hv₀_F₀))
      have hψ_m : ψ m = 0 := by
        rw [affineMap_finsetBarycenter ψ hRne]
        exact Finset.sum_eq_zero fun r hr ↦ by rw [hψ_R r hr, mul_zero]
      have hψ_nonneg_F₀ : ∀ x ∈ convexHull ℝ (F₀ : Set _), 0 ≤ ψ x := by
        intro x hx
        rw [Finset.mem_convexHull] at hx
        rcases hx with ⟨wx, hwx0, hwx1, hcm⟩
        rw [Finset.centerMass_eq_of_sum_1 _ _ hwx1] at hcm
        rw [← hcm, affineMap_sum_smul _ _ _ _ hwx1]
        simp only [id_eq]
        refine Finset.sum_nonneg fun y hy ↦ mul_nonneg (hwx0 y hy) ?_
        by_cases hyv : y = v₀
        · subst hyv; exact le_of_lt hψ_v₀
        · rw [hψ_other y (Finset.mem_insert_of_mem hy) hyv]
      have hψ_w'_ne : ψ.linear w' ≠ 0 := by
        intro h0
        have hψ_VR : ∀ v ∈ V_R, ψ.linear v = 0 := by
          intro v hv
          have hle : vectorSpan ℝ (R : Set (EuclideanSpace ℝ (Fin d))) ≤
              LinearMap.ker ψ.linear := by
            rw [vectorSpan_def, Submodule.span_le]
            rintro _ ⟨x, hx, y, hy, rfl⟩
            change ψ.linear (x -ᵥ y) = 0
            have hmap := ψ.map_vadd y (x -ᵥ y)
            rw [vsub_vadd, vadd_eq_add, hψ_R x hx, hψ_R y hy, add_zero] at hmap
            exact hmap.symm
          exact hle hv
        have hψ_u₀m : ψ.linear (u₀ - m) = 0 := by
          have hmap := ψ.map_vadd m (u₀ - m)
          rw [vadd_eq_add, vadd_eq_add, sub_add_cancel, hψ_u₀, hψ_m, add_zero] at hmap
          exact hmap.symm
        have hψ_w : ψ.linear w = 0 := by
          have hw_eq : w = w' + α F₀ • (u₀ - m) := by simp [w']
          rw [hw_eq, map_add, map_smul, h0, hψ_u₀m, smul_zero, add_zero]
        obtain ⟨r, hrV, a, b, hv₀_dec⟩ := hdecomp (v₀ - m)
        have hmap := ψ.map_vadd m (v₀ - m)
        rw [vadd_eq_add, vadd_eq_add, sub_add_cancel, hψ_m, add_zero, hv₀_dec, map_add, map_add,
          map_smul, map_smul, hψ_VR r hrV, hψ_u₀m, hψ_w] at hmap
        simp only [smul_zero, add_zero] at hmap
        linarith
      have hval_plus : 0 ≤ s * ψ.linear w' := by
        have h := hψ_nonneg_F₀ (m + s • w') hplus_F₀
        have hmap := ψ.map_vadd m (s • w')
        rw [vadd_eq_add, vadd_eq_add, map_smul, smul_eq_mul, hψ_m, add_zero, add_comm] at hmap
        linarith
      have hval_minus : 0 ≤ -s * ψ.linear w' := by
        have h := hψ_nonneg_F₀ (m + (-s) • w') hminus_F₀
        have hmap := ψ.map_vadd m ((-s) • w')
        rw [vadd_eq_add, vadd_eq_add, map_smul, smul_eq_mul, hψ_m, add_zero, add_comm] at hmap
        linarith
      have : ψ.linear w' = 0 := by nlinarith
      exact hψ_w'_ne this
    omega

end Papers.arxiv_1206_7067

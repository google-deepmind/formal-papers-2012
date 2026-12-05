module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Luo, "An Invariant of Algebraic
   Curves from the Pascal Theorem", arXiv:1201.1344 (v1), https://arxiv.org/abs/1201.1344.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1201_1344.BivariateSplines

import Mathlib.Analysis.Convex.Measure

/-!
# Morgan-Scott 7-Triangle Conformal Triangulation and $S_1^0$ 4-Cell Partition

This module formalizes under standard Lean axioms planar triangle separation and smoothing-cofactor
extraction helpers, the Morgan-Scott 7-triangle conformal triangulation $\Delta_{MS}$, and the
4-cell $S_1^0(\Delta)$ partition singularity dichotomy from Appendix 5.1 of Zhongxuan Luo,
*"An Invariant of Algebraic Curves from the Pascal Theorem"* (`arXiv:1201.1344v1`).

## Main declarations

- Planar triangle construction and cofactor-chain helpers: `mkTriangle`, `mkTriangle_points_zero`,
  `mkTriangle_points_one`, `mkTriangle_points_two`, `mem_closedSimplex_mkTriangle_iff`,
  `mkTriangle_closedSimplex_cycle`, `mkTriangle_closedSimplex_cycle2`, `inter_eq_empty_of_sep_lt`,
  `inter_eq_singleton_of_sep_right`, `inter_eq_segment_of_sep`, `triDomain_eq_of_sum_triArea_eq`,
  `exists_const_cofactor_tri`, `exists_const_cofactor_tri_symm`, `C_mul_pow_eq_iff`,
  `line_ne_zero_of_signedArea`, `C_mul_affineToMvPoly_pow_mem`, `mem_segment_zero_lineFunctional`,
  `polygonalSplineSpaceEquivComp`, `HasChain`, `chain_of_mem_list`, `step1_chain`, `symm_chain`,
  `homogeneousSplineEquiv_of_polyMap`, `extract_fan_cofactors`, `PairConf`, `pairConf_symm`.
- Morgan-Scott triangulation $\Delta_{MS}$: `MorganScottConfig`, `MorganScottConfig.rot`,
  `MorganScottConfig.outerTriangle`, `MorganScottConfig.triangles`,
  `MorganScottConfig.isConformalTriangulation`, `MorganScottConfig.triDomain_eq`,
  `MorganScottConfig.u`, `v`, `w`, `l₁`–`l₆`, `a₁`–`b₆`, `a₁_def`, `b₁_def`, `a₂_def`, `b₂_def`,
  `a₃_def`, `b₃_def`, `a₄_def`, `b₄_def`, `a₅_def`, `b₅_def`, `a₆_def`, `b₆_def`,
  `pencil_decomp_gen`, `pencil_ratio_ne`, `exists_wedge_sep_at_vertex`.
- 4-cell $S_1^0(\Delta)$ partition: `MorganScottConfig.fourCells`,
  `MorganScottConfig.cellDomain_fourCells_eq`,
  `MorganScottConfig.fourCellsHomogeneousEquivMsConformality`,
  `MorganScottConfig.finrank_fourCells_S10_eq_four_iff`,
  `MorganScottConfig.finrank_fourCells_S10_eq_three_iff`.

## Source correspondence

- Morgan-Scott triangulation $\Delta_{MS}$ (`Invariant_Luo_Final.tex`,
  lines 797–882): `MorganScottConfig`, `isConformalTriangulation`, `triDomain_eq`, `l₁_eq`–`l₆_eq`.
- Remark 5.6 4-cell $S_1^0(\Delta)$ partition (`Invariant_Luo_Final.tex`, lines 893–911):
  `MorganScottConfig.fourCells`, `finrank_fourCells_S10_eq_four_iff`,
  `finrank_fourCells_S10_eq_three_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1201_1344

open Finset MvPolynomial Set SimplexSpline
open scoped MeasureTheory Topology

private abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Planar Triangle Geometry, Separation Helpers, and Cofactor Extraction -/

section GeometryHelpers

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (i : Fin 3) : P i := by fin_cases i <;> assumption

private lemma neg_affine_apply (ℓ : Pt →ᵃ[ℝ] ℝ) (x : Pt) : (-ℓ) x = -(ℓ x) := rfl

/-- Reversing the outer vertices of a positively oriented triple gives negative signed area. -/
theorem signedArea_neg_rev {p q r : EuclideanSpace ℝ (Fin 2)} (h : 0 < signedArea r q p) :
    signedArea p q r < 0 := by
  rw [show signedArea p q r = -signedArea r q p by simp only [signedArea_def]; ring]
  exact neg_lt_zero.mpr h

/-- Evaluation of an affine functional on an affine combination of three planar points. -/
theorem affineMap_apply_convex3 (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)} {α₀ α₁ α₂ : ℝ} (hsum : α₀ + α₁ + α₂ = 1) :
    ℓ (α₀ • p₀ + α₁ • p₁ + α₂ • p₂) = α₀ * ℓ p₀ + α₁ * ℓ p₁ + α₂ * ℓ p₂ := by
  have h0 (x : Pt) : ℓ x = ℓ 0 + ℓ.linear x := by
    have hm := ℓ.map_vadd (0 : Pt) x; simp only [vadd_eq_add, add_zero] at hm; linarith
  rw [h0, h0 p₀, h0 p₁, h0 p₂, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]; linear_combination (ℓ 0) * (-hsum)

/-- Evaluation of an affine functional on an affine combination of two planar points. -/
theorem affineMap_apply_convex2 (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    {p₀ p₁ : EuclideanSpace ℝ (Fin 2)} {α₀ α₁ : ℝ} (hsum : α₀ + α₁ = 1) :
    ℓ (α₀ • p₀ + α₁ • p₁) = α₀ * ℓ p₀ + α₁ * ℓ p₁ := by
  simpa using affineMap_apply_convex3 ℓ (p₀ := p₀) (p₁ := p₁) (p₂ := p₀) (α₀ := α₀) (α₁ := α₁)
    (α₂ := 0) (by linarith)

/-- Construct a planar `Affine.Triangle` from three positively oriented points `p₀, p₁, p₂`. -/
@[expose] noncomputable def mkTriangle (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2))
    (hpos : 0 < signedArea p₀ p₁ p₂) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Affine.Simplex.ofLinearIndependentSubZero ![p₀, p₁, p₂]
    (linearIndependent_sub_zero_fin2 _ (by
      have h : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) =
          2 * signedArea p₀ p₁ p₂ := by rw [signedArea_def]; ring
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, h]; linarith))

/-- The `0`-th vertex of `mkTriangle p₀ p₁ p₂ hpos` is `p₀`. -/
@[simp] theorem mkTriangle_points_zero (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2))
    (hpos : 0 < signedArea p₀ p₁ p₂) :
    (mkTriangle p₀ p₁ p₂ hpos).points 0 = p₀ := by simp [mkTriangle]

/-- The `1`-st vertex of `mkTriangle p₀ p₁ p₂ hpos` is `p₁`. -/
@[simp] theorem mkTriangle_points_one (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2))
    (hpos : 0 < signedArea p₀ p₁ p₂) :
    (mkTriangle p₀ p₁ p₂ hpos).points 1 = p₁ := by simp [mkTriangle]

/-- The `2`-nd vertex of `mkTriangle p₀ p₁ p₂ hpos` is `p₂`. -/
@[simp] theorem mkTriangle_points_two (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2))
    (hpos : 0 < signedArea p₀ p₁ p₂) :
    (mkTriangle p₀ p₁ p₂ hpos).points 2 = p₂ := by simp [mkTriangle]

private lemma mem_closedSimplex_iff3 (T : Affine.Triangle ℝ Pt) {x : Pt} :
    x ∈ T.closedSimplex ↔ ∃ α : Fin 3 → ℝ, (∀ i, 0 ≤ α i) ∧ α 0 + α 1 + α 2 = 1 ∧
      x = α 0 • T.points 0 + α 1 • T.points 1 + α 2 • T.points 2 := by
  rw [T.mem_closedSimplex_iff]
  exact ⟨fun ⟨α, h0, h1, hx⟩ ↦ ⟨α, h0, by simpa [Fin.sum_univ_three] using h1,
      by simpa [Fin.sum_univ_three, add_assoc] using hx.symm⟩,
    fun ⟨α, h0, h1, hx⟩ ↦ ⟨α, h0, by simpa [Fin.sum_univ_three] using h1,
      by simpa [Fin.sum_univ_three, add_assoc] using hx.symm⟩⟩

/-- Membership in the closed triangle `mkTriangle p₀ p₁ p₂ hpos` via nonnegative signed areas. -/
theorem mem_closedSimplex_mkTriangle_iff {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < signedArea p₀ p₁ p₂) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (mkTriangle p₀ p₁ p₂ hpos).closedSimplex ↔
      0 ≤ signedArea p₀ p₁ x ∧ 0 ≤ signedArea p₁ p₂ x ∧ 0 ≤ signedArea p₂ p₀ x := by
  refine ⟨fun hx ↦ ?_, fun ⟨h01, h12, h20⟩ ↦ ?_⟩
  · obtain ⟨α, hα0, hα1, rfl⟩ := (mem_closedSimplex_iff3 _).mp hx
    simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]
    have hl (u v : Pt) : signedArea u v (α 0 • p₀ + α 1 • p₁ + α 2 • p₂) =
        α 0 * signedArea u v p₀ + α 1 * signedArea u v p₁ + α 2 * signedArea u v p₂ :=
      affineMap_apply_convex3 (lineFunctional u v) hα1
    exact ⟨by rw [hl, signedArea_self_outer, signedArea_self_right]
              simp [mul_nonneg (hα0 2) hpos.le],
      by rw [hl, signedArea_self_right, signedArea_self_outer]
         simp [signedArea_cycle, mul_nonneg (hα0 0) hpos.le],
      by rw [hl, signedArea_self_outer, signedArea_self_right]
         simp [signedArea_cycle, mul_nonneg (hα0 1) hpos.le]⟩
  · rw [mem_closedSimplex_iff3]
    refine ⟨![signedArea p₁ p₂ x / signedArea p₀ p₁ p₂, signedArea p₂ p₀ x / signedArea p₀ p₁ p₂,
        signedArea p₀ p₁ x / signedArea p₀ p₁ p₂],
      forall_fin3 (div_nonneg h12 hpos.le) (div_nonneg h20 hpos.le) (div_nonneg h01 hpos.le),
      ?_, ?_⟩
    · have hsum := sum_signedArea_eq p₀ p₁ p₂ x
      rw [← signedArea_cycle x p₁ p₂, show signedArea p₀ x p₂ = signedArea p₂ p₀ x by
        rw [signedArea_cycle, signedArea_cycle]] at hsum
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ← add_div, div_eq_one_iff_eq hpos.ne']; linarith
    · have hs := sum_signedArea_smul hpos.ne' x
      rw [← signedArea_cycle x p₁ p₂, show signedArea p₀ x p₂ = signedArea p₂ p₀ x by
        rw [signedArea_cycle, signedArea_cycle]] at hs
      simpa only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] using hs

/-- Cyclic vertex permutation preserves the closed simplex of `mkTriangle`. -/
theorem mkTriangle_closedSimplex_cycle {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : 0 < signedArea p₀ p₁ p₂) (h₂ : 0 < signedArea p₁ p₂ p₀) :
    (mkTriangle p₀ p₁ p₂ h₁).closedSimplex = (mkTriangle p₁ p₂ p₀ h₂).closedSimplex := by
  ext x; rw [mem_closedSimplex_mkTriangle_iff, mem_closedSimplex_mkTriangle_iff]; tauto

/-- Inverse cyclic vertex permutation preserves the closed simplex of `mkTriangle`. -/
theorem mkTriangle_closedSimplex_cycle2 {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : 0 < signedArea p₀ p₁ p₂) (h₂ : 0 < signedArea p₂ p₀ p₁) :
    (mkTriangle p₀ p₁ p₂ h₁).closedSimplex = (mkTriangle p₂ p₀ p₁ h₂).closedSimplex := by
  ext x; rw [mem_closedSimplex_mkTriangle_iff, mem_closedSimplex_mkTriangle_iff]; tauto

private lemma affineMap_le_of_mem_closedSimplex {T : Affine.Triangle ℝ Pt} {ℓ : Pt →ᵃ[ℝ] ℝ}
    (h : ∀ i, ℓ (T.points i) ≤ 0) {x : Pt} (hx : x ∈ T.closedSimplex) : ℓ x ≤ 0 := by
  obtain ⟨α, hα0, hα1, rfl⟩ := (mem_closedSimplex_iff3 T).mp hx; rw [affineMap_apply_convex3 ℓ hα1]
  exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hα0 0) (h 0))
    (mul_nonpos_of_nonneg_of_nonpos (hα0 1) (h 1))) (mul_nonpos_of_nonneg_of_nonpos (hα0 2) (h 2))

private lemma affineMap_nonneg_of_mem_closedSimplex {T : Affine.Triangle ℝ Pt} {ℓ : Pt →ᵃ[ℝ] ℝ}
    (h : ∀ i, 0 ≤ ℓ (T.points i)) {x : Pt} (hx : x ∈ T.closedSimplex) : 0 ≤ ℓ x := by
  simpa using affineMap_le_of_mem_closedSimplex (ℓ := -ℓ) (fun i ↦ neg_nonpos.mpr (h i)) hx

/-- Two triangles strictly separated by an affine functional have empty intersection. -/
theorem inter_eq_empty_of_sep_lt {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (h₁ : ∀ i, ℓ (T₁.points i) < 0) (h₂ : ∀ i, 0 ≤ ℓ (T₂.points i)) :
    T₁.closedSimplex ∩ T₂.closedSimplex = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hx₁, hx₂⟩ ↦ by
    obtain ⟨α, hα0, hα1, rfl⟩ := (mem_closedSimplex_iff3 T₁).mp hx₁
    have hge := affineMap_nonneg_of_mem_closedSimplex h₂ hx₂
    rw [affineMap_apply_convex3 ℓ hα1] at hge
    set M := max (ℓ (T₁.points 0)) (max (ℓ (T₁.points 1)) (ℓ (T₁.points 2)))
    have hm : M < 0 := max_lt (h₁ 0) (max_lt (h₁ 1) (h₁ 2))
    have h0 : α 0 * ℓ (T₁.points 0) ≤ α 0 * M :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (hα0 0)
    have h1' : α 1 * ℓ (T₁.points 1) ≤ α 1 * M :=
      mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (hα0 1)
    have h2' : α 2 * ℓ (T₁.points 2) ≤ α 2 * M :=
      mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (hα0 2)
    nlinarith

/-- Two triangles separated by an affine functional vanishing only at a shared vertex intersect
precisely in that singleton vertex. -/
theorem inter_eq_singleton_of_sep_right {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    {i₀ j₀ : Fin 3} {v : EuclideanSpace ℝ (Fin 2)} (hv₁ : T₁.points i₀ = v) (hv₂ : T₂.points j₀ = v)
    (h0 : ℓ v = 0) (h₁ : ∀ i, ℓ (T₁.points i) ≤ 0) (h₂ : ∀ j, j ≠ j₀ → 0 < ℓ (T₂.points j)) :
    v ∈ triVertexSet T₁ ∧ v ∈ triVertexSet T₂ ∧ T₁.closedSimplex ∩ T₂.closedSimplex = {v} := by
  refine ⟨hv₁ ▸ point_mem_triVertexSet T₁ i₀, hv₂ ▸ point_mem_triVertexSet T₂ j₀,
    Subset.antisymm (fun x ⟨hx₁, hx₂⟩ ↦ ?_) (Set.singleton_subset_iff.mpr
      ⟨hv₁ ▸ T₁.point_mem_closedSimplex i₀, hv₂ ▸ T₂.point_mem_closedSimplex j₀⟩)⟩
  have hle := affineMap_le_of_mem_closedSimplex h₁ hx₁
  obtain ⟨α, hα0, hα1, rfl⟩ := (mem_closedSimplex_iff3 T₂).mp hx₂
  rw [affineMap_apply_convex3 ℓ hα1] at hle
  have hge : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ α j * ℓ (T₂.points j) := fun j _ ↦ by
    by_cases hj : j = j₀
    · rw [hj, hv₂, h0, mul_zero]
    · exact mul_nonneg (hα0 j) (h₂ j hj).le
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hge).mp
    (le_antisymm (by simpa [Fin.sum_univ_three, add_assoc] using hle) (Finset.sum_nonneg hge))
  have ha0 (j : Fin 3) (hj : j ≠ j₀) : α j = 0 :=
    (mul_eq_zero.mp (hzero j (Finset.mem_univ j))).resolve_right (h₂ j hj).ne'
  have haj : α j₀ = 1 := by
    have hs : ∑ j : Fin 3, α j = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hα1
    rwa [Finset.sum_eq_single j₀ (fun j _ hj ↦ ha0 j hj) (by simp)] at hs
  rw [Set.mem_singleton_iff, ← hv₂, show α 0 • T₂.points 0 + α 1 • T₂.points 1 + α 2 • T₂.points 2
      = ∑ j : Fin 3, α j • T₂.points j by simp [Fin.sum_univ_three, add_assoc],
    Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [ha0 j hj, zero_smul]) (by simp), haj, one_smul]

private lemma mem_segment_of_affineMap_eq_zero {T : Affine.Triangle ℝ Pt} {ℓ : Pt →ᵃ[ℝ] ℝ}
    {i₀ i₁ i₂ : Fin 3} (h0 : ℓ (T.points i₀) ≤ 0) (h1 : ℓ (T.points i₁) ≤ 0)
    (h2 : ℓ (T.points i₂) < 0) (hne : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {x : Pt} (hx : x ∈ T.closedSimplex) (hlx : ℓ x = 0) :
    x ∈ segment ℝ (T.points i₀) (T.points i₁) := by
  obtain ⟨α, hα0, hα1, rfl⟩ := (mem_closedSimplex_iff3 T).mp hx
  rw [affineMap_apply_convex3 ℓ hα1] at hlx
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin 3)), α j * ℓ (T.points j) ≤ 0 := fun j _ ↦ by
    rcases (show j = i₀ ∨ j = i₁ ∨ j = i₂ by omega) with hj | hj | hj
    exacts [hj ▸ mul_nonpos_of_nonneg_of_nonpos (hα0 i₀) h0,
      hj ▸ mul_nonpos_of_nonneg_of_nonpos (hα0 i₁) h1,
      hj ▸ mul_nonpos_of_nonneg_of_nonpos (hα0 i₂) h2.le]
  have ha2 : α i₂ = 0 := (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos hle).mp
    (by simpa [Fin.sum_univ_three, add_assoc] using hlx) i₂ (Finset.mem_univ i₂))).resolve_right
    h2.ne
  have hu : ({i₀, i₁, i₂} : Finset (Fin 3)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [hne, h02, h12])
  have hsum : α i₀ + α i₁ = 1 := by
    simpa [hne, h02, h12, ha2] using
      (show ∑ j ∈ ({i₀, i₁, i₂} : Finset (Fin 3)), α j = 1 by rw [hu, Fin.sum_univ_three]; linarith)
  have hvec : α i₀ • T.points i₀ + α i₁ • T.points i₁ =
      α 0 • T.points 0 + α 1 • T.points 1 + α 2 • T.points 2 := by
    simpa [hne, h02, h12, ha2] using
      (show ∑ j ∈ ({i₀, i₁, i₂} : Finset (Fin 3)), α j • T.points j =
        α 0 • T.points 0 + α 1 • T.points 1 + α 2 • T.points 2 by
        rw [hu, Fin.sum_univ_three, add_assoc])
  rw [segment_eq_image]; exact ⟨α i₁, ⟨hα0 i₁, by linarith [hα0 i₀]⟩, by
    dsimp only; rw [show 1 - α i₁ = α i₀ by linarith, hvec]⟩

/-- Two triangles on opposite sides of a shared edge intersect precisely in that closed segment. -/
theorem inter_eq_segment_of_sep {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    {i₀ i₁ i₂ j₀ j₁ j₂ : Fin 3} (hi : i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂)
    (hj : j₀ ≠ j₁ ∧ j₀ ≠ j₂ ∧ j₁ ≠ j₂) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : T₁.points i₀ = p) (hq₁ : T₁.points i₁ = q)
    (hp₂ : T₂.points j₀ = p) (hq₂ : T₂.points j₁ = q)
    (hp0 : ℓ p = 0) (hq0 : ℓ q = 0) (hr₁ : ℓ (T₁.points i₂) < 0) (hr₂ : 0 < ℓ (T₂.points j₂)) :
    s(p, q) ∈ triEdgeSet T₁ ∧ s(p, q) ∈ triEdgeSet T₂ ∧
      T₁.closedSimplex ∩ T₂.closedSimplex = segment ℝ p q := by
  have he₁ : s(p, q) ∈ triEdgeSet T₁ := hp₁ ▸ hq₁ ▸ edge_mem_triEdgeSet_of_ne T₁ hi.1
  have he₂ : s(p, q) ∈ triEdgeSet T₂ := hp₂ ▸ hq₂ ▸ edge_mem_triEdgeSet_of_ne T₂ hj.1
  refine ⟨he₁, he₂, Subset.antisymm (fun x ⟨hx₁, hx₂⟩ ↦ ?_)
    (Set.subset_inter (segment_subset_closedSimplex_of_mem_triEdgeSet T₁ he₁).2.2.2
      (segment_subset_closedSimplex_of_mem_triEdgeSet T₂ he₂).2.2.2)⟩
  have hle : ℓ x ≤ 0 := affineMap_le_of_mem_closedSimplex (fun i ↦ by
    rcases (show i = i₀ ∨ i = i₁ ∨ i = i₂ by omega) with h | h | h
    exacts [by rw [h, hp₁, hp0], by rw [h, hq₁, hq0], h ▸ hr₁.le]) hx₁
  have hge : 0 ≤ ℓ x := affineMap_nonneg_of_mem_closedSimplex (fun j ↦ by
    rcases (show j = j₀ ∨ j = j₁ ∨ j = j₂ by omega) with h | h | h
    exacts [by rw [h, hp₂, hp0], by rw [h, hq₂, hq0], h ▸ hr₂.le]) hx₂
  exact hp₁ ▸ hq₁ ▸ mem_segment_of_affineMap_eq_zero (hp₁ ▸ hp0.le) (hq₁ ▸ hq0.le) hr₁ hi.1 hi.2.1
    hi.2.2 hx₁ (le_antisymm hle hge)

/-- A conformal triangulation contained in an outer triangle whose areas sum to the outer triangle
area covers the entire closed outer triangle. -/
theorem triDomain_eq_of_sum_triArea_eq {ι : Type*} [Fintype ι]
    (O : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hconf : IsConformalTriangulation F) (hsub : ∀ t, (F t).closedSimplex ⊆ O.closedSimplex)
    (hsum : ∑ t, triArea ((F t).points 0) ((F t).points 1) ((F t).points 2) =
      triArea (O.points 0) (O.points 1) (O.points 2)) : triDomain F = O.closedSimplex := by
  classical
  have hvc (T : Affine.Triangle ℝ Pt) : MeasureTheory.volume T.closedSimplex =
      ENNReal.ofReal (triArea (T.points 0) (T.points 1) (T.points 2)) := by
    rw [triArea_eq_volume_real T, ← T.closedSimplex_eq_closedInterior,
      MeasureTheory.measureReal_def,
      ENNReal.ofReal_toReal T.isCompact_closedSimplex.measure_lt_top.ne]
  have hvo (t : ι) : MeasureTheory.volume (F t).openSimplex =
      ENNReal.ofReal (triArea ((F t).points 0) ((F t).points 1) ((F t).points 2)) := by
    rw [← hvc (F t)]
    refine le_antisymm (MeasureTheory.measure_mono (F t).openSimplex_subset_closedSimplex) ?_
    have hfr : MeasureTheory.volume ((F t).closedSimplex \ (F t).openSimplex) = 0 := by
      rw [show (F t).closedSimplex \ (F t).openSimplex = frontier (F t).closedSimplex by
        rw [frontier, (F t).isCompact_closedSimplex.isClosed.closure_eq, (F t).openSimplex_def]]
      exact (F t).convex_closedSimplex.addHaar_frontier (μ := MeasureTheory.volume)
    have hsub' : (F t).closedSimplex ⊆
        (F t).openSimplex ∪ ((F t).closedSimplex \ (F t).openSimplex) := fun x hx ↦ by
      by_cases ho : x ∈ (F t).openSimplex; exacts [Or.inl ho, Or.inr ⟨hx, ho⟩]
    have h' := (MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub').trans
      (MeasureTheory.measure_union_le _ _)
    rwa [hfr, add_zero] at h'
  refine Subset.antisymm (Set.iUnion_subset hsub) fun x hxO ↦ ?_; by_contra hxnot
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp (O.closure_openSimplex ▸ hxO) (triDomain F)ᶜ
    (isClosed_triDomain F).isOpen_compl hxnot
  have hsv : MeasureTheory.volume (⋃ t, (F t).openSimplex) =
      MeasureTheory.volume O.closedSimplex := by
    rw [MeasureTheory.measure_iUnion (fun _ _ hne ↦ openSimplex_disjoint_of_ne hconf hne)
      (fun t ↦ (F t).measurableSet_openSimplex), tsum_fintype]
    simp_rw [hvo, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ triArea_nonneg _ _ _), hsum, ← hvc O]
  have hzero : MeasureTheory.volume (O.closedSimplex \ ⋃ t, (F t).openSimplex) = 0 := by
    rw [MeasureTheory.measure_sdiff (Set.iUnion_subset fun t ↦
        (F t).openSimplex_subset_closedSimplex.trans (hsub t))
      (MeasurableSet.iUnion (fun t ↦ (F t).measurableSet_openSimplex)).nullMeasurableSet
      (hsv ▸ O.isCompact_closedSimplex.measure_lt_top.ne), hsv, tsub_self]
  have hsub2 : O.openSimplex \ triDomain F ⊆ O.closedSimplex \ ⋃ t, (F t).openSimplex :=
    fun w ⟨hw1, hw2⟩ ↦ ⟨O.openSimplex_subset_closedSimplex hw1, fun hU ↦ hw2 (by
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hU
      exact Set.mem_iUnion.mpr ⟨t, (F t).openSimplex_subset_closedSimplex ht⟩)⟩
  exact ((O.isOpen_openSimplex.sdiff (isClosed_triDomain F)).measure_pos MeasureTheory.volume
    ⟨z, hz2, hz1⟩).ne' (MeasureTheory.measure_mono_null hsub2 hzero)

/-- Extract a constant smoothing cofactor across a shared edge `pq` between two triangles inside
cells `t₁` and `t₂` for a spline in `S_{μ+1}^μ`. -/
theorem exists_const_cofactor_tri {ι : Type*} {K : ι → Set (EuclideanSpace ℝ (Fin 2))} {μ : ℕ}
    {s : cellDomain K → ℝ} (hs : s ∈ polygonalSplineSpace K (μ + 1) μ) {t₁ t₂ : ι}
    {p q r₁ r₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : 0 < signedArea p q r₁) (h₂ : 0 < signedArea q p r₂)
    (hS₁ : (mkTriangle p q r₁ h₁).closedSimplex ⊆ K t₁)
    (hS₂ : (mkTriangle q p r₂ h₂).closedSimplex ⊆ K t₂)
    {P₁ P₂ : MvPolynomial (Fin 2) ℝ}
    (hP₁ : P₁ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (μ + 1))
    (hP₂ : P₂ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (μ + 1))
    (hs₁ : ∀ x (hx : x ∈ K t₁), s ⟨x, Set.mem_iUnion.mpr ⟨t₁, hx⟩⟩ = polyEval2 P₁ x)
    (hs₂ : ∀ x (hx : x ∈ K t₂), s ⟨x, Set.mem_iUnion.mpr ⟨t₂, hx⟩⟩ = polyEval2 P₂ x) :
    ∃ c : ℝ, P₁ - P₂ = C c * affineToMvPoly (lineFunctional p q) ^ (μ + 1) := by
  have hpq : p ≠ q := fun heq ↦ h₁.ne' (heq ▸ signedArea_self_left p r₁)
  let U : Set Pt := ({x | 0 < lineFunctional q r₁ x} ∩ {x | 0 < lineFunctional r₁ p x}) ∩
    ({x | 0 < lineFunctional p r₂ x} ∩ {x | 0 < lineFunctional r₂ q x})
  have hU_open : IsOpen U :=
    ((isOpen_lt continuous_const (contDiff_affineMap (lineFunctional q r₁)).continuous).inter
      (isOpen_lt continuous_const (contDiff_affineMap (lineFunctional r₁ p)).continuous)).inter
      ((isOpen_lt continuous_const (contDiff_affineMap (lineFunctional p r₂)).continuous).inter
        (isOpen_lt continuous_const (contDiff_affineMap (lineFunctional r₂ q)).continuous))
  have hev (u v : Pt) : signedArea u v (midpoint ℝ p q) =
      (1 / 2 : ℝ) * signedArea u v p + (1 / 2 : ℝ) * signedArea u v q := by
    have hmid : midpoint ℝ p q = (1 - (1 / 2 : ℝ)) • p + (1 / 2 : ℝ) • q := by
      rw [midpoint_eq_smul_add, smul_add]; ext i
      simp only [invOf_eq_inv, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hmid, ← lineFunctional_apply u v,
      affineMap_apply_convex2 (lineFunctional u v) (by norm_num)]
    simp only [lineFunctional_apply]; norm_num
  have hx₀U : midpoint ℝ p q ∈ U := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (change 0 < signedArea _ _ _; rw [hev])
    · rw [signedArea_self_outer, mul_zero, add_zero, signedArea_cycle]; linarith
    · rw [signedArea_self_right, mul_zero, zero_add, signedArea_cycle, signedArea_cycle]; linarith
    · rw [signedArea_self_outer, mul_zero, zero_add, signedArea_cycle]; linarith
    · rw [signedArea_self_right, mul_zero, add_zero, signedArea_cycle, signedArea_cycle]; linarith
  obtain ⟨Q, ⟨hQ0, hQeq⟩, -⟩ := existsUnique_edge_cofactor_of_mem_spline (Nat.lt_succ_self μ) hs
    hP₁ hP₂ hs₁ hs₂ (lineFunctional_linear_ne_zero hpq) hU_open
    ⟨midpoint ℝ p q, hx₀U, by rw [lineFunctional_apply, hev, signedArea_self_outer,
      signedArea_self_right]; ring⟩
    (fun x hxU hge ↦ hS₁ ((mem_closedSimplex_mkTriangle_iff h₁).mpr ⟨hge, hxU.1.1.le, hxU.1.2.le⟩))
    (fun x hxU hlt ↦ hS₂ ((mem_closedSimplex_mkTriangle_iff h₂).mpr
      ⟨by rw [signedArea_swap_left]; linarith [lineFunctional_apply p q x],
        hxU.2.1.le, hxU.2.2.le⟩))
  rw [Nat.sub_self] at hQ0
  exact ⟨Q.coeff 0, by rw [← totalDegree_eq_zero_iff_eq_C.mp
    (Nat.eq_zero_of_le_zero ((mem_restrictTotalDegree _ _ _).mp hQ0))]; exact hQeq⟩

/-- Symmetric version of `exists_const_cofactor_tri` giving `P₂ - P₁ = c · ℓ^(μ+1)`. -/
theorem exists_const_cofactor_tri_symm {ι : Type*} {K : ι → Set (EuclideanSpace ℝ (Fin 2))}
    {μ : ℕ} {s : cellDomain K → ℝ} (hs : s ∈ polygonalSplineSpace K (μ + 1) μ) {t₁ t₂ : ι}
    {p q r₁ r₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : 0 < signedArea p q r₁) (h₂ : 0 < signedArea q p r₂)
    (hS₁ : (mkTriangle p q r₁ h₁).closedSimplex ⊆ K t₁)
    (hS₂ : (mkTriangle q p r₂ h₂).closedSimplex ⊆ K t₂)
    {P₁ P₂ : MvPolynomial (Fin 2) ℝ}
    (hP₁ : P₁ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (μ + 1))
    (hP₂ : P₂ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (μ + 1))
    (hs₁ : ∀ x (hx : x ∈ K t₁), s ⟨x, Set.mem_iUnion.mpr ⟨t₁, hx⟩⟩ = polyEval2 P₁ x)
    (hs₂ : ∀ x (hx : x ∈ K t₂), s ⟨x, Set.mem_iUnion.mpr ⟨t₂, hx⟩⟩ = polyEval2 P₂ x) :
    ∃ c : ℝ, P₂ - P₁ = C c * affineToMvPoly (lineFunctional p q) ^ (μ + 1) := by
  obtain ⟨c, hc⟩ := exists_const_cofactor_tri hs h₁ h₂ hS₁ hS₂ hP₁ hP₂ hs₁ hs₂
  exact ⟨-c, by rw [map_neg, neg_mul, ← hc]; ring⟩

/-- Constant coefficients of equal multiples of a nonconstant affine power coincide. -/
theorem C_mul_pow_eq_iff {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0) {m : ℕ}
    {a b : ℝ} (h : C a * affineToMvPoly ℓ ^ m = C b * affineToMvPoly ℓ ^ m) : a = b :=
  MvPolynomial.C_injective (Fin 2) ℝ
    (mul_right_cancel₀ (pow_ne_zero m (affineToMvPoly_ne_zero hℓ)) h)

/-- A nonzero signed area implies the first edge's line functional has nonzero linear part. -/
theorem line_ne_zero_of_signedArea {p q r : EuclideanSpace ℝ (Fin 2)} (h : signedArea p q r ≠ 0) :
    (lineFunctional p q).linear ≠ 0 :=
  lineFunctional_linear_ne_zero fun heq ↦ h (heq ▸ signedArea_self_left p r)

/-- Any scalar multiple of the `m`-th power of an affine polynomial has total degree `≤ m`. -/
theorem C_mul_affineToMvPoly_pow_mem (c : ℝ) (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (m : ℕ) :
    C c * affineToMvPoly ℓ ^ m ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m := by
  rw [mem_restrictTotalDegree]
  exact (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]
    exact (totalDegree_pow _ m).trans
      (by simpa using Nat.mul_le_mul_left m (totalDegree_affineToMvPoly_le ℓ)))

/-- The line functional of `p, q` vanishes along the closed segment `[p, q]`. -/
theorem mem_segment_zero_lineFunctional {p q x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ segment ℝ p q) : lineFunctional p q x = 0 := by
  rw [segment_eq_image] at hx; obtain ⟨t, -, rfl⟩ := hx
  rw [affineMap_apply_convex2 _ (by ring)]; simp [signedArea_self_outer, signedArea_self_right]

/-- Reindexing cells by an equivalence induces a linear equivalence of polygonal spline spaces. -/
noncomputable def polygonalSplineSpaceEquivComp {α β : Type*} (e : α ≃ β)
    (K : β → Set (EuclideanSpace ℝ (Fin 2))) (k μ : ℕ) :
    polygonalSplineSpace (K ∘ e) k μ ≃ₗ[ℝ] polygonalSplineSpace K k μ := by
  have hdom : cellDomain (K ∘ e) = cellDomain K := by
    ext x; simp only [mem_cellDomain_iff, Function.comp_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨e.symm b, by simpa using hb⟩⟩
  exact
    { toFun := fun s ↦ ⟨fun x ↦ s.1 ⟨x.1, hdom.symm ▸ x.2⟩,
        ⟨fun b ↦ by obtain ⟨p, hp, heq⟩ := s.2.1 (e.symm b)
                    exact ⟨p, hp, fun x hx ↦ heq x (by simpa using hx)⟩,
         by obtain ⟨F, hF, hFc⟩ := s.2.2
            exact ⟨F, fun x ↦ hF ⟨x.1, hdom.symm ▸ x.2⟩, hdom ▸ hFc⟩⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun s ↦ ⟨fun x ↦ s.1 ⟨x.1, hdom ▸ x.2⟩,
        ⟨fun a ↦ by obtain ⟨p, hp, heq⟩ := s.2.1 (e a); exact ⟨p, hp, fun x hx ↦ heq x hx⟩,
         by obtain ⟨F, hF, hFc⟩ := s.2.2
            exact ⟨F, fun x ↦ hF ⟨x.1, hdom ▸ x.2⟩, hdom.symm ▸ hFc⟩⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- A finite smoothing-cofactor chain at `x` linking cells `t₁` and `t₂`. -/
@[expose] def HasChain {ι : Type*} (μ : ℕ) (P : ι → MvPolynomial (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t₁ t₂ : ι) : Prop :=
  ∃ (m : ℕ) (c : Fin (m + 1) → ι), c 0 = t₁ ∧ c (Fin.last m) = t₂ ∧
    ∀ i : Fin m, ∃ (q : MvPolynomial (Fin 2) ℝ) (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ),
      ℓ x = 0 ∧ P (c i.castSucc) - P (c i.succ) = q * affineToMvPoly ℓ ^ (μ + 1)

/-- Any two cells in a list of consecutively cofactor-linked cells at `x` satisfy `HasChain`. -/
theorem chain_of_mem_list {ι : Type*} {μ : ℕ} {P : ι → MvPolynomial (Fin 2) ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (L : List ι)
    (hadj : ∀ k (hk : k + 1 < L.length),
      ∃ (q : MvPolynomial (Fin 2) ℝ) (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ),
        ℓ x = 0 ∧ P L[k] - P L[k + 1] = q * affineToMvPoly ℓ ^ (μ + 1))
    {t₁ t₂ : ι} (ht₁ : t₁ ∈ L) (ht₂ : t₂ ∈ L) : HasChain μ P x t₁ t₂ := by
  obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp ht₁
  obtain ⟨k₂, hk₂, rfl⟩ := List.mem_iff_getElem.mp ht₂
  by_cases hle : k₁ ≤ k₂
  · exact ⟨k₂ - k₁, fun i ↦ L[k₁ + i.1]'(by omega), by simp, by simp [Nat.add_sub_of_le hle],
      fun i ↦ hadj (k₁ + i.1) (by omega)⟩
  · refine ⟨k₁ - k₂, fun i ↦ L[k₁ - i.1]'(by omega), by simp,
      by simp [Nat.sub_sub_self (Nat.lt_of_not_ge hle).le], fun i ↦ ?_⟩
    obtain ⟨q, ℓ, hℓx, hd⟩ := hadj (k₁ - i.1 - 1) (by omega)
    refine ⟨-q, ℓ, hℓx, ?_⟩
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hL : L[k₁ - (i.1 + 1)]'(by omega) = L[k₁ - i.1 - 1]'(by omega) := by congr 1
    have hR : L[k₁ - i.1]'(by omega) = L[k₁ - i.1 - 1 + 1]'(by omega) := by congr 1; omega
    rw [hL, hR]; linear_combination -hd

/-- Single-step cofactor chain between cells `i` and `j`. -/
theorem step1_chain {ι : Type*} {μ : ℕ} {P : ι → MvPolynomial (Fin 2) ℝ} {i j : ι}
    {x : EuclideanSpace ℝ (Fin 2)} (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (q : MvPolynomial (Fin 2) ℝ) (hℓx : ℓ x = 0)
    (hd : P i - P j = q * affineToMvPoly ℓ ^ (μ + 1)) : HasChain μ P x i j :=
  ⟨1, ![i, j], rfl, rfl, fun r ↦ by fin_cases r; exact ⟨q, ℓ, hℓx, hd⟩⟩

/-- Symmetry of cofactor chains at `x`. -/
theorem symm_chain {ι : Type*} {μ : ℕ} {P : ι → MvPolynomial (Fin 2) ℝ} {i j : ι}
    {x : EuclideanSpace ℝ (Fin 2)} (h : HasChain μ P x i j) : HasChain μ P x j i := by
  obtain ⟨m, c, h0, hm, hs⟩ := h
  refine ⟨m, fun k ↦ c ⟨m - k.1, by omega⟩, by simpa [Fin.last] using hm, by simpa using h0,
    fun r ↦ ?_⟩
  obtain ⟨q', ℓ', hℓx, hd⟩ := hs ⟨m - 1 - r.1, by omega⟩
  refine ⟨-q', ℓ', hℓx, ?_⟩
  have h1 : (⟨m - r.castSucc.1, by omega⟩ : Fin (m + 1)) =
      (⟨m - 1 - r.1, by omega⟩ : Fin m).succ := Fin.ext (by simp; omega)
  have h2 : (⟨m - r.succ.1, by omega⟩ : Fin (m + 1)) =
      (⟨m - 1 - r.1, by omega⟩ : Fin m).castSucc := Fin.ext (by simp; omega)
  dsimp only; rw [h1, h2]; linear_combination -hd

/-- General isomorphism criterion identifying `homogeneousPolygonalSplineSpace K (μ + 1) μ t₀`
with a parameter vector space `V` via piecewise polynomial assignment `polyOf`. -/
noncomputable def homogeneousSplineEquiv_of_polyMap {ι V : Type*}
    [AddCommGroup V] [Module ℝ V] {K : ι → Set (EuclideanSpace ℝ (Fin 2))} {μ : ℕ} {t₀ : ι}
    (hKint : ∀ t, (interior (K t)).Nonempty) (polyOf : V → ι → MvPolynomial (Fin 2) ℝ)
    (h0 : ∀ v, polyOf v t₀ = 0)
    (hadd : ∀ v₁ v₂ t, polyOf (v₁ + v₂) t = polyOf v₁ t + polyOf v₂ t)
    (hsmul : ∀ (r : ℝ) v t, polyOf (r • v) t = C r * polyOf v t)
    (hdeg : ∀ v t, polyOf v t ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (μ + 1))
    (hglue : ∀ v, ∃ s ∈ polygonalSplineSpace K (μ + 1) μ,
      ∀ t x (hx : x ∈ K t), s ⟨x, Set.mem_iUnion.mpr ⟨t, hx⟩⟩ = polyEval2 (polyOf v t) x)
    (hinj : ∀ v₁ v₂, (∀ t, polyOf v₁ t = polyOf v₂ t) → v₁ = v₂)
    (hsurj : ∀ (s : homogeneousPolygonalSplineSpace K (μ + 1) μ t₀)
      (P : ι → MvPolynomial (Fin 2) ℝ), P t₀ = 0 →
      (∀ t, P t ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (μ + 1)) →
      (∀ t x (hx : x ∈ K t), s.1 ⟨x, Set.mem_iUnion.mpr ⟨t, hx⟩⟩ = polyEval2 (P t) x) →
      ∃ v, ∀ t, polyOf v t = P t) :
    homogeneousPolygonalSplineSpace K (μ + 1) μ t₀ ≃ₗ[ℝ] V := by
  classical
  let inv : V →ₗ[ℝ] homogeneousPolygonalSplineSpace K (μ + 1) μ t₀ :=
    { toFun := fun v ↦ ⟨Classical.choose (hglue v), (Classical.choose_spec (hglue v)).1,
        fun x hx ↦ by rw [(Classical.choose_spec (hglue v)).2 t₀ x hx, h0, map_zero, Pi.zero_apply]⟩
      map_add' := fun v₁ v₂ ↦ by
        ext ⟨x, hx⟩; obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp hx
        change (Classical.choose (hglue (v₁ + v₂))) ⟨x, _⟩ =
          (Classical.choose (hglue v₁)) ⟨x, _⟩ + (Classical.choose (hglue v₂)) ⟨x, _⟩
        rw [(Classical.choose_spec (hglue (v₁ + v₂))).2 t x hxt,
          (Classical.choose_spec (hglue v₁)).2 t x hxt,
          (Classical.choose_spec (hglue v₂)).2 t x hxt, ← Pi.add_apply, ← map_add, hadd]
      map_smul' := fun r v ↦ by
        ext ⟨x, hx⟩; obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp hx
        change (Classical.choose (hglue (r • v))) ⟨x, _⟩ = r * (Classical.choose (hglue v)) ⟨x, _⟩
        rw [(Classical.choose_spec (hglue (r • v))).2 t x hxt,
          (Classical.choose_spec (hglue v)).2 t x hxt, ← smul_eq_mul, ← Pi.smul_apply, ← map_smul,
          smul_eq_C_mul, hsmul] }
  refine (LinearEquiv.ofBijective inv ⟨fun v₁ v₂ heq ↦ hinj v₁ v₂ fun t ↦ ?_, fun s ↦ ?_⟩).symm
  · have hu := existsUnique_cell_poly_of_mem_polygonalSplineSpace (inv v₁).2.1 (hKint t)
    exact (hu.choose_spec.2 (polyOf v₁ t) ⟨hdeg v₁ t, (Classical.choose_spec (hglue v₁)).2 t⟩).trans
      ((hu.choose_spec.2 (polyOf v₂ t) ⟨hdeg v₂ t, fun x hx ↦
        (congrArg (fun z : homogeneousPolygonalSplineSpace K (μ + 1) μ t₀ ↦
          z.1 ⟨x, Set.mem_iUnion.mpr ⟨t, hx⟩⟩) heq).trans
          ((Classical.choose_spec (hglue v₂)).2 t x hx)⟩).symm)
  · let cP (t : ι) := Classical.choose
      (existsUnique_cell_poly_of_mem_polygonalSplineSpace s.2.1 (hKint t))
    have hcP (t : ι) := Classical.choose_spec
      (existsUnique_cell_poly_of_mem_polygonalSplineSpace s.2.1 (hKint t))
    have hcP0 : cP t₀ = 0 := ((hcP t₀).2 0 ⟨Submodule.zero_mem _, fun x hx ↦ by
      rw [s.2.2 x hx, map_zero, Pi.zero_apply]⟩).symm
    obtain ⟨v, hv⟩ := hsurj s cP hcP0 (fun t ↦ (hcP t).1.1) (fun t ↦ (hcP t).1.2)
    refine ⟨v, ?_⟩; ext ⟨x, hx⟩; obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp hx
    change (Classical.choose (hglue v)) ⟨x, _⟩ = s.1 ⟨x, _⟩
    rw [(Classical.choose_spec (hglue v)).2 t x hxt, (hcP t).1.2 x hxt, hv t]

/-- Extract constant smoothing cofactors across a fan of `μ + 1` rays radiating from `v_c` through
points `Q 0, ..., Q μ` between left triangle `tL` and right triangle `tR`. -/
theorem extract_fan_cofactors {ι : Type*} {K : ι → Set (EuclideanSpace ℝ (Fin 2))} {μ : ℕ}
    {s : cellDomain K → ℝ} (hs : s ∈ polygonalSplineSpace K (μ + 1) μ)
    (P : ι → MvPolynomial (Fin 2) ℝ)
    (hPdeg : ∀ t, P t ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (μ + 1))
    (hPs : ∀ t x (hx : x ∈ K t), s ⟨x, Set.mem_iUnion.mpr ⟨t, hx⟩⟩ = polyEval2 (P t) x)
    {v_c v_L v_R : EuclideanSpace ℝ (Fin 2)} {Q : Fin (μ + 1) → EuclideanSpace ℝ (Fin 2)}
    (h1 : 1 ≤ μ) (tL tR : ι) (tF : Fin μ → ι)
    (hL : 0 < signedArea (Q 0) v_c v_L) (hR : 0 < signedArea v_c (Q (Fin.last μ)) v_R)
    (hF : ∀ i : Fin μ, 0 < signedArea (Q i.castSucc) (Q i.succ) v_c)
    (hKL : (mkTriangle (Q 0) v_c v_L hL).closedSimplex ⊆ K tL)
    (hKR : (mkTriangle v_c (Q (Fin.last μ)) v_R hR).closedSimplex ⊆ K tR)
    (hKF : ∀ i : Fin μ,
      (mkTriangle (Q i.castSucc) (Q i.succ) v_c (hF i)).closedSimplex ⊆ K (tF i)) :
    ∃ c : Fin (μ + 1) → ℝ,
      (∀ i : Fin μ, P (tF i) = P tL - ∑ j ∈ Finset.univ.filter (fun j : Fin (μ + 1) ↦ j.1 ≤ i.1),
        C (c j) * affineToMvPoly (lineFunctional v_c (Q j)) ^ (μ + 1)) ∧
      (∑ j : Fin (μ + 1), C (c j) * affineToMvPoly (lineFunctional v_c (Q j)) ^ (μ + 1)) =
        P tL - P tR := by
  classical
  let leftT (j : Fin (μ + 1)) : ι := if hj : j.1 = 0 then tL else tF ⟨j.1 - 1, by omega⟩
  let rightT (j : Fin (μ + 1)) : ι := if hj : j.1 < μ then tF ⟨j.1, hj⟩ else tR
  have hex (j : Fin (μ + 1)) : ∃ c : ℝ, P (leftT j) - P (rightT j) =
      C c * affineToMvPoly (lineFunctional v_c (Q j)) ^ (μ + 1) := by
    have hA : ∃ (r₁ : Pt) (h₁ : 0 < signedArea v_c (Q j) r₁),
        (mkTriangle v_c (Q j) r₁ h₁).closedSimplex ⊆ K (rightT j) := by
      by_cases hj : j.1 < μ
      · let i : Fin μ := ⟨j.1, hj⟩
        have hji : j = i.castSucc := Fin.ext rfl
        have hpos1 : 0 < signedArea v_c (Q j) (Q i.succ) := by
          rw [hji, signedArea_cycle, signedArea_cycle]; exact hF i
        refine ⟨Q i.succ, hpos1, ?_⟩
        simp only [rightT, hj, ↓reduceDIte]
        have hsub : (mkTriangle v_c (Q j) (Q i.succ) hpos1).closedSimplex =
            (mkTriangle (Q i.castSucc) (Q i.succ) v_c (hF i)).closedSimplex := by
          ext x; rw [mem_closedSimplex_mkTriangle_iff, mem_closedSimplex_mkTriangle_iff, hji]; tauto
        exact hsub.subset.trans (hKF i)
      · have hjlast : j = Fin.last μ := Fin.ext (by simp [Fin.last]; omega)
        subst hjlast; simp only [rightT, hj, ↓reduceDIte]; exact ⟨v_R, hR, hKR⟩
    have hB : ∃ (r₂ : Pt) (h₂ : 0 < signedArea (Q j) v_c r₂),
        (mkTriangle (Q j) v_c r₂ h₂).closedSimplex ⊆ K (leftT j) := by
      by_cases hj : j.1 = 0
      · have hj0 : j = 0 := Fin.ext hj
        subst hj0; simp only [leftT, hj, ↓reduceDIte]; exact ⟨v_L, hL, hKL⟩
      · let i : Fin μ := ⟨j.1 - 1, by omega⟩
        have hji : j = i.succ := Fin.ext (by simp [i]; omega)
        have hpos2 : 0 < signedArea (Q j) v_c (Q i.castSucc) := by
          rw [hji, signedArea_cycle]; exact hF i
        refine ⟨Q i.castSucc, hpos2, ?_⟩
        simp only [leftT, hj, ↓reduceDIte]
        have hsub : (mkTriangle (Q j) v_c (Q i.castSucc) hpos2).closedSimplex =
            (mkTriangle (Q i.castSucc) (Q i.succ) v_c (hF i)).closedSimplex := by
          ext x; rw [mem_closedSimplex_mkTriangle_iff, mem_closedSimplex_mkTriangle_iff, hji]; tauto
        exact hsub.subset.trans (hKF i)
    obtain ⟨_, h₁, hK₁⟩ := hA; obtain ⟨_, h₂, hK₂⟩ := hB
    exact exists_const_cofactor_tri_symm hs h₁ h₂ hK₁ hK₂ (hPdeg _) (hPdeg _) (hPs _) (hPs _)
  let c (j : Fin (μ + 1)) := Classical.choose (hex j)
  have hc (j : Fin (μ + 1)) := Classical.choose_spec (hex j)
  have htel : ∀ k (hk : k < μ),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (μ + 1) ↦ j.1 ≤ k),
        C (c j) * affineToMvPoly (lineFunctional v_c (Q j)) ^ (μ + 1) = P tL - P (tF ⟨k, hk⟩) := by
    intro k; induction k with
    | zero =>
      intro hk
      rw [show Finset.univ.filter (fun j : Fin (μ + 1) ↦ j.1 ≤ 0) = {0} by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_zero, Nat.le_zero], Finset.sum_singleton, ← hc 0]
      simp [leftT, rightT, hk]
    | succ k ih =>
      intro hk
      rw [show Finset.univ.filter (fun j : Fin (μ + 1) ↦ j.1 ≤ k + 1) =
          insert ⟨k + 1, by omega⟩ (Finset.univ.filter (fun j : Fin (μ + 1) ↦ j.1 ≤ k)) by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega, Finset.sum_insert (by simp), ih (by omega), ← hc ⟨k + 1, by omega⟩]
      simp only [leftT, rightT, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, hk]; ring
  refine ⟨c, fun i ↦ by rw [htel i.1 i.2]; ring, ?_⟩
  rw [Fin.sum_univ_castSucc, show ∑ j : Fin μ,
      C (c j.castSucc) * affineToMvPoly (lineFunctional v_c (Q j.castSucc)) ^ (μ + 1) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (μ + 1) ↦ j.1 ≤ μ - 1),
        C (c j) * affineToMvPoly (lineFunctional v_c (Q j)) ^ (μ + 1) by
    refine Finset.sum_nbij Fin.castSucc (fun j _ ↦ by simp; omega)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
      (fun j hj ↦ ⟨⟨j.1, by simp at hj; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl),
    htel (μ - 1) (by omega), ← hc (Fin.last μ)]
  simp only [leftT, rightT, Fin.val_last, show μ ≠ 0 by omega, ↓reduceDIte, lt_self_iff_false]; ring

/-- Pairwise conformality predicate for two triangles in a family `F`. -/
@[expose] def PairConf {ι : Type*} (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (t₁ t₂ : ι) : Prop :=
  (F t₁).closedSimplex ∩ (F t₂).closedSimplex = ∅ ∨
    (∃ v, v ∈ triVertexSet (F t₁) ∧ v ∈ triVertexSet (F t₂) ∧
      (F t₁).closedSimplex ∩ (F t₂).closedSimplex = {v}) ∨
    (∃ u v, s(u, v) ∈ triEdgeSet (F t₁) ∧ s(u, v) ∈ triEdgeSet (F t₂) ∧
      (F t₁).closedSimplex ∩ (F t₂).closedSimplex = segment ℝ u v)

/-- Unfolding equation for `PairConf`. -/
theorem pairConf_def {ι : Type*} (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (t₁ t₂ : ι) :
    PairConf F t₁ t₂ ↔
      (F t₁).closedSimplex ∩ (F t₂).closedSimplex = ∅ ∨
        (∃ v, v ∈ triVertexSet (F t₁) ∧ v ∈ triVertexSet (F t₂) ∧
          (F t₁).closedSimplex ∩ (F t₂).closedSimplex = {v}) ∨
        (∃ u v, s(u, v) ∈ triEdgeSet (F t₁) ∧ s(u, v) ∈ triEdgeSet (F t₂) ∧
          (F t₁).closedSimplex ∩ (F t₂).closedSimplex = segment ℝ u v) :=
  Iff.rfl

/-- Symmetry of `PairConf`. -/
theorem pairConf_symm {ι : Type*} {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {t₁ t₂ : ι} (h : PairConf F t₁ t₂) : PairConf F t₂ t₁ := by
  rcases h with hemp | ⟨v, h1, h2, hv⟩ | ⟨u, v, h1, h2, huv⟩
  · exact Or.inl ((Set.inter_comm _ _).trans hemp)
  · exact Or.inr (Or.inl ⟨v, h2, h1, (Set.inter_comm _ _).trans hv⟩)
  · exact Or.inr (Or.inr ⟨u, v, h2, h1, (Set.inter_comm _ _).trans huv⟩)

end GeometryHelpers

/-! ### 2. Morgan-Scott 7-Triangle Conformal Triangulation $\Delta_{MS}$ -/

section MorganScott

/-- A planar Morgan-Scott 7-triangle configuration $\Delta_{MS}$ with outer triangle `(A, B, C)`
and strictly interior triangle `(a, b, c)` in standard positive orientation and general position
(no outer vertex lies on an extended sideline of `(a, b, c)`). -/
structure MorganScottConfig where
  /-- Outer vertex `A` opposite interior vertex `a`. -/
  A : EuclideanSpace ℝ (Fin 2)
  /-- Outer vertex `B` opposite interior vertex `b`. -/
  B : EuclideanSpace ℝ (Fin 2)
  /-- Outer vertex `C` opposite interior vertex `c`. -/
  C : EuclideanSpace ℝ (Fin 2)
  /-- Inner vertex `a` near outer side `BC`. -/
  a : EuclideanSpace ℝ (Fin 2)
  /-- Inner vertex `b` near outer side `CA`. -/
  b : EuclideanSpace ℝ (Fin 2)
  /-- Inner vertex `c` near outer side `AB`. -/
  c : EuclideanSpace ℝ (Fin 2)
  /-- Positive orientation of `(A, B, C)`. -/
  hABC : 0 < signedArea A B C
  /-- Positive orientation of `(a, b, c)`. -/
  habc : 0 < signedArea a b c
  /-- Positive orientation of `(A, c, b)`. -/
  hAcb : 0 < signedArea A c b
  /-- Positive orientation of `(B, a, c)`. -/
  hBac : 0 < signedArea B a c
  /-- Positive orientation of `(C, b, a)`. -/
  hCba : 0 < signedArea C b a
  /-- Positive orientation of `(A, B, c)`. -/
  hABc : 0 < signedArea A B c
  /-- Positive orientation of `(B, C, a)`. -/
  hBCa : 0 < signedArea B C a
  /-- Positive orientation of `(C, A, b)`. -/
  hCAb : 0 < signedArea C A b
  /-- Interiority of `a` with respect to `AB`. -/
  hABa : 0 < signedArea A B a
  /-- Interiority of `a` with respect to `CA`. -/
  hCAa : 0 < signedArea C A a
  /-- Interiority of `b` with respect to `AB`. -/
  hABb : 0 < signedArea A B b
  /-- Interiority of `b` with respect to `BC`. -/
  hBCb : 0 < signedArea B C b
  /-- Interiority of `c` with respect to `BC`. -/
  hBCc : 0 < signedArea B C c
  /-- Interiority of `c` with respect to `CA`. -/
  hCAc : 0 < signedArea C A c
  /-- General position: `A` does not lie on sideline `ca`. -/
  hcAa : signedArea c A a ≠ 0
  /-- General position: `B` does not lie on sideline `bc`. -/
  hcBb : signedArea c B b ≠ 0
  /-- General position: `B` does not lie on sideline `ab`. -/
  haBb : signedArea a B b ≠ 0
  /-- General position: `C` does not lie on sideline `ca`. -/
  haCc : signedArea a C c ≠ 0
  /-- General position: `C` does not lie on sideline `bc`. -/
  hbCc : signedArea b C c ≠ 0
  /-- General position: `A` does not lie on sideline `ab`. -/
  hbAa : signedArea b A a ≠ 0

namespace MorganScottConfig

variable (Δ : MorganScottConfig)

/-- Cyclic 3-fold rotation `(A, B, C, a, b, c) ↦ (B, C, A, b, c, a)` of a Morgan-Scott
configuration. -/
@[expose] noncomputable def rot : MorganScottConfig where
  A := Δ.B; B := Δ.C; C := Δ.A; a := Δ.b; b := Δ.c; c := Δ.a
  hABC := by rw [signedArea_cycle]; exact Δ.hABC
  habc := by rw [signedArea_cycle]; exact Δ.habc
  hAcb := Δ.hBac; hBac := Δ.hCba; hCba := Δ.hAcb
  hABc := Δ.hBCa; hBCa := Δ.hCAb; hCAb := Δ.hABc
  hABa := Δ.hBCb; hCAa := Δ.hABb; hABb := Δ.hBCc
  hBCb := Δ.hCAc; hBCc := Δ.hCAa; hCAc := Δ.hABa
  hcAa := Δ.haBb; hcBb := Δ.haCc; haBb := Δ.hbCc
  haCc := Δ.hbAa; hbCc := Δ.hcAa; hbAa := Δ.hcBb

/-- The outer planar triangle `(A, B, C)` of a Morgan-Scott configuration. -/
@[expose] noncomputable def outerTriangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkTriangle Δ.A Δ.B Δ.C Δ.hABC

/-- Definitional unfolding of `MorganScottConfig.outerTriangle`. -/
theorem outerTriangle_def : Δ.outerTriangle = mkTriangle Δ.A Δ.B Δ.C Δ.hABC := rfl

/-- The seven planar triangles of $\Delta_{MS}$:
`0: (a, b, c)`, `1: (A, c, b)`, `2: (B, a, c)`, `3: (C, b, a)`,
`4: (A, B, c)`, `5: (B, C, a)`, `6: (C, A, b)`. -/
@[expose] noncomputable def triangles : Fin 7 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))
  | 0 => mkTriangle Δ.a Δ.b Δ.c Δ.habc
  | 1 => mkTriangle Δ.A Δ.c Δ.b Δ.hAcb
  | 2 => mkTriangle Δ.B Δ.a Δ.c Δ.hBac
  | 3 => mkTriangle Δ.C Δ.b Δ.a Δ.hCba
  | 4 => mkTriangle Δ.A Δ.B Δ.c Δ.hABc
  | 5 => mkTriangle Δ.B Δ.C Δ.a Δ.hBCa
  | 6 => mkTriangle Δ.C Δ.A Δ.b Δ.hCAb

/-- Inner edge functional `u` vanishing on `bc`. -/
@[expose] noncomputable def u : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := lineFunctional Δ.b Δ.c
/-- Inner edge functional `v` vanishing on `ca`. -/
@[expose] noncomputable def v : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := lineFunctional Δ.c Δ.a
/-- Inner edge functional `w` vanishing on `ab`. -/
@[expose] noncomputable def w : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := lineFunctional Δ.a Δ.b
/-- Outer ray functional `l₁` vanishing on `cA`. -/
@[expose] noncomputable def l₁ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := lineFunctional Δ.c Δ.A
/-- Outer ray functional `l₂` vanishing on `cB`. -/
@[expose] noncomputable def l₂ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := lineFunctional Δ.c Δ.B
/-- Outer ray functional `l₃` vanishing on `aB`. -/
@[expose] noncomputable def l₃ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := lineFunctional Δ.a Δ.B
/-- Outer ray functional `l₄` vanishing on `aC`. -/
@[expose] noncomputable def l₄ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := lineFunctional Δ.a Δ.C
/-- Outer ray functional `l₅` vanishing on `bC`. -/
@[expose] noncomputable def l₅ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := lineFunctional Δ.b Δ.C
/-- Outer ray functional `l₆` vanishing on `bA`. -/
@[expose] noncomputable def l₆ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := lineFunctional Δ.b Δ.A

/-- Pencil coefficient `a₁` in `l₁ = a₁ • u + b₁ • v`. -/
@[expose] noncomputable def a₁ : ℝ := signedArea Δ.c Δ.A Δ.a / signedArea Δ.a Δ.b Δ.c
/-- Pencil coefficient `b₁` in `l₁ = a₁ • u + b₁ • v`. -/
@[expose] noncomputable def b₁ : ℝ := signedArea Δ.c Δ.A Δ.b / signedArea Δ.a Δ.b Δ.c
/-- Pencil coefficient `a₂` in `l₂ = a₂ • u + b₂ • v`. -/
@[expose] noncomputable def a₂ : ℝ := signedArea Δ.c Δ.B Δ.a / signedArea Δ.a Δ.b Δ.c
/-- Pencil coefficient `b₂` in `l₂ = a₂ • u + b₂ • v`. -/
@[expose] noncomputable def b₂ : ℝ := signedArea Δ.c Δ.B Δ.b / signedArea Δ.a Δ.b Δ.c
/-- Pencil coefficient `a₃` in `l₃ = a₃ • v + b₃ • w`. -/
@[expose] noncomputable def a₃ : ℝ := signedArea Δ.a Δ.B Δ.b / signedArea Δ.a Δ.b Δ.c
/-- Pencil coefficient `b₃` in `l₃ = a₃ • v + b₃ • w`. -/
@[expose] noncomputable def b₃ : ℝ := signedArea Δ.a Δ.B Δ.c / signedArea Δ.a Δ.b Δ.c
/-- Pencil coefficient `a₄` in `l₄ = a₄ • v + b₄ • w`. -/
@[expose] noncomputable def a₄ : ℝ := signedArea Δ.a Δ.C Δ.b / signedArea Δ.a Δ.b Δ.c
/-- Pencil coefficient `b₄` in `l₄ = a₄ • v + b₄ • w`. -/
@[expose] noncomputable def b₄ : ℝ := signedArea Δ.a Δ.C Δ.c / signedArea Δ.a Δ.b Δ.c
/-- Pencil coefficient `a₅` in `l₅ = a₅ • w + b₅ • u`. -/
@[expose] noncomputable def a₅ : ℝ := signedArea Δ.b Δ.C Δ.c / signedArea Δ.a Δ.b Δ.c
/-- Pencil coefficient `b₅` in `l₅ = a₅ • w + b₅ • u`. -/
@[expose] noncomputable def b₅ : ℝ := signedArea Δ.b Δ.C Δ.a / signedArea Δ.a Δ.b Δ.c
/-- Pencil coefficient `a₆` in `l₆ = a₆ • w + b₆ • u`. -/
@[expose] noncomputable def a₆ : ℝ := signedArea Δ.b Δ.A Δ.c / signedArea Δ.a Δ.b Δ.c
/-- Pencil coefficient `b₆` in `l₆ = a₆ • w + b₆ • u`. -/
@[expose] noncomputable def b₆ : ℝ := signedArea Δ.b Δ.A Δ.a / signedArea Δ.a Δ.b Δ.c

/-- Unfolding equation for `MorganScottConfig.a₁`. -/
theorem a₁_def : Δ.a₁ = signedArea Δ.c Δ.A Δ.a / signedArea Δ.a Δ.b Δ.c := rfl
/-- Unfolding equation for `MorganScottConfig.b₁`. -/
theorem b₁_def : Δ.b₁ = signedArea Δ.c Δ.A Δ.b / signedArea Δ.a Δ.b Δ.c := rfl
/-- Unfolding equation for `MorganScottConfig.a₂`. -/
theorem a₂_def : Δ.a₂ = signedArea Δ.c Δ.B Δ.a / signedArea Δ.a Δ.b Δ.c := rfl
/-- Unfolding equation for `MorganScottConfig.b₂`. -/
theorem b₂_def : Δ.b₂ = signedArea Δ.c Δ.B Δ.b / signedArea Δ.a Δ.b Δ.c := rfl
/-- Unfolding equation for `MorganScottConfig.a₃`. -/
theorem a₃_def : Δ.a₃ = signedArea Δ.a Δ.B Δ.b / signedArea Δ.a Δ.b Δ.c := rfl
/-- Unfolding equation for `MorganScottConfig.b₃`. -/
theorem b₃_def : Δ.b₃ = signedArea Δ.a Δ.B Δ.c / signedArea Δ.a Δ.b Δ.c := rfl
/-- Unfolding equation for `MorganScottConfig.a₄`. -/
theorem a₄_def : Δ.a₄ = signedArea Δ.a Δ.C Δ.b / signedArea Δ.a Δ.b Δ.c := rfl
/-- Unfolding equation for `MorganScottConfig.b₄`. -/
theorem b₄_def : Δ.b₄ = signedArea Δ.a Δ.C Δ.c / signedArea Δ.a Δ.b Δ.c := rfl
/-- Unfolding equation for `MorganScottConfig.a₅`. -/
theorem a₅_def : Δ.a₅ = signedArea Δ.b Δ.C Δ.c / signedArea Δ.a Δ.b Δ.c := rfl
/-- Unfolding equation for `MorganScottConfig.b₅`. -/
theorem b₅_def : Δ.b₅ = signedArea Δ.b Δ.C Δ.a / signedArea Δ.a Δ.b Δ.c := rfl
/-- Unfolding equation for `MorganScottConfig.a₆`. -/
theorem a₆_def : Δ.a₆ = signedArea Δ.b Δ.A Δ.c / signedArea Δ.a Δ.b Δ.c := rfl
/-- Unfolding equation for `MorganScottConfig.b₆`. -/
theorem b₆_def : Δ.b₆ = signedArea Δ.b Δ.A Δ.a / signedArea Δ.a Δ.b Δ.c := rfl

/-- Inner edge functional `u` vanishes at `c`. -/
theorem u_c : Δ.u Δ.c = 0 := signedArea_self_right _ _
/-- Inner edge functional `v` vanishes at `c`. -/
theorem v_c : Δ.v Δ.c = 0 := signedArea_self_outer _ _
/-- Inner edge functional `w` is nonzero at `c`. -/
theorem w_c : Δ.w Δ.c ≠ 0 := Δ.habc.ne'
/-- Inner edge functional `v` vanishes at `a`. -/
theorem v_a : Δ.v Δ.a = 0 := signedArea_self_right _ _
/-- Inner edge functional `w` vanishes at `a`. -/
theorem w_a : Δ.w Δ.a = 0 := signedArea_self_outer _ _
/-- Inner edge functional `u` is nonzero at `a`. -/
theorem u_a : Δ.u Δ.a ≠ 0 := by rw [u, lineFunctional_apply, signedArea_cycle]; exact Δ.habc.ne'
/-- Inner edge functional `w` vanishes at `b`. -/
theorem w_b : Δ.w Δ.b = 0 := signedArea_self_right _ _
/-- Inner edge functional `u` vanishes at `b`. -/
theorem u_b : Δ.u Δ.b = 0 := signedArea_self_outer _ _
/-- Inner edge functional `v` is nonzero at `b`. -/
theorem v_b : Δ.v Δ.b ≠ 0 := by
  rw [v, lineFunctional_apply, signedArea_cycle, signedArea_cycle]; exact Δ.habc.ne'

/-- Pencil decomposition of the ray `lineFunctional r P` at vertex `r` in terms of the two
incident edges `lineFunctional q r` and `lineFunctional r p` of a non-degenerate triangle
`(p, q, r)`. -/
theorem pencil_decomp_gen (p q r P : EuclideanSpace ℝ (Fin 2)) (hpos : signedArea p q r ≠ 0) :
    lineFunctional r P =
      (signedArea r P p / signedArea p q r) • lineFunctional q r +
        (signedArea r P q / signedArea p q r) • lineFunctional r p := by
  ext x
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    lineFunctional_apply, signedArea_def]
  have hd : (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) ≠ 0 := fun h ↦
    hpos (by rw [signedArea_def, h]; ring)
  field_simp [hd]; ring

private lemma rot_a₁ : Δ.rot.a₁ = Δ.a₃ := by dsimp [a₁, a₃, rot]; congr 1; exact signedArea_cycle ..
private lemma rot_b₁ : Δ.rot.b₁ = Δ.b₃ := by dsimp [b₁, b₃, rot]; congr 1; exact signedArea_cycle ..
private lemma rot_a₂ : Δ.rot.a₂ = Δ.a₄ := by dsimp [a₂, a₄, rot]; congr 1; exact signedArea_cycle ..
private lemma rot_b₂ : Δ.rot.b₂ = Δ.b₄ := by dsimp [b₂, b₄, rot]; congr 1; exact signedArea_cycle ..
private lemma rot2_a₁ : Δ.rot.rot.a₁ = Δ.a₅ := by
  dsimp [a₁, a₅, rot]; congr 1; rw [signedArea_cycle, signedArea_cycle]
private lemma rot2_b₁ : Δ.rot.rot.b₁ = Δ.b₅ := by
  dsimp [b₁, b₅, rot]; congr 1; rw [signedArea_cycle, signedArea_cycle]
private lemma rot2_a₂ : Δ.rot.rot.a₂ = Δ.a₆ := by
  dsimp [a₂, a₆, rot]; congr 1; rw [signedArea_cycle, signedArea_cycle]
private lemma rot2_b₂ : Δ.rot.rot.b₂ = Δ.b₆ := by
  dsimp [b₂, b₆, rot]; congr 1; rw [signedArea_cycle, signedArea_cycle]

/-- Pencil decomposition `l₁ = a₁ • u + b₁ • v` at vertex `c`. -/
theorem l₁_eq : Δ.l₁ = Δ.a₁ • Δ.u + Δ.b₁ • Δ.v := pencil_decomp_gen Δ.a Δ.b Δ.c Δ.A Δ.habc.ne'
/-- Pencil decomposition `l₂ = a₂ • u + b₂ • v` at vertex `c`. -/
theorem l₂_eq : Δ.l₂ = Δ.a₂ • Δ.u + Δ.b₂ • Δ.v := pencil_decomp_gen Δ.a Δ.b Δ.c Δ.B Δ.habc.ne'
/-- Pencil decomposition `l₃ = a₃ • v + b₃ • w` at vertex `a`. -/
theorem l₃_eq : Δ.l₃ = Δ.a₃ • Δ.v + Δ.b₃ • Δ.w := Δ.rot_a₁ ▸ Δ.rot_b₁ ▸ Δ.rot.l₁_eq
/-- Pencil decomposition `l₄ = a₄ • v + b₄ • w` at vertex `a`. -/
theorem l₄_eq : Δ.l₄ = Δ.a₄ • Δ.v + Δ.b₄ • Δ.w := Δ.rot_a₂ ▸ Δ.rot_b₂ ▸ Δ.rot.l₂_eq
/-- Pencil decomposition `l₅ = a₅ • w + b₅ • u` at vertex `b`. -/
theorem l₅_eq : Δ.l₅ = Δ.a₅ • Δ.w + Δ.b₅ • Δ.u := Δ.rot2_a₁ ▸ Δ.rot2_b₁ ▸ Δ.rot.rot.l₁_eq
/-- Pencil decomposition `l₆ = a₆ • w + b₆ • u` at vertex `b`. -/
theorem l₆_eq : Δ.l₆ = Δ.a₆ • Δ.w + Δ.b₆ • Δ.u := Δ.rot2_a₂ ▸ Δ.rot2_b₂ ▸ Δ.rot.rot.l₂_eq

/-- Pencil coefficient `a₁` is nonzero. -/
theorem a₁_ne_zero : Δ.a₁ ≠ 0 := div_ne_zero Δ.hcAa Δ.habc.ne'
/-- Pencil coefficient `b₁` is nonzero. -/
theorem b₁_ne_zero : Δ.b₁ ≠ 0 := div_ne_zero (by
  rw [signedArea_swap_left]; exact neg_ne_zero.mpr Δ.hAcb.ne') Δ.habc.ne'
/-- Pencil coefficient `a₂` is nonzero. -/
theorem a₂_ne_zero : Δ.a₂ ≠ 0 := div_ne_zero (by
  rw [signedArea_cycle, signedArea_cycle]; exact Δ.hBac.ne') Δ.habc.ne'
/-- Pencil coefficient `b₂` is nonzero. -/
theorem b₂_ne_zero : Δ.b₂ ≠ 0 := div_ne_zero Δ.hcBb Δ.habc.ne'
/-- Pencil coefficient `a₃` is nonzero. -/
theorem a₃_ne_zero : Δ.a₃ ≠ 0 := Δ.rot_a₁ ▸ Δ.rot.a₁_ne_zero
/-- Pencil coefficient `b₃` is nonzero. -/
theorem b₃_ne_zero : Δ.b₃ ≠ 0 := Δ.rot_b₁ ▸ Δ.rot.b₁_ne_zero
/-- Pencil coefficient `a₄` is nonzero. -/
theorem a₄_ne_zero : Δ.a₄ ≠ 0 := Δ.rot_a₂ ▸ Δ.rot.a₂_ne_zero
/-- Pencil coefficient `b₄` is nonzero. -/
theorem b₄_ne_zero : Δ.b₄ ≠ 0 := Δ.rot_b₂ ▸ Δ.rot.b₂_ne_zero
/-- Pencil coefficient `a₅` is nonzero. -/
theorem a₅_ne_zero : Δ.a₅ ≠ 0 := Δ.rot2_a₁ ▸ Δ.rot.rot.a₁_ne_zero
/-- Pencil coefficient `b₅` is nonzero. -/
theorem b₅_ne_zero : Δ.b₅ ≠ 0 := Δ.rot2_b₁ ▸ Δ.rot.rot.b₁_ne_zero
/-- Pencil coefficient `a₆` is nonzero. -/
theorem a₆_ne_zero : Δ.a₆ ≠ 0 := Δ.rot2_a₂ ▸ Δ.rot.rot.a₂_ne_zero
/-- Pencil coefficient `b₆` is nonzero. -/
theorem b₆_ne_zero : Δ.b₆ ≠ 0 := Δ.rot2_b₂ ▸ Δ.rot.rot.b₂_ne_zero

private lemma pencil_det_eq (p q r P Q : Pt) (hpos : signedArea p q r ≠ 0) :
    (signedArea r P p / signedArea p q r) * (signedArea r Q q / signedArea p q r) -
      (signedArea r Q p / signedArea p q r) * (signedArea r P q / signedArea p q r) =
      signedArea P Q r / signedArea p q r := by
  have hd : (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) ≠ 0 := fun h ↦
    hpos (by rw [signedArea_def, h]; ring)
  simp only [signedArea_def]; field_simp [hd]; ring

/-- Two rays from `r` through `P` and `Q` have distinct pencil ratios when `signedArea P Q r ≠ 0`.
-/
theorem pencil_ratio_ne {p q r P Q : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < signedArea p q r)
    (hPQr : signedArea P Q r ≠ 0) (haP : signedArea r P p ≠ 0) (haQ : signedArea r Q p ≠ 0) :
    (signedArea r P q / signedArea p q r) / (signedArea r P p / signedArea p q r) ≠
      (signedArea r Q q / signedArea p q r) / (signedArea r Q p / signedArea p q r) := by
  intro heq
  have h0 : (signedArea r P p / signedArea p q r) * (signedArea r Q q / signedArea p q r) -
      (signedArea r Q p / signedArea p q r) * (signedArea r P q / signedArea p q r) = 0 := by
    field_simp [hpos.ne', haP, haQ] at heq ⊢; linarith
  rw [pencil_det_eq p q r P Q hpos.ne'] at h0; exact div_ne_zero hPQr hpos.ne' h0

/-- The two outer rays at `c` have distinct pencil ratios. -/
theorem ratio_c_ne : Δ.b₁ / Δ.a₁ ≠ Δ.b₂ / Δ.a₂ :=
  pencil_ratio_ne Δ.habc Δ.hABc.ne' Δ.hcAa (by
    rw [signedArea_cycle, signedArea_cycle]; exact Δ.hBac.ne')

/-- The two outer rays at `a` have distinct pencil ratios. -/
theorem ratio_a_ne : Δ.b₃ / Δ.a₃ ≠ Δ.b₄ / Δ.a₄ :=
  Δ.rot_a₁ ▸ Δ.rot_b₁ ▸ Δ.rot_a₂ ▸ Δ.rot_b₂ ▸ Δ.rot.ratio_c_ne

/-- The two outer rays at `b` have distinct pencil ratios. -/
theorem ratio_b_ne : Δ.b₅ / Δ.a₅ ≠ Δ.b₆ / Δ.a₆ :=
  Δ.rot2_a₁ ▸ Δ.rot2_b₁ ▸ Δ.rot2_a₂ ▸ Δ.rot2_b₂ ▸ Δ.rot.rot.ratio_c_ne

private lemma exists_wedge_weights {x₁ y₁ x₂ y₂ : ℝ} (hx₁ : x₁ < 0) (hy₂ : y₂ < 0)
    (hdet : 0 < x₁ * y₂ - y₁ * x₂) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α * x₁ + β * y₁ < 0 ∧ α * x₂ + β * y₂ < 0 := by
  by_cases h1 : y₁ ≤ 0 <;> by_cases h2 : x₂ ≤ 0
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, by linarith, by linarith⟩
  · have hx₂ : 0 < x₂ := not_le.mp h2
    have hα : 0 < (-y₂) / (2 * x₂) := div_pos (neg_pos.mpr hy₂) (by linarith)
    refine ⟨(-y₂) / (2 * x₂), 1, hα, zero_lt_one, by linarith [mul_neg_of_pos_of_neg hα hx₁], ?_⟩
    rw [show (-y₂) / (2 * x₂) * x₂ + 1 * y₂ = y₂ / 2 by field_simp [hx₂.ne']; ring]; linarith
  · have hy₁ : 0 < y₁ := not_le.mp h1
    have hβ : 0 < (-x₁) / (2 * y₁) := div_pos (neg_pos.mpr hx₁) (by linarith)
    refine ⟨1, (-x₁) / (2 * y₁), zero_lt_one, hβ, ?_, by linarith [mul_neg_of_pos_of_neg hβ hy₂]⟩
    rw [show 1 * x₁ + (-x₁) / (2 * y₁) * y₁ = x₁ / 2 by field_simp [hy₁.ne']; ring]; linarith
  · have hy₁ : 0 < y₁ := not_le.mp h1; have hx₂ : 0 < x₂ := not_le.mp h2
    refine ⟨y₁ / (-x₁) + (-y₂) / x₂, 2,
      add_pos (div_pos hy₁ (neg_pos.mpr hx₁)) (div_pos (neg_pos.mpr hy₂) hx₂), zero_lt_two, ?_, ?_⟩
    · rw [show (y₁ / (-x₁) + (-y₂) / x₂) * x₁ + 2 * y₁ = (y₁ * x₂ - x₁ * y₂) / x₂ by
        field_simp [hx₁.ne, hx₂.ne']; ring]; exact div_neg_of_neg_of_pos (by linarith) hx₂
    · rw [show (y₁ / (-x₁) + (-y₂) / x₂) * x₂ + 2 * y₂ = (y₁ * x₂ - x₁ * y₂) / (-x₁) by
        field_simp [hx₁.ne, hx₂.ne']; ring]
      exact div_neg_of_neg_of_pos (by linarith) (neg_pos.mpr hx₁)

/-- Existence of separating lines through vertex `r` between the inner wedge `(p, q)` and the
outer wedge `(P, Q)` in a Morgan-Scott-type configuration. -/
theorem exists_wedge_sep_at_vertex {p q r P Q : EuclideanSpace ℝ (Fin 2)}
    (hpqr : 0 < signedArea p q r) (hPrq : 0 < signedArea P r q) (hQpr : 0 < signedArea Q p r)
    (hPQr : 0 < signedArea P Q r) :
    (∃ ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, ℓ r = 0 ∧ 0 < ℓ p ∧ 0 < ℓ q ∧ ℓ P < 0 ∧ ℓ Q < 0) ∧
    (∃ ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, ℓ r = 0 ∧ 0 < ℓ p ∧ ℓ q < 0 ∧ ℓ P < 0 ∧ 0 < ℓ Q) := by
  let u₀ := lineFunctional q r; let v₀ := lineFunctional r p
  have hup : 0 < u₀ p := by change 0 < signedArea q r p; rw [signedArea_cycle]; exact hpqr
  have hvq : 0 < v₀ q := by
    change 0 < signedArea r p q; rw [signedArea_cycle, signedArea_cycle]; exact hpqr
  have huP : u₀ P < 0 := signedArea_neg_rev hPrq
  have hvQ : v₀ Q < 0 := signedArea_neg_rev hQpr
  have hdet : 0 < u₀ P * v₀ Q - v₀ P * u₀ Q := by
    have he := pencil_det_eq p q r P Q hpqr.ne'
    have h1 : (signedArea r P p / signedArea p q r) * (signedArea r Q q / signedArea p q r) -
        (signedArea r Q p / signedArea p q r) * (signedArea r P q / signedArea p q r) =
        (u₀ P * v₀ Q - v₀ P * u₀ Q) / (signedArea p q r ^ 2) := by
      rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, ← sq]; congr 1
      simp only [u₀, v₀, lineFunctional_apply, signedArea_def]; ring
    rw [h1] at he
    exact pos_of_mul_pos_left (he ▸ div_pos hPQr hpqr) (inv_nonneg.mpr (sq_nonneg _))
  have hvp : v₀ p = 0 := signedArea_self_right _ _
  have huq : u₀ q = 0 := signedArea_self_outer _ _
  constructor
  · obtain ⟨α, β, hα, hβ, hP, hQ⟩ := exists_wedge_weights huP hvQ hdet
    exact ⟨α • u₀ + β • v₀, by simp [u₀, v₀, signedArea_self_right, signedArea_self_outer],
      by simp [hvp, mul_pos hα hup], by simp [huq, mul_pos hβ hvq], hP, hQ⟩
  · obtain ⟨α, β, hα, hβ, hP, hQ⟩ := exists_wedge_weights (x₁ := u₀ P) (y₁ := -v₀ P)
      (x₂ := -u₀ Q) (y₂ := v₀ Q) huP hvQ (by linarith)
    exact ⟨α • u₀ - β • v₀, by simp [u₀, v₀, signedArea_self_right, signedArea_self_outer],
      by simp [hvp, mul_pos hα hup], by simp [huq, neg_lt_zero.mpr (mul_pos hβ hvq)],
      by change α * u₀ P - β * v₀ P < 0; linarith, by change 0 < α * u₀ Q - β * v₀ Q; linarith⟩

private lemma pair_0_1 :
    s(Δ.b, Δ.c) ∈ triEdgeSet (Δ.triangles 0) ∧ s(Δ.b, Δ.c) ∈ triEdgeSet (Δ.triangles 1) ∧
    (Δ.triangles 0).closedSimplex ∩ (Δ.triangles 1).closedSimplex = segment ℝ Δ.b Δ.c :=
  inter_eq_segment_of_sep (-Δ.u) (i₀ := 1) (i₁ := 2) (i₂ := 0) (j₀ := 2) (j₁ := 1) (j₂ := 0)
    (by decide) (by decide) rfl rfl rfl rfl (by simp [Δ.u_b])
    (by simp [Δ.u_c])
    (by rw [neg_affine_apply, triangles, mkTriangle_points_zero, u, lineFunctional_apply,
        neg_lt_zero, signedArea_cycle]; exact Δ.habc)
    (by rw [neg_affine_apply, triangles, mkTriangle_points_zero, u, lineFunctional_apply, neg_pos]
        exact signedArea_neg_rev Δ.hAcb)

private lemma pair_0_4 :
    Δ.c ∈ triVertexSet (Δ.triangles 0) ∧ Δ.c ∈ triVertexSet (Δ.triangles 4) ∧
    (Δ.triangles 0).closedSimplex ∩ (Δ.triangles 4).closedSimplex = {Δ.c} := by
  obtain ⟨ℓ, hℓc, hℓa, hℓb, hℓA, hℓB⟩ :=
    (exists_wedge_sep_at_vertex Δ.habc Δ.hAcb Δ.hBac Δ.hABc).1
  exact inter_eq_singleton_of_sep_right (-ℓ) (i₀ := 2) (j₀ := 2) rfl rfl (neg_eq_zero.mpr hℓc)
    (forall_fin3 (by change -(ℓ Δ.a) ≤ 0; linarith) (by change -(ℓ Δ.b) ≤ 0; linarith)
      (by change -(ℓ Δ.c) ≤ 0; linarith))
    (fun j hj ↦ by fin_cases j <;> simp [triangles] at hj ⊢ <;> linarith)

private lemma pair_1_2 :
    Δ.c ∈ triVertexSet (Δ.triangles 1) ∧ Δ.c ∈ triVertexSet (Δ.triangles 2) ∧
    (Δ.triangles 1).closedSimplex ∩ (Δ.triangles 2).closedSimplex = {Δ.c} := by
  obtain ⟨ℓ, hℓc, hℓa, hℓb, hℓA, hℓB⟩ :=
    (exists_wedge_sep_at_vertex Δ.habc Δ.hAcb Δ.hBac Δ.hABc).2
  exact inter_eq_singleton_of_sep_right ℓ (i₀ := 1) (j₀ := 2) rfl rfl hℓc
    (forall_fin3 (by change ℓ Δ.A ≤ 0; linarith) (by change ℓ Δ.c ≤ 0; linarith)
      (by change ℓ Δ.b ≤ 0; linarith))
    (fun j hj ↦ by fin_cases j <;> simp [triangles] at hj ⊢ <;> linarith)

private lemma pair_1_4 :
    s(Δ.A, Δ.c) ∈ triEdgeSet (Δ.triangles 1) ∧ s(Δ.A, Δ.c) ∈ triEdgeSet (Δ.triangles 4) ∧
    (Δ.triangles 1).closedSimplex ∩ (Δ.triangles 4).closedSimplex = segment ℝ Δ.A Δ.c :=
  inter_eq_segment_of_sep Δ.l₁ (i₀ := 0) (i₁ := 1) (i₂ := 2) (j₀ := 0) (j₁ := 2) (j₂ := 1)
    (by decide) (by decide) rfl rfl rfl rfl (signedArea_self_right _ _) (signedArea_self_outer _ _)
    (by simp only [triangles, mkTriangle_points_two, l₁, lineFunctional_apply]
        rw [signedArea_swap_left]; exact neg_lt_zero.mpr Δ.hAcb)
    (by simp only [triangles, mkTriangle_points_one, l₁, lineFunctional_apply]
        rw [signedArea_cycle, signedArea_cycle]; exact Δ.hABc)

private lemma pair_1_6 :
    s(Δ.b, Δ.A) ∈ triEdgeSet (Δ.triangles 1) ∧ s(Δ.b, Δ.A) ∈ triEdgeSet (Δ.triangles 6) ∧
    (Δ.triangles 1).closedSimplex ∩ (Δ.triangles 6).closedSimplex = segment ℝ Δ.b Δ.A :=
  inter_eq_segment_of_sep (-Δ.l₆) (i₀ := 2) (i₁ := 0) (i₂ := 1) (j₀ := 2) (j₁ := 1) (j₂ := 0)
    (by decide) (by decide) rfl rfl rfl rfl
    (by rw [neg_affine_apply, l₆, lineFunctional_apply, signedArea_self_outer, neg_zero])
    (by rw [neg_affine_apply, l₆, lineFunctional_apply, signedArea_self_right, neg_zero])
    (by rw [neg_affine_apply, triangles, mkTriangle_points_one, l₆, lineFunctional_apply,
        neg_lt_zero, signedArea_cycle, signedArea_cycle]; exact Δ.hAcb)
    (by rw [neg_affine_apply, triangles, mkTriangle_points_zero, l₆, lineFunctional_apply, neg_pos]
        exact signedArea_neg_rev Δ.hCAb)

private lemma pair_4_5 :
    Δ.B ∈ triVertexSet (Δ.triangles 4) ∧ Δ.B ∈ triVertexSet (Δ.triangles 5) ∧
    (Δ.triangles 4).closedSimplex ∩ (Δ.triangles 5).closedSimplex = {Δ.B} :=
  inter_eq_singleton_of_sep_right (T₁ := Δ.triangles 4) (T₂ := Δ.triangles 5) Δ.l₂
    (i₀ := 1) (j₀ := 0) rfl rfl (signedArea_self_right _ _)
    (forall_fin3 (by change signedArea Δ.c Δ.B Δ.A ≤ 0; exact (signedArea_neg_rev Δ.hABc).le)
      (by simp [triangles, l₂, signedArea_self_right])
      (by simp [triangles, l₂, signedArea_self_outer]))
    (fun j hj ↦ by
      fin_cases j
      · exact absurd rfl hj
      · change 0 < signedArea Δ.c Δ.B Δ.C
        rw [show signedArea Δ.c Δ.B Δ.C = signedArea Δ.B Δ.C Δ.c by
          simp only [signedArea_def]; ring]
        exact Δ.hBCc
      · change 0 < signedArea Δ.c Δ.B Δ.a; rw [signedArea_cycle, signedArea_cycle]; exact Δ.hBac)

private lemma pair_1_5 : (Δ.triangles 1).closedSimplex ∩ (Δ.triangles 5).closedSimplex = ∅ := by
  have huA : Δ.u Δ.A < 0 := signedArea_neg_rev Δ.hAcb
  have hua : 0 < Δ.u Δ.a := by rw [u, lineFunctional_apply, signedArea_cycle]; exact Δ.habc
  have hsum (Z : Pt) : Δ.u Z + Δ.v Z + Δ.w Z = signedArea Δ.a Δ.b Δ.c := by
    simp only [u, v, w, lineFunctional_apply, signedArea_def]; ring
  have hvB : Δ.v Δ.B < 0 := signedArea_neg_rev Δ.hBac
  have hwC : Δ.w Δ.C < 0 := signedArea_neg_rev Δ.hCba
  by_cases huB : Δ.u Δ.B < 0
  · have hwB : 0 < Δ.w Δ.B := by linarith [hsum Δ.B, Δ.habc]
    refine inter_eq_empty_of_sep_lt Δ.l₃ (forall_fin3
      (by change signedArea Δ.a Δ.B Δ.A < 0; exact signedArea_neg_rev Δ.hABa)
      (by change signedArea Δ.a Δ.B Δ.c < 0; rw [signedArea_swap_left]
          exact neg_lt_zero.mpr Δ.hBac)
      (by change signedArea Δ.a Δ.B Δ.b < 0; rw [signedArea_swap]; exact neg_lt_zero.mpr hwB))
      (forall_fin3 (by change 0 ≤ signedArea Δ.a Δ.B Δ.B; rw [signedArea_self_right])
        (by change 0 ≤ signedArea Δ.a Δ.B Δ.C; rw [signedArea_cycle, signedArea_cycle]
            exact Δ.hBCa.le)
        (by change 0 ≤ signedArea Δ.a Δ.B Δ.a; rw [signedArea_self_outer]))
  · by_cases huC : Δ.u Δ.C < 0
    · have hvC : 0 < Δ.v Δ.C := by linarith [hsum Δ.C, Δ.habc]
      refine inter_eq_empty_of_sep_lt (-Δ.l₄) (forall_fin3
        (by change -signedArea Δ.a Δ.C Δ.A < 0; rw [neg_lt_zero, signedArea_cycle, signedArea_cycle]
            exact Δ.hCAa)
        (by change -signedArea Δ.a Δ.C Δ.c < 0; rw [signedArea_cycle]; exact neg_lt_zero.mpr hvC)
        (by change -signedArea Δ.a Δ.C Δ.b < 0; rw [neg_lt_zero, signedArea_cycle, signedArea_cycle]
            exact Δ.hCba))
        (forall_fin3
          (by change 0 ≤ -signedArea Δ.a Δ.C Δ.B; linarith [signedArea_neg_rev Δ.hBCa])
          (by change 0 ≤ -signedArea Δ.a Δ.C Δ.C; rw [signedArea_self_right, neg_zero])
          (by change 0 ≤ -signedArea Δ.a Δ.C Δ.a; rw [signedArea_self_outer, neg_zero]))
    · have huB' : 0 ≤ Δ.u Δ.B := not_lt.mp huB; have huC' : 0 ≤ Δ.u Δ.C := not_lt.mp huC
      refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx5⟩ ↦ ?_
      have hux0 : Δ.u x = 0 := le_antisymm
        (affineMap_le_of_mem_closedSimplex (forall_fin3 huA.le Δ.u_c.le Δ.u_b.le) hx1)
        (affineMap_nonneg_of_mem_closedSimplex (forall_fin3 huB' huC' hua.le) hx5)
      have hx_cb : x ∈ segment ℝ Δ.c Δ.b := by
        simpa [triangles] using mem_segment_of_affineMap_eq_zero (ℓ := Δ.u) (i₀ := 1) (i₁ := 2)
          (i₂ := 0) (by simpa [triangles] using Δ.u_c.le) (by simpa [triangles] using Δ.u_b.le)
          (by simpa [triangles] using huA) (by decide) (by decide) (by decide) hx1 hux0
      have hx_BC : x ∈ segment ℝ Δ.B Δ.C := by
        simpa [triangles] using mem_segment_of_affineMap_eq_zero (ℓ := -Δ.u) (i₀ := 0) (i₁ := 1)
          (i₂ := 2) (by change -(Δ.u Δ.B) ≤ 0; linarith) (by change -(Δ.u Δ.C) ≤ 0; linarith)
          (by change -(Δ.u Δ.a) < 0; linarith) (by decide) (by decide) (by decide)
          hx5 (neg_eq_zero.mpr hux0)
      rw [segment_eq_image] at hx_cb; obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hx_cb
      have heq := affineMap_apply_convex2 (lineFunctional Δ.B Δ.C)
        (p₀ := Δ.c) (p₁ := Δ.b) (α₀ := 1 - s) (α₁ := s) (by ring)
      simp only [lineFunctional_apply] at heq
      have hpos_BC : 0 < signedArea Δ.B Δ.C ((1 - s) • Δ.c + s • Δ.b) := by
        rw [heq]; rcases eq_or_lt_of_le hs0 with rfl | hs0'
        · simp [Δ.hBCc]
        · nlinarith [mul_nonneg (show 0 ≤ 1 - s by linarith) Δ.hBCc.le, mul_pos hs0' Δ.hBCb]
      have hzero_BC : signedArea Δ.B Δ.C ((1 - s) • Δ.c + s • Δ.b) = 0 :=
        mem_segment_zero_lineFunctional hx_BC
      linarith

private def rotIdx : Fin 7 → Fin 7
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 5 | 5 => 6 | 6 => 4

private lemma rot_triangles_closedSimplex (t : Fin 7) :
    (Δ.rot.triangles t).closedSimplex = (Δ.triangles (rotIdx t)).closedSimplex := by
  fin_cases t
  · exact (mkTriangle_closedSimplex_cycle Δ.habc (by rw [signedArea_cycle]; exact Δ.habc)).symm
  all_goals rfl

private lemma rot_triangles_triVertexSet (t : Fin 7) :
    triVertexSet (Δ.rot.triangles t) = triVertexSet (Δ.triangles (rotIdx t)) := by
  fin_cases t
  · ext x; simp [triangles, rot, mkTriangle, rotIdx]; tauto
  all_goals rfl

private lemma rot_triangles_triEdgeSet (t : Fin 7) :
    triEdgeSet (Δ.rot.triangles t) = triEdgeSet (Δ.triangles (rotIdx t)) := by
  fin_cases t
  · ext e; simp [triangles, rot, mkTriangle, rotIdx]; tauto
  all_goals rfl

private lemma rot_transfer {t₁ t₂ s₁ s₂ : Fin 7} (h1 : rotIdx t₁ = s₁) (h2 : rotIdx t₂ = s₂)
    (h : PairConf Δ.rot.triangles t₁ t₂) : PairConf Δ.triangles s₁ s₂ := by
  subst h1 h2
  simpa only [PairConf, rot_triangles_closedSimplex, rot_triangles_triVertexSet,
    rot_triangles_triEdgeSet] using h

private lemma fin7_cases {P : Fin 7 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (t : Fin 7) : P t := by fin_cases t <;> assumption

private lemma pairConf_of_lt (t₁ t₂ : Fin 7) (hlt : t₁ < t₂) : PairConf Δ.triangles t₁ t₂ := by
  have c01 (C : MorganScottConfig) : PairConf C.triangles 0 1 := Or.inr (Or.inr ⟨_, _, C.pair_0_1⟩)
  have c04 (C : MorganScottConfig) : PairConf C.triangles 0 4 := Or.inr (Or.inl ⟨_, C.pair_0_4⟩)
  have c12 (C : MorganScottConfig) : PairConf C.triangles 1 2 := Or.inr (Or.inl ⟨_, C.pair_1_2⟩)
  have c14 (C : MorganScottConfig) : PairConf C.triangles 1 4 := Or.inr (Or.inr ⟨_, _, C.pair_1_4⟩)
  have c16 (C : MorganScottConfig) : PairConf C.triangles 1 6 := Or.inr (Or.inr ⟨_, _, C.pair_1_6⟩)
  have c45 (C : MorganScottConfig) : PairConf C.triangles 4 5 := Or.inr (Or.inl ⟨_, C.pair_4_5⟩)
  have c15 (C : MorganScottConfig) : PairConf C.triangles 1 5 := Or.inl C.pair_1_5
  let no {a b : Fin 7} (h : ¬ a < b) : a < b → PairConf Δ.triangles a b := fun h' ↦ absurd h' h
  revert hlt; revert t₂; revert t₁; refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fin7_cases (no (by decide)) (fun _ ↦ c01 Δ) (fun _ ↦ Δ.rot_transfer rfl rfl (c01 Δ.rot))
      (fun _ ↦ Δ.rot_transfer rfl rfl (Δ.rot.rot_transfer rfl rfl (c01 Δ.rot.rot)))
      (fun _ ↦ c04 Δ) (fun _ ↦ Δ.rot_transfer rfl rfl (c04 Δ.rot))
      (fun _ ↦ Δ.rot_transfer rfl rfl (Δ.rot.rot_transfer rfl rfl (c04 Δ.rot.rot)))
  · exact fin7_cases (no (by decide)) (no (by decide)) (fun _ ↦ c12 Δ)
      (fun _ ↦ pairConf_symm (Δ.rot_transfer rfl rfl (Δ.rot.rot_transfer rfl rfl (c12 Δ.rot.rot))))
      (fun _ ↦ c14 Δ) (fun _ ↦ c15 Δ) (fun _ ↦ c16 Δ)
  · exact fin7_cases (no (by decide)) (no (by decide)) (no (by decide))
      (fun _ ↦ Δ.rot_transfer rfl rfl (c12 Δ.rot)) (fun _ ↦ Δ.rot_transfer rfl rfl (c16 Δ.rot))
      (fun _ ↦ Δ.rot_transfer rfl rfl (c14 Δ.rot)) (fun _ ↦ Δ.rot_transfer rfl rfl (c15 Δ.rot))
  · exact fin7_cases (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide))
      (fun _ ↦ Δ.rot_transfer rfl rfl (Δ.rot.rot_transfer rfl rfl (c15 Δ.rot.rot)))
      (fun _ ↦ Δ.rot_transfer rfl rfl (Δ.rot.rot_transfer rfl rfl (c16 Δ.rot.rot)))
      (fun _ ↦ Δ.rot_transfer rfl rfl (Δ.rot.rot_transfer rfl rfl (c14 Δ.rot.rot)))
  · exact fin7_cases (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide))
      (no (by decide)) (fun _ ↦ c45 Δ)
      (fun _ ↦ pairConf_symm (Δ.rot_transfer rfl rfl (Δ.rot.rot_transfer rfl rfl (c45 Δ.rot.rot))))
  · exact fin7_cases (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide))
      (no (by decide)) (no (by decide)) (fun _ ↦ Δ.rot_transfer rfl rfl (c45 Δ.rot))
  · exact fun _ h ↦ absurd h (by omega)

/-- The 7-triangle Morgan-Scott configuration `Δ.triangles` is a conformal planar triangulation. -/
theorem isConformalTriangulation : IsConformalTriangulation Δ.triangles := fun t₁ t₂ hne ↦
  (lt_or_gt_of_ne hne).elim (Δ.pairConf_of_lt t₁ t₂) fun hgt ↦
    pairConf_symm (Δ.pairConf_of_lt t₂ t₁ hgt)

private lemma triangles_subset_outerTriangle (t : Fin 7) :
    (Δ.triangles t).closedSimplex ⊆ Δ.outerTriangle.closedSimplex := by
  have ha : Δ.a ∈ Δ.outerTriangle.closedSimplex :=
    (mem_closedSimplex_mkTriangle_iff Δ.hABC).mpr ⟨Δ.hABa.le, Δ.hBCa.le, Δ.hCAa.le⟩
  have hb : Δ.b ∈ Δ.outerTriangle.closedSimplex :=
    (mem_closedSimplex_mkTriangle_iff Δ.hABC).mpr ⟨Δ.hABb.le, Δ.hBCb.le, Δ.hCAb.le⟩
  have hc : Δ.c ∈ Δ.outerTriangle.closedSimplex :=
    (mem_closedSimplex_mkTriangle_iff Δ.hABC).mpr ⟨Δ.hABc.le, Δ.hBCc.le, Δ.hCAc.le⟩
  have hA := Δ.outerTriangle.point_mem_closedSimplex 0
  have hB := Δ.outerTriangle.point_mem_closedSimplex 1
  have hC := Δ.outerTriangle.point_mem_closedSimplex 2
  rw [Affine.Simplex.closedSimplex_def]
  refine convexHull_min (fun x ⟨i, hi⟩ ↦ hi ▸ ?_) Δ.outerTriangle.convex_closedSimplex
  fin_cases t <;> fin_cases i <;>
    simp only [triangles, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two] <;> assumption

/-- The union of the 7 closed triangles of $\Delta_{MS}$ equals the closed outer triangle
`(A, B, C)`. -/
theorem triDomain_eq : triDomain Δ.triangles = Δ.outerTriangle.closedSimplex := by
  refine triDomain_eq_of_sum_triArea_eq Δ.outerTriangle Δ.triangles Δ.isConformalTriangulation
    Δ.triangles_subset_outerTriangle ?_
  rw [Fin.sum_univ_seven]
  simp only [triangles, outerTriangle, mkTriangle_points_zero, mkTriangle_points_one,
    mkTriangle_points_two, triArea_def, abs_of_pos Δ.habc, abs_of_pos Δ.hAcb,
    abs_of_pos Δ.hBac, abs_of_pos Δ.hCba, abs_of_pos Δ.hABc, abs_of_pos Δ.hBCa,
    abs_of_pos Δ.hCAb, abs_of_pos Δ.hABC]
  simp only [signedArea_def]; ring

/-! ### 3. Four-Cell Partition and $S_1^0$ Singularity Dichotomy -/

/-- The 4-cell polygonal partition of `Δ.outerTriangle` formed by the inner triangle `(a, b, c)`
and the three outer quadrilaterals bounded by the rays `cA`, `aB`, and `bC`. -/
@[expose] noncomputable def fourCells : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => (Δ.triangles 0).closedSimplex
  | 1 => (Δ.triangles 2).closedSimplex ∪ (Δ.triangles 4).closedSimplex
  | 2 => (Δ.triangles 3).closedSimplex ∪ (Δ.triangles 5).closedSimplex
  | 3 => (Δ.triangles 1).closedSimplex ∪ (Δ.triangles 6).closedSimplex

/-- Every cell of `Δ.fourCells` is closed. -/
theorem isClosed_fourCells (i : Fin 4) : IsClosed (Δ.fourCells i) := by
  have hc (t : Fin 7) := (Δ.triangles t).isCompact_closedSimplex.isClosed
  match i with
  | 0 => exact hc 0 | 1 => exact (hc 2).union (hc 4)
  | 2 => exact (hc 3).union (hc 5) | 3 => exact (hc 1).union (hc 6)

/-- Every cell of `Δ.fourCells` has nonempty interior. -/
theorem interior_fourCells_nonempty (i : Fin 4) : (interior (Δ.fourCells i)).Nonempty := by
  match i with
  | 0 => exact (Δ.triangles 0).openSimplex_nonempty
  | 1 => exact (Δ.triangles 2).openSimplex_nonempty.mono (interior_mono Set.subset_union_left)
  | 2 => exact (Δ.triangles 3).openSimplex_nonempty.mono (interior_mono Set.subset_union_left)
  | 3 => exact (Δ.triangles 1).openSimplex_nonempty.mono (interior_mono Set.subset_union_left)

/-- The union of the four cells in `Δ.fourCells` equals the closed outer triangle `(A, B, C)`. -/
theorem cellDomain_fourCells_eq : cellDomain Δ.fourCells = Δ.outerTriangle.closedSimplex := by
  rw [← Δ.triDomain_eq]; ext x; simp only [mem_cellDomain_iff, mem_triDomain_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · match i with
    | 0 => exact ⟨0, hi⟩ | 1 => exact hi.elim (fun h ↦ ⟨2, h⟩) (fun h ↦ ⟨4, h⟩)
    | 2 => exact hi.elim (fun h ↦ ⟨3, h⟩) (fun h ↦ ⟨5, h⟩)
    | 3 => exact hi.elim (fun h ↦ ⟨1, h⟩) (fun h ↦ ⟨6, h⟩)
  · revert ht; revert t
    exact fin7_cases (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨3, Or.inl h⟩) (fun h ↦ ⟨1, Or.inl h⟩)
      (fun h ↦ ⟨2, Or.inl h⟩) (fun h ↦ ⟨1, Or.inr h⟩) (fun h ↦ ⟨2, Or.inr h⟩)
      (fun h ↦ ⟨3, Or.inr h⟩)

private lemma fourCells_rot (i : Fin 4) : Δ.rot.fourCells i = Δ.fourCells (![0, 2, 3, 1] i) := by
  match i with
  | 0 => exact Δ.rot_triangles_closedSimplex 0
  | 1 => exact congrArg₂ (· ∪ ·) (Δ.rot_triangles_closedSimplex 2) (Δ.rot_triangles_closedSimplex 4)
  | 2 => exact congrArg₂ (· ∪ ·) (Δ.rot_triangles_closedSimplex 3) (Δ.rot_triangles_closedSimplex 5)
  | 3 => exact congrArg₂ (· ∪ ·) (Δ.rot_triangles_closedSimplex 1) (Δ.rot_triangles_closedSimplex 6)

private lemma fourCells_inter_0_3 : ∀ x ∈ Δ.fourCells 0 ∩ Δ.fourCells 3, Δ.u x = 0 := by
  rintro x ⟨hx0, hx1 | hx6⟩
  · exact mem_segment_zero_lineFunctional (Δ.pair_0_1.2.2 ▸ ⟨hx0, hx1⟩)
  · have h06 : x ∈ (Δ.rot.rot.triangles 0).closedSimplex ∩ (Δ.rot.rot.triangles 4).closedSimplex :=
      by rw [Δ.rot.rot_triangles_closedSimplex 0, Δ.rot.rot_triangles_closedSimplex 4,
          rotIdx, rotIdx, Δ.rot_triangles_closedSimplex 0, Δ.rot_triangles_closedSimplex 5]
         exact ⟨hx0, hx6⟩
    exact (Set.mem_singleton_iff.mp (Δ.rot.rot.pair_0_4.2.2 ▸ h06)) ▸ Δ.u_b

private lemma fourCells_inter_3_1 : ∀ x ∈ Δ.fourCells 3 ∩ Δ.fourCells 1, Δ.l₁ x = 0 := by
  rintro x ⟨hx_1 | hx_6, hx_2 | hx_4⟩
  · have hxc : x ∈ (Δ.triangles 1).closedSimplex ∩ (Δ.triangles 2).closedSimplex := ⟨hx_1, hx_2⟩
    rw [Δ.pair_1_2.2.2] at hxc; exact (Set.mem_singleton_iff.mp hxc) ▸ signedArea_self_outer _ _
  · exact mem_segment_zero_lineFunctional (segment_symm ℝ Δ.A Δ.c ▸ (Δ.pair_1_4.2.2 ▸ ⟨hx_1, hx_4⟩))
  · exfalso
    have h26 : x ∈ (Δ.rot.triangles 1).closedSimplex ∩ (Δ.rot.triangles 5).closedSimplex := by
      rw [Δ.rot_triangles_closedSimplex 1, Δ.rot_triangles_closedSimplex 5]; exact ⟨hx_2, hx_6⟩
    exact Set.notMem_empty x (Δ.rot.pair_1_5 ▸ h26)
  · have h64 : x ∈ (Δ.rot.rot.triangles 4).closedSimplex ∩ (Δ.rot.rot.triangles 5).closedSimplex :=
      by rw [Δ.rot.rot_triangles_closedSimplex 4, Δ.rot.rot_triangles_closedSimplex 5,
          rotIdx, rotIdx, Δ.rot_triangles_closedSimplex 5, Δ.rot_triangles_closedSimplex 6]
         exact ⟨hx_6, hx_4⟩
    exact (Set.mem_singleton_iff.mp (Δ.rot.rot.pair_4_5.2.2 ▸ h64)) ▸ signedArea_self_right _ _

/-- Linear equivalence between the homogeneous $S_1^0$ spline space over `Δ.fourCells` (vanishing on
the central triangle) and the $\mu = 0$ Morgan-Scott conformality space on `(u, v, w; l₁, l₃, l₅)`.
-/
noncomputable def fourCellsHomogeneousEquivMsConformality :
    homogeneousPolygonalSplineSpace Δ.fourCells 1 0 0 ≃ₗ[ℝ]
      msConformalitySpace 0 Δ.u Δ.v Δ.w ![Δ.l₁] ![Δ.l₃] ![Δ.l₅] := by
  let polyOf (Λ : msConformalitySpace 0 Δ.u Δ.v Δ.w ![Δ.l₁] ![Δ.l₃] ![Δ.l₅]) :
      Fin 4 → MvPolynomial (Fin 2) ℝ
    | 0 => 0
    | 1 => MvPolynomial.C Λ.1.2.2.2.2.1 * affineToMvPoly Δ.v ^ 1
    | 2 => MvPolynomial.C Λ.1.2.2.2.2.2 * affineToMvPoly Δ.w ^ 1
    | 3 => -(MvPolynomial.C Λ.1.2.2.2.1 * affineToMvPoly Δ.u ^ 1)
  have hP_deg (Λ) (i : Fin 4) : polyOf Λ i ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
    match i with
    | 0 => exact Submodule.zero_mem _
    | 1 | 2 => exact C_mul_affineToMvPoly_pow_mem _ _ 1
    | 3 => exact Submodule.neg_mem _ (C_mul_affineToMvPoly_pow_mem _ _ 1)
  have h01 : ∀ x ∈ Δ.fourCells 0 ∩ Δ.fourCells 1, Δ.v x = 0 := fun x hx ↦
    Δ.rot.fourCells_inter_0_3 x (by rwa [Δ.fourCells_rot 0, Δ.fourCells_rot 3])
  have h02 : ∀ x ∈ Δ.fourCells 0 ∩ Δ.fourCells 2, Δ.w x = 0 := fun x hx ↦
    Δ.rot.rot.fourCells_inter_0_3 x (by
      rw [Δ.rot.fourCells_rot 0, Δ.rot.fourCells_rot 3]
      change x ∈ Δ.rot.fourCells 0 ∩ Δ.rot.fourCells 1; rwa [Δ.fourCells_rot 0, Δ.fourCells_rot 1])
  have h12 : ∀ x ∈ Δ.fourCells 1 ∩ Δ.fourCells 2, Δ.l₃ x = 0 := fun x hx ↦
    Δ.rot.fourCells_inter_3_1 x (by rwa [Δ.fourCells_rot 3, Δ.fourCells_rot 1])
  have h23 : ∀ x ∈ Δ.fourCells 2 ∩ Δ.fourCells 3, Δ.l₅ x = 0 := fun x hx ↦
    Δ.rot.rot.fourCells_inter_3_1 x (by
      rw [Δ.rot.fourCells_rot 3, Δ.rot.fourCells_rot 1]
      change x ∈ Δ.rot.fourCells 1 ∩ Δ.rot.fourCells 2; rwa [Δ.fourCells_rot 1, Δ.fourCells_rot 2])
  refine homogeneousSplineEquiv_of_polyMap Δ.interior_fourCells_nonempty polyOf (fun _ ↦ rfl)
    (fun _ _ i ↦ by
      match i with
      | 0 => simp [polyOf]
      | 1 | 2 | 3 =>
        dsimp only [polyOf]
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; ring)
    (fun _ _ i ↦ by
      match i with
      | 0 => simp [polyOf]
      | 1 | 2 | 3 =>
        dsimp only [polyOf]
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_eq_mul, map_mul]; ring)
    hP_deg (fun Λ ↦ ?_) (fun Λ₁ Λ₂ hP ↦ ?_) (fun s cP hcP0 hcPdeg hcPs ↦ ?_)
  · have h1 := Λ.2.1; have h2 := Λ.2.2.1; have h3 := Λ.2.2.2
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Matrix.cons_val_zero] at h1 h2 h3
    refine mem_polygonalSplineSpace_of_edge_cofactors Δ.isClosed_fourCells (polyOf Λ) (hP_deg Λ)
      (fun i j x hx ↦ ?_)
    have hlt {i j : Fin 4} (h : i < j) (hx : x ∈ Δ.fourCells i ∩ Δ.fourCells j) :
        HasChain 0 (polyOf Λ) x i j := by
      match i, j with
      | 0, 1 => exact step1_chain Δ.v (MvPolynomial.C (-Λ.1.2.2.2.2.1))
                  (h01 x hx) (by simp [polyOf])
      | 0, 2 => exact step1_chain Δ.w (MvPolynomial.C (-Λ.1.2.2.2.2.2))
                  (h02 x hx) (by simp [polyOf])
      | 0, 3 => exact step1_chain Δ.u (MvPolynomial.C Λ.1.2.2.2.1) (Δ.fourCells_inter_0_3 x hx)
                  (by simp [polyOf])
      | 1, 2 => exact step1_chain Δ.l₃ (MvPolynomial.C (Λ.1.2.1 0)) (h12 x hx)
                  (by dsimp only [polyOf]; linear_combination -h2)
      | 1, 3 => exact step1_chain Δ.l₁ (MvPolynomial.C (-Λ.1.1 0))
                  (Δ.fourCells_inter_3_1 x ⟨hx.2, hx.1⟩)
                  (by dsimp only [polyOf]; rw [map_neg]; linear_combination h1)
      | 2, 3 => exact step1_chain Δ.l₅ (MvPolynomial.C (Λ.1.2.2.1 0)) (h23 x hx)
                  (by dsimp only [polyOf]; linear_combination -h3)
      | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
                  exact absurd h (by decide)
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hlt hij hx
    · exact ⟨0, ![i], rfl, rfl, fun r ↦ Fin.elim0 r⟩
    · exact symm_chain (hlt hji ⟨hx.2, hx.1⟩)
  · have hcu := C_mul_pow_eq_iff (ℓ := Δ.u)
      (line_ne_zero_of_signedArea (by rw [signedArea_cycle]; exact Δ.habc.ne')) (neg_inj.mp (hP 3))
    have hcv := C_mul_pow_eq_iff (ℓ := Δ.v)
      (line_ne_zero_of_signedArea (by rw [signedArea_cycle, signedArea_cycle]; exact Δ.habc.ne'))
      (hP 1)
    have hcw := C_mul_pow_eq_iff (ℓ := Δ.w) (line_ne_zero_of_signedArea Δ.habc.ne') (hP 2)
    have ⟨e1₁, e2₁, e3₁⟩ := Λ₁.2; have ⟨e1₂, e2₂, e3₂⟩ := Λ₂.2
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Matrix.cons_val_zero]
      at e1₁ e2₁ e3₁ e1₂ e2₂ e3₂
    have hc1 : Λ₁.1.1 = Λ₂.1.1 := funext fun k ↦ by
      fin_cases k; exact C_mul_pow_eq_iff (ℓ := Δ.l₁) (m := 1) (line_ne_zero_of_signedArea Δ.hcAa)
        (by rw [hcu, hcv] at e1₁
            change MvPolynomial.C (Λ₁.1.1 0) * _ = MvPolynomial.C (Λ₂.1.1 0) * _
            linear_combination e1₁ - e1₂)
    have hc2 : Λ₁.1.2.1 = Λ₂.1.2.1 := funext fun k ↦ by
      fin_cases k; exact C_mul_pow_eq_iff (ℓ := Δ.l₃) (m := 1) (line_ne_zero_of_signedArea Δ.haBb)
        (by rw [hcv, hcw] at e2₁
            change MvPolynomial.C (Λ₁.1.2.1 0) * _ = MvPolynomial.C (Λ₂.1.2.1 0) * _
            linear_combination e2₁ - e2₂)
    have hc3 : Λ₁.1.2.2.1 = Λ₂.1.2.2.1 := funext fun k ↦ by
      fin_cases k; exact C_mul_pow_eq_iff (ℓ := Δ.l₅) (m := 1) (line_ne_zero_of_signedArea Δ.hbCc)
        (by rw [hcw, hcu] at e3₁
            change MvPolynomial.C (Λ₁.1.2.2.1 0) * _ = MvPolynomial.C (Λ₂.1.2.2.1 0) * _
            linear_combination e3₁ - e3₂)
    exact Subtype.ext (Prod.ext hc1 (Prod.ext hc2 (Prod.ext hc3 (Prod.ext hcu (Prod.ext hcv hcw)))))
  · obtain ⟨cu, hcu⟩ := exists_const_cofactor_tri s.2.1 (by rw [signedArea_cycle]; exact Δ.habc)
      (by rw [signedArea_cycle]; exact Δ.hAcb) (mkTriangle_closedSimplex_cycle Δ.habc _).symm.subset
      ((mkTriangle_closedSimplex_cycle Δ.hAcb _).symm.subset.trans Set.subset_union_left)
      (hcPdeg 0) (hcPdeg 3) (hcPs 0) (hcPs 3)
    obtain ⟨cv, hcv⟩ := exists_const_cofactor_tri_symm s.2.1
      (by rw [signedArea_cycle, signedArea_cycle]; exact Δ.habc)
      (by rw [signedArea_cycle]; exact Δ.hBac)
      (mkTriangle_closedSimplex_cycle2 Δ.habc _).symm.subset
      ((mkTriangle_closedSimplex_cycle Δ.hBac _).symm.subset.trans Set.subset_union_left)
      (hcPdeg 0) (hcPdeg 1) (hcPs 0) (hcPs 1)
    obtain ⟨cw, hcw⟩ := exists_const_cofactor_tri_symm s.2.1 Δ.habc
      (by rw [signedArea_cycle]; exact Δ.hCba)
      (show (mkTriangle Δ.a Δ.b Δ.c Δ.habc).closedSimplex ⊆ Δ.fourCells 0 from Subset.rfl)
      ((mkTriangle_closedSimplex_cycle Δ.hCba _).symm.subset.trans Set.subset_union_left)
      (hcPdeg 0) (hcPdeg 2) (hcPs 0) (hcPs 2)
    obtain ⟨c₁, hc1⟩ := exists_const_cofactor_tri_symm s.2.1
      (by rw [signedArea_cycle, signedArea_cycle]; exact Δ.hABc) Δ.hAcb
      ((mkTriangle_closedSimplex_cycle2 Δ.hABc _).symm.subset.trans Set.subset_union_right)
      Set.subset_union_left (hcPdeg 1) (hcPdeg 3) (hcPs 1) (hcPs 3)
    obtain ⟨c₂, hc2⟩ := exists_const_cofactor_tri_symm s.2.1
      (by rw [signedArea_cycle, signedArea_cycle]; exact Δ.hBCa) Δ.hBac
      ((mkTriangle_closedSimplex_cycle2 Δ.hBCa _).symm.subset.trans Set.subset_union_right)
      Set.subset_union_left (hcPdeg 2) (hcPdeg 1) (hcPs 2) (hcPs 1)
    obtain ⟨c₃, hc3⟩ := exists_const_cofactor_tri_symm s.2.1
      (by rw [signedArea_cycle, signedArea_cycle]; exact Δ.hCAb) Δ.hCba
      ((mkTriangle_closedSimplex_cycle2 Δ.hCAb _).symm.subset.trans Set.subset_union_right)
      Set.subset_union_left (hcPdeg 3) (hcPdeg 2) (hcPs 3) (hcPs 2)
    have hcu' : cP 0 - cP 3 = MvPolynomial.C cu * affineToMvPoly Δ.u ^ 1 := hcu
    have hcv' : cP 1 - cP 0 = MvPolynomial.C cv * affineToMvPoly Δ.v ^ 1 := hcv
    have hcw' : cP 2 - cP 0 = MvPolynomial.C cw * affineToMvPoly Δ.w ^ 1 := hcw
    have hc1' : cP 3 - cP 1 = MvPolynomial.C c₁ * affineToMvPoly Δ.l₁ ^ 1 := hc1
    have hc2' : cP 1 - cP 2 = MvPolynomial.C c₂ * affineToMvPoly Δ.l₃ ^ 1 := hc2
    have hc3' : cP 2 - cP 3 = MvPolynomial.C c₃ * affineToMvPoly Δ.l₅ ^ 1 := hc3
    refine ⟨⟨(![c₁], ![c₂], ![c₃], cu, cv, cw), by
      rw [mem_msConformalitySpace_iff]; refine ⟨?_, ?_, ?_⟩ <;>
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Matrix.cons_val_zero]
      · linear_combination -hc1' - hcu' - hcv'
      · linear_combination -hc2' + hcv' - hcw'
      · linear_combination -hc3' + hcw' + hcu'⟩, fun i ↦ ?_⟩
    match i with
    | 0 => exact hcP0.symm
    | 1 => dsimp only [polyOf]; linear_combination -hcv' - hcP0
    | 2 => dsimp only [polyOf]; linear_combination -hcw' - hcP0
    | 3 => dsimp only [polyOf]; linear_combination hcu' - hcP0

private lemma fourCells_msConformality_finrank :
    (Module.finrank ℝ (msConformalitySpace 0 Δ.u Δ.v Δ.w ![Δ.l₁] ![Δ.l₃] ![Δ.l₅]) = 1 ↔
      (Δ.b₁ / Δ.a₁) * (Δ.b₃ / Δ.a₃) * (Δ.b₅ / Δ.a₅) = -1) ∧
    (Module.finrank ℝ (msConformalitySpace 0 Δ.u Δ.v Δ.w ![Δ.l₁] ![Δ.l₃] ![Δ.l₅]) = 0 ↔
      (Δ.b₁ / Δ.a₁) * (Δ.b₃ / Δ.a₃) * (Δ.b₅ / Δ.a₅) ≠ -1) := by
  have hl1 : ∀ i : Fin 1, ![Δ.l₁] i = ![Δ.a₁] i • Δ.u + ![Δ.b₁] i • Δ.v :=
    fun i ↦ by fin_cases i; exact Δ.l₁_eq
  have hl2 : ∀ i : Fin 1, ![Δ.l₃] i = ![Δ.a₃] i • Δ.v + ![Δ.b₃] i • Δ.w :=
    fun i ↦ by fin_cases i; exact Δ.l₃_eq
  have hl3 : ∀ i : Fin 1, ![Δ.l₅] i = ![Δ.a₅] i • Δ.w + ![Δ.b₅] i • Δ.u :=
    fun i ↦ by fin_cases i; exact Δ.l₅_eq
  have hp1 : ∀ {x : ℝ}, x ≠ 0 → ∀ i : Fin 1, ![x] i ≠ 0 := fun hx i ↦ by fin_cases i; exact hx
  have hpw {α β : Fin 1 → ℝ} : Pairwise fun i j ↦ β i / α i ≠ β j / α j :=
    fun i j h ↦ absurd (Fin.ext (by omega)) h
  have h1 := finrank_msConformalitySpace_eq_one_iff_inv 0 Δ.u_c Δ.v_c Δ.w_c Δ.v_a Δ.w_a Δ.u_a
    Δ.w_b Δ.u_b Δ.v_b hl1 hl2 hl3 (hp1 Δ.a₁_ne_zero) (hp1 Δ.b₁_ne_zero) hpw
    (hp1 Δ.a₃_ne_zero) (hp1 Δ.b₃_ne_zero) hpw (hp1 Δ.a₅_ne_zero) (hp1 Δ.b₅_ne_zero) hpw
  have h0 := finrank_msConformalitySpace_eq_zero_iff 0 Δ.u_c Δ.v_c Δ.w_c Δ.v_a Δ.w_a Δ.u_a
    Δ.w_b Δ.u_b Δ.v_b hl1 hl2 hl3 (hp1 Δ.a₁_ne_zero) (hp1 Δ.b₁_ne_zero) hpw
    (hp1 Δ.a₃_ne_zero) (hp1 Δ.b₃_ne_zero) hpw (hp1 Δ.a₅_ne_zero) (hp1 Δ.b₅_ne_zero) hpw
  have hp (x : ℝ) : (∏ i : Fin (0 + 1), ![x] i) = x := by
    rw [show (∏ i : Fin (0 + 1), ![x] i) = ∏ i : Fin 1, ![x] i from rfl, Fin.prod_univ_one]; rfl
  simp only [hp, zero_add, pow_one] at h1 h0
  have hinv : (Δ.a₁ / Δ.b₁) * (Δ.a₃ / Δ.b₃) * (Δ.a₅ / Δ.b₅) = -1 ↔
      (Δ.b₁ / Δ.a₁) * (Δ.b₃ / Δ.a₃) * (Δ.b₅ / Δ.a₅) = -1 := by
    refine (inv_inj.symm).trans ?_
    rw [mul_inv, mul_inv, inv_div, inv_div, inv_div, inv_neg, inv_one]
  exact ⟨h1, h0.trans (not_congr hinv)⟩

/-- Exact singularity criterion for the continuous piecewise linear spline space $S_1^0$ over the
4-cell partition `Δ.fourCells`: its dimension equals `4` if and only if
`(b₁ / a₁) * (b₃ / a₃) * (b₅ / a₅) = -1`. -/
theorem finrank_fourCells_S10_eq_four_iff :
    Module.finrank ℝ (polygonalSplineSpace Δ.fourCells 1 0) = 4 ↔
      (Δ.b₁ / Δ.a₁) * (Δ.b₃ / Δ.a₃) * (Δ.b₅ / Δ.a₅) = -1 := by
  rw [finrank_polygonalSplineSpace_eq_choose_add Δ.interior_fourCells_nonempty 1 0 0,
    Δ.fourCellsHomogeneousEquivMsConformality.finrank_eq]
  have h1 := Δ.fourCells_msConformality_finrank.1; norm_num only [Nat.choose]
  exact ⟨fun h ↦ h1.mp (by omega), fun h ↦ by have := h1.mpr h; omega⟩

/-- Generic non-singular dimension of the continuous piecewise linear spline space $S_1^0$ over the
4-cell partition `Δ.fourCells`: its dimension equals `3` if and only if
`(b₁ / a₁) * (b₃ / a₃) * (b₅ / a₅) ≠ -1`. -/
theorem finrank_fourCells_S10_eq_three_iff :
    Module.finrank ℝ (polygonalSplineSpace Δ.fourCells 1 0) = 3 ↔
      (Δ.b₁ / Δ.a₁) * (Δ.b₃ / Δ.a₃) * (Δ.b₅ / Δ.a₅) ≠ -1 := by
  rw [finrank_polygonalSplineSpace_eq_choose_add Δ.interior_fourCells_nonempty 1 0 0,
    Δ.fourCellsHomogeneousEquivMsConformality.finrank_eq]
  have h0 := Δ.fourCells_msConformality_finrank.2; norm_num only [Nat.choose]
  exact ⟨fun h ↦ h0.mp (by omega), fun h ↦ by have := h0.mpr h; omega⟩

end MorganScottConfig

end MorganScott

end Papers.arxiv_1201_1344

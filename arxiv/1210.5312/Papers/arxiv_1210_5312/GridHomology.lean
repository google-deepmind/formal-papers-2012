module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Li, "On the dimension of splines spaces
   over T-meshes with smoothing cofactor-conformality method", arXiv:1210.5312v1,
   https://arxiv.org/abs/1210.5312v1. Original paper copyright (c) 2012 Xin Li, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_1210_5312.BiDegreePoly
public import Papers.arxiv_1210_5312.TMesh

import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Cellular Cochain Exactness on Regular Planar T-Meshes

Formalizes the algebraic-topological cochain complex underlying the smoothing cofactor method on
regular planar T-meshes without holes (`RegularTMesh`) for Section 3 (`\label{the:dim1}`,
Equation (5)) of Xin Li (*"On the dimension of splines spaces over T-meshes with smoothing
cofactor-conformality method"*, `arXiv:1210.5312`) under standard Lean axioms.

## Main declarations

* **Incident edge selectors** (`hEdgeRight?`, `hEdgeLeft?`, `vEdgeTop?`, `vEdgeBot?`): canonical
  selection and uniqueness of the horizontal/vertical interior edges incident to a vertex of a
  `RegularTMesh`, together with quadrant-cell identifications (`*_cells`, `*_eq_none_iff`,
  `*_eq_some_iff`) and endpoint incidence lemmas.
* **Directional evaluation and coboundary maps** (`hValRight`, `hValLeft`, `vValTop`, `vValBot`,
  `coboundary0`, `coboundary1`): cellular cochain operators on `T` with coefficients in any real
  vector space `W`.
* **Exactness of the 2-complex** (`coboundary1_comp_coboundary0`, `kerCoboundary0Equiv`,
  `coboundary0_eq_iff_exists_const`, `coboundary1_surjective_real`, `coboundary1_surjective`,
  `range_coboundary0_eq_ker_coboundary1`): proves exactness
  `0 → W → (F → W) → (E → W) → (V → W) → 0` for every finite-dimensional `ℝ`-vector space `W`,
  via dual injectivity using a lexicographic-minimum argument and Euler's formula `F + V = E + 1`.
* **Bi-degree polynomial integration** (`exists_cellPolys_of_vertex_compat`): specializes exactness
  to `W = biDegreeSubmodule d₁ d₂`, integrating compatible edge jumps into per-cell polynomials
  uniquely up to a global polynomial.
* **Segment-chain incidence & telescoping** (`hSeg_internal_incident`, `hSeg_leftEndpoint_incident`,
  `hSeg_rightEndpoint_incident`, `hSeg_take_sum_hVal_sub`, `hSeg_sum_hVal_sub`, and vertical
  analogues `vSeg_*`): links consecutive edges along maximal segments `HSeg`/`VSeg` and proves
  telescoping of horizontal/vertical jump differences along segment vertex chains.

## Source correspondence

* Equation (5) and Section 3 cycle compatibility (`\label{the:dim1}` in `arXiv:1210.5312`):
  `coboundary0`, `coboundary1`, `coboundary1_comp_coboundary0`,
  `range_coboundary0_eq_ker_coboundary1`, `exists_cellPolys_of_vertex_compat`.
-/

public section

noncomputable section

namespace Papers.arxiv_1210_5312

/-! ## Local Mesh Geometry and Incident Edge Selectors -/

private theorem covers_of_hEdge' (e : HEdge) :
    coversNE e.topCell (e.x₀, e.y) ∧ coversSE e.botCell (e.x₀, e.y) ∧
    coversNW e.topCell (e.x₁, e.y) ∧ coversSW e.botCell (e.x₁, e.y) :=
  ⟨⟨e.x₀_eq ▸ le_max_right _ _, e.hx.trans_le (e.x₁_eq ▸ min_le_right _ _),
    e.topCell_y₀.le, e.topCell_y₀ ▸ e.topCell.hy⟩,
   ⟨e.x₀_eq ▸ le_max_left _ _, e.hx.trans_le (e.x₁_eq ▸ min_le_left _ _),
    e.botCell_y₁ ▸ e.botCell.hy, e.botCell_y₁.ge⟩,
   ⟨(e.x₀_eq ▸ le_max_right _ _).trans_lt e.hx, e.x₁_eq ▸ min_le_right _ _,
    e.topCell_y₀.le, e.topCell_y₀ ▸ e.topCell.hy⟩,
   ⟨(e.x₀_eq ▸ le_max_left _ _).trans_lt e.hx, e.x₁_eq ▸ min_le_left _ _,
    e.botCell_y₁ ▸ e.botCell.hy, e.botCell_y₁.ge⟩⟩

private theorem covers_of_vEdge' (e : VEdge) :
    coversNW e.leftCell (e.x, e.y₀) ∧ coversNE e.rightCell (e.x, e.y₀) ∧
    coversSW e.leftCell (e.x, e.y₁) ∧ coversSE e.rightCell (e.x, e.y₁) :=
  ⟨⟨e.leftCell_x₁ ▸ e.leftCell.hx, e.leftCell_x₁.ge,
    e.y₀_eq ▸ le_max_left _ _, e.hy.trans_le (e.y₁_eq ▸ min_le_left _ _)⟩,
   ⟨e.rightCell_x₀.le, e.rightCell_x₀ ▸ e.rightCell.hx,
    e.y₀_eq ▸ le_max_right _ _, e.hy.trans_le (e.y₁_eq ▸ min_le_right _ _)⟩,
   ⟨e.leftCell_x₁ ▸ e.leftCell.hx, e.leftCell_x₁.ge,
    (e.y₀_eq ▸ le_max_left _ _).trans_lt e.hy, e.y₁_eq ▸ min_le_left _ _⟩,
   ⟨e.rightCell_x₀.le, e.rightCell_x₀ ▸ e.rightCell.hx,
    (e.y₀_eq ▸ le_max_right _ _).trans_lt e.hy, e.y₁_eq ▸ min_le_right _ _⟩⟩

private theorem le_antisymm_of_not_lt' {a b : ℝ} (hle : a ≤ b) (hnot : ¬a < b) : a = b :=
  le_antisymm hle (le_of_not_gt hnot)

private theorem no_vertex_strictly_inside_hEdge' {T : RegularTMesh} {e : HEdge}
    (he : e ∈ hEdges T.cells) {v : ℝ × ℝ} (hv : v ∈ T.vertices) (hy : v.2 = e.y) :
    ¬(e.x₀ < v.1 ∧ v.1 < e.x₁) := by
  rintro ⟨hx₀, hx₁⟩; rw [mem_hEdges_iff] at he
  rcases T.mem_vertices_iff.mp hv with ⟨c₀, hc₀, hvc₀⟩; rw [RectCell.mem_corners_iff] at hvc₀
  have htx₀ := e.x₀_eq ▸ le_max_right e.botCell.x₀ e.topCell.x₀
  have hbx₀ := e.x₀_eq ▸ le_max_left e.botCell.x₀ e.topCell.x₀
  have htx₁ := e.x₁_eq ▸ min_le_right e.botCell.x₁ e.topCell.x₁
  have hbx₁ := e.x₁_eq ▸ min_le_left e.botCell.x₁ e.topCell.x₁
  have hy0 : e.topCell.y₀ = v.2 := e.topCell_y₀.trans hy.symm
  have hy1 : e.botCell.y₁ = v.2 := e.botCell_y₁.trans hy.symm
  rcases hvc₀ with ⟨hx | hx, hy' | hy'⟩
  · obtain rfl := T.unique_coversNE hc₀ he.2 ⟨hx.ge, hx ▸ c₀.hx, hy'.ge, hy' ▸ c₀.hy⟩
      ⟨htx₀.trans hx₀.le, hx₁.trans_le htx₁, hy0.le, hy0 ▸ e.topCell.hy⟩; linarith
  · obtain rfl := T.unique_coversSE hc₀ he.1 ⟨hx.ge, hx ▸ c₀.hx, hy' ▸ c₀.hy, hy'.le⟩
      ⟨hbx₀.trans hx₀.le, hx₁.trans_le hbx₁, hy1 ▸ e.botCell.hy, hy1.ge⟩; linarith
  · obtain rfl := T.unique_coversNW hc₀ he.2 ⟨hx ▸ c₀.hx, hx.le, hy'.ge, hy' ▸ c₀.hy⟩
      ⟨htx₀.trans_lt hx₀, hx₁.le.trans htx₁, hy0.le, hy0 ▸ e.topCell.hy⟩; linarith
  · obtain rfl := T.unique_coversSW hc₀ he.1 ⟨hx ▸ c₀.hx, hx.le, hy' ▸ c₀.hy, hy'.le⟩
      ⟨hbx₀.trans_lt hx₀, hx₁.le.trans hbx₁, hy1 ▸ e.botCell.hy, hy1.ge⟩; linarith

private theorem no_vertex_strictly_inside_vEdge' {T : RegularTMesh} {e : VEdge}
    (he : e ∈ vEdges T.cells) {v : ℝ × ℝ} (hv : v ∈ T.vertices) (hx : v.1 = e.x) :
    ¬(e.y₀ < v.2 ∧ v.2 < e.y₁) := by
  rintro ⟨hy₀, hy₁⟩; rw [mem_vEdges_iff] at he
  rcases T.mem_vertices_iff.mp hv with ⟨c₀, hc₀, hvc₀⟩; rw [RectCell.mem_corners_iff] at hvc₀
  have hly₀ := e.y₀_eq ▸ le_max_left e.leftCell.y₀ e.rightCell.y₀
  have hry₀ := e.y₀_eq ▸ le_max_right e.leftCell.y₀ e.rightCell.y₀
  have hly₁ := e.y₁_eq ▸ min_le_left e.leftCell.y₁ e.rightCell.y₁
  have hry₁ := e.y₁_eq ▸ min_le_right e.leftCell.y₁ e.rightCell.y₁
  have hx1 : e.leftCell.x₁ = v.1 := e.leftCell_x₁.trans hx.symm
  have hx0 : e.rightCell.x₀ = v.1 := e.rightCell_x₀.trans hx.symm
  rcases hvc₀ with ⟨hx' | hx', hy | hy⟩
  · obtain rfl := T.unique_coversNE hc₀ he.2 ⟨hx'.ge, hx' ▸ c₀.hx, hy.ge, hy ▸ c₀.hy⟩
      ⟨hx0.le, hx0 ▸ e.rightCell.hx, hry₀.trans hy₀.le, hy₁.trans_le hry₁⟩; linarith
  · obtain rfl := T.unique_coversSE hc₀ he.2 ⟨hx'.ge, hx' ▸ c₀.hx, hy ▸ c₀.hy, hy.le⟩
      ⟨hx0.le, hx0 ▸ e.rightCell.hx, hry₀.trans_lt hy₀, hy₁.le.trans hry₁⟩; linarith
  · obtain rfl := T.unique_coversNW hc₀ he.1 ⟨hx' ▸ c₀.hx, hx'.le, hy.ge, hy ▸ c₀.hy⟩
      ⟨hx1 ▸ e.leftCell.hx, hx1.ge, hly₀.trans hy₀.le, hy₁.trans_le hly₁⟩; linarith
  · obtain rfl := T.unique_coversSW hc₀ he.1 ⟨hx' ▸ c₀.hx, hx'.le, hy ▸ c₀.hy, hy.le⟩
      ⟨hx1 ▸ e.leftCell.hx, hx1.ge, hly₀.trans_lt hy₀, hy₁.le.trans hly₁⟩; linarith

private theorem hEdge_eq_of_left' {T : RegularTMesh} {e₁ e₂ : HEdge}
    (h₁ : e₁ ∈ hEdges T.cells) (h₂ : e₂ ∈ hEdges T.cells) (hy : e₁.y = e₂.y) (hx : e₁.x₀ = e₂.x₀) :
    e₁ = e₂ := by
  rw [mem_hEdges_iff] at h₁ h₂
  have hv : (e₂.x₀, e₂.y) = (e₁.x₀, e₁.y) := Prod.ext hx.symm hy.symm
  exact HEdge.ext_cells
    (T.unique_coversSE h₁.1 h₂.1 (covers_of_hEdge' e₁).2.1 (hv ▸ (covers_of_hEdge' e₂).2.1))
    (T.unique_coversNE h₁.2 h₂.2 (covers_of_hEdge' e₁).1 (hv ▸ (covers_of_hEdge' e₂).1))

private theorem hEdge_eq_of_right' {T : RegularTMesh} {e₁ e₂ : HEdge}
    (h₁ : e₁ ∈ hEdges T.cells) (h₂ : e₂ ∈ hEdges T.cells) (hy : e₁.y = e₂.y) (hx : e₁.x₁ = e₂.x₁) :
    e₁ = e₂ := by
  rw [mem_hEdges_iff] at h₁ h₂
  have hv : (e₂.x₁, e₂.y) = (e₁.x₁, e₁.y) := Prod.ext hx.symm hy.symm
  exact HEdge.ext_cells
    (T.unique_coversSW h₁.1 h₂.1 (covers_of_hEdge' e₁).2.2.2 (hv ▸ (covers_of_hEdge' e₂).2.2.2))
    (T.unique_coversNW h₁.2 h₂.2 (covers_of_hEdge' e₁).2.2.1 (hv ▸ (covers_of_hEdge' e₂).2.2.1))

private theorem vEdge_eq_of_bot' {T : RegularTMesh} {e₁ e₂ : VEdge}
    (h₁ : e₁ ∈ vEdges T.cells) (h₂ : e₂ ∈ vEdges T.cells) (hx : e₁.x = e₂.x) (hy : e₁.y₀ = e₂.y₀) :
    e₁ = e₂ := by
  rw [mem_vEdges_iff] at h₁ h₂
  have hv : (e₂.x, e₂.y₀) = (e₁.x, e₁.y₀) := Prod.ext hx.symm hy.symm
  exact VEdge.ext_cells
    (T.unique_coversNW h₁.1 h₂.1 (covers_of_vEdge' e₁).1 (hv ▸ (covers_of_vEdge' e₂).1))
    (T.unique_coversNE h₁.2 h₂.2 (covers_of_vEdge' e₁).2.1 (hv ▸ (covers_of_vEdge' e₂).2.1))

private theorem vEdge_eq_of_top' {T : RegularTMesh} {e₁ e₂ : VEdge}
    (h₁ : e₁ ∈ vEdges T.cells) (h₂ : e₂ ∈ vEdges T.cells) (hx : e₁.x = e₂.x) (hy : e₁.y₁ = e₂.y₁) :
    e₁ = e₂ := by
  rw [mem_vEdges_iff] at h₁ h₂
  have hv : (e₂.x, e₂.y₁) = (e₁.x, e₁.y₁) := Prod.ext hx.symm hy.symm
  exact VEdge.ext_cells
    (T.unique_coversSW h₁.1 h₂.1 (covers_of_vEdge' e₁).2.2.1 (hv ▸ (covers_of_vEdge' e₂).2.2.1))
    (T.unique_coversSE h₁.2 h₂.2 (covers_of_vEdge' e₁).2.2.2 (hv ▸ (covers_of_vEdge' e₂).2.2.2))

private theorem exists_hEdge_right_of_ne' {T : RegularTMesh} {v : ℝ × ℝ}
    (hv : v ∈ T.interiorVertices) (hne : T.cellNE v hv ≠ T.cellSE v hv) :
    ∃ e ∈ hEdges T.cells, e.y = v.2 ∧ e.x₀ = v.1 := by
  have hNE := T.coversNE_cellNE v hv; have hSE := T.coversSE_cellSE v hv
  have hySE : (T.cellSE v hv).y₁ = v.2 := (le_antisymm_of_not_lt' hSE.2.2.2 fun h ↦
    hne (T.eq_cellNE hv (T.cellSE_mem v hv) ⟨hSE.1, hSE.2.1, hSE.2.2.1.le, h⟩).symm).symm
  have hyNE : (T.cellNE v hv).y₀ = v.2 := le_antisymm_of_not_lt' hNE.2.2.1 fun h ↦
    hne (T.eq_cellSE hv (T.cellNE_mem v hv) ⟨hNE.1, hNE.2.1, h, hNE.2.2.2.le⟩)
  have hx0 := max_le hSE.1 hNE.1; have hx1 := lt_min hSE.2.1 hNE.2.1
  let e : HEdge :=
    ⟨v.2, _, _, lt_of_le_of_lt hx0 hx1, T.cellSE v hv, T.cellNE v hv, hySE, hyNE, rfl, rfl⟩
  have he : e ∈ hEdges T.cells := mem_hEdges_iff.mpr ⟨T.cellSE_mem v hv, T.cellNE_mem v hv⟩
  exact ⟨e, he, rfl, le_antisymm_of_not_lt' hx0 fun hlt ↦
    no_vertex_strictly_inside_hEdge' he (T.interiorVertices_subset hv) rfl ⟨hlt, hx1⟩⟩

private theorem exists_hEdge_left_of_ne' {T : RegularTMesh} {v : ℝ × ℝ}
    (hv : v ∈ T.interiorVertices) (hne : T.cellNW v hv ≠ T.cellSW v hv) :
    ∃ e ∈ hEdges T.cells, e.y = v.2 ∧ e.x₁ = v.1 := by
  have hNW := T.coversNW_cellNW v hv; have hSW := T.coversSW_cellSW v hv
  have hySW : (T.cellSW v hv).y₁ = v.2 := (le_antisymm_of_not_lt' hSW.2.2.2 fun h ↦
    hne (T.eq_cellNW hv (T.cellSW_mem v hv) ⟨hSW.1, hSW.2.1, hSW.2.2.1.le, h⟩).symm).symm
  have hyNW : (T.cellNW v hv).y₀ = v.2 := le_antisymm_of_not_lt' hNW.2.2.1 fun h ↦
    hne (T.eq_cellSW hv (T.cellNW_mem v hv) ⟨hNW.1, hNW.2.1, h, hNW.2.2.2.le⟩)
  have hx0 := max_lt hSW.1 hNW.1; have hx1 := le_min hSW.2.1 hNW.2.1
  let e : HEdge :=
    ⟨v.2, _, _, lt_of_lt_of_le hx0 hx1, T.cellSW v hv, T.cellNW v hv, hySW, hyNW, rfl, rfl⟩
  have he : e ∈ hEdges T.cells := mem_hEdges_iff.mpr ⟨T.cellSW_mem v hv, T.cellNW_mem v hv⟩
  exact ⟨e, he, rfl, (le_antisymm_of_not_lt' hx1 fun hlt ↦
    no_vertex_strictly_inside_hEdge' he (T.interiorVertices_subset hv) rfl ⟨hx0, hlt⟩).symm⟩

private theorem exists_vEdge_top_of_ne' {T : RegularTMesh} {v : ℝ × ℝ}
    (hv : v ∈ T.interiorVertices) (hne : T.cellNW v hv ≠ T.cellNE v hv) :
    ∃ e ∈ vEdges T.cells, e.x = v.1 ∧ e.y₀ = v.2 := by
  have hNW := T.coversNW_cellNW v hv; have hNE := T.coversNE_cellNE v hv
  have hxNW : (T.cellNW v hv).x₁ = v.1 := (le_antisymm_of_not_lt' hNW.2.1 fun h ↦
    hne (T.eq_cellNE hv (T.cellNW_mem v hv) ⟨hNW.1.le, h, hNW.2.2.1, hNW.2.2.2⟩)).symm
  have hxNE : (T.cellNE v hv).x₀ = v.1 := le_antisymm_of_not_lt' hNE.1 fun h ↦
    hne (T.eq_cellNW hv (T.cellNE_mem v hv) ⟨h, hNE.2.1.le, hNE.2.2.1, hNE.2.2.2⟩).symm
  have hy0 := max_le hNW.2.2.1 hNE.2.2.1; have hy1 := lt_min hNW.2.2.2 hNE.2.2.2
  let e : VEdge :=
    ⟨v.1, _, _, lt_of_le_of_lt hy0 hy1, T.cellNW v hv, T.cellNE v hv, hxNW, hxNE, rfl, rfl⟩
  have he : e ∈ vEdges T.cells := mem_vEdges_iff.mpr ⟨T.cellNW_mem v hv, T.cellNE_mem v hv⟩
  exact ⟨e, he, rfl, le_antisymm_of_not_lt' hy0 fun hlt ↦
    no_vertex_strictly_inside_vEdge' he (T.interiorVertices_subset hv) rfl ⟨hlt, hy1⟩⟩

private theorem exists_vEdge_bot_of_ne' {T : RegularTMesh} {v : ℝ × ℝ}
    (hv : v ∈ T.interiorVertices) (hne : T.cellSW v hv ≠ T.cellSE v hv) :
    ∃ e ∈ vEdges T.cells, e.x = v.1 ∧ e.y₁ = v.2 := by
  have hSW := T.coversSW_cellSW v hv; have hSE := T.coversSE_cellSE v hv
  have hxSW : (T.cellSW v hv).x₁ = v.1 := (le_antisymm_of_not_lt' hSW.2.1 fun h ↦
    hne (T.eq_cellSE hv (T.cellSW_mem v hv) ⟨hSW.1.le, h, hSW.2.2.1, hSW.2.2.2⟩)).symm
  have hxSE : (T.cellSE v hv).x₀ = v.1 := le_antisymm_of_not_lt' hSE.1 fun h ↦
    hne (T.eq_cellSW hv (T.cellSE_mem v hv) ⟨h, hSE.2.1.le, hSE.2.2.1, hSE.2.2.2⟩).symm
  have hy0 := max_lt hSW.2.2.1 hSE.2.2.1; have hy1 := le_min hSW.2.2.2 hSE.2.2.2
  let e : VEdge :=
    ⟨v.1, _, _, lt_of_lt_of_le hy0 hy1, T.cellSW v hv, T.cellSE v hv, hxSW, hxSE, rfl, rfl⟩
  have he : e ∈ vEdges T.cells := mem_vEdges_iff.mpr ⟨T.cellSW_mem v hv, T.cellSE_mem v hv⟩
  exact ⟨e, he, rfl, (le_antisymm_of_not_lt' hy1 fun hlt ↦
    no_vertex_strictly_inside_vEdge' he (T.interiorVertices_subset hv) rfl ⟨hy0, hlt⟩).symm⟩

private def chooseOption {α : Type*} (P : α → Prop) : Option α := by
  classical exact if h : ∃ a, P a then some h.choose else none

private theorem chooseOption_eq_some_iff {α : Type*} {P : α → Prop}
    (huniq : ∀ a b, P a → P b → a = b) {x : α} : chooseOption P = some x ↔ P x := by
  classical
  dsimp only [chooseOption]; split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun heq ↦ heq ▸ h.choose_spec, fun hx ↦ huniq _ _ h.choose_spec hx⟩
  · exact ⟨by simp, fun hx ↦ (h ⟨x, hx⟩).elim⟩

/-- Horizontal interior edge emanating rightward from a point `v`, if it exists. -/
def hEdgeRight? (T : RegularTMesh) (v : ℝ × ℝ) : Option {e // e ∈ hEdges T.cells} :=
  chooseOption fun e : {e // e ∈ hEdges T.cells} ↦ e.1.y = v.2 ∧ e.1.x₀ = v.1

/-- Horizontal interior edge arriving from the left at a point `v`, if it exists. -/
def hEdgeLeft? (T : RegularTMesh) (v : ℝ × ℝ) : Option {e // e ∈ hEdges T.cells} :=
  chooseOption fun e : {e // e ∈ hEdges T.cells} ↦ e.1.y = v.2 ∧ e.1.x₁ = v.1

/-- Vertical interior edge emanating upward from a point `v`, if it exists. -/
def vEdgeTop? (T : RegularTMesh) (v : ℝ × ℝ) : Option {e // e ∈ vEdges T.cells} :=
  chooseOption fun e : {e // e ∈ vEdges T.cells} ↦ e.1.x = v.1 ∧ e.1.y₀ = v.2

/-- Vertical interior edge arriving from below at a point `v`, if it exists. -/
def vEdgeBot? (T : RegularTMesh) (v : ℝ × ℝ) : Option {e // e ∈ vEdges T.cells} :=
  chooseOption fun e : {e // e ∈ vEdges T.cells} ↦ e.1.x = v.1 ∧ e.1.y₁ = v.2

theorem hEdgeRight?_eq_some_iff {T : RegularTMesh} {v : ℝ × ℝ} {e : {e // e ∈ hEdges T.cells}} :
    hEdgeRight? T v = some e ↔ e.1.y = v.2 ∧ e.1.x₀ = v.1 :=
  chooseOption_eq_some_iff fun a b ha hb ↦
    Subtype.ext (hEdge_eq_of_left' a.2 b.2 (ha.1.trans hb.1.symm) (ha.2.trans hb.2.symm))

theorem hEdgeLeft?_eq_some_iff {T : RegularTMesh} {v : ℝ × ℝ} {e : {e // e ∈ hEdges T.cells}} :
    hEdgeLeft? T v = some e ↔ e.1.y = v.2 ∧ e.1.x₁ = v.1 :=
  chooseOption_eq_some_iff fun a b ha hb ↦
    Subtype.ext (hEdge_eq_of_right' a.2 b.2 (ha.1.trans hb.1.symm) (ha.2.trans hb.2.symm))

theorem vEdgeTop?_eq_some_iff {T : RegularTMesh} {v : ℝ × ℝ} {e : {e // e ∈ vEdges T.cells}} :
    vEdgeTop? T v = some e ↔ e.1.x = v.1 ∧ e.1.y₀ = v.2 :=
  chooseOption_eq_some_iff fun a b ha hb ↦
    Subtype.ext (vEdge_eq_of_bot' a.2 b.2 (ha.1.trans hb.1.symm) (ha.2.trans hb.2.symm))

theorem vEdgeBot?_eq_some_iff {T : RegularTMesh} {v : ℝ × ℝ} {e : {e // e ∈ vEdges T.cells}} :
    vEdgeBot? T v = some e ↔ e.1.x = v.1 ∧ e.1.y₁ = v.2 :=
  chooseOption_eq_some_iff fun a b ha hb ↦
    Subtype.ext (vEdge_eq_of_top' a.2 b.2 (ha.1.trans hb.1.symm) (ha.2.trans hb.2.symm))

theorem hEdgeRight?_cells {T : RegularTMesh} {v : ℝ × ℝ} (hv : v ∈ T.interiorVertices)
    {e : {e // e ∈ hEdges T.cells}} (he : hEdgeRight? T v = some e) :
    e.1.botCell = T.cellSE v hv ∧ e.1.topCell = T.cellNE v hv := by
  obtain ⟨hy, hx⟩ := hEdgeRight?_eq_some_iff.mp he
  have hv' : (e.1.x₀, e.1.y) = v := Prod.ext hx hy
  have hm := mem_hEdges_iff.mp e.2
  exact ⟨T.eq_cellSE hv hm.1 (hv' ▸ (covers_of_hEdge' e.1).2.1),
    T.eq_cellNE hv hm.2 (hv' ▸ (covers_of_hEdge' e.1).1)⟩

theorem hEdgeLeft?_cells {T : RegularTMesh} {v : ℝ × ℝ} (hv : v ∈ T.interiorVertices)
    {e : {e // e ∈ hEdges T.cells}} (he : hEdgeLeft? T v = some e) :
    e.1.botCell = T.cellSW v hv ∧ e.1.topCell = T.cellNW v hv := by
  obtain ⟨hy, hx⟩ := hEdgeLeft?_eq_some_iff.mp he
  have hv' : (e.1.x₁, e.1.y) = v := Prod.ext hx hy
  have hm := mem_hEdges_iff.mp e.2
  exact ⟨T.eq_cellSW hv hm.1 (hv' ▸ (covers_of_hEdge' e.1).2.2.2),
    T.eq_cellNW hv hm.2 (hv' ▸ (covers_of_hEdge' e.1).2.2.1)⟩

theorem vEdgeTop?_cells {T : RegularTMesh} {v : ℝ × ℝ} (hv : v ∈ T.interiorVertices)
    {e : {e // e ∈ vEdges T.cells}} (he : vEdgeTop? T v = some e) :
    e.1.leftCell = T.cellNW v hv ∧ e.1.rightCell = T.cellNE v hv := by
  obtain ⟨hx, hy⟩ := vEdgeTop?_eq_some_iff.mp he
  have hv' : (e.1.x, e.1.y₀) = v := Prod.ext hx hy
  have hm := mem_vEdges_iff.mp e.2
  exact ⟨T.eq_cellNW hv hm.1 (hv' ▸ (covers_of_vEdge' e.1).1),
    T.eq_cellNE hv hm.2 (hv' ▸ (covers_of_vEdge' e.1).2.1)⟩

theorem vEdgeBot?_cells {T : RegularTMesh} {v : ℝ × ℝ} (hv : v ∈ T.interiorVertices)
    {e : {e // e ∈ vEdges T.cells}} (he : vEdgeBot? T v = some e) :
    e.1.leftCell = T.cellSW v hv ∧ e.1.rightCell = T.cellSE v hv := by
  obtain ⟨hx, hy⟩ := vEdgeBot?_eq_some_iff.mp he
  have hv' : (e.1.x, e.1.y₁) = v := Prod.ext hx hy
  have hm := mem_vEdges_iff.mp e.2
  exact ⟨T.eq_cellSW hv hm.1 (hv' ▸ (covers_of_vEdge' e.1).2.2.1),
    T.eq_cellSE hv hm.2 (hv' ▸ (covers_of_vEdge' e.1).2.2.2)⟩

theorem hEdgeRight?_eq_none_iff {T : RegularTMesh} {v : ℝ × ℝ} (hv : v ∈ T.interiorVertices) :
    hEdgeRight? T v = none ↔ T.cellNE v hv = T.cellSE v hv := by
  refine ⟨fun hnone ↦ by_contra fun hne ↦ ?_, fun heq ↦ by_contra fun hne ↦ ?_⟩
  · obtain ⟨e, he, hy, hx⟩ := exists_hEdge_right_of_ne' hv hne
    have hs := (hEdgeRight?_eq_some_iff (e := ⟨e, he⟩)).mpr ⟨hy, hx⟩; rw [hnone] at hs; cases hs
  · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hne; obtain ⟨hb, ht⟩ := hEdgeRight?_cells hv he
    have hbot := e.1.botCell_y₁.trans e.1.topCell_y₀.symm; rw [hb, ht, heq] at hbot
    linarith [(T.cellSE v hv).hy]

theorem hEdgeLeft?_eq_none_iff {T : RegularTMesh} {v : ℝ × ℝ} (hv : v ∈ T.interiorVertices) :
    hEdgeLeft? T v = none ↔ T.cellNW v hv = T.cellSW v hv := by
  refine ⟨fun hnone ↦ by_contra fun hne ↦ ?_, fun heq ↦ by_contra fun hne ↦ ?_⟩
  · obtain ⟨e, he, hy, hx⟩ := exists_hEdge_left_of_ne' hv hne
    have hs := (hEdgeLeft?_eq_some_iff (e := ⟨e, he⟩)).mpr ⟨hy, hx⟩; rw [hnone] at hs; cases hs
  · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hne; obtain ⟨hb, ht⟩ := hEdgeLeft?_cells hv he
    have hbot := e.1.botCell_y₁.trans e.1.topCell_y₀.symm; rw [hb, ht, heq] at hbot
    linarith [(T.cellSW v hv).hy]

theorem vEdgeTop?_eq_none_iff {T : RegularTMesh} {v : ℝ × ℝ} (hv : v ∈ T.interiorVertices) :
    vEdgeTop? T v = none ↔ T.cellNW v hv = T.cellNE v hv := by
  refine ⟨fun hnone ↦ by_contra fun hne ↦ ?_, fun heq ↦ by_contra fun hne ↦ ?_⟩
  · obtain ⟨e, he, hx, hy⟩ := exists_vEdge_top_of_ne' hv hne
    have hs := (vEdgeTop?_eq_some_iff (e := ⟨e, he⟩)).mpr ⟨hx, hy⟩; rw [hnone] at hs; cases hs
  · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hne; obtain ⟨hl, hr⟩ := vEdgeTop?_cells hv he
    have hlx := e.1.leftCell_x₁.trans e.1.rightCell_x₀.symm; rw [hl, hr, heq] at hlx
    linarith [(T.cellNE v hv).hx]

theorem vEdgeBot?_eq_none_iff {T : RegularTMesh} {v : ℝ × ℝ} (hv : v ∈ T.interiorVertices) :
    vEdgeBot? T v = none ↔ T.cellSW v hv = T.cellSE v hv := by
  refine ⟨fun hnone ↦ by_contra fun hne ↦ ?_, fun heq ↦ by_contra fun hne ↦ ?_⟩
  · obtain ⟨e, he, hx, hy⟩ := exists_vEdge_bot_of_ne' hv hne
    have hs := (vEdgeBot?_eq_some_iff (e := ⟨e, he⟩)).mpr ⟨hx, hy⟩; rw [hnone] at hs; cases hs
  · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hne; obtain ⟨hl, hr⟩ := vEdgeBot?_cells hv he
    have hlx := e.1.leftCell_x₁.trans e.1.rightCell_x₀.symm; rw [hl, hr, heq] at hlx
    linarith [(T.cellSE v hv).hx]

theorem hEdgeRight?_of_left {T : RegularTMesh} (e : {e // e ∈ hEdges T.cells}) :
    hEdgeRight? T (e.1.x₀, e.1.y) = some e := hEdgeRight?_eq_some_iff.mpr ⟨rfl, rfl⟩
theorem hEdgeLeft?_of_right {T : RegularTMesh} (e : {e // e ∈ hEdges T.cells}) :
    hEdgeLeft? T (e.1.x₁, e.1.y) = some e := hEdgeLeft?_eq_some_iff.mpr ⟨rfl, rfl⟩
theorem vEdgeTop?_of_bot {T : RegularTMesh} (e : {e // e ∈ vEdges T.cells}) :
    vEdgeTop? T (e.1.x, e.1.y₀) = some e := vEdgeTop?_eq_some_iff.mpr ⟨rfl, rfl⟩
theorem vEdgeBot?_of_top {T : RegularTMesh} (e : {e // e ∈ vEdges T.cells}) :
    vEdgeBot? T (e.1.x, e.1.y₁) = some e := vEdgeBot?_eq_some_iff.mpr ⟨rfl, rfl⟩

/-! ## Directional Cochain Evaluation and Cellular Coboundary Maps -/

section DirectionalValZero
variable {W : Type*} [Zero W]

/-- Value of a horizontal 1-cochain `ωH` on the horizontal edge emanating right from `v`, or `0`. -/
def hValRight (T : RegularTMesh) (ωH : {e // e ∈ hEdges T.cells} → W) (v : ℝ × ℝ) : W :=
  match hEdgeRight? T v with | some e => ωH e | none => 0
/-- Value of a horizontal 1-cochain `ωH` on the horizontal edge arriving from the left at `v`. -/
def hValLeft (T : RegularTMesh) (ωH : {e // e ∈ hEdges T.cells} → W) (v : ℝ × ℝ) : W :=
  match hEdgeLeft? T v with | some e => ωH e | none => 0
/-- Value of a vertical 1-cochain `ωV` on the vertical edge emanating upward from `v`, or `0`. -/
def vValTop (T : RegularTMesh) (ωV : {e // e ∈ vEdges T.cells} → W) (v : ℝ × ℝ) : W :=
  match vEdgeTop? T v with | some e => ωV e | none => 0
/-- Value of a vertical 1-cochain `ωV` on the vertical edge arriving from below at `v`, or `0`. -/
def vValBot (T : RegularTMesh) (ωV : {e // e ∈ vEdges T.cells} → W) (v : ℝ × ℝ) : W :=
  match vEdgeBot? T v with | some e => ωV e | none => 0

theorem hValRight_def (T : RegularTMesh) (ωH : {e // e ∈ hEdges T.cells} → W) (v : ℝ × ℝ) :
    hValRight T ωH v = match hEdgeRight? T v with | some e => ωH e | none => 0 := by rfl
theorem hValLeft_def (T : RegularTMesh) (ωH : {e // e ∈ hEdges T.cells} → W) (v : ℝ × ℝ) :
    hValLeft T ωH v = match hEdgeLeft? T v with | some e => ωH e | none => 0 := by rfl
theorem vValTop_def (T : RegularTMesh) (ωV : {e // e ∈ vEdges T.cells} → W) (v : ℝ × ℝ) :
    vValTop T ωV v = match vEdgeTop? T v with | some e => ωV e | none => 0 := by rfl
theorem vValBot_def (T : RegularTMesh) (ωV : {e // e ∈ vEdges T.cells} → W) (v : ℝ × ℝ) :
    vValBot T ωV v = match vEdgeBot? T v with | some e => ωV e | none => 0 := by rfl

theorem hValRight_of_some {T : RegularTMesh} {ωH : {e // e ∈ hEdges T.cells} → W} {v : ℝ × ℝ}
    {e : {e // e ∈ hEdges T.cells}} (h : hEdgeRight? T v = some e) : hValRight T ωH v = ωH e := by
  rw [hValRight_def, h]
theorem hValRight_of_none {T : RegularTMesh} {ωH : {e // e ∈ hEdges T.cells} → W} {v : ℝ × ℝ}
    (h : hEdgeRight? T v = none) : hValRight T ωH v = 0 := by rw [hValRight_def, h]
theorem hValLeft_of_some {T : RegularTMesh} {ωH : {e // e ∈ hEdges T.cells} → W} {v : ℝ × ℝ}
    {e : {e // e ∈ hEdges T.cells}} (h : hEdgeLeft? T v = some e) : hValLeft T ωH v = ωH e := by
  rw [hValLeft_def, h]
theorem hValLeft_of_none {T : RegularTMesh} {ωH : {e // e ∈ hEdges T.cells} → W} {v : ℝ × ℝ}
    (h : hEdgeLeft? T v = none) : hValLeft T ωH v = 0 := by rw [hValLeft_def, h]
theorem vValTop_of_some {T : RegularTMesh} {ωV : {e // e ∈ vEdges T.cells} → W} {v : ℝ × ℝ}
    {e : {e // e ∈ vEdges T.cells}} (h : vEdgeTop? T v = some e) : vValTop T ωV v = ωV e := by
  rw [vValTop_def, h]
theorem vValTop_of_none {T : RegularTMesh} {ωV : {e // e ∈ vEdges T.cells} → W} {v : ℝ × ℝ}
    (h : vEdgeTop? T v = none) : vValTop T ωV v = 0 := by rw [vValTop_def, h]
theorem vValBot_of_some {T : RegularTMesh} {ωV : {e // e ∈ vEdges T.cells} → W} {v : ℝ × ℝ}
    {e : {e // e ∈ vEdges T.cells}} (h : vEdgeBot? T v = some e) : vValBot T ωV v = ωV e := by
  rw [vValBot_def, h]
theorem vValBot_of_none {T : RegularTMesh} {ωV : {e // e ∈ vEdges T.cells} → W} {v : ℝ × ℝ}
    (h : vEdgeBot? T v = none) : vValBot T ωV v = 0 := by rw [vValBot_def, h]

@[simp] theorem hValRight_zero (T : RegularTMesh) (v : ℝ × ℝ) :
    hValRight T (0 : {e // e ∈ hEdges T.cells} → W) v = 0 := by
  cases h : hEdgeRight? T v <;> simp [hValRight_def, h]
@[simp] theorem hValLeft_zero (T : RegularTMesh) (v : ℝ × ℝ) :
    hValLeft T (0 : {e // e ∈ hEdges T.cells} → W) v = 0 := by
  cases h : hEdgeLeft? T v <;> simp [hValLeft_def, h]
@[simp] theorem vValTop_zero (T : RegularTMesh) (v : ℝ × ℝ) :
    vValTop T (0 : {e // e ∈ vEdges T.cells} → W) v = 0 := by
  cases h : vEdgeTop? T v <;> simp [vValTop_def, h]
@[simp] theorem vValBot_zero (T : RegularTMesh) (v : ℝ × ℝ) :
    vValBot T (0 : {e // e ∈ vEdges T.cells} → W) v = 0 := by
  cases h : vEdgeBot? T v <;> simp [vValBot_def, h]
end DirectionalValZero

section DirectionalValAlg
variable {W : Type*} [AddCommGroup W]

@[simp] theorem hValRight_add (T : RegularTMesh) (ω₁ ω₂ : {e // e ∈ hEdges T.cells} → W)
    (v : ℝ × ℝ) : hValRight T (ω₁ + ω₂) v = hValRight T ω₁ v + hValRight T ω₂ v := by
  cases h : hEdgeRight? T v <;> simp [hValRight_def, h]
@[simp] theorem hValRight_sub (T : RegularTMesh) (ω₁ ω₂ : {e // e ∈ hEdges T.cells} → W)
    (v : ℝ × ℝ) : hValRight T (ω₁ - ω₂) v = hValRight T ω₁ v - hValRight T ω₂ v := by
  cases h : hEdgeRight? T v <;> simp [hValRight_def, h]
@[simp] theorem hValLeft_add (T : RegularTMesh) (ω₁ ω₂ : {e // e ∈ hEdges T.cells} → W)
    (v : ℝ × ℝ) : hValLeft T (ω₁ + ω₂) v = hValLeft T ω₁ v + hValLeft T ω₂ v := by
  cases h : hEdgeLeft? T v <;> simp [hValLeft_def, h]
@[simp] theorem hValLeft_sub (T : RegularTMesh) (ω₁ ω₂ : {e // e ∈ hEdges T.cells} → W)
    (v : ℝ × ℝ) : hValLeft T (ω₁ - ω₂) v = hValLeft T ω₁ v - hValLeft T ω₂ v := by
  cases h : hEdgeLeft? T v <;> simp [hValLeft_def, h]
@[simp] theorem vValTop_add (T : RegularTMesh) (ω₁ ω₂ : {e // e ∈ vEdges T.cells} → W)
    (v : ℝ × ℝ) : vValTop T (ω₁ + ω₂) v = vValTop T ω₁ v + vValTop T ω₂ v := by
  cases h : vEdgeTop? T v <;> simp [vValTop_def, h]
@[simp] theorem vValTop_sub (T : RegularTMesh) (ω₁ ω₂ : {e // e ∈ vEdges T.cells} → W)
    (v : ℝ × ℝ) : vValTop T (ω₁ - ω₂) v = vValTop T ω₁ v - vValTop T ω₂ v := by
  cases h : vEdgeTop? T v <;> simp [vValTop_def, h]
@[simp] theorem vValBot_add (T : RegularTMesh) (ω₁ ω₂ : {e // e ∈ vEdges T.cells} → W)
    (v : ℝ × ℝ) : vValBot T (ω₁ + ω₂) v = vValBot T ω₁ v + vValBot T ω₂ v := by
  cases h : vEdgeBot? T v <;> simp [vValBot_def, h]
@[simp] theorem vValBot_sub (T : RegularTMesh) (ω₁ ω₂ : {e // e ∈ vEdges T.cells} → W)
    (v : ℝ × ℝ) : vValBot T (ω₁ - ω₂) v = vValBot T ω₁ v - vValBot T ω₂ v := by
  cases h : vEdgeBot? T v <;> simp [vValBot_def, h]
end DirectionalValAlg

section DirectionalValSmul
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

@[simp] theorem hValRight_smul (T : RegularTMesh) (c : ℝ) (ω : {e // e ∈ hEdges T.cells} → W)
    (v : ℝ × ℝ) : hValRight T (c • ω) v = c • hValRight T ω v := by
  cases h : hEdgeRight? T v <;> simp [hValRight_def, h]
@[simp] theorem hValLeft_smul (T : RegularTMesh) (c : ℝ) (ω : {e // e ∈ hEdges T.cells} → W)
    (v : ℝ × ℝ) : hValLeft T (c • ω) v = c • hValLeft T ω v := by
  cases h : hEdgeLeft? T v <;> simp [hValLeft_def, h]
@[simp] theorem vValTop_smul (T : RegularTMesh) (c : ℝ) (ω : {e // e ∈ vEdges T.cells} → W)
    (v : ℝ × ℝ) : vValTop T (c • ω) v = c • vValTop T ω v := by
  cases h : vEdgeTop? T v <;> simp [vValTop_def, h]
@[simp] theorem vValBot_smul (T : RegularTMesh) (c : ℝ) (ω : {e // e ∈ vEdges T.cells} → W)
    (v : ℝ × ℝ) : vValBot T (c • ω) v = c • vValBot T ω v := by
  cases h : vEdgeBot? T v <;> simp [vValBot_def, h]
end DirectionalValSmul

/-- Cellular 0-coboundary map `δ⁰ : (F → W) →ₗ[ℝ] (E_h → W) × (E_v → W)`, recording jumps
`p(top) - p(bot)` across horizontal edges and `p(right) - p(left)` across vertical edges. -/
def coboundary0 (T : RegularTMesh) (W : Type*) [AddCommGroup W] [Module ℝ W] :
    ({c // c ∈ T.cells} → W) →ₗ[ℝ]
      (({e // e ∈ hEdges T.cells} → W) × ({e // e ∈ vEdges T.cells} → W)) where
  toFun p :=
    (fun e ↦ p ⟨e.1.topCell, (mem_hEdges_iff.mp e.2).2⟩ -
      p ⟨e.1.botCell, (mem_hEdges_iff.mp e.2).1⟩,
     fun e ↦ p ⟨e.1.rightCell, (mem_vEdges_iff.mp e.2).2⟩ -
      p ⟨e.1.leftCell, (mem_vEdges_iff.mp e.2).1⟩)
  map_add' p q := by ext e <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> abel
  map_smul' c p := by ext e <;> simp [smul_sub]

@[simp] theorem coboundary0_fst_apply (T : RegularTMesh) {W : Type*}
    [AddCommGroup W] [Module ℝ W] (p : {c // c ∈ T.cells} → W) (e : {e // e ∈ hEdges T.cells}) :
    (coboundary0 T W p).1 e =
      p ⟨e.1.topCell, (mem_hEdges_iff.mp e.2).2⟩ - p ⟨e.1.botCell, (mem_hEdges_iff.mp e.2).1⟩ := by
  rfl

@[simp] theorem coboundary0_snd_apply (T : RegularTMesh) {W : Type*}
    [AddCommGroup W] [Module ℝ W] (p : {c // c ∈ T.cells} → W) (e : {e // e ∈ vEdges T.cells}) :
    (coboundary0 T W p).2 e =
      p ⟨e.1.rightCell, (mem_vEdges_iff.mp e.2).2⟩ -
        p ⟨e.1.leftCell, (mem_vEdges_iff.mp e.2).1⟩ := by
  rfl

/-- Cellular 1-coboundary (vertex circulation) map
`δ¹ : (E_h → W) × (E_v → W) →ₗ[ℝ] (V → W)` sending `(ωH, ωV)` at each interior vertex `v` to
`(hValRight ωH v - hValLeft ωH v) - (vValTop ωV v - vValBot ωV v)`. -/
def coboundary1 (T : RegularTMesh) (W : Type*) [AddCommGroup W] [Module ℝ W] :
    (({e // e ∈ hEdges T.cells} → W) × ({e // e ∈ vEdges T.cells} → W)) →ₗ[ℝ]
      ({v // v ∈ T.interiorVertices} → W) where
  toFun ω v :=
    (hValRight T ω.1 v.1 - hValLeft T ω.1 v.1) - (vValTop T ω.2 v.1 - vValBot T ω.2 v.1)
  map_add' ω₁ ω₂ := by
    ext v
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, hValRight_add, hValLeft_add, vValTop_add,
      vValBot_add]
    abel
  map_smul' c ω := by
    ext v
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, hValRight_smul,
      hValLeft_smul, vValTop_smul, vValBot_smul, smul_sub]

@[simp] theorem coboundary1_apply (T : RegularTMesh) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (ω : ({e // e ∈ hEdges T.cells} → W) × ({e // e ∈ vEdges T.cells} → W))
    (v : {v // v ∈ T.interiorVertices}) :
    coboundary1 T W ω v =
      (hValRight T ω.1 v.1 - hValLeft T ω.1 v.1) - (vValTop T ω.2 v.1 - vValBot T ω.2 v.1) := by
  rfl

private theorem val_coboundary0_quad {T : RegularTMesh} {W : Type*} [AddCommGroup W]
    (p : {c // c ∈ T.cells} → W) {α : Type*} (sel : Option α) (c₁ c₂ : {c // c ∈ T.cells})
    (out : W) (hnone : sel = none → c₁.1 = c₂.1 ∧ out = 0)
    (hsome : ∀ e, sel = some e → out = p c₁ - p c₂) : out = p c₁ - p c₂ := by
  cases h : sel with
  | none => obtain ⟨heq, hout⟩ := hnone h; rw [hout, Subtype.ext heq, sub_self]
  | some e => exact hsome e h

/-- The cellular cochain complex identity `δ¹ ∘ δ⁰ = 0` (Equation (5) circulation identity). -/
theorem coboundary1_comp_coboundary0 (T : RegularTMesh) (W : Type*)
    [AddCommGroup W] [Module ℝ W] :
    (coboundary1 T W).comp (coboundary0 T W) = 0 := by
  ext p v
  have hR : hValRight T (coboundary0 T W p).1 v.1 =
      p ⟨T.cellNE v.1 v.2, T.cellNE_mem v.1 v.2⟩ - p ⟨T.cellSE v.1 v.2, T.cellSE_mem v.1 v.2⟩ :=
    val_coboundary0_quad p (hEdgeRight? T v.1) _ _ _
      (fun h ↦ ⟨(hEdgeRight?_eq_none_iff v.2).mp h, hValRight_of_none h⟩)
      fun e he ↦ by
        obtain ⟨hb, ht⟩ := hEdgeRight?_cells v.2 he
        rw [hValRight_of_some he, coboundary0_fst_apply]
        exact congrArg₂ (· - ·) (congrArg p (Subtype.ext ht)) (congrArg p (Subtype.ext hb))
  have hL : hValLeft T (coboundary0 T W p).1 v.1 =
      p ⟨T.cellNW v.1 v.2, T.cellNW_mem v.1 v.2⟩ - p ⟨T.cellSW v.1 v.2, T.cellSW_mem v.1 v.2⟩ :=
    val_coboundary0_quad p (hEdgeLeft? T v.1) _ _ _
      (fun h ↦ ⟨(hEdgeLeft?_eq_none_iff v.2).mp h, hValLeft_of_none h⟩)
      fun e he ↦ by
        obtain ⟨hb, ht⟩ := hEdgeLeft?_cells v.2 he
        rw [hValLeft_of_some he, coboundary0_fst_apply]
        exact congrArg₂ (· - ·) (congrArg p (Subtype.ext ht)) (congrArg p (Subtype.ext hb))
  have hT : vValTop T (coboundary0 T W p).2 v.1 =
      p ⟨T.cellNE v.1 v.2, T.cellNE_mem v.1 v.2⟩ - p ⟨T.cellNW v.1 v.2, T.cellNW_mem v.1 v.2⟩ :=
    val_coboundary0_quad p (vEdgeTop? T v.1) _ _ _
      (fun h ↦ ⟨((vEdgeTop?_eq_none_iff v.2).mp h).symm, vValTop_of_none h⟩)
      fun e he ↦ by
        obtain ⟨hl, hr⟩ := vEdgeTop?_cells v.2 he
        rw [vValTop_of_some he, coboundary0_snd_apply]
        exact congrArg₂ (· - ·) (congrArg p (Subtype.ext hr)) (congrArg p (Subtype.ext hl))
  have hB : vValBot T (coboundary0 T W p).2 v.1 =
      p ⟨T.cellSE v.1 v.2, T.cellSE_mem v.1 v.2⟩ - p ⟨T.cellSW v.1 v.2, T.cellSW_mem v.1 v.2⟩ :=
    val_coboundary0_quad p (vEdgeBot? T v.1) _ _ _
      (fun h ↦ ⟨((vEdgeBot?_eq_none_iff v.2).mp h).symm, vValBot_of_none h⟩)
      fun e he ↦ by
        obtain ⟨hl, hr⟩ := vEdgeBot?_cells v.2 he
        rw [vValBot_of_some he, coboundary0_snd_apply]
        exact congrArg₂ (· - ·) (congrArg p (Subtype.ext hr)) (congrArg p (Subtype.ext hl))
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, coboundary1_apply,
    hR, hL, hT, hB]
  abel

/-! ## Kernel of `coboundary0` via Dual Connectivity -/

private theorem eq_of_mem_ker_coboundary0 {T : RegularTMesh} {W : Type*}
    [AddCommGroup W] [Module ℝ W] {p : {c // c ∈ T.cells} → W}
    (hp : p ∈ LinearMap.ker (coboundary0 T W)) (c₁ c₂ : {c // c ∈ T.cells}) :
    p c₁ = p c₂ := by
  have hstep : ∀ {a b : RectCell}, DualAdj T.cells a b →
      ∀ (ha : a ∈ T.cells) (hb : b ∈ T.cells), p ⟨a, ha⟩ = p ⟨b, hb⟩ := by
    intro a b hadj ha hb
    rcases hadj with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (sub_eq_zero.mp (congrFun (congrArg Prod.fst (LinearMap.mem_ker.mp hp)) ⟨e, he⟩)).symm
    · exact sub_eq_zero.mp (congrFun (congrArg Prod.fst (LinearMap.mem_ker.mp hp)) ⟨e, he⟩)
    · exact (sub_eq_zero.mp (congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp hp)) ⟨e, he⟩)).symm
    · exact sub_eq_zero.mp (congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp hp)) ⟨e, he⟩)
  have hmem : ∀ {a b : RectCell}, DualAdj T.cells a b → a ∈ T.cells ∧ b ∈ T.cells := by
    rintro a b (⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    exacts [mem_hEdges_iff.mp he, (mem_hEdges_iff.mp he).symm,
      mem_vEdges_iff.mp he, (mem_vEdges_iff.mp he).symm]
  have hgen : ∀ {b : RectCell}, Relation.ReflTransGen (DualAdj T.cells) c₁.1 b →
      ∀ (hb : b ∈ T.cells), p c₁ = p ⟨b, hb⟩ := fun h ↦ by
    induction h with
    | refl => intro _; rfl
    | @tail x y _ hadj ih => intro hy; exact (ih (hmem hadj).1).trans (hstep hadj (hmem hadj).1 hy)
  exact hgen (T.dual_connected c₁.1 c₁.2 c₂.1 c₂.2) c₂.2

/-- Linear equivalence identifying `ker (coboundary0 T W)` with constant functions `W`,
evaluated at the base cell `T.nonempty.choose`. -/
def kerCoboundary0Equiv (T : RegularTMesh) (W : Type*) [AddCommGroup W] [Module ℝ W] :
    LinearMap.ker (coboundary0 T W) ≃ₗ[ℝ] W where
  toFun p := p.1 ⟨T.nonempty.choose, T.nonempty.choose_spec⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun _ ↦ w, LinearMap.mem_ker.mpr (by ext <;> simp)⟩
  left_inv p := by
    ext c
    exact (eq_of_mem_ker_coboundary0 p.2 c ⟨T.nonempty.choose, T.nonempty.choose_spec⟩).symm
  right_inv _ := rfl

@[simp] theorem kerCoboundary0Equiv_apply (T : RegularTMesh) {W : Type*}
    [AddCommGroup W] [Module ℝ W] (p : LinearMap.ker (coboundary0 T W)) :
    kerCoboundary0Equiv T W p = p.1 ⟨T.nonempty.choose, T.nonempty.choose_spec⟩ := by rfl

@[simp] theorem kerCoboundary0Equiv_symm_apply (T : RegularTMesh) {W : Type*}
    [AddCommGroup W] [Module ℝ W] (w : W) (c : {c // c ∈ T.cells}) :
    ((kerCoboundary0Equiv T W).symm w).1 c = w := by rfl

/-- Two 0-cochains on `T` have the same coboundary iff they differ by a global constant in `W`. -/
theorem coboundary0_eq_iff_exists_const (T : RegularTMesh) {W : Type*}
    [AddCommGroup W] [Module ℝ W] {p q : {c // c ∈ T.cells} → W} :
    coboundary0 T W p = coboundary0 T W q ↔ ∃ w : W, ∀ c, p c = q c + w := by
  constructor
  · intro heq
    have hker : p - q ∈ LinearMap.ker (coboundary0 T W) := by
      rw [LinearMap.mem_ker, map_sub, heq, sub_self]
    refine ⟨(p - q) ⟨T.nonempty.choose, T.nonempty.choose_spec⟩, fun c ↦ ?_⟩
    exact eq_add_of_sub_eq'
      (eq_of_mem_ker_coboundary0 hker c ⟨T.nonempty.choose, T.nonempty.choose_spec⟩)
  · rintro ⟨w, hw⟩; ext e <;> simp [hw]

/-! ## Surjectivity of `coboundary1` via Dual Injectivity and Exactness -/

private theorem eval_pi_single_eq {α : Type*} [DecidableEq α]
    (T : RegularTMesh) [DecidableEq {v // v ∈ T.interiorVertices}]
    [DecidablePred (· ∈ T.interiorVertices)]
    (sel : ℝ × ℝ → Option α) (val : ℝ) (e : α) (pt : ℝ × ℝ)
    (v : {v // v ∈ T.interiorVertices})
    (hnone : sel v.1 = none → val = 0)
    (hsome_val : ∀ x, sel v.1 = some x → val = Pi.single (M := fun _ : α ↦ ℝ) e (1 : ℝ) x)
    (hsel : ∀ w : ℝ × ℝ, sel w = some e ↔ w = pt) :
    val = (if hv : pt ∈ T.interiorVertices then
      Pi.single (M := fun _ : {v // v ∈ T.interiorVertices} ↦ ℝ) ⟨pt, hv⟩ (1 : ℝ) v else 0) := by
  by_cases hveq : v.1 = pt
  · have hpt : pt ∈ T.interiorVertices := hveq ▸ v.2
    have hsome : sel v.1 = some e := (hsel v.1).mpr hveq
    have hvsub : v = ⟨pt, hpt⟩ := Subtype.ext hveq
    rw [hsome_val e hsome, Pi.single_eq_same, dite_eq_left_of_eq_true (eq_true hpt), hvsub,
      Pi.single_eq_same]
  · have hzero : val = 0 := by
      cases h : sel v.1 with
      | none => exact hnone h
      | some e' =>
        have hne : e' ≠ e := by rintro rfl; exact hveq ((hsel v.1).mp h)
        rw [hsome_val e' h, Pi.single_eq_of_ne (M := fun _ : α ↦ ℝ) hne (1 : ℝ)]
    rw [hzero]
    split_ifs with hpt
    · have hne : v ≠ ⟨pt, hpt⟩ := fun h ↦ hveq (congrArg Subtype.val h)
      exact (Pi.single_eq_of_ne (M := fun _ : {v // v ∈ T.interiorVertices} ↦ ℝ) hne (1 : ℝ)).symm
    · rfl

/-- The real cellular 1-coboundary `coboundary1 T ℝ` is surjective on any regular T-mesh,
proved by showing its dual map is injective via a lexicographic-minimum argument. -/
theorem coboundary1_surjective_real (T : RegularTMesh) :
    Function.Surjective (coboundary1 T ℝ) := by
  classical
  rw [← LinearMap.dualMap_injective_iff, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro φ hφ; rw [LinearMap.mem_ker] at hφ
  let fExt : ℝ × ℝ → ℝ := fun v ↦
    if hv : v ∈ T.interiorVertices then
      φ (Pi.single (M := fun _ : {v // v ∈ T.interiorVertices} ↦ ℝ) ⟨v, hv⟩ (1 : ℝ))
    else 0
  have hH_const : ∀ e ∈ hEdges T.cells, fExt (e.x₀, e.y) = fExt (e.x₁, e.y) := by
    intro e he; let es : {e // e ∈ hEdges T.cells} := ⟨e, he⟩
    have hcb : coboundary1 T ℝ (Pi.single es (1 : ℝ), 0) =
        (if hv : (e.x₀, e.y) ∈ T.interiorVertices then
          Pi.single (M := fun _ : {v // v ∈ T.interiorVertices} ↦ ℝ) ⟨(e.x₀, e.y), hv⟩ (1 : ℝ)
        else 0) -
        (if hv : (e.x₁, e.y) ∈ T.interiorVertices then
          Pi.single (M := fun _ : {v // v ∈ T.interiorVertices} ↦ ℝ) ⟨(e.x₁, e.y), hv⟩ (1 : ℝ)
        else 0) := by
      ext v
      have hR := eval_pi_single_eq T (hEdgeRight? T) (hValRight T (Pi.single es (1 : ℝ)) v.1)
        es (e.x₀, e.y) v hValRight_of_none (fun _ ↦ hValRight_of_some)
        (fun w ↦ by rw [hEdgeRight?_eq_some_iff, Prod.ext_iff]; exact ⟨fun h ↦ ⟨h.2.symm, h.1.symm⟩,
          fun h ↦ ⟨h.2.symm, h.1.symm⟩⟩)
      have hL := eval_pi_single_eq T (hEdgeLeft? T) (hValLeft T (Pi.single es (1 : ℝ)) v.1)
        es (e.x₁, e.y) v hValLeft_of_none (fun _ ↦ hValLeft_of_some)
        (fun w ↦ by rw [hEdgeLeft?_eq_some_iff, Prod.ext_iff]; exact ⟨fun h ↦ ⟨h.2.symm, h.1.symm⟩,
          fun h ↦ ⟨h.2.symm, h.1.symm⟩⟩)
      simp only [coboundary1_apply, vValTop_zero, vValBot_zero, sub_self, sub_zero, Pi.sub_apply]
      rw [hR, hL]; split_ifs <;> rfl
    have h0 : φ (coboundary1 T ℝ (Pi.single es (1 : ℝ), 0)) = 0 := by
      simpa [LinearMap.dualMap_apply] using congrArg (fun f ↦ f (Pi.single es (1 : ℝ), 0)) hφ
    rw [hcb, map_sub] at h0
    exact sub_eq_zero.mp (by dsimp only [fExt]; simpa [apply_dite φ] using h0)
  have hV_const : ∀ e ∈ vEdges T.cells, fExt (e.x, e.y₁) = fExt (e.x, e.y₀) := by
    intro e he; let es : {e // e ∈ vEdges T.cells} := ⟨e, he⟩
    have hcb : coboundary1 T ℝ (0, Pi.single es (1 : ℝ)) =
        (if hv : (e.x, e.y₁) ∈ T.interiorVertices then
          Pi.single (M := fun _ : {v // v ∈ T.interiorVertices} ↦ ℝ) ⟨(e.x, e.y₁), hv⟩ (1 : ℝ)
        else 0) -
        (if hv : (e.x, e.y₀) ∈ T.interiorVertices then
          Pi.single (M := fun _ : {v // v ∈ T.interiorVertices} ↦ ℝ) ⟨(e.x, e.y₀), hv⟩ (1 : ℝ)
        else 0) := by
      ext v
      have hT := eval_pi_single_eq T (vEdgeTop? T) (vValTop T (Pi.single es (1 : ℝ)) v.1)
        es (e.x, e.y₀) v vValTop_of_none (fun _ ↦ vValTop_of_some)
        (fun w ↦ by rw [vEdgeTop?_eq_some_iff, Prod.ext_iff]; exact ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩,
          fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩)
      have hB := eval_pi_single_eq T (vEdgeBot? T) (vValBot T (Pi.single es (1 : ℝ)) v.1)
        es (e.x, e.y₁) v vValBot_of_none (fun _ ↦ vValBot_of_some)
        (fun w ↦ by rw [vEdgeBot?_eq_some_iff, Prod.ext_iff]; exact ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩,
          fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩)
      simp only [coboundary1_apply, hValRight_zero, hValLeft_zero, sub_self, zero_sub, neg_sub,
        Pi.sub_apply]
      rw [hT, hB]; split_ifs <;> rfl
    have h0 : φ (coboundary1 T ℝ (0, Pi.single es (1 : ℝ))) = 0 := by
      simpa [LinearMap.dualMap_apply] using congrArg (fun f ↦ f (0, Pi.single es (1 : ℝ))) hφ
    rw [hcb, map_sub] at h0
    exact sub_eq_zero.mp (by dsimp only [fExt]; simpa [apply_dite φ] using h0)
  have hzero : ∀ v ∈ T.interiorVertices, fExt v = 0 := by
    by_contra hne; push Not at hne
    let S : Finset (ℝ × ℝ) := T.interiorVertices.filter fun v ↦ fExt v ≠ 0
    have hS : S.Nonempty := let ⟨v, hv, hfv⟩ := hne; ⟨v, Finset.mem_filter.mpr ⟨hv, hfv⟩⟩
    let xMin : ℝ := (S.image Prod.fst).min' (hS.image Prod.fst)
    let Sx : Finset (ℝ × ℝ) := S.filter fun v ↦ v.1 = xMin
    have hSx : Sx.Nonempty := by
      obtain ⟨v, hvS, hvx⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image Prod.fst) (hS.image _))
      exact ⟨v, Finset.mem_filter.mpr ⟨hvS, hvx⟩⟩
    let yMin : ℝ := (Sx.image Prod.snd).min' (hSx.image Prod.snd)
    obtain ⟨v, hvSx, hvy⟩ := Finset.mem_image.mp (Finset.min'_mem (Sx.image Prod.snd) (hSx.image _))
    have hvS := (Finset.mem_filter.mp hvSx).1; have hvx := (Finset.mem_filter.mp hvSx).2
    have hv := (Finset.mem_filter.mp hvS).1; have hfv := (Finset.mem_filter.mp hvS).2
    have hNW_SW : T.cellNW v hv = T.cellSW v hv := by
      by_contra hneq; obtain ⟨e, he, hy, hx⟩ := exists_hEdge_left_of_ne' hv hneq
      have hne0 : fExt (e.x₀, e.y) ≠ 0 := by
        rw [hH_const e he, show (e.x₁, e.y) = v from Prod.ext hx hy]; exact hfv
      have hint : (e.x₀, e.y) ∈ T.interiorVertices :=
        by_contra fun hnot ↦ hne0 (by simp [fExt, hnot])
      have hle := Finset.min'_le (S.image Prod.fst) e.x₀
        (Finset.mem_image.mpr ⟨(e.x₀, e.y), Finset.mem_filter.mpr ⟨hint, hne0⟩, rfl⟩)
      linarith [e.hx, hx, hvx]
    have hSW_SE : T.cellSW v hv = T.cellSE v hv := by
      by_contra hneq; obtain ⟨e, he, hx, hy⟩ := exists_vEdge_bot_of_ne' hv hneq
      have hne0 : fExt (e.x, e.y₀) ≠ 0 := by
        rw [← hV_const e he, show (e.x, e.y₁) = v from Prod.ext hx hy]; exact hfv
      have hint : (e.x, e.y₀) ∈ T.interiorVertices :=
        by_contra fun hnot ↦ hne0 (by simp [fExt, hnot])
      have hmemSx : (e.x, e.y₀) ∈ Sx :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hint, hne0⟩, hx.trans hvx⟩
      have hle := Finset.min'_le (Sx.image Prod.snd) e.y₀ (Finset.mem_image.mpr ⟨_, hmemSx, rfl⟩)
      linarith [e.hy, hy, hvy]
    have hNW := T.coversNW_cellNW v hv; have hSE := T.coversSE_cellSE v hv
    rw [hNW_SW.trans hSW_SE] at hNW; set c := T.cellSE v hv
    have hopen : (WithLp.toLp 2 ![v.1, v.2] : EuclideanSpace ℝ (Fin 2)) ∈ c.openRect := by
      rw [RectCell.mem_openRect_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨hNW.1, hSE.2.1, hSE.2.2.1, hNW.2.2.2⟩
    rcases T.mem_vertices_iff.mp (T.interiorVertices_subset hv) with ⟨c₀, hc₀, hvc₀⟩
    rw [RectCell.mem_corners_iff] at hvc₀
    have hne_c : c ≠ c₀ := by
      rintro rfl; rw [RectCell.mem_openRect_iff] at hopen
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hopen
      rcases hvc₀ with ⟨hx | hx, _⟩ <;> linarith
    have hclosed : (WithLp.toLp 2 ![v.1, v.2] : EuclideanSpace ℝ (Fin 2)) ∈ c₀.closedRect := by
      rw [RectCell.mem_closedRect_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases hvc₀ with ⟨hx | hx, hy | hy⟩ <;>
        exact ⟨by linarith [c₀.hx], by linarith [c₀.hx], by linarith [c₀.hy], by linarith [c₀.hy]⟩
    exact Set.disjoint_left.mp (T.no_edge_pierce c (T.cellSE_mem v hv) c₀ hc₀ hne_c) hopen hclosed
  ext v
  simpa [fExt, v.2] using hzero v.1 v.2

/-- The cellular 1-coboundary `coboundary1 T W` is surjective for every real vector space `W`,
obtained by transporting a real right inverse of `coboundary1 T ℝ` linearly to `W`. -/
theorem coboundary1_surjective (T : RegularTMesh) (W : Type*)
    [AddCommGroup W] [Module ℝ W] :
    Function.Surjective (coboundary1 T W) := by
  classical
  have hsurj : ∀ u : {v // v ∈ T.interiorVertices},
      ∃ ω, coboundary1 T ℝ ω =
        Pi.single (M := fun _ : {v // v ∈ T.interiorVertices} ↦ ℝ) u (1 : ℝ) :=
    fun u ↦ coboundary1_surjective_real T _
  let sH : {v // v ∈ T.interiorVertices} → {e // e ∈ hEdges T.cells} → ℝ :=
    fun u ↦ (hsurj u).choose.1
  let sV : {v // v ∈ T.interiorVertices} → {e // e ∈ vEdges T.cells} → ℝ :=
    fun u ↦ (hsurj u).choose.2
  have hs_spec : ∀ u v : {v // v ∈ T.interiorVertices},
      (hValRight T (sH u) v.1 - hValLeft T (sH u) v.1) -
        (vValTop T (sV u) v.1 - vValBot T (sV u) v.1) =
      Pi.single (M := fun _ : {v // v ∈ T.interiorVertices} ↦ ℝ) u (1 : ℝ) v :=
    fun u v ↦ by simpa [coboundary1_apply, sH, sV] using congrFun (hsurj u).choose_spec v
  intro g
  let ωH : {e // e ∈ hEdges T.cells} → W := fun e ↦ ∑ u, sH u e • g u
  let ωV : {e // e ∈ vEdges T.cells} → W := fun e ↦ ∑ u, sV u e • g u
  refine ⟨(ωH, ωV), ?_⟩
  ext v
  have hR : hValRight T ωH v.1 = ∑ u, hValRight T (sH u) v.1 • g u := by
    cases h : hEdgeRight? T v.1 <;> simp [hValRight_def, h, ωH]
  have hL : hValLeft T ωH v.1 = ∑ u, hValLeft T (sH u) v.1 • g u := by
    cases h : hEdgeLeft? T v.1 <;> simp [hValLeft_def, h, ωH]
  have hT : vValTop T ωV v.1 = ∑ u, vValTop T (sV u) v.1 • g u := by
    cases h : vEdgeTop? T v.1 <;> simp [vValTop_def, h, ωV]
  have hB : vValBot T ωV v.1 = ∑ u, vValBot T (sV u) v.1 • g u := by
    cases h : vEdgeBot? T v.1 <;> simp [vValBot_def, h, ωV]
  rw [coboundary1_apply, hR, hL, hT, hB, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ u : {v // v ∈ T.interiorVertices},
      (hValRight T (sH u) v.1 • g u - hValLeft T (sH u) v.1 • g u) -
        (vValTop T (sV u) v.1 • g u - vValBot T (sV u) v.1 • g u) =
      Pi.single (M := fun _ : {v // v ∈ T.interiorVertices} ↦ ℝ) u (1 : ℝ) v • g u :=
    fun u ↦ by rw [← sub_smul, ← sub_smul, ← sub_smul, hs_spec u v]
  simp_rw [hterm, Pi.single_apply, ite_smul, one_smul, zero_smul]
  simp

/-- Exactness of the cellular cochain complex on any regular T-mesh without holes:
`range (coboundary0 T W) = ker (coboundary1 T W)` for every finite-dimensional `ℝ`-vector
space `W`. -/
theorem range_coboundary0_eq_ker_coboundary1 (T : RegularTMesh) (W : Type*)
    [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W] :
    LinearMap.range (coboundary0 T W) = LinearMap.ker (coboundary1 T W) := by
  have hle : LinearMap.range (coboundary0 T W) ≤ LinearMap.ker (coboundary1 T W) := by
    rintro _ ⟨p, rfl⟩
    exact congrArg (fun f ↦ f p) (coboundary1_comp_coboundary0 T W)
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h0 := LinearMap.finrank_range_add_finrank_ker (coboundary0 T W)
  have h1 := LinearMap.finrank_range_add_finrank_ker (coboundary1 T W)
  have hker0 : Module.finrank ℝ (LinearMap.ker (coboundary0 T W)) = Module.finrank ℝ W :=
    (kerCoboundary0Equiv T W).finrank_eq
  have hran1 : Module.finrank ℝ (LinearMap.range (coboundary1 T W)) =
      (interiorVertices T.cells).card * Module.finrank ℝ W := by
    rw [LinearMap.range_eq_top.mpr (coboundary1_surjective T W), finrank_top,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, T.interiorVertices_def]
  have hdom0 : Module.finrank ℝ ({c // c ∈ T.cells} → W) = T.cells.card * Module.finrank ℝ W := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul]
  have hdom1 : Module.finrank ℝ (({e // e ∈ hEdges T.cells} → W) ×
      ({e // e ∈ vEdges T.cells} → W)) =
      (hEdges T.cells).card * Module.finrank ℝ W + (vEdges T.cells).card * Module.finrank ℝ W := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
      Fintype.card_coe, Fintype.card_coe, smul_eq_mul, smul_eq_mul]
  rw [hker0, hdom0] at h0; rw [hran1, hdom1] at h1
  have heuler := congrArg (· * Module.finrank ℝ W) T.no_holes
  simp only [add_mul, one_mul] at heuler
  omega

/-- Specialization of cellular exactness to `biDegreeSubmodule d₁ d₂`: any edge jumps `(ωH, ωV)`
satisfying the interior-vertex circulation compatibility `coboundary1 = 0` integrate to cell
polynomials `p : {c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂`, uniquely up to a global polynomial
in `biDegreeSubmodule d₁ d₂`. -/
theorem exists_cellPolys_of_vertex_compat (T : RegularTMesh) (d₁ d₂ : ℕ)
    (ωH : {e // e ∈ hEdges T.cells} → biDegreeSubmodule d₁ d₂)
    (ωV : {e // e ∈ vEdges T.cells} → biDegreeSubmodule d₁ d₂)
    (hcompat : coboundary1 T (biDegreeSubmodule d₁ d₂) (ωH, ωV) = 0) :
    (∃ p : {c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂,
      coboundary0 T (biDegreeSubmodule d₁ d₂) p = (ωH, ωV)) ∧
    (∀ p₁ p₂ : {c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂,
      coboundary0 T (biDegreeSubmodule d₁ d₂) p₁ = (ωH, ωV) →
      coboundary0 T (biDegreeSubmodule d₁ d₂) p₂ = (ωH, ωV) →
      ∃ q : biDegreeSubmodule d₁ d₂, ∀ c, p₁ c = p₂ c + q) := by
  have hex : (ωH, ωV) ∈ LinearMap.range (coboundary0 T (biDegreeSubmodule d₁ d₂)) := by
    rw [range_coboundary0_eq_ker_coboundary1]; exact LinearMap.mem_ker.mpr hcompat
  exact ⟨hex, fun _ _ h₁ h₂ ↦ (coboundary0_eq_iff_exists_const T).mp (h₁.trans h₂.symm)⟩

/-! ## Segment-Chain Incidence and Telescoping Along `HSeg` and `VSeg` -/

private theorem hSeg_x₁_mono {T : RegularTMesh} {s : HSeg} (hs : s ∈ T.hSegs)
    {k m : ℕ} (hk : k < s.edges.length) (hm : m < s.edges.length) (hkm : k ≤ m) :
    (s.edges[k]'hk).x₁ ≤ (s.edges[m]'hm).x₁ := by
  have hch := (T.hSeg_spec hs).2.2.2.2.2.2.2.2.2.1
  induction m with
  | zero => cases Nat.eq_zero_of_le_zero hkm; exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_of_succ_lt hm) (Nat.le_of_lt_succ hlt)).trans
        ((hch m hm) ▸ (s.edges[m + 1]'hm).hx.le)

private theorem vSeg_y₁_mono {T : RegularTMesh} {s : VSeg} (hs : s ∈ T.vSegs)
    {k m : ℕ} (hk : k < s.edges.length) (hm : m < s.edges.length) (hkm : k ≤ m) :
    (s.edges[k]'hk).y₁ ≤ (s.edges[m]'hm).y₁ := by
  have hch := (T.vSeg_spec hs).2.2.2.2.2.2.2.2.2.1
  induction m with
  | zero => cases Nat.eq_zero_of_le_zero hkm; exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_of_succ_lt hm) (Nat.le_of_lt_succ hlt)).trans
        ((hch m hm) ▸ (s.edges[m + 1]'hm).hy.le)

/-- At an internal vertex `(s.edges[i].x₁, s.y)` along a maximal horizontal segment `s ∈ T.hSegs`,
the vertex is interior, the arriving left edge is `s.edges[i]`, and the departing right edge is
`s.edges[i + 1]`. -/
theorem hSeg_internal_incident {T : RegularTMesh} {s : HSeg} (hs : s ∈ T.hSegs)
    (i : ℕ) (hi : i + 1 < s.edges.length) :
    let eᵢ := s.edges[i]'(Nat.lt_of_succ_lt hi)
    let eₙ := s.edges[i + 1]'hi
    ∃ (heᵢ : eᵢ ∈ hEdges T.cells) (heₙ : eₙ ∈ hEdges T.cells),
      (eᵢ.x₁, s.y) ∈ T.interiorVertices ∧
      hEdgeLeft? T (eᵢ.x₁, s.y) = some ⟨eᵢ, heᵢ⟩ ∧
      hEdgeRight? T (eᵢ.x₁, s.y) = some ⟨eₙ, heₙ⟩ := by
  obtain ⟨hne, _, _, hmem_e, hv_eq, _, _, _, hmid, hch, hhead, hlast⟩ := T.hSeg_spec hs
  set eᵢ := s.edges[i]'(Nat.lt_of_succ_lt hi); set eₙ := s.edges[i + 1]'hi
  have heᵢ_p := hmem_e eᵢ (List.getElem_mem _); have heₙ_p := hmem_e eₙ (List.getElem_mem _)
  have hx_eq : eᵢ.x₁ = eₙ.x₀ := hch i hi
  have hv_mem : (eᵢ.x₁, s.y) ∈ s.vertices :=
    hv_eq ▸ List.mem_cons_of_mem _ (List.mem_map.mpr ⟨eᵢ, List.getElem_mem _, rfl⟩)
  have hneL : (eᵢ.x₁, s.y) ≠ s.leftEndpoint := fun h ↦ by
    have hx : eᵢ.x₁ = s.x₀ := by simpa [HSeg.leftEndpoint_def] using congrArg Prod.fst h
    have hh := hhead hne; rw [List.head_eq_getElem_zero] at hh
    have hm := hSeg_x₁_mono hs (List.length_pos_of_ne_nil hne)
      (Nat.lt_of_succ_lt hi) (Nat.zero_le i)
    linarith [(s.edges[0]'(List.length_pos_of_ne_nil hne)).hx]
  have hneR : (eᵢ.x₁, s.y) ≠ s.rightEndpoint := fun h ↦ by
    have hx : eᵢ.x₁ = s.x₁ := by simpa [HSeg.rightEndpoint_def] using congrArg Prod.fst h
    have hl := hlast hne; rw [List.getLast_eq_getElem] at hl
    have hm := hSeg_x₁_mono hs hi
      (Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one) (by omega)
    linarith [eₙ.hx]
  exact ⟨heᵢ_p.1, heₙ_p.1, hmid _ hv_mem hneL hneR,
    hEdgeLeft?_eq_some_iff.mpr ⟨heᵢ_p.2, rfl⟩, hEdgeRight?_eq_some_iff.mpr ⟨heₙ_p.2, hx_eq.symm⟩⟩

/-- At the left endpoint of any `s ∈ T.hSegs`, no horizontal edge arrives from the left and the
departing right edge is `s.edges.head`. -/
theorem hSeg_leftEndpoint_incident {T : RegularTMesh} {s : HSeg} (hs : s ∈ T.hSegs) :
    have hne : s.edges ≠ [] := (T.hSeg_spec hs).1
    have hhead : s.edges.head hne ∈ hEdges T.cells :=
      ((T.hSeg_spec hs).2.2.2.1 _ (List.head_mem hne)).1
    hEdgeLeft? T s.leftEndpoint = none ∧
    hEdgeRight? T s.leftEndpoint = some ⟨s.edges.head hne, hhead⟩ := by
  obtain ⟨hne, _, hnd_v, hmem_e, hv_eq, _, _, _, _, _, hhead_x₀, _⟩ := T.hSeg_spec hs
  refine ⟨by_contra fun hne_opt ↦ ?_, hEdgeRight?_eq_some_iff.mpr ?_⟩
  · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hne_opt
    obtain ⟨hy, hx⟩ := hEdgeLeft?_eq_some_iff.mp he
    rw [HSeg.leftEndpoint_def] at hy hx
    obtain ⟨s', hs', hes'⟩ := T.exists_hSeg_of_hEdge e.2
    have hv_s' : s.leftEndpoint ∈ s'.vertices := by
      have he_y' := ((T.hSeg_spec hs').2.2.2.1 e.1 hes').2
      rw [(T.hSeg_spec hs').2.2.2.2.1, HSeg.leftEndpoint_def]
      exact List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨e.1, hes', Prod.ext hx (he_y'.symm.trans hy)⟩)
    have hv_s : s.leftEndpoint ∈ s.vertices := by
      rw [hv_eq, HSeg.leftEndpoint_def]; exact List.mem_cons_self
    obtain rfl : s' = s := by_contra fun hne_s ↦ Finset.disjoint_left.mp
      (T.hSegs_disjoint_vertices hs' hs hne_s)
      (List.mem_toFinset.mpr hv_s') (List.mem_toFinset.mpr hv_s)
    rw [hv_eq, List.nodup_cons] at hnd_v
    exact hnd_v.1 (List.mem_map.mpr ⟨e.1, hes', Prod.ext hx rfl⟩)
  · simp only [HSeg.leftEndpoint_def]
    exact ⟨(hmem_e _ (List.head_mem hne)).2, hhead_x₀ hne⟩

/-- At the right endpoint of any `s ∈ T.hSegs`, no horizontal edge departs to the right and the
arriving left edge is `s.edges.getLast`. -/
theorem hSeg_rightEndpoint_incident {T : RegularTMesh} {s : HSeg} (hs : s ∈ T.hSegs) :
    have hne : s.edges ≠ [] := (T.hSeg_spec hs).1
    have hlast : s.edges.getLast hne ∈ hEdges T.cells :=
      ((T.hSeg_spec hs).2.2.2.1 _ (List.getLast_mem hne)).1
    hEdgeRight? T s.rightEndpoint = none ∧
    hEdgeLeft? T s.rightEndpoint = some ⟨s.edges.getLast hne, hlast⟩ := by
  obtain ⟨hne, _, _, hmem_e, hv_eq, _, _, _, _, _, _, hlast_x₁⟩ := T.hSeg_spec hs
  refine ⟨by_contra fun hne_opt ↦ ?_, hEdgeLeft?_eq_some_iff.mpr ?_⟩
  · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hne_opt
    obtain ⟨hy, hx⟩ := hEdgeRight?_eq_some_iff.mp he
    rw [HSeg.rightEndpoint_def] at hy hx
    obtain ⟨s', hs', hes'⟩ := T.exists_hSeg_of_hEdge e.2
    have hv_s' : s.rightEndpoint ∈ s'.vertices := by
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hes'; have hspec' := T.hSeg_spec hs'
      have he_y' := (hspec'.2.2.2.1 e.1 hes').2; rw [hspec'.2.2.2.2.1, HSeg.rightEndpoint_def]
      cases k with
      | zero =>
        have hh := hspec'.2.2.2.2.2.2.2.2.2.2.1 hspec'.1; rw [List.head_eq_getElem_zero, hget] at hh
        rw [show (s.x₁, s.y) = (s'.x₀, s'.y) from Prod.ext (hx.symm.trans hh) (hy.symm.trans he_y')]
        exact List.mem_cons_self
      | succ k =>
        have hstep := hspec'.2.2.2.2.2.2.2.2.2.1 k hk; rw [hget] at hstep
        exact List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨s'.edges[k]'(Nat.lt_of_succ_lt hk), List.getElem_mem _,
            Prod.ext (hstep.trans hx) (he_y'.symm.trans hy)⟩)
    have hv_s : s.rightEndpoint ∈ s.vertices := by
      rw [hv_eq, HSeg.rightEndpoint_def]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨s.edges.getLast hne, List.getLast_mem hne, Prod.ext (hlast_x₁ hne) rfl⟩)
    have hs_eq : s' = s := by_contra fun hne_s ↦ Finset.disjoint_left.mp
      (T.hSegs_disjoint_vertices hs' hs hne_s)
      (List.mem_toFinset.mpr hv_s') (List.mem_toFinset.mpr hv_s)
    rw [hs_eq] at hes'
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hes'
    have hl := hlast_x₁ hne; rw [List.getLast_eq_getElem] at hl
    have hm := hSeg_x₁_mono hs hk
      (Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one) (by omega)
    rw [← hget] at hx; linarith [(s.edges[k]'hk).hx]
  · simp only [HSeg.rightEndpoint_def]
    exact ⟨(hmem_e _ (List.getLast_mem hne)).2, hlast_x₁ hne⟩

/-- At an internal vertex `(s.x, s.edges[i].y₁)` along a maximal vertical segment `s ∈ T.vSegs`,
the vertex is interior, the arriving bottom edge is `s.edges[i]`, and the departing top edge is
`s.edges[i + 1]`. -/
theorem vSeg_internal_incident {T : RegularTMesh} {s : VSeg} (hs : s ∈ T.vSegs)
    (i : ℕ) (hi : i + 1 < s.edges.length) :
    let eᵢ := s.edges[i]'(Nat.lt_of_succ_lt hi)
    let eₙ := s.edges[i + 1]'hi
    ∃ (heᵢ : eᵢ ∈ vEdges T.cells) (heₙ : eₙ ∈ vEdges T.cells),
      (s.x, eᵢ.y₁) ∈ T.interiorVertices ∧
      vEdgeBot? T (s.x, eᵢ.y₁) = some ⟨eᵢ, heᵢ⟩ ∧
      vEdgeTop? T (s.x, eᵢ.y₁) = some ⟨eₙ, heₙ⟩ := by
  obtain ⟨hne, _, _, hmem_e, hv_eq, _, _, _, hmid, hch, hhead, hlast⟩ := T.vSeg_spec hs
  set eᵢ := s.edges[i]'(Nat.lt_of_succ_lt hi); set eₙ := s.edges[i + 1]'hi
  have heᵢ_p := hmem_e eᵢ (List.getElem_mem _); have heₙ_p := hmem_e eₙ (List.getElem_mem _)
  have hy_eq : eᵢ.y₁ = eₙ.y₀ := hch i hi
  have hv_mem : (s.x, eᵢ.y₁) ∈ s.vertices :=
    hv_eq ▸ List.mem_cons_of_mem _ (List.mem_map.mpr ⟨eᵢ, List.getElem_mem _, rfl⟩)
  have hneB : (s.x, eᵢ.y₁) ≠ s.botEndpoint := fun h ↦ by
    have hy : eᵢ.y₁ = s.y₀ := by simpa [VSeg.botEndpoint_def] using congrArg Prod.snd h
    have hh := hhead hne; rw [List.head_eq_getElem_zero] at hh
    have hm := vSeg_y₁_mono hs (List.length_pos_of_ne_nil hne)
      (Nat.lt_of_succ_lt hi) (Nat.zero_le i)
    linarith [(s.edges[0]'(List.length_pos_of_ne_nil hne)).hy]
  have hneT : (s.x, eᵢ.y₁) ≠ s.topEndpoint := fun h ↦ by
    have hy : eᵢ.y₁ = s.y₁ := by simpa [VSeg.topEndpoint_def] using congrArg Prod.snd h
    have hl := hlast hne; rw [List.getLast_eq_getElem] at hl
    have hm := vSeg_y₁_mono hs hi
      (Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one) (by omega)
    linarith [eₙ.hy]
  exact ⟨heᵢ_p.1, heₙ_p.1, hmid _ hv_mem hneB hneT,
    vEdgeBot?_eq_some_iff.mpr ⟨heᵢ_p.2, rfl⟩, vEdgeTop?_eq_some_iff.mpr ⟨heₙ_p.2, hy_eq.symm⟩⟩

/-- At the bottom endpoint of any `s ∈ T.vSegs`, no vertical edge arrives from below and the
departing top edge is `s.edges.head`. -/
theorem vSeg_botEndpoint_incident {T : RegularTMesh} {s : VSeg} (hs : s ∈ T.vSegs) :
    have hne : s.edges ≠ [] := (T.vSeg_spec hs).1
    have hhead : s.edges.head hne ∈ vEdges T.cells :=
      ((T.vSeg_spec hs).2.2.2.1 _ (List.head_mem hne)).1
    vEdgeBot? T s.botEndpoint = none ∧
    vEdgeTop? T s.botEndpoint = some ⟨s.edges.head hne, hhead⟩ := by
  obtain ⟨hne, _, hnd_v, hmem_e, hv_eq, _, _, _, _, _, hhead_y₀, _⟩ := T.vSeg_spec hs
  refine ⟨by_contra fun hne_opt ↦ ?_, vEdgeTop?_eq_some_iff.mpr ?_⟩
  · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hne_opt
    obtain ⟨hx, hy⟩ := vEdgeBot?_eq_some_iff.mp he
    rw [VSeg.botEndpoint_def] at hx hy
    obtain ⟨s', hs', hes'⟩ := T.exists_vSeg_of_vEdge e.2
    have hv_s' : s.botEndpoint ∈ s'.vertices := by
      have he_x' := ((T.vSeg_spec hs').2.2.2.1 e.1 hes').2
      rw [(T.vSeg_spec hs').2.2.2.2.1, VSeg.botEndpoint_def]
      exact List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨e.1, hes', Prod.ext (he_x'.symm.trans hx) hy⟩)
    have hv_s : s.botEndpoint ∈ s.vertices := by
      rw [hv_eq, VSeg.botEndpoint_def]; exact List.mem_cons_self
    have hs_eq : s' = s := by_contra fun hne_s ↦ Finset.disjoint_left.mp
      (T.vSegs_disjoint_vertices hs' hs hne_s)
      (List.mem_toFinset.mpr hv_s') (List.mem_toFinset.mpr hv_s)
    rw [hs_eq] at hes'
    rw [hv_eq, List.nodup_cons] at hnd_v
    exact hnd_v.1 (List.mem_map.mpr ⟨e.1, hes', Prod.ext rfl hy⟩)
  · simp only [VSeg.botEndpoint_def]
    exact ⟨(hmem_e _ (List.head_mem hne)).2, hhead_y₀ hne⟩

/-- At the top endpoint of any `s ∈ T.vSegs`, no vertical edge departs upward and the arriving
bottom edge is `s.edges.getLast`. -/
theorem vSeg_topEndpoint_incident {T : RegularTMesh} {s : VSeg} (hs : s ∈ T.vSegs) :
    have hne : s.edges ≠ [] := (T.vSeg_spec hs).1
    have hlast : s.edges.getLast hne ∈ vEdges T.cells :=
      ((T.vSeg_spec hs).2.2.2.1 _ (List.getLast_mem hne)).1
    vEdgeTop? T s.topEndpoint = none ∧
    vEdgeBot? T s.topEndpoint = some ⟨s.edges.getLast hne, hlast⟩ := by
  obtain ⟨hne, _, _, hmem_e, hv_eq, _, _, _, _, _, _, hlast_y₁⟩ := T.vSeg_spec hs
  refine ⟨by_contra fun hne_opt ↦ ?_, vEdgeBot?_eq_some_iff.mpr ?_⟩
  · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hne_opt
    obtain ⟨hx, hy⟩ := vEdgeTop?_eq_some_iff.mp he
    rw [VSeg.topEndpoint_def] at hx hy
    obtain ⟨s', hs', hes'⟩ := T.exists_vSeg_of_vEdge e.2
    have hv_s' : s.topEndpoint ∈ s'.vertices := by
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hes'; have hspec' := T.vSeg_spec hs'
      have he_x' := (hspec'.2.2.2.1 e.1 hes').2; rw [hspec'.2.2.2.2.1, VSeg.topEndpoint_def]
      cases k with
      | zero =>
        have hh := hspec'.2.2.2.2.2.2.2.2.2.2.1 hspec'.1; rw [List.head_eq_getElem_zero, hget] at hh
        rw [show (s.x, s.y₁) = (s'.x, s'.y₀) from Prod.ext (hx.symm.trans he_x') (hy.symm.trans hh)]
        exact List.mem_cons_self
      | succ k =>
        have hstep := hspec'.2.2.2.2.2.2.2.2.2.1 k hk; rw [hget] at hstep
        exact List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨s'.edges[k]'(Nat.lt_of_succ_lt hk), List.getElem_mem _,
            Prod.ext (he_x'.symm.trans hx) (hstep.trans hy)⟩)
    have hv_s : s.topEndpoint ∈ s.vertices := by
      rw [hv_eq, VSeg.topEndpoint_def]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨s.edges.getLast hne, List.getLast_mem hne, Prod.ext rfl (hlast_y₁ hne)⟩)
    have hs_eq : s' = s := by_contra fun hne_s ↦ Finset.disjoint_left.mp
      (T.vSegs_disjoint_vertices hs' hs hne_s)
      (List.mem_toFinset.mpr hv_s') (List.mem_toFinset.mpr hv_s)
    rw [hs_eq] at hes'
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hes'
    have hl := hlast_y₁ hne; rw [List.getLast_eq_getElem] at hl
    have hm := vSeg_y₁_mono hs hk
      (Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one) (by omega)
    rw [← hget] at hy; linarith [(s.edges[k]'hk).hy]
  · simp only [VSeg.topEndpoint_def]
    exact ⟨(hmem_e _ (List.getLast_mem hne)).2, hlast_y₁ hne⟩

private theorem chain_take_sum_sub {α W : Type*} [AddCommGroup W]
    (vs : List α) (n : ℕ) (hlen : vs.length = n + 1) (f g : α → W) (val : (k : ℕ) → k < n → W)
    (h0 : ∀ hn : 0 < n, f (vs[0]'(by omega)) - g (vs[0]'(by omega)) = val 0 hn)
    (hstep : ∀ k (hk : k + 1 < n),
      f (vs[k + 1]'(by omega)) - g (vs[k + 1]'(by omega)) =
        val (k + 1) hk - val k (Nat.lt_of_succ_lt hk)) :
    ∀ k (hk : k < n), ((vs.take (k + 1)).map fun v ↦ f v - g v).sum = val k hk := by
  intro k hk
  induction k with
  | zero =>
    have htake : vs.take 1 = [vs[0]'(by omega)] := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, List.take_add_one, List.take_zero, List.nil_append,
        List.getElem?_eq_getElem (by omega), Option.toList_some]
    rw [htake, List.map_singleton, List.sum_singleton]; exact h0 hk
  | succ k ih =>
    have htake : vs.take (k + 2) = vs.take (k + 1) ++ [vs[k + 1]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    rw [htake, List.map_append, List.sum_append, ih (Nat.lt_of_succ_lt hk),
      List.map_singleton, List.sum_singleton, hstep k hk]
    abel

/-- Prefix telescoping along a maximal horizontal segment `s ∈ T.hSegs`: summing
`hValRight ωH v - hValLeft ωH v` over the first `k + 1` vertices recovers `ωH (s.edges[k])`. -/
theorem hSeg_take_sum_hVal_sub {T : RegularTMesh} {W : Type*} [AddCommGroup W]
    {s : HSeg} (hs : s ∈ T.hSegs) (ωH : {e // e ∈ hEdges T.cells} → W)
    (k : ℕ) (hk : k < s.edges.length) :
    ((s.vertices.take (k + 1)).map fun v ↦ hValRight T ωH v - hValLeft T ωH v).sum =
      ωH ⟨s.edges[k]'hk, ((T.hSeg_spec hs).2.2.2.1 _ (List.getElem_mem hk)).1⟩ := by
  have hv_eq := (T.hSeg_spec hs).2.2.2.2.1
  have hlen : s.vertices.length = s.edges.length + 1 := by rw [hv_eq]; simp
  refine chain_take_sum_sub s.vertices s.edges.length hlen (hValRight T ωH) (hValLeft T ωH)
    (fun j hj ↦ ωH ⟨s.edges[j]'hj, ((T.hSeg_spec hs).2.2.2.1 _ (List.getElem_mem hj)).1⟩)
    (fun _ ↦ ?_) (fun j hj ↦ ?_) k hk
  · obtain ⟨hL, hR⟩ := hSeg_leftEndpoint_incident hs
    have hv0 : s.vertices[0]'(by omega) = s.leftEndpoint := by simp [hv_eq, HSeg.leftEndpoint_def]
    rw [hv0, hValRight_of_some hR, hValLeft_of_none hL, sub_zero]
    congr 1; exact Subtype.ext (List.head_eq_getElem_zero (T.hSeg_spec hs).1)
  · obtain ⟨_, _, _, hL, hR⟩ := hSeg_internal_incident hs j hj
    have hvj : s.vertices[j + 1]'(by omega) = ((s.edges[j]'(Nat.lt_of_succ_lt hj)).x₁, s.y) := by
      simp [hv_eq]
    rw [hvj, hValRight_of_some hR, hValLeft_of_some hL]

/-- Full telescoping along any maximal horizontal segment `s ∈ T.hSegs`: the sum of
`hValRight ωH v - hValLeft ωH v` over all `v ∈ s.vertices` vanishes. -/
theorem hSeg_sum_hVal_sub {T : RegularTMesh} {W : Type*} [AddCommGroup W]
    {s : HSeg} (hs : s ∈ T.hSegs) (ωH : {e // e ∈ hEdges T.cells} → W) :
    (s.vertices.map fun v ↦ hValRight T ωH v - hValLeft T ωH v).sum = 0 := by
  have hne := (T.hSeg_spec hs).1; have hv_eq := (T.hSeg_spec hs).2.2.2.2.1
  have hlen : s.vertices.length = s.edges.length + 1 := by rw [hv_eq]; simp
  have hpos : 0 < s.edges.length := List.length_pos_of_ne_nil hne
  have hsplit : s.vertices =
      s.vertices.take s.edges.length ++ [s.vertices[s.edges.length]'(by omega)] := by
    conv_lhs => rw [← List.take_length (l := s.vertices), hlen, List.take_add_one]
    rw [List.getElem?_eq_getElem (by omega), Option.toList_some]
  rw [hsplit, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hpref := hSeg_take_sum_hVal_sub hs ωH (s.edges.length - 1) (Nat.sub_lt hpos zero_lt_one)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s.edges.length)] at hpref; rw [hpref]
  have hv_last : s.vertices[s.edges.length]'(by omega) = s.rightEndpoint := by
    have hl := (T.hSeg_spec hs).2.2.2.2.2.2.2.2.2.2.2 hne; rw [List.getLast_eq_getElem] at hl
    have hidx : s.vertices[s.edges.length]'(by omega) =
        ((s.edges[s.edges.length - 1]'(Nat.sub_lt hpos zero_lt_one)).x₁, s.y) := by
      have hlen1 : s.edges.length - 1 + 1 = s.edges.length := by omega
      have hget : ((s.x₀, s.y) :: s.edges.map fun e ↦ (e.x₁, s.y))[s.edges.length - 1 + 1]'(by
          simp; omega) = ((s.edges[s.edges.length - 1]'(Nat.sub_lt hpos zero_lt_one)).x₁, s.y) := by
        simp
      simpa [hv_eq, hlen1] using hget
    rw [hidx, hl, HSeg.rightEndpoint_def]
  obtain ⟨hR, hL⟩ := hSeg_rightEndpoint_incident hs
  rw [hv_last, hValRight_of_none hR, hValLeft_of_some hL, zero_sub]
  have hmem_last : s.edges[s.edges.length - 1]'(Nat.sub_lt hpos zero_lt_one) ∈ hEdges T.cells :=
    ((T.hSeg_spec hs).2.2.2.1 _ (List.getElem_mem _)).1
  rw [show (⟨s.edges.getLast hne, ((T.hSeg_spec hs).2.2.2.1 _ (List.getLast_mem hne)).1⟩ :
        {e // e ∈ hEdges T.cells}) =
        ⟨s.edges[s.edges.length - 1]'(Nat.sub_lt hpos zero_lt_one), hmem_last⟩ from
      Subtype.ext (List.getLast_eq_getElem hne), add_neg_cancel]

/-- Prefix telescoping along a maximal vertical segment `s ∈ T.vSegs`: summing
`vValTop ωV v - vValBot ωV v` over the first `k + 1` vertices recovers `ωV (s.edges[k])`. -/
theorem vSeg_take_sum_vVal_sub {T : RegularTMesh} {W : Type*} [AddCommGroup W]
    {s : VSeg} (hs : s ∈ T.vSegs) (ωV : {e // e ∈ vEdges T.cells} → W)
    (k : ℕ) (hk : k < s.edges.length) :
    ((s.vertices.take (k + 1)).map fun v ↦ vValTop T ωV v - vValBot T ωV v).sum =
      ωV ⟨s.edges[k]'hk, ((T.vSeg_spec hs).2.2.2.1 _ (List.getElem_mem hk)).1⟩ := by
  have hv_eq := (T.vSeg_spec hs).2.2.2.2.1
  have hlen : s.vertices.length = s.edges.length + 1 := by rw [hv_eq]; simp
  refine chain_take_sum_sub s.vertices s.edges.length hlen (vValTop T ωV) (vValBot T ωV)
    (fun j hj ↦ ωV ⟨s.edges[j]'hj, ((T.vSeg_spec hs).2.2.2.1 _ (List.getElem_mem hj)).1⟩)
    (fun _ ↦ ?_) (fun j hj ↦ ?_) k hk
  · obtain ⟨hB, hT⟩ := vSeg_botEndpoint_incident hs
    have hv0 : s.vertices[0]'(by omega) = s.botEndpoint := by simp [hv_eq, VSeg.botEndpoint_def]
    rw [hv0, vValTop_of_some hT, vValBot_of_none hB, sub_zero]
    congr 1; exact Subtype.ext (List.head_eq_getElem_zero (T.vSeg_spec hs).1)
  · obtain ⟨_, _, _, hB, hT⟩ := vSeg_internal_incident hs j hj
    have hvj : s.vertices[j + 1]'(by omega) = (s.x, (s.edges[j]'(Nat.lt_of_succ_lt hj)).y₁) := by
      simp [hv_eq]
    rw [hvj, vValTop_of_some hT, vValBot_of_some hB]

/-- Full telescoping along any maximal vertical segment `s ∈ T.vSegs`: the sum of
`vValTop ωV v - vValBot ωV v` over all `v ∈ s.vertices` vanishes. -/
theorem vSeg_sum_vVal_sub {T : RegularTMesh} {W : Type*} [AddCommGroup W]
    {s : VSeg} (hs : s ∈ T.vSegs) (ωV : {e // e ∈ vEdges T.cells} → W) :
    (s.vertices.map fun v ↦ vValTop T ωV v - vValBot T ωV v).sum = 0 := by
  have hne := (T.vSeg_spec hs).1; have hv_eq := (T.vSeg_spec hs).2.2.2.2.1
  have hlen : s.vertices.length = s.edges.length + 1 := by rw [hv_eq]; simp
  have hpos : 0 < s.edges.length := List.length_pos_of_ne_nil hne
  have hsplit : s.vertices =
      s.vertices.take s.edges.length ++ [s.vertices[s.edges.length]'(by omega)] := by
    conv_lhs => rw [← List.take_length (l := s.vertices), hlen, List.take_add_one]
    rw [List.getElem?_eq_getElem (by omega), Option.toList_some]
  rw [hsplit, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hpref := vSeg_take_sum_vVal_sub hs ωV (s.edges.length - 1) (Nat.sub_lt hpos zero_lt_one)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s.edges.length)] at hpref; rw [hpref]
  have hv_last : s.vertices[s.edges.length]'(by omega) = s.topEndpoint := by
    have hl := (T.vSeg_spec hs).2.2.2.2.2.2.2.2.2.2.2 hne; rw [List.getLast_eq_getElem] at hl
    have hidx : s.vertices[s.edges.length]'(by omega) =
        (s.x, (s.edges[s.edges.length - 1]'(Nat.sub_lt hpos zero_lt_one)).y₁) := by
      have hlen1 : s.edges.length - 1 + 1 = s.edges.length := by omega
      have hget : ((s.x, s.y₀) :: s.edges.map fun e ↦ (s.x, e.y₁))[s.edges.length - 1 + 1]'(by
          simp; omega) = (s.x, (s.edges[s.edges.length - 1]'(Nat.sub_lt hpos zero_lt_one)).y₁) := by
        simp
      simpa [hv_eq, hlen1] using hget
    rw [hidx, hl, VSeg.topEndpoint_def]
  obtain ⟨hT, hB⟩ := vSeg_topEndpoint_incident hs
  rw [hv_last, vValTop_of_none hT, vValBot_of_some hB, zero_sub]
  have hmem_last : s.edges[s.edges.length - 1]'(Nat.sub_lt hpos zero_lt_one) ∈ vEdges T.cells :=
    ((T.vSeg_spec hs).2.2.2.1 _ (List.getElem_mem _)).1
  rw [show (⟨s.edges.getLast hne, ((T.vSeg_spec hs).2.2.2.1 _ (List.getLast_mem hne)).1⟩ :
        {e // e ∈ vEdges T.cells}) =
        ⟨s.edges[s.edges.length - 1]'(Nat.sub_lt hpos zero_lt_one), hmem_last⟩ from
      Subtype.ext (List.getLast_eq_getElem hne), add_neg_cancel]

end Papers.arxiv_1210_5312

end

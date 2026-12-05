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

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar T-Meshes, Maximal Interior Segments (l-Edges), and Grid Identities

Formalizes Section 2.1 (`\label{sec:tmesh}`) and Table 1 of Xin Li (`arXiv:1210.5312`) under
standard Lean axioms: rectangular cells `RectCell`, interior edges `HEdge`/`VEdge`, dual
connectivity `DualConnected`, regular planar T-meshes without holes `RegularTMesh`,
interior/boundary vertex classification (`interiorVertices`, `boundaryVertices`, `cellNE`..`cellSE`,
free and mono-vertices), maximal interior segments (`HSeg`, `VSeg`, i.e., l-edges), and the Table 1
grid identities `E^h + T^h = V + C^h` and `E^v + T^v = V + C^v`.
-/

public section
noncomputable section
open Set TopologicalSpace
namespace Papers.arxiv_1210_5312
/-- Classical decidability of propositions inside `TMesh`. -/
local instance (priority := low) instPropDecidable (p : Prop) : Decidable p := Classical.dec p

/-! ## Rectangular Cells -/

/-- Axis-aligned closed/open rectangular cell `[x₀, x₁] × [y₀, y₁]` with `x₀ < x₁` and `y₀ < y₁`. -/
@[ext] structure RectCell where
  /-- Left x-coordinate of the cell. -/
  x₀ : ℝ
  /-- Right x-coordinate of the cell. -/
  x₁ : ℝ
  /-- Bottom y-coordinate of the cell. -/
  y₀ : ℝ
  /-- Top y-coordinate of the cell. -/
  y₁ : ℝ
  hx : x₀ < x₁
  hy : y₀ < y₁
/-- Classical decidable equality on `RectCell`. -/
local instance instDecidableEqRectCell : DecidableEq RectCell := Classical.typeDecidableEq _

/-- Open interior `(x₀, x₁) × (y₀, y₁)` of a rectangular cell in `EuclideanSpace ℝ (Fin 2)`. -/
def RectCell.openRect (c : RectCell) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  FiniteElement.openBox ![c.x₀, c.y₀] ![c.x₁, c.y₁]
/-- Closed rectangle `[x₀, x₁] × [y₀, y₁]` of a cell in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def RectCell.closedRect (c : RectCell) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | c.x₀ ≤ p 0 ∧ p 0 ≤ c.x₁ ∧ c.y₀ ≤ p 1 ∧ p 1 ≤ c.y₁}
/-- The four corner vertices of a rectangular cell. -/
def RectCell.corners (c : RectCell) : Finset (ℝ × ℝ) :=
  {(c.x₀, c.y₀), (c.x₁, c.y₀), (c.x₀, c.y₁), (c.x₁, c.y₁)}

@[simp, grind =] theorem RectCell.mem_openRect_iff {c : RectCell} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ c.openRect ↔ c.x₀ < p 0 ∧ p 0 < c.x₁ ∧ c.y₀ < p 1 ∧ p 1 < c.y₁ := by
  rw [RectCell.openRect, FiniteElement.mem_openBox_iff, Fin.forall_fin_two]; simp [and_assoc]
@[simp, grind =] theorem RectCell.mem_closedRect_iff {c : RectCell} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ c.closedRect ↔ c.x₀ ≤ p 0 ∧ p 0 ≤ c.x₁ ∧ c.y₀ ≤ p 1 ∧ p 1 ≤ c.y₁ := Iff.rfl
theorem RectCell.openRect_subset_closedRect (c : RectCell) :
    (c.openRect : Set (EuclideanSpace ℝ (Fin 2))) ⊆ c.closedRect := fun _ hp ↦ by
  have h := RectCell.mem_openRect_iff.mp hp; exact ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
@[simp, grind =] theorem RectCell.mem_corners_iff {c : RectCell} {v : ℝ × ℝ} :
    v ∈ c.corners ↔ (v.1 = c.x₀ ∨ v.1 = c.x₁) ∧ (v.2 = c.y₀ ∨ v.2 = c.y₁) := by
  simp only [RectCell.corners, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; grind

/-- Reflection `(x, y) ↦ (y, x)` of a rectangular cell across the main diagonal. -/
@[expose] def RectCell.transpose (c : RectCell) : RectCell where
  x₀ := c.y₀; x₁ := c.y₁; y₀ := c.x₀; y₁ := c.x₁; hx := c.hy; hy := c.hx
@[simp, grind =] theorem RectCell.transpose_transpose (c : RectCell) :
    c.transpose.transpose = c := rfl
theorem RectCell.transpose_injective : Function.Injective RectCell.transpose :=
  fun _ _ h ↦ by simpa using congrArg RectCell.transpose h

private def swapPt (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p 1, p 0]
private theorem swapPt_swapPt (p : EuclideanSpace ℝ (Fin 2)) : swapPt (swapPt p) = p := by
  ext i; fin_cases i <;> rfl
private theorem mem_transpose_rects_iff {c : RectCell} {p : EuclideanSpace ℝ (Fin 2)} :
    (swapPt p ∈ c.transpose.openRect ↔ p ∈ c.openRect) ∧
    (swapPt p ∈ c.transpose.closedRect ↔ p ∈ c.closedRect) := by
  simp only [RectCell.mem_openRect_iff, RectCell.mem_closedRect_iff, RectCell.transpose, swapPt,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; tauto
private theorem swap_mem_transpose_corners_iff {c : RectCell} {v : ℝ × ℝ} :
    v.swap ∈ c.transpose.corners ↔ v ∈ c.corners := by
  simp only [RectCell.mem_corners_iff, RectCell.transpose, Prod.fst_swap, Prod.snd_swap]; tauto
private theorem mem_image_transpose_iff {cells : Finset RectCell} {c : RectCell} :
    c ∈ cells.image RectCell.transpose ↔ c.transpose ∈ cells :=
  ⟨fun h ↦ by rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; simpa,
   fun h ↦ Finset.mem_image.mpr ⟨c.transpose, h, c.transpose_transpose⟩⟩

/-! ## Interior Edges and Dual Adjacency -/

/-- Horizontal interior edge `[x₀, x₁] × {y}` shared by `botCell` below and `topCell` above. -/
@[ext] structure HEdge where
  /-- Common y-coordinate of the horizontal interior edge. -/
  y : ℝ
  /-- Left x-endpoint of the horizontal interior edge. -/
  x₀ : ℝ
  /-- Right x-endpoint of the horizontal interior edge. -/
  x₁ : ℝ
  hx : x₀ < x₁
  /-- Cell immediately below the horizontal interior edge. -/
  botCell : RectCell
  /-- Cell immediately above the horizontal interior edge. -/
  topCell : RectCell
  botCell_y₁ : botCell.y₁ = y
  topCell_y₀ : topCell.y₀ = y
  x₀_eq : x₀ = max botCell.x₀ topCell.x₀
  x₁_eq : x₁ = min botCell.x₁ topCell.x₁
/-- Vertical interior edge `{x} × [y₀, y₁]` shared by `leftCell` and `rightCell`. -/
@[ext] structure VEdge where
  /-- Common x-coordinate of the vertical interior edge. -/
  x : ℝ
  /-- Bottom y-endpoint of the vertical interior edge. -/
  y₀ : ℝ
  /-- Top y-endpoint of the vertical interior edge. -/
  y₁ : ℝ
  hy : y₀ < y₁
  /-- Cell immediately to the left of the vertical interior edge. -/
  leftCell : RectCell
  /-- Cell immediately to the right of the vertical interior edge. -/
  rightCell : RectCell
  leftCell_x₁ : leftCell.x₁ = x
  rightCell_x₀ : rightCell.x₀ = x
  y₀_eq : y₀ = max leftCell.y₀ rightCell.y₀
  y₁_eq : y₁ = min leftCell.y₁ rightCell.y₁
/-- Classical decidable equality on `HEdge`. -/
local instance instDecidableEqHEdge : DecidableEq HEdge := Classical.typeDecidableEq _
/-- Classical decidable equality on `VEdge`. -/
local instance instDecidableEqVEdge : DecidableEq VEdge := Classical.typeDecidableEq _

theorem HEdge.ext_cells {e₁ e₂ : HEdge} (hb : e₁.botCell = e₂.botCell)
    (ht : e₁.topCell = e₂.topCell) : e₁ = e₂ := by
  cases e₁; cases e₂; simp only [HEdge.mk.injEq] at *; grind
theorem VEdge.ext_cells {e₁ e₂ : VEdge} (hl : e₁.leftCell = e₂.leftCell)
    (hr : e₁.rightCell = e₂.rightCell) : e₁ = e₂ := by
  cases e₁; cases e₂; simp only [VEdge.mk.injEq] at *; grind

private def mkHEdge? (p : RectCell × RectCell) : Option HEdge :=
  if h : p.1.y₁ = p.2.y₀ ∧ max p.1.x₀ p.2.x₀ < min p.1.x₁ p.2.x₁ then
    some ⟨p.1.y₁, _, _, h.2, p.1, p.2, rfl, h.1.symm, rfl, rfl⟩ else none
private def mkVEdge? (p : RectCell × RectCell) : Option VEdge :=
  if h : p.1.x₁ = p.2.x₀ ∧ max p.1.y₀ p.2.y₀ < min p.1.y₁ p.2.y₁ then
    some ⟨p.1.x₁, _, _, h.2, p.1, p.2, rfl, h.1.symm, rfl, rfl⟩ else none

/-- Canonical finite set of horizontal interior edges separating pairs of cells in `cells`. -/
def hEdges (cells : Finset RectCell) : Finset HEdge :=
  (cells ×ˢ cells).filterMap mkHEdge? (by
    rintro ⟨_, _⟩ ⟨_, _⟩ _ h₁ h₂; simp only [mkHEdge?, Option.mem_def] at h₁ h₂
    split_ifs at h₁; split_ifs at h₂; simp only [Option.some.injEq] at h₁ h₂; grind)
/-- Canonical finite set of vertical interior edges separating pairs of cells in `cells`. -/
def vEdges (cells : Finset RectCell) : Finset VEdge :=
  (cells ×ˢ cells).filterMap mkVEdge? (by
    rintro ⟨_, _⟩ ⟨_, _⟩ _ h₁ h₂; simp only [mkVEdge?, Option.mem_def] at h₁ h₂
    split_ifs at h₁; split_ifs at h₂; simp only [Option.some.injEq] at h₁ h₂; grind)

@[simp, grind =] theorem mem_hEdges_iff {cells : Finset RectCell} {e : HEdge} :
    e ∈ hEdges cells ↔ e.botCell ∈ cells ∧ e.topCell ∈ cells := by
  simp only [hEdges, Finset.mem_filterMap, Finset.mem_product, mkHEdge?]
  refine ⟨fun ⟨_, ⟨_, _⟩, he⟩ ↦ by split_ifs at he; simp only [Option.some.injEq] at he; grind,
    fun ⟨hb, ht⟩ ↦ ⟨(e.botCell, e.topCell), ⟨hb, ht⟩, ?_⟩⟩
  rw [dite_eq_left_of_eq_true (eq_true ⟨e.botCell_y₁.trans e.topCell_y₀.symm,
    e.x₀_eq ▸ e.x₁_eq ▸ e.hx⟩), Option.some.injEq]; exact HEdge.ext_cells rfl rfl
@[simp, grind =] theorem mem_vEdges_iff {cells : Finset RectCell} {e : VEdge} :
    e ∈ vEdges cells ↔ e.leftCell ∈ cells ∧ e.rightCell ∈ cells := by
  simp only [vEdges, Finset.mem_filterMap, Finset.mem_product, mkVEdge?]
  refine ⟨fun ⟨_, ⟨_, _⟩, he⟩ ↦ by split_ifs at he; simp only [Option.some.injEq] at he; grind,
    fun ⟨hl, hr⟩ ↦ ⟨(e.leftCell, e.rightCell), ⟨hl, hr⟩, ?_⟩⟩
  rw [dite_eq_left_of_eq_true (eq_true ⟨e.leftCell_x₁.trans e.rightCell_x₀.symm,
    e.y₀_eq ▸ e.y₁_eq ▸ e.hy⟩), Option.some.injEq]; exact VEdge.ext_cells rfl rfl

/-- Dual adjacency of two cells across a shared horizontal or vertical interior edge. -/
@[expose] def DualAdj (cells : Finset RectCell) (c₁ c₂ : RectCell) : Prop :=
  (∃ e ∈ hEdges cells, (e.botCell = c₁ ∧ e.topCell = c₂) ∨ (e.botCell = c₂ ∧ e.topCell = c₁)) ∨
  (∃ e ∈ vEdges cells, (e.leftCell = c₁ ∧ e.rightCell = c₂) ∨ (e.leftCell = c₂ ∧ e.rightCell = c₁))
/-- Dual graph connectivity of `cells` across interior edges. -/
@[expose] def DualConnected (cells : Finset RectCell) : Prop :=
  ∀ c₁ ∈ cells, ∀ c₂ ∈ cells, Relation.ReflTransGen (DualAdj cells) c₁ c₂

private def HEdge.toVEdge (e : HEdge) : VEdge :=
  ⟨e.y, e.x₀, e.x₁, e.hx, e.botCell.transpose, e.topCell.transpose,
   e.botCell_y₁, e.topCell_y₀, e.x₀_eq, e.x₁_eq⟩
private def VEdge.toHEdge (e : VEdge) : HEdge :=
  ⟨e.x, e.y₀, e.y₁, e.hy, e.leftCell.transpose, e.rightCell.transpose,
   e.leftCell_x₁, e.rightCell_x₀, e.y₀_eq, e.y₁_eq⟩
private theorem card_hEdges_transpose (cells : Finset RectCell) :
    (hEdges (cells.image RectCell.transpose)).card = (vEdges cells).card :=
  Finset.card_bij (fun e _ ↦ e.toVEdge)
    (fun _ he ↦ by
      simp only [mem_hEdges_iff, mem_image_transpose_iff, mem_vEdges_iff] at he ⊢; tauto)
    (fun _ _ _ _ h ↦ HEdge.ext_cells (RectCell.transpose_injective (congrArg VEdge.leftCell h))
      (RectCell.transpose_injective (congrArg VEdge.rightCell h)))
    (fun e he ↦ ⟨e.toHEdge, mem_hEdges_iff.mpr ⟨mem_image_transpose_iff.mpr
      (by simpa [VEdge.toHEdge] using (mem_vEdges_iff.mp he).1), mem_image_transpose_iff.mpr
      (by simpa [VEdge.toHEdge] using (mem_vEdges_iff.mp he).2)⟩, VEdge.ext_cells rfl rfl⟩)
private theorem card_vEdges_transpose (cells : Finset RectCell) :
    (vEdges (cells.image RectCell.transpose)).card = (hEdges cells).card := by
  have h := card_hEdges_transpose (cells.image RectCell.transpose)
  have himg : (cells.image RectCell.transpose).image RectCell.transpose = cells := by ext c; simp
  rwa [himg, eq_comm] at h

/-! ## Quadrant Predicates, Interior Vertices, and Regular T-Meshes -/

/-- Cell `c` covers the northeast quadrant around `v`. -/
@[expose] def coversNE (c : RectCell) (v : ℝ × ℝ) : Prop :=
  c.x₀ ≤ v.1 ∧ v.1 < c.x₁ ∧ c.y₀ ≤ v.2 ∧ v.2 < c.y₁
/-- Cell `c` covers the northwest quadrant around `v`. -/
@[expose] def coversNW (c : RectCell) (v : ℝ × ℝ) : Prop :=
  c.x₀ < v.1 ∧ v.1 ≤ c.x₁ ∧ c.y₀ ≤ v.2 ∧ v.2 < c.y₁
/-- Cell `c` covers the southwest quadrant around `v`. -/
@[expose] def coversSW (c : RectCell) (v : ℝ × ℝ) : Prop :=
  c.x₀ < v.1 ∧ v.1 ≤ c.x₁ ∧ c.y₀ < v.2 ∧ v.2 ≤ c.y₁
/-- Cell `c` covers the southeast quadrant around `v`. -/
@[expose] def coversSE (c : RectCell) (v : ℝ × ℝ) : Prop :=
  c.x₀ ≤ v.1 ∧ v.1 < c.x₁ ∧ c.y₀ < v.2 ∧ v.2 ≤ c.y₁
/-- Some cell in `cells` covers the northeast quadrant around `v`. -/
@[expose] def hasNE (cells : Finset RectCell) (v : ℝ × ℝ) : Prop := ∃ c ∈ cells, coversNE c v
/-- Some cell in `cells` covers the northwest quadrant around `v`. -/
@[expose] def hasNW (cells : Finset RectCell) (v : ℝ × ℝ) : Prop := ∃ c ∈ cells, coversNW c v
/-- Some cell in `cells` covers the southwest quadrant around `v`. -/
@[expose] def hasSW (cells : Finset RectCell) (v : ℝ × ℝ) : Prop := ∃ c ∈ cells, coversSW c v
/-- Some cell in `cells` covers the southeast quadrant around `v`. -/
@[expose] def hasSE (cells : Finset RectCell) (v : ℝ × ℝ) : Prop := ∃ c ∈ cells, coversSE c v
/-- Vertices of `cells` surrounded in all four quadrants. -/
def interiorVertices (cells : Finset RectCell) : Finset (ℝ × ℝ) :=
  (cells.biUnion RectCell.corners).filter fun v ↦
    hasNE cells v ∧ hasNW cells v ∧ hasSW cells v ∧ hasSE cells v

/-- A regular planar T-mesh without holes (Section 2.1, `\label{sec:tmesh}`). -/
structure RegularTMesh where
  /-- Finite set of rectangular faces of the T-mesh. -/
  cells : Finset RectCell
  nonempty : cells.Nonempty
  disjoint_open : ∀ c₁ ∈ cells, ∀ c₂ ∈ cells, c₁ ≠ c₂ →
    Disjoint (c₁.openRect : Set (EuclideanSpace ℝ (Fin 2)))
      (c₂.openRect : Set (EuclideanSpace ℝ (Fin 2)))
  no_edge_pierce : ∀ c₁ ∈ cells, ∀ c₂ ∈ cells, c₁ ≠ c₂ →
    Disjoint (c₁.openRect : Set (EuclideanSpace ℝ (Fin 2))) c₂.closedRect
  regular_vertices : ∀ v ∈ cells.biUnion RectCell.corners,
    ¬(hasNE cells v ∧ hasSW cells v ∧ ¬hasNW cells v ∧ ¬hasSE cells v) ∧
    ¬(hasNW cells v ∧ hasSE cells v ∧ ¬hasNE cells v ∧ ¬hasSW cells v)
  dual_connected : DualConnected cells
  no_holes :
    cells.card + (interiorVertices cells).card = (hEdges cells).card + (vEdges cells).card + 1

private theorem covers_transpose_iff {c : RectCell} {v : ℝ × ℝ} :
    (coversNE c.transpose v.swap ↔ coversNE c v) ∧ (coversNW c.transpose v.swap ↔ coversSE c v) ∧
    (coversSW c.transpose v.swap ↔ coversSW c v) ∧
    (coversSE c.transpose v.swap ↔ coversNW c v) := by
  simp only [coversNE, coversNW, coversSW, coversSE, RectCell.transpose, Prod.fst_swap,
    Prod.snd_swap]; tauto
private theorem has_transpose_iff {cells : Finset RectCell} {w : ℝ × ℝ} :
    (hasNE (cells.image RectCell.transpose) w ↔ hasNE cells w.swap) ∧
    (hasNW (cells.image RectCell.transpose) w ↔ hasSE cells w.swap) ∧
    (hasSW (cells.image RectCell.transpose) w ↔ hasSW cells w.swap) ∧
    (hasSE (cells.image RectCell.transpose) w ↔ hasNW cells w.swap) := by
  have aux {p q : RectCell → ℝ × ℝ → Prop} (h : ∀ c v, p c.transpose v.swap ↔ q c v) :
      (∃ c ∈ cells.image RectCell.transpose, p c w) ↔ ∃ c ∈ cells, q c w.swap := by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨c, hc, rfl⟩, h'⟩ ↦ ⟨c, hc, (h c w.swap).mp (by simpa using h')⟩,
      fun ⟨c, hc, h'⟩ ↦ ⟨c.transpose, ⟨c, hc, rfl⟩, by simpa using (h c w.swap).mpr h'⟩⟩
  exact ⟨aux fun _ _ ↦ covers_transpose_iff.1, aux fun _ _ ↦ covers_transpose_iff.2.1,
    aux fun _ _ ↦ covers_transpose_iff.2.2.1, aux fun _ _ ↦ covers_transpose_iff.2.2.2⟩
private theorem mem_interiorVertices_transpose {cells : Finset RectCell} {v : ℝ × ℝ} :
    v.swap ∈ interiorVertices (cells.image RectCell.transpose) ↔ v ∈ interiorVertices cells := by
  simp only [interiorVertices, Finset.mem_filter, Finset.mem_biUnion,
    mem_image_transpose_iff, has_transpose_iff, Prod.swap_swap]
  refine ⟨fun ⟨⟨c, hc, hv⟩, h⟩ ↦ ⟨⟨c.transpose, hc, ?_⟩, h.1, h.2.2.2, h.2.2.1, h.2.1⟩,
    fun ⟨⟨c, hc, hv⟩, h⟩ ↦ ⟨⟨c.transpose, by simpa using hc, swap_mem_transpose_corners_iff.mpr hv⟩,
      h.1, h.2.2.2, h.2.2.1, h.2.1⟩⟩
  rw [← swap_mem_transpose_corners_iff]; simpa using hv
private theorem transpose_disjoint_aux {T : RegularTMesh}
    {F : RectCell → Set (EuclideanSpace ℝ (Fin 2))}
    (hF : ∀ {c p}, swapPt p ∈ F c.transpose ↔ p ∈ F c)
    (hdisj : ∀ c₁ ∈ T.cells, ∀ c₂ ∈ T.cells, c₁ ≠ c₂ → Disjoint (c₁.openRect : Set _) (F c₂)) :
    ∀ c₁ ∈ T.cells.image RectCell.transpose, ∀ c₂ ∈ T.cells.image RectCell.transpose,
      c₁ ≠ c₂ → Disjoint (c₁.openRect : Set _) (F c₂) :=
  fun _ hc₁ _ hc₂ hne ↦ Set.disjoint_left.mpr fun p h₁ h₂ ↦
    Set.disjoint_left.mp (hdisj _ (mem_image_transpose_iff.mp hc₁) _
      (mem_image_transpose_iff.mp hc₂) fun h ↦ hne (RectCell.transpose_injective h))
      (mem_transpose_rects_iff.1.mp (by rw [swapPt_swapPt]; exact h₁))
      (hF.mp (by rw [swapPt_swapPt]; exact h₂))
private theorem dualAdj_transpose {cells : Finset RectCell} {a b : RectCell}
    (hadj : DualAdj cells a b) :
    DualAdj (cells.image RectCell.transpose) a.transpose b.transpose := by
  have tr {x y z w : RectCell} (h : x = z ∧ y = w) :
      x.transpose = z.transpose ∧ y.transpose = w.transpose :=
    ⟨congrArg RectCell.transpose h.1, congrArg RectCell.transpose h.2⟩
  rcases hadj with ⟨e, he, h⟩ | ⟨e, he, h⟩
  · exact Or.inr ⟨e.toVEdge, mem_vEdges_iff.mpr ⟨Finset.mem_image_of_mem _ (mem_hEdges_iff.mp he).1,
      Finset.mem_image_of_mem _ (mem_hEdges_iff.mp he).2⟩, h.imp tr tr⟩
  · exact Or.inl ⟨e.toHEdge, mem_hEdges_iff.mpr ⟨Finset.mem_image_of_mem _ (mem_vEdges_iff.mp he).1,
      Finset.mem_image_of_mem _ (mem_vEdges_iff.mp he).2⟩, h.imp tr tr⟩

/-- Transpose of a regular T-mesh across `(x, y) ↦ (y, x)`. -/
def RegularTMesh.transpose (T : RegularTMesh) : RegularTMesh where
  cells := T.cells.image RectCell.transpose; nonempty := T.nonempty.image _
  disjoint_open := transpose_disjoint_aux mem_transpose_rects_iff.1 T.disjoint_open
  no_edge_pierce := transpose_disjoint_aux mem_transpose_rects_iff.2 T.no_edge_pierce
  regular_vertices := fun w hw ↦ by
    rcases Finset.mem_biUnion.mp hw with ⟨c, hc, hvc⟩; rw [mem_image_transpose_iff] at hc
    have hreg := T.regular_vertices w.swap (Finset.mem_biUnion.mpr
      ⟨c.transpose, hc, by rw [← swap_mem_transpose_corners_iff]; simpa using hvc⟩)
    rw [has_transpose_iff.1, has_transpose_iff.2.1, has_transpose_iff.2.2.1,
      has_transpose_iff.2.2.2]
    tauto
  dual_connected := fun c₁ hc₁ c₂ hc₂ ↦ by
    rw [mem_image_transpose_iff] at hc₁ hc₂
    have h := (T.dual_connected _ hc₁ _ hc₂).lift RectCell.transpose fun _ _ ↦ dualAdj_transpose
    dsimp only [Function.onFun] at h; simpa using h
  no_holes := by
    have hint : (interiorVertices (T.cells.image RectCell.transpose)).card =
        (interiorVertices T.cells).card := Finset.card_bij (fun v _ ↦ v.swap)
      (fun _ hv ↦ mem_interiorVertices_transpose.mp (by simpa using hv))
      (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
      (fun v hv ↦ ⟨v.swap, mem_interiorVertices_transpose.mpr hv, Prod.swap_swap v⟩)
    rw [Finset.card_image_of_injective _ RectCell.transpose_injective, hint,
      card_hEdges_transpose, card_vEdges_transpose, add_comm (vEdges T.cells).card]
    exact T.no_holes
@[simp, grind =] theorem RegularTMesh.transpose_transpose (T : RegularTMesh) :
    T.transpose.transpose = T := by
  cases T; simp only [RegularTMesh.transpose, Finset.image_image, Function.comp_def,
    RectCell.transpose_transpose, Finset.image_id']

/-! ## Domain, Vertices, and Unique Quadrant Cells -/

/-- Closed planar domain `⋃ c ∈ T.cells, c.closedRect` occupied by a regular T-mesh. -/
def RegularTMesh.domain (T : RegularTMesh) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ c ∈ T.cells, c.closedRect
/-- Open interior `interior T.domain` of a regular T-mesh domain. -/
def RegularTMesh.openDomain (T : RegularTMesh) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨interior T.domain, isOpen_interior⟩
/-- All corner vertices of cells in `T`. -/
def RegularTMesh.vertices (T : RegularTMesh) : Finset (ℝ × ℝ) := T.cells.biUnion RectCell.corners
/-- Interior vertices of `T` (vertices surrounded in all four quadrants). -/
def RegularTMesh.interiorVertices (T : RegularTMesh) : Finset (ℝ × ℝ) :=
  Papers.arxiv_1210_5312.interiorVertices T.cells
/-- Boundary vertices `T.vertices \ T.interiorVertices` of `T`. -/
def RegularTMesh.boundaryVertices (T : RegularTMesh) : Finset (ℝ × ℝ) :=
  T.vertices \ T.interiorVertices
theorem RegularTMesh.interiorVertices_def (T : RegularTMesh) :
    T.interiorVertices = Papers.arxiv_1210_5312.interiorVertices T.cells := by rfl
theorem RegularTMesh.mem_interiorVertices_iff {T : RegularTMesh} {v : ℝ × ℝ} :
    v ∈ T.interiorVertices ↔
      v ∈ T.vertices ∧ hasNE T.cells v ∧ hasNW T.cells v ∧ hasSW T.cells v ∧ hasSE T.cells v := by
  rw [RegularTMesh.interiorVertices, Papers.arxiv_1210_5312.interiorVertices,
    RegularTMesh.vertices, Finset.mem_filter]
theorem RegularTMesh.interiorVertices_subset (T : RegularTMesh) :
    T.interiorVertices ⊆ T.vertices := fun _ hv ↦ (T.mem_interiorVertices_iff.mp hv).1
theorem RegularTMesh.mem_boundaryVertices_iff {T : RegularTMesh} {v : ℝ × ℝ} :
    v ∈ T.boundaryVertices ↔ v ∈ T.vertices ∧ v ∉ T.interiorVertices := Finset.mem_sdiff

private theorem unique_openBox_mem {T : RegularTMesh} {c₁ c₂ : RectCell}
    (hc₁ : c₁ ∈ T.cells) (hc₂ : c₂ ∈ T.cells) {ax bx ay by_ : ℝ} (hax : ax < bx) (hay : ay < by_)
    (h₁ : c₁.x₀ ≤ ax ∧ bx ≤ c₁.x₁ ∧ c₁.y₀ ≤ ay ∧ by_ ≤ c₁.y₁)
    (h₂ : c₂.x₀ ≤ ax ∧ bx ≤ c₂.x₁ ∧ c₂.y₀ ≤ ay ∧ by_ ≤ c₂.y₁) : c₁ = c₂ := by
  by_contra hne
  have hm (c : RectCell) (hc : c.x₀ ≤ ax ∧ bx ≤ c.x₁ ∧ c.y₀ ≤ ay ∧ by_ ≤ c.y₁) :
      (WithLp.toLp 2 ![(ax + bx) / 2, (ay + by_) / 2] : EuclideanSpace ℝ (Fin 2)) ∈ c.openRect := by
    rw [RectCell.mem_openRect_iff]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact Set.disjoint_left.mp (T.disjoint_open c₁ hc₁ c₂ hc₂ hne) (hm c₁ h₁) (hm c₂ h₂)

theorem RegularTMesh.unique_coversNE {T : RegularTMesh} {v : ℝ × ℝ} {c₁ c₂ : RectCell}
    (hc₁ : c₁ ∈ T.cells) (hc₂ : c₂ ∈ T.cells) (h₁ : coversNE c₁ v) (h₂ : coversNE c₂ v) : c₁ = c₂ :=
  unique_openBox_mem hc₁ hc₂ (lt_min h₁.2.1 h₂.2.1) (lt_min h₁.2.2.2 h₂.2.2.2)
    ⟨h₁.1, min_le_left _ _, h₁.2.2.1, min_le_left _ _⟩
    ⟨h₂.1, min_le_right _ _, h₂.2.2.1, min_le_right _ _⟩
theorem RegularTMesh.unique_coversNW {T : RegularTMesh} {v : ℝ × ℝ} {c₁ c₂ : RectCell}
    (hc₁ : c₁ ∈ T.cells) (hc₂ : c₂ ∈ T.cells) (h₁ : coversNW c₁ v) (h₂ : coversNW c₂ v) : c₁ = c₂ :=
  unique_openBox_mem hc₁ hc₂ (max_lt h₁.1 h₂.1) (lt_min h₁.2.2.2 h₂.2.2.2)
    ⟨le_max_left _ _, h₁.2.1, h₁.2.2.1, min_le_left _ _⟩
    ⟨le_max_right _ _, h₂.2.1, h₂.2.2.1, min_le_right _ _⟩
theorem RegularTMesh.unique_coversSW {T : RegularTMesh} {v : ℝ × ℝ} {c₁ c₂ : RectCell}
    (hc₁ : c₁ ∈ T.cells) (hc₂ : c₂ ∈ T.cells) (h₁ : coversSW c₁ v) (h₂ : coversSW c₂ v) : c₁ = c₂ :=
  unique_openBox_mem hc₁ hc₂ (max_lt h₁.1 h₂.1) (max_lt h₁.2.2.1 h₂.2.2.1)
    ⟨le_max_left _ _, h₁.2.1, le_max_left _ _, h₁.2.2.2⟩
    ⟨le_max_right _ _, h₂.2.1, le_max_right _ _, h₂.2.2.2⟩
theorem RegularTMesh.unique_coversSE {T : RegularTMesh} {v : ℝ × ℝ} {c₁ c₂ : RectCell}
    (hc₁ : c₁ ∈ T.cells) (hc₂ : c₂ ∈ T.cells) (h₁ : coversSE c₁ v) (h₂ : coversSE c₂ v) : c₁ = c₂ :=
  unique_openBox_mem hc₁ hc₂ (lt_min h₁.2.1 h₂.2.1) (max_lt h₁.2.2.1 h₂.2.2.1)
    ⟨h₁.1, min_le_left _ _, le_max_left _ _, h₁.2.2.2⟩
    ⟨h₂.1, min_le_right _ _, le_max_right _ _, h₂.2.2.2⟩

/-- Unique cell covering the northeast quadrant of an interior vertex `v`. -/
def RegularTMesh.cellNE (T : RegularTMesh) (v : ℝ × ℝ) (hv : v ∈ T.interiorVertices) : RectCell :=
  (T.mem_interiorVertices_iff.mp hv).2.1.choose
/-- Unique cell covering the northwest quadrant of an interior vertex `v`. -/
def RegularTMesh.cellNW (T : RegularTMesh) (v : ℝ × ℝ) (hv : v ∈ T.interiorVertices) : RectCell :=
  (T.mem_interiorVertices_iff.mp hv).2.2.1.choose
/-- Unique cell covering the southwest quadrant of an interior vertex `v`. -/
def RegularTMesh.cellSW (T : RegularTMesh) (v : ℝ × ℝ) (hv : v ∈ T.interiorVertices) : RectCell :=
  (T.mem_interiorVertices_iff.mp hv).2.2.2.1.choose
/-- Unique cell covering the southeast quadrant of an interior vertex `v`. -/
def RegularTMesh.cellSE (T : RegularTMesh) (v : ℝ × ℝ) (hv : v ∈ T.interiorVertices) : RectCell :=
  (T.mem_interiorVertices_iff.mp hv).2.2.2.2.choose

theorem RegularTMesh.cellNE_mem (T : RegularTMesh) (v : ℝ × ℝ) (hv : v ∈ T.interiorVertices) :
    T.cellNE v hv ∈ T.cells := (T.mem_interiorVertices_iff.mp hv).2.1.choose_spec.1
theorem RegularTMesh.coversNE_cellNE (T : RegularTMesh) (v : ℝ × ℝ) (hv : v ∈ T.interiorVertices) :
    coversNE (T.cellNE v hv) v := (T.mem_interiorVertices_iff.mp hv).2.1.choose_spec.2
theorem RegularTMesh.eq_cellNE {T : RegularTMesh} {v : ℝ × ℝ} (hv : v ∈ T.interiorVertices)
    {c : RectCell} (hc : c ∈ T.cells) (hcov : coversNE c v) : c = T.cellNE v hv :=
  T.unique_coversNE hc (T.cellNE_mem v hv) hcov (T.coversNE_cellNE v hv)
theorem RegularTMesh.cellNW_mem (T : RegularTMesh) (v : ℝ × ℝ) (hv : v ∈ T.interiorVertices) :
    T.cellNW v hv ∈ T.cells := (T.mem_interiorVertices_iff.mp hv).2.2.1.choose_spec.1
theorem RegularTMesh.coversNW_cellNW (T : RegularTMesh) (v : ℝ × ℝ) (hv : v ∈ T.interiorVertices) :
    coversNW (T.cellNW v hv) v := (T.mem_interiorVertices_iff.mp hv).2.2.1.choose_spec.2
theorem RegularTMesh.eq_cellNW {T : RegularTMesh} {v : ℝ × ℝ} (hv : v ∈ T.interiorVertices)
    {c : RectCell} (hc : c ∈ T.cells) (hcov : coversNW c v) : c = T.cellNW v hv :=
  T.unique_coversNW hc (T.cellNW_mem v hv) hcov (T.coversNW_cellNW v hv)
theorem RegularTMesh.cellSW_mem (T : RegularTMesh) (v : ℝ × ℝ) (hv : v ∈ T.interiorVertices) :
    T.cellSW v hv ∈ T.cells := (T.mem_interiorVertices_iff.mp hv).2.2.2.1.choose_spec.1
theorem RegularTMesh.coversSW_cellSW (T : RegularTMesh) (v : ℝ × ℝ) (hv : v ∈ T.interiorVertices) :
    coversSW (T.cellSW v hv) v := (T.mem_interiorVertices_iff.mp hv).2.2.2.1.choose_spec.2
theorem RegularTMesh.eq_cellSW {T : RegularTMesh} {v : ℝ × ℝ} (hv : v ∈ T.interiorVertices)
    {c : RectCell} (hc : c ∈ T.cells) (hcov : coversSW c v) : c = T.cellSW v hv :=
  T.unique_coversSW hc (T.cellSW_mem v hv) hcov (T.coversSW_cellSW v hv)
theorem RegularTMesh.cellSE_mem (T : RegularTMesh) (v : ℝ × ℝ) (hv : v ∈ T.interiorVertices) :
    T.cellSE v hv ∈ T.cells := (T.mem_interiorVertices_iff.mp hv).2.2.2.2.choose_spec.1
theorem RegularTMesh.coversSE_cellSE (T : RegularTMesh) (v : ℝ × ℝ) (hv : v ∈ T.interiorVertices) :
    coversSE (T.cellSE v hv) v := (T.mem_interiorVertices_iff.mp hv).2.2.2.2.choose_spec.2
theorem RegularTMesh.eq_cellSE {T : RegularTMesh} {v : ℝ × ℝ} (hv : v ∈ T.interiorVertices)
    {c : RectCell} (hc : c ∈ T.cells) (hcov : coversSE c v) : c = T.cellSE v hv :=
  T.unique_coversSE hc (T.cellSE_mem v hv) hcov (T.coversSE_cellSE v hv)

/-- Topological characterization: a vertex of `T` is interior iff `(v.1, v.2) ∈ T.openDomain`. -/
theorem RegularTMesh.mem_interiorVertices_iff_mem_openDomain {T : RegularTMesh} {v : ℝ × ℝ} :
    v ∈ T.interiorVertices ↔
      v ∈ T.vertices ∧ (WithLp.toLp 2 ![v.1, v.2] : EuclideanSpace ℝ (Fin 2)) ∈ T.openDomain := by
  constructor
  · intro hv; refine ⟨T.interiorVertices_subset hv, ?_⟩
    rw [RegularTMesh.openDomain, Opens.mem_mk, mem_interior]
    have hNE := T.coversNE_cellNE v hv; have hNW := T.coversNW_cellNW v hv
    have hSW := T.coversSW_cellSW v hv; have hSE := T.coversSE_cellSE v hv
    let δ := min (min ((T.cellNE v hv).x₁ - v.1) ((T.cellNE v hv).y₁ - v.2))
      (min (min (v.1 - (T.cellNW v hv).x₀) ((T.cellNW v hv).y₁ - v.2))
           (min (min (v.1 - (T.cellSW v hv).x₀) (v.2 - (T.cellSW v hv).y₀))
                (min ((T.cellSE v hv).x₁ - v.1) (v.2 - (T.cellSE v hv).y₀))))
    have hδ : 0 < δ := by
      simp only [δ, lt_min_iff, sub_pos]
      exact ⟨⟨hNE.2.1, hNE.2.2.2⟩, ⟨hNW.1, hNW.2.2.2⟩, ⟨hSW.1, hSW.2.2.1⟩, hSE.2.1, hSE.2.2.1⟩
    have hle : δ ≤ (T.cellNE v hv).x₁ - v.1 ∧ δ ≤ (T.cellNE v hv).y₁ - v.2 ∧
        δ ≤ v.1 - (T.cellNW v hv).x₀ ∧ δ ≤ (T.cellNW v hv).y₁ - v.2 ∧
        δ ≤ v.1 - (T.cellSW v hv).x₀ ∧ δ ≤ v.2 - (T.cellSW v hv).y₀ ∧
        δ ≤ (T.cellSE v hv).x₁ - v.1 ∧ δ ≤ v.2 - (T.cellSE v hv).y₀ := by simp [δ]
    refine ⟨(FiniteElement.openBox ![v.1 - δ, v.2 - δ] ![v.1 + δ, v.2 + δ] : Set _), fun p hp ↦ ?_,
      (FiniteElement.openBox _ _).isOpen, by
        rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff, Fin.forall_fin_two]; simp [hδ]⟩
    rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff, Fin.forall_fin_two] at hp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp
    rw [RegularTMesh.domain, mem_iUnion₂]; by_cases hx : v.1 ≤ p 0 <;> by_cases hy : v.2 ≤ p 1
    · exact ⟨_, T.cellNE_mem v hv,
        ⟨by linarith [hNE.1], by linarith [hle.1], by linarith [hNE.2.2.1], by linarith [hle.2.1]⟩⟩
    · exact ⟨_, T.cellSE_mem v hv,
        ⟨by linarith [hSE.1], by linarith [hle.2.2.2.2.2.1], by linarith [hle.2.2.2.2.2.2],
          by linarith [hSE.2.2.2]⟩⟩
    · exact ⟨_, T.cellNW_mem v hv,
        ⟨by linarith [hle.2.2.1], by linarith [hNW.2.1], by linarith [hNW.2.2.1],
          by linarith [hle.2.2.2.1]⟩⟩
    · exact ⟨_, T.cellSW_mem v hv,
        ⟨by linarith [hle.2.2.2.2.1], by linarith [hSW.2.1], by linarith [hSW.2.2.2],
          by linarith [hSW.2.2.2]⟩⟩
  · rintro ⟨hv, hp⟩; rw [RegularTMesh.openDomain, Opens.mem_mk, mem_interior] at hp
    rcases hp with ⟨U, hUsub, hUopen, hpU⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUopen _ hpU
    let edgesOf (c : RectCell) : Finset ℝ :=
      {|c.x₀ - v.1|, |c.x₁ - v.1|, |c.y₀ - v.2|, |c.y₁ - v.2|}
    let posDists : Finset ℝ := (T.cells.biUnion edgesOf).filter (0 < ·)
    let r : ℝ := if h : posDists.Nonempty then min (δ / 4) (posDists.min' h / 2) else δ / 4
    have hr_pos : 0 < r := by
      dsimp only [r]; split_ifs with h
      · have := (Finset.mem_filter.mp (posDists.min'_mem h)).2; positivity
      · positivity
    have hbd (c : RectCell) (hc : c ∈ T.cells) (a b : ℝ) (hm : |a - b| ∈ edgesOf c)
        (hle : a - b ≤ r) : a ≤ b := by
      by_contra hgt; push Not at hgt
      have hd : |a - b| ∈ posDists := Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨c, hc, hm⟩, abs_pos.mpr (sub_ne_zero.mpr hgt.ne')⟩
      have hrle : r ≤ posDists.min' ⟨_, hd⟩ / 2 := by
        dsimp only [r]; rw [dite_eq_left_of_eq_true (eq_true ⟨_, hd⟩)]; exact min_le_right _ _
      have hab : |a - b| = a - b := abs_of_pos (sub_pos.mpr hgt); linarith [Finset.min'_le _ _ hd]
    have hpt (sx sy : ℝ) (hsx : |sx| = 1) (hsy : |sy| = 1) : ∃ c ∈ T.cells,
        c.x₀ ≤ v.1 + sx * r ∧ v.1 + sx * r ≤ c.x₁ ∧ c.y₀ ≤ v.2 + sy * r ∧ v.2 + sy * r ≤ c.y₁ := by
      have hr4 : 4 * r ≤ δ := by
        dsimp only [r]; split_ifs with h
        · linarith [min_le_left (δ / 4) (posDists.min' h / 2)]
        · linarith
      have hmem :
          (WithLp.toLp 2 ![v.1 + sx * r, v.2 + sy * r] : EuclideanSpace ℝ (Fin 2)) ∈ T.domain := by
        apply hUsub; apply hball; rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Real.dist_eq, add_sub_cancel_left, abs_mul, hsx, hsy, one_mul, abs_of_pos hr_pos]
        calc √(r ^ 2 + r ^ 2) ≤ √(2 * r ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ < δ := by rw [Real.sqrt_lt' hδ]; nlinarith [sq_pos_of_pos hr_pos]
      obtain ⟨c, hc, hm⟩ := mem_iUnion₂.mp hmem; exact ⟨c, hc, by simpa using hm⟩
    rw [T.mem_interiorVertices_iff]; refine ⟨hv, ?_, ?_, ?_, ?_⟩
    · obtain ⟨c, hc, _⟩ := hpt 1 1 (by norm_num) (by norm_num)
      exact ⟨c, hc, hbd c hc c.x₀ v.1 (by simp [edgesOf]) (by linarith), by linarith,
        hbd c hc c.y₀ v.2 (by simp [edgesOf]) (by linarith), by linarith⟩
    · obtain ⟨c, hc, _⟩ := hpt (-1) 1 (by norm_num) (by norm_num)
      exact ⟨c, hc, by linarith, hbd c hc v.1 c.x₁ (by rw [abs_sub_comm]; simp [edgesOf])
        (by linarith), hbd c hc c.y₀ v.2 (by simp [edgesOf]) (by linarith), by linarith⟩
    · obtain ⟨c, hc, _⟩ := hpt (-1) (-1) (by norm_num) (by norm_num)
      exact ⟨c, hc, by linarith, hbd c hc v.1 c.x₁ (by rw [abs_sub_comm]; simp [edgesOf])
        (by linarith), by linarith, hbd c hc v.2 c.y₁ (by rw [abs_sub_comm]; simp [edgesOf])
        (by linarith)⟩
    · obtain ⟨c, hc, _⟩ := hpt 1 (-1) (by norm_num) (by norm_num)
      exact ⟨c, hc, hbd c hc c.x₀ v.1 (by simp [edgesOf]) (by linarith), by linarith,
        by linarith, hbd c hc v.2 c.y₁ (by rw [abs_sub_comm]; simp [edgesOf]) (by linarith)⟩

/-! ## Edge-Vertex Incidence and Local Mesh Geometry -/

private theorem hEdge_ends_mem_vertices {T : RegularTMesh} {e : HEdge} (he : e ∈ hEdges T.cells) :
    (e.x₀, e.y) ∈ T.vertices ∧ (e.x₁, e.y) ∈ T.vertices := by
  rw [mem_hEdges_iff] at he; rw [RegularTMesh.vertices, Finset.mem_biUnion, Finset.mem_biUnion]
  refine ⟨?_, ?_⟩
  · rcases le_total e.botCell.x₀ e.topCell.x₀ with h | h
    · exact ⟨e.topCell, he.2, RectCell.mem_corners_iff.mpr
        ⟨Or.inl (e.x₀_eq.trans (max_eq_right h)), Or.inl e.topCell_y₀.symm⟩⟩
    · exact ⟨e.botCell, he.1, RectCell.mem_corners_iff.mpr
        ⟨Or.inl (e.x₀_eq.trans (max_eq_left h)), Or.inr e.botCell_y₁.symm⟩⟩
  · rcases le_total e.botCell.x₁ e.topCell.x₁ with h | h
    · exact ⟨e.botCell, he.1, RectCell.mem_corners_iff.mpr
        ⟨Or.inr (e.x₁_eq.trans (min_eq_left h)), Or.inr e.botCell_y₁.symm⟩⟩
    · exact ⟨e.topCell, he.2, RectCell.mem_corners_iff.mpr
        ⟨Or.inr (e.x₁_eq.trans (min_eq_right h)), Or.inl e.topCell_y₀.symm⟩⟩
private theorem covers_of_hEdge (e : HEdge) :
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
private theorem hEdge_eq_of_left {T : RegularTMesh} {e₁ e₂ : HEdge}
    (h₁ : e₁ ∈ hEdges T.cells) (h₂ : e₂ ∈ hEdges T.cells) (hy : e₁.y = e₂.y) (hx : e₁.x₀ = e₂.x₀) :
    e₁ = e₂ := by
  rw [mem_hEdges_iff] at h₁ h₂; have hv : (e₂.x₀, e₂.y) = (e₁.x₀, e₁.y) := Prod.ext hx.symm hy.symm
  exact HEdge.ext_cells
    (T.unique_coversSE h₁.1 h₂.1 (covers_of_hEdge e₁).2.1 (hv ▸ (covers_of_hEdge e₂).2.1))
    (T.unique_coversNE h₁.2 h₂.2 (covers_of_hEdge e₁).1 (hv ▸ (covers_of_hEdge e₂).1))
private theorem hEdge_eq_of_right {T : RegularTMesh} {e₁ e₂ : HEdge}
    (h₁ : e₁ ∈ hEdges T.cells) (h₂ : e₂ ∈ hEdges T.cells) (hy : e₁.y = e₂.y) (hx : e₁.x₁ = e₂.x₁) :
    e₁ = e₂ := by
  rw [mem_hEdges_iff] at h₁ h₂; have hv : (e₂.x₁, e₂.y) = (e₁.x₁, e₁.y) := Prod.ext hx.symm hy.symm
  exact HEdge.ext_cells
    (T.unique_coversSW h₁.1 h₂.1 (covers_of_hEdge e₁).2.2.2 (hv ▸ (covers_of_hEdge e₂).2.2.2))
    (T.unique_coversNW h₁.2 h₂.2 (covers_of_hEdge e₁).2.2.1 (hv ▸ (covers_of_hEdge e₂).2.2.1))
private theorem no_vertex_strictly_inside_hEdge {T : RegularTMesh} {e : HEdge}
    (he : e ∈ hEdges T.cells) {v : ℝ × ℝ} (hv : v ∈ T.vertices) (hy : v.2 = e.y) :
    ¬(e.x₀ < v.1 ∧ v.1 < e.x₁) := by
  rintro ⟨hx₀, hx₁⟩; rw [mem_hEdges_iff] at he; rw [RegularTMesh.vertices, Finset.mem_biUnion] at hv
  rcases hv with ⟨c₀, hc₀, hvc₀⟩; rw [RectCell.mem_corners_iff] at hvc₀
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
private theorem le_antisymm_of_not_lt {a b : ℝ} (hle : a ≤ b) (hnot : ¬a < b) : a = b :=
  le_antisymm hle (le_of_not_gt hnot)
private theorem exists_hEdge_right_of_ne {T : RegularTMesh} {v : ℝ × ℝ}
    (hv : v ∈ T.interiorVertices) (hne : T.cellNE v hv ≠ T.cellSE v hv) :
    ∃ e ∈ hEdges T.cells, e.y = v.2 ∧ e.x₀ = v.1 := by
  have hNE := T.coversNE_cellNE v hv; have hSE := T.coversSE_cellSE v hv
  have hySE : (T.cellSE v hv).y₁ = v.2 := (le_antisymm_of_not_lt hSE.2.2.2 fun h ↦
    hne (T.eq_cellNE hv (T.cellSE_mem v hv) ⟨hSE.1, hSE.2.1, hSE.2.2.1.le, h⟩).symm).symm
  have hyNE : (T.cellNE v hv).y₀ = v.2 := le_antisymm_of_not_lt hNE.2.2.1 fun h ↦
    hne (T.eq_cellSE hv (T.cellNE_mem v hv) ⟨hNE.1, hNE.2.1, h, hNE.2.2.2.le⟩)
  have hx0 := max_le hSE.1 hNE.1; have hx1 := lt_min hSE.2.1 hNE.2.1
  let e : HEdge :=
    ⟨v.2, _, _, lt_of_le_of_lt hx0 hx1, T.cellSE v hv, T.cellNE v hv, hySE, hyNE, rfl, rfl⟩
  have he : e ∈ hEdges T.cells := mem_hEdges_iff.mpr ⟨T.cellSE_mem v hv, T.cellNE_mem v hv⟩
  exact ⟨e, he, rfl, le_antisymm_of_not_lt hx0 fun hlt ↦
    no_vertex_strictly_inside_hEdge he (T.interiorVertices_subset hv) rfl ⟨hlt, hx1⟩⟩
private theorem exists_hEdge_left_of_ne {T : RegularTMesh} {v : ℝ × ℝ}
    (hv : v ∈ T.interiorVertices) (hne : T.cellNW v hv ≠ T.cellSW v hv) :
    ∃ e ∈ hEdges T.cells, e.y = v.2 ∧ e.x₁ = v.1 := by
  have hNW := T.coversNW_cellNW v hv; have hSW := T.coversSW_cellSW v hv
  have hySW : (T.cellSW v hv).y₁ = v.2 := (le_antisymm_of_not_lt hSW.2.2.2 fun h ↦
    hne (T.eq_cellNW hv (T.cellSW_mem v hv) ⟨hSW.1, hSW.2.1, hSW.2.2.1.le, h⟩).symm).symm
  have hyNW : (T.cellNW v hv).y₀ = v.2 := le_antisymm_of_not_lt hNW.2.2.1 fun h ↦
    hne (T.eq_cellSW hv (T.cellNW_mem v hv) ⟨hNW.1, hNW.2.1, h, hNW.2.2.2.le⟩)
  have hx0 := max_lt hSW.1 hNW.1; have hx1 := le_min hSW.2.1 hNW.2.1
  let e : HEdge :=
    ⟨v.2, _, _, lt_of_lt_of_le hx0 hx1, T.cellSW v hv, T.cellNW v hv, hySW, hyNW, rfl, rfl⟩
  have he : e ∈ hEdges T.cells := mem_hEdges_iff.mpr ⟨T.cellSW_mem v hv, T.cellNW_mem v hv⟩
  exact ⟨e, he, rfl, (le_antisymm_of_not_lt hx1 fun hlt ↦
    no_vertex_strictly_inside_hEdge he (T.interiorVertices_subset hv) rfl ⟨hx0, hlt⟩).symm⟩
private theorem not_both_h_eq {T : RegularTMesh} {v : ℝ × ℝ} (hv : v ∈ T.interiorVertices) :
    ¬(T.cellNE v hv = T.cellSE v hv ∧ T.cellNW v hv = T.cellSW v hv) := by
  rintro ⟨h1, h2⟩; have hv' := T.interiorVertices_subset hv
  rw [RegularTMesh.vertices, Finset.mem_biUnion] at hv'; rcases hv' with ⟨c₀, hc₀, hvc₀⟩
  rw [RectCell.mem_corners_iff] at hvc₀
  have hNE := T.coversNE_cellNE v hv; have hNW := T.coversNW_cellNW v hv
  have hSW := T.coversSW_cellSW v hv; have hSE := T.coversSE_cellSE v hv
  dsimp only [coversNE, coversNW, coversSW, coversSE] at hNE hNW hSW hSE
  rcases hvc₀ with ⟨hx | hx, hy | hy⟩
  · obtain rfl := T.eq_cellNE hv hc₀ ⟨hx.ge, hx ▸ c₀.hx, hy.ge, hy ▸ c₀.hy⟩
    rw [← h1] at hSE; linarith
  · obtain rfl := T.eq_cellSE hv hc₀ ⟨hx.ge, hx ▸ c₀.hx, hy ▸ c₀.hy, hy.le⟩
    rw [h1] at hNE; linarith
  · obtain rfl := T.eq_cellNW hv hc₀ ⟨hx ▸ c₀.hx, hx.le, hy.ge, hy ▸ c₀.hy⟩
    rw [← h2] at hSW; linarith
  · obtain rfl := T.eq_cellSW hv hc₀ ⟨hx ▸ c₀.hx, hx.le, hy ▸ c₀.hy, hy.le⟩
    rw [h2] at hNW; linarith

/-! ## Maximal Interior Segments (l-Edges) and Classifications -/

/-- Maximal horizontal interior segment (`l`-edge) at height `y` from `x₀` to `x₁`. -/
@[ext] structure HSeg where
  /-- Common y-coordinate of the maximal horizontal segment. -/
  y : ℝ
  /-- Left x-endpoint of the maximal horizontal segment. -/
  x₀ : ℝ
  /-- Right x-endpoint of the maximal horizontal segment. -/
  x₁ : ℝ
  hx : x₀ < x₁
  /-- Ordered list of constituent horizontal interior edges from left to right. -/
  edges : List HEdge
  /-- Ordered list of vertices along the horizontal segment from left to right. -/
  vertices : List (ℝ × ℝ)
/-- Maximal vertical interior segment (`l`-edge) along `x` from `y₀` to `y₁`. -/
@[ext] structure VSeg where
  /-- Common x-coordinate of the maximal vertical segment. -/
  x : ℝ
  /-- Bottom y-endpoint of the maximal vertical segment. -/
  y₀ : ℝ
  /-- Top y-endpoint of the maximal vertical segment. -/
  y₁ : ℝ
  hy : y₀ < y₁
  /-- Ordered list of constituent vertical interior edges from bottom to top. -/
  edges : List VEdge
  /-- Ordered list of vertices along the vertical segment from bottom to top. -/
  vertices : List (ℝ × ℝ)
/-- Classical decidable equality on `HSeg`. -/
local instance instDecidableEqHSeg : DecidableEq HSeg := Classical.typeDecidableEq _
/-- Classical decidable equality on `VSeg`. -/
local instance instDecidableEqVSeg : DecidableEq VSeg := Classical.typeDecidableEq _

/-- Left endpoint `(x₀, y)` of a horizontal segment. -/
def HSeg.leftEndpoint (s : HSeg) : ℝ × ℝ := (s.x₀, s.y)
/-- Right endpoint `(x₁, y)` of a horizontal segment. -/
def HSeg.rightEndpoint (s : HSeg) : ℝ × ℝ := (s.x₁, s.y)
/-- Bottom endpoint `(x, y₀)` of a vertical segment. -/
def VSeg.botEndpoint (s : VSeg) : ℝ × ℝ := (s.x, s.y₀)
/-- Top endpoint `(x, y₁)` of a vertical segment. -/
def VSeg.topEndpoint (s : VSeg) : ℝ × ℝ := (s.x, s.y₁)

private def HSeg.toVSeg (s : HSeg) : VSeg :=
  ⟨s.y, s.x₀, s.x₁, s.hx, s.edges.map HEdge.toVEdge, s.vertices.map Prod.swap⟩
private def VSeg.toHSeg (s : VSeg) : HSeg :=
  ⟨s.x, s.y₀, s.y₁, s.hy, s.edges.map VEdge.toHEdge, s.vertices.map Prod.swap⟩
private theorem toHSeg_toVSeg (s : HSeg) : s.toVSeg.toHSeg = s := by
  ext <;> simp [HSeg.toVSeg, VSeg.toHSeg, Function.comp_def, HEdge.toVEdge, VEdge.toHEdge]
private def nextHEdge (T : RegularTMesh) (e : HEdge) : Option HEdge :=
  let s := (hEdges T.cells).filter (fun e' ↦ e'.y = e.y ∧ e'.x₀ = e.x₁)
  if h : s.Nonempty then some h.choose else none
private theorem nextHEdge_eq_some_iff {T : RegularTMesh} {e e' : HEdge} :
    nextHEdge T e = some e' ↔ e' ∈ hEdges T.cells ∧ e'.y = e.y ∧ e'.x₀ = e.x₁ := by
  dsimp only [nextHEdge]; split_ifs with h
  · simp only [Option.some.injEq]
    refine ⟨fun heq ↦ by have hs := Finset.mem_filter.mp (heq ▸ h.choose_spec); exact ⟨hs.1, hs.2⟩,
      fun ⟨he', hy, hx⟩ ↦ have hs := Finset.mem_filter.mp h.choose_spec
        hEdge_eq_of_left hs.1 he' (hs.2.1.trans hy.symm) (hs.2.2.trans hx.symm)⟩
  · exact ⟨by simp, fun ⟨he', hy, hx⟩ ↦ h ⟨e', Finset.mem_filter.mpr ⟨he', hy, hx⟩⟩⟩
private def walkRight (T : RegularTMesh) : ℕ → HEdge → List HEdge
  | 0, e => [e]
  | n + 1, e => match nextHEdge T e with | none => [e] | some e' => e :: walkRight T n e'
private theorem walkRight_ne_nil (T : RegularTMesh) (n : ℕ) (e : HEdge) : walkRight T n e ≠ [] := by
  cases n with | zero => simp [walkRight] | succ n => simp only [walkRight]; split <;> simp
private theorem walkRight_head (T : RegularTMesh) (n : ℕ) (e : HEdge) :
    (walkRight T n e).head (walkRight_ne_nil T n e) = e := by
  cases n with | zero => rfl | succ n => cases hne : nextHEdge T e <;> simp [walkRight, hne]
private def remRight (T : RegularTMesh) (e : HEdge) : Finset HEdge :=
  (hEdges T.cells).filter (fun e' ↦ e'.y = e.y ∧ e.x₀ ≤ e'.x₀)
private theorem remRight_ssubset {T : RegularTMesh} {e e₁ : HEdge}
    (he : e ∈ hEdges T.cells) (hy : e₁.y = e.y) (hx : e₁.x₀ = e.x₁) :
    remRight T e₁ ⊂ remRight T e := by
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨e, Finset.mem_filter.mpr ⟨he, rfl, le_rfl⟩, ?_⟩
    simp only [remRight, Finset.mem_filter, not_and]; intro _ _; linarith [e.hx]
  · intro z hz; simp only [remRight, Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.1.trans hy, (e.hx.le.trans hx.symm.le).trans hz.2.2⟩
private structure WalkSpec (T : RegularTMesh) (e₀ : HEdge) (L : List HEdge) : Prop where
  ne_nil : L ≠ []
  last_next : nextHEdge T (L.getLast ne_nil) = none
  x₀_lt_last : e₀.x₀ < (L.getLast ne_nil).x₁
  mem_edges : ∀ a ∈ L, a ∈ hEdges T.cells ∧ a.y = e₀.y
  nodup_edges : L.Nodup
  nodup_verts : ((e₀.x₀, e₀.y) :: L.map (fun a ↦ (a.x₁, e₀.y))).Nodup
  mid_int : ∀ v ∈ (L.dropLast.map (fun a ↦ (a.x₁, e₀.y))), v ∈ T.interiorVertices
  mem_iff : ∀ a, a ∈ L ↔
    a ∈ hEdges T.cells ∧ a.y = e₀.y ∧ e₀.x₀ ≤ a.x₀ ∧ a.x₁ ≤ (L.getLast ne_nil).x₁
private theorem walkSpec_singleton {T : RegularTMesh} {e : HEdge}
    (he : e ∈ hEdges T.cells) (hnext : nextHEdge T e = none) : WalkSpec T e [e] := by
  refine ⟨List.cons_ne_nil _ _, hnext, e.hx, by simp [mem_hEdges_iff.mp he],
    List.nodup_singleton e, by simp [e.hx.ne], by simp, fun a ↦ ?_⟩
  simp only [List.mem_singleton, List.getLast_singleton]
  refine ⟨by rintro rfl; exact ⟨he, rfl, le_rfl, le_rfl⟩, fun ⟨ha, hy, hx0, _⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le hx0 with hx0' | hx0'
  · exact hEdge_eq_of_left ha he hy hx0'.symm
  · exfalso; have he1 : e.x₁ ≤ a.x₀ := le_of_not_gt fun hlt ↦
      no_vertex_strictly_inside_hEdge he (hEdge_ends_mem_vertices ha).1 hy ⟨hx0', hlt⟩
    have hsome := nextHEdge_eq_some_iff.mpr ⟨ha, hy, by linarith [a.hx]⟩
    rw [hnext] at hsome; cases hsome
private theorem walkRight_spec (T : RegularTMesh) :
    ∀ (n : ℕ) {e : HEdge}, e ∈ hEdges T.cells → (remRight T e).card ≤ n + 1 →
      WalkSpec T e (walkRight T n e) := by
  intro n; induction n with
  | zero =>
    intro e he hcard; have hemem : e ∈ remRight T e := Finset.mem_filter.mpr ⟨he, rfl, le_rfl⟩
    have hsub : remRight T e = {e} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hemem, fun a ha ↦ Finset.card_le_one.mp hcard a ha e hemem⟩
    have hnext : nextHEdge T e = none := by
      by_contra hne; obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨he'mem, hy', hx'⟩ := nextHEdge_eq_some_iff.mp he'
      have hm : e' ∈ remRight T e := Finset.mem_filter.mpr ⟨he'mem, hy', hx' ▸ e.hx.le⟩
      rw [hsub, Finset.mem_singleton] at hm; have hehx := e.hx; subst hm; linarith
    simpa [walkRight] using walkSpec_singleton he hnext
  | succ n ih =>
    intro e he hcard; cases hnext : nextHEdge T e with
    | none => simp only [walkRight, hnext]; exact walkSpec_singleton he hnext
    | some e₁ =>
      obtain ⟨he₁, hy₁, hx₁⟩ := nextHEdge_eq_some_iff.mp hnext
      have ws₁ := ih he₁ (by have := Finset.card_lt_card (remRight_ssubset he hy₁ hx₁); omega)
      have hL : walkRight T (n + 1) e = e :: walkRight T n e₁ := by simp [walkRight, hnext]
      have hne : walkRight T (n + 1) e ≠ [] := hL ▸ List.cons_ne_nil _ _
      have hlast : (walkRight T (n + 1) e).getLast hne =
          (walkRight T n e₁).getLast ws₁.ne_nil := by simp [hL, List.getLast_cons ws₁.ne_nil]
      refine ⟨hne, hlast ▸ ws₁.last_next, hlast ▸ e.hx.trans (hx₁ ▸ ws₁.x₀_lt_last),
        ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hL, List.mem_cons]; rintro a (rfl | ha)
        exacts [⟨he, rfl⟩, ⟨(ws₁.mem_edges a ha).1, (ws₁.mem_edges a ha).2.trans hy₁⟩]
      · rw [hL, List.nodup_cons]; exact ⟨fun hin ↦ by
          obtain ⟨_, _, _, _⟩ := (ws₁.mem_iff e).mp hin; linarith [e.hx], ws₁.nodup_edges⟩
      · have hpt : (e.x₁, e.y) = (e₁.x₀, e₁.y) := Prod.ext hx₁.symm hy₁.symm
        have hmap : (walkRight T n e₁).map (fun a ↦ (a.x₁, e.y)) =
            (walkRight T n e₁).map (fun a ↦ (a.x₁, e₁.y)) :=
          List.map_congr_left fun _ _ ↦ congrArg _ hy₁.symm
        simp only [hL, List.map_cons, hpt, hmap]; rw [List.nodup_cons]
        refine ⟨fun hm ↦ ?_, ws₁.nodup_verts⟩
        simp only [List.mem_cons, List.mem_map, Prod.mk.injEq] at hm
        rcases hm with ⟨_, _⟩ | ⟨a, ha, _, _⟩
        · linarith [e.hx]
        · obtain ⟨_, _, _, _⟩ := (ws₁.mem_iff a).mp ha; linarith [a.hx, e.hx]
      · simp only [hL, List.dropLast_cons_of_ne_nil ws₁.ne_nil, List.map_cons, List.mem_cons]
        rintro v (rfl | hv)
        · rw [T.mem_interiorVertices_iff]; rw [mem_hEdges_iff] at he he₁
          have hpt : (e₁.x₀, e₁.y) = (e.x₁, e.y) := Prod.ext hx₁ hy₁
          exact ⟨(hEdge_ends_mem_vertices (mem_hEdges_iff.mpr he)).2,
            ⟨e₁.topCell, he₁.2, hpt ▸ (covers_of_hEdge e₁).1⟩,
            ⟨e.topCell, he.2, (covers_of_hEdge e).2.2.1⟩,
            ⟨e.botCell, he.1, (covers_of_hEdge e).2.2.2⟩,
            ⟨e₁.botCell, he₁.1, hpt ▸ (covers_of_hEdge e₁).2.1⟩⟩
        · rcases List.mem_map.mp hv with ⟨a, ha, rfl⟩
          exact hy₁ ▸ ws₁.mid_int _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
      · have hlast_x1 : ((e :: walkRight T n e₁).getLast (List.cons_ne_nil _ _)).x₁ =
            ((walkRight T n e₁).getLast ws₁.ne_nil).x₁ := by simp [List.getLast_cons ws₁.ne_nil]
        intro a; simp only [hL, List.mem_cons]; constructor
        · rintro (rfl | ha)
          · rw [hlast_x1]; exact ⟨he, rfl, le_rfl, by linarith [ws₁.x₀_lt_last, hx₁]⟩
          · obtain ⟨ha', hay, hx0', hx1'⟩ := (ws₁.mem_iff a).mp ha; rw [hlast_x1]
            exact ⟨ha', hay.trans hy₁, (e.hx.le.trans hx₁.symm.le).trans hx0', hx1'⟩
        · rintro ⟨ha, hay, hx0, hx1⟩; rcases eq_or_lt_of_le hx0 with hx0' | hx0'
          · exact Or.inl (hEdge_eq_of_left ha he hay hx0'.symm)
          · right; rw [ws₁.mem_iff]; rw [hlast_x1] at hx1
            have he1 : e.x₁ ≤ a.x₀ := le_of_not_gt fun hlt ↦
              no_vertex_strictly_inside_hEdge he (hEdge_ends_mem_vertices ha).1 hay ⟨hx0', hlt⟩
            exact ⟨ha, hay.trans hy₁.symm, hx₁ ▸ he1, hx1⟩
private theorem exists_pred_in_walkRight (T : RegularTMesh) :
    ∀ (k : ℕ) (c : HEdge), c ∈ hEdges T.cells → (remRight T c).card ≤ k + 1 →
      ∀ d ∈ walkRight T k c, c.x₀ < d.x₀ → ∃ p ∈ walkRight T k c, p.x₁ = d.x₀ := by
  intro k; induction k with
  | zero => intro c _ _ d hd _; simp only [walkRight, List.mem_singleton] at hd; subst hd; linarith
  | succ k ihk =>
    intro c hc hk d hd hlt'; simp only [walkRight] at hd; cases hnc : nextHEdge T c with
    | none => simp only [hnc, List.mem_singleton] at hd; subst hd; linarith
    | some c₁ =>
      simp only [hnc, List.mem_cons] at hd; obtain ⟨hc₁, hyc₁, hxc₁⟩ := nextHEdge_eq_some_iff.mp hnc
      rcases hd with rfl | hd
      · linarith
      · have hk₁ : (remRight T c₁).card ≤ k + 1 := by
          have := Finset.card_lt_card (remRight_ssubset hc hyc₁ hxc₁); omega
        have hd_p := (walkRight_spec T k hc₁ hk₁).mem_edges d hd
        have hle : c.x₁ ≤ d.x₀ := le_of_not_gt fun hlt2 ↦
          no_vertex_strictly_inside_hEdge hc (hEdge_ends_mem_vertices hd_p.1).1
            (hd_p.2.trans hyc₁) ⟨hlt', hlt2⟩
        rcases eq_or_lt_of_le (hxc₁ ▸ hle) with heq' | hlt''
        · exact ⟨c, by simp [walkRight, hnc], hxc₁.symm.trans heq'⟩
        · obtain ⟨p, hp, hpx⟩ := ihk c₁ hc₁ hk₁ d hd hlt''
          exact ⟨p, by simp [walkRight, hnc, hp], hpx⟩
private def hStartEdges (T : RegularTMesh) : Finset HEdge :=
  (hEdges T.cells).filter fun e ↦ ∀ e' ∈ hEdges T.cells, ¬(e'.y = e.y ∧ e'.x₁ = e.x₀)
private abbrev walkOf (T : RegularTMesh) (e : HEdge) : List HEdge :=
  walkRight T (hEdges T.cells).card e
private theorem card_remRight_le (T : RegularTMesh) (e : HEdge) :
    (remRight T e).card ≤ (hEdges T.cells).card + 1 :=
  Nat.le_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))
private def segFromStart (T : RegularTMesh) (e : HEdge) (he : e ∈ hEdges T.cells) : HSeg :=
  have ws := walkRight_spec T (hEdges T.cells).card he (card_remRight_le T e)
  ⟨e.y, e.x₀, ((walkOf T e).getLast ws.ne_nil).x₁, ws.x₀_lt_last,
   walkOf T e, (e.x₀, e.y) :: (walkOf T e).map (fun a ↦ (a.x₁, e.y))⟩
private theorem segFromStart_spec (T : RegularTMesh) {e₀ : HEdge} (he₀ : e₀ ∈ hEdges T.cells) :
    WalkSpec T e₀ (segFromStart T e₀ he₀).edges :=
  walkRight_spec T (hEdges T.cells).card he₀ (card_remRight_le T e₀)

/-- Canonical finite set of maximal horizontal interior segments (`l`-edges) of `T`. -/
def RegularTMesh.hSegs (T : RegularTMesh) : Finset HSeg :=
  (hStartEdges T).attach.image (fun ⟨e, he⟩ ↦ segFromStart T e (Finset.mem_filter.mp he).1)
/-- Canonical finite set of maximal vertical interior segments (`l`-edges) of `T`. -/
def RegularTMesh.vSegs (T : RegularTMesh) : Finset VSeg := T.transpose.hSegs.image HSeg.toVSeg
private theorem mem_hSegs_iff {T : RegularTMesh} {s : HSeg} :
    s ∈ T.hSegs ↔ ∃ (e : HEdge) (he : e ∈ hStartEdges T),
      segFromStart T e (Finset.mem_filter.mp he).1 = s := by simp [RegularTMesh.hSegs]
private def remLeft (T : RegularTMesh) (e : HEdge) : Finset HEdge :=
  (hEdges T.cells).filter (fun e' ↦ e'.y = e.y ∧ e'.x₀ ≤ e.x₀)
private theorem walkLeft_exists_start (T : RegularTMesh) :
    ∀ (n : ℕ) {e : HEdge}, e ∈ hEdges T.cells → (remLeft T e).card ≤ n + 1 →
      ∃ (e₀ : HEdge) (he₀ : e₀ ∈ hStartEdges T),
        e ∈ (segFromStart T e₀ (Finset.mem_filter.mp he₀).1).edges := by
  have hbase (e : HEdge) (he : e ∈ hEdges T.cells)
      (hp : ∀ e' ∈ hEdges T.cells, ¬(e'.y = e.y ∧ e'.x₁ = e.x₀)) :
      ∃ (e₀ : HEdge) (he₀ : e₀ ∈ hStartEdges T),
        e ∈ (segFromStart T e₀ (Finset.mem_filter.mp he₀).1).edges :=
    ⟨e, Finset.mem_filter.mpr ⟨he, hp⟩, by
      dsimp only [segFromStart, walkOf]
      have hh := List.head_mem (walkRight_ne_nil T (hEdges T.cells).card e)
      rwa [walkRight_head] at hh⟩
  intro n; induction n with
  | zero =>
    intro e he hcard; apply hbase e he
    have hemem : e ∈ remLeft T e := Finset.mem_filter.mpr ⟨he, rfl, le_rfl⟩
    have hsub : remLeft T e = {e} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hemem, fun a ha ↦ Finset.card_le_one.mp hcard a ha e hemem⟩
    rintro e' he' ⟨hy', hx'⟩
    have hm : e' ∈ remLeft T e := Finset.mem_filter.mpr ⟨he', hy', hx' ▸ e'.hx.le⟩
    rw [hsub, Finset.mem_singleton] at hm; subst hm; linarith [e'.hx]
  | succ n ih =>
    intro e he hcard; by_cases hp : ∀ e' ∈ hEdges T.cells, ¬(e'.y = e.y ∧ e'.x₁ = e.x₀)
    · exact hbase e he hp
    · push Not at hp; obtain ⟨e₁, he₁, hy₁, hx₁⟩ := hp
      have hssub : remLeft T e₁ ⊂ remLeft T e := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨e, Finset.mem_filter.mpr ⟨he, rfl, le_rfl⟩, ?_⟩
          simp only [remLeft, Finset.mem_filter, not_and]; intro _ _; linarith [e₁.hx, hx₁]
        · intro a ha; simp only [remLeft, Finset.mem_filter] at ha ⊢
          exact ⟨ha.1, ha.2.1.trans hy₁, ha.2.2.trans (hx₁ ▸ e₁.hx.le)⟩
      obtain ⟨e₀, he₀, he₁_in⟩ := ih he₁
        (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hssub) hcard))
      have ws := segFromStart_spec T (Finset.mem_filter.mp he₀).1
      rcases (ws.mem_iff e₁).mp he₁_in with ⟨_, hy₁', hx0₁, hx1₁⟩
      have hx0_le : e.x₀ ≤ ((segFromStart T e₀
          (Finset.mem_filter.mp he₀).1).edges.getLast ws.ne_nil).x₁ := hx₁ ▸ hx1₁
      refine ⟨e₀, he₀, (ws.mem_iff e).mpr
        ⟨he, hy₁.symm.trans hy₁', hx0₁.trans (hx₁ ▸ e₁.hx.le), le_of_not_gt fun hgt ↦ ?_⟩⟩
      obtain ⟨hlast_he, hlast_y⟩ := ws.mem_edges _ (List.getLast_mem ws.ne_nil)
      have hy_last : ((segFromStart T e₀
          (Finset.mem_filter.mp he₀).1).edges.getLast ws.ne_nil).y = e.y :=
        hlast_y.trans (hy₁.symm.trans hy₁').symm
      rcases eq_or_lt_of_le hx0_le with heq_x | hlt_x
      · have hsome := nextHEdge_eq_some_iff.mpr ⟨he, hy_last.symm, heq_x⟩
        rw [ws.last_next] at hsome; cases hsome
      · exact no_vertex_strictly_inside_hEdge he (hEdge_ends_mem_vertices hlast_he).2 hy_last
          ⟨hlt_x, hgt⟩

/-- Every horizontal interior edge belongs to some maximal horizontal interior segment. -/
theorem RegularTMesh.exists_hSeg_of_hEdge {T : RegularTMesh} {e : HEdge} (he : e ∈ hEdges T.cells) :
    ∃ s ∈ T.hSegs, e ∈ s.edges := by
  obtain ⟨e₀, he₀, hin⟩ := walkLeft_exists_start T (hEdges T.cells).card he
    (Nat.le_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _)))
  exact ⟨segFromStart T e₀ (Finset.mem_filter.mp he₀).1, mem_hSegs_iff.mpr ⟨e₀, he₀, rfl⟩, hin⟩

private theorem mem_segFromStart_vertices_of_mem_edges {T : RegularTMesh} {e₀ e : HEdge}
    (he₀ : e₀ ∈ hEdges T.cells) (he : e ∈ (segFromStart T e₀ he₀).edges) :
    (e.x₀, e.y) ∈ (segFromStart T e₀ he₀).vertices := by
  have ws := segFromStart_spec T he₀; have he_p := ws.mem_edges e he
  rcases eq_or_lt_of_le ((ws.mem_iff e).mp he).2.2.1 with heq | hlt
  · obtain rfl := hEdge_eq_of_left he₀ he_p.1 he_p.2.symm heq; exact List.mem_cons_self ..
  · obtain ⟨p, hp, hpx⟩ := exists_pred_in_walkRight T (hEdges T.cells).card e₀ he₀
      (card_remRight_le T e₀) e he hlt
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, Prod.ext hpx he_p.2.symm⟩)
private theorem not_start_of_lt_shared_edge {T : RegularTMesh} {e₁ e₂ a : HEdge}
    (he₁ : e₁ ∈ hStartEdges T) (he₂ : e₂ ∈ hStartEdges T) (hy_eq : e₁.y = e₂.y)
    (ha₁ : a ∈ (segFromStart T e₁ (Finset.mem_filter.mp he₁).1).edges)
    (ha₂ : a ∈ (segFromStart T e₂ (Finset.mem_filter.mp he₂).1).edges)
    (hlt : e₁.x₀ < e₂.x₀) : False := by
  have he₁_mem := (Finset.mem_filter.mp he₁).1; have he₂_mem := (Finset.mem_filter.mp he₂).1
  have ws₁ := segFromStart_spec T he₁_mem; have ws₂ := segFromStart_spec T he₂_mem
  have h₁ := (ws₁.mem_iff a).mp ha₁; have h₂ := (ws₂.mem_iff a).mp ha₂
  have he₂_x1 : e₂.x₁ ≤ ((segFromStart T e₁ he₁_mem).edges.getLast ws₁.ne_nil).x₁ :=
    le_of_not_gt fun hgt' ↦
      have hlast_p := ws₁.mem_edges _ (List.getLast_mem ws₁.ne_nil)
      no_vertex_strictly_inside_hEdge he₂_mem (hEdge_ends_mem_vertices hlast_p.1).2
        (hlast_p.2.trans hy_eq) ⟨by linarith [e₂.hx, a.hx, h₁.2.2.2, h₂.2.2.1], hgt'⟩
  obtain ⟨p, hp, hpx⟩ := exists_pred_in_walkRight T (hEdges T.cells).card e₁ he₁_mem
    (card_remRight_le T e₁) e₂ ((ws₁.mem_iff e₂).mpr ⟨he₂_mem, hy_eq.symm, hlt.le, he₂_x1⟩) hlt
  have hp_p := ws₁.mem_edges p hp
  exact (Finset.mem_filter.mp he₂).2 p hp_p.1 ⟨hp_p.2.trans hy_eq, hpx⟩

/-- Distinct maximal horizontal interior segments are vertex-disjoint. -/
theorem RegularTMesh.hSegs_disjoint_vertices {T : RegularTMesh} {s₁ s₂ : HSeg}
    (hs₁ : s₁ ∈ T.hSegs) (hs₂ : s₂ ∈ T.hSegs) (hne : s₁ ≠ s₂) :
    Disjoint s₁.vertices.toFinset s₂.vertices.toFinset := by
  rw [Finset.disjoint_left]; intro v hv₁ hv₂; apply hne; rw [List.mem_toFinset] at hv₁ hv₂
  obtain ⟨e₁, he₁, rfl⟩ := mem_hSegs_iff.mp hs₁; obtain ⟨e₂, he₂, rfl⟩ := mem_hSegs_iff.mp hs₂
  suffices h : e₁ = e₂ by subst h; rfl
  have he₁_mem := (Finset.mem_filter.mp he₁).1; have he₂_mem := (Finset.mem_filter.mp he₂).1
  have ws₁ := segFromStart_spec T he₁_mem; have ws₂ := segFromStart_spec T he₂_mem
  dsimp only [segFromStart] at hv₁ hv₂; simp only [List.mem_cons, List.mem_map] at hv₁ hv₂
  have hy_eq : e₁.y = e₂.y := by
    rcases hv₁ with hv₁ | ⟨_, _, hv₁⟩ <;> rcases hv₂ with hv₂ | ⟨_, _, hv₂⟩ <;>
      simp_all [Prod.ext_iff]
  rcases hv₁ with rfl | ⟨a, ha, rfl⟩ <;> rcases hv₂ with h | ⟨b, hb, h⟩
  · exact hEdge_eq_of_left he₁_mem he₂_mem hy_eq (congrArg Prod.fst h)
  · exfalso; have hb_p := ws₂.mem_edges b hb
    exact (Finset.mem_filter.mp he₁).2 b hb_p.1 ⟨hb_p.2.trans hy_eq.symm, congrArg Prod.fst h⟩
  · exfalso; have ha_p := ws₁.mem_edges a ha
    exact (Finset.mem_filter.mp he₂).2 a ha_p.1 ⟨ha_p.2.trans hy_eq, congrArg Prod.fst h⟩
  · have ha_p := ws₁.mem_edges a ha; have hb_p := ws₂.mem_edges b hb
    obtain rfl := hEdge_eq_of_right ha_p.1 hb_p.1
      (ha_p.2.trans (hy_eq.trans hb_p.2.symm)) (congrArg Prod.fst h).symm
    rcases lt_trichotomy e₁.x₀ e₂.x₀ with hlt | heq | hgt
    · exact absurd (not_start_of_lt_shared_edge he₁ he₂ hy_eq ha hb hlt) False.elim
    · exact hEdge_eq_of_left he₁_mem he₂_mem hy_eq heq
    · exact absurd (not_start_of_lt_shared_edge he₂ he₁ hy_eq.symm hb ha hgt) False.elim

/-- Distinct maximal vertical interior segments are vertex-disjoint. -/
theorem RegularTMesh.vSegs_disjoint_vertices {T : RegularTMesh} {s₁ s₂ : VSeg}
    (hs₁ : s₁ ∈ T.vSegs) (hs₂ : s₂ ∈ T.vSegs) (hne : s₁ ≠ s₂) :
    Disjoint s₁.vertices.toFinset s₂.vertices.toFinset := by
  rw [RegularTMesh.vSegs, Finset.mem_image] at hs₁ hs₂
  rcases hs₁ with ⟨t₁, ht₁, rfl⟩; rcases hs₂ with ⟨t₂, ht₂, rfl⟩
  rw [Finset.disjoint_left]; intro v hv₁ hv₂; rw [List.mem_toFinset] at hv₁ hv₂
  simp only [HSeg.toVSeg, List.mem_map] at hv₁ hv₂
  rcases hv₁ with ⟨w₁, hw₁, rfl⟩; rcases hv₂ with ⟨w₂, hw₂, hswap⟩
  obtain rfl := Prod.swap_inj.mp hswap
  exact Finset.disjoint_left.mp
    (T.transpose.hSegs_disjoint_vertices ht₁ ht₂ (fun h ↦ hne (congrArg HSeg.toVSeg h)))
    (List.mem_toFinset.mpr hw₁) (List.mem_toFinset.mpr hw₂)

/-- Every interior vertex lies on at least one maximal horizontal interior segment. -/
theorem RegularTMesh.exists_hSeg_of_interiorVertex {T : RegularTMesh} {v : ℝ × ℝ}
    (hv : v ∈ T.interiorVertices) : ∃ s ∈ T.hSegs, v ∈ s.vertices := by
  have hinc : (∃ e ∈ hEdges T.cells, e.y = v.2 ∧ e.x₀ = v.1) ∨
      (∃ e ∈ hEdges T.cells, e.y = v.2 ∧ e.x₁ = v.1) := by
    by_cases h1 : T.cellNE v hv = T.cellSE v hv
    · exact Or.inr (exists_hEdge_left_of_ne hv fun h2 ↦ not_both_h_eq hv ⟨h1, h2⟩)
    · exact Or.inl (exists_hEdge_right_of_ne hv h1)
  rcases hinc with ⟨e, he, hy, hx⟩ | ⟨e, he, hy, hx⟩
  · obtain ⟨s, hs, hes⟩ := T.exists_hSeg_of_hEdge he; obtain ⟨e₀, he₀, rfl⟩ := mem_hSegs_iff.mp hs
    refine ⟨_, hs, ?_⟩; rw [show v = (e.x₀, e.y) from Prod.ext hx.symm hy.symm]
    exact mem_segFromStart_vertices_of_mem_edges (Finset.mem_filter.mp he₀).1 hes
  · obtain ⟨s, hs, hes⟩ := T.exists_hSeg_of_hEdge he; obtain ⟨e₀, he₀, rfl⟩ := mem_hSegs_iff.mp hs
    have ws := segFromStart_spec T (Finset.mem_filter.mp he₀).1
    refine ⟨_, hs, List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨e, hes, Prod.ext hx (hy.symm.trans (ws.mem_edges e hes).2).symm⟩)⟩

/-- Unique maximal horizontal interior segment passing through `v ∈ T.interiorVertices`. -/
def RegularTMesh.hSegOf (T : RegularTMesh) (v : ℝ × ℝ) (hv : v ∈ T.interiorVertices) : HSeg :=
  (T.exists_hSeg_of_interiorVertex hv).choose
theorem RegularTMesh.hSegOf_mem (T : RegularTMesh) (v : ℝ × ℝ) (hv : v ∈ T.interiorVertices) :
    T.hSegOf v hv ∈ T.hSegs := (T.exists_hSeg_of_interiorVertex hv).choose_spec.1
theorem RegularTMesh.mem_hSegOf_vertices (T : RegularTMesh) (v : ℝ × ℝ)
    (hv : v ∈ T.interiorVertices) : v ∈ (T.hSegOf v hv).vertices :=
  (T.exists_hSeg_of_interiorVertex hv).choose_spec.2
theorem RegularTMesh.eq_hSegOf {T : RegularTMesh} {v : ℝ × ℝ} (hv : v ∈ T.interiorVertices)
    {s : HSeg} (hs : s ∈ T.hSegs) (hvs : v ∈ s.vertices) : s = T.hSegOf v hv := by
  by_contra hne
  exact Finset.disjoint_left.mp (T.hSegs_disjoint_vertices hs (T.hSegOf_mem v hv) hne)
    (List.mem_toFinset.mpr hvs) (List.mem_toFinset.mpr (T.mem_hSegOf_vertices v hv))

/-- Every interior vertex lies on at least one maximal vertical interior segment. -/
theorem RegularTMesh.exists_vSeg_of_interiorVertex {T : RegularTMesh} {v : ℝ × ℝ}
    (hv : v ∈ T.interiorVertices) : ∃ s ∈ T.vSegs, v ∈ s.vertices := by
  obtain ⟨t, ht, hvt⟩ :=
    T.transpose.exists_hSeg_of_interiorVertex (mem_interiorVertices_transpose.mpr hv)
  exact ⟨t.toVSeg, Finset.mem_image_of_mem _ ht, List.mem_map.mpr ⟨v.swap, hvt, Prod.swap_swap v⟩⟩

/-- Unique maximal vertical interior segment passing through `v ∈ T.interiorVertices`. -/
def RegularTMesh.vSegOf (T : RegularTMesh) (v : ℝ × ℝ) (hv : v ∈ T.interiorVertices) : VSeg :=
  (T.exists_vSeg_of_interiorVertex hv).choose
theorem RegularTMesh.vSegOf_mem (T : RegularTMesh) (v : ℝ × ℝ) (hv : v ∈ T.interiorVertices) :
    T.vSegOf v hv ∈ T.vSegs := (T.exists_vSeg_of_interiorVertex hv).choose_spec.1
theorem RegularTMesh.mem_vSegOf_vertices (T : RegularTMesh) (v : ℝ × ℝ)
    (hv : v ∈ T.interiorVertices) : v ∈ (T.vSegOf v hv).vertices :=
  (T.exists_vSeg_of_interiorVertex hv).choose_spec.2
theorem RegularTMesh.eq_vSegOf {T : RegularTMesh} {v : ℝ × ℝ} (hv : v ∈ T.interiorVertices)
    {s : VSeg} (hs : s ∈ T.vSegs) (hvs : v ∈ s.vertices) : s = T.vSegOf v hv := by
  by_contra hne
  exact Finset.disjoint_left.mp (T.vSegs_disjoint_vertices hs (T.vSegOf_mem v hv) hne)
    (List.mem_toFinset.mpr hvs) (List.mem_toFinset.mpr (T.mem_vSegOf_vertices v hv))

/-- Horizontal cross-cuts (both endpoints on the boundary). -/
def RegularTMesh.hCrossCuts (T : RegularTMesh) : Finset HSeg :=
  T.hSegs.filter fun s ↦ s.leftEndpoint ∈ T.boundaryVertices ∧ s.rightEndpoint ∈ T.boundaryVertices
/-- Vertical cross-cuts (both endpoints on the boundary). -/
def RegularTMesh.vCrossCuts (T : RegularTMesh) : Finset VSeg :=
  T.vSegs.filter fun s ↦ s.botEndpoint ∈ T.boundaryVertices ∧ s.topEndpoint ∈ T.boundaryVertices
/-- Horizontal rays (one boundary endpoint and one interior endpoint). -/
def RegularTMesh.hRays (T : RegularTMesh) : Finset HSeg :=
  T.hSegs.filter fun s ↦
    (s.leftEndpoint ∈ T.boundaryVertices ∧ s.rightEndpoint ∈ T.interiorVertices) ∨
    (s.leftEndpoint ∈ T.interiorVertices ∧ s.rightEndpoint ∈ T.boundaryVertices)
/-- Vertical rays (one boundary endpoint and one interior endpoint). -/
def RegularTMesh.vRays (T : RegularTMesh) : Finset VSeg :=
  T.vSegs.filter fun s ↦
    (s.botEndpoint ∈ T.boundaryVertices ∧ s.topEndpoint ∈ T.interiorVertices) ∨
    (s.botEndpoint ∈ T.interiorVertices ∧ s.topEndpoint ∈ T.boundaryVertices)
/-- Horizontal interior `l`-edges (both endpoints in `T.interiorVertices`). -/
def RegularTMesh.hInteriorLEdges (T : RegularTMesh) : Finset HSeg :=
  T.hSegs.filter fun s ↦ s.leftEndpoint ∈ T.interiorVertices ∧ s.rightEndpoint ∈ T.interiorVertices
/-- Vertical interior `l`-edges (both endpoints in `T.interiorVertices`). -/
def RegularTMesh.vInteriorLEdges (T : RegularTMesh) : Finset VSeg :=
  T.vSegs.filter fun s ↦ s.botEndpoint ∈ T.interiorVertices ∧ s.topEndpoint ∈ T.interiorVertices

private theorem h_deg1_of_endpoint_hInteriorLEdge (T : RegularTMesh) {v : ℝ × ℝ}
    (hv : v ∈ T.interiorVertices)
    (h : ∃ s ∈ T.hInteriorLEdges, v = s.leftEndpoint ∨ v = s.rightEndpoint) :
    T.cellNW v hv = T.cellSW v hv ∨ T.cellNE v hv = T.cellSE v hv := by
  rcases h with ⟨sh, hsh, hvh⟩
  obtain ⟨e₀, he₀, rfl⟩ := mem_hSegs_iff.mp (Finset.mem_filter.mp hsh).1
  have ws := segFromStart_spec T (Finset.mem_filter.mp he₀).1
  dsimp only [segFromStart, HSeg.leftEndpoint, HSeg.rightEndpoint] at hvh; rcases hvh with rfl | rfl
  · left; by_contra hne; obtain ⟨ep, hep, hyp, hxp⟩ := exists_hEdge_left_of_ne hv hne
    exact (Finset.mem_filter.mp he₀).2 ep hep ⟨hyp, hxp⟩
  · right; by_contra hne; obtain ⟨en, hen, hyn, hxn⟩ := exists_hEdge_right_of_ne hv hne
    have hsome := nextHEdge_eq_some_iff.mpr
      ⟨hen, hyn.trans (ws.mem_edges _ (List.getLast_mem ws.ne_nil)).2.symm, hxn⟩
    rw [ws.last_next] at hsome; cases hsome

/-- No interior vertex is simultaneously an endpoint of a horizontal interior `l`-edge and an
  endpoint of a vertical interior `l`-edge. -/
theorem RegularTMesh.no_corner_of_two_interior_ledges (T : RegularTMesh) {v : ℝ × ℝ}
    (hv : v ∈ T.interiorVertices) :
    ¬((∃ s ∈ T.hInteriorLEdges, v = s.leftEndpoint ∨ v = s.rightEndpoint) ∧
      (∃ s ∈ T.vInteriorLEdges, v = s.botEndpoint ∨ v = s.topEndpoint)) := by
  rintro ⟨hh, ⟨sv, hsv, hvv⟩⟩; have hh_deg1 := h_deg1_of_endpoint_hInteriorLEdge T hv hh
  rcases Finset.mem_image.mp (Finset.mem_filter.mp hsv).1 with ⟨tv, htv, rfl⟩
  have hv' : v.swap ∈ T.transpose.interiorVertices := mem_interiorVertices_transpose.mpr hv
  have hbd := (Finset.mem_filter.mp hsv).2
  have hv_deg1 := h_deg1_of_endpoint_hInteriorLEdge T.transpose hv' ⟨tv, Finset.mem_filter.mpr
    ⟨htv, mem_interiorVertices_transpose.mpr hbd.1, mem_interiorVertices_transpose.mpr hbd.2⟩,
    hvv.imp (fun h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩
  have hv_deg1' : T.cellNW v hv = T.cellNE v hv ∨ T.cellSW v hv = T.cellSE v hv := by
    rcases hv_deg1 with h | h
    · right; exact RectCell.transpose_injective
        ((T.transpose.eq_cellSW hv' (Finset.mem_image_of_mem _ (T.cellSW_mem v hv))
          (covers_transpose_iff.2.2.1.mpr (T.coversSW_cellSW v hv))).trans (h.symm.trans
        (T.transpose.eq_cellNW hv' (Finset.mem_image_of_mem _ (T.cellSE_mem v hv))
          (covers_transpose_iff.2.1.mpr (T.coversSE_cellSE v hv))).symm))
    · left; exact RectCell.transpose_injective
        ((T.transpose.eq_cellSE hv' (Finset.mem_image_of_mem _ (T.cellNW_mem v hv))
          (covers_transpose_iff.2.2.2.mpr (T.coversNW_cellNW v hv))).trans (h.symm.trans
        (T.transpose.eq_cellNE hv' (Finset.mem_image_of_mem _ (T.cellNE_mem v hv))
          (covers_transpose_iff.1.mpr (T.coversNE_cellNE v hv))).symm))
  have hNE := T.coversNE_cellNE v hv; have hNW := T.coversNW_cellNW v hv
  have hSW := T.coversSW_cellSW v hv; have hSE := T.coversSE_cellSE v hv
  have hp_in_open :
      ∃ c ∈ T.cells, (WithLp.toLp 2 ![v.1, v.2] : EuclideanSpace ℝ (Fin 2)) ∈ c.openRect := by
    rcases hh_deg1 with h1 | h1 <;> rcases hv_deg1' with h2 | h2
    · exact ⟨_, T.cellNE_mem v hv, RectCell.mem_openRect_iff.mpr
        ⟨by simp [(h2 ▸ hNW).1], by simp [hNE.2.1],
         by simp [(h2 ▸ (h1 ▸ hSW)).2.2.1], by simp [hNE.2.2.2]⟩⟩
    · exact ⟨_, T.cellSW_mem v hv, RectCell.mem_openRect_iff.mpr
        ⟨by simp [hSW.1], by simp [(h2 ▸ hSE).2.1],
         by simp [hSW.2.2.1], by simp [(h1 ▸ hNW).2.2.2]⟩⟩
    · exact ⟨_, T.cellNE_mem v hv, RectCell.mem_openRect_iff.mpr
        ⟨by simp [(h2 ▸ hNW).1], by simp [hNE.2.1],
         by simp [(h1 ▸ hSE).2.2.1], by simp [hNE.2.2.2]⟩⟩
    · exact ⟨_, T.cellSE_mem v hv, RectCell.mem_openRect_iff.mpr
        ⟨by simp [(h2 ▸ hSW).1], by simp [hSE.2.1],
         by simp [hSE.2.2.1], by simp [(h1 ▸ hNE).2.2.2]⟩⟩
  rcases hp_in_open with ⟨c, hc, hopen⟩; have hv_vert := T.interiorVertices_subset hv
  rw [RegularTMesh.vertices, Finset.mem_biUnion] at hv_vert; rcases hv_vert with ⟨c₀, hc₀, hvc₀⟩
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
  exact Set.disjoint_left.mp (T.no_edge_pierce c hc c₀ hc₀ hne_c) hopen hclosed

/-! ## Interior Vertex Classification and Table 1 Cardinalities -/

/-- Free vertex: an interior vertex not lying on any horizontal or vertical interior `l`-edge. -/
def RegularTMesh.isFreeVertex (T : RegularTMesh) (v : ℝ × ℝ) : Prop := v ∈ T.interiorVertices ∧
  (∀ s ∈ T.hInteriorLEdges, v ∉ s.vertices) ∧ (∀ s ∈ T.vInteriorLEdges, v ∉ s.vertices)
/-- Mono-vertex: an interior vertex lying on an interior `l`-edge in exactly one direction. -/
def RegularTMesh.isMonoVertex (T : RegularTMesh) (v : ℝ × ℝ) : Prop := v ∈ T.interiorVertices ∧
  (((∃ s ∈ T.hInteriorLEdges, v ∈ s.vertices) ∧ (∀ s ∈ T.vInteriorLEdges, v ∉ s.vertices)) ∨
   ((∀ s ∈ T.hInteriorLEdges, v ∉ s.vertices) ∧ (∃ s ∈ T.vInteriorLEdges, v ∈ s.vertices)))
/-- Finset of free vertices (`V^+` in Table 1). -/
def RegularTMesh.freeVertices (T : RegularTMesh) : Finset (ℝ × ℝ) :=
  T.interiorVertices.filter fun v ↦ T.isFreeVertex v
/-- Finset of mono-vertices of `T`. -/
def RegularTMesh.monoVertices (T : RegularTMesh) : Finset (ℝ × ℝ) :=
  T.interiorVertices.filter fun v ↦ T.isMonoVertex v

/-- Number of faces `F` in `T` (Table 1). -/
def RegularTMesh.numFaces (T : RegularTMesh) : ℕ := T.cells.card
/-- Number of horizontal interior edges `E^h` in `T` (Table 1). -/
def RegularTMesh.numHEdges (T : RegularTMesh) : ℕ := (hEdges T.cells).card
/-- Number of vertical interior edges `E^v` in `T` (Table 1). -/
def RegularTMesh.numVEdges (T : RegularTMesh) : ℕ := (vEdges T.cells).card
/-- Number of interior vertices `V` in `T` (Table 1). -/
def RegularTMesh.numIntVertices (T : RegularTMesh) : ℕ := T.interiorVertices.card
/-- Number of horizontal cross-cuts `C^h` in `T` (Table 1). -/
def RegularTMesh.numHCrossCuts (T : RegularTMesh) : ℕ := T.hCrossCuts.card
/-- Number of vertical cross-cuts `C^v` in `T` (Table 1). -/
def RegularTMesh.numVCrossCuts (T : RegularTMesh) : ℕ := T.vCrossCuts.card
/-- Number of horizontal interior `l`-edges `T^h` in `T` (Table 1). -/
def RegularTMesh.numHInteriorLEdges (T : RegularTMesh) : ℕ := T.hInteriorLEdges.card
/-- Number of vertical interior `l`-edges `T^v` in `T` (Table 1). -/
def RegularTMesh.numVInteriorLEdges (T : RegularTMesh) : ℕ := T.vInteriorLEdges.card
/-- Total number of interior `l`-edges `n_e = T^h + T^v` in `T` (Table 1). -/
def RegularTMesh.numInteriorLEdges (T : RegularTMesh) : ℕ :=
  T.numHInteriorLEdges + T.numVInteriorLEdges
/-- Number of free vertices `V^+` in `T` (Table 1). -/
def RegularTMesh.numFreeVertices (T : RegularTMesh) : ℕ := T.freeVertices.card

private theorem list_filter_mem_length_of_nodup {α : Type*} [DecidableEq α] (L : List α)
    (hnd : L.Nodup) (S : Finset α) : (L.filter (· ∈ S)).length = (L.toFinset ∩ S).card := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd; simp only [List.filter_cons, List.toFinset_cons]
    by_cases ha : a ∈ S
    · simp only [ha, decide_true, ↓reduceIte, List.length_cons]
      rw [Finset.insert_inter_of_mem ha, Finset.card_insert_of_notMem (by simp [hnd.1]), ih hnd.2]
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte,
        Finset.insert_inter_of_notMem ha, ih hnd.2]

/-- Horizontal Table 1 grid identity `E^h + T^h = V + C^h` (`E^h = V + C^h - T^h`). -/
theorem RegularTMesh.numHEdges_add_numHInteriorLEdges (T : RegularTMesh) :
    T.numHEdges + T.numHInteriorLEdges = T.numIntVertices + T.numHCrossCuts := by
  have hEd : hEdges T.cells = T.hSegs.biUnion fun s ↦ s.edges.toFinset := by
    ext e; simp only [Finset.mem_biUnion, List.mem_toFinset]; refine ⟨T.exists_hSeg_of_hEdge, ?_⟩
    rintro ⟨s, hs, hes⟩; obtain ⟨e₀, he₀, rfl⟩ := mem_hSegs_iff.mp hs
    exact ((segFromStart_spec T (Finset.mem_filter.mp he₀).1).mem_edges e hes).1
  have hInt : T.interiorVertices =
      T.hSegs.biUnion fun s ↦ s.vertices.toFinset ∩ T.interiorVertices := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_inter, List.mem_toFinset]
    exact ⟨fun hv ↦ by
      obtain ⟨s, hs, hvs⟩ := T.exists_hSeg_of_interiorVertex hv; exact ⟨s, hs, hvs, hv⟩,
      fun ⟨_, _, _, hv⟩ ↦ hv⟩
  rw [RegularTMesh.numHEdges, hEd, Finset.card_biUnion fun s₁ hs₁ s₂ hs₂ hne ↦
      Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
        rw [List.mem_toFinset] at he₁ he₂
        obtain ⟨_, _, rfl⟩ := mem_hSegs_iff.mp hs₁; obtain ⟨_, _, rfl⟩ := mem_hSegs_iff.mp hs₂
        exact Finset.disjoint_left.mp (T.hSegs_disjoint_vertices hs₁ hs₂ hne)
          (List.mem_toFinset.mpr (mem_segFromStart_vertices_of_mem_edges _ he₁))
          (List.mem_toFinset.mpr (mem_segFromStart_vertices_of_mem_edges _ he₂)),
    RegularTMesh.numIntVertices, hInt, Finset.card_biUnion fun s₁ hs₁ s₂ hs₂ hne ↦
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        (T.hSegs_disjoint_vertices hs₁ hs₂ hne),
    RegularTMesh.numHInteriorLEdges, RegularTMesh.numHCrossCuts, RegularTMesh.hInteriorLEdges,
    RegularTMesh.hCrossCuts, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_; obtain ⟨e₀, he₀, rfl⟩ := mem_hSegs_iff.mp hs
  have ws := segFromStart_spec T (Finset.mem_filter.mp he₀).1
  rw [List.toFinset_card_of_nodup ws.nodup_edges]
  have hne := ws.ne_nil; have hmid := ws.mid_int; have hnd := ws.nodup_verts
  dsimp only [segFromStart, HSeg.leftEndpoint, HSeg.rightEndpoint] at hne hmid hnd ⊢
  rw [← list_filter_mem_length_of_nodup _ hnd T.interiorVertices]; set L := walkOf T e₀
  have hmap : L.map (fun a ↦ (a.x₁, e₀.y)) =
      L.dropLast.map (fun a ↦ (a.x₁, e₀.y)) ++ [((L.getLast hne).x₁, e₀.y)] := by
    conv_lhs => rw [(List.dropLast_append_getLast hne).symm]
    simp only [List.map_append, List.map_cons, List.map_nil]
  have hlen : (L.dropLast.map (fun a ↦ (a.x₁, e₀.y))).length + 1 = L.length := by
    rw [List.length_map, List.length_dropLast]; have := List.length_pos_of_ne_nil hne; omega
  have hl_m := (hEdge_ends_mem_vertices (Finset.mem_filter.mp he₀).1).1
  have hr_m : ((L.getLast hne).x₁, e₀.y) ∈ T.vertices := (ws.mem_edges _ (List.getLast_mem hne)).2 ▸
    (hEdge_ends_mem_vertices (ws.mem_edges _ (List.getLast_mem hne)).1).2
  have hsum : (((e₀.x₀, e₀.y) :: L.map (fun a ↦ (a.x₁, e₀.y))).filter
      (· ∈ T.interiorVertices)).length =
      (if (e₀.x₀, e₀.y) ∈ T.interiorVertices then 1 else 0) +
      (L.dropLast.map (fun a ↦ (a.x₁, e₀.y))).length +
      (if ((L.getLast hne).x₁, e₀.y) ∈ T.interiorVertices then 1 else 0) := by
    conv_lhs => rw [← List.singleton_append, hmap, List.filter_append, List.filter_append,
      List.filter_eq_self.mpr fun v hv ↦ decide_eq_true (hmid v hv),
      List.length_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]; split_ifs <;> simp; ring
  rw [hsum, ← hlen]; simp only [L, T.mem_boundaryVertices_iff, hl_m, hr_m, true_and]
  by_cases hl : (e₀.x₀, e₀.y) ∈ T.interiorVertices <;>
    by_cases hr : (((walkOf T e₀).getLast hne).x₁, e₀.y) ∈ T.interiorVertices <;>
    simp only [hl, hr, not_true_eq_false, not_false_eq_true, and_self, and_true, and_false,
      ↓reduceIte] <;> omega

private theorem card_vSegs_filter_eq (T : RegularTMesh) (P Q : ℝ × ℝ → Prop)
    [DecidablePred P] [DecidablePred Q] (hswap : ∀ w : ℝ × ℝ, P w ↔ Q w.swap) :
    (T.transpose.hSegs.filter (fun s ↦ P s.leftEndpoint ∧ P s.rightEndpoint)).card =
      (T.vSegs.filter (fun s ↦ Q s.botEndpoint ∧ Q s.topEndpoint)).card :=
  Finset.card_bij (fun s _ ↦ s.toVSeg)
    (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hs).1,
      (hswap _).mp (Finset.mem_filter.mp hs).2.1, (hswap _).mp (Finset.mem_filter.mp hs).2.2⟩)
    (fun _ _ _ _ h ↦ by simpa [toHSeg_toVSeg] using congrArg VSeg.toHSeg h) fun s hs ↦ by
      dsimp only [RegularTMesh.vSegs] at hs; rw [Finset.mem_filter, Finset.mem_image] at hs
      rcases hs with ⟨⟨t, ht, rfl⟩, hb, htop⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨ht, (hswap _).mpr hb, (hswap _).mpr htop⟩, rfl⟩

/-- Vertical Table 1 grid identity `E^v + T^v = V + C^v` (`E^v = V + C^v - T^v`). -/
theorem RegularTMesh.numVEdges_add_numVInteriorLEdges (T : RegularTMesh) :
    T.numVEdges + T.numVInteriorLEdges = T.numIntVertices + T.numVCrossCuts := by
  have h := T.transpose.numHEdges_add_numHInteriorLEdges
  have hEv : T.transpose.numHEdges = T.numVEdges := card_hEdges_transpose T.cells
  have hV : T.transpose.numIntVertices = T.numIntVertices := Finset.card_bij (fun v _ ↦ v.swap)
    (fun _ hv ↦ mem_interiorVertices_transpose.mp hv) (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
    (fun v hv ↦ ⟨v.swap, mem_interiorVertices_transpose.mpr hv, Prod.swap_swap v⟩)
  have hw_int (w : ℝ × ℝ) : w ∈ T.transpose.interiorVertices ↔ w.swap ∈ T.interiorVertices := by
    dsimp only [RegularTMesh.interiorVertices, RegularTMesh.transpose]
    simpa using (mem_interiorVertices_transpose (cells := T.cells) (v := w.swap))
  have hTv : T.transpose.numHInteriorLEdges = T.numVInteriorLEdges :=
    card_vSegs_filter_eq T _ _ hw_int
  have hCv : T.transpose.numHCrossCuts = T.numVCrossCuts :=
    card_vSegs_filter_eq T _ _ fun w ↦ by
      rw [T.transpose.mem_boundaryVertices_iff, T.mem_boundaryVertices_iff, hw_int,
        RegularTMesh.vertices, RegularTMesh.vertices, RegularTMesh.transpose,
        Finset.mem_biUnion, Finset.mem_biUnion]
      refine ⟨fun ⟨⟨c', hc', hw⟩, hnot⟩ ↦ ?_, fun ⟨⟨c, hc, hw⟩, hnot⟩ ↦ ?_⟩
      · rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
        exact ⟨⟨c, hc, swap_mem_transpose_corners_iff.mp hw⟩, hnot⟩
      · exact ⟨⟨c.transpose, Finset.mem_image_of_mem _ hc,
          swap_mem_transpose_corners_iff.mpr hw⟩, hnot⟩
  rwa [hEv, hTv, hV, hCv] at h

/-! ## Public Definitional & Segment-Chain API Lemmas -/

theorem RegularTMesh.domain_def (T : RegularTMesh) :
    T.domain = ⋃ c ∈ T.cells, c.closedRect := by rfl
@[simp, grind =] theorem RegularTMesh.mem_domain_iff {T : RegularTMesh}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ T.domain ↔ ∃ c ∈ T.cells, p ∈ c.closedRect := by
  rw [RegularTMesh.domain_def]; simp only [Set.mem_iUnion, exists_prop]
theorem RegularTMesh.openDomain_def (T : RegularTMesh) :
    (T.openDomain : Set (EuclideanSpace ℝ (Fin 2))) = interior T.domain := by rfl
@[simp, grind =] theorem RegularTMesh.mem_openDomain_iff {T : RegularTMesh}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ T.openDomain ↔ p ∈ interior T.domain := by rfl
theorem RegularTMesh.vertices_def (T : RegularTMesh) :
    T.vertices = T.cells.biUnion RectCell.corners := by rfl
@[simp, grind =] theorem RegularTMesh.mem_vertices_iff {T : RegularTMesh} {v : ℝ × ℝ} :
    v ∈ T.vertices ↔ ∃ c ∈ T.cells, v ∈ c.corners := by
  rw [RegularTMesh.vertices_def]; exact Finset.mem_biUnion

theorem HSeg.leftEndpoint_def (s : HSeg) : s.leftEndpoint = (s.x₀, s.y) := by rfl
theorem HSeg.rightEndpoint_def (s : HSeg) : s.rightEndpoint = (s.x₁, s.y) := by rfl
theorem VSeg.botEndpoint_def (s : VSeg) : s.botEndpoint = (s.x, s.y₀) := by rfl
theorem VSeg.topEndpoint_def (s : VSeg) : s.topEndpoint = (s.x, s.y₁) := by rfl

@[simp, grind =] theorem RegularTMesh.mem_hCrossCuts_iff {T : RegularTMesh} {s : HSeg} :
    s ∈ T.hCrossCuts ↔
      s ∈ T.hSegs ∧ s.leftEndpoint ∈ T.boundaryVertices ∧ s.rightEndpoint ∈ T.boundaryVertices := by
  exact Finset.mem_filter
@[simp, grind =] theorem RegularTMesh.mem_vCrossCuts_iff {T : RegularTMesh} {s : VSeg} :
    s ∈ T.vCrossCuts ↔
      s ∈ T.vSegs ∧ s.botEndpoint ∈ T.boundaryVertices ∧ s.topEndpoint ∈ T.boundaryVertices := by
  exact Finset.mem_filter
@[simp, grind =] theorem RegularTMesh.mem_hRays_iff {T : RegularTMesh} {s : HSeg} :
    s ∈ T.hRays ↔ s ∈ T.hSegs ∧
      ((s.leftEndpoint ∈ T.boundaryVertices ∧ s.rightEndpoint ∈ T.interiorVertices) ∨
       (s.leftEndpoint ∈ T.interiorVertices ∧ s.rightEndpoint ∈ T.boundaryVertices)) := by
  exact Finset.mem_filter
@[simp, grind =] theorem RegularTMesh.mem_vRays_iff {T : RegularTMesh} {s : VSeg} :
    s ∈ T.vRays ↔ s ∈ T.vSegs ∧
      ((s.botEndpoint ∈ T.boundaryVertices ∧ s.topEndpoint ∈ T.interiorVertices) ∨
       (s.botEndpoint ∈ T.interiorVertices ∧ s.topEndpoint ∈ T.boundaryVertices)) := by
  exact Finset.mem_filter
@[simp, grind =] theorem RegularTMesh.mem_hInteriorLEdges_iff {T : RegularTMesh} {s : HSeg} :
    s ∈ T.hInteriorLEdges ↔
      s ∈ T.hSegs ∧ s.leftEndpoint ∈ T.interiorVertices ∧ s.rightEndpoint ∈ T.interiorVertices := by
  exact Finset.mem_filter
@[simp, grind =] theorem RegularTMesh.mem_vInteriorLEdges_iff {T : RegularTMesh} {s : VSeg} :
    s ∈ T.vInteriorLEdges ↔
      s ∈ T.vSegs ∧ s.botEndpoint ∈ T.interiorVertices ∧ s.topEndpoint ∈ T.interiorVertices := by
  exact Finset.mem_filter

theorem RegularTMesh.isFreeVertex_iff {T : RegularTMesh} {v : ℝ × ℝ} :
    T.isFreeVertex v ↔ v ∈ T.interiorVertices ∧
      (∀ s ∈ T.hInteriorLEdges, v ∉ s.vertices) ∧
      (∀ s ∈ T.vInteriorLEdges, v ∉ s.vertices) := by rfl
theorem RegularTMesh.isMonoVertex_iff {T : RegularTMesh} {v : ℝ × ℝ} :
    T.isMonoVertex v ↔ v ∈ T.interiorVertices ∧
      (((∃ s ∈ T.hInteriorLEdges, v ∈ s.vertices) ∧ (∀ s ∈ T.vInteriorLEdges, v ∉ s.vertices)) ∨
       ((∀ s ∈ T.hInteriorLEdges, v ∉ s.vertices) ∧
        (∃ s ∈ T.vInteriorLEdges, v ∈ s.vertices))) := by
  rfl
@[simp, grind =] theorem RegularTMesh.mem_freeVertices_iff {T : RegularTMesh} {v : ℝ × ℝ} :
    v ∈ T.freeVertices ↔ T.isFreeVertex v := by
  exact ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨h.1, h⟩⟩
@[simp, grind =] theorem RegularTMesh.mem_monoVertices_iff {T : RegularTMesh} {v : ℝ × ℝ} :
    v ∈ T.monoVertices ↔ T.isMonoVertex v := by
  exact ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨h.1, h⟩⟩

theorem RegularTMesh.numFaces_def (T : RegularTMesh) : T.numFaces = T.cells.card := by rfl
theorem RegularTMesh.numHEdges_def (T : RegularTMesh) : T.numHEdges = (hEdges T.cells).card := by
  rfl
theorem RegularTMesh.numVEdges_def (T : RegularTMesh) : T.numVEdges = (vEdges T.cells).card := by
  rfl
theorem RegularTMesh.numIntVertices_def (T : RegularTMesh) :
    T.numIntVertices = T.interiorVertices.card := by rfl
theorem RegularTMesh.numHCrossCuts_def (T : RegularTMesh) :
    T.numHCrossCuts = T.hCrossCuts.card := by rfl
theorem RegularTMesh.numVCrossCuts_def (T : RegularTMesh) :
    T.numVCrossCuts = T.vCrossCuts.card := by rfl
theorem RegularTMesh.numHInteriorLEdges_def (T : RegularTMesh) :
    T.numHInteriorLEdges = T.hInteriorLEdges.card := by rfl
theorem RegularTMesh.numVInteriorLEdges_def (T : RegularTMesh) :
    T.numVInteriorLEdges = T.vInteriorLEdges.card := by rfl
theorem RegularTMesh.numInteriorLEdges_def (T : RegularTMesh) :
    T.numInteriorLEdges = T.numHInteriorLEdges + T.numVInteriorLEdges := by rfl
theorem RegularTMesh.numFreeVertices_def (T : RegularTMesh) :
    T.numFreeVertices = T.freeVertices.card := by rfl

private theorem walkRight_chain (T : RegularTMesh) :
    ∀ (n : ℕ) (e : HEdge) (i : ℕ) (hi : i + 1 < (walkRight T n e).length),
      ((walkRight T n e)[i]).x₁ = ((walkRight T n e)[i + 1]).x₀ := by
  intro n; induction n with
  | zero => intro _ i hi; simp [walkRight] at hi
  | succ n ih =>
    intro e i hi; cases hnext : nextHEdge T e with
    | none => simp [walkRight, hnext] at hi
    | some e₁ =>
      obtain ⟨_, _, hx₁⟩ := nextHEdge_eq_some_iff.mp hnext
      cases i with
      | zero =>
        simp only [walkRight, hnext, List.getElem_cons_zero, List.getElem_cons_succ]
        have h0 : (walkRight T n e₁)[0]'(List.length_pos_of_ne_nil (walkRight_ne_nil T n e₁)) =
            (walkRight T n e₁).head (walkRight_ne_nil T n e₁) :=
          (List.head_eq_getElem_zero (walkRight_ne_nil T n e₁)).symm
        rw [h0, walkRight_head]; exact hx₁.symm
      | succ i =>
        simp only [walkRight, hnext, List.length_cons] at hi ⊢
        exact ih e₁ i (by omega)

/-- Structural specification of any maximal horizontal interior segment `s ∈ T.hSegs`. -/
theorem RegularTMesh.hSeg_spec {T : RegularTMesh} {s : HSeg} (hs : s ∈ T.hSegs) :
    s.edges ≠ [] ∧ s.edges.Nodup ∧ s.vertices.Nodup ∧
    (∀ e ∈ s.edges, e ∈ hEdges T.cells ∧ e.y = s.y) ∧
    s.vertices = (s.x₀, s.y) :: s.edges.map (fun e ↦ (e.x₁, s.y)) ∧
    s.leftEndpoint ∈ T.vertices ∧ s.rightEndpoint ∈ T.vertices ∧
    (∀ v ∈ s.vertices, v.2 = s.y ∧ v ∈ T.vertices) ∧
    (∀ v ∈ s.vertices, v ≠ s.leftEndpoint → v ≠ s.rightEndpoint → v ∈ T.interiorVertices) ∧
    (∀ i (hi : i + 1 < s.edges.length), (s.edges[i]).x₁ = (s.edges[i + 1]).x₀) ∧
    (∀ h : s.edges ≠ [], (s.edges.head h).x₀ = s.x₀) ∧
    (∀ h : s.edges ≠ [], (s.edges.getLast h).x₁ = s.x₁) := by
  obtain ⟨e₀, he₀, rfl⟩ := mem_hSegs_iff.mp hs
  have he₀_m := (Finset.mem_filter.mp he₀).1
  have ws := segFromStart_spec T he₀_m
  have hl_v := (hEdge_ends_mem_vertices he₀_m).1
  have hr_v : (((walkOf T e₀).getLast ws.ne_nil).x₁, e₀.y) ∈ T.vertices :=
    (ws.mem_edges _ (List.getLast_mem ws.ne_nil)).2 ▸
      (hEdge_ends_mem_vertices (ws.mem_edges _ (List.getLast_mem ws.ne_nil)).1).2
  refine ⟨ws.ne_nil, ws.nodup_edges, ws.nodup_verts, ws.mem_edges, rfl, hl_v, hr_v, ?_, ?_,
    fun i hi ↦ walkRight_chain T (hEdges T.cells).card e₀ i hi,
    fun _ ↦ by dsimp [segFromStart, walkOf]; rw [walkRight_head], fun _ ↦ rfl⟩
  · intro v hv; simp only [segFromStart, List.mem_cons, List.mem_map] at hv
    rcases hv with rfl | ⟨e, he, rfl⟩
    · exact ⟨rfl, hl_v⟩
    · have hep := ws.mem_edges e he
      exact ⟨rfl, hep.2 ▸ (hEdge_ends_mem_vertices hep.1).2⟩
  · intro v hv hneL hneR
    dsimp only [segFromStart, HSeg.leftEndpoint, HSeg.rightEndpoint] at hv hneL hneR
    have hv' : v ∈ [(e₀.x₀, e₀.y)] ++ (walkOf T e₀).map (fun a ↦ (a.x₁, e₀.y)) := by
      simpa using hv
    have hne_w : walkOf T e₀ ≠ [] := ws.ne_nil
    rw [← List.dropLast_append_getLast hne_w, List.map_append, List.map_singleton,
      ← List.append_assoc, List.mem_append, List.mem_singleton] at hv'
    rcases hv' with hv'' | rfl
    · rw [List.mem_append, List.mem_singleton] at hv''
      rcases hv'' with rfl | hv'''
      · exact (hneL rfl).elim
      · exact ws.mid_int v hv'''
    · exact (hneR rfl).elim

/-- Every vertical interior edge belongs to some maximal vertical interior segment. -/
theorem RegularTMesh.exists_vSeg_of_vEdge {T : RegularTMesh} {e : VEdge} (he : e ∈ vEdges T.cells) :
    ∃ s ∈ T.vSegs, e ∈ s.edges := by
  have he' : e.toHEdge ∈ hEdges T.transpose.cells :=
    mem_hEdges_iff.mpr ⟨Finset.mem_image_of_mem _ (mem_vEdges_iff.mp he).1,
      Finset.mem_image_of_mem _ (mem_vEdges_iff.mp he).2⟩
  obtain ⟨t, ht, het⟩ := T.transpose.exists_hSeg_of_hEdge he'
  refine ⟨t.toVSeg, Finset.mem_image_of_mem _ ht, ?_⟩
  have heq : e.toHEdge.toVEdge = e := VEdge.ext_cells rfl rfl
  exact heq ▸ List.mem_map_of_mem het

/-- Structural specification of any maximal vertical interior segment `s ∈ T.vSegs`. -/
theorem RegularTMesh.vSeg_spec {T : RegularTMesh} {s : VSeg} (hs : s ∈ T.vSegs) :
    s.edges ≠ [] ∧ s.edges.Nodup ∧ s.vertices.Nodup ∧
    (∀ e ∈ s.edges, e ∈ vEdges T.cells ∧ e.x = s.x) ∧
    s.vertices = (s.x, s.y₀) :: s.edges.map (fun e ↦ (s.x, e.y₁)) ∧
    s.botEndpoint ∈ T.vertices ∧ s.topEndpoint ∈ T.vertices ∧
    (∀ v ∈ s.vertices, v.1 = s.x ∧ v ∈ T.vertices) ∧
    (∀ v ∈ s.vertices, v ≠ s.botEndpoint → v ≠ s.topEndpoint → v ∈ T.interiorVertices) ∧
    (∀ i (hi : i + 1 < s.edges.length), (s.edges[i]).y₁ = (s.edges[i + 1]).y₀) ∧
    (∀ h : s.edges ≠ [], (s.edges.head h).y₀ = s.y₀) ∧
    (∀ h : s.edges ≠ [], (s.edges.getLast h).y₁ = s.y₁) := by
  rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
  obtain ⟨hne, hnd_e, hnd_v, hmem_e, hv_eq, hL, hR, hall, hmid, hch, hhead, hlast⟩ :=
    T.transpose.hSeg_spec ht
  have hw_int (w : ℝ × ℝ) : w ∈ T.transpose.interiorVertices ↔ w.swap ∈ T.interiorVertices := by
    dsimp only [RegularTMesh.interiorVertices, RegularTMesh.transpose]
    simpa using (mem_interiorVertices_transpose (cells := T.cells) (v := w.swap))
  have hw_vert (w : ℝ × ℝ) : w ∈ T.transpose.vertices ↔ w.swap ∈ T.vertices := by
    rw [T.transpose.mem_vertices_iff, T.mem_vertices_iff]; constructor
    · rintro ⟨c', hc', hw⟩; rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
      exact ⟨c, hc, swap_mem_transpose_corners_iff.mp hw⟩
    · rintro ⟨c, hc, hw⟩
      exact ⟨c.transpose, Finset.mem_image_of_mem _ hc, swap_mem_transpose_corners_iff.mpr hw⟩
  refine ⟨by simpa [HSeg.toVSeg] using hne,
    hnd_e.map fun a b hab ↦ HEdge.ext_cells
      (RectCell.transpose_injective (congrArg VEdge.leftCell hab))
      (RectCell.transpose_injective (congrArg VEdge.rightCell hab)),
    hnd_v.map (fun _ _ ↦ Prod.swap_inj.mp), ?_, ?_,
    (hw_vert _).mp hL, (hw_vert _).mp hR, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; rcases List.mem_map.mp he with ⟨a, ha, rfl⟩
    obtain ⟨ha_m, ha_y⟩ := hmem_e a ha
    refine ⟨mem_vEdges_iff.mpr ⟨?_, ?_⟩, ha_y⟩
    · simpa [HEdge.toVEdge] using mem_image_transpose_iff.mp (mem_hEdges_iff.mp ha_m).1
    · simpa [HEdge.toVEdge] using mem_image_transpose_iff.mp (mem_hEdges_iff.mp ha_m).2
  · dsimp only [HSeg.toVSeg]; rw [hv_eq]
    simp only [List.map_cons, List.map_map, Prod.swap_prod_mk, Function.comp_def, HEdge.toVEdge]
  · intro v hv; rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
    exact ⟨(hall w hw).1, (hw_vert w).mp (hall w hw).2⟩
  · intro v hv hneB hneT; rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
    exact (hw_int w).mp (hmid w hw
      (fun h ↦ hneB (congrArg Prod.swap h)) (fun h ↦ hneT (congrArg Prod.swap h)))
  · intro i hi; simp only [HSeg.toVSeg, List.length_map] at hi
    simpa [HSeg.toVSeg, HEdge.toVEdge] using hch i hi
  · intro h; simp only [HSeg.toVSeg] at h ⊢; rw [List.head_map]; exact hhead _
  · intro h; simp only [HSeg.toVSeg] at h ⊢; rw [List.getLast_map]; exact hlast _

/-- Every vertex of a horizontal interior `l`-edge is an interior non-free vertex. -/
theorem RegularTMesh.mem_interiorVertices_of_mem_hInteriorLEdges {T : RegularTMesh} {s : HSeg}
    (hs : s ∈ T.hInteriorLEdges) {v : ℝ × ℝ} (hv : v ∈ s.vertices) :
    v ∈ T.interiorVertices ∧ v ∉ T.freeVertices := by
  obtain ⟨hs', hL, hR⟩ := T.mem_hInteriorLEdges_iff.mp hs
  have hint : v ∈ T.interiorVertices := by
    by_cases h1 : v = s.leftEndpoint
    · exact h1 ▸ hL
    · by_cases h2 : v = s.rightEndpoint
      · exact h2 ▸ hR
      · exact (T.hSeg_spec hs').2.2.2.2.2.2.2.2.1 v hv h1 h2
  refine ⟨hint, fun hfree ↦ ?_⟩
  exact (T.isFreeVertex_iff.mp (T.mem_freeVertices_iff.mp hfree)).2.1 s hs hv

/-- Every vertex of a vertical interior `l`-edge is an interior non-free vertex. -/
theorem RegularTMesh.mem_interiorVertices_of_mem_vInteriorLEdges {T : RegularTMesh} {s : VSeg}
    (hs : s ∈ T.vInteriorLEdges) {v : ℝ × ℝ} (hv : v ∈ s.vertices) :
    v ∈ T.interiorVertices ∧ v ∉ T.freeVertices := by
  obtain ⟨hs', hB, hT⟩ := T.mem_vInteriorLEdges_iff.mp hs
  have hint : v ∈ T.interiorVertices := by
    by_cases h1 : v = s.botEndpoint
    · exact h1 ▸ hB
    · by_cases h2 : v = s.topEndpoint
      · exact h2 ▸ hT
      · exact (T.vSeg_spec hs').2.2.2.2.2.2.2.2.1 v hv h1 h2
  refine ⟨hint, fun hfree ↦ ?_⟩
  exact (T.isFreeVertex_iff.mp (T.mem_freeVertices_iff.mp hfree)).2.2 s hs hv

end Papers.arxiv_1210_5312
end

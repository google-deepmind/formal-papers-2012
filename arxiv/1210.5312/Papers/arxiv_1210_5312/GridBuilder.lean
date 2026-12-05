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

public import Papers.arxiv_1210_5312.BiDegreePoly
public import Papers.arxiv_1210_5312.ConformalityMatrix
public import Papers.arxiv_1210_5312.TMesh

import all Papers.arxiv_1210_5312.TMesh
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Grid-Indexed Regular T-Mesh Constructor and Computable Combinatorial Checkers

Provides a parametric combinatorial builder `mkGridTMesh` constructing `RegularTMesh` instances on
arbitrary strictly increasing knot vectors `s, t : Fin m → ℝ`, together with exact pullback lemmas
transferring vertices, interior edges, maximal interior segments (`l`-edges), cross-cuts, free
vertices, and mono-vertices back to finite `Fin m` data, and a `CheckedGrid` interface driven by
computable `Bool` checkers.
-/

public section
noncomputable section
namespace Papers.arxiv_1210_5312
open scoped BigOperators
/-- Classical decidability of propositions inside `GridBuilder`. -/
local instance (priority := low) instPropDecidableGB (p : Prop) : Decidable p := Classical.dec p

/-! ### 1. Grid Boxes, Combinatorial Predicates, and `mkGridTMesh` -/

/-- Axis-aligned grid-indexed rectangular cell `[i₀, i₁] × [j₀, j₁]` in `Fin m × Fin m`. -/
@[ext] structure GridBox (m : ℕ) where
  /-- Left x-grid index. -/
  i₀ : Fin m
  /-- Right x-grid index. -/
  i₁ : Fin m
  /-- Bottom y-grid index. -/
  j₀ : Fin m
  /-- Top y-grid index. -/
  j₁ : Fin m
  hi : i₀ < i₁
  hj : j₀ < j₁
  deriving DecidableEq
/-- Reflection `(i, j) ↦ (j, i)` of a grid box across the main diagonal. -/
@[expose] def GridBox.transpose {m : ℕ} (b : GridBox m) : GridBox m :=
  ⟨b.j₀, b.j₁, b.i₀, b.i₁, b.hj, b.hi⟩
@[simp, grind =] theorem GridBox.transpose_transpose {m : ℕ} (b : GridBox m) :
    b.transpose.transpose = b := by rfl
theorem GridBox.transpose_injective {m : ℕ} : Function.Injective (GridBox.transpose (m := m)) :=
  fun _ _ h ↦ by simpa using congrArg GridBox.transpose h
/-- Realize a grid box on strictly increasing knot vectors `s, t : Fin m → ℝ`. -/
def GridBox.toRectCell {m : ℕ} (s t : Fin m → ℝ) (hs : StrictMono s) (ht : StrictMono t)
    (b : GridBox m) : RectCell where
  x₀ := s b.i₀; x₁ := s b.i₁; y₀ := t b.j₀; y₁ := t b.j₁; hx := hs b.hi; hy := ht b.hj
@[simp, grind =] theorem GridBox.toRectCell_x₀ {m : ℕ} (s t : Fin m → ℝ) (hs : StrictMono s)
    (ht : StrictMono t) (b : GridBox m) : (b.toRectCell s t hs ht).x₀ = s b.i₀ := by rfl
@[simp, grind =] theorem GridBox.toRectCell_x₁ {m : ℕ} (s t : Fin m → ℝ) (hs : StrictMono s)
    (ht : StrictMono t) (b : GridBox m) : (b.toRectCell s t hs ht).x₁ = s b.i₁ := by rfl
@[simp, grind =] theorem GridBox.toRectCell_y₀ {m : ℕ} (s t : Fin m → ℝ) (hs : StrictMono s)
    (ht : StrictMono t) (b : GridBox m) : (b.toRectCell s t hs ht).y₀ = t b.j₀ := by rfl
@[simp, grind =] theorem GridBox.toRectCell_y₁ {m : ℕ} (s t : Fin m → ℝ) (hs : StrictMono s)
    (ht : StrictMono t) (b : GridBox m) : (b.toRectCell s t hs ht).y₁ = t b.j₁ := by rfl
theorem GridBox.toRectCell_injective {m : ℕ} (s t : Fin m → ℝ) (hs : StrictMono s)
    (ht : StrictMono t) : Function.Injective (GridBox.toRectCell s t hs ht) := fun _ _ h ↦
  GridBox.ext (hs.injective (congrArg RectCell.x₀ h)) (hs.injective (congrArg RectCell.x₁ h))
    (ht.injective (congrArg RectCell.y₀ h)) (ht.injective (congrArg RectCell.y₁ h))
/-- Realize a grid vertex index `(i, j) : Fin m × Fin m` as `(s i, t j) : ℝ × ℝ`. -/
def gridPt {m : ℕ} (s t : Fin m → ℝ) (p : Fin m × Fin m) : ℝ × ℝ := (s p.1, t p.2)
@[simp, grind =] theorem gridPt_apply {m : ℕ} (s t : Fin m → ℝ) (p : Fin m × Fin m) :
    gridPt s t p = (s p.1, t p.2) := by rfl
theorem gridPt_injective {m : ℕ} {s t : Fin m → ℝ} (hs : StrictMono s) (ht : StrictMono t) :
    Function.Injective (gridPt s t) := fun _ _ h ↦
  Prod.ext (hs.injective (congrArg Prod.fst h)) (ht.injective (congrArg Prod.snd h))
/-- The four grid corner vertices of a grid box. -/
def GridBox.corners {m : ℕ} (b : GridBox m) : Finset (Fin m × Fin m) :=
  {(b.i₀, b.j₀), (b.i₁, b.j₀), (b.i₀, b.j₁), (b.i₁, b.j₁)}
@[simp, grind =] theorem GridBox.mem_corners_iff {m : ℕ} {b : GridBox m} {p : Fin m × Fin m} :
    p ∈ b.corners ↔ (p.1 = b.i₀ ∨ p.1 = b.i₁) ∧ (p.2 = b.j₀ ∨ p.2 = b.j₁) := by
  simp only [GridBox.corners, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; grind

section GridPreds
variable {m : ℕ}
/-- Pairwise disjointness of open interiors of grid boxes. -/
def gridDisjointOpen (B : Finset (GridBox m)) : Prop :=
  ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ →
    min b₁.i₁ b₂.i₁ ≤ max b₁.i₀ b₂.i₀ ∨ min b₁.j₁ b₂.j₁ ≤ max b₁.j₀ b₂.j₀
/-- Grid box `b` covers the northeast quadrant around `p`. -/
def gridCoversNE (b : GridBox m) (p : Fin m × Fin m) : Prop :=
  b.i₀ ≤ p.1 ∧ p.1 < b.i₁ ∧ b.j₀ ≤ p.2 ∧ p.2 < b.j₁
/-- Grid box `b` covers the northwest quadrant around `p`. -/
def gridCoversNW (b : GridBox m) (p : Fin m × Fin m) : Prop :=
  b.i₀ < p.1 ∧ p.1 ≤ b.i₁ ∧ b.j₀ ≤ p.2 ∧ p.2 < b.j₁
/-- Grid box `b` covers the southwest quadrant around `p`. -/
def gridCoversSW (b : GridBox m) (p : Fin m × Fin m) : Prop :=
  b.i₀ < p.1 ∧ p.1 ≤ b.i₁ ∧ b.j₀ < p.2 ∧ p.2 ≤ b.j₁
/-- Grid box `b` covers the southeast quadrant around `p`. -/
def gridCoversSE (b : GridBox m) (p : Fin m × Fin m) : Prop :=
  b.i₀ ≤ p.1 ∧ p.1 < b.i₁ ∧ b.j₀ < p.2 ∧ p.2 ≤ b.j₁
/-- Some grid box in `B` covers the northeast quadrant around `p`. -/
def gridHasNE (B : Finset (GridBox m)) (p : Fin m × Fin m) : Prop := ∃ b ∈ B, gridCoversNE b p
/-- Some grid box in `B` covers the northwest quadrant around `p`. -/
def gridHasNW (B : Finset (GridBox m)) (p : Fin m × Fin m) : Prop := ∃ b ∈ B, gridCoversNW b p
/-- Some grid box in `B` covers the southwest quadrant around `p`. -/
def gridHasSW (B : Finset (GridBox m)) (p : Fin m × Fin m) : Prop := ∃ b ∈ B, gridCoversSW b p
/-- Some grid box in `B` covers the southeast quadrant around `p`. -/
def gridHasSE (B : Finset (GridBox m)) (p : Fin m × Fin m) : Prop := ∃ b ∈ B, gridCoversSE b p
/-- All grid corner vertices of `B`. -/
def gridVerts (B : Finset (GridBox m)) : Finset (Fin m × Fin m) := B.biUnion GridBox.corners
/-- Interior grid vertices of `B` (covered in all four quadrants). -/
def gridIntVerts (B : Finset (GridBox m)) : Finset (Fin m × Fin m) :=
  (gridVerts B).filter fun p ↦ gridHasNE B p ∧ gridHasNW B p ∧ gridHasSW B p ∧ gridHasSE B p
/-- Boundary grid vertices of `B`. -/
def gridBdryVerts (B : Finset (GridBox m)) : Finset (Fin m × Fin m) := gridVerts B \ gridIntVerts B
/-- Combinatorial regular-vertex (no pinch-point) condition on `B`. -/
def gridRegularVertices (B : Finset (GridBox m)) : Prop :=
  ∀ p ∈ gridVerts B, ¬(gridHasNE B p ∧ gridHasSW B p ∧ ¬gridHasNW B p ∧ ¬gridHasSE B p) ∧
    ¬(gridHasNW B p ∧ gridHasSE B p ∧ ¬gridHasNE B p ∧ ¬gridHasSW B p)
/-- Combinatorial horizontal interior edges `(bot, top)` of `B`. -/
def gridHEdges (B : Finset (GridBox m)) : Finset (GridBox m × GridBox m) :=
  (B ×ˢ B).filter fun p ↦ p.1.j₁ = p.2.j₀ ∧ max p.1.i₀ p.2.i₀ < min p.1.i₁ p.2.i₁
/-- Combinatorial vertical interior edges `(left, right)` of `B`. -/
def gridVEdges (B : Finset (GridBox m)) : Finset (GridBox m × GridBox m) :=
  (B ×ˢ B).filter fun p ↦ p.1.i₁ = p.2.i₀ ∧ max p.1.j₀ p.2.j₀ < min p.1.j₁ p.2.j₁
/-- Dual adjacency of two grid boxes across a shared combinatorial interior edge. -/
def gridDualAdj (B : Finset (GridBox m)) (b₁ b₂ : GridBox m) : Prop :=
  (b₁, b₂) ∈ gridHEdges B ∨ (b₂, b₁) ∈ gridHEdges B ∨
    (b₁, b₂) ∈ gridVEdges B ∨ (b₂, b₁) ∈ gridVEdges B
/-- Combinatorial dual-graph connectivity of `B`. -/
def gridDualConnected (B : Finset (GridBox m)) : Prop :=
  ∀ b₁ ∈ B, ∀ b₂ ∈ B, Relation.ReflTransGen (gridDualAdj B) b₁ b₂
/-- Combinatorial Euler characteristic formula `F + V = E^h + E^v + 1` (no holes). -/
def gridEulerFormula (B : Finset (GridBox m)) : Prop :=
  B.card + (gridIntVerts B).card = (gridHEdges B).card + (gridVEdges B).card + 1
end GridPreds

private lemma filter_image_eq_image_filter {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) (P : β → Prop) (Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ a ∈ S, P (f a) ↔ Q a) : (S.image f).filter P = (S.filter Q).image f := by
  ext; simp only [Finset.mem_filter, Finset.mem_image]
  exact ⟨fun ⟨⟨a, ha, he⟩, hP⟩ ↦ ⟨a, ⟨ha, (hPQ a ha).mp (he ▸ hP)⟩, he⟩,
    fun ⟨a, ⟨ha, hQ⟩, he⟩ ↦ ⟨⟨a, ha, he⟩, he ▸ (hPQ a ha).mpr hQ⟩⟩
private lemma image_sdiff_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (A B : Finset α) : A.image f \ B.image f = (A \ B).image f := by
  ext; simp only [Finset.mem_sdiff, Finset.mem_image]
  exact ⟨fun ⟨⟨a, ha, he⟩, hnb⟩ ↦ ⟨a, ⟨ha, fun hb ↦ hnb ⟨a, hb, he⟩⟩, he⟩,
    fun ⟨a, ⟨ha, hnb⟩, he⟩ ↦ ⟨⟨a, ha, he⟩, fun ⟨_, hb, h⟩ ↦ hnb (hf (h.trans he.symm) ▸ hb)⟩⟩
private lemma mem_image_iff_of_inj {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {S : Finset α} {a : α} : f a ∈ S.image f ↔ a ∈ S :=
  ⟨fun h ↦ let ⟨_, ha', heq⟩ := Finset.mem_image.mp h; hf heq ▸ ha', Finset.mem_image_of_mem _⟩
private lemma has_image_toRectCell_iff {m : ℕ} {B : Finset (GridBox m)} {s t : Fin m → ℝ}
    (hs : StrictMono s) (ht : StrictMono t) (p : Fin m × Fin m) :
    (hasNE (B.image (GridBox.toRectCell s t hs ht)) (gridPt s t p) ↔ gridHasNE B p) ∧
    (hasNW (B.image (GridBox.toRectCell s t hs ht)) (gridPt s t p) ↔ gridHasNW B p) ∧
    (hasSW (B.image (GridBox.toRectCell s t hs ht)) (gridPt s t p) ↔ gridHasSW B p) ∧
    (hasSE (B.image (GridBox.toRectCell s t hs ht)) (gridPt s t p) ↔ gridHasSE B p) := by
  have aux {P : RectCell → ℝ × ℝ → Prop} {Q : GridBox m → Fin m × Fin m → Prop}
      (h : ∀ b, P (b.toRectCell s t hs ht) (gridPt s t p) ↔ Q b p) :
      (∃ c ∈ B.image (GridBox.toRectCell s t hs ht), P c (gridPt s t p)) ↔ ∃ b ∈ B, Q b p :=
    ⟨fun ⟨_, hc, hP⟩ ↦ let ⟨b, hb, he⟩ := Finset.mem_image.mp hc; ⟨b, hb, (h b).mp (he ▸ hP)⟩,
     fun ⟨b, hb, hQ⟩ ↦ ⟨_, Finset.mem_image_of_mem _ hb, (h b).mpr hQ⟩⟩
  have c4 {a b c d a' b' c' d' : Prop} (h1 : a ↔ a') (h2 : b ↔ b') (h3 : c ↔ c') (h4 : d ↔ d') :=
    and_congr h1 (and_congr h2 (and_congr h3 h4))
  exact ⟨aux fun _ ↦ c4 hs.le_iff_le hs.lt_iff_lt ht.le_iff_le ht.lt_iff_lt,
    aux fun _ ↦ c4 hs.lt_iff_lt hs.le_iff_le ht.le_iff_le ht.lt_iff_lt,
    aux fun _ ↦ c4 hs.lt_iff_lt hs.le_iff_le ht.lt_iff_lt ht.le_iff_le,
    aux fun _ ↦ c4 hs.le_iff_le hs.lt_iff_lt ht.lt_iff_lt ht.le_iff_le⟩
private lemma biUnion_corners_image {m : ℕ} (B : Finset (GridBox m)) (s t : Fin m → ℝ)
    (hs : StrictMono s) (ht : StrictMono t) :
    (B.image (GridBox.toRectCell s t hs ht)).biUnion RectCell.corners =
      (gridVerts B).image (gridPt s t) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_biUnion, Finset.mem_image, gridVerts, RectCell.mem_corners_iff,
    GridBox.mem_corners_iff, gridPt_apply, Prod.ext_iff]
  refine ⟨fun ⟨_, ⟨b, hb, rfl⟩, hx, hy⟩ ↦ ?_, fun ⟨_, ⟨b, hb, hx, hy⟩, h1, h2⟩ ↦
    ⟨_, ⟨b, hb, rfl⟩, by rcases hx with h | h <;> simp [← h1, h],
      by rcases hy with h | h <;> simp [← h2, h]⟩⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact ⟨(b.i₀, b.j₀), ⟨b, hb, Or.inl rfl, Or.inl rfl⟩, rfl, rfl⟩
  · exact ⟨(b.i₀, b.j₁), ⟨b, hb, Or.inl rfl, Or.inr rfl⟩, rfl, rfl⟩
  · exact ⟨(b.i₁, b.j₀), ⟨b, hb, Or.inr rfl, Or.inl rfl⟩, rfl, rfl⟩
  · exact ⟨(b.i₁, b.j₁), ⟨b, hb, Or.inr rfl, Or.inr rfl⟩, rfl, rfl⟩
private lemma interiorVertices_image {m : ℕ} (B : Finset (GridBox m)) (s t : Fin m → ℝ)
    (hs : StrictMono s) (ht : StrictMono t) :
    interiorVertices (B.image (GridBox.toRectCell s t hs ht)) =
      (gridIntVerts B).image (gridPt s t) := by
  change ((B.image (GridBox.toRectCell s t hs ht)).biUnion RectCell.corners).filter _ = _
  rw [biUnion_corners_image]; refine filter_image_eq_image_filter _ _ _ _ fun p _ ↦ ?_
  have hh := has_image_toRectCell_iff (B := B) hs ht p; rw [hh.1, hh.2.1, hh.2.2.1, hh.2.2.2]

/-- Combinatorial horizontal interior edge with proof of vertical tangency and x-overlap. -/
@[ext] structure GridHEdge (m : ℕ) where
  /-- Bottom grid box. -/
  bot : GridBox m
  /-- Top grid box. -/
  top : GridBox m
  hj : bot.j₁ = top.j₀
  hi : max bot.i₀ top.i₀ < min bot.i₁ top.i₁
  deriving DecidableEq
/-- Common y-index of a combinatorial horizontal edge. -/
@[expose] def GridHEdge.y {m : ℕ} (e : GridHEdge m) : Fin m := e.bot.j₁
/-- Left x-index of a combinatorial horizontal edge. -/
@[expose] def GridHEdge.x₀ {m : ℕ} (e : GridHEdge m) : Fin m := max e.bot.i₀ e.top.i₀
/-- Right x-index of a combinatorial horizontal edge. -/
@[expose] def GridHEdge.x₁ {m : ℕ} (e : GridHEdge m) : Fin m := min e.bot.i₁ e.top.i₁
/-- Realize a combinatorial horizontal edge as an `HEdge` on knots `s, t`. -/
def GridHEdge.toHEdge {m : ℕ} (s t : Fin m → ℝ) (hs : StrictMono s) (ht : StrictMono t)
    (e : GridHEdge m) : HEdge where
  y := t e.bot.j₁; x₀ := s (max e.bot.i₀ e.top.i₀); x₁ := s (min e.bot.i₁ e.top.i₁)
  hx := hs e.hi; botCell := e.bot.toRectCell s t hs ht; topCell := e.top.toRectCell s t hs ht
  botCell_y₁ := rfl; topCell_y₀ := congrArg t e.hj.symm
  x₀_eq := hs.monotone.map_max; x₁_eq := hs.monotone.map_min
theorem GridHEdge.toHEdge_injective {m : ℕ} (s t : Fin m → ℝ) (hs : StrictMono s)
    (ht : StrictMono t) : Function.Injective (GridHEdge.toHEdge s t hs ht) := fun _ _ h ↦
  GridHEdge.ext (GridBox.toRectCell_injective s t hs ht (congrArg HEdge.botCell h))
    (GridBox.toRectCell_injective s t hs ht (congrArg HEdge.topCell h))

section EdgeHelpers
variable {m : ℕ} {s t : Fin m → ℝ} (hs : StrictMono s) (ht : StrictMono t)
private lemma pullback_hEdge {B : Finset (GridBox m)} {e : HEdge}
    (he : e ∈ hEdges (B.image (GridBox.toRectCell s t hs ht))) :
    ∃ p ∈ gridHEdges B, e.botCell = p.1.toRectCell s t hs ht ∧
      e.topCell = p.2.toRectCell s t hs ht ∧ e.y = t p.1.j₁ ∧
      e.x₀ = s (max p.1.i₀ p.2.i₀) ∧ e.x₁ = s (min p.1.i₁ p.2.i₁) := by
  obtain ⟨hb, htop⟩ := mem_hEdges_iff.mp he
  obtain ⟨b₁, hb₁, h1⟩ := Finset.mem_image.mp hb; obtain ⟨b₂, hb₂, h2⟩ := Finset.mem_image.mp htop
  have hy : e.y = t b₁.j₁ := by rw [← e.botCell_y₁, ← h1]; rfl
  have hx0 : e.x₀ = s (max b₁.i₀ b₂.i₀) := by simp [e.x₀_eq, ← h1, ← h2, hs.monotone.map_max]
  have hx1 : e.x₁ = s (min b₁.i₁ b₂.i₁) := by simp [e.x₁_eq, ← h1, ← h2, hs.monotone.map_min]
  exact ⟨(b₁, b₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb₁, hb₂⟩,
    ht.injective (by rw [← hy, ← e.topCell_y₀, ← h2]; rfl),
    hs.lt_iff_lt.mp (hx0 ▸ hx1 ▸ e.hx)⟩, h1.symm, h2.symm, hy, hx0, hx1⟩
private lemma card_hEdges_image (B : Finset (GridBox m)) (s t : Fin m → ℝ)
    (hs : StrictMono s) (ht : StrictMono t) :
    (hEdges (B.image (GridBox.toRectCell s t hs ht))).card = (gridHEdges B).card := by
  symm
  refine Finset.card_bij (fun p hp ↦ (⟨p.1, p.2, (Finset.mem_filter.mp hp).2.1,
    (Finset.mem_filter.mp hp).2.2⟩ : GridHEdge m).toHEdge s t hs ht) ?_ ?_ ?_
  · intro p hp
    have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact mem_hEdges_iff.mpr ⟨Finset.mem_image_of_mem _ hm.1, Finset.mem_image_of_mem _ hm.2⟩
  · intro p₁ hp₁ p₂ hp₂ h
    have he := GridHEdge.toHEdge_injective s t hs ht h
    exact Prod.ext (congrArg GridHEdge.bot he) (congrArg GridHEdge.top he)
  · intro e he
    obtain ⟨p, hp, h1, h2, _⟩ := pullback_hEdge hs ht he
    exact ⟨p, hp, HEdge.ext_cells h1.symm h2.symm⟩
private lemma card_gridVEdges_eq_transpose (B : Finset (GridBox m)) :
    (gridVEdges B).card = (gridHEdges (B.image GridBox.transpose)).card :=
  Finset.card_bij (fun p _ ↦ (p.1.transpose, p.2.transpose))
    (fun _ hp ↦ let ⟨hpr, hi, hj⟩ := Finset.mem_filter.mp hp
      let ⟨h1, h2⟩ := Finset.mem_product.mp hpr
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩, hi, hj⟩)
    (fun _ _ _ _ h ↦ Prod.ext (GridBox.transpose_injective (congrArg Prod.fst h))
      (GridBox.transpose_injective (congrArg Prod.snd h)))
    (fun ⟨_, _⟩ hq ↦ by
      obtain ⟨hpr, hj, hi⟩ := Finset.mem_filter.mp hq
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
      obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp h2
      exact ⟨(b₁, b₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb₁, hb₂⟩, hj, hi⟩, rfl⟩)
private lemma card_vEdges_image (B : Finset (GridBox m)) (s t : Fin m → ℝ)
    (hs : StrictMono s) (ht : StrictMono t) :
    (vEdges (B.image (GridBox.toRectCell s t hs ht))).card = (gridVEdges B).card := by
  let C := B.image (GridBox.toRectCell s t hs ht)
  have htr : (vEdges C).card = (hEdges (C.image RectCell.transpose)).card :=
    Finset.card_bij (fun e _ ↦ ⟨e.x, e.y₀, e.y₁, e.hy, e.leftCell.transpose, e.rightCell.transpose,
        e.leftCell_x₁, e.rightCell_x₀, e.y₀_eq, e.y₁_eq⟩)
      (fun _ he ↦ let ⟨h1, h2⟩ := mem_vEdges_iff.mp he
        mem_hEdges_iff.mpr ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩)
      (fun _ _ _ _ h ↦ VEdge.ext_cells (RectCell.transpose_injective (congrArg HEdge.botCell h))
        (RectCell.transpose_injective (congrArg HEdge.topCell h)))
      (fun e he ↦ by
        obtain ⟨hb, ht'⟩ := mem_hEdges_iff.mp he; obtain ⟨c₁, hc₁, h1⟩ := Finset.mem_image.mp hb
        obtain ⟨c₂, hc₂, h2⟩ := Finset.mem_image.mp ht'
        exact ⟨⟨e.y, e.x₀, e.x₁, e.hx, c₁, c₂, by rw [← e.botCell_y₁, ← h1]; rfl,
          by rw [← e.topCell_y₀, ← h2]; rfl, by rw [e.x₀_eq, ← h1, ← h2]; rfl,
          by rw [e.x₁_eq, ← h1, ← h2]; rfl⟩, mem_vEdges_iff.mpr ⟨hc₁, hc₂⟩, HEdge.ext_cells h1 h2⟩)
  rw [htr, card_gridVEdges_eq_transpose, show C.image RectCell.transpose =
    (B.image GridBox.transpose).image (GridBox.toRectCell t s ht hs) by
      simp [C, Finset.image_image]; rfl, card_hEdges_image]
private lemma dualAdj_of_gridDualAdj {B : Finset (GridBox m)} {b₁ b₂ : GridBox m}
    (hadj : gridDualAdj B b₁ b₂) : DualAdj (B.image (GridBox.toRectCell s t hs ht))
      (b₁.toRectCell s t hs ht) (b₂.toRectCell s t hs ht) := by
  let f := GridBox.toRectCell s t hs ht
  have mkH {a b} (h : (a, b) ∈ gridHEdges B) :
      ∃ e ∈ hEdges (B.image f), e.botCell = f a ∧ e.topCell = f b :=
    let ⟨hp, hj, hi⟩ := Finset.mem_filter.mp h; let ⟨ha, hb⟩ := Finset.mem_product.mp hp
    ⟨(⟨a, b, hj, hi⟩ : GridHEdge m).toHEdge s t hs ht,
      mem_hEdges_iff.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩, rfl, rfl⟩
  have mkV {a b} (h : (a, b) ∈ gridVEdges B) :
      ∃ e ∈ vEdges (B.image f), e.leftCell = f a ∧ e.rightCell = f b :=
    let ⟨hp, hi, hj⟩ := Finset.mem_filter.mp h; let ⟨ha, hb⟩ := Finset.mem_product.mp hp
    ⟨⟨s a.i₁, t (max a.j₀ b.j₀), t (min a.j₁ b.j₁), ht hj, f a, f b, rfl, congrArg s hi.symm,
      ht.monotone.map_max, ht.monotone.map_min⟩,
      mem_vEdges_iff.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩, rfl, rfl⟩
  rcases hadj with h | h | h | h
  exacts [let ⟨e, he, h1⟩ := mkH h; .inl ⟨e, he, .inl h1⟩,
    let ⟨e, he, h1⟩ := mkH h; .inl ⟨e, he, .inr h1⟩,
    let ⟨e, he, h1⟩ := mkV h; .inr ⟨e, he, .inl h1⟩,
    let ⟨e, he, h1⟩ := mkV h; .inr ⟨e, he, .inr h1⟩]
private lemma no_edge_pierce_of_gridDisjointOpen {B : Finset (GridBox m)}
    (hdisj : gridDisjointOpen B) :
    ∀ c₁ ∈ B.image (GridBox.toRectCell s t hs ht), ∀ c₂ ∈ B.image (GridBox.toRectCell s t hs ht),
      c₁ ≠ c₂ → Disjoint (c₁.openRect : Set (EuclideanSpace ℝ (Fin 2))) c₂.closedRect := by
  intro _ hc₁ _ hc₂ hne_c; rw [Set.disjoint_left]; intro p hp₁ hp₂
  obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hc₁; obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp hc₂
  simp only [SetLike.mem_coe, RectCell.mem_openRect_iff, RectCell.mem_closedRect_iff,
    GridBox.toRectCell_x₀, GridBox.toRectCell_x₁, GridBox.toRectCell_y₀,
    GridBox.toRectCell_y₁] at hp₁ hp₂
  rcases hdisj b₁ hb₁ b₂ hb₂ (fun h ↦ hne_c (congrArg _ h)) with hx | hy
  exacts [not_le_of_gt (max_lt (lt_min b₁.hi (hs.lt_iff_lt.mp (hp₁.1.trans_le hp₂.2.1)))
      (lt_min (hs.lt_iff_lt.mp (hp₂.1.trans_lt hp₁.2.1)) b₂.hi)) hx,
    not_le_of_gt (max_lt (lt_min b₁.hj (ht.lt_iff_lt.mp (hp₁.2.2.1.trans_le hp₂.2.2.2)))
      (lt_min (ht.lt_iff_lt.mp (hp₂.2.2.1.trans_lt hp₁.2.2.2)) b₂.hj)) hy]
end EdgeHelpers

/-- Construct a `RegularTMesh` from a valid combinatorial grid box layout and strictly increasing
knot vectors `s, t : Fin m → ℝ`. -/
def mkGridTMesh {m : ℕ} (boxes : Finset (GridBox m)) (s t : Fin m → ℝ)
    (hs : StrictMono s) (ht : StrictMono t) (hne : boxes.Nonempty) (hdisj : gridDisjointOpen boxes)
    (hreg : gridRegularVertices boxes) (hconn : gridDualConnected boxes)
    (heuler : gridEulerFormula boxes) : RegularTMesh where
  cells := boxes.image (GridBox.toRectCell s t hs ht)
  nonempty := hne.image _
  no_edge_pierce := no_edge_pierce_of_gridDisjointOpen hs ht hdisj
  disjoint_open := fun _ hc₁ c₂ hc₂ h ↦ Disjoint.mono_right (RectCell.openRect_subset_closedRect c₂)
    (no_edge_pierce_of_gridDisjointOpen hs ht hdisj _ hc₁ c₂ hc₂ h)
  regular_vertices := fun _ hv ↦ by
    rw [biUnion_corners_image, Finset.mem_image] at hv; obtain ⟨p, hp, rfl⟩ := hv
    have hh := has_image_toRectCell_iff (B := boxes) hs ht p
    rw [hh.1, hh.2.1, hh.2.2.1, hh.2.2.2]; exact hreg p hp
  dual_connected := fun _ hc₁ _ hc₂ ↦ by
    obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp hc₂
    exact (hconn b₁ hb₁ b₂ hb₂).lift (GridBox.toRectCell s t hs ht)
      fun _ _ hadj ↦ dualAdj_of_gridDualAdj hs ht hadj
  no_holes := by
    rw [Finset.card_image_of_injective _ (GridBox.toRectCell_injective s t hs ht),
      interiorVertices_image, Finset.card_image_of_injective _ (gridPt_injective hs ht),
      card_hEdges_image, card_vEdges_image]; exact heuler

section MkGridMeshProps
variable {m : ℕ} (boxes : Finset (GridBox m)) (s t : Fin m → ℝ)
  (hs : StrictMono s) (ht : StrictMono t) (hne : boxes.Nonempty) (hdisj : gridDisjointOpen boxes)
  (hreg : gridRegularVertices boxes) (hconn : gridDualConnected boxes)
  (heuler : gridEulerFormula boxes)
@[simp] theorem cells_mkGridTMesh :
    (mkGridTMesh boxes s t hs ht hne hdisj hreg hconn heuler).cells =
      boxes.image (GridBox.toRectCell s t hs ht) := by rfl
theorem vertices_mkGridTMesh :
    (mkGridTMesh boxes s t hs ht hne hdisj hreg hconn heuler).vertices =
      (gridVerts boxes).image (gridPt s t) := by
  rw [RegularTMesh.vertices_def, cells_mkGridTMesh]; exact biUnion_corners_image boxes s t hs ht
theorem interiorVertices_mkGridTMesh :
    (mkGridTMesh boxes s t hs ht hne hdisj hreg hconn heuler).interiorVertices =
      (gridIntVerts boxes).image (gridPt s t) := by
  rw [RegularTMesh.interiorVertices_def, cells_mkGridTMesh]; exact interiorVertices_image ..
theorem boundaryVertices_mkGridTMesh :
    (mkGridTMesh boxes s t hs ht hne hdisj hreg hconn heuler).boundaryVertices =
      (gridBdryVerts boxes).image (gridPt s t) := by
  ext v; rw [RegularTMesh.mem_boundaryVertices_iff, vertices_mkGridTMesh,
    interiorVertices_mkGridTMesh, ← Finset.mem_sdiff,
    image_sdiff_of_inj (gridPt_injective hs ht)]; rfl
theorem numIntVertices_mkGridTMesh :
    (mkGridTMesh boxes s t hs ht hne hdisj hreg hconn heuler).numIntVertices =
      (gridIntVerts boxes).card := by
  rw [RegularTMesh.numIntVertices_def, interiorVertices_mkGridTMesh,
    Finset.card_image_of_injective _ (gridPt_injective hs ht)]
theorem card_hEdges_mkGridTMesh :
    (hEdges (mkGridTMesh boxes s t hs ht hne hdisj hreg hconn heuler).cells).card =
      (gridHEdges boxes).card := card_hEdges_image boxes s t hs ht
theorem card_vEdges_mkGridTMesh :
    (vEdges (mkGridTMesh boxes s t hs ht hne hdisj hreg hconn heuler).cells).card =
      (gridVEdges boxes).card := card_vEdges_image boxes s t hs ht
end MkGridMeshProps

/-! ### 2. Combinatorial Maximal Segments and `hSegs`/`vSegs` Pullbacks -/

/-- Combinatorial maximal horizontal interior segment on `Fin m × Fin m`. -/
@[ext] structure GridHSeg (m : ℕ) where
  /-- Common y-grid index. -/
  y : Fin m
  /-- Left x-grid endpoint index. -/
  x₀ : Fin m
  /-- Right x-grid endpoint index. -/
  x₁ : Fin m
  hx : x₀ < x₁
  /-- Ordered list of constituent horizontal grid edges. -/
  edges : List (GridHEdge m)
  /-- Ordered list of grid vertices along the segment. -/
  vertices : List (Fin m × Fin m)
  deriving DecidableEq
/-- Left grid endpoint `(x₀, y)` of a `GridHSeg`. -/
@[expose] def GridHSeg.leftEndpoint {m : ℕ} (gs : GridHSeg m) : Fin m × Fin m := (gs.x₀, gs.y)
/-- Right grid endpoint `(x₁, y)` of a `GridHSeg`. -/
@[expose] def GridHSeg.rightEndpoint {m : ℕ} (gs : GridHSeg m) : Fin m × Fin m := (gs.x₁, gs.y)
/-- Realize a `GridHSeg` as an `HSeg` on strictly increasing knot vectors `s, t`. -/
def GridHSeg.toHSeg {m : ℕ} (s t : Fin m → ℝ) (hs : StrictMono s) (ht : StrictMono t)
    (gs : GridHSeg m) : HSeg where
  y := t gs.y; x₀ := s gs.x₀; x₁ := s gs.x₁; hx := hs gs.hx
  edges := gs.edges.map (GridHEdge.toHEdge s t hs ht); vertices := gs.vertices.map (gridPt s t)
/-- Realize a `GridHSeg` of the transposed mesh as a `VSeg` on knots `s, t`. -/
def GridHSeg.toTransposedVSeg {m : ℕ} (s t : Fin m → ℝ) (hs : StrictMono s) (ht : StrictMono t)
    (gs : GridHSeg m) : VSeg where
  x := s gs.y; y₀ := t gs.x₀; y₁ := t gs.x₁; hy := ht gs.hx
  edges := gs.edges.map fun e ↦
    ⟨s e.bot.j₁, t (max e.bot.i₀ e.top.i₀), t (min e.bot.i₁ e.top.i₁), ht e.hi,
      e.bot.transpose.toRectCell s t hs ht, e.top.transpose.toRectCell s t hs ht,
      rfl, congrArg s e.hj.symm, ht.monotone.map_max, ht.monotone.map_min⟩
  vertices := gs.vertices.map fun p ↦ gridPt s t p.swap
@[simp] theorem GridHSeg.toHSeg_vertices {m : ℕ} (s t : Fin m → ℝ) (hs : StrictMono s)
    (ht : StrictMono t) (gs : GridHSeg m) :
    (gs.toHSeg s t hs ht).vertices = gs.vertices.map (gridPt s t) := by rfl
@[simp] theorem GridHSeg.toTransposedVSeg_vertices {m : ℕ} (s t : Fin m → ℝ) (hs : StrictMono s)
    (ht : StrictMono t) (gs : GridHSeg m) :
    (gs.toTransposedVSeg s t hs ht).vertices = gs.vertices.map fun p ↦ gridPt s t p.swap := by rfl
theorem GridHSeg.toHSeg_injective {m : ℕ} (s t : Fin m → ℝ) (hs : StrictMono s)
    (ht : StrictMono t) : Function.Injective (GridHSeg.toHSeg s t hs ht) := fun _ _ h ↦
  GridHSeg.ext (ht.injective (congrArg HSeg.y h)) (hs.injective (congrArg HSeg.x₀ h))
    (hs.injective (congrArg HSeg.x₁ h))
    (List.map_injective_iff.mpr (GridHEdge.toHEdge_injective s t hs ht) (congrArg HSeg.edges h))
    (List.map_injective_iff.mpr (gridPt_injective hs ht) (congrArg HSeg.vertices h))
theorem GridHSeg.toTransposedVSeg_injective {m : ℕ} (s t : Fin m → ℝ) (hs : StrictMono s)
    (ht : StrictMono t) : Function.Injective (GridHSeg.toTransposedVSeg s t hs ht) := fun _ _ h ↦
  have hB := GridBox.toRectCell_injective s t hs ht
  GridHSeg.ext (hs.injective (congrArg VSeg.x h)) (ht.injective (congrArg VSeg.y₀ h))
    (ht.injective (congrArg VSeg.y₁ h))
    (List.map_injective_iff.mpr (fun _ _ he ↦ GridHEdge.ext
      (GridBox.transpose_injective (hB (congrArg VEdge.leftCell he)))
      (GridBox.transpose_injective (hB (congrArg VEdge.rightCell he)))) (congrArg VSeg.edges h))
    (List.map_injective_iff.mpr (fun _ _ hp ↦ Prod.swap_inj.mp (gridPt_injective hs ht hp))
      (congrArg VSeg.vertices h))
/-- Specification that `gs` is a valid maximal horizontal edge chain in `B`. -/
def IsMaximalGridHSeg {m : ℕ} (B : Finset (GridBox m)) (gs : GridHSeg m) : Prop :=
  ∃ hne : gs.edges ≠ [],
    (∀ e ∈ gs.edges, (e.bot, e.top) ∈ gridHEdges B ∧ e.y = gs.y) ∧
    (gs.edges.head hne).x₀ = gs.x₀ ∧ (gs.edges.getLast hne).x₁ = gs.x₁ ∧
    (∀ i (hi : i + 1 < gs.edges.length), (gs.edges[i]).x₁ = (gs.edges[i + 1]).x₀) ∧
    gs.vertices = (gs.x₀, gs.y) :: gs.edges.map (fun e ↦ (e.x₁, gs.y)) ∧
    (∀ p ∈ gridHEdges B, ¬(p.1.j₁ = gs.y ∧ min p.1.i₁ p.2.i₁ = gs.x₀)) ∧
    (∀ p ∈ gridHEdges B, ¬(p.1.j₁ = gs.y ∧ max p.1.i₀ p.2.i₀ = gs.x₁))
/-- Specification that `segs` is the complete set of maximal horizontal segments of `B`. -/
def IsCompleteGridHSegs {m : ℕ} (B : Finset (GridBox m)) (segs : Finset (GridHSeg m)) : Prop :=
  (∀ gs ∈ segs, IsMaximalGridHSeg B gs) ∧
  (∀ p ∈ gridHEdges B, ∃ gs ∈ segs, ∃ e ∈ gs.edges, (e.bot, e.top) = p)

private lemma hEdge_eq_of_left_pub {T : RegularTMesh} {e₁ e₂ : HEdge}
    (h₁ : e₁ ∈ hEdges T.cells) (h₂ : e₂ ∈ hEdges T.cells) (hy : e₁.y = e₂.y) (hx : e₁.x₀ = e₂.x₀) :
    e₁ = e₂ := by
  obtain ⟨hb₁, ht₁⟩ := mem_hEdges_iff.mp h₁; obtain ⟨hb₂, ht₂⟩ := mem_hEdges_iff.mp h₂
  have cov (e : HEdge) : coversSE e.botCell (e.x₀, e.y) ∧ coversNE e.topCell (e.x₀, e.y) :=
    ⟨⟨e.x₀_eq ▸ le_max_left _ _, e.hx.trans_le (e.x₁_eq ▸ min_le_left _ _),
      e.botCell_y₁ ▸ e.botCell.hy, e.botCell_y₁.ge⟩,
     ⟨e.x₀_eq ▸ le_max_right _ _, e.hx.trans_le (e.x₁_eq ▸ min_le_right _ _),
      e.topCell_y₀.le, e.topCell_y₀ ▸ e.topCell.hy⟩⟩
  have hv : (e₂.x₀, e₂.y) = (e₁.x₀, e₁.y) := Prod.ext hx.symm hy.symm
  exact HEdge.ext_cells (T.unique_coversSE hb₁ hb₂ (cov e₁).1 (hv ▸ (cov e₂).1))
    (T.unique_coversNE ht₁ ht₂ (cov e₁).2 (hv ▸ (cov e₂).2))
private lemma hEdge_mem_same_hSeg {T : RegularTMesh} {seg : HSeg} (hseg : seg ∈ T.hSegs)
    {e₁ e₂ : HEdge} (he₁ : e₁ ∈ seg.edges) (he₂ : e₂ ∈ hEdges T.cells)
    (hy : e₂.y = e₁.y) (hx : e₂.x₀ = e₁.x₁) : e₂ ∈ seg.edges := by
  obtain ⟨seg', hseg', he₂'⟩ := T.exists_hSeg_of_hEdge he₂
  have hspec := T.hSeg_spec hseg; have hspec' := T.hSeg_spec hseg'
  have hv₁ : (e₁.x₁, e₁.y) ∈ seg.vertices := by
    rw [hspec.2.2.2.2.1, (hspec.2.2.2.1 e₁ he₁).2]; exact .tail _ (List.mem_map.mpr ⟨e₁, he₁, rfl⟩)
  have hv₂ : (e₂.x₀, e₂.y) ∈ seg'.vertices := by
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he₂'
    rw [hspec'.2.2.2.2.1, (hspec'.2.2.2.1 e₂ he₂').2]; cases k with
    | zero =>
      rw [← hke, ← List.head_eq_getElem_zero hspec'.1, hspec'.2.2.2.2.2.2.2.2.2.2.1 hspec'.1]
      exact .head _
    | succ j => exact .tail _ (List.mem_map.mpr ⟨seg'.edges[j],
        List.getElem_mem (Nat.lt_of_succ_lt hk),
        Prod.ext ((hspec'.2.2.2.2.2.2.2.2.2.1 j hk).trans (congrArg HEdge.x₀ hke)) rfl⟩)
  by_contra hnot
  exact Finset.disjoint_left.mp (T.hSegs_disjoint_vertices hseg hseg' fun heq ↦ hnot (heq ▸ he₂'))
    (List.mem_toFinset.mpr hv₁)
    (List.mem_toFinset.mpr ((Prod.ext hx hy : (e₂.x₀, e₂.y) = (e₁.x₁, e₁.y)) ▸ hv₂))
private lemma hSeg_edges_x₀_strictMono {T : RegularTMesh} {seg : HSeg} (hseg : seg ∈ T.hSegs)
    {i : ℕ} : ∀ {j : ℕ} (hij : i < j) (hj : j < seg.edges.length),
      (seg.edges[i]'(hij.trans hj)).x₀ < (seg.edges[j]).x₀
  | 0, hij, _ => (Nat.not_lt_zero _ hij).elim
  | k + 1, hij, hj =>
    have hstep : (seg.edges[k]'(Nat.lt_of_succ_lt hj)).x₀ < (seg.edges[k + 1]).x₀ :=
      (T.hSeg_spec hseg).2.2.2.2.2.2.2.2.2.1 k hj ▸ (seg.edges[k]'(Nat.lt_of_succ_lt hj)).hx
    (Nat.lt_succ_iff_lt_or_eq.mp hij).elim
      (fun h ↦ (hSeg_edges_x₀_strictMono hseg h (Nat.lt_of_succ_lt hj)).trans hstep) (· ▸ hstep)
private lemma toHSeg_mem_hSegs_of_cells {m : ℕ} {T : RegularTMesh} {B : Finset (GridBox m)}
    {s t : Fin m → ℝ} (hs : StrictMono s) (ht : StrictMono t)
    (hcells : T.cells = B.image (GridBox.toRectCell s t hs ht))
    {gs : GridHSeg m} (hmax : IsMaximalGridHSeg B gs) : gs.toHSeg s t hs ht ∈ T.hSegs := by
  obtain ⟨hne_e, hmem_e, hhead_x, hlast_x, hchain, hverts, hleft_max, hright_max⟩ := hmax
  let eList := gs.edges.map (GridHEdge.toHEdge s t hs ht)
  have hne_el : eList ≠ [] := by simp [eList, hne_e]
  have hlp := List.length_pos_of_ne_nil hne_el
  have heList_mem r (hr : r < eList.length) :
      eList[r] ∈ hEdges T.cells ∧ (eList[r]).y = t gs.y := by
    have hp := hmem_e _ (List.getElem_mem (by simpa [eList] using hr))
    have hprod := Finset.mem_product.mp (Finset.mem_filter.mp hp.1).1
    exact ⟨mem_hEdges_iff.mpr <| by
        simp only [eList, List.getElem_map, GridHEdge.toHEdge, hcells]
        exact ⟨Finset.mem_image_of_mem _ hprod.1, Finset.mem_image_of_mem _ hprod.2⟩,
      by simpa [eList, GridHEdge.toHEdge, GridHEdge.y] using congrArg t hp.2⟩
  have he0x : (eList[0]'hlp).x₀ = s gs.x₀ := by
    simpa [eList, GridHEdge.toHEdge, GridHEdge.x₀, ← List.head_eq_getElem_zero hne_e] using
      congrArg s hhead_x
  have hlast_x1 : (eList[eList.length - 1]'(by omega)).x₁ = s gs.x₁ := by
    rw [← List.getLast_eq_getElem hne_el]
    simpa [eList, List.getLast_map, GridHEdge.toHEdge, GridHEdge.x₁] using congrArg s hlast_x
  obtain ⟨seg, hseg, he0_seg⟩ := T.exists_hSeg_of_hEdge (heList_mem 0 hlp).1
  have hspec := T.hSeg_spec hseg; have hms := hspec.2.2.2.1; have hchS := hspec.2.2.2.2.2.2.2.2.2.1
  have hsegy : seg.y = t gs.y := (hms _ he0_seg).2.symm.trans (heList_mem 0 hlp).2
  have hhead_eq : seg.edges[0]'(List.length_pos_of_ne_nil hspec.1) = eList[0]'hlp := by
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he0_seg; cases k with | zero => exact hke | succ j =>
      have hpm := hms _ (List.getElem_mem (Nat.lt_of_succ_lt hk))
      obtain ⟨p, hp, _, _, hpy, _, hpx1⟩ := pullback_hEdge hs ht (hcells ▸ hpm.1)
      have hx := (hchS j hk).trans ((congrArg HEdge.x₀ hke).trans he0x)
      exact (hleft_max p hp ⟨ht.injective (hpy.symm.trans (hpm.2.trans hsegy)),
        hs.injective (hpx1.symm.trans hx)⟩).elim
  have hprefix : ∀ r (hr : r < eList.length),
      ∃ hrS : r < seg.edges.length, seg.edges[r] = eList[r] :=
    Nat.rec (fun _ ↦ ⟨List.length_pos_of_ne_nil hspec.1, hhead_eq⟩) fun r ih hr ↦ by
      have hr0 := Nat.lt_of_succ_lt hr; obtain ⟨hrS, hr_eq⟩ := ih hr0
      have hch_e : (eList[r + 1]).x₀ = (eList[r]).x₁ := by
        simpa [eList, GridHEdge.toHEdge, GridHEdge.x₀, GridHEdge.x₁] using
          congrArg s (hchain r (by simpa [eList] using hr)).symm
      have hin := hEdge_mem_same_hSeg hseg (hr_eq ▸ List.getElem_mem hrS) (heList_mem (r + 1) hr).1
        ((heList_mem (r + 1) hr).2.trans (heList_mem r hr0).2.symm) hch_e
      have hr1S : r + 1 < seg.edges.length := by
        obtain ⟨k, _, hke⟩ := List.getElem_of_mem hin; by_contra hle; push Not at hle
        have hlt : (seg.edges[k]).x₀ ≤ (seg.edges[r]).x₀ :=
          (eq_or_lt_of_le (show k ≤ r by omega)).elim (· ▸ le_rfl)
            fun h ↦ (hSeg_edges_x₀_strictMono hseg h hrS).le
        rw [hke, hr_eq, hch_e] at hlt; exact not_lt_of_ge hlt (eList[r]).hx
      exact ⟨hr1S, hEdge_eq_of_left_pub (hms _ (List.getElem_mem hr1S)).1 (heList_mem (r + 1) hr).1
        ((hms _ (List.getElem_mem hr1S)).2.trans (hsegy.trans (heList_mem (r + 1) hr).2.symm))
        ((hchS r hr1S).symm.trans ((congrArg HEdge.x₁ hr_eq).trans hch_e.symm))⟩
  have hlen_eq : seg.edges.length = eList.length := by
    obtain ⟨_, hlast_eq⟩ := hprefix (eList.length - 1) (by omega)
    by_contra hne_len; have hlt : eList.length < seg.edges.length := by omega
    have hnm := hms _ (List.getElem_mem hlt)
    obtain ⟨p, hp, _, _, hpy, hpx0, _⟩ := pullback_hEdge hs ht (hcells ▸ hnm.1)
    exact hright_max p hp ⟨ht.injective (hpy.symm.trans (hnm.2.trans hsegy)), hs.injective (by
      rw [← hpx0, ← hlast_x1, ← hlast_eq]
      simpa [show eList.length - 1 + 1 = eList.length by omega] using
        (hchS (eList.length - 1) (by omega)).symm)⟩
  have hedges_eq : seg.edges = eList := List.ext_getElem hlen_eq fun r _ hr2 ↦ (hprefix r hr2).2
  have hsegx0 : seg.x₀ = s gs.x₀ := by
    rw [← hspec.2.2.2.2.2.2.2.2.2.2.1 hspec.1, List.head_eq_getElem_zero, hhead_eq, he0x]
  have hsegx1 : seg.x₁ = s gs.x₁ := by
    rw [← hspec.2.2.2.2.2.2.2.2.2.2.2 hspec.1, ← hlast_x1, ← List.getLast_eq_getElem hne_el]
    simp [hedges_eq]
  have hseg_eq : seg = gs.toHSeg s t hs ht := HSeg.ext hsegy hsegx0 hsegx1 hedges_eq (by
    rw [hspec.2.2.2.2.1, hsegy, hsegx0, hedges_eq]
    simp only [GridHSeg.toHSeg, hverts, List.map_cons, List.map_map, eList, gridPt,
      Function.comp_def, GridHEdge.toHEdge, GridHEdge.x₁])
  exact hseg_eq ▸ hseg

/-- Pullback of `T.hSegs` for any regular T-mesh whose cells come from `boxes`. -/
theorem hSegs_eq_image_of_cells {m : ℕ} {T : RegularTMesh} {boxes : Finset (GridBox m)}
    {s t : Fin m → ℝ} (hs : StrictMono s) (ht : StrictMono t)
    (hcells : T.cells = boxes.image (GridBox.toRectCell s t hs ht))
    {segs : Finset (GridHSeg m)} (hcomp : IsCompleteGridHSegs boxes segs) :
    T.hSegs = segs.image (GridHSeg.toHSeg s t hs ht) := by
  ext seg; rw [Finset.mem_image]; refine ⟨fun hseg ↦ ?_, fun ⟨gs, hgs, h⟩ ↦
    h ▸ toHSeg_mem_hSegs_of_cells hs ht hcells (hcomp.1 gs hgs)⟩
  have hspec := T.hSeg_spec hseg; have hne := hspec.1
  obtain ⟨p, hp, hcb₁, hcb₂, _⟩ :=
    pullback_hEdge hs ht (hcells ▸ (hspec.2.2.2.1 _ (List.head_mem hne)).1)
  obtain ⟨gs, hgs, ge, hge, hpair⟩ := hcomp.2 p hp
  have hgs_m := toHSeg_mem_hSegs_of_cells hs ht hcells (hcomp.1 gs hgs)
  have hge_in : seg.edges.head hne ∈ (gs.toHSeg s t hs ht).edges :=
    (HEdge.ext_cells (by rw [hcb₁, ← congrArg Prod.fst hpair]; rfl)
      (by rw [hcb₂, ← congrArg Prod.snd hpair]; rfl) : ge.toHEdge s t hs ht = _) ▸
      List.mem_map_of_mem hge
  have hspec' := T.hSeg_spec hgs_m
  have hy_eq : (gs.toHSeg s t hs ht).y = seg.y :=
    (hspec'.2.2.2.1 _ hge_in).2.symm.trans (hspec.2.2.2.1 _ (List.head_mem hne)).2
  refine ⟨gs, hgs, ?_⟩; by_contra hne_s
  exact Finset.disjoint_left.mp (T.hSegs_disjoint_vertices hgs_m hseg hne_s)
    (List.mem_toFinset.mpr (by rw [hspec'.2.2.2.2.1, hy_eq]
                               exact .tail _ (List.mem_map.mpr ⟨_, hge_in, rfl⟩)))
    (List.mem_toFinset.mpr (by rw [hspec.2.2.2.2.1]
                               exact .tail _ (List.mem_map.mpr ⟨_, List.head_mem hne, rfl⟩)))
/-- Pullback of `T.hSegs` for `mkGridTMesh`. -/
theorem hSegs_mkGridTMesh {m : ℕ} {boxes : Finset (GridBox m)} {s t : Fin m → ℝ}
    (hs : StrictMono s) (ht : StrictMono t) {hne hdisj hreg hconn heuler}
    {segs : Finset (GridHSeg m)} (hcomp : IsCompleteGridHSegs boxes segs) :
    (mkGridTMesh boxes s t hs ht hne hdisj hreg hconn heuler).hSegs =
      segs.image (GridHSeg.toHSeg s t hs ht) :=
  hSegs_eq_image_of_cells hs ht (cells_mkGridTMesh ..) hcomp
/-- Pullback of `T.vSegs` for `mkGridTMesh` via transpose symmetry. -/
theorem vSegs_mkGridTMesh {m : ℕ} {boxes : Finset (GridBox m)} {s t : Fin m → ℝ}
    (hs : StrictMono s) (ht : StrictMono t) {hne hdisj hreg hconn heuler}
    {segsT : Finset (GridHSeg m)}
    (hcompT : IsCompleteGridHSegs (boxes.image GridBox.transpose) segsT) :
    (mkGridTMesh boxes s t hs ht hne hdisj hreg hconn heuler).vSegs =
      segsT.image (GridHSeg.toTransposedVSeg s t hs ht) := by
  set T := mkGridTMesh boxes s t hs ht hne hdisj hreg hconn heuler
  have hcellsT : T.transpose.cells =
      (boxes.image GridBox.transpose).image (GridBox.toRectCell t s ht hs) := by
    change T.cells.image RectCell.transpose = _
    rw [cells_mkGridTMesh, Finset.image_image, Finset.image_image]; rfl
  change T.transpose.hSegs.image _ = _
  rw [hSegs_eq_image_of_cells ht hs hcellsT hcompT, Finset.image_image]
  exact Finset.image_congr fun gs _ ↦ VSeg.ext rfl rfl rfl
    (by change (gs.edges.map _).map _ = _; rw [List.map_map]
        exact List.map_congr_left fun _ _ ↦ VEdge.ext_cells rfl rfl)
    (by change (gs.vertices.map _).map _ = _; rw [List.map_map]; rfl)

/-! ### 3. Fast Computable `Bool` Checkers, Pullbacks, and `CheckedGrid` -/

section Checkers
variable {m : ℕ}
private lemma bool_not_eq_true_iff (b : Bool) : (!b) = true ↔ ¬(b = true) := by cases b <;> simp
private lemma fin_max_lt_min {a b c d : Fin m} (h : max a.1 b.1 < min c.1 d.1) :
    max a b < min c d := by simp only [max_lt_iff, lt_min_iff, Fin.lt_def] at h ⊢; exact h
/-- Computable equality test on `GridBox m`. -/
@[expose] def boxEqB (a b : GridBox m) : Bool :=
  a.i₀.1 == b.i₀.1 && a.i₁.1 == b.i₁.1 && a.j₀.1 == b.j₀.1 && a.j₁.1 == b.j₁.1
private lemma boxEqB_eq_true {a b : GridBox m} : boxEqB a b = true ↔ a = b := by
  simp only [boxEqB, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ GridBox.ext (Fin.ext h1) (Fin.ext h2) (Fin.ext h3) (Fin.ext h4),
    fun h ↦ h ▸ ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
private lemma any_beq_iff {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {a : α} :
    (l.any (a == ·)) = true ↔ a ∈ l := by
  simp only [List.any_eq_true, beq_iff_eq]; exact ⟨fun ⟨_, h, he⟩ ↦ he ▸ h, fun h ↦ ⟨a, h, rfl⟩⟩
/-- Computable enumeration of all grid points in `Fin m × Fin m`. -/
@[expose] def allGridPts (m : ℕ) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap fun i ↦ (List.finRange m).map fun j ↦ (i, j)
private lemma mem_allGridPts (p : Fin m × Fin m) : p ∈ allGridPts m := by simp [allGridPts]
private lemma nodup_allGridPts (m : ℕ) : (allGridPts m).Nodup :=
  List.nodup_flatMap.mpr ⟨fun _ _ ↦ (List.nodup_finRange m).map fun _ _ h ↦ congrArg Prod.snd h,
    (List.nodup_finRange m).imp fun hne _ hp₁ hp₂ ↦
      let ⟨_, _, h1⟩ := List.mem_map.mp hp₁; let ⟨_, _, h2⟩ := List.mem_map.mp hp₂
      hne (congrArg Prod.fst (h1.trans h2.symm))⟩
/-- Computable corner membership test for a grid box. -/
@[expose] def isCornerB (b : GridBox m) (p : Fin m × Fin m) : Bool :=
  (p.1.1 == b.i₀.1 || p.1.1 == b.i₁.1) && (p.2.1 == b.j₀.1 || p.2.1 == b.j₁.1)
/-- Computable half-open interval test for quadrant coverage. -/
@[expose] def inQ (lo x hi : ℕ) (s : Bool) : Bool :=
  if s then decide (lo < x) && decide (x ≤ hi) else decide (lo ≤ x) && decide (x < hi)
/-- Computable quadrant-coverage test for a grid box at a grid point. -/
@[expose] def quadB (sx sy : Bool) (b : GridBox m) (p : Fin m × Fin m) : Bool :=
  inQ b.i₀.1 p.1.1 b.i₁.1 sx && inQ b.j₀.1 p.2.1 b.j₁.1 sy
private lemma hasQuadB_iff (L : List (GridBox m)) (p : Fin m × Fin m) :
    ((L.any fun b ↦ quadB false false b p) = true ↔ gridHasNE L.toFinset p) ∧
    ((L.any fun b ↦ quadB true false b p) = true ↔ gridHasNW L.toFinset p) ∧
    ((L.any fun b ↦ quadB true true b p) = true ↔ gridHasSW L.toFinset p) ∧
    ((L.any fun b ↦ quadB false true b p) = true ↔ gridHasSE L.toFinset p) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [List.any_eq_true, quadB, inQ, Bool.false_eq_true,
    ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, gridHasNE, gridHasNW, gridHasSW, gridHasSE,
    gridCoversNE, gridCoversNW, gridCoversSW, gridCoversSE, List.mem_toFinset, Fin.le_def,
    Fin.lt_def, and_assoc]
/-- Computable list of all grid corner vertices of `L`. -/
@[expose] def listVerts (L : List (GridBox m)) : List (Fin m × Fin m) :=
  (allGridPts m).filter fun p ↦ L.any fun b ↦ isCornerB b p
/-- Computable list of interior grid vertices of `L`. -/
@[expose] def listIntVerts (L : List (GridBox m)) : List (Fin m × Fin m) :=
  (listVerts L).filter fun p ↦ L.any (quadB false false · p) && L.any (quadB true false · p) &&
    L.any (quadB true true · p) && L.any (quadB false true · p)
/-- Computable list of boundary grid vertices of `L`. -/
@[expose] def listBdryVerts (L : List (GridBox m)) : List (Fin m × Fin m) :=
  (listVerts L).filter fun p ↦ !((listIntVerts L).any (p == ·))
private lemma mem_listVerts_iff {L : List (GridBox m)} {p : Fin m × Fin m} :
    p ∈ listVerts L ↔ p ∈ gridVerts L.toFinset := by
  simp only [listVerts, List.mem_filter, mem_allGridPts, true_and, List.any_eq_true, isCornerB,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, gridVerts, Finset.mem_biUnion,
    GridBox.mem_corners_iff, List.mem_toFinset, Fin.ext_iff]
private lemma mem_listIntVerts_iff {L : List (GridBox m)} {p : Fin m × Fin m} :
    p ∈ listIntVerts L ↔ p ∈ gridIntVerts L.toFinset := by
  have hq := hasQuadB_iff L p
  simp only [listIntVerts, List.mem_filter, mem_listVerts_iff, Bool.and_eq_true, hq.1, hq.2.1,
    hq.2.2.1, hq.2.2.2, gridIntVerts, Finset.mem_filter, and_assoc]
private lemma toFinset_listIntVerts (L : List (GridBox m)) :
    (listIntVerts L).toFinset = gridIntVerts L.toFinset := by ext; simp [mem_listIntVerts_iff]
private lemma toFinset_listBdryVerts (L : List (GridBox m)) :
    (listBdryVerts L).toFinset = gridBdryVerts L.toFinset := by
  ext; simp only [listBdryVerts, List.mem_toFinset, List.mem_filter, mem_listVerts_iff,
    bool_not_eq_true_iff, any_beq_iff, mem_listIntVerts_iff, gridBdryVerts, Finset.mem_sdiff]
private lemma nodup_listIntVerts (L : List (GridBox m)) : (listIntVerts L).Nodup :=
  ((nodup_allGridPts m).filter _).filter _
private lemma card_gridIntVerts_eq (L : List (GridBox m)) :
    (gridIntVerts L.toFinset).card = (listIntVerts L).length :=
  toFinset_listIntVerts L ▸ List.toFinset_card_of_nodup (nodup_listIntVerts L)

/-- Construct a `GridHEdge` from two grid boxes sharing a horizontal interior edge. -/
@[expose] def mkGridHEdge? (b₁ b₂ : GridBox m) : Option (GridHEdge m) :=
  if h : b₁.j₁ = b₂.j₀ ∧ max b₁.i₀ b₂.i₀ < min b₁.i₁ b₂.i₁ then some ⟨b₁, b₂, h.1, h.2⟩ else none
/-- Computable list of all horizontal interior grid edges of `L`. -/
@[expose] def listHEdges (L : List (GridBox m)) : List (GridHEdge m) :=
  L.flatMap fun b₁ ↦ L.filterMap fun b₂ ↦ mkGridHEdge? b₁ b₂
private lemma mem_listHEdges_iff {L : List (GridBox m)} {e : GridHEdge m} :
    e ∈ listHEdges L ↔ (e.bot, e.top) ∈ gridHEdges L.toFinset := by
  simp only [listHEdges, List.mem_flatMap, List.mem_filterMap, mkGridHEdge?, gridHEdges,
    Finset.mem_filter, Finset.mem_product, List.mem_toFinset]
  refine ⟨fun ⟨_, hb₁, _, hb₂, h⟩ ↦ ?_, fun ⟨⟨hb₁, hb₂⟩, _⟩ ↦
    ⟨e.bot, hb₁, e.top, hb₂, by rw [dite_eq_left_of_eq_true (eq_true ⟨e.hj, e.hi⟩)]⟩⟩
  split_ifs at h with hc; cases Option.some.inj h; exact ⟨⟨hb₁, hb₂⟩, hc⟩
private lemma nodup_listHEdges {L : List (GridBox m)} (hnd : L.Nodup) : (listHEdges L).Nodup :=
  List.nodup_flatMap.mpr ⟨fun _ _ ↦ hnd.filterMap fun _ _ _ hx hy ↦ by
      simp only [mkGridHEdge?] at hx hy; split_ifs at hx hy <;> simp_all [GridHEdge.ext_iff],
    hnd.imp fun _ _ ha hb ↦ by
      obtain ⟨_, _, hx⟩ := List.mem_filterMap.mp ha; obtain ⟨_, _, hy⟩ := List.mem_filterMap.mp hb
      simp only [mkGridHEdge?] at hx hy; split_ifs at hx hy; simp_all [GridHEdge.ext_iff]⟩
private lemma card_gridHEdges_eq {L : List (GridBox m)} (hnd : L.Nodup) :
    (gridHEdges L.toFinset).card = (listHEdges L).length := by
  rw [← List.toFinset_card_of_nodup (nodup_listHEdges hnd)]; symm
  exact Finset.card_bij (fun e _ ↦ (e.bot, e.top))
    (fun _ he ↦ mem_listHEdges_iff.mp (List.mem_toFinset.mp he))
    (fun _ _ _ _ h ↦ GridHEdge.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    (fun p hp ↦ let h' := (Finset.mem_filter.mp hp).2
      ⟨⟨p.1, p.2, h'.1, h'.2⟩, List.mem_toFinset.mpr (mem_listHEdges_iff.mpr hp), rfl⟩)
/-- Computable check that distinct grid boxes in `L` have disjoint open interiors. -/
@[expose] def checkDisjointOpenB (L : List (GridBox m)) : Bool :=
  L.all fun b₁ ↦ L.all fun b₂ ↦ boxEqB b₁ b₂ ||
    decide (min b₁.i₁.1 b₂.i₁.1 ≤ max b₁.i₀.1 b₂.i₀.1) ||
    decide (min b₁.j₁.1 b₂.j₁.1 ≤ max b₁.j₀.1 b₂.j₀.1)
private lemma gridDisjointOpen_of_check {L : List (GridBox m)} (h : checkDisjointOpenB L = true) :
    gridDisjointOpen L.toFinset := by
  intro b₁ hb₁ b₂ hb₂ hne
  simp only [checkDisjointOpenB, List.all_eq_true, Bool.or_eq_true, boxEqB_eq_true,
    decide_eq_true_eq] at h
  have h12 := h b₁ (List.mem_toFinset.mp hb₁) b₂ (List.mem_toFinset.mp hb₂)
  simp only [min_le_iff, le_max_iff, Fin.le_def] at h12 ⊢
  exact h12.elim (fun h ↦ .inl (h.resolve_left hne)) .inr
/-- Computable check that every grid vertex of `L` is regular (no pinch vertex). -/
@[expose] def checkRegularVertsB (L : List (GridBox m)) : Bool :=
  (listVerts L).all fun p ↦
    let ne := L.any (quadB false false · p); let nw := L.any (quadB true false · p)
    let sw := L.any (quadB true true · p); let se := L.any (quadB false true · p)
    !(ne && sw && !nw && !se) && !(nw && se && !ne && !sw)
private lemma gridRegularVertices_of_check {L : List (GridBox m)}
    (h : checkRegularVertsB L = true) : gridRegularVertices L.toFinset := by
  intro p hp; simp only [checkRegularVertsB, List.all_eq_true] at h
  have hp' := h p (mem_listVerts_iff.mpr hp); have hq := hasQuadB_iff L p
  rw [← hq.1, ← hq.2.1, ← hq.2.2.1, ← hq.2.2.2]
  cases hne : L.any (quadB false false · p) <;> cases hnw : L.any (quadB true false · p) <;>
    cases hsw : L.any (quadB true true · p) <;> cases hse : L.any (quadB false true · p) <;>
    simp [hne, hnw, hsw, hse] at hp' ⊢
/-- Computable dual-adjacency test for two grid boxes. -/
@[expose] def gridAdjB (a b : GridBox m) : Bool :=
  (a.j₁.1 == b.j₀.1 && decide (max a.i₀.1 b.i₀.1 < min a.i₁.1 b.i₁.1)) ||
  (b.j₁.1 == a.j₀.1 && decide (max b.i₀.1 a.i₀.1 < min b.i₁.1 a.i₁.1)) ||
  (a.i₁.1 == b.i₀.1 && decide (max a.j₀.1 b.j₀.1 < min a.j₁.1 b.j₁.1)) ||
  (b.i₁.1 == a.i₀.1 && decide (max b.j₀.1 a.j₀.1 < min b.j₁.1 a.j₁.1))
private lemma gridDualAdj_of_adjB {L : List (GridBox m)} {a b : GridBox m}
    (ha : a ∈ L) (hb : b ∈ L) (h : gridAdjB a b = true) : gridDualAdj L.toFinset a b := by
  simp only [gridAdjB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  simp only [gridDualAdj, gridHEdges, gridVEdges, Finset.mem_filter, Finset.mem_product,
    List.mem_toFinset]
  rcases h with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
  exacts [.inl ⟨⟨ha, hb⟩, Fin.ext h1, fin_max_lt_min h2⟩,
    .inr (.inl ⟨⟨hb, ha⟩, Fin.ext h1, fin_max_lt_min h2⟩),
    .inr (.inr (.inl ⟨⟨ha, hb⟩, Fin.ext h1, fin_max_lt_min h2⟩)),
    .inr (.inr (.inr ⟨⟨hb, ha⟩, Fin.ext h1, fin_max_lt_min h2⟩))]
/-- One BFS step expanding dual-reachable boxes inside `L`. -/
@[expose] def stepReach (L visited : List (GridBox m)) : List (GridBox m) :=
  L.filter fun b ↦ visited.any fun a ↦ boxEqB a b || gridAdjB a b
/-- Computable check that `L` is dual-connected within `fuel` BFS steps. -/
@[expose] def checkDualConnectedB (L : List (GridBox m)) (fuel : ℕ) : Bool :=
  match L with
  | [] => false | b₀ :: _ => L.all fun b ↦ ((stepReach L)^[fuel] [b₀]).any fun a ↦ boxEqB a b
private lemma gridDualConnected_of_check {L : List (GridBox m)} {fuel : ℕ}
    (h : checkDualConnectedB L fuel = true) : gridDualConnected L.toFinset := by
  cases L with | nil => simp [checkDualConnectedB] at h | cons b₀ rest =>
    have hsym {a b} (hp : Relation.ReflTransGen (gridDualAdj (b₀ :: rest).toFinset) a b) :
        Relation.ReflTransGen (gridDualAdj (b₀ :: rest).toFinset) b a :=
      hp.rec .refl fun _ hbc ih ↦ .trans (.single (by
        rcases hbc with h' | h' | h' | h' <;> simp only [gridDualAdj, h', true_or, or_true])) ih
    have hreach : ∀ k b, b ∈ (stepReach (b₀ :: rest))^[k] [b₀] →
        b ∈ b₀ :: rest ∧ Relation.ReflTransGen (gridDualAdj (b₀ :: rest).toFinset) b₀ b :=
      Nat.rec (fun _ hb ↦ (List.mem_singleton.mp hb) ▸ ⟨List.mem_cons_self, .refl⟩)
        fun _ ih _ hb ↦ by
          rw [Function.iterate_succ_apply'] at hb
          simp only [stepReach, List.mem_filter, List.any_eq_true, Bool.or_eq_true,
            boxEqB_eq_true] at hb
          obtain ⟨hbL, a, ha, rfl | hadj⟩ := hb
          exacts [ih _ ha,
            let ⟨haL, hp⟩ := ih a ha; ⟨hbL, hp.tail (gridDualAdj_of_adjB haL hbL hadj)⟩]
    simp only [checkDualConnectedB, List.all_eq_true, List.any_eq_true, boxEqB_eq_true] at h
    have hall b (hb : b ∈ b₀ :: rest) := let ⟨_, ha, he⟩ := h b hb; he ▸ (hreach fuel _ ha).2
    exact fun b₁ hb₁ b₂ hb₂ ↦
      (hsym (hall b₁ (List.mem_toFinset.mp hb₁))).trans (hall b₂ (List.mem_toFinset.mp hb₂))
/-- Computable check of the planar no-holes Euler formula `F + V = E^h + E^v + 1`. -/
@[expose] def checkEulerB (L : List (GridBox m)) : Bool := L.length + (listIntVerts L).length ==
  (listHEdges L).length + (listHEdges (L.map GridBox.transpose)).length + 1
private lemma gridEulerFormula_of_check {L : List (GridBox m)} (hnd : L.Nodup)
    (h : checkEulerB L = true) : gridEulerFormula L.toFinset := by
  rw [gridEulerFormula, List.toFinset_card_of_nodup hnd, card_gridIntVerts_eq,
    card_gridHEdges_eq hnd, card_gridVEdges_eq_transpose,
    show L.toFinset.image GridBox.transpose = (L.map GridBox.transpose).toFinset by ext; simp,
    card_gridHEdges_eq (hnd.map GridBox.transpose_injective)]
  simpa [checkEulerB] using h

/-- Greedily walk right along chained horizontal grid edges up to a step bound. -/
@[expose] def walkRightB (he : List (GridHEdge m)) : ℕ → GridHEdge m → List (GridHEdge m)
  | 0, e => [e]
  | k + 1, e => match he.find? (fun e' ↦ e'.y.1 == e.y.1 && e'.x₀.1 == e.x₁.1) with
    | none => [e] | some e' => e :: walkRightB he k e'
/-- Assemble a `GridHSeg` from a nonempty chain of horizontal grid edges. -/
@[expose] def mkGridHSeg? : List (GridHEdge m) → Option (GridHSeg m)
  | [] => none
  | e₀ :: rest =>
    let last := (e₀ :: rest).getLast (List.cons_ne_nil _ _)
    if h : e₀.x₀ < last.x₁ then some ⟨e₀.y, e₀.x₀, last.x₁, h, e₀ :: rest,
      (e₀.x₀, e₀.y) :: (e₀ :: rest).map fun e ↦ (e.x₁, e₀.y)⟩ else none
/-- Computable extraction of maximal horizontal segments from a grid box list. -/
@[expose] def listHSegs (L : List (GridBox m)) : List (GridHSeg m) :=
  let he := listHEdges L
  (he.filter fun e ↦ !(he.any fun e' ↦ e'.y.1 == e.y.1 && e'.x₁.1 == e.x₀.1)).filterMap
    fun e₀ ↦ mkGridHSeg? (walkRightB he m e₀)
/-- Computable check that consecutive horizontal grid edges chain end-to-end. -/
@[expose] def hChainB : List (GridHEdge m) → Bool
  | [] => true | [_] => true | e₁ :: e₂ :: rest => (e₁.x₁.1 == e₂.x₀.1) && hChainB (e₂ :: rest)
private lemma hChain_of_hChainB : ∀ {es : List (GridHEdge m)}, hChainB es = true →
    ∀ i (hi : i + 1 < es.length), (es[i]).x₁ = (es[i + 1]).x₀
  | [], _, _, hi | [_], _, _, hi => by simp at hi
  | _ :: _ :: _, h, 0, _ => Fin.ext (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).1)
  | _ :: _ :: _, h, k + 1, hi =>
    hChain_of_hChainB (Bool.and_eq_true _ _ |>.mp h).2 k (by simpa using hi)
/-- Computable check that `gs` is a valid maximal horizontal segment of `he`. -/
@[expose] def checkMaximalHSegB (he : List (GridHEdge m)) (gs : GridHSeg m) : Bool :=
  match gs.edges with
  | [] => false
  | e₀ :: rest =>
    let es := e₀ :: rest; let last := es.getLast (List.cons_ne_nil _ _)
    es.all (fun e ↦ he.any (fun e' ↦ boxEqB e'.bot e.bot && boxEqB e'.top e.top) &&
      e.y.1 == gs.y.1) && (e₀.x₀.1 == gs.x₀.1) && (last.x₁.1 == gs.x₁.1) && hChainB es &&
    (gs.vertices == (gs.x₀, gs.y) :: es.map fun e ↦ (e.x₁, gs.y)) &&
    !(he.any fun e' ↦ e'.y.1 == gs.y.1 && e'.x₁.1 == gs.x₀.1) &&
    !(he.any fun e' ↦ e'.y.1 == gs.y.1 && e'.x₀.1 == gs.x₁.1)
/-- Computable check that `segs` is the complete set of maximal horizontal segments of `L`. -/
@[expose] def checkCompleteHSegsB (L : List (GridBox m)) (segs : List (GridHSeg m)) : Bool :=
  let he := listHEdges L
  segs.all (checkMaximalHSegB he) && he.all (fun e ↦ segs.any fun gs ↦ gs.edges.any fun e' ↦
    boxEqB e'.bot e.bot && boxEqB e'.top e.top)
/-- Soundness of `checkCompleteHSegsB`. -/
theorem isCompleteGridHSegs_of_check {L : List (GridBox m)}
    {segs : List (GridHSeg m)} (h : checkCompleteHSegsB L segs = true) :
    IsCompleteGridHSegs L.toFinset segs.toFinset := by
  simp only [checkCompleteHSegsB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun gs hgs ↦ ?_, fun p hp ↦ ?_⟩
  · have hm := h.1 gs (List.mem_toFinset.mp hgs); simp only [checkMaximalHSegB] at hm
    cases hedges : gs.edges with | nil => simp [hedges] at hm | cons e₀ rest =>
      rw [hedges] at hm; simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
        List.any_eq_true, List.any_eq_false, boxEqB_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨⟨⟨⟨⟨hmem, hhd⟩, hlst⟩, hch⟩, hvs⟩, hleft⟩, hright⟩ := hm
      refine ⟨by simp [hedges], fun e he ↦ let ⟨⟨_, he', hb, ht⟩, hy⟩ := hmem e (hedges ▸ he)
          ⟨GridHEdge.ext hb ht ▸ mem_listHEdges_iff.mp he', Fin.ext hy⟩,
        by simp only [hedges, List.head_cons]; exact Fin.ext hhd,
        by simpa [hedges] using Fin.ext hlst,
        hChain_of_hChainB (by simpa [hedges] using hch), by simpa [hedges] using hvs,
        fun p hp ⟨h1, h2⟩ ↦ let h' := (Finset.mem_filter.mp hp).2; hleft ⟨p.1, p.2, h'.1, h'.2⟩
          (mem_listHEdges_iff.mpr hp) ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩,
        fun p hp ⟨h1, h2⟩ ↦ let h' := (Finset.mem_filter.mp hp).2; hright ⟨p.1, p.2, h'.1, h'.2⟩
          (mem_listHEdges_iff.mpr hp) ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩⟩
  · have hc := h.2 ⟨p.1, p.2, (Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2⟩
      (mem_listHEdges_iff.mpr hp)
    simp only [List.any_eq_true, Bool.and_eq_true, boxEqB_eq_true] at hc
    obtain ⟨gs, hgs, e', he', hb, ht⟩ := hc
    exact ⟨gs, List.mem_toFinset.mpr hgs, e', he', Prod.ext hb ht⟩
/-- Soundness of `checkCompleteHSegsB` for the transposed (vertical) segments. -/
theorem isCompleteVSegs_of_check {L : List (GridBox m)} {vsL : List (GridHSeg m)}
    (h : checkCompleteHSegsB (L.map GridBox.transpose) vsL = true) :
    IsCompleteGridHSegs (L.toFinset.image GridBox.transpose) vsL.toFinset :=
  (show L.toFinset.image GridBox.transpose = (L.map GridBox.transpose).toFinset by ext; simp) ▸
    isCompleteGridHSegs_of_check h
/-- Computable duplicate-freedom check parameterized by a reflexive `Bool` equality test. -/
@[expose] def nodupByB {α : Type*} (eqB : α → α → Bool) : List α → Bool
  | [] => true | a :: rest => !(rest.any (eqB a)) && nodupByB eqB rest
private lemma nodup_of_nodupByB {α : Type*} {eqB : α → α → Bool} (hrefl : ∀ a, eqB a a = true) :
    ∀ {L : List α}, nodupByB eqB L = true → L.Nodup
  | [], _ => .nil
  | a :: rest, h => by
    simp only [nodupByB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    exact List.nodup_cons.mpr ⟨fun ha ↦ h.1 a ha (hrefl a), nodup_of_nodupByB hrefl h.2⟩
/-- Computable endpoint-key equality test on `GridHSeg m`. -/
@[expose] def hSegKeyEqB (a b : GridHSeg m) : Bool :=
  a.y.1 == b.y.1 && a.x₀.1 == b.x₀.1 && a.x₁.1 == b.x₁.1

/-- Filter grid segments whose endpoints (mapped by `sw`) both lie in `pts`. -/
@[expose] def filterSegsByPts (pts : List (Fin m × Fin m)) (sw : Fin m × Fin m → Fin m × Fin m)
    (segs : List (GridHSeg m)) : List (GridHSeg m) :=
  segs.filter fun gs ↦ pts.any (sw gs.leftEndpoint == ·) && pts.any (sw gs.rightEndpoint == ·)
/-- Computable list of free interior grid vertices of `L`. -/
@[expose] def listFreeVerts (L : List (GridBox m)) (hsL vsL : List (GridHSeg m)) :
    List (Fin m × Fin m) :=
  let hIL := filterSegsByPts (listIntVerts L) id hsL
  let vIL := filterSegsByPts (listIntVerts L) Prod.swap vsL
  (listIntVerts L).filter fun p ↦ !(hIL.any fun gs ↦ gs.vertices.any (p == ·)) &&
    !(vIL.any fun gs ↦ gs.vertices.any (p.swap == ·))
/-- Computable list of non-free interior grid vertices of `L`. -/
@[expose] def listNonFreeVerts (L : List (GridBox m)) (hsL vsL : List (GridHSeg m)) :
    List (Fin m × Fin m) :=
  let fv := listFreeVerts L hsL vsL; (listIntVerts L).filter fun p ↦ !(fv.any (p == ·))
/-- Computable list of mono-vertices of `L`. -/
@[expose] def listMonoVerts (L : List (GridBox m)) (hsL vsL : List (GridHSeg m)) :
    List (Fin m × Fin m) :=
  let hIL := filterSegsByPts (listIntVerts L) id hsL
  let vIL := filterSegsByPts (listIntVerts L) Prod.swap vsL
  (listIntVerts L).filter fun p ↦
    let onH := hIL.any fun gs ↦ gs.vertices.any (p == ·)
    let onV := vIL.any fun gs ↦ gs.vertices.any (p.swap == ·)
    (onH && !onV) || (!onH && onV)
/-- Computable list of non-endpoint mono-vertices along horizontal grid segment `gs`. -/
@[expose] def listHMonoVerts (L : List (GridBox m)) (hsL vsL : List (GridHSeg m))
    (gs : GridHSeg m) : List (Fin m × Fin m) :=
  (listMonoVerts L hsL vsL).filter fun p ↦
    gs.vertices.any (p == ·) && !(p == gs.leftEndpoint) && !(p == gs.rightEndpoint)
/-- Computable list of non-endpoint mono-vertices along transposed vertical grid segment `gs`. -/
@[expose] def listVMonoVerts (L : List (GridBox m)) (hsL vsL : List (GridHSeg m))
    (gs : GridHSeg m) : List (Fin m × Fin m) :=
  (listMonoVerts L hsL vsL).filter fun p ↦
    gs.vertices.any (p.swap == ·) && !(p == gs.leftEndpoint.swap) && !(p == gs.rightEndpoint.swap)

private lemma any_segVerts_iff (segs : List (GridHSeg m)) (q : Fin m × Fin m) :
    (segs.any fun gs ↦ gs.vertices.any (q == ·)) = true ↔ ∃ gs ∈ segs, q ∈ gs.vertices := by
  rw [List.any_eq_true]; simp only [any_beq_iff]
private lemma bool_xor_iff {b₁ b₂ : Bool} {P Q : Prop} (h₁ : b₁ = true ↔ P) (h₂ : b₂ = true ↔ Q) :
    ((b₁ && !b₂) || (!b₁ && b₂)) = true ↔ (P ∧ ¬Q) ∨ (¬P ∧ Q) := by
  cases b₁ <;> cases b₂ <;> simp [← h₁, ← h₂]
private lemma mem_toHSeg_vertices_iff {s t : Fin m → ℝ} (hs : StrictMono s) (ht : StrictMono t)
    {gs : GridHSeg m} {p : Fin m × Fin m} :
    gridPt s t p ∈ (gs.toHSeg s t hs ht).vertices ↔ p ∈ gs.vertices := by
  simp only [GridHSeg.toHSeg, List.mem_map]
  exact ⟨fun ⟨_, hq, heq⟩ ↦ gridPt_injective hs ht heq ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩
private lemma mem_toTransposedVSeg_vertices_iff {s t : Fin m → ℝ} (hs : StrictMono s)
    (ht : StrictMono t) {gs : GridHSeg m} {p : Fin m × Fin m} :
    gridPt s t p ∈ (gs.toTransposedVSeg s t hs ht).vertices ↔ p.swap ∈ gs.vertices := by
  simp only [GridHSeg.toTransposedVSeg, List.mem_map]
  exact ⟨fun ⟨_, hq, heq⟩ ↦ by rw [← gridPt_injective hs ht heq, Prod.swap_swap]; exact hq,
    fun hp ↦ ⟨p.swap, hp, by simp⟩⟩
private lemma filter_mem_eq_image {α β : Type*} [DecidableEq β]
    {S : Finset β} {A : Finset α} {f : α → β} {P : β → Prop} {Q : α → Prop}
    [DecidablePred Q] (hS : ∀ b, b ∈ S ↔ b ∈ A.image f ∧ P b)
    (hPQ : ∀ a ∈ A, P (f a) ↔ Q a) : S = (A.filter Q).image f := by
  classical
  rw [← filter_image_eq_image_filter A f P Q hPQ]; ext b; rw [hS, Finset.mem_filter]
private lemma filter_segs_eq {α : Type*} [DecidableEq α] {s t : Fin m → ℝ}
    (hs : StrictMono s) (ht : StrictMono t) {S : Finset α} {f : GridHSeg m → α} {e₁ e₂ : α → ℝ × ℝ}
    {sw : Fin m × Fin m → Fin m × Fin m} {segs : List (GridHSeg m)} {pts : List (Fin m × Fin m)}
    (hS : ∀ seg, seg ∈ S ↔ seg ∈ segs.toFinset.image f ∧
      e₁ seg ∈ pts.toFinset.image (gridPt s t) ∧ e₂ seg ∈ pts.toFinset.image (gridPt s t))
    (he₁ : ∀ gs, e₁ (f gs) = gridPt s t (sw gs.leftEndpoint) := by intro _; rfl)
    (he₂ : ∀ gs, e₂ (f gs) = gridPt s t (sw gs.rightEndpoint) := by intro _; rfl) :
    S = (filterSegsByPts pts sw segs).toFinset.image f := by
  rw [filter_mem_eq_image hS (Q := fun gs ↦ sw gs.leftEndpoint ∈ pts ∧ sw gs.rightEndpoint ∈ pts)]
  · congr 1; ext gs; simp only [filterSegsByPts, Finset.mem_filter, List.mem_toFinset,
      List.mem_filter, Bool.and_eq_true, any_beq_iff]
  · intro gs _; rw [he₁, he₂]
    simp only [mem_image_iff_of_inj (gridPt_injective hs ht), List.mem_toFinset]
private lemma monoVerts_filter_eq {s t : Fin m → ℝ} (hs : StrictMono s) (ht : StrictMono t)
    {M W : List (Fin m × Fin m)} {V : List (ℝ × ℝ)} {a b : ℝ × ℝ} {p₀ p₁ : Fin m × Fin m}
    (sw : Fin m × Fin m → Fin m × Fin m) (hV : ∀ p, gridPt s t p ∈ V ↔ sw p ∈ W)
    (ha : a = gridPt s t p₀) (hb : b = gridPt s t p₁) {S : Finset (ℝ × ℝ)}
    (hS : ∀ v, v ∈ S ↔ v ∈ V ∧ v ≠ a ∧ v ≠ b ∧ v ∈ M.toFinset.image (gridPt s t)) :
    S = (M.filter fun p ↦ W.any (sw p == ·) && !(p == p₀) && !(p == p₁)).toFinset.image
      (gridPt s t) := by
  ext v; rw [hS]; simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, Bool.and_eq_true,
    bool_not_eq_true_iff, any_beq_iff, beq_iff_eq]
  refine ⟨fun ⟨hv, hna, hnb, p, hp, h⟩ ↦ h ▸ ⟨p, ⟨hp, ⟨(hV p).mp (h ▸ hv), fun e ↦
        hna (ha ▸ h ▸ congrArg (gridPt s t) e)⟩, fun e ↦ hnb (hb ▸ h ▸ congrArg (gridPt s t) e)⟩,
        rfl⟩,
    fun ⟨p, ⟨hp, ⟨hpw, hna⟩, hnb⟩, h⟩ ↦ h ▸ ⟨(hV p).mpr hpw,
      fun e ↦ hna (gridPt_injective hs ht (e.trans ha)),
      fun e ↦ hnb (gridPt_injective hs ht (e.trans hb)), p, hp, rfl⟩⟩
private lemma mono_all_of_list {α : Type*} [DecidableEq α] {s t : Fin m → ℝ}
    (hs : StrictMono s) (ht : StrictMono t) {segs : List (GridHSeg m)} {f : GridHSeg m → α}
    {S : Finset α} (hS : S = segs.toFinset.image f) {M : GridHSeg m → List (Fin m × Fin m)}
    {IM : α → Finset (ℝ × ℝ)} (hIM : ∀ gs, IM (f gs) = (M gs).toFinset.image (gridPt s t))
    (hnd : ∀ gs, (M gs).Nodup) {P : ℕ → Prop} {pB : ℕ → Bool} (hp : ∀ n, pB n = true → P n)
    (hall : segs.all (fun g ↦ pB (M g).length) = true) : ∀ e ∈ S, P (IM e).card := by
  intro e he; obtain ⟨gs, hgs, rfl⟩ := Finset.mem_image.mp (hS ▸ he)
  rw [hIM, Finset.card_image_of_injective _ (gridPt_injective hs ht),
    List.toFinset_card_of_nodup (hnd gs)]
  exact hp _ (List.all_eq_true.mp hall gs (List.mem_toFinset.mp hgs))
end Checkers

section GridPullbacks
variable {m : ℕ} {L : List (GridBox m)} {s t : Fin m → ℝ} (hs : StrictMono s) (ht : StrictMono t)
  {hne : L.toFinset.Nonempty} {hdisj : gridDisjointOpen L.toFinset}
  {hreg : gridRegularVertices L.toFinset} {hconn : gridDualConnected L.toFinset}
  {heuler : gridEulerFormula L.toFinset} {hsL vsL : List (GridHSeg m)}
theorem hCrossCuts_mkGridTMesh (hh : IsCompleteGridHSegs L.toFinset hsL.toFinset) :
    (mkGridTMesh L.toFinset s t hs ht hne hdisj hreg hconn heuler).hCrossCuts =
      (filterSegsByPts (listBdryVerts L) id hsL).toFinset.image (GridHSeg.toHSeg s t hs ht) :=
  filter_segs_eq hs ht fun _ ↦ by
    rw [RegularTMesh.mem_hCrossCuts_iff, hSegs_mkGridTMesh hs ht hh,
      boundaryVertices_mkGridTMesh, ← toFinset_listBdryVerts]
theorem vCrossCuts_mkGridTMesh
    (hv : IsCompleteGridHSegs (L.toFinset.image GridBox.transpose) vsL.toFinset) :
    (mkGridTMesh L.toFinset s t hs ht hne hdisj hreg hconn heuler).vCrossCuts =
      (filterSegsByPts (listBdryVerts L) Prod.swap vsL).toFinset.image
        (GridHSeg.toTransposedVSeg s t hs ht) :=
  filter_segs_eq hs ht fun _ ↦ by
    rw [RegularTMesh.mem_vCrossCuts_iff, vSegs_mkGridTMesh hs ht hv,
      boundaryVertices_mkGridTMesh, ← toFinset_listBdryVerts]
theorem hInteriorLEdges_mkGridTMesh (hh : IsCompleteGridHSegs L.toFinset hsL.toFinset) :
    (mkGridTMesh L.toFinset s t hs ht hne hdisj hreg hconn heuler).hInteriorLEdges =
      (filterSegsByPts (listIntVerts L) id hsL).toFinset.image (GridHSeg.toHSeg s t hs ht) :=
  filter_segs_eq hs ht fun _ ↦ by
    rw [RegularTMesh.mem_hInteriorLEdges_iff, hSegs_mkGridTMesh hs ht hh,
      interiorVertices_mkGridTMesh, ← toFinset_listIntVerts]
theorem vInteriorLEdges_mkGridTMesh
    (hv : IsCompleteGridHSegs (L.toFinset.image GridBox.transpose) vsL.toFinset) :
    (mkGridTMesh L.toFinset s t hs ht hne hdisj hreg hconn heuler).vInteriorLEdges =
      (filterSegsByPts (listIntVerts L) Prod.swap vsL).toFinset.image
        (GridHSeg.toTransposedVSeg s t hs ht) :=
  filter_segs_eq hs ht fun _ ↦ by
    rw [RegularTMesh.mem_vInteriorLEdges_iff, vSegs_mkGridTMesh hs ht hv,
      interiorVertices_mkGridTMesh, ← toFinset_listIntVerts]
theorem freeVertices_mkGridTMesh (hh : IsCompleteGridHSegs L.toFinset hsL.toFinset)
    (hv : IsCompleteGridHSegs (L.toFinset.image GridBox.transpose) vsL.toFinset) :
    (mkGridTMesh L.toFinset s t hs ht hne hdisj hreg hconn heuler).freeVertices =
      (listFreeVerts L hsL vsL).toFinset.image (gridPt s t) := by
  refine (filter_mem_eq_image (A := (listIntVerts L).toFinset) (f := gridPt s t)
      (Q := fun p ↦ (∀ gs ∈ filterSegsByPts (listIntVerts L) id hsL, p ∉ gs.vertices) ∧
        (∀ gs ∈ filterSegsByPts (listIntVerts L) Prod.swap vsL, p.swap ∉ gs.vertices))
      (fun _ ↦ by rw [RegularTMesh.mem_freeVertices_iff, RegularTMesh.isFreeVertex_iff,
        interiorVertices_mkGridTMesh, ← toFinset_listIntVerts]) fun p _ ↦ by
      rw [hInteriorLEdges_mkGridTMesh hs ht hh, vInteriorLEdges_mkGridTMesh hs ht hv]
      simp only [Finset.mem_image, List.mem_toFinset, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, mem_toHSeg_vertices_iff,
        mem_toTransposedVSeg_vertices_iff]).trans ?_
  congr 1; ext p; simp only [listFreeVerts, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
    Bool.and_eq_true, bool_not_eq_true_iff, any_segVerts_iff, not_exists, not_and]
theorem nonFreeIntVertices_mkGridTMesh (hh : IsCompleteGridHSegs L.toFinset hsL.toFinset)
    (hv : IsCompleteGridHSegs (L.toFinset.image GridBox.transpose) vsL.toFinset) :
    (mkGridTMesh L.toFinset s t hs ht hne hdisj hreg hconn heuler).nonFreeIntVertices =
      (listNonFreeVerts L hsL vsL).toFinset.image (gridPt s t) := by
  rw [RegularTMesh.nonFreeIntVertices_def, interiorVertices_mkGridTMesh, ← toFinset_listIntVerts,
    freeVertices_mkGridTMesh hs ht hh hv, image_sdiff_of_inj (gridPt_injective hs ht)]
  congr 1; ext p; simp only [listNonFreeVerts, Finset.mem_sdiff, List.mem_toFinset, List.mem_filter,
    bool_not_eq_true_iff, any_beq_iff]
theorem monoVertices_mkGridTMesh (hh : IsCompleteGridHSegs L.toFinset hsL.toFinset)
    (hv : IsCompleteGridHSegs (L.toFinset.image GridBox.transpose) vsL.toFinset) :
    (mkGridTMesh L.toFinset s t hs ht hne hdisj hreg hconn heuler).monoVertices =
      (listMonoVerts L hsL vsL).toFinset.image (gridPt s t) := by
  refine (filter_mem_eq_image (A := (listIntVerts L).toFinset) (f := gridPt s t)
      (Q := fun p ↦ ((∃ gs ∈ filterSegsByPts (listIntVerts L) id hsL, p ∈ gs.vertices) ∧
          (∀ gs ∈ filterSegsByPts (listIntVerts L) Prod.swap vsL, p.swap ∉ gs.vertices)) ∨
        ((∀ gs ∈ filterSegsByPts (listIntVerts L) id hsL, p ∉ gs.vertices) ∧
          (∃ gs ∈ filterSegsByPts (listIntVerts L) Prod.swap vsL, p.swap ∈ gs.vertices)))
      (fun _ ↦ by rw [RegularTMesh.mem_monoVertices_iff, RegularTMesh.isMonoVertex_iff,
        interiorVertices_mkGridTMesh, ← toFinset_listIntVerts]) fun p _ ↦ by
      rw [hInteriorLEdges_mkGridTMesh hs ht hh, vInteriorLEdges_mkGridTMesh hs ht hv]
      simp only [Finset.mem_image, List.mem_toFinset, exists_exists_and_eq_and, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂, mem_toHSeg_vertices_iff,
        mem_toTransposedVSeg_vertices_iff]).trans ?_
  congr 1; ext p; simp only [listMonoVerts, Finset.mem_filter, List.mem_toFinset, List.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  rw [bool_xor_iff (any_segVerts_iff _ p) (any_segVerts_iff _ p.swap)]
  simp only [not_exists, not_and]
theorem hSeg_interiorMonoVertices_mkGridTMesh (hh : IsCompleteGridHSegs L.toFinset hsL.toFinset)
    (hv : IsCompleteGridHSegs (L.toFinset.image GridBox.transpose) vsL.toFinset) (gs : GridHSeg m) :
    (gs.toHSeg s t hs ht).interiorMonoVertices
        (mkGridTMesh L.toFinset s t hs ht hne hdisj hreg hconn heuler) =
      (listHMonoVerts L hsL vsL gs).toFinset.image (gridPt s t) :=
  monoVerts_filter_eq hs ht id (fun _ ↦ mem_toHSeg_vertices_iff hs ht) (HSeg.leftEndpoint_def _)
    (HSeg.rightEndpoint_def _) fun _ ↦ by
      rw [HSeg.mem_interiorMonoVertices_iff, ← RegularTMesh.mem_monoVertices_iff,
        monoVertices_mkGridTMesh hs ht hh hv]
theorem vSeg_interiorMonoVertices_mkGridTMesh (hh : IsCompleteGridHSegs L.toFinset hsL.toFinset)
    (hv : IsCompleteGridHSegs (L.toFinset.image GridBox.transpose) vsL.toFinset) (gs : GridHSeg m) :
    (gs.toTransposedVSeg s t hs ht).interiorMonoVertices
        (mkGridTMesh L.toFinset s t hs ht hne hdisj hreg hconn heuler) =
      (listVMonoVerts L hsL vsL gs).toFinset.image (gridPt s t) :=
  monoVerts_filter_eq hs ht Prod.swap (fun _ ↦ mem_toTransposedVSeg_vertices_iff hs ht)
    (VSeg.botEndpoint_def _) (VSeg.topEndpoint_def _) fun _ ↦ by
      rw [VSeg.mem_interiorMonoVertices_iff, ← RegularTMesh.mem_monoVertices_iff,
        monoVertices_mkGridTMesh hs ht hh hv]
end GridPullbacks

/-- Verified combinatorial grid specification whose regularity, connectivity, Euler formula, and
complete segment decompositions are discharged by computable `Bool` checkers. -/
structure CheckedGrid (m : ℕ) where
  /-- List of grid-indexed rectangular cells. -/
  L : List (GridBox m)
  /-- BFS step bound for dual connectivity. -/
  fuel : ℕ
  /-- Computed list of maximal horizontal segments. -/
  hsL : List (GridHSeg m) := listHSegs L
  /-- Computed list of maximal transposed vertical segments. -/
  vsL : List (GridHSeg m) := listHSegs (L.map GridBox.transpose)
  /-- Nonemptiness of the cell list. -/
  hne : L ≠ [] := by decide
  /-- Disjoint open cell interiors check. -/
  hdisj : checkDisjointOpenB L = true := by decide
  /-- Regularity at every vertex check. -/
  hreg : checkRegularVertsB L = true := by decide
  /-- Dual connectivity check. -/
  hconn : checkDualConnectedB L fuel = true := by decide
  /-- Duplicate-freedom of the cell list. -/
  hnd : nodupByB boxEqB L = true := by decide
  /-- No-holes Euler characteristic check. -/
  heuler : checkEulerB L = true := by decide
  /-- Completeness of horizontal segments check. -/
  hh : checkCompleteHSegsB L hsL = true := by decide
  /-- Completeness of vertical segments check. -/
  hv : checkCompleteHSegsB (L.map GridBox.transpose) vsL = true := by decide
  /-- Duplicate-freedom of horizontal segments. -/
  hndH : nodupByB hSegKeyEqB hsL = true := by decide
  /-- Duplicate-freedom of vertical segments. -/
  hndV : nodupByB hSegKeyEqB vsL = true := by decide

/-- Realize a `CheckedGrid m` as a `RegularTMesh` on strictly increasing knot vectors `s, t`. -/
def CheckedGrid.mesh {m : ℕ} (G : CheckedGrid m) (s t : Fin m → ℝ)
    (hs : StrictMono s) (ht : StrictMono t) : RegularTMesh :=
  mkGridTMesh G.L.toFinset s t hs ht (match hL : G.L, G.hne with | a :: _, _ => ⟨a, by simp⟩)
    (gridDisjointOpen_of_check G.hdisj) (gridRegularVertices_of_check G.hreg)
    (gridDualConnected_of_check G.hconn)
    (gridEulerFormula_of_check (nodup_of_nodupByB (fun _ ↦ boxEqB_eq_true.mpr rfl) G.hnd) G.heuler)

/-- Bundled Table 1 topological counts `(C^h, C^v, T^h, T^v, V, V^+)` of a regular T-mesh. -/
abbrev GridCounts (T : RegularTMesh) (hc vc hi vi iv fv : ℕ) : Prop :=
  T.numHCrossCuts = hc ∧ T.numVCrossCuts = vc ∧ T.numHInteriorLEdges = hi ∧
  T.numVInteriorLEdges = vi ∧ T.numIntVertices = iv ∧ T.numFreeVertices = fv

/-- Predicate `P` on the non-endpoint mono-vertex count of every interior `l`-edge of `T`. -/
abbrev GridMono (T : RegularTMesh) (P : ℕ → Prop) : Prop :=
  (∀ e ∈ T.hInteriorLEdges, P (e.interiorMonoVertices T).card) ∧
  (∀ e ∈ T.vInteriorLEdges, P (e.interiorMonoVertices T).card)

/-- Pullback of `nonFreeIntVertices` for `G.mesh s t hs ht`. -/
theorem CheckedGrid.nonFreeIntVertices_mesh {m : ℕ} (G : CheckedGrid m) (s t : Fin m → ℝ)
    (hs : StrictMono s) (ht : StrictMono t) :
    (G.mesh s t hs ht).nonFreeIntVertices =
      (listNonFreeVerts G.L G.hsL G.vsL).toFinset.image (gridPt s t) :=
  nonFreeIntVertices_mkGridTMesh hs ht
    (isCompleteGridHSegs_of_check G.hh) (isCompleteVSegs_of_check G.hv)

/-- Pullback of `hInteriorLEdges` for `G.mesh s t hs ht`. -/
theorem CheckedGrid.hInteriorLEdges_mesh {m : ℕ} (G : CheckedGrid m) (s t : Fin m → ℝ)
    (hs : StrictMono s) (ht : StrictMono t) :
    (G.mesh s t hs ht).hInteriorLEdges =
      (filterSegsByPts (listIntVerts G.L) id G.hsL).toFinset.image (GridHSeg.toHSeg s t hs ht) :=
  hInteriorLEdges_mkGridTMesh hs ht (isCompleteGridHSegs_of_check G.hh)

/-- Pullback of `vInteriorLEdges` for `G.mesh s t hs ht`. -/
theorem CheckedGrid.vInteriorLEdges_mesh {m : ℕ} (G : CheckedGrid m) (s t : Fin m → ℝ)
    (hs : StrictMono s) (ht : StrictMono t) :
    (G.mesh s t hs ht).vInteriorLEdges =
      (filterSegsByPts (listIntVerts G.L) Prod.swap G.vsL).toFinset.image
        (GridHSeg.toTransposedVSeg s t hs ht) :=
  vInteriorLEdges_mkGridTMesh hs ht (isCompleteVSegs_of_check G.hv)

/-- Verify all six Table 1 topological counts of `G.mesh s t hs ht` by computation. -/
theorem CheckedGrid.counts {m : ℕ} (G : CheckedGrid m) (s t : Fin m → ℝ)
    (hs : StrictMono s) (ht : StrictMono t) {hc vc hi vi iv fv : ℕ}
    (h : (filterSegsByPts (listBdryVerts G.L) id G.hsL).length = hc ∧
      (filterSegsByPts (listBdryVerts G.L) Prod.swap G.vsL).length = vc ∧
      (filterSegsByPts (listIntVerts G.L) id G.hsL).length = hi ∧
      (filterSegsByPts (listIntVerts G.L) Prod.swap G.vsL).length = vi ∧
      (listIntVerts G.L).length = iv ∧
      (listFreeVerts G.L G.hsL G.vsL).length = fv := by decide) :
    GridCounts (G.mesh s t hs ht) hc vc hi vi iv fv := by
  simp only [GridCounts, CheckedGrid.mesh, RegularTMesh.numHCrossCuts_def,
    RegularTMesh.numVCrossCuts_def, RegularTMesh.numHInteriorLEdges_def,
    RegularTMesh.numVInteriorLEdges_def, numIntVertices_mkGridTMesh,
    RegularTMesh.numFreeVertices_def]
  have hh := isCompleteGridHSegs_of_check G.hh; have hv := isCompleteVSegs_of_check G.hv
  have ndH := nodup_of_nodupByB (fun _ ↦ by simp [hSegKeyEqB]) G.hndH
  have ndV := nodup_of_nodupByB (fun _ ↦ by simp [hSegKeyEqB]) G.hndV
  have go {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β} (hf : Function.Injective f)
      {S : Finset β} {l : List α} (hS : S = l.toFinset.image f) (hnd : l.Nodup) {k : ℕ}
      (hk : l.length = k) : S.card = k := by
    rw [hS, Finset.card_image_of_injective _ hf, List.toFinset_card_of_nodup hnd, hk]
  have iH := GridHSeg.toHSeg_injective s t hs ht
  have iV := GridHSeg.toTransposedVSeg_injective s t hs ht
  exact ⟨go iH (hCrossCuts_mkGridTMesh hs ht hh) (ndH.filter _) h.1,
    go iV (vCrossCuts_mkGridTMesh hs ht hv) (ndV.filter _) h.2.1,
    go iH (hInteriorLEdges_mkGridTMesh hs ht hh) (ndH.filter _) h.2.2.1,
    go iV (vInteriorLEdges_mkGridTMesh hs ht hv) (ndV.filter _) h.2.2.2.1,
    (card_gridIntVerts_eq G.L).trans h.2.2.2.2.1,
    go (gridPt_injective hs ht) (freeVertices_mkGridTMesh hs ht hh hv)
      ((nodup_listIntVerts G.L).filter _) h.2.2.2.2.2⟩

/-- Verify a predicate `P` on the non-endpoint mono-vertex count of every interior `l`-edge of
`G.mesh s t hs ht` by computation. -/
theorem CheckedGrid.mono {m : ℕ} (G : CheckedGrid m) (s t : Fin m → ℝ)
    (hs : StrictMono s) (ht : StrictMono t) (P : ℕ → Prop) (pB : ℕ → Bool)
    (hp : ∀ n, pB n = true → P n)
    (h : (filterSegsByPts (listIntVerts G.L) id G.hsL).all
      (fun g ↦ pB (listHMonoVerts G.L G.hsL G.vsL g).length) = true ∧
      (filterSegsByPts (listIntVerts G.L) Prod.swap G.vsL).all
      (fun g ↦ pB (listVMonoVerts G.L G.hsL G.vsL g).length) = true := by decide) :
    GridMono (G.mesh s t hs ht) P :=
  have hh := isCompleteGridHSegs_of_check G.hh; have hv := isCompleteVSegs_of_check G.hv
  ⟨mono_all_of_list hs ht (hInteriorLEdges_mkGridTMesh hs ht hh)
      (hSeg_interiorMonoVertices_mkGridTMesh hs ht hh hv)
      (fun _ ↦ ((nodup_listIntVerts G.L).filter _).filter _) hp h.1,
   mono_all_of_list hs ht (vInteriorLEdges_mkGridTMesh hs ht hv)
      (vSeg_interiorMonoVertices_mkGridTMesh hs ht hh hv)
      (fun _ ↦ ((nodup_listIntVerts G.L).filter _).filter _) hp h.2⟩

/-- Convenience constructor for a `GridBox m` whose order bounds are discharged by `decide`. -/
@[expose] def mkBox {m : ℕ} (i₀ i₁ j₀ j₁ : Fin m) (hi : i₀ < i₁ := by decide)
    (hj : j₀ < j₁ := by decide) : GridBox m := ⟨i₀, i₁, j₀, j₁, hi, hj⟩

/-- Standard uniform knot vector `0, 1, …, m - 1` on `Fin m`. -/
def stdGridKnots (m : ℕ) : Fin m → ℝ := fun i ↦ (i.1 : ℝ)

@[simp]
theorem stdGridKnots_apply (m : ℕ) (i : Fin m) : stdGridKnots m i = (i.1 : ℝ) := by rfl

/-- `stdGridKnots m` is strictly increasing. -/
theorem strictMono_stdGridKnots (m : ℕ) : StrictMono (stdGridKnots m) := fun _ _ h ↦
  Nat.cast_lt.mpr h

end Papers.arxiv_1210_5312
end
end

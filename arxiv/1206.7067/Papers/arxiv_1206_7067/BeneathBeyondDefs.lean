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

public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_1206_7067.DynamicDet
public import Papers.arxiv_1206_7067.GeometryDefs
public import Papers.arxiv_1206_7067.PolytopeHRep
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1206_7067.PolytopeDiamond

/-!
# Algorithm 1 (`AlgBB`) Data Structures, Invariants, and Initialization

This module defines the data structures (`CellRecord`, `BBState`), geometric and algebraic
invariants (`BBInvariant`), base-simplex initialization (`bbInit`), and one-point insertion step
(`bbInsertStep`) for Algorithm 1 (`AlgBB`, `main.tex:374-430`) of Fisikopoulos–Peñaranda (2012).

Each cell stores its ordered vertices `C : Fin (d + 1) → ℝ^d` together with the cached adjoint
matrix `A_C^{adj}` and determinant `det(A_C)` (`(d + 1)² + 1` scalars per cell). Orientation
predicates and adjugate updates are evaluated inside `Cslib.FreeM (ArithDivQuery ℝ)` using the
repaired update vector `homogVec a - homogVec u` (matching Eqs. (3)–(4); see `ExamplesAndNotes.lean`
and `README.md` for the sign discrepancy in the printed lines `main.tex:410,415-417`).
-/

public section

namespace Papers.arxiv_1206_7067

open Set Finset Cslib
open scoped Matrix

/-! ## 1. Cell Records and Algorithm State -/

section StateDefs

/-- A `d`-simplex cell record stored by Algorithm 1 (`AlgBB`), caching the vertex tuple `verts`,
the adjoint matrix `adj = (orientationMatrix verts).adjugate`, and `det = orientationDet verts`. -/
@[ext]
structure CellRecord (d : ℕ) where
  /-- Ordered vertices `c_0, …, c_d ∈ ℝ^d` of the `d`-simplex cell. -/
  verts : Fin (d + 1) → EuclideanSpace ℝ (Fin d)
  /-- Cached adjoint matrix `A_C^{adj}` (`(d + 1) × (d + 1)` scalars). -/
  adj : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ
  /-- Cached orientation determinant `det(A_C)` (`1` scalar). -/
  det : ℝ

namespace CellRecord

/-- The underlying unordered finite vertex set of a cell record. -/
noncomputable def vertexSet {d : ℕ} (rec : CellRecord d) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.image rec.verts

theorem mem_vertexSet_iff {d : ℕ} {rec : CellRecord d} {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ rec.vertexSet ↔ ∃ i : Fin (d + 1), rec.verts i = p := by
  classical
  simp [vertexSet]

theorem coe_vertexSet {d : ℕ} (rec : CellRecord d) :
    (rec.vertexSet : Set (EuclideanSpace ℝ (Fin d))) = Set.range rec.verts := by
  classical
  ext p
  simp [vertexSet]

theorem card_vertexSet_of_indep {d : ℕ} {rec : CellRecord d}
    (hind : AffineIndependent ℝ rec.verts) :
    rec.vertexSet.card = d + 1 := by
  classical
  rw [vertexSet, Finset.card_image_of_injective _ hind.injective, Finset.card_fin]

theorem erase_mem_cellFacets {d : ℕ} {rec : CellRecord d}
    (hind : AffineIndependent ℝ rec.verts) (i : Fin (d + 1)) :
    rec.vertexSet.erase (rec.verts i) ∈ cellFacets rec.vertexSet := by
  classical
  rw [mem_cellFacets_iff]
  refine ⟨Finset.erase_subset _ _, ?_⟩
  rw [Finset.card_erase_of_mem (mem_vertexSet_iff.mpr ⟨i, rfl⟩),
    card_vertexSet_of_indep hind]
  omega

/-- Every `(d - 1)`-facet `F ∈ cellFacets rec.vertexSet` determines a unique opposite vertex
index `i : Fin (d + 1)` such that `F = rec.vertexSet.erase (rec.verts i)`. -/
theorem existsUnique_opposite_index {d : ℕ} {rec : CellRecord d}
    (hind : AffineIndependent ℝ rec.verts)
    {F : Finset (EuclideanSpace ℝ (Fin d))} (hF : F ∈ cellFacets rec.vertexSet) :
    ∃! i : Fin (d + 1), F = rec.vertexSet.erase (rec.verts i) := by
  classical
  rcases mem_cellFacets_iff.mp hF with ⟨hFsub, hFcard⟩
  have hdiff_card : (rec.vertexSet \ F).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFsub, card_vertexSet_of_indep hind, hFcard]
    omega
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have hu_mem : u ∈ rec.vertexSet \ F := by rw [hu_eq]; exact Finset.mem_singleton_self u
  obtain ⟨i, hi_eq⟩ := mem_vertexSet_iff.mp (Finset.mem_sdiff.mp hu_mem).1
  refine ⟨i, ?_, ?_⟩
  · ext y
    simp only [Finset.mem_erase, hi_eq]
    constructor
    · intro hyF
      refine ⟨fun hyu ↦ (Finset.mem_sdiff.mp hu_mem).2 (hyu ▸ hyF), hFsub hyF⟩
    · rintro ⟨hyne, hyC⟩
      by_contra hynotF
      have hy_sdiff : y ∈ rec.vertexSet \ F := Finset.mem_sdiff.mpr ⟨hyC, hynotF⟩
      rw [hu_eq, Finset.mem_singleton] at hy_sdiff
      exact hyne hy_sdiff
  · intro j hj
    have hj_notF : rec.verts j ∉ F := by rw [hj]; exact Finset.notMem_erase _ _
    have hj_sdiff : rec.verts j ∈ rec.vertexSet \ F :=
      Finset.mem_sdiff.mpr ⟨mem_vertexSet_iff.mpr ⟨j, rfl⟩, hj_notF⟩
    rw [hu_eq, Finset.mem_singleton, ← hi_eq] at hj_sdiff
    exact hind.injective hj_sdiff

/-- The number of scalar entries stored per cell record: `(d + 1)²` for `A_C^{adj}` plus `1` for
`det(A_C)`. -/
def scalarsPerCell (d : ℕ) : ℕ := (d + 1) ^ 2 + 1

theorem scalarsPerCell_eq (d : ℕ) : scalarsPerCell d = (d + 1) ^ 2 + 1 := by
  rfl

end CellRecord

/-- State maintained by Algorithm 1 (`AlgBB`, `main.tex:374-430`). -/
@[ext]
structure BBState (d : ℕ) where
  /-- List of triangulated `d`-simplex cells with cached `(adj, det)`. -/
  cells : List (CellRecord d)
  /-- Current boundary facets `Q` of `conv(S)`. -/
  hullFacets : Finset (Finset (EuclideanSpace ℝ (Fin d)))
  /-- Number of lexicographic comparison queries executed during the initial sort. -/
  sortQueries : ℕ
  /-- Arithmetic operations executed during initial `d`-simplex preprocessing. -/
  preprocOps : ℕ
  /-- Cumulative arithmetic operations executed across all post-init orientation predicates
  (including dynamic adjugate updates for visible facets). -/
  predicateOps : ℕ
  /-- Total number of post-init orientation predicates evaluated. -/
  predicateCount : ℕ
  /-- Worst-case arithmetic operation count of any single post-init orientation predicate step. -/
  maxPredicateOps : ℕ

namespace BBState

/-- The finite set of vertex sets of all cells in `st.cells`. -/
noncomputable def cellFinset {d : ℕ} (st : BBState d) :
    Finset (Finset (EuclideanSpace ℝ (Fin d))) :=
  (st.cells.map CellRecord.vertexSet).toFinset

/-- Total number of real scalars stored for cell adjoint matrices and determinants:
`t * ((d + 1)² + 1)` where `t = st.cells.length`. -/
def storageScalars {d : ℕ} (st : BBState d) : ℕ :=
  st.cells.length * CellRecord.scalarsPerCell d

theorem storageScalars_eq {d : ℕ} (st : BBState d) :
    st.storageScalars = st.cells.length * ((d + 1) ^ 2 + 1) := by
  rfl

/-- Total arithmetic operations executed (initial simplex preprocessing plus all dynamic
orientation predicates and adjugate updates). -/
def totalArithOps {d : ℕ} (st : BBState d) : ℕ :=
  st.preprocOps + st.predicateOps

theorem totalArithOps_eq {d : ℕ} (st : BBState d) :
    st.totalArithOps = st.preprocOps + st.predicateOps := by
  rfl

theorem mem_cellFinset_iff {d : ℕ} {st : BBState d} {C : Finset (EuclideanSpace ℝ (Fin d))} :
    C ∈ st.cellFinset ↔ ∃ rec ∈ st.cells, rec.vertexSet = C := by
  classical
  simp [cellFinset]

theorem card_cellFinset_of_nodup {d : ℕ} {st : BBState d}
    (hnodup : (st.cells.map CellRecord.vertexSet).Nodup) :
    st.cellFinset.card = st.cells.length := by
  classical
  rw [cellFinset, List.toFinset_card_of_nodup hnodup, List.length_map]

end BBState

end StateDefs

/-! ## 2. Beneath–Beyond Geometric and Algebraic Invariant -/

section Invariant

/-- Full geometric and algebraic invariant maintained after initialization and after every
insertion step of Algorithm 1 (`AlgBB`) on inserted points `S ⊂ ℝ^d`. -/
structure BBInvariant {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (st : BBState d) : Prop where
  /-- Cells in `st.cells` have pairwise distinct vertex sets. -/
  cells_nodup : (st.cells.map CellRecord.vertexSet).Nodup
  /-- There is at least one cell. -/
  cells_nonempty : st.cells ≠ []
  /-- Every cell's vertices are affinely independent. -/
  cells_indep : ∀ rec ∈ st.cells, AffineIndependent ℝ rec.verts
  /-- Every cell's vertices belong to `S`. -/
  cells_subset : ∀ rec ∈ st.cells, rec.vertexSet ⊆ S
  /-- Every cell caches the exact adjoint matrix and nonzero orientation determinant. -/
  cells_cache : ∀ rec ∈ st.cells,
    rec.adj = (orientationMatrix rec.verts).adjugate ∧
    rec.det = orientationDet rec.verts ∧
    rec.det ≠ 0
  /-- The cells cover `conv(S)`. -/
  triangulation_union :
    (⋃ C ∈ st.cellFinset, convexHull ℝ (C : Set (EuclideanSpace ℝ (Fin d)))) =
      convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  /-- Every pair of cells intersects along their shared face. -/
  triangulation_inter : ∀ C₁ ∈ st.cellFinset, ∀ C₂ ∈ st.cellFinset,
    convexHull ℝ (C₁ : Set (EuclideanSpace ℝ (Fin d))) ∩
      convexHull ℝ (C₂ : Set (EuclideanSpace ℝ (Fin d))) =
      convexHull ℝ ((C₁ ∩ C₂ : Finset (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d)))
  /-- Every hull facet `F ∈ st.hullFacets` belongs to a unique cell in `st.cells`
  (`main.tex:399`). -/
  facets_unique_cell : ∀ F ∈ st.hullFacets,
    ∃! rec, rec ∈ st.cells ∧ F ∈ cellFacets rec.vertexSet
  /-- Every hull facet `F ∈ st.hullFacets` is cut out by the inward supporting functional of its
  incident cell (`simplexFacetFunctional rec.verts i`). -/
  facets_supporting : ∀ F ∈ st.hullFacets, ∀ rec ∈ st.cells, ∀ i : Fin (d + 1),
    F = rec.vertexSet.erase (rec.verts i) →
    IsSupportingHyperplane (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
      (simplexFacetFunctional rec.verts i) ∧
    convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
      {x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) |
        simplexFacetFunctional rec.verts i x = 0}
  /-- Every `(d - 1)`-facet of every triangulation cell either lies on the hull boundary
  `st.hullFacets` or is shared by another distinct cell. -/
  interior_facets : ∀ C ∈ st.cellFinset, ∀ F ∈ cellFacets C,
    F ∈ st.hullFacets ∨ ∃ C₂ ∈ st.cellFinset, C₂ ≠ C ∧ F ∈ cellFacets C₂

/-- Canonical inward supporting functional assigned to each facet `F ∈ st.hullFacets` via its
unique incident cell and opposite vertex index. -/
noncomputable def facetFunctional {d : ℕ} (st : BBState d)
    (F : Finset (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
  if h : ∃ cell ∈ st.cells, ∃ i : Fin (d + 1), F = cell.vertexSet.erase (cell.verts i) then
    let cell := Classical.choose h
    let i := Classical.choose (Classical.choose_spec h).2
    simplexFacetFunctional cell.verts i
  else 0

namespace BBInvariant

/-- Construct the canonical `Triangulation S` from a valid `BBState`. -/
noncomputable def toTriangulation {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {st : BBState d} (hinv : BBInvariant S st) : Triangulation S where
  cells := st.cellFinset
  subset_points := by
    intro C hC
    rcases st.mem_cellFinset_iff.mp hC with ⟨cell, hcell, rfl⟩
    exact hinv.cells_subset cell hcell
  card_eq := by
    intro C hC
    rcases st.mem_cellFinset_iff.mp hC with ⟨cell, hcell, rfl⟩
    exact cell.card_vertexSet_of_indep (hinv.cells_indep cell hcell)
  indep := by
    intro C hC
    classical
    rcases st.mem_cellFinset_iff.mp hC with ⟨cell, hcell, rfl⟩
    have hind := hinv.cells_indep cell hcell
    let toIdx : cell.vertexSet → Fin (d + 1) :=
      fun p ↦ Classical.choose (cell.mem_vertexSet_iff.mp p.2)
    have htoIdx : ∀ p : cell.vertexSet, cell.verts (toIdx p) = p.1 :=
      fun p ↦ Classical.choose_spec (cell.mem_vertexSet_iff.mp p.2)
    let e : cell.vertexSet ≃ Fin (d + 1) :=
      Equiv.ofBijective toIdx
        ⟨fun p q hpq ↦ Subtype.ext (by rw [← htoIdx p, ← htoIdx q, hpq]),
         fun i ↦ ⟨⟨cell.verts i, cell.mem_vertexSet_iff.mpr ⟨i, rfl⟩⟩,
           hind.injective (htoIdx _)⟩⟩
    have hcomp : ((↑) : cell.vertexSet → EuclideanSpace ℝ (Fin d)) = cell.verts ∘ e := by
      ext p k
      exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) (htoIdx p).symm
    rw [hcomp]
    exact hind.comp_embedding e.toEmbedding
  union_eq := hinv.triangulation_union
  inter_eq := hinv.triangulation_inter

theorem toTriangulation_cells_card {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {st : BBState d} (hinv : BBInvariant S st) :
    hinv.toTriangulation.cells.card = st.cells.length :=
  st.card_cellFinset_of_nodup hinv.cells_nodup

theorem hullFacets_subset_triangulationFacets {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {st : BBState d} (hinv : BBInvariant S st) :
    st.hullFacets ⊆ triangulationFacets hinv.toTriangulation := by
  intro F hF
  rcases hinv.facets_unique_cell F hF with ⟨cell, ⟨hcell, hFcell⟩, _⟩
  exact mem_triangulationFacets_iff.mpr
    ⟨cell.vertexSet, st.mem_cellFinset_iff.mpr ⟨cell, hcell, rfl⟩, hFcell⟩

/-- The number of hull facets is bounded by `(d + 1) * t` (`main.tex:444-447`). -/
theorem card_hullFacets_le {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {st : BBState d} (hinv : BBInvariant S st) :
    st.hullFacets.card ≤ (d + 1) * st.cells.length := by
  calc
    st.hullFacets.card ≤ (triangulationFacets hinv.toTriangulation).card :=
      Finset.card_le_card hinv.hullFacets_subset_triangulationFacets
    _ ≤ (d + 1) * hinv.toTriangulation.cells.card :=
      card_triangulationFacets_le hinv.toTriangulation
    _ = (d + 1) * st.cells.length := by rw [hinv.toTriangulation_cells_card]

theorem facetFunctional_eq_of_mem {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {st : BBState d} (hinv : BBInvariant S st)
    {F : Finset (EuclideanSpace ℝ (Fin d))} (hF : F ∈ st.hullFacets)
    {cell : CellRecord d} (hcell : cell ∈ st.cells) {i : Fin (d + 1)}
    (hFi : F = cell.vertexSet.erase (cell.verts i)) :
    facetFunctional st F = simplexFacetFunctional cell.verts i := by
  classical
  have hex : ∃ cell' ∈ st.cells, ∃ j : Fin (d + 1), F = cell'.vertexSet.erase (cell'.verts j) :=
    ⟨cell, hcell, i, hFi⟩
  simp only [facetFunctional, hex, ↓reduceDIte]
  set cell' := Classical.choose hex
  have hcell' : cell' ∈ st.cells := (Classical.choose_spec hex).1
  set j := Classical.choose (Classical.choose_spec hex).2
  have hFj : F = cell'.vertexSet.erase (cell'.verts j) :=
    Classical.choose_spec (Classical.choose_spec hex).2
  have hFcell : F ∈ cellFacets cell.vertexSet :=
    hFi ▸ cell.erase_mem_cellFacets (hinv.cells_indep cell hcell) i
  have hFcell' : F ∈ cellFacets cell'.vertexSet :=
    hFj ▸ cell'.erase_mem_cellFacets (hinv.cells_indep cell' hcell') j
  rcases hinv.facets_unique_cell F hF with ⟨cell₀, _, huniq⟩
  have hcell_eq : cell' = cell :=
    (huniq cell' ⟨hcell', hFcell'⟩).trans (huniq cell ⟨hcell, hFcell⟩).symm
  subst hcell_eq
  rcases cell'.existsUnique_opposite_index (hinv.cells_indep cell' hcell') hFcell with
    ⟨i₀, _, hiuniq⟩
  have hij : j = i := (hiuniq j hFj).trans (hiuniq i hFi).symm
  subst hij
  rfl

/-- H-representation of `conv(S)` from `BBInvariant` (`mem_convexHull_of_forall_boundary_nonneg`).
-/
theorem mem_convexHull_iff {d : ℕ} (hd : 1 ≤ d) {S : Finset (EuclideanSpace ℝ (Fin d))}
    {st : BBState d} (hinv : BBInvariant S st) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ↔
      ∀ F ∈ st.hullFacets, 0 ≤ facetFunctional st F x := by
  have hQ_supp : ∀ F ∈ st.hullFacets,
      IsSupportingHyperplane (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
        (facetFunctional st F) ∧
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        {y ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) | facetFunctional st F y = 0} := by
    intro F hF
    rcases hinv.facets_unique_cell F hF with ⟨cell, ⟨hcell, hFcell⟩, _⟩
    rcases cell.existsUnique_opposite_index (hinv.cells_indep cell hcell) hFcell with ⟨i, hFi, _⟩
    rw [hinv.facetFunctional_eq_of_mem hF hcell hFi]
    exact hinv.facets_supporting F hF cell hcell i hFi
  constructor
  · intro hx F hF
    exact (hQ_supp F hF).1.nonneg_of_mem hx
  · intro hx
    have hTne : hinv.toTriangulation.cells.Nonempty := by
      rcases List.exists_mem_of_ne_nil st.cells hinv.cells_nonempty with ⟨cell, hcell⟩
      exact ⟨cell.vertexSet, st.mem_cellFinset_iff.mpr ⟨cell, hcell, rfl⟩⟩
    exact mem_convexHull_of_forall_boundary_nonneg hd hinv.toTriangulation hTne st.hullFacets
      (facetFunctional st) hQ_supp hinv.interior_facets hx

/-- Every ridge `R ⊆ F₀` (`|R| = d - 1`, `F₀ ∈ st.hullFacets`) belongs to exactly two facets of
`st.hullFacets` when `S` is in general position. -/
theorem ridge_card_eq_two {d : ℕ} (hd : 1 ≤ d) {S : Finset (EuclideanSpace ℝ (Fin d))}
    {st : BBState d} (hinv : BBInvariant S st) (hgp : IsGeneralPosition S)
    {F₀ R : Finset (EuclideanSpace ℝ (Fin d))} (hF₀ : F₀ ∈ st.hullFacets)
    (hRF₀ : R ⊆ F₀) (hRcard : R.card = d - 1) :
    (st.hullFacets.filter (fun F ↦ R ⊆ F)).card = 2 := by
  have hS_card : d + 1 ≤ S.card := by
    rcases List.exists_mem_of_ne_nil st.cells hinv.cells_nonempty with ⟨cell, hcell⟩
    calc
      d + 1 = cell.vertexSet.card :=
        (cell.card_vertexSet_of_indep (hinv.cells_indep cell hcell)).symm
      _ ≤ S.card := Finset.card_le_card (hinv.cells_subset cell hcell)
  have hQ_sub : ∀ F ∈ st.hullFacets, F ⊆ S ∧ F.card = d := by
    intro F hF
    rcases hinv.facets_unique_cell F hF with ⟨cell, ⟨hcell, hFcell⟩, _⟩
    rcases mem_cellFacets_iff.mp hFcell with ⟨hFsub, hFcard⟩
    exact ⟨hFsub.trans (hinv.cells_subset cell hcell), hFcard⟩
  have hQ_supp : ∀ F ∈ st.hullFacets,
      IsSupportingHyperplane (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
        (facetFunctional st F) ∧
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        {y ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) | facetFunctional st F y = 0} := by
    intro F hF
    rcases hinv.facets_unique_cell F hF with ⟨cell, ⟨hcell, hFcell⟩, _⟩
    rcases cell.existsUnique_opposite_index (hinv.cells_indep cell hcell) hFcell with ⟨i, hFi, _⟩
    rw [hinv.facetFunctional_eq_of_mem hF hcell hFi]
    exact hinv.facets_supporting F hF cell hcell i hFi
  exact card_facets_containing_ridge_eq_two hd hgp hS_card st.hullFacets (facetFunctional st)
    hQ_sub hQ_supp (hinv.mem_convexHull_iff hd) hF₀ hRF₀ hRcard

/-- Visibility test equivalence: for any hull facet `F ∈ st.hullFacets` with unique incident cell
`cell` and opposite vertex `cell.verts i`, `F` is visible from `a` iff the dynamic determinant
query `dynAdjDetQueryProg` yields `det' * cell.det < 0`. -/
theorem visible_iff_dynAdjDetQuery_mul_lt_zero {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {st : BBState d} (hinv : BBInvariant S st)
    {F : Finset (EuclideanSpace ℝ (Fin d))} (hF : F ∈ st.hullFacets)
    {cell : CellRecord d} (hcell : cell ∈ st.cells) {i : Fin (d + 1)}
    (hFi : F = cell.vertexSet.erase (cell.verts i))
    (a : EuclideanSpace ℝ (Fin d)) :
    IsVisibleFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
      (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) a ↔
    (dynAdjDetQueryProg cell.adj i (homogVec a)).eval ArithDivQuery.honest * cell.det < 0 := by
  rcases hinv.cells_cache cell hcell with ⟨hadj, hdet, _⟩
  have heval : (dynAdjDetQueryProg cell.adj i (homogVec a)).eval ArithDivQuery.honest =
      orientationDet (Function.update cell.verts i a) := by
    rw [hadj, eval_dynAdjDetQueryProg, ← orientationMatrix_update, det_orientationMatrix]
  rw [heval, hdet]
  have hind := hinv.cells_indep cell hcell
  have hF_img : (F : Set (EuclideanSpace ℝ (Fin d))) = cell.verts '' {j | j ≠ i} := by
    rw [hFi]
    ext y
    simp only [Finset.mem_coe, Finset.mem_erase, CellRecord.mem_vertexSet_iff, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hne, j, rfl⟩
      exact ⟨j, fun hji ↦ hne (congrArg cell.verts hji), rfl⟩
    · rintro ⟨j, hji, rfl⟩
      exact ⟨fun h ↦ hji (hind.injective h), j, rfl⟩
  rw [hF_img]
  have hCP : ∀ j : Fin (d + 1),
      cell.verts j ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := fun j ↦
    subset_convexHull ℝ _ (Finset.mem_coe.mpr
      (hinv.cells_subset cell hcell (cell.mem_vertexSet_iff.mpr ⟨j, rfl⟩)))
  rcases hinv.facets_supporting F hF cell hcell i hFi with ⟨hsupp, hface⟩
  have hproper : IsProperFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
      (convexHull ℝ (cell.verts '' {j | j ≠ i})) := by
    rw [isProperFace_iff]
    exact ⟨simplexFacetFunctional cell.verts i, hsupp,
      ⟨cell.verts i, hCP i, simplexFacetFunctional_self_pos hind i⟩, hF_img ▸ hface⟩
  exact isVisibleFace_simplexFacet_iff hind hCP i hproper a

end BBInvariant

end Invariant

/-! ## 3. Initialization (`bbInit`, `main.tex:387-392`) -/

section Initialization

/-- Program computing `(A^{adj}, det A)` of the initial `(d + 1) × (d + 1)` orientation matrix
from `gaussPreprocProg` by scaling `A⁻¹` by `det A` (`(d + 1)²` extra multiplications). -/
noncomputable def initialAdjDetProg {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    FreeM (ArithDivQuery ℝ) (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ × ℝ) := do
  let (Ainv, detA) ← gaussPreprocProg A
  let adjA ← qMatOfFn fun r c ↦ ArithDivQuery.doMul detA (Ainv r c)
  pure (adjA, detA)

theorem eval_initialAdjDetProg {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : IsUnit A) :
    (initialAdjDetProg A).eval ArithDivQuery.honest = (A.adjugate, A.det) := by
  simp only [initialAdjDetProg, FreeM.eval_bind, eval_gaussPreprocProg hA, FreeM.eval_pure]
  refine Prod.ext ?_ rfl
  ext r c
  rw [adjugate_eq_det_smul_inv hA, eval_qMatOfFn]
  simp [ArithDivQuery.eval_doMul]

theorem countQueries_initialAdjDetProg_le {d : ℕ}
    (oracle : {ι : Type} → ArithDivQuery ℝ ι → ι)
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    (initialAdjDetProg A).countQueries oracle ≤
      4 * (d + 1) ^ 3 + 3 * (d + 1) ^ 2 + 3 * (d + 1) := by
  simp only [initialAdjDetProg, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  have h1 := countQueries_gaussPreprocProg_le oracle A
  have h2 : (qMatOfFn fun r c ↦ ArithDivQuery.doMul ((gaussPreprocProg A).eval oracle).2
      (((gaussPreprocProg A).eval oracle).1 r c)).countQueries oracle = (d + 1) ^ 2 := by
    rw [countQueries_qMatOfFn]
    simp only [ArithDivQuery.countQueries_doMul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    ring
  omega

/-- Initialize Algorithm 1 (`AlgBB`, `main.tex:387-392`) from the first `d + 1` points
`initVerts : Fin (d + 1) → ℝ^d`, recording the sorting query count `sortQ`. -/
noncomputable def bbInit {d : ℕ} (initVerts : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (sortQ : ℕ) : BBState d :=
  let A := orientationMatrix initVerts
  let prog := initialAdjDetProg A
  let res := prog.eval ArithDivQuery.honest
  let cell : CellRecord d := ⟨initVerts, res.1, res.2⟩
  { cells := [cell]
    hullFacets := cellFacets cell.vertexSet
    sortQueries := sortQ
    preprocOps := prog.countQueries ArithDivQuery.honest
    predicateOps := 0
    predicateCount := 0
    maxPredicateOps := 0 }

theorem bbInit_cells_length {d : ℕ} (initVerts : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (sortQ : ℕ) : (bbInit initVerts sortQ).cells.length = 1 := by
  simp [bbInit]

theorem bbInit_sortQueries {d : ℕ} (initVerts : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (sortQ : ℕ) : (bbInit initVerts sortQ).sortQueries = sortQ := by
  simp [bbInit]

theorem bbInit_preprocOps_le {d : ℕ} (initVerts : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (sortQ : ℕ) :
    (bbInit initVerts sortQ).preprocOps ≤ 4 * (d + 1) ^ 3 + 3 * (d + 1) ^ 2 + 3 * (d + 1) :=
  countQueries_initialAdjDetProg_le ArithDivQuery.honest (orientationMatrix initVerts)

theorem bbInit_predicateOps {d : ℕ} (initVerts : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (sortQ : ℕ) : (bbInit initVerts sortQ).predicateOps = 0 := by
  simp [bbInit]

theorem bbInit_predicateCount {d : ℕ} (initVerts : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (sortQ : ℕ) : (bbInit initVerts sortQ).predicateCount = 0 := by
  simp [bbInit]

theorem bbInit_maxPredicateOps {d : ℕ} (initVerts : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (sortQ : ℕ) : (bbInit initVerts sortQ).maxPredicateOps = 0 := by
  simp [bbInit]

theorem bbInit_invariant {d : ℕ} (hd : 1 ≤ d) (initVerts : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hind : AffineIndependent ℝ initVerts) (sortQ : ℕ) :
    BBInvariant (Finset.univ.image initVerts) (bbInit initVerts sortQ) := by
  classical
  set A := orientationMatrix initVerts
  have hdet_orig : orientationDet initVerts ≠ 0 :=
    (affineIndependent_iff_orientationDet_ne_zero initVerts).mp hind
  have hdet_ne : A.det ≠ 0 := by
    rw [show A = orientationMatrix initVerts from rfl, det_orientationMatrix]
    exact hdet_orig
  have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  have heval : (initialAdjDetProg A).eval ArithDivQuery.honest = (A.adjugate, A.det) :=
    eval_initialAdjDetProg hA_unit
  set rec₀ : CellRecord d := ⟨initVerts, A.adjugate, A.det⟩
  have hstate : (bbInit initVerts sortQ).cells = [rec₀] := by
    simp only [bbInit, A, heval, rec₀]
  have hfacets : (bbInit initVerts sortQ).hullFacets = cellFacets rec₀.vertexSet := by
    simp only [bbInit, A, heval, rec₀]
  have hrec₀_vs : rec₀.vertexSet = Finset.univ.image initVerts := by
    simp [CellRecord.vertexSet, rec₀]
  have hcf : (bbInit initVerts sortQ).cellFinset = {rec₀.vertexSet} := by
    simp [BBState.cellFinset, hstate]
  refine
    { cells_nodup := by simp [hstate]
      cells_nonempty := by simp [hstate]
      cells_indep := by
        intro cell hcell
        rw [hstate, List.mem_singleton] at hcell; subst hcell; exact hind
      cells_subset := by
        intro cell hcell
        rw [hstate, List.mem_singleton] at hcell; subst hcell; rw [hrec₀_vs]
      cells_cache := by
        intro cell hcell
        rw [hstate, List.mem_singleton] at hcell; subst hcell
        exact ⟨rfl, det_orientationMatrix initVerts, hdet_ne⟩
      triangulation_union := by
        rw [hcf, hrec₀_vs]
        simp
      triangulation_inter := by
        intro C₁ hC₁ C₂ hC₂
        rw [hcf, Finset.mem_singleton] at hC₁ hC₂
        subst hC₁; subst hC₂
        simp
      facets_unique_cell := by
        intro F hF
        rw [hfacets] at hF
        refine ⟨rec₀, ⟨by simp [hstate], hF⟩, ?_⟩
        rintro cell ⟨hcell, _⟩
        rw [hstate, List.mem_singleton] at hcell; exact hcell
      facets_supporting := by
        intro F hF cell hcell i hFi
        rw [hstate, List.mem_singleton] at hcell; subst hcell
        have hS_eq : (Finset.univ.image initVerts : Set (EuclideanSpace ℝ (Fin d))) =
            Set.range initVerts := by ext y; simp
        have hF_eq : (F : Set (EuclideanSpace ℝ (Fin d))) = initVerts '' {j | j ≠ i} := by
          rw [hFi]
          ext y
          simp only [Finset.mem_coe, Finset.mem_erase, CellRecord.mem_vertexSet_iff,
            Set.mem_image, Set.mem_ofPred_eq, rec₀]
          constructor
          · rintro ⟨hne, j, rfl⟩
            exact ⟨j, fun hji ↦ hne (congrArg initVerts hji), rfl⟩
          · rintro ⟨j, hji, rfl⟩
            exact ⟨fun h ↦ hji (hind.injective h), j, rfl⟩
        rw [hS_eq, hF_eq]
        constructor
        · rw [isSupportingHyperplane_iff]
          refine ⟨simplexFacetFunctional_linear_ne_zero hd hind i, ?_, ?_⟩
          · intro x hx
            rw [mem_convexHull_simplex_iff_orientationDet_mul_nonneg hind] at hx
            rw [simplexFacetFunctional_apply]
            exact hx i
          · let j : Fin (d + 1) := ⟨(i.1 + 1) % (d + 1), Nat.mod_lt _ (by omega)⟩
            have hne : j ≠ i := by
              intro h
              have hval : (i.1 + 1) % (d + 1) = i.1 := congrArg Fin.val h
              have hi_lt : i.1 < d + 1 := i.isLt
              by_cases hlast : i.1 + 1 < d + 1
              · rw [Nat.mod_eq_of_lt hlast] at hval; omega
              · have heq : i.1 + 1 = d + 1 := by omega
                rw [heq, Nat.mod_self] at hval; omega
            refine ⟨initVerts j, subset_convexHull ℝ _ ⟨j, rfl⟩,
              simplexFacetFunctional_other initVerts hne⟩
        · ext x
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro hx
            refine ⟨convexHull_mono (by rintro _ ⟨j, _, rfl⟩; exact ⟨j, rfl⟩) hx, ?_⟩
            rw [← hF_eq, Finset.mem_convexHull] at hx
            rcases hx with ⟨w, _, hw1, hcm⟩
            rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
            rw [← hcm, affineMap_sum_smul _ _ _ _ hw1]
            simp only [id_eq]
            refine Finset.sum_eq_zero fun y hy ↦ ?_
            have hy' : y ∈ initVerts '' {j | j ≠ i} := by
              rw [← hF_eq]; exact Finset.mem_coe.mpr hy
            rcases hy' with ⟨j, hji, rfl⟩
            rw [simplexFacetFunctional_other initVerts hji, mul_zero]
          · rintro ⟨hx, hx0⟩
            obtain ⟨hw1, hw_comb⟩ := barycentric_coords_eq_orientationDet_div hind x
            set w := fun j ↦ orientationDet (Function.update initVerts j x) /
              orientationDet initVerts
            have hwi : w i = 0 := by
              have hm : orientationDet (Function.update initVerts i x) *
                  orientationDet initVerts = 0 := by
                rw [← simplexFacetFunctional_apply]; exact hx0
              have h0 : orientationDet (Function.update initVerts i x) = 0 :=
                (mul_eq_zero.mp hm).resolve_right hdet_orig
              simp [w, h0]
            have hw0 : ∀ j, 0 ≤ w j := by
              intro j
              have hj := (mem_convexHull_simplex_iff_orientationDet_mul_nonneg hind x).mp hx j
              have heq : w j = (orientationDet (Function.update initVerts j x) *
                  orientationDet initVerts) / orientationDet initVerts ^ 2 := by
                simp only [w]; field_simp [hdet_orig]
              rw [heq]
              exact div_nonneg hj (sq_nonneg _)
            have hset : initVerts '' {j | j ≠ i} =
                ↑((Finset.univ.filter (· ≠ i)).image initVerts) := by
              ext y; simp
            rw [hset, Finset.mem_convexHull]
            let w' : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
              if hy : ∃ j : Fin (d + 1), initVerts j = y then w (Classical.choose hy) else 0
            have hw'_val : ∀ j : Fin (d + 1), w' (initVerts j) = w j := fun j ↦ by
              have hj : ∃ k, initVerts k = initVerts j := ⟨j, rfl⟩
              simp only [w', hj, ↓reduceDIte]
              congr 1
              exact hind.injective (Classical.choose_spec hj)
            have hsum_filt : ∑ j ∈ Finset.univ.filter (· ≠ i), w j = 1 := by
              rw [← hw1, ← Finset.sum_erase_add Finset.univ w (Finset.mem_univ i), hwi, add_zero]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext j; simp
            have hsum1 : ∑ y ∈ (Finset.univ.filter (· ≠ i)).image initVerts, w' y = 1 := by
              rw [Finset.sum_image (fun a _ b _ h ↦ hind.injective h)]
              simpa [hw'_val] using hsum_filt
            refine ⟨w', fun y hy ↦ ?_, hsum1, ?_⟩
            · rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
              rw [hw'_val]; exact hw0 j
            · rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1,
                Finset.sum_image (fun a _ b _ h ↦ hind.injective h)]
              simp only [id_eq, hw'_val]
              rw [← hw_comb, ← Finset.sum_erase_add Finset.univ
                (fun j ↦ w j • initVerts j) (Finset.mem_univ i), hwi, zero_smul, add_zero]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext j; simp
      interior_facets := by
        intro C hC F hFC
        rw [hcf, Finset.mem_singleton] at hC; subst hC
        exact Or.inl (by rw [hfacets]; exact hFC) }

end Initialization

/-! ## 4. Convex-Hull Insert Helpers & Inner Facet Loop (`bbInsertStep`) -/

section InsertLoopDefs

/-- Points of `conv(insert a S)` (with `S` nonempty) are precisely the convex combinations
`(1 - t) • y + t • a` with `y ∈ conv(S)` and `t ∈ [0, 1]`. -/
theorem mem_convexHull_insert_iff {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSne : S.Nonempty)
    {a x : EuclideanSpace ℝ (Fin d)} :
    x ∈ convexHull ℝ (insert a S) ↔
      ∃ y ∈ convexHull ℝ S, ∃ t ∈ Set.Icc (0 : ℝ) 1, x = (1 - t) • y + t • a := by
  constructor
  · intro hx
    let K : Set (EuclideanSpace ℝ (Fin d)) :=
      {z | ∃ y ∈ convexHull ℝ S, ∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - t) • y + t • a}
    have hK_conv : Convex ℝ K := by
      rintro x₁ ⟨y₁, hy₁, t₁, ⟨ht₁0, ht₁1⟩, rfl⟩ x₂ ⟨y₂, hy₂, t₂, ⟨ht₂0, ht₂1⟩, rfl⟩
        α β hα hβ hαβ
      let t : ℝ := α * t₁ + β * t₂
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := by nlinarith
      by_cases h1t : 1 - t = 0
      · have hzero1 : α * (1 - t₁) = 0 := by nlinarith
        have hzero2 : β * (1 - t₂) = 0 := by nlinarith
        refine ⟨y₁, hy₁, 1, ⟨by norm_num, le_refl 1⟩, ?_⟩
        have ht_eq : t = 1 := by linarith
        have hstep : α • ((1 - t₁) • y₁ + t₁ • a) + β • ((1 - t₂) • y₂ + t₂ • a) =
            (α * (1 - t₁)) • y₁ + (β * (1 - t₂)) • y₂ + (α * t₁ + β * t₂) • a := by
          simp only [smul_add, smul_smul, add_smul]; abel
        rw [hstep, hzero1, hzero2, show α * t₁ + β * t₂ = 1 from ht_eq,
          sub_self, zero_smul, zero_smul, zero_add, zero_add]
      · have hpos : 0 < 1 - t := lt_of_le_of_ne (sub_nonneg.mpr ht1) (Ne.symm h1t)
        let w₁ : ℝ := α * (1 - t₁) / (1 - t)
        let w₂ : ℝ := β * (1 - t₂) / (1 - t)
        have hw₁ : 0 ≤ w₁ := div_nonneg (mul_nonneg hα (sub_nonneg.mpr ht₁1)) (le_of_lt hpos)
        have hw₂ : 0 ≤ w₂ := div_nonneg (mul_nonneg hβ (sub_nonneg.mpr ht₂1)) (le_of_lt hpos)
        have hw12 : w₁ + w₂ = 1 := by
          have hpos' : 1 - (α * t₁ + β * t₂) ≠ 0 := ne_of_gt hpos
          simp only [w₁, w₂, t]
          field_simp [hpos']
          linarith
        refine ⟨w₁ • y₁ + w₂ • y₂, (convex_convexHull ℝ S) hy₁ hy₂ hw₁ hw₂ hw12, t, ⟨ht0, ht1⟩, ?_⟩
        have h1 : (1 - t) * w₁ = α * (1 - t₁) := by
          simp only [w₁]; field_simp [ne_of_gt hpos]
        have h2 : (1 - t) * w₂ = β * (1 - t₂) := by
          simp only [w₂]; field_simp [ne_of_gt hpos]
        calc
          α • ((1 - t₁) • y₁ + t₁ • a) + β • ((1 - t₂) • y₂ + t₂ • a)
              = (α * (1 - t₁)) • y₁ + (β * (1 - t₂)) • y₂ + t • a := by
                simp only [t, smul_add, smul_smul, add_smul]; abel
          _ = ((1 - t) * w₁) • y₁ + ((1 - t) * w₂) • y₂ + t • a := by rw [h1, h2]
          _ = (1 - t) • (w₁ • y₁ + w₂ • y₂) + t • a := by
                simp only [smul_add, smul_smul]
    have hsub : insert a S ⊆ K := by
      rintro z (rfl | hz)
      · obtain ⟨y₀, hy₀⟩ := hSne
        exact ⟨y₀, subset_convexHull ℝ S hy₀, 1, ⟨by norm_num, le_refl 1⟩, by simp⟩
      · exact ⟨z, subset_convexHull ℝ S hz, 0, ⟨le_refl 0, by norm_num⟩, by simp⟩
    exact convexHull_min hsub hK_conv hx
  · rintro ⟨y, hy, t, ⟨ht0, ht1⟩, rfl⟩
    have hy' : y ∈ convexHull ℝ (insert a S) := convexHull_mono (Set.subset_insert a S) hy
    have ha' : a ∈ convexHull ℝ (insert a S) := subset_convexHull ℝ _ (Set.mem_insert a S)
    exact (convex_convexHull ℝ _) hy' ha' (sub_nonneg.mpr ht1) ht0 (by ring)

/-- If `F₁ ⊆ C₁` and `F₂ ⊆ C₂` inside a valid `BBInvariant` triangulation, then
`conv(F₁) ∩ conv(F₂) ⊆ conv(F₁ ∩ F₂)`. -/
theorem mem_convexHull_inter_facets {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {st : BBState d} (hinv : BBInvariant S st)
    {C₁ C₂ F₁ F₂ : Finset (EuclideanSpace ℝ (Fin d))}
    (hC₁ : C₁ ∈ st.cellFinset) (hC₂ : C₂ ∈ st.cellFinset)
    (hF₁ : F₁ ⊆ C₁) (hF₂ : F₂ ⊆ C₂)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx₁ : x ∈ convexHull ℝ (F₁ : Set (EuclideanSpace ℝ (Fin d))))
    (hx₂ : x ∈ convexHull ℝ (F₂ : Set (EuclideanSpace ℝ (Fin d)))) :
    x ∈ convexHull ℝ ((F₁ ∩ F₂ : Finset (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  let hT := hinv.toTriangulation
  have hx12 : x ∈ convexHull ℝ ((C₁ ∩ C₂ : Finset _) : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [← hinv.triangulation_inter C₁ hC₁ C₂ hC₂]
    exact ⟨convexHull_mono (by exact_mod_cast hF₁) hx₁,
      convexHull_mono (by exact_mod_cast hF₂) hx₂⟩
  have h1 : x ∈ convexHull ℝ ((F₂ ∩ (C₁ ∩ C₂) : Finset _) : Set (EuclideanSpace ℝ (Fin d))) :=
    mem_convexHull_inter_of_affineIndependent (hT.indep C₂ hC₂) hF₂
      Finset.inter_subset_right hx₂ hx12
  have hsub1 : F₂ ∩ (C₁ ∩ C₂) ⊆ C₁ := fun y hy ↦
    (Finset.mem_inter.mp (Finset.mem_inter.mp hy).2).1
  have h2 := mem_convexHull_inter_of_affineIndependent (hT.indep C₁ hC₁) hF₁ hsub1 hx₁ h1
  refine convexHull_mono ?_ h2
  intro y hy
  simp only [Finset.mem_coe, Finset.mem_inter] at hy ⊢
  exact ⟨hy.1, hy.2.1⟩

/-- The vertex set of `Function.update rec.verts i a` equals `insert a F` when
`F = rec.vertexSet.erase (rec.verts i)` and `rec.verts` is affinely independent. -/
theorem vertexSet_update_eq_insert {d : ℕ} {rec : CellRecord d}
    (hind : AffineIndependent ℝ rec.verts) {i : Fin (d + 1)}
    {F : Finset (EuclideanSpace ℝ (Fin d))} (hFi : F = rec.vertexSet.erase (rec.verts i))
    (a : EuclideanSpace ℝ (Fin d)) :
    (Finset.univ.image (Function.update rec.verts i a)) = insert a F := by
  classical
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, hFi,
    Finset.mem_erase, CellRecord.mem_vertexSet_iff]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hji : j = i
    · left; simp [hji]
    · right
      rw [Function.update_of_ne hji]
      exact ⟨fun h ↦ hji (hind.injective h), j, rfl⟩
  · rintro (rfl | ⟨hne, j, rfl⟩)
    · exact ⟨i, by simp⟩
    · have hji : j ≠ i := fun h ↦ hne (congrArg rec.verts h)
      exact ⟨j, Function.update_of_ne hji _ _⟩

/-- The `vertexSet` of a `CellRecord` formed by `Function.update cell.verts i a` equals
`insert a F`. -/
theorem CellRecord.vertexSet_update_eq_insert {d : ℕ} {cell : CellRecord d}
    (hind : AffineIndependent ℝ cell.verts) {i : Fin (d + 1)}
    {F : Finset (EuclideanSpace ℝ (Fin d))} (hFi : F = cell.vertexSet.erase (cell.verts i))
    (a : EuclideanSpace ℝ (Fin d)) (adj : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (det : ℝ) :
    (⟨Function.update cell.verts i a, adj, det⟩ : CellRecord d).vertexSet = insert a F := by
  classical
  simpa [CellRecord.vertexSet] using Papers.arxiv_1206_7067.vertexSet_update_eq_insert hind hFi a

/-- Single-facet visibility test and (if visible) dynamic adjugate update from Algorithm 1
(`main.tex:397-423`), using the repaired update vector `homogVec a - homogVec u`.
Returns `(some newCell, ops)` if `F` is visible from `a`, or `(none, ops)` otherwise. -/
noncomputable def bbFacetStep {d : ℕ} (oldCells : List (CellRecord d))
    (a : EuclideanSpace ℝ (Fin d)) (F : Finset (EuclideanSpace ℝ (Fin d))) :
    Option (CellRecord d) × ℕ :=
  if h : ∃ cell ∈ oldCells, ∃ i : Fin (d + 1), F = cell.vertexSet.erase (cell.verts i) then
    let cell := Classical.choose h
    let i := Classical.choose (Classical.choose_spec h).2
    let A := orientationMatrix cell.verts
    let detProg := dynAdjDetQueryProg cell.adj i (homogVec a)
    let det' := detProg.eval ArithDivQuery.honest
    let qOps := detProg.countQueries ArithDivQuery.honest + 1
    if det' * cell.det < 0 ∧ det' ≠ 0 then
      let updProg := dynAdjUpdateProg A cell.adj cell.det i (homogVec a)
      let res := updProg.eval ArithDivQuery.honest
      (some ⟨Function.update cell.verts i a, res.1, res.2⟩,
       qOps + updProg.countQueries ArithDivQuery.honest)
    else
      (none, qOps)
  else
    (none, 0)

/-- Per-predicate arithmetic operation bound: every facet step in Algorithm 1 executes at most
`6(d + 1)² + 3(d + 1) + 2` arithmetic operations (`O(d²)` for Theorem 1). -/
def bbPredicateOpBound (d : ℕ) : ℕ :=
  6 * (d + 1) ^ 2 + 3 * (d + 1) + 2

theorem bbPredicateOpBound_eq (d : ℕ) :
    bbPredicateOpBound d = 6 * (d + 1) ^ 2 + 3 * (d + 1) + 2 := by
  rfl

theorem bbFacetStep_ops_le {d : ℕ} (oldCells : List (CellRecord d))
    (a : EuclideanSpace ℝ (Fin d)) (F : Finset (EuclideanSpace ℝ (Fin d))) :
    (bbFacetStep oldCells a F).2 ≤ bbPredicateOpBound d := by
  classical
  simp only [bbFacetStep, bbPredicateOpBound]
  split_ifs with h hvis
  · have hq := countQueries_dynAdjDetQueryProg_le ArithDivQuery.honest
      (Classical.choose h).adj (Classical.choose (Classical.choose_spec h).2) (homogVec a)
    have hu := countQueries_dynAdjUpdateProg_le ArithDivQuery.honest
      (orientationMatrix (Classical.choose h).verts) (Classical.choose h).adj
      (Classical.choose h).det (Classical.choose (Classical.choose_spec h).2) (homogVec a)
    omega
  · have hq := countQueries_dynAdjDetQueryProg_le ArithDivQuery.honest
      (Classical.choose h).adj (Classical.choose (Classical.choose_spec h).2) (homogVec a)
    omega
  · omega

/-- Exact specification of `bbFacetStep` under `BBInvariant`. -/
theorem bbFacetStep_spec {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {st : BBState d} (hinv : BBInvariant S st)
    {a : EuclideanSpace ℝ (Fin d)}
    {F : Finset (EuclideanSpace ℝ (Fin d))} (hF : F ∈ st.hullFacets)
    {cell : CellRecord d} (hcell : cell ∈ st.cells) {i : Fin (d + 1)}
    (hFi : F = cell.vertexSet.erase (cell.verts i)) :
    (if facetFunctional st F a < 0 then
        (bbFacetStep st.cells a F).1 =
          some ⟨Function.update cell.verts i a,
                (orientationMatrix (Function.update cell.verts i a)).adjugate,
                orientationDet (Function.update cell.verts i a)⟩
     else
        (bbFacetStep st.cells a F).1 = none) := by
  classical
  have hex : ∃ cell' ∈ st.cells, ∃ j : Fin (d + 1), F = cell'.vertexSet.erase (cell'.verts j) :=
    ⟨cell, hcell, i, hFi⟩
  set cell' := Classical.choose hex
  have hcell' : cell' ∈ st.cells := (Classical.choose_spec hex).1
  set j := Classical.choose (Classical.choose_spec hex).2
  have hFj : F = cell'.vertexSet.erase (cell'.verts j) :=
    Classical.choose_spec (Classical.choose_spec hex).2
  have hFcell : F ∈ cellFacets cell.vertexSet :=
    hFi ▸ cell.erase_mem_cellFacets (hinv.cells_indep cell hcell) i
  have hFcell' : F ∈ cellFacets cell'.vertexSet :=
    hFj ▸ cell'.erase_mem_cellFacets (hinv.cells_indep cell' hcell') j
  rcases hinv.facets_unique_cell F hF with ⟨_, _, huniq⟩
  have hcell_eq : cell' = cell :=
    (huniq cell' ⟨hcell', hFcell'⟩).trans (huniq cell ⟨hcell, hFcell⟩).symm
  have hij : j = i := by
    subst hcell_eq
    rcases cell'.existsUnique_opposite_index (hinv.cells_indep cell' hcell') hFcell with
      ⟨_, _, hiuniq⟩
    exact (hiuniq j hFj).trans (hiuniq i hFi).symm
  rcases hinv.cells_cache cell hcell with ⟨hadj, hdet, hdet_ne⟩
  have hdet_eval : (dynAdjDetQueryProg cell.adj i (homogVec a)).eval ArithDivQuery.honest =
      orientationDet (Function.update cell.verts i a) := by
    rw [hadj, eval_dynAdjDetQueryProg, ← orientationMatrix_update, det_orientationMatrix]
  have hupd_eval : (dynAdjUpdateProg (orientationMatrix cell.verts) cell.adj cell.det i
      (homogVec a)).eval ArithDivQuery.honest =
      ((orientationMatrix (Function.update cell.verts i a)).adjugate,
        orientationDet (Function.update cell.verts i a)) := by
    have hdet_mat : cell.det = (orientationMatrix cell.verts).det :=
      hdet.trans (det_orientationMatrix cell.verts).symm
    have hdet_ne' : (orientationMatrix cell.verts).det ≠ 0 := by rwa [← hdet_mat]
    rw [hadj, hdet_mat, eval_dynAdjUpdateProg_field hdet_ne', ← orientationMatrix_update,
      det_orientationMatrix]
  have hphi_eq : facetFunctional st F a =
      orientationDet (Function.update cell.verts i a) * cell.det := by
    rw [hinv.facetFunctional_eq_of_mem hF hcell hFi, simplexFacetFunctional_apply, hdet]
  have hcond_iff : (orientationDet (Function.update cell.verts i a) * cell.det < 0 ∧
      orientationDet (Function.update cell.verts i a) ≠ 0) ↔ facetFunctional st F a < 0 := by
    rw [hphi_eq]
    constructor
    · exact And.left
    · intro hlt
      refine ⟨hlt, fun h0 ↦ by rw [h0, zero_mul] at hlt; exact lt_irrefl 0 hlt⟩
  simp only [bbFacetStep, hex, ↓reduceDIte]
  change (if facetFunctional st F a < 0 then
    (if (dynAdjDetQueryProg cell'.adj j (homogVec a)).eval
        ArithDivQuery.honest * cell'.det < 0 ∧
      (dynAdjDetQueryProg cell'.adj j (homogVec a)).eval
        ArithDivQuery.honest ≠ 0 then
      (some (⟨Function.update cell'.verts j a,
        ((dynAdjUpdateProg (orientationMatrix cell'.verts) cell'.adj cell'.det j (homogVec a)).eval
          ArithDivQuery.honest).1,
        ((dynAdjUpdateProg (orientationMatrix cell'.verts) cell'.adj cell'.det j (homogVec a)).eval
          ArithDivQuery.honest).2⟩ : CellRecord d), _)
    else (none, _)).1 = _ else _)
  subst hcell_eq
  subst hij
  rw [hdet_eval, hupd_eval]
  split_ifs with h1 h2 h3
  · rfl
  · exact (h2 (hcond_iff.mpr h1)).elim
  · exact (h1 (hcond_iff.mp h3)).elim
  · rfl

/-- Structural recursion executing the inner `for F ∈ Q` loop of Algorithm 1 (`main.tex:397-423`).
Returns `(newCells, symDiffAcc, totalOps, maxOp)`. -/
noncomputable def bbLoop {d : ℕ} (oldCells : List (CellRecord d))
    (a : EuclideanSpace ℝ (Fin d)) :
    List (Finset (EuclideanSpace ℝ (Fin d))) →
    List (CellRecord d) × Finset (Finset (EuclideanSpace ℝ (Fin d))) × ℕ × ℕ
  | [] => ([], ∅, 0, 0)
  | F :: rest =>
    let (newCells, symAcc, ops, maxOp) := bbLoop oldCells a rest
    match bbFacetStep oldCells a F with
    | (some rec', stepOps) =>
      (rec' :: newCells, symmDiff (cellFacets rec'.vertexSet) symAcc,
       stepOps + ops, max stepOps maxOp)
    | (none, stepOps) =>
      (newCells, symAcc, stepOps + ops, max stepOps maxOp)

/-- One-point insertion step of Algorithm 1 (`AlgBB`, `main.tex:393-425`). -/
noncomputable def bbInsertStep {d : ℕ} (st : BBState d)
    (a : EuclideanSpace ℝ (Fin d)) : BBState d :=
  let (newCells, symAcc, stepOps, stepMax) := bbLoop st.cells a st.hullFacets.toList
  { cells := st.cells ++ newCells
    hullFacets := symmDiff st.hullFacets symAcc
    sortQueries := st.sortQueries
    preprocOps := st.preprocOps
    predicateOps := st.predicateOps + stepOps
    predicateCount := st.predicateCount + st.hullFacets.card
    maxPredicateOps := max st.maxPredicateOps stepMax }

theorem bbInsertStep_cells {d : ℕ} (st : BBState d) (a : EuclideanSpace ℝ (Fin d)) :
    (bbInsertStep st a).cells = st.cells ++ (bbLoop st.cells a st.hullFacets.toList).1 := by
  simp [bbInsertStep]

theorem bbInsertStep_hullFacets {d : ℕ} (st : BBState d) (a : EuclideanSpace ℝ (Fin d)) :
    (bbInsertStep st a).hullFacets =
      symmDiff st.hullFacets (bbLoop st.cells a st.hullFacets.toList).2.1 := by
  simp [bbInsertStep]

theorem bbInsertStep_sortQueries {d : ℕ} (st : BBState d) (a : EuclideanSpace ℝ (Fin d)) :
    (bbInsertStep st a).sortQueries = st.sortQueries := by
  simp [bbInsertStep]

theorem bbInsertStep_preprocOps {d : ℕ} (st : BBState d) (a : EuclideanSpace ℝ (Fin d)) :
    (bbInsertStep st a).preprocOps = st.preprocOps := by
  simp [bbInsertStep]

theorem bbInsertStep_predicateOps {d : ℕ} (st : BBState d) (a : EuclideanSpace ℝ (Fin d)) :
    (bbInsertStep st a).predicateOps =
      st.predicateOps + (bbLoop st.cells a st.hullFacets.toList).2.2.1 := by
  simp [bbInsertStep]

theorem bbInsertStep_predicateCount {d : ℕ} (st : BBState d) (a : EuclideanSpace ℝ (Fin d)) :
    (bbInsertStep st a).predicateCount = st.predicateCount + st.hullFacets.card := by
  simp [bbInsertStep]

theorem bbInsertStep_maxPredicateOps {d : ℕ} (st : BBState d) (a : EuclideanSpace ℝ (Fin d)) :
    (bbInsertStep st a).maxPredicateOps =
      max st.maxPredicateOps (bbLoop st.cells a st.hullFacets.toList).2.2.2 := by
  simp [bbInsertStep]

theorem bbLoop_ops_le {d : ℕ} (oldCells : List (CellRecord d))
    (a : EuclideanSpace ℝ (Fin d)) (fs : List (Finset (EuclideanSpace ℝ (Fin d)))) :
    (bbLoop oldCells a fs).2.2.1 ≤ fs.length * bbPredicateOpBound d ∧
    (bbLoop oldCells a fs).2.2.2 ≤ bbPredicateOpBound d := by
  induction fs with
  | nil => simp [bbLoop]
  | cons F rest ih =>
    rcases ih with ⟨ih1, ih2⟩
    simp only [bbLoop, List.length_cons]
    have hstep := bbFacetStep_ops_le oldCells a F
    cases h : bbFacetStep oldCells a F with
    | mk opt stepOps =>
      rw [h] at hstep
      cases opt with
      | none =>
        dsimp only
        refine ⟨?_, max_le hstep ih2⟩
        have hmul : (rest.length + 1) * bbPredicateOpBound d =
            bbPredicateOpBound d + rest.length * bbPredicateOpBound d := by ring
        rw [hmul]
        exact Nat.add_le_add hstep ih1
      | some rec' =>
        dsimp only
        refine ⟨?_, max_le hstep ih2⟩
        have hmul : (rest.length + 1) * bbPredicateOpBound d =
            bbPredicateOpBound d + rest.length * bbPredicateOpBound d := by ring
        rw [hmul]
        exact Nat.add_le_add hstep ih1

theorem bbLoop_mem_newCells_iff {d : ℕ} (oldCells : List (CellRecord d))
    (a : EuclideanSpace ℝ (Fin d)) (fs : List (Finset (EuclideanSpace ℝ (Fin d))))
    (rec' : CellRecord d) :
    rec' ∈ (bbLoop oldCells a fs).1 ↔
      ∃ F ∈ fs, (bbFacetStep oldCells a F).1 = some rec' := by
  induction fs with
  | nil => simp [bbLoop]
  | cons F rest ih =>
    simp only [bbLoop]
    cases h : bbFacetStep oldCells a F with
    | mk opt stepOps =>
      cases opt with
      | none =>
        dsimp only
        simp only [ih, List.mem_cons]
        constructor
        · rintro ⟨F', hF', hEq⟩; exact ⟨F', Or.inr hF', hEq⟩
        · rintro ⟨F', rfl | hF', hEq⟩
          · rw [h] at hEq; cases hEq
          · exact ⟨F', hF', hEq⟩
      | some r₀ =>
        dsimp only
        simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨F', hF', hEq⟩)
          · exact ⟨F, Or.inl rfl, by rw [h]⟩
          · exact ⟨F', Or.inr hF', hEq⟩
        · rintro ⟨F', rfl | hF', hEq⟩
          · rw [h] at hEq; left; exact (Option.some.inj hEq).symm
          · exact Or.inr ⟨F', hF', hEq⟩

theorem bbLoop_mem_symAcc_iff {d : ℕ} (oldCells : List (CellRecord d))
    (a : EuclideanSpace ℝ (Fin d)) (fs : List (Finset (EuclideanSpace ℝ (Fin d))))
    (G : Finset (EuclideanSpace ℝ (Fin d))) :
    G ∈ (bbLoop oldCells a fs).2.1 ↔
      Odd (fs.countP fun F ↦
        match (bbFacetStep oldCells a F).1 with
        | some rec' => decide (G ∈ cellFacets rec'.vertexSet)
        | none => false) := by
  classical
  induction fs with
  | nil => simp [bbLoop]
  | cons F rest ih =>
    simp only [bbLoop, List.countP_cons]
    cases h : bbFacetStep oldCells a F with
    | mk opt stepOps =>
      cases opt with
      | none =>
        dsimp only
        simp [ih]
      | some rec' =>
        dsimp only
        rw [Finset.mem_symmDiff, ih]
        by_cases hG : G ∈ cellFacets rec'.vertexSet
        · simp [hG, Nat.odd_add_one, Nat.not_odd_iff_even]
        · simp [hG]

theorem bbLoop_newCells_nodup {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {st : BBState d} (hinv : BBInvariant S st)
    {a : EuclideanSpace ℝ (Fin d)} (haS : a ∉ S)
    {fs : List (Finset (EuclideanSpace ℝ (Fin d)))} (hfs_sub : ∀ F ∈ fs, F ∈ st.hullFacets)
    (hfs_nodup : fs.Nodup) :
    ((bbLoop st.cells a fs).1.map CellRecord.vertexSet).Nodup := by
  classical
  induction fs with
  | nil => simp [bbLoop]
  | cons F rest ih =>
    rcases List.nodup_cons.mp hfs_nodup with ⟨hFnot, hrest_nd⟩
    have hrest_sub : ∀ G ∈ rest, G ∈ st.hullFacets := fun G hG ↦
      hfs_sub G (List.mem_cons_of_mem F hG)
    have hF_in : F ∈ st.hullFacets := hfs_sub F (List.mem_cons_self ..)
    simp only [bbLoop]
    cases h : bbFacetStep st.cells a F with
    | mk opt stepOps =>
      cases opt with
      | none => exact ih hrest_sub hrest_nd
      | some rec' =>
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hrest_sub hrest_nd⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨rec₂, hrec₂_mem, hvs_eq⟩
        rcases (bbLoop_mem_newCells_iff st.cells a rest rec₂).mp hrec₂_mem with
          ⟨F₂, hF₂_rest, hEq₂⟩
        have hF₂_in : F₂ ∈ st.hullFacets := hrest_sub F₂ hF₂_rest
        rcases hinv.facets_unique_cell F hF_in with ⟨r₁, ⟨hr₁, hFr₁⟩, _⟩
        rcases r₁.existsUnique_opposite_index (hinv.cells_indep r₁ hr₁) hFr₁ with ⟨i₁, hFi₁, _⟩
        rcases hinv.facets_unique_cell F₂ hF₂_in with ⟨r₂, ⟨hr₂, hFr₂⟩, _⟩
        rcases r₂.existsUnique_opposite_index (hinv.cells_indep r₂ hr₂) hFr₂ with ⟨i₂, hFi₂, _⟩
        have hspec₁ := bbFacetStep_spec hinv hF_in hr₁ hFi₁ (a := a)
        have hspec₂ := bbFacetStep_spec hinv hF₂_in hr₂ hFi₂ (a := a)
        have hrec'_eq : rec'.vertexSet = insert a F := by
          split_ifs at hspec₁ with hv₁
          · rw [h] at hspec₁
            have := Option.some.inj hspec₁
            rw [this, CellRecord.vertexSet]
            exact vertexSet_update_eq_insert (hinv.cells_indep r₁ hr₁) hFi₁ a
          · rw [h] at hspec₁; cases hspec₁
        have hrec₂_eq : rec₂.vertexSet = insert a F₂ := by
          split_ifs at hspec₂ with hv₂
          · rw [hEq₂] at hspec₂
            have := Option.some.inj hspec₂
            rw [this, CellRecord.vertexSet]
            exact vertexSet_update_eq_insert (hinv.cells_indep r₂ hr₂) hFi₂ a
          · rw [hEq₂] at hspec₂; cases hspec₂
        have haF : a ∉ F := fun ha ↦
          haS (hinv.cells_subset r₁ hr₁ ((mem_cellFacets_iff.mp hFr₁).1 ha))
        have haF₂ : a ∉ F₂ := fun ha ↦
          haS (hinv.cells_subset r₂ hr₂ ((mem_cellFacets_iff.mp hFr₂).1 ha))
        have hF_eq : F₂ = F := by
          have h1 : insert a F₂ = insert a F := by rw [← hrec₂_eq, ← hrec'_eq, hvs_eq]
          ext y
          by_cases hya : y = a
          · subst hya; simp [haF, haF₂]
          · have hy := Finset.ext_iff.mp h1 y
            simpa [Finset.mem_insert, hya] using hy
        exact hFnot (hF_eq ▸ hF₂_rest)

end InsertLoopDefs

end Papers.arxiv_1206_7067

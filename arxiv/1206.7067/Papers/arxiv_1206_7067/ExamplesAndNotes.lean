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
public import Papers.arxiv_1206_7067.BeneathBeyond
public import Papers.arxiv_1206_7067.BeneathBeyondDefs
public import Papers.arxiv_1206_7067.DynamicDet
public import Papers.arxiv_1206_7067.GeometryDefs
public import Papers.arxiv_1206_7067.MainResults
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Hashed Dynamic Determinants, Example 1, Source Notes & Non-Vacuity Witnesses

This module formalizes:

1. **Hashed dynamic determinants (`main.tex:486-540`)**: `HashedDynDetTable`, mapping `d`-element
   facet vertex-index keys to cached `(cell, adj, det)` entries and executing `dynAdjUpdateProg`
   upon lookup (`eval_lookupAndUpdate`).
2. **Example 1 (`main.tex:521-539`)**: the concrete 5-point 2D configuration
   `a₁ = (0, 1), a₂ = (1, 2), a₃ = (2, 1), a₄ = (1, 0), a₅ = (2, 2)`, its exact triangulation
   `T = {{a₁, a₂, a₄}, {a₂, a₃, a₄}}`, exact integer `dyn_adj` update replacing `a₄` by `a₅`
   (`det = -2 ↦ 1`, zero remainder mod `-2`), and strict visibility of edge `{a₂, a₃}` from `a₅`.
3. **Algorithm 1 sign-discrepancy counterexample (`main.tex:410, 415-417`)**:
   `algBB_literal_sign_counterexample` proves that substituting the literal printed vector
   `vec(u) - vec(a)` in lines 410 and 415–417 of Algorithm 1 yields `-5 ≠ 1 = det(A_{C'})`,
   inverts the visibility sign `(-5) * (-2) > 0`, and computes an incorrect adjugate, whereas the
   repaired vector `vec(a) - vec(u)` (consistent with Eqs. (3)–(4)) produces exact values.
4. **Joint non-vacuity witnesses (`momentCurve_generalPosition`, `nonvacuity_d2_example1`,
   `nonvacuity_d3_momentCurve`)**: concrete, non-degenerate general-position pointsets for
   arbitrary dimension `d ≥ 1` and `n ≥ 2 * d` (in particular `d = 2, n = 5` and `d = 3, n = 6`)
   inhabiting all hypotheses of Proposition 1, Theorem 1, Corollary 1, and Corollary 2.
-/

public section

namespace Papers.arxiv_1206_7067

open Set Finset Cslib
open scoped Matrix

/-! ## 1. Section 4: Hashed Dynamic Determinants (`main.tex:490-540`) -/

section HashedDynDet

/-- A cell entry in the Section 4 hashed dynamic determinants table, pairing a `CellRecord d`
with the integer vertex indices `indices : Fin (d + 1) → ℕ` used to form sorted facet hash keys
(`main.tex:504-509, 542`). -/
@[ext]
structure IndexedCellRecord (d : ℕ) where
  /-- Integer vertex indices (`1, …, n` in Example 1) of the cell's vertices. -/
  indices : Fin (d + 1) → ℕ
  /-- Underlying `CellRecord d` storing vertex coordinates, `A_C^{adj}`, and `det(A_C)`. -/
  cell : CellRecord d

/-- The `d`-element facet hash key opposite vertex `i` of an indexed cell. -/
def IndexedCellRecord.facetKey {d : ℕ} (entry : IndexedCellRecord d) (i : Fin (d + 1)) :
    Finset ℕ :=
  (Finset.univ.erase i).image entry.indices

/-- Hashed dynamic determinants lookup table (`main.tex:499-510`): maps `d`-element vertex-index
facet keys to `(entry, oppositeIndex)` of an incident cell. -/
structure HashedDynDetTable (d : ℕ) where
  /-- Lookup function returning an incident indexed cell and the column index `i` of its vertex
  opposite the queried facet key `K`. -/
  lookup : Finset ℕ → Option (IndexedCellRecord d × Fin (d + 1))

namespace HashedDynDetTable

/-- Build a `HashedDynDetTable` from a list of indexed cells by mapping every `(d - 1)`-facet key
of each cell to `(entry, oppositeIndex)` (`main.tex:504-509, 528-533`). -/
def ofCells {d : ℕ} (entries : List (IndexedCellRecord d)) : HashedDynDetTable d where
  lookup K :=
    entries.findSome? fun entry ↦
      (List.finRange (d + 1)).findSome? fun i ↦
        if entry.facetKey i = K then some (entry, i) else none

/-- Query the hash table for facet key `K` and run `dynAdjUpdateProg` to replace the opposite
vertex with `a` (`main.tex:534-538`). -/
def lookupAndUpdateProg {d : ℕ} (tbl : HashedDynDetTable d) (K : Finset ℕ)
    (a : EuclideanSpace ℝ (Fin d)) :
    Option (FreeM (ArithDivQuery ℝ) (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ × ℝ)) :=
  (tbl.lookup K).map fun (entry, i) ↦
    dynAdjUpdateProg (orientationMatrix entry.cell.verts) entry.cell.adj entry.cell.det i
      (homogVec a)

/-- Soundness and `O(d²)` operation bound of `lookupAndUpdateProg`: whenever `tbl.lookup K` hits
a valid cached cell `(entry, i)`, evaluating the returned `FreeM` program produces the exact
updated `(adjugate, det)` in at most `6(d + 1)² + (d + 1) + 1` arithmetic operations. -/
theorem eval_lookupAndUpdateProg {d : ℕ} {tbl : HashedDynDetTable d} {K : Finset ℕ}
    {entry : IndexedCellRecord d} {i : Fin (d + 1)}
    (hlookup : tbl.lookup K = some (entry, i))
    (hadj : entry.cell.adj = (orientationMatrix entry.cell.verts).adjugate)
    (hdet : entry.cell.det = orientationDet entry.cell.verts)
    (hdet_ne : entry.cell.det ≠ 0)
    (a : EuclideanSpace ℝ (Fin d)) :
    ∃ prog, tbl.lookupAndUpdateProg K a = some prog ∧
      prog.eval ArithDivQuery.honest =
        ((orientationMatrix (Function.update entry.cell.verts i a)).adjugate,
          orientationDet (Function.update entry.cell.verts i a)) ∧
      prog.countQueries ArithDivQuery.honest ≤ 6 * (d + 1) ^ 2 + (d + 1) + 1 := by
  refine ⟨dynAdjUpdateProg (orientationMatrix entry.cell.verts) entry.cell.adj entry.cell.det i
    (homogVec a), by simp [lookupAndUpdateProg, hlookup], ?_, ?_⟩
  · have hdet_mat : entry.cell.det = (orientationMatrix entry.cell.verts).det :=
      hdet.trans (det_orientationMatrix entry.cell.verts).symm
    have hdet_ne' : (orientationMatrix entry.cell.verts).det ≠ 0 := by rwa [← hdet_mat]
    rw [hadj, hdet_mat, eval_dynAdjUpdateProg_field hdet_ne', ← orientationMatrix_update,
      det_orientationMatrix]
  · exact countQueries_dynAdjUpdateProg_le _ _ _ _ _ _

end HashedDynDetTable

end HashedDynDet

/-! ## 2. Example 1 (`main.tex:521-539`) & Algorithm 1 Sign-Discrepancy Counterexample -/

section Example1AndCounterexample

/-- Helper constructing a 2D Euclidean point `(x, y) ∈ ℝ²`. -/
def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp] theorem pt2_apply_zero (x y : ℝ) : pt2 x y 0 = x := by rfl
@[simp] theorem pt2_apply_one (x y : ℝ) : pt2 x y 1 = y := by rfl

private theorem homogVec_fin2_zero (a : EuclideanSpace ℝ (Fin 2)) : homogVec a 0 = a 0 :=
  homogVec_castSucc a 0

private theorem homogVec_fin2_one (a : EuclideanSpace ℝ (Fin 2)) : homogVec a 1 = a 1 :=
  homogVec_castSucc a 1

private theorem homogVec_fin2_two (a : EuclideanSpace ℝ (Fin 2)) : homogVec a 2 = 1 :=
  homogVec_last a

/-- The five 2D points of Example 1 (`main.tex:522`):
`a₁ = (0, 1), a₂ = (1, 2), a₃ = (2, 1), a₄ = (1, 0), a₅ = (2, 2)`. -/
def ex1A1 : EuclideanSpace ℝ (Fin 2) := pt2 0 1
/-- `a₂ = (1, 2)` in Example 1. -/
def ex1A2 : EuclideanSpace ℝ (Fin 2) := pt2 1 2
/-- `a₃ = (2, 1)` in Example 1. -/
def ex1A3 : EuclideanSpace ℝ (Fin 2) := pt2 2 1
/-- `a₄ = (1, 0)` in Example 1. -/
def ex1A4 : EuclideanSpace ℝ (Fin 2) := pt2 1 0
/-- `a₅ = (2, 2)` in Example 1. -/
def ex1A5 : EuclideanSpace ℝ (Fin 2) := pt2 2 2

/-- Ordered cell `C₁ = (a₁, a₂, a₄)` of the Example 1 triangulation `T`. -/
def ex1Cell1Verts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![ex1A1, ex1A2, ex1A4]

/-- Ordered cell `C₂ = (a₂, a₃, a₄)` of the Example 1 triangulation `T`. -/
def ex1Cell2Verts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![ex1A2, ex1A3, ex1A4]

/-- Exact integer orientation matrix `A_{2,3,4}` for `(a₂, a₃, a₄)` in Example 1. -/
def ex1Mat234Int : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 2, 1; 2, 1, 0; 1, 1, 1]

/-- Exact integer adjugate matrix `A_{2,3,4}^{adj}`. -/
def ex1Adj234Int : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, -1, -1; -2, 0, 2; 1, 1, -3]

/-- Exact integer adjugate matrix `A_{2,3,5}^{adj}` after replacing `a₄` with `a₅ = (2, 2)`. -/
def ex1Adj235Int : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-1, 0, 2; 0, -1, 2; 1, 1, -3]

/-- Exact homogeneous vector `vec(a₅) = (2, 2, 1)` over `ℤ`. -/
def ex1HomogA5Int : Fin 3 → ℤ := ![2, 2, 1]

/-- Explicit 3×3 determinant computation for `orientationMatrix`. -/
private theorem orientationDet_fin2 (p q r : EuclideanSpace ℝ (Fin 2)) :
    orientationDet ![p, q, r] =
      p 0 * (q 1 - r 1) - q 0 * (p 1 - r 1) + r 0 * (p 1 - q 1) := by
  rw [← det_orientationMatrix, Matrix.det_fin_three]
  simp [orientationMatrix_apply, homogVec_fin2_zero, homogVec_fin2_one, homogVec_fin2_two]
  ring

theorem ex1Mat234Int_det : ex1Mat234Int.det = -2 := by
  rw [Matrix.det_fin_three]
  norm_num [ex1Mat234Int]

theorem ex1Mat234Int_adjugate : ex1Mat234Int.adjugate = ex1Adj234Int := by
  have hmul : ex1Adj234Int * ex1Mat234Int = (-2 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ex1Adj234Int, ex1Mat234Int, Matrix.mul_apply, Fin.sum_univ_three]
  have hdet : ex1Mat234Int.det = -2 := ex1Mat234Int_det
  have h1 : ex1Mat234Int.adjugate * ex1Mat234Int = ex1Adj234Int * ex1Mat234Int := by
    rw [Matrix.adjugate_mul, hdet, hmul]
  have hmul_adj := congrArg (· * ex1Mat234Int.adjugate) h1
  simp only [Matrix.mul_assoc, Matrix.mul_adjugate, hdet, Matrix.mul_smul,
    Matrix.mul_one] at hmul_adj
  ext i j
  have hij := congrFun (congrFun hmul_adj i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  omega

/-- **Example 1 (`main.tex:521-539`) — exact integer `dyn_adj` update**:
Starting from `A_{2,3,4}` (`det = -2`) and updating column `2` (`a₄ = (1, 0)`) to `a₅ = (2, 2)`
via `dynAdjUpdateProg` over `ℤ` yields exact determinant `1`, exact adjugate `ex1Adj235Int`,
and zero division remainders modulo `-2`. -/
theorem example1_dynAdj_int :
    (dynAdjUpdateProg ex1Mat234Int ex1Adj234Int (-2) 2 ex1HomogA5Int).eval ArithDivQuery.honest =
      (ex1Adj235Int, 1) ∧
    (ex1Mat234Int.updateCol 2 ex1HomogA5Int).det = 1 ∧
    (ex1Mat234Int.updateCol 2 ex1HomogA5Int).adjugate = ex1Adj235Int ∧
    (∀ r k : Fin 3,
      ((ex1Mat234Int.updateCol 2 ex1HomogA5Int).det • ex1Mat234Int.adjugate -
        Matrix.vecMulVec
          (ex1Mat234Int.adjugate *ᵥ (ex1HomogA5Int - fun j ↦ ex1Mat234Int j 2))
          (Pi.single (2 : Fin 3) (1 : ℤ) ᵥ* ex1Mat234Int.adjugate)) r k %
        ex1Mat234Int.det = 0) := by
  have hdet_ne : ex1Mat234Int.det ≠ 0 := by rw [ex1Mat234Int_det]; omega
  have heval := eval_dynAdjUpdateProg_int hdet_ne 2 ex1HomogA5Int
  rw [ex1Mat234Int_adjugate, ex1Mat234Int_det] at heval
  have hdet' : (ex1Mat234Int.updateCol 2 ex1HomogA5Int).det = 1 := by
    rw [Matrix.det_fin_three]
    norm_num [ex1Mat234Int, ex1HomogA5Int, Matrix.updateCol]
  have hadj' : (ex1Mat234Int.updateCol 2 ex1HomogA5Int).adjugate = ex1Adj235Int := by
    have hmul : ex1Adj235Int * (ex1Mat234Int.updateCol 2 ex1HomogA5Int) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ex1Adj235Int, ex1Mat234Int, ex1HomogA5Int, Matrix.mul_apply, Matrix.updateCol,
          Fin.sum_univ_three]
    have h1 : (ex1Mat234Int.updateCol 2 ex1HomogA5Int).adjugate *
        (ex1Mat234Int.updateCol 2 ex1HomogA5Int) =
        ex1Adj235Int * (ex1Mat234Int.updateCol 2 ex1HomogA5Int) := by
      rw [Matrix.adjugate_mul, hdet', one_smul, hmul]
    have h2 := congrArg (· * (ex1Mat234Int.updateCol 2 ex1HomogA5Int).adjugate) h1
    simp only [Matrix.mul_assoc, Matrix.mul_adjugate, hdet', one_smul, Matrix.mul_one] at h2
    exact h2
  rw [hdet', hadj'] at heval
  exact ⟨heval, hdet', hadj', adjugate_updateCol_int_mod_zero ex1Mat234Int 2 ex1HomogA5Int⟩

/-- Exact real orientation determinants and adjugates for `C₂ = (a₂, a₃, a₄)` and
`C₂' = (a₂, a₃, a₅)` in Example 1. -/
theorem example1_real_dets :
    orientationDet ex1Cell1Verts = -2 ∧
    orientationDet ex1Cell2Verts = -2 ∧
    orientationDet (Function.update ex1Cell2Verts 2 ex1A5) = 1 := by
  have h1 : orientationDet ex1Cell1Verts = -2 := by
    rw [ex1Cell1Verts, orientationDet_fin2]
    norm_num [ex1A1, ex1A2, ex1A4]
  have h2 : orientationDet ex1Cell2Verts = -2 := by
    rw [ex1Cell2Verts, orientationDet_fin2]
    norm_num [ex1A2, ex1A3, ex1A4]
  have h3 : orientationDet (Function.update ex1Cell2Verts 2 ex1A5) = 1 := by
    have hupd : Function.update ex1Cell2Verts 2 ex1A5 = ![ex1A2, ex1A3, ex1A5] := by
      ext i k; fin_cases i <;> simp [ex1Cell2Verts]
    rw [hupd, orientationDet_fin2]
    norm_num [ex1A2, ex1A3, ex1A5]
  exact ⟨h1, h2, h3⟩

/-- **Example 1 (`main.tex:528-538`) — hashed lookup + dynamic update**:
Populating `HashedDynDetTable.ofCells` with the two cells `{1,2,4}` and `{2,3,4}` of Example 1
and querying key `{2, 3}` hits `(a₂, a₃, a₄)` at opposite index `2` (`a₄`) and updates to exact
`(A_{2,3,5}^{adj}, 1)`. -/
theorem example1_hashed_lookup :
    let e1 : IndexedCellRecord 2 :=
      ⟨![1, 2, 4], ⟨ex1Cell1Verts, (orientationMatrix ex1Cell1Verts).adjugate, -2⟩⟩
    let e2 : IndexedCellRecord 2 :=
      ⟨![2, 3, 4], ⟨ex1Cell2Verts, (orientationMatrix ex1Cell2Verts).adjugate, -2⟩⟩
    let tbl := HashedDynDetTable.ofCells [e1, e2]
    tbl.lookup ({2, 3} : Finset ℕ) = some (e2, 2) ∧
    ∃ prog, tbl.lookupAndUpdateProg ({2, 3} : Finset ℕ) ex1A5 = some prog ∧
      prog.eval ArithDivQuery.honest =
        ((orientationMatrix (Function.update ex1Cell2Verts 2 ex1A5)).adjugate, 1) ∧
      prog.countQueries ArithDivQuery.honest ≤ 58 := by
  intro e1 e2 tbl
  have hk1 : ∀ i : Fin 3, e1.facetKey i ≠ ({2, 3} : Finset ℕ) := by
    intro i h
    have h3 : (3 : ℕ) ∈ e1.facetKey i := by rw [h]; simp
    rcases Finset.mem_image.mp h3 with ⟨j, _, hj⟩
    fin_cases j <;> simp [e1] at hj
  have hk2_0 : e2.facetKey 0 ≠ ({2, 3} : Finset ℕ) := by
    intro h
    have h4 : (4 : ℕ) ∈ ({2, 3} : Finset ℕ) := by
      rw [← h]; exact Finset.mem_image.mpr ⟨2, by decide, rfl⟩
    simp at h4
  have hk2_1 : e2.facetKey 1 ≠ ({2, 3} : Finset ℕ) := by
    intro h
    have h4 : (4 : ℕ) ∈ ({2, 3} : Finset ℕ) := by
      rw [← h]; exact Finset.mem_image.mpr ⟨2, by decide, rfl⟩
    simp at h4
  have hk2_2 : e2.facetKey 2 = ({2, 3} : Finset ℕ) := by
    ext x
    simp only [IndexedCellRecord.facetKey, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      and_true, Finset.mem_insert, Finset.mem_singleton, e2]
    constructor
    · rintro ⟨j, hj, rfl⟩
      fin_cases j
      · left; rfl
      · right; rfl
      · exact (hj rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
  have hlookup : tbl.lookup ({2, 3} : Finset ℕ) = some (e2, 2) := by
    simp [tbl, HashedDynDetTable.ofCells, List.finRange_succ, hk1 0, hk1 1, hk1 2,
      hk2_0, hk2_1, hk2_2]
  refine ⟨hlookup, ?_⟩
  obtain ⟨prog, hprog, heval, hcnt⟩ := HashedDynDetTable.eval_lookupAndUpdateProg hlookup
    rfl example1_real_dets.2.1.symm (by norm_num) ex1A5
  rw [example1_real_dets.2.2] at heval
  exact ⟨prog, hprog, heval, by omega⟩

/-- Literal determinant update formula printed on line 410 of Algorithm 1 (`main.tex:410`),
using `homogVec u - homogVec a` instead of `homogVec a - homogVec u`. -/
def algBBLiteralDetUpdate {d : ℕ} (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) (a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  orientationDet C +
    ((orientationMatrix C).adjugate i) ⬝ᵥ (homogVec (C i) - homogVec a)

/-- Literal adjugate update formula printed on lines 415–417 of Algorithm 1 (`main.tex:415-417`),
using `homogVec u - homogVec a` instead of `homogVec a - homogVec u`. -/
noncomputable def algBBLiteralAdjUpdate {d : ℕ} (C : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) (a : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  let Aadj := (orientationMatrix C).adjugate
  let detC := orientationDet C
  let detLit := algBBLiteralDetUpdate C i a
  let wLit := homogVec (C i) - homogVec a
  detC⁻¹ • (detLit • Aadj - Matrix.vecMulVec (Aadj *ᵥ wLit) (Aadj i))

/-- **Verified source sign-discrepancy counterexample (`main.tex:410, 415-417`,
`arXiv:1206.7067`)**:
On the valid 2D cell `C = (a₂, a₃, a₄)` from Example 1 (`AffineIndependent ℝ C`,
`orientationDet C = -2 ≠ 0`) with new exterior vertex `a = a₅ = (2, 2)` replacing `u = C 2 = a₄`:
1. the literal line-410 update with `vec(u) - vec(a)` yields `-5 ≠ 1 = orientationDet C'`,
2. the literal visibility product `(-5) * (-2) = 10 > 0` has the **opposite sign** from the
   true visibility product `1 * (-2) = -2 < 0` (misclassifying the visible facet `{a₂, a₃}` as
   non-visible),
3. the literal lines 415–417 adjugate update disagrees with `(orientationMatrix C').adjugate`
   (entry `(0, 0)` evaluates to `3 ≠ -1`), and
4. repairing `vec(u) - vec(a)` to `vec(a) - vec(u)` (matching Eqs. (3)–(4), implemented in
   `dynAdjDetQueryProg` and `dynAdjUpdateProg`) recovers the exact determinant `1`, exact
   visibility sign `1 * (-2) < 0`, and exact adjugate `(orientationMatrix C').adjugate`. -/
theorem algBB_literal_sign_counterexample :
    AffineIndependent ℝ ex1Cell2Verts ∧
    orientationDet ex1Cell2Verts = -2 ∧
    orientationDet (Function.update ex1Cell2Verts 2 ex1A5) = 1 ∧
    algBBLiteralDetUpdate ex1Cell2Verts 2 ex1A5 = -5 ∧
    algBBLiteralDetUpdate ex1Cell2Verts 2 ex1A5 ≠
      orientationDet (Function.update ex1Cell2Verts 2 ex1A5) ∧
    0 < algBBLiteralDetUpdate ex1Cell2Verts 2 ex1A5 * orientationDet ex1Cell2Verts ∧
    orientationDet (Function.update ex1Cell2Verts 2 ex1A5) * orientationDet ex1Cell2Verts < 0 ∧
    algBBLiteralAdjUpdate ex1Cell2Verts 2 ex1A5 ≠
      (orientationMatrix (Function.update ex1Cell2Verts 2 ex1A5)).adjugate ∧
    (dynAdjUpdateProg (orientationMatrix ex1Cell2Verts)
        (orientationMatrix ex1Cell2Verts).adjugate (orientationDet ex1Cell2Verts) 2
        (homogVec ex1A5)).eval ArithDivQuery.honest =
      ((orientationMatrix (Function.update ex1Cell2Verts 2 ex1A5)).adjugate, 1) := by
  have hdetC : orientationDet ex1Cell2Verts = -2 := example1_real_dets.2.1
  have hdetC' : orientationDet (Function.update ex1Cell2Verts 2 ex1A5) = 1 :=
    example1_real_dets.2.2
  have hind : AffineIndependent ℝ ex1Cell2Verts :=
    (affineIndependent_iff_orientationDet_ne_zero ex1Cell2Verts).mpr (by rw [hdetC]; norm_num)
  have hmat_cast : orientationMatrix ex1Cell2Verts = ex1Mat234Int.map (Int.cast : ℤ → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [orientationMatrix_apply, homogVec_fin2_zero, homogVec_fin2_one, homogVec_fin2_two,
        ex1Cell2Verts, ex1A2, ex1A3, ex1A4, ex1Mat234Int]
  have hadj_cast :
      (orientationMatrix ex1Cell2Verts).adjugate = ex1Adj234Int.map (Int.cast : ℤ → ℝ) := by
    rw [hmat_cast]
    change ((Int.castRingHom ℝ).mapMatrix ex1Mat234Int).adjugate =
      (Int.castRingHom ℝ).mapMatrix ex1Adj234Int
    rw [← RingHom.map_adjugate, ex1Mat234Int_adjugate]
  have hlit_det : algBBLiteralDetUpdate ex1Cell2Verts 2 ex1A5 = -5 := by
    simp only [algBBLiteralDetUpdate, hdetC, hadj_cast, dotProduct, Pi.sub_apply, Matrix.map_apply]
    rw [show (∑ x : Fin (2 + 1), _) = ∑ x : Fin 3, _ from rfl, Fin.sum_univ_three]
    simp only [ex1Cell2Verts, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      homogVec_fin2_zero, homogVec_fin2_one, homogVec_fin2_two]
    norm_num [ex1Adj234Int, ex1A4, ex1A5]
  have hmat'_cast : orientationMatrix (Function.update ex1Cell2Verts 2 ex1A5) =
      (ex1Mat234Int.updateCol 2 ex1HomogA5Int).map (Int.cast : ℤ → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [orientationMatrix_apply, homogVec_fin2_zero, homogVec_fin2_one, homogVec_fin2_two,
        ex1Cell2Verts, ex1A2, ex1A3, ex1A4, ex1A5, ex1Mat234Int, ex1HomogA5Int, Matrix.updateCol]
  have hadj'_cast : (orientationMatrix (Function.update ex1Cell2Verts 2 ex1A5)).adjugate =
      ex1Adj235Int.map (Int.cast : ℤ → ℝ) := by
    rw [hmat'_cast]
    change ((Int.castRingHom ℝ).mapMatrix (ex1Mat234Int.updateCol 2 ex1HomogA5Int)).adjugate =
      (Int.castRingHom ℝ).mapMatrix ex1Adj235Int
    rw [← RingHom.map_adjugate, example1_dynAdj_int.2.2.1]
  have hlit_adj_ne : algBBLiteralAdjUpdate ex1Cell2Verts 2 ex1A5 ≠
      (orientationMatrix (Function.update ex1Cell2Verts 2 ex1A5)).adjugate := by
    intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    simp only [algBBLiteralAdjUpdate, hdetC, hlit_det, hadj_cast, hadj'_cast, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, smul_eq_mul,
      Matrix.map_apply, Pi.sub_apply] at h00
    rw [show (∑ x : Fin (2 + 1), _) = ∑ x : Fin 3, _ from rfl, Fin.sum_univ_three] at h00
    simp only [ex1Cell2Verts, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      homogVec_fin2_zero, homogVec_fin2_one, homogVec_fin2_two] at h00
    norm_num [ex1Adj234Int, ex1Adj235Int, ex1A4, ex1A5] at h00
  have hrepaired : (dynAdjUpdateProg (orientationMatrix ex1Cell2Verts)
      (orientationMatrix ex1Cell2Verts).adjugate (orientationDet ex1Cell2Verts) 2
      (homogVec ex1A5)).eval ArithDivQuery.honest =
      ((orientationMatrix (Function.update ex1Cell2Verts 2 ex1A5)).adjugate, 1) := by
    have hdet_mat : orientationDet ex1Cell2Verts = (orientationMatrix ex1Cell2Verts).det :=
      (det_orientationMatrix ex1Cell2Verts).symm
    have hdet_ne : (orientationMatrix ex1Cell2Verts).det ≠ 0 := by rw [← hdet_mat, hdetC]; norm_num
    rw [hdet_mat, eval_dynAdjUpdateProg_field hdet_ne, ← orientationMatrix_update,
      det_orientationMatrix, hdetC']
  refine ⟨hind, hdetC, hdetC', hlit_det, by rw [hlit_det, hdetC']; norm_num,
    by rw [hlit_det, hdetC]; norm_num, by rw [hdetC', hdetC]; norm_num, hlit_adj_ne, hrepaired⟩

end Example1AndCounterexample

/-! ## 3. Non-Degenerate Joint Non-Vacuity Witnesses (Arbitrary `d ≥ 1`, `d = 2`, `d = 3`) -/

section NonVacuity

/-- Point on the `d`-dimensional moment curve `t ↦ (t, t², …, t^d) ∈ ℝ^d`. -/
def momentCurvePt (d : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k : Fin d ↦ t ^ (k.1 + 1))

theorem momentCurvePt_injective {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (momentCurvePt d) := by
  intro s t h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
  simpa [momentCurvePt] using h0

/-- Any finite collection of points on the `d`-dimensional moment curve (`d ≥ 1`) is in general
position (`IsGeneralPosition`), proved via the Vandermonde determinant (`Matrix.det_vandermonde`).
-/
theorem momentCurve_generalPosition {d : ℕ} (hd : 1 ≤ d) (ts : Finset ℝ) :
    IsGeneralPosition (ts.image (momentCurvePt d)) := by
  refine isGeneralPosition_of_orientationDet_ne_zero fun C hC hinj ↦ ?_
  have hex : ∀ j : Fin (d + 1), ∃ t ∈ ts, momentCurvePt d t = C j := fun j ↦
    Finset.mem_image.mp (hC j)
  let s : Fin (d + 1) → ℝ := fun j ↦ Classical.choose (hex j)
  have hs_eq : ∀ j : Fin (d + 1), momentCurvePt d (s j) = C j :=
    fun j ↦ (Classical.choose_spec (hex j)).2
  have hs_inj : Function.Injective s := fun j₁ j₂ h ↦
    hinj (by rw [← hs_eq j₁, ← hs_eq j₂, h])
  -- Cyclic shift permutation `σ` moves `Fin.last d` to index `0`, turning `orientationMatrix C`
  -- into `(Matrix.vandermonde s)ᵀ`.
  let σ : Equiv.Perm (Fin (d + 1)) :=
    { toFun := fun r ↦ if h0 : r.1 = 0 then Fin.last d else ⟨r.1 - 1, by omega⟩
      invFun := fun r ↦ if hL : r = Fin.last d then ⟨0, by omega⟩ else ⟨r.1 + 1, by
        have := r.isLt
        have hne : r.1 ≠ d := fun h ↦ hL (Fin.ext h)
        omega⟩
      left_inv := fun r ↦ by
        by_cases h0 : r.1 = 0
        · simp only [h0, ↓reduceDIte]
          exact Fin.ext h0.symm
        · have hne : (⟨r.1 - 1, by omega⟩ : Fin (d + 1)) ≠ Fin.last d := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp only [h0, ↓reduceDIte, hne]
          exact Fin.ext (by dsimp; omega)
      right_inv := fun r ↦ by
        by_cases hL : r = Fin.last d
        · subst hL; simp
        · simp [hL] }
  have hsubmat : (orientationMatrix C).submatrix σ id = (Matrix.vandermonde s)ᵀ := by
    ext r j
    simp only [Matrix.submatrix_apply, id_eq, orientationMatrix_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply, σ, Equiv.coe_fn_mk]
    rw [← hs_eq j]
    by_cases h0 : r.1 = 0
    · simp [h0, homogVec_last]
    · have hlt : r.1 - 1 < d := by omega
      have hcast : (⟨r.1 - 1, by omega⟩ : Fin (d + 1)) = (⟨r.1 - 1, hlt⟩ : Fin d).castSucc := rfl
      simp only [h0, ↓reduceDIte, hcast, homogVec_castSucc, momentCurvePt]
      congr 1
      omega
  have hdet_v : (Matrix.vandermonde s).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hs_inj
  have hdet_eq : ((orientationMatrix C).submatrix σ id).det =
      (Equiv.Perm.sign σ : ℝ) * (orientationMatrix C).det := by
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute',
      Matrix.det_transpose]
  rw [hsubmat, Matrix.det_transpose, det_orientationMatrix] at hdet_eq
  intro h0
  rw [h0, mul_zero] at hdet_eq
  exact hdet_v hdet_eq

/-- List of `n` distinct points on the `d`-dimensional moment curve `k ↦ (k, k², …, k^d)`. -/
def momentCurveList (d n : ℕ) : List (EuclideanSpace ℝ (Fin d)) :=
  (List.range n).map (fun k : ℕ ↦ momentCurvePt d (k : ℝ))

theorem momentCurveList_props {d n : ℕ} (hd : 1 ≤ d) :
    (momentCurveList d n).length = n ∧
    (momentCurveList d n).Nodup ∧
    IsGeneralPosition (momentCurveList d n).toFinset := by
  refine ⟨by simp [momentCurveList], ?_, ?_⟩
  · refine List.nodup_range.map fun a b h ↦ ?_
    exact Nat.cast_injective (momentCurvePt_injective hd h)
  · have hfs : (momentCurveList d n).toFinset =
        ((Finset.range n).image (Nat.cast : ℕ → ℝ)).image (momentCurvePt d) := by
      ext p
      simp [momentCurveList]
    rw [hfs]
    exact momentCurve_generalPosition hd _

/-- **Non-degenerate joint non-vacuity witness for `d = 2`, `n = 5` (Example 1 pointset)**:
All 5 points `{a₁, a₂, a₃, a₄, a₅}` of Example 1 are duplicate-free and in general position,
inhabiting every hypothesis of Theorem 1, Corollary 1 (both branches, since `2 * 2 ≤ 5`), and
Corollary 2. -/
theorem nonvacuity_d2_example1 :
    let pts : List (EuclideanSpace ℝ (Fin 2)) := [ex1A1, ex1A2, ex1A3, ex1A4, ex1A5]
    1 ≤ 2 ∧ pts.Nodup ∧ 2 + 1 ≤ pts.length ∧ 2 * 2 ≤ pts.length ∧
    IsGeneralPosition pts.toFinset := by
  intro pts
  have h12 : ex1A1 ≠ ex1A2 := fun h ↦ by
    have := congrArg (fun v ↦ v 0) h; norm_num [ex1A1, ex1A2] at this
  have h13 : ex1A1 ≠ ex1A3 := fun h ↦ by
    have := congrArg (fun v ↦ v 0) h; norm_num [ex1A1, ex1A3] at this
  have h14 : ex1A1 ≠ ex1A4 := fun h ↦ by
    have := congrArg (fun v ↦ v 0) h; norm_num [ex1A1, ex1A4] at this
  have h15 : ex1A1 ≠ ex1A5 := fun h ↦ by
    have := congrArg (fun v ↦ v 0) h; norm_num [ex1A1, ex1A5] at this
  have h23 : ex1A2 ≠ ex1A3 := fun h ↦ by
    have := congrArg (fun v ↦ v 0) h; norm_num [ex1A2, ex1A3] at this
  have h24 : ex1A2 ≠ ex1A4 := fun h ↦ by
    have := congrArg (fun v ↦ v 1) h; norm_num [ex1A2, ex1A4] at this
  have h25 : ex1A2 ≠ ex1A5 := fun h ↦ by
    have := congrArg (fun v ↦ v 0) h; norm_num [ex1A2, ex1A5] at this
  have h34 : ex1A3 ≠ ex1A4 := fun h ↦ by
    have := congrArg (fun v ↦ v 0) h; norm_num [ex1A3, ex1A4] at this
  have h35 : ex1A3 ≠ ex1A5 := fun h ↦ by
    have := congrArg (fun v ↦ v 1) h; norm_num [ex1A3, ex1A5] at this
  have h45 : ex1A4 ≠ ex1A5 := fun h ↦ by
    have := congrArg (fun v ↦ v 0) h; norm_num [ex1A4, ex1A5] at this
  refine ⟨by omega, by simp [pts, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45],
    by simp [pts], by simp [pts], ?_⟩
  refine isGeneralPosition_of_orientationDet_ne_zero fun C hC hinj ↦ ?_
  have hC_eq : C = ![C 0, C 1, C 2] := by ext i k; fin_cases i <;> rfl
  rw [hC_eq, orientationDet_fin2]
  have h0 : C 0 ∈ pts := by simpa [pts] using hC 0
  have h1 : C 1 ∈ pts := by simpa [pts] using hC 1
  have h2 : C 2 ∈ pts := by simpa [pts] using hC 2
  have hne01 : C 0 ≠ C 1 := fun h ↦ absurd (hinj h) (by decide)
  have hne02 : C 0 ≠ C 2 := fun h ↦ absurd (hinj h) (by decide)
  have hne12 : C 1 ≠ C 2 := fun h ↦ absurd (hinj h) (by decide)
  simp only [pts, List.mem_cons, List.mem_nil_iff, or_false] at h0 h1 h2
  rcases h0 with h0 | h0 | h0 | h0 | h0 <;>
    rcases h1 with h1 | h1 | h1 | h1 | h1 <;>
      rcases h2 with h2 | h2 | h2 | h2 | h2 <;>
        simp only [h0, h1, h2] at hne01 hne02 hne12 ⊢ <;>
          first | exact (hne01 rfl).elim | exact (hne02 rfl).elim | exact (hne12 rfl).elim |
            norm_num [ex1A1, ex1A2, ex1A3, ex1A4, ex1A5]

/-- **Non-degenerate joint non-vacuity witness for `d = 3`, `n = 6` (`momentCurveList 3 6`)**:
Six distinct 3D points on the moment curve `(k, k², k³)` (`k = 0, …, 5`) simultaneously inhabit
all hypotheses of Theorem 1, Corollary 1 (both branches, `2 * 3 ≤ 6`), and Corollary 2, and
produce an `algBB` triangulation with at least `3` tetrahedral cells. -/
theorem nonvacuity_d3_momentCurve :
    let pts := momentCurveList 3 6
    ∃ (hlen : 3 + 1 ≤ pts.length),
      pts.Nodup ∧ 2 * 3 ≤ pts.length ∧ IsGeneralPosition pts.toFinset ∧
      BBInvariant pts.toFinset (algBB pts hlen) ∧
      3 ≤ (algBB pts hlen).cells.length := by
  obtain ⟨hlen_eq, hnd, hgp⟩ := momentCurveList_props (d := 3) (n := 6) (by omega)
  have hlen : 3 + 1 ≤ (momentCurveList 3 6).length := by omega
  obtain ⟨hinv, ht, _⟩ := algBB_correct (by omega) (momentCurveList 3 6) hnd hlen hgp
  exact ⟨hlen, hnd, by omega, hgp, hinv, by omega⟩

end NonVacuity

end Papers.arxiv_1206_7067

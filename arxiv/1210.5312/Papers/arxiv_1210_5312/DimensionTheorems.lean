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
public import Papers.arxiv_1210_5312.CofactorSystem
public import Papers.arxiv_1210_5312.ConformalityMatrix
public import Papers.arxiv_1210_5312.SplineSpace
public import Papers.arxiv_1210_5312.TMesh

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Spline-Space Dimension Theorems

Combines the analytic-to-algebraic spline equivalence (`SplineSpace`), the cellular cofactor
decomposition (`CofactorSystem`), and the diagonalizability/mono-vertex rank theory
(`ConformalityMatrix`) to prove the main dimension theorems of Xin Li (*"On the dimension of
splines spaces over T-meshes with smoothing cofactor-conformality method"*, `arXiv:1210.5312`)
under standard Lean axioms:

* **Remark 3.2 (vanished `l`-edges)**: `ker_horizEdgeMap_eq_bot_of_lt_thresholdH` and
  `ker_vertEdgeMap_eq_bot_of_lt_thresholdV` — an interior `l`-edge with fewer than `N^h` (resp.
  `N^v`) vertices admits only the trivial vertex cofactor solution.
* **Theorem 3.3 (`\label{the:dim1}`)**: `splineSpaceEquivCofactorData` and
  `finrank_splineSpace_eq` — exact dimension formula for `splineSpace T d₁ d₂ α β` over any
  regular T-mesh `T` without holes in terms of cross-cuts, free vertices, and
  `dim(ker (conformalityMap T d₁ d₂ α β))` (generalizing the paper by not requiring
  `NoVanishedLEdges`).
* **Theorem 4.4 (`\label{the:dim2}`)**: `finrank_splineSpace_add_of_diagonalizable` (natural-number
  additive form) and `finrank_splineSpace_of_diagonalizable` (integer-cast form matching the
  paper's signed `(C^h - T^h)` and `(C^v - T^v)` terms without `ℕ`-subtraction truncation).
* **Theorem 5.1 (Section 5.2 correction theorem)**: `finrank_splineSpace_add_of_monoVertices` and
  `finrank_splineSpace_of_monoVertices` — topological dimension formula whenever every horizontal
  (resp. vertical) interior `l`-edge contains at least `N^h - 1` (resp. `N^v - 1`) non-endpoint
  mono-vertices.
-/

public section

noncomputable section

namespace Papers.arxiv_1210_5312

/-! ### 1. Vanished `l`-Edges (Remark 3.2) -/

/-- Remark 3.2 (horizontal case): if a horizontal interior `l`-edge carries strictly fewer than
`N^h = thresholdH d₁ α` distinct vertices, its edge conformality equation has only the zero
solution. -/
theorem ker_horizEdgeMap_eq_bot_of_lt_thresholdH {d₁ d₂ α β n : ℕ}
    (hα : α < d₁) (hβ : β < d₂) {x : Fin n → ℝ} (hx : Function.Injective x)
    (hn : n < thresholdH d₁ α) :
    LinearMap.ker (horizEdgeMap d₁ d₂ α β n x) = ⊥ := by
  have hle : n * (d₁ - α) ≤ d₁ + 1 := by
    by_contra hgt
    have hge : d₁ + 1 ≤ n * (d₁ - α) := by omega
    have hth := (mul_sub_ge_succ_iff_ge_thresholdH hα n).mp hge
    omega
  have hfin : Module.finrank ℝ (LinearMap.ker (horizEdgeMap d₁ d₂ α β n x)) = 0 := by
    rw [finrank_ker_horizEdgeMap_all hα hβ hx, Nat.sub_eq_zero_of_le hle, mul_zero]
  exact Submodule.finrank_eq_zero.mp hfin

/-- Remark 3.2 (vertical case): if a vertical interior `l`-edge carries strictly fewer than
`N^v = thresholdV d₂ β` distinct vertices, its edge conformality equation has only the zero
solution. -/
theorem ker_vertEdgeMap_eq_bot_of_lt_thresholdV {d₁ d₂ α β n : ℕ}
    (hα : α < d₁) (hβ : β < d₂) {y : Fin n → ℝ} (hy : Function.Injective y)
    (hn : n < thresholdV d₂ β) :
    LinearMap.ker (vertEdgeMap d₁ d₂ α β n y) = ⊥ := by
  have hle : n * (d₂ - β) ≤ d₂ + 1 := by
    by_contra hgt
    have hge : d₂ + 1 ≤ n * (d₂ - β) := by omega
    have hth := (mul_sub_ge_succ_iff_ge_thresholdV hβ n).mp hge
    omega
  have hfin : Module.finrank ℝ (LinearMap.ker (vertEdgeMap d₁ d₂ α β n y)) = 0 := by
    rw [finrank_ker_vertEdgeMap_all hα hβ hy, Nat.sub_eq_zero_of_le hle, mul_zero]
  exact Submodule.finrank_eq_zero.mp hfin

/-! ### 2. Analytic-to-Cofactor Isomorphism and Theorem 3.3 (`\label{the:dim1}`) -/

/-- The edge-divisible cell polynomial submodules `compatibleCellPolys` (`SplineSpace`) and
`cellJumpSubmodule` (`CofactorSystem`) coincide identically. -/
theorem compatibleCellPolys_eq_cellJumpSubmodule (T : RegularTMesh) (d₁ d₂ α β : ℕ) :
    compatibleCellPolys T d₁ d₂ α β = cellJumpSubmodule T d₁ d₂ α β :=
  Submodule.ext fun _ ↦ by rw [mem_compatibleCellPolys_iff, mem_cellJumpSubmodule_iff]

/-- Full `ℝ`-linear isomorphism identifying the analytic spline space `splineSpace T d₁ d₂ α β`
with the base-cell polynomial, horizontal and vertical cross-cut cofactors, free-vertex cofactors,
and the kernel of the global conformality map `conformalityMap T d₁ d₂ α β` (Section 3,
Theorem 3.3). -/
def splineSpaceEquivCofactorData (T : RegularTMesh) {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) :
    splineSpace T d₁ d₂ α β ≃ₗ[ℝ]
      biDegreeSubmodule d₁ d₂ ×
      ({s // s ∈ T.hCrossCuts} → biDegreeSubmodule d₁ (d₂ - β - 1)) ×
      ({s // s ∈ T.vCrossCuts} → biDegreeSubmodule (d₁ - α - 1) d₂) ×
      ({v // v ∈ T.freeVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)) ×
      LinearMap.ker (conformalityMap T d₁ d₂ α β) :=
  (splineSpaceEquivCompatible T d₁ d₂ α β).trans <|
    (LinearEquiv.ofEq _ _ (compatibleCellPolys_eq_cellJumpSubmodule T d₁ d₂ α β)).trans
      (cellJumpEquivCofactorData T hα hβ)

/-- The analytic spline space `splineSpace T d₁ d₂ α β` over any regular T-mesh `T` is
finite-dimensional over `ℝ`. -/
theorem finite_splineSpace (T : RegularTMesh) (d₁ d₂ α β : ℕ) :
    Module.Finite ℝ (splineSpace T d₁ d₂ α β) := by
  have hfin : Module.Finite ℝ (compatibleCellPolys T d₁ d₂ α β) :=
    FiniteDimensional.finiteDimensional_submodule _
  exact Module.Finite.equiv (splineSpaceEquivCompatible T d₁ d₂ α β).symm

/-- **Theorem 3.3 (`\label{the:dim1}`)**: Exact dimension formula for the spline space
`S(d₁, d₂, α, β, T)` over any regular T-mesh `T` without holes (generalizing the paper's statement
by not requiring `T.NoVanishedLEdges d₁ d₂ α β`):
$$\dim \mathcal{S}(d_1, d_2, \alpha, \beta, \mathcal{T}) = (d_1 + 1)(d_2 + 1)
  + C^h (d_1 + 1)(d_2 - \beta) + C^v (d_2 + 1)(d_1 - \alpha)
  + V^+ (d_1 - \alpha)(d_2 - \beta) + \dim(\ker \mathcal{M}).$$ -/
theorem finrank_splineSpace_eq (T : RegularTMesh) {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) :
    Module.finrank ℝ (splineSpace T d₁ d₂ α β) =
      (d₁ + 1) * (d₂ + 1) +
      T.numHCrossCuts * (d₁ + 1) * (d₂ - β) +
      T.numVCrossCuts * (d₂ + 1) * (d₁ - α) +
      T.numFreeVertices * (d₁ - α) * (d₂ - β) +
      Module.finrank ℝ (LinearMap.ker (conformalityMap T d₁ d₂ α β)) := by
  have heq :
      Module.finrank ℝ (splineSpace T d₁ d₂ α β) =
        Module.finrank ℝ (cellJumpSubmodule T d₁ d₂ α β) := by
    rw [(splineSpaceEquivCompatible T d₁ d₂ α β).finrank_eq,
      compatibleCellPolys_eq_cellJumpSubmodule]
  rw [heq, finrank_cellJumpSubmodule T hα hβ]

/-! ### 3. Diagonalizable T-Meshes — Theorem 4.4 (`\label{the:dim2}`) -/

/-- **Theorem 4.4 (`\label{the:dim2}`, additive natural-number form)**: if `T` is diagonalizable
for `(d₁, d₂, α, β)`, then
$$\dim \mathcal{S}(d_1, d_2, \alpha, \beta, \mathcal{T})
  + T^h (d_1 + 1)(d_2 - \beta) + T^v (d_2 + 1)(d_1 - \alpha)
  = (d_1 + 1)(d_2 + 1) + C^h (d_1 + 1)(d_2 - \beta)
  + C^v (d_2 + 1)(d_1 - \alpha) + V (d_1 - \alpha)(d_2 - \beta).$$
Note that `T.IsDiagonalizable d₁ d₂ α β` automatically implies `T.NoVanishedLEdges d₁ d₂ α β`. -/
theorem finrank_splineSpace_add_of_diagonalizable {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) (hdiag : T.IsDiagonalizable d₁ d₂ α β) :
    Module.finrank ℝ (splineSpace T d₁ d₂ α β) +
      T.numHInteriorLEdges * (d₁ + 1) * (d₂ - β) +
      T.numVInteriorLEdges * (d₂ + 1) * (d₁ - α) =
    (d₁ + 1) * (d₂ + 1) +
      T.numHCrossCuts * (d₁ + 1) * (d₂ - β) +
      T.numVCrossCuts * (d₂ + 1) * (d₁ - α) +
      T.numIntVertices * (d₁ - α) * (d₂ - β) := by
  have hdim := finrank_splineSpace_eq T hα hβ
  have hker := finrank_ker_conformalityMap_add_of_diagonalizable hα hβ hdiag
  have hle : T.numFreeVertices ≤ T.numIntVertices := by
    rw [T.numFreeVertices_def, T.numIntVertices_def]
    exact Finset.card_le_card T.freeVertices_subset_interiorVertices
  have hmul :
      T.numFreeVertices * (d₁ - α) * (d₂ - β) +
        (d₁ - α) * (d₂ - β) * (T.numIntVertices - T.numFreeVertices) =
      T.numIntVertices * (d₁ - α) * (d₂ - β) := by
    zify [hle]
    ring
  have hH : (d₁ + 1) * (d₂ - β) * T.numHInteriorLEdges =
      T.numHInteriorLEdges * (d₁ + 1) * (d₂ - β) := by ring
  have hV : (d₂ + 1) * (d₁ - α) * T.numVInteriorLEdges =
      T.numVInteriorLEdges * (d₂ + 1) * (d₁ - α) := by ring
  omega

/-- **Theorem 4.4 (`\label{the:dim2}`, exact integer form)**: if `T` is diagonalizable for
`(d₁, d₂, α, β)`, then the dimension of `S(d₁, d₂, α, β, T)` depends only on the topological
counts of `T`:
$$\dim \mathcal{S}(d_1, d_2, \alpha, \beta, \mathcal{T}) = (d_1 + 1)(d_2 + 1)
  + (C^h - T^h)(d_1 + 1)(d_2 - \beta) + (C^v - T^v)(d_2 + 1)(d_1 - \alpha)
  + V (d_1 - \alpha)(d_2 - \beta).$$
Cast to `ℤ` so that `(C^h - T^h)` and `(C^v - T^v)` are exact signed differences even when
`C^h < T^h` or `C^v < T^v`. -/
theorem finrank_splineSpace_of_diagonalizable {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) (hdiag : T.IsDiagonalizable d₁ d₂ α β) :
    (Module.finrank ℝ (splineSpace T d₁ d₂ α β) : ℤ) =
      ((d₁ + 1 : ℕ) * (d₂ + 1 : ℕ) : ℤ) +
      ((T.numHCrossCuts : ℤ) - (T.numHInteriorLEdges : ℤ)) *
        ((d₁ + 1 : ℕ) * (d₂ - β : ℕ) : ℤ) +
      ((T.numVCrossCuts : ℤ) - (T.numVInteriorLEdges : ℤ)) *
        ((d₂ + 1 : ℕ) * (d₁ - α : ℕ) : ℤ) +
      (T.numIntVertices : ℤ) * ((d₁ - α : ℕ) * (d₂ - β : ℕ) : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ))
    (finrank_splineSpace_add_of_diagonalizable hα hβ hdiag)
  push_cast at h ⊢
  linarith

/-! ### 4. Correction Theorem for `[LiWaZh06]` — Theorem 5.1 (Section 5.2) -/

/-- **Theorem 5.1 (Section 5.2 correction theorem, additive natural-number form)**: if every
horizontal interior `l`-edge of a regular T-mesh `T` without holes contains at least `N^h - 1`
non-endpoint mono-vertices and every vertical interior `l`-edge contains at least `N^v - 1`
non-endpoint mono-vertices, then `T` is diagonalizable and its spline space satisfies the exact
topological dimension identity. -/
theorem finrank_splineSpace_add_of_monoVertices {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂)
    (hH : ∀ s ∈ T.hInteriorLEdges, thresholdH d₁ α - 1 ≤ (s.interiorMonoVertices T).card)
    (hV : ∀ s ∈ T.vInteriorLEdges, thresholdV d₂ β - 1 ≤ (s.interiorMonoVertices T).card) :
    Module.finrank ℝ (splineSpace T d₁ d₂ α β) +
      T.numHInteriorLEdges * (d₁ + 1) * (d₂ - β) +
      T.numVInteriorLEdges * (d₂ + 1) * (d₁ - α) =
    (d₁ + 1) * (d₂ + 1) +
      T.numHCrossCuts * (d₁ + 1) * (d₂ - β) +
      T.numVCrossCuts * (d₂ + 1) * (d₁ - α) +
      T.numIntVertices * (d₁ - α) * (d₂ - β) :=
  finrank_splineSpace_add_of_diagonalizable hα hβ (isDiagonalizable_of_monoVertices hH hV)

/-- **Theorem 5.1 (Section 5.2 correction theorem, exact integer form)**: if every horizontal
interior `l`-edge of a regular T-mesh `T` without holes contains at least `N^h - 1` non-endpoint
mono-vertices and every vertical interior `l`-edge contains at least `N^v - 1` non-endpoint
mono-vertices, then
$$\dim \mathcal{S}(d_1, d_2, \alpha, \beta, \mathcal{T}) = (d_1 + 1)(d_2 + 1)
  + (C^h - T^h)(d_1 + 1)(d_2 - \beta) + (C^v - T^v)(d_2 + 1)(d_1 - \alpha)
  + V (d_1 - \alpha)(d_2 - \beta).$$ -/
theorem finrank_splineSpace_of_monoVertices {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂)
    (hH : ∀ s ∈ T.hInteriorLEdges, thresholdH d₁ α - 1 ≤ (s.interiorMonoVertices T).card)
    (hV : ∀ s ∈ T.vInteriorLEdges, thresholdV d₂ β - 1 ≤ (s.interiorMonoVertices T).card) :
    (Module.finrank ℝ (splineSpace T d₁ d₂ α β) : ℤ) =
      ((d₁ + 1 : ℕ) * (d₂ + 1 : ℕ) : ℤ) +
      ((T.numHCrossCuts : ℤ) - (T.numHInteriorLEdges : ℤ)) *
        ((d₁ + 1 : ℕ) * (d₂ - β : ℕ) : ℤ) +
      ((T.numVCrossCuts : ℤ) - (T.numVInteriorLEdges : ℤ)) *
        ((d₂ + 1 : ℕ) * (d₁ - α : ℕ) : ℤ) +
      (T.numIntVertices : ℤ) * ((d₁ - α : ℕ) * (d₂ - β : ℕ) : ℤ) :=
  finrank_splineSpace_of_diagonalizable hα hβ (isDiagonalizable_of_monoVertices hH hV)

end Papers.arxiv_1210_5312

end
end

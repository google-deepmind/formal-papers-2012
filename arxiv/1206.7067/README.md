# Faster Geometric Algorithms via Dynamic Determinant Computation (`arXiv:1206.7067`)

Lean 4 formalization of Vissarion Fisikopoulos and Luis Peñaranda, *"Faster Geometric Algorithms via Dynamic Determinant Computation"* (`arXiv:1206.7067`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Faster Geometric Algorithms via Dynamic Determinant Computation*
- **Author(s)**: Vissarion Fisikopoulos, Luis Peñaranda
- **Copyright**: Copyright © 2012 Vissarion Fisikopoulos, Luis Peñaranda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1206.7067 (`arXiv:1206.7067`); DOI: https://doi.org/10.1016/j.comgeo.2015.12.001
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization establishes all algebraic, geometric, and algorithmic results of Sections 2–4 of `arXiv:1206.7067` inside `namespace Papers.arxiv_1206_7067`:

1. **Dynamic determinant algorithms (`dyn_inv` and `dyn_adj`, Section 2)**: Rank-1 column-update identities for matrix inverses, determinants, and adjugates (Equations 1–4), universal `CommRing` adjugate divisibility and exact integer division over `ℤ`, concrete `Cslib.FreeM` arithmetic-operation programs (including concrete Gauss–Jordan preprocessing), and **Proposition 1** (`dynamic_det`).
2. **Polyhedral geometry & triangulation infrastructure (Section 3)**: Homogeneous orientation matrices and determinants, Cramer barycentric coordinates, supporting hyperplanes, proper and visible faces, triangulations bridged to Mathlib `Geometry.SimplicialComplex` and `Cslib.Polyhedra.IsPolytopeFace`, the triangulation H-representation theorem, the ridge-diamond theorem, and lexicographic convex-hull separation.
3. **Incremental Beneath-and-Beyond convex hull (`AlgBB`, Algorithm 1, Section 3)**: Full implementation using `Cslib.Query.mergeSort` for lexicographic ordering and dynamic adjugate updates (`dynAdjDetQueryProg` / `dynAdjUpdateProg`), with complete geometric, algebraic, cache, operation-count, and storage invariants, yielding **Theorem 1** (`thm:ch`), **Corollary 1** (including the static-determinant comparison), and **Corollary 2** (`thm:point_location`).
4. **Hashed dynamic determinants & Example 1 (Section 4)**: Formalization of the facet-keyed lookup table (`HashedDynDetTable`), exact verification of **Example 1** over `ℤ` and `ℝ`, and concrete general-position non-vacuity witnesses (`d = 2`, `d = 3`, and arbitrary `d ≥ 1` via the moment curve). The C++ implementation and empirical timing benchmarks of Section 4 (Tables 1–4 and Figures 2–6) are experimental measurements outside formal-proof scope.

## Main Results

| Paper item (`main.tex`) | Lean 4 declaration(s) |
| :--- | :--- |
| Equations (1)–(2), `dyn_inv` (`main.tex:240-253`) | `inv_updateCol`, `det_updateCol_inv`, `eval_dynInvDetQueryProg`, `eval_dynInvUpdateProg` |
| Equations (3)–(4), `dyn_adj` & exact division (`main.tex:266-279`) | `det_smul_adjugate_updateCol`, `det_updateCol_adjugate`, `det_dvd_adjugateUpdateNumerator`, `eval_dynAdjDetQueryProg`, `eval_dynAdjUpdateProg_field`, `eval_dynAdjUpdateProg_int` |
| Proposition 1 (`dynamic_det`, `main.tex:259-264`) | `proposition_dynamic_det`, `proposition_dynamic_det_concrete` |
| Visibility & triangulation definitions (`main.tex:309-364`) | `IsSupportingHyperplane`, `IsProperFace`, `IsVisibleFace`, `isVisibleFace_simplexFacet_iff`, `Triangulation`, `Triangulation.toSimplicialComplex`, `card_triangulationFacets_le` |
| Algorithm 1 (`AlgBB`, `main.tex:374-430`) | `bbInit`, `bbInsertStep`, `algBB`, `bbInit_invariant`, `bbInsertStep_invariant`, `algBB_correct` |
| Theorem 1 (`thm:ch`, `main.tex:433-438`) | `theorem_incremental_convex_hull` |
| Corollary 1 & static comparison (`main.tex:450-457`) | `corollary_bb_complexity`, `corollary_bb_static_comparison` |
| Corollary 2 (`thm:point_location`, `main.tex:478-483`) | `corollary_point_location` |
| Hashed dynamic determinants & Example 1 (`main.tex:499-539`) | `HashedDynDetTable`, `HashedDynDetTable.eval_lookupAndUpdateProg`, `example1_dynAdj_int`, `example1_hashed_lookup` |
| Joint non-vacuity witnesses (`d = 2`, `d = 3`, arbitrary `d ≥ 1`) | `momentCurve_generalPosition`, `nonvacuity_d2_example1`, `nonvacuity_d3_momentCurve` |

## Module Structure

- `Papers/arxiv_1206_7067.lean`: Root re-export module.
- `Papers/arxiv_1206_7067/DynamicDet.lean`: Rank-1 inverse/adjugate update identities, exact divisibility over `CommRing` and `ℤ`, `FreeM (ArithDivQuery K)` arithmetic programs, Gauss–Jordan preprocessing, and Proposition 1.
- `Papers/arxiv_1206_7067/GeometryDefs.lean`: Homogeneous orientation matrices, Cramer barycentric coordinates, supporting/visible faces, triangulations, and lexicographic separation.
- `Papers/arxiv_1206_7067/PolytopeHRep.lean`: Simplex facet functionals and triangulation H-representation theorem (`mem_convexHull_of_forall_boundary_nonneg`).
- `Papers/arxiv_1206_7067/PolytopeDiamond.lean`: Ridge-diamond theorem (`card_facets_containing_ridge_eq_two`).
- `Papers/arxiv_1206_7067/BeneathBeyondDefs.lean`: `CellRecord`, `BBState`, `BBInvariant`, initialization (`bbInit`), and single-facet/loop operations (`bbFacetStep`, `bbLoop`, `bbInsertStep`).
- `Papers/arxiv_1206_7067/BeneathBeyondStep.lean`: Full invariant preservation for `bbInsertStep` (`bbInsertStep_invariant`).
- `Papers/arxiv_1206_7067/BeneathBeyond.lean`: Complete Algorithm 1 (`algBB`) using `Cslib.Query.mergeSort` and master correctness/complexity theorem (`algBB_correct`).
- `Papers/arxiv_1206_7067/MainResults.lean`: Headline theorems (`theorem_incremental_convex_hull`, `corollary_bb_complexity`, `corollary_bb_static_comparison`, `corollary_point_location`).
- `Papers/arxiv_1206_7067/ExamplesAndNotes.lean`: Section 4 hashed dynamic determinants, Example 1, Algorithm 1 sign-discrepancy witness (`algBB_literal_sign_counterexample`), and general-position non-vacuity witnesses.

## Upstream Dependencies

- **`Mathlib`**: `Matrix.det`, `Matrix.adjugate`, `Matrix.det_vandermonde_ne_zero_iff`, `EuclideanSpace`, `AffineIndependent`, `convexHull`, `Geometry.SimplicialComplex`, `Asymptotics.IsBigO`.
- **`PaperLib`**: `PaperLib.LinearAlgebra.Matrix.Woodbury` (`Matrix.sherman_morrison_inv_of_isUnit`, `Matrix.sherman_morrison_isUnit_iff`, `Matrix.det_add_vecMulVec`) and `PaperLib.LinearAlgebra.Matrix.DeterminantDeriv` (`Matrix.det_add_vecMulVec_eq_add_dotProduct_adjugate`).
- **`Cslib`**: `Cslib.Algorithms.Lean.Query.FreeM` (`Cslib.FreeM`, `FreeM.eval`, `FreeM.countQueries`) and `Cslib.Algorithms.Lean.Query.Sort.Merge.{Defs,Lemmas}` (`Cslib.Query.mergeSort`, `mergeSort_perm`, `mergeSort_sorted`, `mergeSort_countQueries_le`).
- **`CslibFrontier`**: `CslibFrontier.Foundations.Geometry.Polyhedra.Polytope` (`Cslib.Polyhedra.IsPolytopeFace`).

## Formalization Notes

- **Sign orientation of the update vector in Algorithm 1 (`main.tex:410, 415-417`, `arXiv:1206.7067`)**: In Section 2 (`main.tex:235-274`), the column update replaces column `(A)_i` with the new column `u`, so the difference vector is `w = u - (A)_i`. In the pseudocode of Algorithm 1 (`AlgBB`, `main.tex:401-417`), the notation swaps roles: `u` denotes the existing vertex in `C \ F` being replaced and `a` denotes the newly inserted vertex (`C' = F ∪ {a}`), so consistency with Equations (3)–(4) requires the difference vector `vec(a) - vec(u)`. Lines 410 and 415–417 of `main.tex` print `vec(u) - vec(a)` instead. On Example 1's valid cell `C = (a₂, a₃, a₄)` with `det(A_C) = -2` and new vertex `a = a₅ = (2, 2)` replacing `u = a₄ = (1, 0)`, the literal printed expression yields `-5` rather than the true determinant `det(A_{C'}) = 1`, which also flips the sign of the visibility product (`(-5) * (-2) = 10 > 0` versus `1 * (-2) = -2 < 0`) and alters the adjugate matrix. Both this discrepancy and its repair using `vec(a) - vec(u)` are verified in `Papers.arxiv_1206_7067.algBB_literal_sign_counterexample` (`ExamplesAndNotes.lean`), and all Algorithm 1 invariants and downstream results (`algBB_correct`, `theorem_incremental_convex_hull`, `corollary_bb_complexity`, `corollary_point_location`) are proved using the repaired update vector matching Equations (3)–(4).

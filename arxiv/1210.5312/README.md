# On the Dimension of Spline Spaces over T-Meshes with the Smoothing Cofactor-Conformality Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xin Li, *"On the dimension of splines spaces over T-meshes with smoothing cofactor-conformality method"* (`arXiv:1210.5312`, 2012). All core definitions, intermediate lemmas, remarks, main dimension theorems (Theorems 3.3, 4.4, and 5.1), Example 4.1a, the Section 5.1 counterexample (both the drawn 37-cell Figure 8 mesh and its 33-cell outer-corner-trimmed variant), and a joint non-vacuity witness are proved without `sorry` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems.

**Scope note**: The remaining illustrative Section 4 figure examples — Example 4.1b (`ex12.pdf`), Example 4.2 (`dia_ex1.pdf`, `dia_ex2.pdf`), and Example 4.3 (`sing_degree3_new.pdf`, `sing_degree3.pdf`) — are not individually instantiated as separate `RegularTMesh` constants; the general dimension and characterization theorems they illustrate (Theorems 3.3 and 4.4 and Lemma 4.6) are formally proved in full generality.

## Formalization Notes

This document records minor typographical and statement-level discrepancies identified in the compiled LaTeX source (`newdimension_nn.tex` and `instable_li.pdf`) of Xin Li, *"On the dimension of splines spaces over T-meshes with smoothing cofactor-conformality method"* (`arXiv:1210.5312`, 2012), together with how each item is handled and verified in the Lean 4 formalization.

### 1. Lemma 3.1 (`lemma:dim`, `newdimension_nn.tex:383–386`)

- **Source text**: Along a horizontal interior `l`-edge with `k + 1` vertices $v_{i_t, j}$ ($t = 0, \dots, k$, Eq. `(equ:con0)`) and a vertical interior `l`-edge with `l + 1` vertices $v_{i, j_t}$ ($t = 0, \dots, l$, Eq. `(equ:con1)`), Lemma 3.1 states the solution-space dimensions as
  $$(d_2 - \beta)(l(d_1 - \alpha) - d_1 - 1)_+ \quad \text{and} \quad (d_1 - \alpha)(k(d_2 - \beta) - d_2 - 1)_+$$
  respectively.
- **Note**: The indices `k` and `l` are swapped between the two expressions, and because the sums run over `0, …, k` (resp. `0, …, l`), the vertex count is `n = k + 1` (resp. `n = l + 1`) rather than `k` (resp. `l`).
- **Formalization & counterexample**: `finrank_ker_horizEdgeMap_all` and `finrank_ker_vertEdgeMap_all` (`BiDegreePoly.lean`) prove the exact dimensions `(d₂ - β) * (n * (d₁ - α) - (d₁ + 1))` and `(d₁ - α) * (n * (d₂ - β) - (d₂ + 1))` for `n` distinct vertices indexed by `Fin n` (together with the non-truncating additive forms `finrank_ker_horizEdgeMap` and `finrank_ker_vertEdgeMap` above the thresholds `N^h`, `N^v`). On the concrete instance `(d₁, d₂, α, β) = (3, 2, 1, 0)` with `k = 2` (`n = k + 1 = 3` distinct knots `0, 1, 2`), `lemma_dim_literal_formula_counterexample` (`BiDegreePoly.lean`) proves that `dim(ker horizEdgeMap) = 4`, whereas evaluating `(d₂ - β)(k(d₁ - α) - d₁ - 1)_+` at `k = 2` (and likewise `(d₂ - β)(l(d₁ - α) - d₁ - 1)_+` at `l = 1`) yields `0 ≠ 4`.

### 2. Lemma 4.3 (`lemma:four`, `newdimension_nn.tex:460–465`)

- **Source text**: Lemma 4.3 states that if a T-mesh is diagonalizable, then the $n_r \times n_c$ conformality matrix $\mathcal{M}$ "has full column rank" (line 461), and the opening sentence of its proof writes "the matrix $\mathcal{M}$ has more columns than rows, i.e., $n_c \le n_r$" (lines 464–465).
- **Note**: By Table 1, $\mathcal{M}$ has $n_r$ rows (edge conformality equations) and $n_c$ columns (vertex cofactors). Having more columns than rows means $n_r \le n_c$ (not $n_c \le n_r$), and the remainder of the proof (lines 481–482, 498–502) partitions $\mathcal{M} = [\mathcal{M}_1 \mid \mathcal{M}_2]$ with invertible $n_r \times n_r$ block $\mathcal{M}_1$ and concludes $\dim(\ker \mathcal{M}) = n_c - n_r$ in Theorem 4.4 (line 514). Thus $\mathcal{M}$ has **full row rank** (surjectivity), not full column rank.
- **Formalization & counterexample**: `conformalityMap_surjective_of_diagonalizable` (`ConformalityMatrix.lean`) proves surjectivity (full row rank) of `conformalityMap T d₁ d₂ α β`. On the diagonalizable regular T-mesh `monoVertexWitnessMesh` for `(3, 3, 1, 1)` ($n_c = 28 > 16 = n_r$), `finrank_ker_conformalityMap_monoVertexWitnessMesh` and `not_injective_conformalityMap_monoVertexWitnessMesh` (`CounterexampleMesh.lean`) prove that `dim(ker M) = 12` and `conformalityMap` is not injective (does not have full column rank).

### 3. Theorem 4.4 Proof Notation (`the:dim2`, `newdimension_nn.tex:515, 520`)

- **Source text**: In the intermediate lines of the proof of Theorem 4.4 (lines 515 and 520), the row-count subtraction is printed with $E^h$ and $E^v$ (interior edge counts) instead of $T^h$ and $T^v$ (interior `l`-edge counts), before simplifying to $(C^h - T^h)$ and $(C^v - T^v)$ on line 521.
- **Note**: Typographical slip in intermediate display lines; the theorem statement itself (lines 509–512) uses $T^h$ and $T^v$ as intended.
- **Formalization**: `finrank_splineSpace_add_of_diagonalizable` and `finrank_splineSpace_of_diagonalizable` (`DimensionTheorems.lean`) prove the stated formula with `T.numHInteriorLEdges` ($T^h$) and `T.numVInteriorLEdges` ($T^v$).

### 4. Lemma 4.6 (`lemma:dia`, `newdimension_nn.tex:611–626`)

- **Source text**: Lemma 4.6 states that a T-mesh is diagonalizable if and only if "for any interior l-edges set $\mathbb{S}$, there at least exists one horizontal l-edge [in $\mathbb{S}$] ... or there at least exists one vertical l-edge [in $\mathbb{S}$] ..." (lines 612–616), without explicitly stating that $\mathbb{S}$ is nonempty. In the proof (lines 619–621), "at most have $N^h$ vertices" and "at most have $N^v$ vertices" appear instead of "at most $N^h - 1$" and "at most $N^v - 1$" (lines 624–625).
- **Note**: When $\mathbb{S} = \emptyset$, no element $e \in \mathbb{S}$ exists, so the characterization holds for every **nonempty** subset $\mathbb{S}$ of interior `l`-edges.
- **Formalization & witness**: `isDiagonalizable_iff_forall_subset` (`ConformalityMatrix.lean`) includes the hypothesis `S.Nonempty`, and `not_empty_subset_diagonalizable_criterion` (`CounterexampleMesh.lean`) records that the existential condition fails on `S = ∅`.

### 5. Section 5.1 Counterexample (`fig:counter`, `newdimension_nn.tex:665–689`, `instable_li.pdf`)

1. **Matrix entry exponents (`newdimension_nn.tex:673–674`)**: In column 5 of rows 7 and 8 of the displayed $16 \times 16$ matrix $\mathcal{M}$, the LaTeX prints $t_2$ instead of $t_2^2$ and $t_2^3$ (the quadratic and cubic Vandermonde powers for the vertex $v_{7,2}$ on vertical interior `l`-edge $e_2$). `counterexampleMatrix` (`CounterexampleMatrix.lean`) uses the intended Vandermonde powers `t 1 ^ 2` and `t 1 ^ 3`, and `kerConformalityCounterexample37Equiv` / `kerConformalityCounterexample33Equiv` (`CounterexampleMesh.lean`) verify that this matrix gives the exact conformality kernel of the spline space.
2. **Outer-corner free vertices and base dimension (`newdimension_nn.tex:687–689` vs. `instable_li.pdf`)**: The text reports spline space dimensions `49` for $s_i = i, t_j = j$ and `48` under the perturbation $s_3 = 3 + \varepsilon$. In the full 37-cell rectangular mesh drawn in Figure 8 (`instable_li.pdf`), the four outer corner grid intersections $(s_1, t_1), (s_8, t_1), (s_1, t_8), (s_8, t_8)$ are interior (free) vertices, giving $C^h = C^v = 2$, $V^+ = 20$, $V = 36$, and base count $16 + 2 \cdot 4 + 2 \cdot 4 + 20 \cdot 1 = 52$. Thus the exact analytic spline space dimension of the drawn 37-cell mesh (`counterexampleMesh37`) drops from `53` to `52` (`finrank_splineSpace_counterexampleMesh37_std`, `finrank_splineSpace_counterexampleMesh37_perturbed`). Omitting the 4 outer corner cells yields a 33-cell regular T-mesh (`counterexampleMesh33`) with the same 4 interior `l`-edges, the same 2 interior mono-vertices per interior `l`-edge, $C^h = C^v = 2$, $V^+ = 16$, $V = 32$, and exact analytic spline space dimensions `49` and `48` (`finrank_splineSpace_counterexampleMesh33_std`, `finrank_splineSpace_counterexampleMesh33_perturbed`), matching the reported numbers and demonstrating the same dimension instability.

### 6. Theorem 5.1 (Section 5.2, `newdimension_nn.tex:693–726`)

- **Source text**: Theorem 5.1 states "if each horizontal l-edges has at least $N^h - 1$ mono-vertices and each vertical l-edge has at least $N^v - 1$ mono-vertices except two end vertices", and the proof (line 724) cites Lemma 3.1 (`lemma:dim`) where Lemma 4.6 (`lemma:dia`) is applied.
- **Clarification**: Consistent with the proof (lines 712–726) and the statement of `[LiWaZh06]` (lines 240–242), the mono-vertex lower bound applies to each **interior** `l`-edge (cross-cuts and rays do not appear in $\mathcal{M}$). `isDiagonalizable_of_monoVertices` (`ConformalityMatrix.lean`) and `finrank_splineSpace_of_monoVertices` (`DimensionTheorems.lean`) quantify over `T.hInteriorLEdges` and `T.vInteriorLEdges`.

## Source & Attribution

- **Title**: *On the dimension of splines spaces over T-meshes with smoothing cofactor-conformality method*
- **Author(s)**: Xin Li
- **Copyright**: Copyright © 2012 Xin Li (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1210.5312v1 (`arXiv:1210.5312v1`); arXiv math.AG (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

The formalization models the paper's analytic and algebraic objects directly on canonical upstream types:

- **Ambient plane & rectangular cells**: `EuclideanSpace ℝ (Fin 2)` and open axis-aligned rectangles `FiniteElement.openBox` (`PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic`), assembled into regular T-meshes without holes (`RegularTMesh` in `TMesh.lean`).
- **Bivariate polynomials & smoothing cofactors**: `MvPolynomial (Fin 2) ℝ` with `SimplexSpline.polyEval2`, `SimplexSpline.posPow`, and line-smoothness factorization (`PaperLib.NumericalAnalysis.SimplexSpline.SmoothingCofactor`).
- **Anisotropic spline spaces**: `splineSpace T d₁ d₂ α β` is defined directly as a submodule of functions `T.domain → ℝ` that are globally continuous on the closed mesh domain, `C^α` along every horizontal line slice in `T.openDomain`, `C^β` along every vertical line slice in `T.openDomain`, and agree with a bi-degree `(d₁, d₂)` polynomial on each closed rectangular cell.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Layout

All declarations live in `namespace Papers.arxiv_1210_5312` and are re-exported by `Papers/arxiv_1210_5312.lean`:

| Module | Contents |
|:--- |:--- |
| `BiDegreePoly.lean` | Bi-degree `(d₁, d₂)` polynomials (`biDegreeSubmodule`), unique edge and vertex smoothing cofactors (Equations (1)–(5)), thresholds `N^h`, `N^v`, and Lemma 3.1 (`finrank_ker_horizEdgeMap_all`, `finrank_ker_vertEdgeMap_all`). |
| `TMesh.lean` | Regular T-meshes without holes (`RegularTMesh`), interior/boundary vertices, interior edges, maximal horizontal/vertical `l`-edges, cross-cuts, rays, free vertices, mono-vertices, and Table 1 counts. |
| `GridHomology.lean` | Cellular 1-cochain exactness on regular planar T-meshes satisfying `F + V = E^h + E^v + 1`. |
| `ConformalityMatrix.lean` | Global conformality linear map `conformalityMap`, diagonalizability (Definitions 4.1–4.2), Lemma 4.3 (`conformalityMap_surjective_of_diagonalizable`), Lemma 4.6 (`isDiagonalizable_iff_forall_subset`), and Section 5.2 mono-vertex diagonalizability (`isDiagonalizable_of_monoVertices`). |
| `CofactorSystem.lean` | Linear equivalence decomposing edge-divisible cell polynomials into base-cell, cross-cut, free-vertex, and conformality-kernel data (`cellJumpEquivCofactorData`, `finrank_cellJumpSubmodule`). |
| `SplineSpace.lean` | Analytic anisotropic spline space `splineSpace T d₁ d₂ α β` and analytic-to-algebraic linear isomorphism `splineSpaceEquivCompatible`. |
| `DimensionTheorems.lean` | Remark 3.2 (`ker_horizEdgeMap_eq_bot_of_lt_thresholdH`, `ker_vertEdgeMap_eq_bot_of_lt_thresholdV`), Theorem 3.3 (`finrank_splineSpace_eq`), Theorem 4.4 (`finrank_splineSpace_of_diagonalizable`), and Theorem 5.1 (`finrank_splineSpace_of_monoVertices`). |
| `CounterexampleMatrix.lean` | Explicit `16 × 16` Section 5.1 conformality matrix `counterexampleMatrix`, closed-form Vandermonde determinant `det_counterexampleMatrix`, and exact nullity drop from `1` to `0` under `s₃ = 3 + ε`. |
| `GridBuilder.lean` | Parametric combinatorial builder `mkGridTMesh` and computable `CheckedGrid` verifier with exact pullback theorems. |
| `CounterexampleMesh.lean` | Concrete `RegularTMesh` instantiations of Figure 8 (`counterexampleMesh37`, `counterexampleMesh33`), Example 4.1a (`example41aMesh`), joint non-vacuity witness (`monoVertexWitnessMesh`), and formalization notes witnesses, all connected directly to `splineSpace`. |

## Paper-to-Lean Result Index

| Paper Item (`newdimension_nn.tex`) | Lean Declaration(s) (`Papers.arxiv_1210_5312.*`) |
|:--- |:--- |
| Section 2.1, Table 1 (`sec:tmesh`) | `RegularTMesh`, `HSeg`, `VSeg`, `RegularTMesh.hCrossCuts`, `RegularTMesh.vCrossCuts`, `RegularTMesh.hInteriorLEdges`, `RegularTMesh.vInteriorLEdges`, `RegularTMesh.freeVertices`, `RegularTMesh.monoVertices`, `thresholdH`, `thresholdV` |
| Section 2.2 (Spline space) | `IsCAlphaBeta`, `splineSpace`, `splineSpaceEquivCompatible` |
| Section 3, Equations (1)–(5) | `existsUnique_xFactor_cofactor`, `existsUnique_yFactor_cofactor`, `existsUnique_vertex_cofactor`, `cellJumpEquivBaseAndEdges` |
| Lemma 3.1 (`lemma:dim`) | `finrank_ker_horizEdgeMap_all`, `finrank_ker_horizEdgeMap`, `finrank_ker_vertEdgeMap_all`, `finrank_ker_vertEdgeMap` (see `## Formalization Notes`) |
| Remark 3.2 (Vanished `l`-edges) | `ker_horizEdgeMap_eq_bot_of_lt_thresholdH`, `ker_vertEdgeMap_eq_bot_of_lt_thresholdV`, `RegularTMesh.NoVanishedLEdges` |
| Theorem 3.3 (`the:dim1`) | `splineSpaceEquivCofactorData`, `finrank_splineSpace_eq` (generalizes paper by dropping `NoVanishedLEdges`) |
| Definitions 4.1–4.2 (`definition1`) | `newVertexSet`, `newVertexCount`, `RegularTMesh.IsDiagonalizable` |
| Lemma 4.3 (`lemma:four`) | `conformalityMap_surjective_of_diagonalizable`, `finrank_ker_conformalityMap_of_diagonalizable` (see `## Formalization Notes`) |
| Theorem 4.4 (`the:dim2`) | `finrank_splineSpace_add_of_diagonalizable`, `finrank_splineSpace_of_diagonalizable` |
| Example 4.1a (`ex11.pdf`) | `example41aMesh`, `not_noVanishedLEdges_example41aMesh`, `finrank_splineSpace_example41aMesh` (`= 24`) |
| Lemma 4.6 (`lemma:dia`) | `isDiagonalizable_iff_forall_subset` (see `## Formalization Notes`) |
| Section 5.1 Counterexample (`fig:counter`) | `counterexampleMatrix`, `det_counterexampleMatrix`, `counterexampleMesh37`, `counterexampleMesh33`, `kerConformalityCounterexample37Equiv`, `kerConformalityCounterexample33Equiv`, `finrank_splineSpace_counterexampleMesh37_std` (`= 53`), `finrank_splineSpace_counterexampleMesh37_perturbed` (`= 52`), `finrank_splineSpace_counterexampleMesh33_std` (`= 49`), `finrank_splineSpace_counterexampleMesh33_perturbed` (`= 48`) (see `## Formalization Notes`) |
| Section 5.2 Theorem 5.1 (Correction theorem) | `isDiagonalizable_of_monoVertices`, `finrank_splineSpace_add_of_monoVertices`, `finrank_splineSpace_of_monoVertices` |
| Joint non-vacuity witness (Theorems 3.3, 4.4, 5.1) | `monoVertexWitnessMesh`, `isDiagonalizable_monoVertexWitnessMesh`, `finrank_splineSpace_monoVertexWitnessMesh` (`= 112`) |

See [Formalization Notes](#formalization-notes) for documented minor discrepancies in `arXiv:1210.5312`.

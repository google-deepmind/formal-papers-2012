# Formalization of *A Cheeger-Type Inequality on Simplicial Complexes* (`arXiv:1209.5091`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Cheeger-Type Inequality on Simplicial Complexes* (`arXiv:1209.5091`, `Comb_Boundary_Cheeger_Inequality.tex`), built on canonical simplicial complex, combinatorial manifold, stellar subdivision, simple graph, and simplicial Hodge/pseudomanifold carriers in `Mathlib`, `TauCeti`, and `PaperLib`.

All declarations reside strictly in `namespace Papers.arxiv_1209_5091` and rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor source discrepancies (in the $k = 0$ range of Lemma 2.6 and in the facet count in the proof of Lemma 2.17) are witnessed by counterexamples and proved in sharp amended form alongside all downstream theorems; see [Formalization Notes](#formalization-notes).

## Formalization Notes

Two minor repairable source discrepancies identified during formalization (witnessed by standard-Lean-axiom counterexamples and resolved in sharp amended form alongside all downstream theorems) are documented in [Formalization Notes](#formalization-notes):
1. **Lemma 2.6 ($k = 0$ range on $\Sigma^{m - 1}$)**: holds for all $k \ge 1$ under unreduced `coboundaryCheeger`/`boundaryCheeger` and all $k \ge 0$ under reduced degree-$0$ `reducedCoboundaryCheeger`/`reducedBoundaryCheeger`, while unreduced $k = 0$ vanishes ($h^0(\Sigma^1) = h_0(\Sigma^1) = 0$).
2. **Lemma 2.17 ($Y_k$ facet count)**: $|S_m(Y_k)| = (m + 1) \sum_{j = 0}^{k - 1} m^j$ (counted explicitly at $m = 2, k = 2$ as $9 \neq 6$), strengthening Lemma 2.17 to $h_m(Y_k) \le 1 / \sum_{j = 0}^{k - 1} m^j \le 1 / m^{k - 1}$.

All formalizations are against `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`, *A Cheeger-Type Inequality on Simplicial Complexes*, by John Steenbergen, Caroline Klivans, and Sayan Mukherjee). Two minor discrepancies between the informal text and the canonical definitions were identified, witnessed by counterexamples under standard Lean axioms, and proved in sharp amended form along with all downstream results:

1. **Degree-$0$ range of Lemma 2.6 on $\Sigma^{m - 1}$ (`Comb_Boundary_Cheeger_Inequality.tex:302-307`, `arXiv:1209.5091`)**:
   - **Original claim**: Lemma 2.6 states that for all $k$ (within the valid degree ranges $0 \le k < m - 1$ for coboundaries and $0 \le k \le m - 1$ for boundaries), the standard simplex $\Sigma^{m - 1}$ satisfies $h^k(\Sigma^{m - 1}) \ge \frac{m}{k + 2}$ and $h_k(\Sigma^{m - 1}) \ge \frac{m}{m - k}$.
   - **Discrepancy and counterexample**: Under the unreduced Definitions 2.1–2.2 (`coboundaryCheeger` and `boundaryCheeger`), $H^0(\Sigma^{m - 1}; \mathbb{Z}_2) \neq 0$ and $H_0(\Sigma^{m - 1}; \mathbb{Z}_2) \neq 0$ because nonzero constant $0$-cochains and single-vertex $0$-chains are cocycles/cycles with trivial incoming coboundary/boundary spaces. Consequently, $h^0(\Sigma^{m - 1}) = 0$ (`Papers.arxiv_1209_5091.coboundaryCheeger_standardSimplex_zero_eq_zero`) and $h_0(\Sigma^{m - 1}) = 0$ (`Papers.arxiv_1209_5091.boundaryCheeger_standardSimplex_zero_eq_zero`), whereas the stated formulas evaluate to $m / 2 > 0$ and $1 > 0$. On $\Sigma^1$ (`standardSimplex 1`, $m = 2$, $k = 0$), both bounds are explicitly refuted under standard Lean axioms by `Papers.arxiv_1209_5091.not_coboundaryCheeger_standardSimplex_one_zero_ge` and `Papers.arxiv_1209_5091.not_boundaryCheeger_standardSimplex_one_zero_ge` in `Papers/arxiv_1209_5091/SimplexCheeger.lean`.
   - **Formalization**: Both inequalities hold unconditionally for all $k \ge 1$ under the unreduced definitions (`Papers.arxiv_1209_5091.coboundaryCheeger_standardSimplex_pred_ge`, `Papers.arxiv_1209_5091.boundaryCheeger_standardSimplex_pred_ge`), and hold for all $k \ge 0$ under the reduced degree-$0$ conventions of Section 2.4 (`Papers.arxiv_1209_5091.reducedCoboundaryCheeger_standardSimplex_pred_ge`, `Papers.arxiv_1209_5091.reducedBoundaryCheeger_standardSimplex_pred_ge`).

2. **Top-simplex count in the proof of Lemma 2.17 for $Y_k$ (`Comb_Boundary_Cheeger_Inequality.tex:558-563`, `arXiv:1209.5091`)**:
   - **Original claim**: In the proof of Lemma 2.17, the number of $m$-simplices of $Y_k$ is computed as $|S_m(Y_k)| = (m + 1) m^{k - 1}$ by summing the per-step increments $(m + 1) m^j - (m + 1) m^{j - 1}$ (implicitly only counting the inner $m$-simplices containing the central vertex $v$).
   - **Discrepancy and counterexample**: Each stellar subdivision step from $Y_j$ to $Y_{j + 1}$ subdivides only the $(m + 1) m^{j - 1}$ inner $m$-simplices containing $v$ into $(m + 1) m^j$ new inner $m$-simplices plus $(m + 1) m^{j - 1}$ outer $m$-simplices that remain unsubdivided in all subsequent steps. Thus $Y_k$ has $(m + 1) m^{k - 1}$ inner $m$-simplices (`Papers.arxiv_1209_5091.innerFacetCount_familyY`) and $(m + 1) \sum_{j = 0}^{k - 2} m^j$ outer $m$-simplices (`Papers.arxiv_1209_5091.outerFacetCount_familyY`), giving the exact total count
     $$|S_m(Y_k)| = (m + 1) \sum_{j = 0}^{k - 1} m^j$$
     (`Papers.arxiv_1209_5091.facetCount_familyY_eq`). The discrepancy is explicitly witnessed at $m = 2, k = 2$ by `Papers.arxiv_1209_5091.facetCount_familyY_two_two_eq_nine` in `Papers/arxiv_1209_5091/FamilyYCounts.lean`, showing $|S_2(Y_2)| = 9 \neq 6 = (2 + 1) \cdot 2^{2 - 1}$.
   - **Formalization**: Because $|\partial Y_k| = m + 1$ (`Papers.arxiv_1209_5091.ncard_isBoundaryFace_familyY_eq`) and $\sum_{j = 0}^{k - 1} m^j \ge m^{k - 1}$, the quotient satisfies $h_m(Y_k) \le \frac{1}{\sum_{j = 0}^{k - 1} m^j} \le \frac{1}{m^{k - 1}}$. Hence Lemma 2.17 (`Papers.arxiv_1209_5091.boundaryCheeger_familyY_le`), Proposition 2.10(2) (`Papers.arxiv_1209_5091.upSpectralGap_familyY_le`), and the strengthened bound `Papers.arxiv_1209_5091.boundaryCheeger_familyY_le_sharp` all hold unconditionally.

## Source & Attribution

- **Title**: *A Cheeger-Type Inequality on Simplicial Complexes*
- **Author(s)**: John Steenbergen, Caroline Klivans, Sayan Mukherjee
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1209.5091 (`arXiv:1209.5091v3`); arXiv math.CO
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map (`Papers/arxiv_1209_5091/`)

| Module | Scope & Primary Formalized Content |
|:--- |:--- |
| `Defs.lean` | Simplicial $m$-complexes, simplicial $m$-balls, $\Sigma^m$ (`standardSimplex`), constructibility, non-branching, boundary faces, lower/upper adjacency, `cofaceCount`, and orientation similarity (`IsOrientableMComplex` ↔ `IsOrientablePseudomanifold`). |
| `Cochain.lean` | Simplicial cochains `SimplicialCochain`, coboundaries, cohomology, Universal Coefficient Theorem duality (`cohomologyDualHomologyEquiv`), reduced degree-$0$ homology/cohomology, and ball acyclicity. |
| `CheegerNumber.lean` | $\mathbb{Z}_2$ Hamming norms, coset distances, coboundary/boundary Cheeger numbers $h^k(K)$ and $h_k(K)$, top-dimension formulas, and proper-submodule guards. |
| `CheegerHomology.lean` | Cheeger minimizer attainment, vanishing criteria $h_k = 0 \Leftrightarrow H_k(K;\mathbb{Z}_2) \neq 0$ and $h^k = 0 \Leftrightarrow H^k(K;\mathbb{Z}_2) \neq 0$, reduced degree-$0$ Cheeger numbers, and classical graph edge-cut equivalence. |
| `Laplacian.lean` | Unit-weight Hilbert chain/cochain equivalences, `hilbertCoboundary`, `upLaplacian`, `downLaplacian`, `laplacian`, positivity, self-adjointness, and $L_k^{\mathrm{up}} L_k^{\mathrm{down}} = 0$. |
| `SpectralGap.lean` | Finite-dimensional Rayleigh quotient theory, `upSpectralGap` ($\lambda^k$), `downSpectralGap` ($\lambda_k$), coset-minimum characterizations, and unit-sphere eigenvector attainment. |
| `SpectralHomology.lean` | Nonzero spectrum union and degree-shift identities, homological/cohomological vanishing for $\lambda_k, \lambda^k$, $\lambda^k = \lambda_{k+1}$, and reduced degree-$0$ Fiedler connectivity $\widetilde{\lambda}^0 = \lambda_1$. |
| `DiameterRadius.lean` | Simplicial distance, geodesics, diameter, Lemma 2.3 ($h_1 = 2/\mathrm{diam}$), simplex star/depth, depth-attaining cochains, radius, Lemma 2.4, and Lemma 2.5 ($h^{m-1} = 1/\mathrm{rad}$). |
| `SimplexCheeger.lean` | Lemma 2.6 bounds on $\Sigma^{m-1}$ for reduced $k \ge 0$ and unreduced $k \ge 1$, plus $k = 0$ unreduced counterexamples on `standardSimplex 1` (`## Formalization Notes`). |
| `BorderFacetCoarea.lean` | Border-facet extension $X'$, degree-$2$ active-ridge correspondence, level-set cuts $C_i$, sweep quotient $h[f] \ge h_m$, and discrete coarea identity. |
| `BuserCheeger.lean` | Theorem 2.7(1) Buser inequality ($\lambda_m \le h_m$), Theorem 2.7(2) Cheeger inequality ($h_m^2/(2(m+1)) \le \lambda_m$), and two-sided corollaries on orientable pseudomanifolds. |
| `NonOrientableExample.lean` | Example 2.8 (`rp2Six` and general closed non-orientable $m$-pseudomanifolds: $h_2 = 0 < \lambda_2$) and $\mathbb{RP}^2$ cohomology torsion remark ($h^1 = 0 < \lambda^1$). |
| `SharpnessExamples.lean` | General graph Buser inequality ($\widetilde{\lambda}^0 \le 2\widetilde{h}^0$) and Example 2.9 barbell tree family $G_k$ ($\widetilde{h}^0 = 1/(k+1)$, $h_1 = 2/3$, $\lambda_1 \to 0$). |
| `BallGluing.lean` | Single-ridge boundary-collar gluing, bistellar flip `IsCombinatorialBall` preservation, construction of $X_k$ (`familyX`), Lemma 2.11 (`IsConstructible`), Lemma 2.12 (`IsNonBranching`), and `isSimplicialBall_familyX`. |
| `FamilyX.lean` | Boundary-face and cell bridges for $X_k$, Lemma 2.13 ($h^{m-1}(X_k) = 1/k$), Lemma 2.14 ($h_m(X_k) \ge m - 1$), and Proposition 2.10(1) ($\lambda^{m-1}(X_k) \ge (m-1)^2/(2(m+1))$, $h^{m-1}(X_k) \to 0$). |
| `IteratedStellar.lean` | Definition 2.15 iterated facet stellar subdivision (`iteratedStellarSubdivision`), permutation invariance, and preservation of balls, non-branching, and orientability. |
| `FamilyYBase.lean` | Recursive inner-facet stellar-subdivision family $Y_k$ (`familyY`) and proofs of `IsSimplicialBall`, `IsNonBranching`, `IsOrientablePseudomanifold`, and `IsOrientableMComplex`. |
| `FamilyYCounts.lean` | Invariance of the $m+1$ boundary faces of $Y_k$, exact inner/outer/total facet counts (`facetCount_familyY_eq`), and `m = 2, k = 2` witness (`9 ≠ 6`) for `## Formalization Notes`. |
| `FamilyY.lean` | Lemma 2.16 ($h^{m-1}(Y_k) \ge 1/k$), Lemma 2.17 ($h_m(Y_k) \le 1/m^{k-1}$ and sharp bound), Proposition 2.10(2) ($\lambda^{m-1}(Y_k) \le 1/m^{k-1}$), and cochain lower-bound impossibility. |
| `SimpleGraphDirichlet.lean` | Unnormalized Fan Chung Dirichlet graph Cheeger constant $h_S(G)$, Dirichlet Laplacian $L_0^S$, spectral gap $\lambda_S(G)$, and $h_S \ge \lambda_S \ge h_S^2/(2(m+1))$. |
| `DirichletGraph.lean` | Appendix A: dual Dirichlet graph $G$ with border set $S$, $h_m(X) = h_S(G)$, $L_m \simeq L_0^S \iff$ orientable, Theorem 2.7 reduction to Fan Chung's inequality, and $\mathbb{RP}^2_6$ comparison. |
| `MainResults.lean` | Synthesis of the classical two-sided graph Cheeger inequality, standard simplex Laplacian spectrum ($L_k(\Sigma^{m-1}) = m \cdot \mathrm{id}$, $\widetilde{\lambda}^0(\Sigma^{m-1}) = m$), Proposition 2.10, and Section 1.2 impossibilities. |

## Paper-to-Lean Correspondence

| Paper Reference (`Comb_Boundary_Cheeger_Inequality.tex`) | Formalized Lean Declarations (`Papers.arxiv_1209_5091`) |
|:--- |:--- |
| Sec. 1.1: Graph Cheeger inequality $h^2/(2\max d_v) \le \lambda \le 2h$ | `reducedCoboundaryCheeger_sq_div_le_reducedUpSpectralGapZero`, `reducedUpSpectralGapZero_le_two_mul_reducedCoboundaryCheeger`, `two_sided_classical_graph_cheeger` |
| Sec. 1.2: Two-sided boundary Cheeger inequality on orientable pseudomanifolds | `two_sided_cheeger_of_isOrientablePseudomanifold`, `two_sided_cheeger_of_isOrientableMComplex` |
| Sec. 1.2: Impossibility of universal $h^{m-1}$ / $\lambda^{m-1}$ upper/lower bounds ($m \ge 2$) | `not_exists_cheeger_upper_bound`, `not_exists_cheeger_lower_bound`, `exists_cofaceCount_familyY_eq_two`, `sup_cofaceCount_familyY_eq_two` |
| Sec. 2.1: $m$-complexes, balls, $\Sigma^m$, constructibility, non-branching, adjacency, $d_s$ | `IsSimplicialMComplex`, `IsSimplicialBall`, `standardSimplex`, `IsConstructible`, `IsNonBranching`, `IsBoundaryFace`, `LowerAdjacent`, `UpperAdjacent`, `cofaceCount` |
| Sec. 2.2: Ordered chains, cochains, cohomology, UCT duality | `SimplicialCochain`, `coboundaryMap`, `inCoboundaryMap`, `SimplicialCohomology`, `cohomologyDualHomologyEquiv` |
| Sec. 2.3: $L_k^{\mathrm{up}}$, $L_k^{\mathrm{down}}$, $L_k$, $\lambda^k$, $\lambda_k$, spectral & homology criteria | `upLaplacian`, `downLaplacian`, `laplacian`, `upSpectralGap`, `downSpectralGap`, `hasEigenvalue_laplacian_iff`, `upSpectralGap_eq_downSpectralGap_succ`, `downSpectralGap_eq_zero_iff`, `upSpectralGap_eq_zero_iff`, `reducedUpSpectralGapZero_eq_downSpectralGap_one` |
| Sec. 2.4: Definitions 2.1–2.2 ($h^k$, $h_k$), Figures `Z2_CoBoundary_Example` & `Real_CoBoundary_Example`, vanishing & graph cut | `coboundaryCheeger`, `boundaryCheeger`, `boundaryCheeger_eq_zero_iff`, `coboundaryCheeger_eq_zero_iff`, `reducedCoboundaryCheeger`, `reducedBoundaryCheeger`, `reducedCoboundaryCheeger_zero_eq_graphCut` |
| Sec. 2.5, Lemma 2.3: $h_1 = 2/\mathrm{diam}$ when $H_1(X;\mathbb{Z}_2) = 0$ | `simplicialDist`, `IsGeodesic`, `simplicialDiam`, `boundaryCheeger_one_eq_two_div_simplicialDiam` |
| Sec. 2.5, Lemma 2.4 & Lemma 2.5: $h^{m-1} = 1/\mathrm{rad}$ | `simplexStar`, `simplexDepth`, `IsDepthAttainingCochain`, `simplicialRadius`, `exists_chain_of_isDepthAttainingCochain`, `coboundaryCheeger_pred_eq_one_div_simplicialRadius` |
| Sec. 2.5, Lemma 2.6: $\Sigma^{m-1}$ Cheeger lower bounds (see [Formalization Notes](#formalization-notes) for $k = 0$) | `coboundaryCheeger_standardSimplex_pred_ge`, `boundaryCheeger_standardSimplex_pred_ge`, `reducedCoboundaryCheeger_standardSimplex_pred_ge`, `reducedBoundaryCheeger_standardSimplex_pred_ge`, `not_coboundaryCheeger_standardSimplex_one_zero_ge`, `not_boundaryCheeger_standardSimplex_one_zero_ge` |
| Sec. 2.5 (line 308): Standard simplex Laplacian spectrum $L_k(\Sigma^{m-1}) = m\cdot\mathrm{id}$ | `laplacian_standardSimplex_succ`, `hasEigenvalue_laplacian_standardSimplex_succ`, `reducedUpSpectralGapZero_standardSimplex` |
| Sec. 2.6, Theorem 2.7, Part (1) & Part (2) (w/ Figure `Phantom_Simplices_Example`) | `IsOrientationAssignment`, `CanSimilarlyOrient`, `downSpectralGap_top_le_boundaryCheeger`, `borderFacetExtension`, `coarea_borderFacetExtension`, `boundaryCheeger_sq_div_le_downSpectralGap_top` |
| Sec. 2.6, Example 2.8 (Figures `RP2_Triang` & `RP2_Fund_Poly`) & cohomology torsion remark | `boundaryCheeger_lt_downSpectralGap_of_not_isOrientablePseudomanifold`, `boundaryCheeger_lt_downSpectralGap_rp2Six_two`, `nontrivial_simplicialCohomology_rp2Six_zmod2_one`, `upSpectralGap_rp2Six_one_pos` |
| Sec. 2.6, Example 2.9 (Figure `Graph_Family_Gl`) | `barbellTree`, `simplicialDiam_barbellTree`, `boundaryCheeger_barbellTree_one`, `reducedCoboundaryCheeger_barbellTree_zero`, `downSpectralGap_barbellTree_one_le`, `downSpectralGap_lt_cheeger_bound_barbellTree` |
| Sec. 2.6, Proposition 2.10 & Figures `SimpComp_Family_Xl`, `SimpComp_Family_Yl` | `proposition_cochain`, `not_exists_cheeger_upper_bound_familyX`, `not_exists_cheeger_lower_bound_familyY` |
| Sec. 2.6, Lemmas 2.11–2.14: family $X_k$ construction, properties, $h^{m-1}(X_k) = 1/k$, $h_m(X_k) \ge m-1$ | `familyX`, `isConstructible_familyX`, `isNonBranching_familyX`, `isSimplicialBall_familyX`, `coboundaryCheeger_familyX`, `boundaryCheeger_familyX_ge`, `upSpectralGap_familyX_ge` |
| Sec. 2.6, Definition 2.15 & Lemmas 2.16–2.17 (see [Formalization Notes](#formalization-notes) for Lemma 2.17 proof facet count) | `iteratedStellarSubdivision`, `familyY`, `isSimplicialBall_familyY`, `isOrientableMComplex_familyY`, `coboundaryCheeger_familyY_ge`, `facetCount_familyY_eq`, `facetCount_familyY_two_two_eq_nine`, `boundaryCheeger_familyY_le_sharp`, `boundaryCheeger_familyY_le`, `upSpectralGap_familyY_le` |
| Sec. 3: Discussion and open problems | Narrative discussion of torsion, Fan Chung's inequality, intermediate dimensions, higher-order $h^{k,j}$, and manifolds (no theorem statements). |
| Appendix A (w/ Figure `RP2_Graph`): Unnormalized Fan Chung Dirichlet inequality, dual graph $G$, and $\mathbb{RP}^2_6$ comparison | `fan_chung_unnormalized_dirichlet_cheeger`, `dualDirichletGraph`, `boundaryCheeger_top_eq_dirichletGraphCheeger`, `exists_dualCoordEquiv_intertwines_laplacian_iff_isOrientableMComplex`, `buser_cheeger_of_orientable_via_dirichletGraph`, `rp2Six_dirichlet_comparison` |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_1209_5091'`, and `lake exe axioms --module 'Papers.arxiv_1209_5091'`.

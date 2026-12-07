# Exploration of Network Scaling: Variations on Optimal Channel Networks (`arXiv:1210.7572`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms, without `sorry`) of:

> Lily Briggs and Mukkai Krishnamoorthy, *Exploration of Network Scaling: Variations on Optimal
> Channel Networks* (`arXiv:1210.7572`, 2012; DOI: `10.1073/pnas.1313866110`).

## Formalization Notes

The notes below record verified statement and proof-step discrepancies found while formalizing Lily Briggs and Mukkai Krishnamoorthy, *Exploration of Network Scaling: Variations on Optimal Channel Networks* (`arXiv:1210.7572`, `Analytical_Results.tex`).

### 1. Missing corner-outlet hypothesis in Theorem 2 (`Analytical_Results.tex`, line 35)

- **Source statement** (`Analytical_Results.tex`, line 35):
  > **Theorem 2.** *For an $n \times n$ eight-neighbor grid $G$, the optimal $H_1(s)$ is $\frac{4n^3 - 3n^2 - n}{6}$.*
- **Note**:
  In Section 2 (`DefsandMeths.tex`, line 3), an Optimal Channel Network is defined on a grid with "a single root (call it the outlet)", without restricting the root to a corner node. The proof of Theorem 2 (`Analytical_Results.tex`, line 45) adds *"Assuming the outlet is located in a corner, $|C_k| = 2k - 1$"*, and Section 5 (`Alternative_Models.tex`, line 11) similarly specifies *"choosing the outlet to be an arbitrary corner node"*. When the outlet is not located at a corner of the $n \times n$ eight-neighbor grid (and for $n \ge 1$ so an outlet exists), the formula $\frac{4n^3 - 3n^2 - n}{6}$ overestimates the minimum $H_1(s)$.
- **Verified Lean counterexample** (`Papers.arxiv_1210_7572.EnergyBounds`):
  `Papers.arxiv_1210_7572.erratum_thm2_nonCorner_counterexample` constructs `centerStar3` on the $3 \times 3$ eight-neighbor grid `kingGridGraph 3 3` with center outlet `r = (1, 1)` (`¬ IsCorner 3 r`), where every non-center vertex is adjacent to `(1, 1)` and has area $1$, giving:
  $$H_1(\mathrm{centerStar3}) = 8 < 13 = \frac{4 \cdot 3^3 - 3 \cdot 3^2 - 3}{6}.$$
- **Amended formalization**:
  `Papers.arxiv_1210_7572.unitEnergy_one_ge_of_isCorner`, `Papers.arxiv_1210_7572.unitEnergy_one_cornerShortestPathTree`, and `Papers.arxiv_1210_7572.isOptimalChannelNetwork_one_cornerShortestPathTree` establish the exact optimal energy $\frac{4n^3 - 3n^2 - n}{6}$ under the hypotheses `0 < n` and `IsCorner n r` (for unit link weights).

### 2. Intermediate algebraic evaluations in the proof of Theorem 3 (`Analytical_Results.tex`, lines 87–89)

- **Source text** (`Analytical_Results.tex`, lines 86–89, Theorem 3):
  $$\sum_{k=2}^n \bigl[2k - 2 + (n^2 - k^2 + 1)^\gamma\bigr] \;\ge\; n^2 - 3n + n^{2\gamma + 1} - n^{2\gamma} - \sum_{k=2}^n k^{2\gamma}$$
  followed by: *"For $\gamma = 0.5$, this evaluates to $2n^2 - 4n - (\frac{n^2 - n}{2} - 1) = \frac{3}{2}n^2 - \frac{7}{2}n + 1$."*
- **Evaluation discrepancy**:
  1. On line 87, $\sum_{k=2}^n (2k - 2) = n^2 - n$ is underestimated as $n^2 - 3n$. (The resulting inequality holds for all $n \ge 0$, though it is weaker by $2n$.)
  2. On line 89, substituting $\gamma = 0.5$ into the right-hand side of line 87 yields $\sum_{k=2}^n k^{2(0.5)} = \sum_{k=2}^n k = \frac{n^2 + n}{2} - 1$ rather than $\frac{n^2 - n}{2} - 1$, so the line-87 right-hand side evaluates to $\frac{3}{2}n^2 - \frac{9}{2}n + 1$ instead of $\frac{3}{2}n^2 - \frac{7}{2}n + 1$.
- **Verified Lean counterexample** (`Papers.arxiv_1210_7572.EnergyBounds`):
  `Papers.arxiv_1210_7572.erratum_thm3_proof_line89_counterexample` proves that for all `2 ≤ n`, $\sum_{k=2}^n k = \frac{n^2 + n}{2} - 1 > \frac{n^2 - n}{2} - 1$, and specifically at $n = 2$ the line-87 expression at $\gamma = 1/2$ evaluates to $-2 \ne 0 = \frac{3}{2}(2)^2 - \frac{7}{2}(2) + 1$.
- **Amended / strengthened formalizations**:
  Retaining the exact sum $\sum_{k=2}^n (2k - 2) = n^2 - n$ yields the stronger corner-outlet bound `Papers.arxiv_1210_7572.unitEnergy_half_ge_sharp_of_isCorner`:
  $$\frac{3}{2}n^2 - \frac{5}{2}n + 1 \le H_{0.5}(D)$$
  for all `0 < n` and `IsCorner n r`. Moreover, `Papers.arxiv_1210_7572.theorem_3_half_lower_bound` proves the printed bound $\frac{3}{2}n^2 - \frac{7}{2}n + 1 \le H_{0.5}(D)$ unconditionally for all `0 < n` and every outlet `r : Fin n × Fin n` (corner or interior).

## Source & Attribution

- **Title**: *Exploration of Network Scaling: Variations on Optimal Channel Networks*
- **Author(s)**: Lily Briggs, Mukkai Krishnamoorthy
- **Source**: https://arxiv.org/abs/1210.7572 (`arXiv:1210.7572v1`, Submitted: 2012-10-29, DOI: `10.1073/pnas.1313866110`)
- **Copyright**: Copyright © 2012 Lily Briggs and Mukkai Krishnamoorthy (retained by the authors under CC BY 3.0).
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: As provided in the CC BY 3.0 license legal code, the source work and this adaptation are provided on an "as-is" basis without warranties of any kind.
- **Modifications**: This Lean 4 formalization (`Papers/arxiv_1210_7572.lean`, `Papers/arxiv_1210_7572/*.lean`, and `README.md`) is an AI-generated adaptation derived from the source LaTeX preprint; no endorsement by the original authors or licensors is implied.

## Scope

- **Formalized scope**: All mathematical definitions, recursive equations, optimization step invariants, Lemma 1, Theorem 2 (with corner-outlet repair and non-corner counterexample), Theorem 3 (proved unconditionally for all outlets `r` on `n × n` grids and in sharpened form for corner outlets), the volume-scaling identity $V_x = A_x \langle L_x \rangle$, 2D and 3D grid models, Figure 1 (`4 × 4` orthogonal tree witness), and the Section 5 Euclidean Steiner energy model with `2 × 2` OCN optimality (`1 / 2 ≤ γ`) and exact `2 × 2` crossover analysis.
- **Outside formal proof scope**: Empirical simulation runs and log-log regression fits in Section 4 (`Experimental_Results.tex`), the numerical `3 × 3`, `4 × 4`, `5 × 5` crossover entries in Table 3 (`Alternative_Models.tex`), global $H_{1/2}$-optimality of the `4 × 4` Figure 1 tree over all spanning trees on `rectGridGraph 4 4`, and general geometric Steiner length-minimality of `steiner2x2` over all planar networks in $\mathbb{R}^2$.
- **Canonical carriers reused**: Built directly on `Mathlib` (`SimpleGraph`, `EuclideanSpace ℝ (Fin 2)`, `Real.concaveOn_rpow`, `intermediate_value_Ioo`), `TauCeti` (`ArrowWalk`, `IsWeaklyMajorizedBy`), and `PaperLib` (`Digraph.IsRootedTree`, `Digraph.IsOutForest`, `Digraph.vertexHeight`, `Combinatorics.Grid.rectGridGraph`, `Combinatorics.Grid.triangulatedGridGraph`, `Combinatorics.Grid.intLInfDist`, `Combinatorics.Grid.intStarGraph`, `TauCeti.MajorizedBy`, `TauCeti.MajorizedBy.sum_comp_ge_of_concaveOn`).

To build this formalization:

```bash
lake build
```

## Module Architecture

| Module | Lines | Scope |
|:--- | ---: |:--- |
| `Papers/arxiv_1210_7572.lean` | 75 | Public umbrella re-exporting all five submodules. |
| `Papers/arxiv_1210_7572/ChannelTree.lean` | 1,485 | Section 2 (`DefsandMeths.tex`) & Section 3.2 (`Analytical_Results.tex`): directed spanning trees toward an outlet `r`, node partial order, `area` & Eq. (1), `volume` & Eqs. (2)–(3), `V_x = A_x ⟨L_x⟩`, greedy and max-distance upstream lengths, energy `H_γ` & Eq. (4), `γ = 0, 1` cases, OCN existence, single-link rewiring (Algorithm 1) with finite descent, and `Fin 3` witnesses. |
| `Papers/arxiv_1210_7572/ConcaveMin.lean` | 385 | Section 3.1 Lemma 1 (`Analytical_Results.tex`): extreme concentrated vector majorization, concave power-sum minimization (`0 ≤ γ ≤ 1`) over `Fin n → ℝ`, `Fin n → ℤ`, and `Finset`, attainment witness, and `γ = 2` sharpness counterexample. |
| `Papers/arxiv_1210_7572/GridNetworks.lean` | 1,299 | Section 2 & 3.1 (`DefsandMeths.tex`, `Analytical_Results.tex`): 2D 8-neighbor `kingGridGraph`, Chebyshev metric & exact graph distance, coordinate symmetries and `IsCorner` normalization, 3D `cubeGridGraph` / `cubeStarGraph` with `2 × 2 × 2` witness, and the Figure 1 (`4 × 4` orthogonal) channel tree witness (`24.3024964149 < H_{1/2}(s_1) < 24.3024964150`). |
| `Papers/arxiv_1210_7572/EnergyBounds.lean` | 1,496 | Section 3.1 Theorems 2 & 3 (`Analytical_Results.tex`): corner stripes `C_k`, Eqs. (5)–(6), amended Theorem 2 (`(4n^3 - 3n^2 - n)/6`) with optimal shortest-path tree and `3 × 3` non-corner counterexample, corner general-`γ` and sharp `(3/2)n^2 - (5/2)n + 1` bounds, unconditional Theorem 3 for all outlets `r`, and proof line 89 evaluation witness. |
| `Papers/arxiv_1210_7572/SteinerComparison.lean` | 1,072 | Section 5 (`Alternative_Models.tex`): terminal-weighted Euclidean energy on `EuclideanSpace ℝ (Fin 2)`, `γ = 0` minimum-length optimality, `2 × 2` OCN optimality (`1 / 2 ≤ γ`), explicit `2 × 2` Steiner tree vs OCN energy comparison, unique crossover `γ* ∈ (0, 1)`, and certified rational enclosure `41/74 < γ* < 56/101` (`0.554 < γ* < 0.5545`). |

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_1210_7572`.

| Source item | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 2 (`DefsandMeths.tex`, lines 3–6): spanning tree directed to outlet `r`, partial order `x ≤ y`, unique outgoing links | `ChannelTree.lean` | `IsChannelNetwork`, `parent`, `channelLE`, `channelLT`, `isPartialOrder_channelLE`, `exists_isChannelNetwork_of_connected` |
| Section 2, Eq. (1) (`DefsandMeths.tex`, lines 8–13): node area $A_x = \sum_y A_y + 1$ | `ChannelTree.lean` | `area`, `area_eq_sum_children_add_one`, `card_le_sum_area_of_forall_reflTransGen`, `Iso.area_eq` |
| Section 2, Eqs. (2)–(3) (`DefsandMeths.tex`, lines 15–25): volume $C_x = \sum_{x<y} A_y = \sum_y (C_y + A_y)$ | `ChannelTree.lean` | `volume`, `volume_eq_sum_children`, `treeDist`, `volume_eq_sum_treeDist` |
| Section 2 (`DefsandMeths.tex`, line 27): greedy max-area and max-distance upstream lengths | `ChannelTree.lean` | `maxUpstreamLength`, `IsGreedyUpstreamStep`, `IsGreedyUpstreamPath`, `exists_isSource_greedyUpstreamPath`, `greedyPath_length_le_maxUpstreamLength` |
| Section 2, Eq. (4) (`DefsandMeths.tex`, lines 29–35, 72): energy $H_\gamma(s)$, OCNs, and `γ = 1, 0` specializations | `ChannelTree.lean` | `energy`, `unitEnergy`, `unitEnergy_one_eq_volume_root`, `energy_zero_eq_sum_lengths`, `unitEnergy_zero_eq_card_sub_one`, `IsOptimalChannelNetwork`, `exists_isOptimalChannelNetwork` |
| Section 2, Figure 1 (`DefsandMeths.tex`, lines 37–67): $4 \times 4$ orthogonal channel tree $s_1$ with $H_{1/2}(s_1) = 24.3024964149$ (global optimality outside formal scope) | `GridNetworks.lean` | `fig1OrthParent`, `fig1OrthTree`, `isChannelNetwork_fig1OrthTree`, `area_fig1OrthTree`, `unitEnergy_half_fig1OrthTree`, `unitEnergy_half_fig1OrthTree_bounds` |
| Section 2, Figures 2–4 (`DefsandMeths.tex`, lines 77–95, 180–187): 2D 8-neighbor grid and 3D grid networks | `GridNetworks.lean` | `kingDist`, `kingGridGraph`, `kingGridGraph_dist`, `degree_kingGridGraph_le_eight`, `cubeGridGraph`, `cubeStarGraph`, `cubeTwoTree`, `area_cubeTwoTree` |
| Section 2, Algorithm 1 (`DefsandMeths.tex`, lines 99–132): single-node rewiring & energy descent | `ChannelTree.lean` | `rewireNode`, `isChannelNetwork_rewireNode_iff`, `IsLocalOptimalChannelNetwork`, `IsRewireImproveStep`, `exists_localOptimalChannelNetwork_descent` |
| Section 3.1, Lemma 1 (`Analytical_Results.tex`, lines 7–32): concave power-sum minimization | `ConcaveMin.lean` | `extremeSumVec`, `majorizedBy_extremeSumVec`, `sum_rpow_ge_of_ge_le_sum`, `optimalVecLem3`, `lem3_int_optimal`, `lem3_int_optimal_bound`, `finset_sum_rpow_ge_of_one_le_sum_ge` |
| Section 3.1, Theorem 2 & Eqs. (5)–(6) (`Analytical_Results.tex`, lines 35–65): optimal $H_1(s) = (4n^3 - 3n^2 - n)/6$ (for corner outlets; see `## Formalization Notes`) | `EnergyBounds.lean` | `stripe`, `card_stripe_zero`, `unitEnergy_eq_sum_stripes_zero`, `sum_area_stripe_ge_zero`, `sum_stripe_area_formula`, `unitEnergy_one_ge_of_isCorner`, `cornerShortestPathTree`, `unitEnergy_one_cornerShortestPathTree`, `isOptimalChannelNetwork_one_cornerShortestPathTree`, `erratum_thm2_nonCorner_counterexample` |
| Section 3.1, Theorem 3 (`Analytical_Results.tex`, lines 68–90): $H_{0.5}(s) \ge \frac{3}{2}n^2 - \frac{7}{2}n + 1$ (see `## Formalization Notes` for line 89 evaluation note) | `EnergyBounds.lean` | `stripe_rpow_sum_ge_zero`, `unitEnergy_rpow_ge_of_isCorner`, `unitEnergy_half_ge_sharp_of_isCorner`, `card_nonLeaves_ge`, `theorem_3_half_lower_bound`, `erratum_thm3_proof_line89_counterexample` |
| Section 3.2 (`Analytical_Results.tex`, line 98): volume scaling $V_x = A_x \langle L_x \rangle$ | `ChannelTree.lean` | `meanUpstreamDist`, `volume_eq_area_mul_meanUpstreamDist`, `meanUpstreamDist_eq_sum_treeDist_div` |
| Section 5 (`Alternative_Models.tex`, lines 7–100, Figure 10(a), Table 3): terminal area, Euclidean energy, `γ = 0` comparison, `2 × 2` OCN optimality (`1 / 2 ≤ γ`), and `2 × 2` crossover `0.55433153188825812933` | `SteinerComparison.lean` | `terminalArea`, `euclideanEnergy`, `totalEuclideanLength`, `euclideanEnergy_zero_eq_totalLength`, `euclideanEnergy_zero_le_of_minLength`, `ocnStar2x2`, `isOptimalChannelNetwork_ocnStar2x2_of_half_le`, `isOptimalChannelNetwork_ocnStar2x2_half`, `steiner2x2`, `euclideanEnergy_ocnStar2x2`, `euclideanEnergy_steiner2x2`, `existsUnique_crossover_2x2`, `crossover2x2`, `crossover2x2_rational_enclosure`, `crossover2x2_enclosure` |

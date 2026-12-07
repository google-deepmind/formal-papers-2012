# Formalization of `arXiv:1203.2543`: Biclique-Colouring Verification Complexity and Biclique-Colouring Power Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Biclique-colouring verification complexity and biclique-colouring power graphs*
- **Author(s)**: Hélio B. Macêdo Filho, Simone Dantas, Raphael C. S. Machado, Celina M. H. de Figueiredo
- **Copyright**: Copyright © 2012 Hélio B. Macêdo Filho, Simone Dantas, Raphael C. S. Machado, Celina M. H. de Figueiredo (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1203.2543 (`arXiv:1203.2543v2`); arXiv:1203.2543
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all results of Macêdo Filho, Dantas, Machado, and de Figueiredo (*Biclique-colouring verification complexity and biclique-colouring power graphs*, `arXiv:1203.2543`) in Lean 4 (`v4.36.0`) under namespace `Papers.arxiv_1203_2543`.

The formalization builds on:
- **Mathlib**: `SimpleGraph`, `SimpleGraph.Coloring`, `SimpleGraph.chromaticNumber`, `SimpleGraph.CliqueFree`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`.
- **PaperLib**: `PaperLib.SimpleGraph.HasInducedCycle` (`PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle`).
- **CslibFrontier**: `Cslib.Complexity.Graph`, `encGraph`, `NP`, `coNP`, `NPComplete`, `coNPComplete`, `PolyTimeReducible`, `EUThreeSAT`, `EUThreeSAT_npComplete`, `mem_NP_of_subsetWitness`, and `Turing.MultiTapeTM.ComputableInPolyTime`.

## Modules

- [`Defs.lean`](Papers/arxiv_1203_2543/Defs.lean): maximal cliques, bicliques, maximal stars, clique/biclique/star hypergraph colourings and chromatic numbers (`κ_C`, `κ_B`, `κ_S`), induced `P_2`/`P_3`/`C_4`, claw-free and `{C_4, K_4}`-free graphs, powers of paths `P_n^k`, powers of cycles `C_n^k`, and general structural relations.
- [`PathPowers.lean`](Papers/arxiv_1203_2543/PathPowers.lean): Lemma 3 (bicliques of `P_n^k`), Theorems 5 and 6 (exact `κ_B(P_n^k)` across all ranges), and the Section 6 equality `κ_S(P_n^k) = κ_B(P_n^k)`.
- [`CyclePowers.lean`](Papers/arxiv_1203_2543/CyclePowers.lean): Lemma 4 (bicliques of `C_n^k`), Theorem 7 (even division algorithm), Lemma 8 and Theorem 9 (`κ_B(C_n^k) ≤ 3` and `κ_S(C_n^k) ≤ 3`), and Theorem 10 (`κ_B(C_n^k) = 2` for `2k + 2 ≤ n ≤ 3k + 1`).
- [`CycleColoring.lean`](Papers/arxiv_1203_2543/CycleColoring.lean): Lemma 11 (monochromatic-block characterization of `P_3`-free `2`-colourings of `C_n^k`, boundary counterexample at `n = 2k + 2, k ≥ 2`, sharp repaired converse, `n = 3k + 2` strengthening) and the Diophantine block-decomposition equivalence.
- [`CycleAlgorithm.lean`](Papers/arxiv_1203_2543/CycleAlgorithm.lean): Theorem 12 (`κ_B(C_n^k) ∈ {2, 3}` for `n ≥ 3k + 2`), Theorem 13 and Algorithm 1 (`cyclePowerBicliqueChromaticAlg`), Corollary 14 (`n ≥ 2k^2`), Theorem 17 (exact Section 6 star-chromatic characterizations for `C_n^k`), and the Figure 4 (`C_{11}^3`) and Figure 10 (`C_{11}^4`) witnesses.
- [`ComplexityNP.lean`](Papers/arxiv_1203_2543/ComplexityNP.lean): decision problem definitions (`BicliqueContainment`, `C4K4FreeBicliqueContainment`, `BicliqueColoringCheck`, `StarColoringCheck`, and `{C_4, K_4}`-free restrictions) together with `NP` and `coNP` membership proofs.
- [`Complexity.lean`](Papers/arxiv_1203_2543/Complexity.lean): Theorem 1 (`NP`-completeness of `BicliqueContainment` even on `{C_4, K_4}`-free graphs), Corollary 2 (`coNP`-completeness of biclique-colouring verification), Corollary 15 (`coNP`-completeness of star-colouring verification on `{C_4, K_4}`-free graphs), polynomial-time computability of Algorithm 1, and non-vacuity witnesses.

## Mapping of Paper Results

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_1203_2543.*`) |
| --- | --- |
| §1 Clique/biclique/star-colouring & `κ_C, κ_B, κ_S` | `IsBiclique`, `IsMaximalStar`, `cliqueChromaticNumber`, `bicliqueChromaticNumber`, `starChromaticNumber` |
| §1 Relations (`κ_B ≤ χ`, `C_4`-free `κ_S = κ_B`, claw-free bicliques) | `bicliqueChromaticNumber_le_chromaticNumber`, `starChromaticNumber_eq_bicliqueChromaticNumber_of_not_hasInducedCycle_four`, `IsClawFree.isInducedP2_or_isInducedP3_or_isInducedC4` |
| Problem 2.1 (`prob:confinamentobicliquemaximal`) | `BicliqueContainment`, `C4K4FreeBicliqueContainment` |
| Theorem 1 (`thm:bicliquecoloracaoinvalidanpcompleto`) | `c4k4FreeBicliqueContainment_npComplete`, `bicliqueContainment_npComplete` |
| Corollary 2 (`cor:checkbicliquecolouring`) | `c4k4FreeBicliqueColoringCheck_coNPComplete`, `bicliqueColoringCheck_coNPComplete` |
| Lemma 3 (`lem:powerofpathsbicliques`) | `isBiclique_pathPower_iff_le`, `pathPower_bicliques_mid`, `isBiclique_pathPower_iff_ge` |
| Lemma 4 (Cases 1, 2, 4, `lem:powerofcyclesbicliques`) | `isBiclique_cyclePower_iff_le`, `isBiclique_cyclePower_iff_mid`, `isBiclique_cyclePower_iff_ge` |
| Lemma 4 (Case 3, `lem:powerofcyclesbicliques`) | `cyclePower_bicliques_three_four` |
| §4 Extreme case `n ≤ k + 1` | `bicliqueChromaticNumber_pathPower_of_le` |
| Theorem 5 (`thm:kappabpowerofpathfirstinterval`) | `bicliqueChromaticNumber_pathPower_mid` |
| Theorem 6 (`thm:kappabpowerofpathsecondinterval`) | `bicliqueChromaticNumber_pathPower_ge` |
| Abstract / Table 1 unified `κ_B(P_n^k)` | `bicliqueChromaticNumber_pathPower` |
| §5 Extreme case `n ≤ 2k + 1` | `bicliqueChromaticNumber_cyclePower_of_le` |
| Theorem 7 (`thm:division`) | `even_division_algorithm` |
| Lemma 8 (`lem:3colouringnomonoP3`) | `cyclePowerThreeColoring`, `no_mono_P3_cyclePowerThreeColoring`, `exists_three_coloring_no_mono_P3_cyclePower` |
| Theorem 9 (`thm:bicliqueupperboundpowerofcycle`) | `bicliqueChromaticNumber_cyclePower_le_three`, `starChromaticNumber_cyclePower_le_three` |
| Theorem 10 (`thm:kappabpowerofcyclesecondinterval`) | `bicliqueChromaticNumber_cyclePower_mid` |
| Lemma 11 (Forward & repaired converse, `l:iff`) | `no_mono_P3_of_allBlocksSizeKOrKAddOne`, `exists_mono_P3_reach_of_not_allBlocksSizeKOrKAddOne`, `exists_mono_P3_or_C4_of_eq_three_mul_add_two` |
| Lemma 11 (Boundary counterexample at `n = 2k + 2`, `l:iff`) | `lemma_iff_boundary_counterexample`, `lemma_iff_counterexample_C6_2` |
| Theorem 12 (`thm:kappabpowerofcyclethirdinterval`) | `bicliqueChromaticNumber_cyclePower_eq_two_iff`, `bicliqueChromaticNumber_cyclePower_eq_three_of_not` |
| Theorem 13 & Algorithm 1 (`thm:algoritmopowerofcycle`, `alg:numerobicliquecromaticopowerofcycle`) | `cyclePowerBicliqueChromaticAlg`, `cyclePowerBicliqueChromaticAlg_eq`, `computableInPolyTime_cyclePowerBicliqueChromaticAlg` |
| Figure 4 witness (`C_{11}^3`, `main.tex:649-655`) | `bicliqueChromaticNumber_cyclePower_11_3` |
| Corollary 14 (§6, `n ≥ 2k^2`, `main.tex:1032-1035`) | `bicliqueChromaticNumber_cyclePower_eq_two_of_two_mul_sq_le` |
| Corollary 15 (§6, star-colouring verification, `main.tex:1070-1073`) | `c4k4FreeStarColoringCheck_coNPComplete` |
| Theorem 16 (§6, star-chromatic on `P_n^k`, `main.tex:1105-1108`) | `starChromaticNumber_pathPower_eq_bicliqueChromaticNumber` |
| Theorem 17 (§6, star-chromatic on `C_n^k`, `main.tex:1111-1118`) | `starChromaticNumber_cyclePower_eq_bicliqueChromaticNumber`, `starChromaticNumber_cyclePower_eq_two_iff`, `starChromaticNumber_cyclePower_eq_three_of_not` |
| Figure 10 witness (`C_{11}^4`, `main.tex:1095-1103`) | `bicliqueChromaticNumber_cyclePower_11_4`, `starChromaticNumber_cyclePower_11_4` |

## Formalization Notes

- **Boundary condition in Lemma 11 (`l:iff`, `main.tex:764-773`, `arXiv:1203.2543`)**: Lemma 11 is stated for all $n \ge 2k + 2$ ($k \ge 1$) as an equivalence between every monochromatic block having size $k$ or $k + 1$ and the absence of a monochromatic induced $P_3$ of reach $k + 1$ or $k + 2$. While the forward direction holds for all $n \ge 2k + 2$ (`Papers.arxiv_1203_2543.no_mono_P3_of_allBlocksSizeKOrKAddOne`), the converse does not hold at the boundary $n = 2k + 2$ whenever $k \ge 2$: in the subcase where $v_{i+k}$ has colour $c_1$ and $v_{i+k+1}$ has colour $c_2$, the backward distance between $v_{i-1}$ and $v_{i+k+1}$ is $n - (k + 2) = k$, so $\{v_{i-1}, v_{i+k-x}, v_{i+k+1}\}$ induces a triangle rather than a $P_3$. More generally, in $C_{2k+2}^k$ two vertices are non-adjacent precisely when they are antipodal (distance $k + 1$), so selecting one vertex from each antipodal pair with $\{v_0\}$ isolated as a singleton monochromatic block yields two monochromatic cliques $K_{k+1}$ and hence no monochromatic induced $P_3$ despite having a block of size $1 \notin \{k, k + 1\}$.
  - **Compiling disproofs** (under standard Lean axioms): `Papers.arxiv_1203_2543.lemma_iff_boundary_counterexample` (all $k \ge 2$) and `Papers.arxiv_1203_2543.lemma_iff_counterexample_C6_2` ($C_6^2$).
  - **Sharp repaired converse**: `Papers.arxiv_1203_2543.exists_mono_P3_reach_of_not_allBlocksSizeKOrKAddOne` proves the converse for all $n \ge 2k + 3$ and for $(k, n) = (1, 4)$, and `Papers.arxiv_1203_2543.exists_mono_P3_or_C4_of_eq_three_mul_add_two` proves the $n = 3k + 2$ strengthening. Every downstream theorem in the paper — including Theorems 12 and 13 ($n \ge 3k + 2$), the Section 6 $n \ge 2k^2$ corollary, and the Section 6 star-chromatic theorem (even at $n = 2k + 2$, since $2k + 2 = 0 \cdot k + 2 \cdot (k + 1)$ gives a valid decomposition with $a + b = 2$) — holds without modification.

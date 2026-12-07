# On Maximum Matchings in Almost Regular Graphs (`arXiv:1202.0681v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Petros A. Petrosyan, *"On maximum matchings in almost regular graphs"*
(`arXiv:1202.0681v2`).

## Formalization Notes

Paper: Petros A. Petrosyan, *"On maximum matchings in almost regular graphs"*, `arXiv:1202.0681v2`
(`https://arxiv.org/abs/1202.0681`, licensed under CC BY 3.0; see `Papers/arxiv_1202_0681/README.md`
for full source attribution).

---

### 1. Cited Background Theorem 1 (`\label{mytheorem1}`, `Newnote.tex`, lines 98–102 and 133–137)

#### Source statement (`arXiv:1202.0681v2`)

In the Abstract (`Newnote.tex`, lines 98–102) and Section 1, Theorem 1 (`\label{mytheorem1}`,
`Newnote.tex`, lines 133–137), citing V. V. Mkrtchyan, S. S. Petrosyan, and G. N. Vardanyan, *"On
disjoint matchings in cubic graphs"*, *Discrete Math.* 310 (2010), 1588–1613 (`\cite{b1}`), the
paper states:

> **Theorem 1.** Every graph $G$ with $2 \leq \delta(G) \leq \Delta(G) \leq 3$ contains a maximum
> matching whose unsaturated vertices do not have a common neighbor.

It then states Corollary 2 (`\label{mycorollary1}`, `Newnote.tex`, lines 139–142):

> **Corollary 2.** Every cubic graph $G$ contains a maximum matching whose unsaturated vertices do
> not have a common neighbor.

Under the standing conventions of `arXiv:1202.0681v2` (`Newnote.tex`, lines 118–119), graphs are
finite, undirected, loopless multigraphs. None of the paper's main counterexample constructions in
Section 2 (Theorems 4–6, and `\label{mytheorem4}`)
invoke Theorem 1 in their proofs.

#### Discrepancy at $(\delta(G), \Delta(G)) = (2, 3)$

When $\delta(G) = 2$ and $\Delta(G) = 3$, the literal degree-interval hypothesis
$2 \leq \delta(G) \leq \Delta(G) \leq 3$ does not imply the existence of a maximum matching whose
unsaturated vertices have no common neighbor, even when $G$ is restricted to be a finite, simple,
connected $(3, 2)$-biregular bipartite graph:

* Let $Q$ (`Papers.arxiv_1202_0681.cubicNonPerfectGraph`) be the $10$-vertex, $15$-edge
  $3$-regular loopless multigraph consisting of a central vertex $x_0$ joined by three bridges
  $e_0, e_1, e_2$ to three disjoint $3$-vertex blocks $B_0, B_1, B_2$ (each block having vertices
  $v_{i,0}, v_{i,1}, v_{i,2}$ with single edges $v_{i,0} v_{i,1}$, $v_{i,0} v_{i,2}$ and two
  parallel edges between $v_{i,1}$ and $v_{i,2}$). By Sylvester's/Petersen's bridge construction,
  $Q$ has no perfect matching (`Papers.arxiv_1202_0681.not_isPerfectMatching_cubicNonPerfectGraph`),
  yet $Q$ itself satisfies Corollary 2
  (`Papers.arxiv_1202_0681.almostRegularMatchingProperty_cubicNonPerfectGraph`).
* Let $S(Q)$ (`Papers.arxiv_1202_0681.subcubicCounterexampleGraph`) be the $25$-vertex incidence
  subdivision of $Q$, with left part $V(Q)$ ($10$ vertices of degree $3$) and right part $E(Q)$
  ($15$ vertices of degree $2$), so $S(Q)$ has $30$ edges and is a finite, simple, connected
  $(3, 2)$-biregular bipartite graph with $\delta(S(Q)) = 2$ and $\Delta(S(Q)) = 3$.
* Every matching of $S(Q)$ has at most $|V(Q)| = 10$ edges, and saturating all $10$ left vertices
  requires matching $x_0$ to one of the three bridge-subdivision vertices $e_{i_0}$ while matching
  the remaining $9$ left vertices in $B_0 \cup B_1 \cup B_2$ to distinct right vertices. Thus every
  maximum matching $M$ of $S(Q)$ has size $10$ and saturates every left vertex, leaving $5$
  unsaturated right vertices.
* For the two branches $i \neq i_0$, either both bridge-subdivision vertices $e_i$ are
  $M$-unsaturated (in which case they share the common neighbor $x_0$), or some $e_i$
  ($i \neq i_0$) is matched to $v_{i,0}$. In the latter case, among the $4$ right vertices inside
  branch $B_i$, at most $2$ can be matched (only to $v_{i,1}$ and $v_{i,2}$), leaving at least $2$
  distinct $M$-unsaturated right vertices in $B_i$; every two right vertices in $B_i$ share an
  endpoint in $\{v_{i,0}, v_{i,1}, v_{i,2}\}$. Hence every maximum matching of $S(Q)$ leaves two
  distinct unsaturated vertices with a common neighbor.

In particular, Conjecture 3 already fails at $\Delta(G) = 3$,
$\delta(G) = 2$ ($\Delta(G) - \delta(G) = 1$), extending the almost-regular refutation range
$\Delta(G) \geq 4$ of Section 2 down to $\Delta(G) \geq 3$.

#### Formalized counterexample and sharp positive statements

* **Counterexample (`Papers/arxiv_1202_0681/ConjectureRefutations.lean`)**:
  * `Papers.arxiv_1202_0681.subcubicCounterexampleGraph`: the $25$-vertex simple connected
    $(3, 2)$-biregular bipartite graph $S(Q)$, with verified properties
    `subcubicCounterexampleGraph_simple`, `subcubicCounterexampleGraph_connected`,
    `isBiregularBipartite_subcubicCounterexampleGraph`, `minDegree_subcubicCounterexampleGraph`
    ($\delta = 2$), and `maxDegree_subcubicCounterexampleGraph` ($\Delta = 3$).
  * `Papers.arxiv_1202_0681.not_almostRegularMatchingProperty_subcubicCounterexampleGraph` and
    `Papers.arxiv_1202_0681.exists_subcubic_bipartite_not_almostRegularMatchingProperty`: disproof
    of `AlmostRegularMatchingProperty` on $S(Q)$.
  * `Papers.arxiv_1202_0681.exists_almost_regular_counterexample_of_ge_three`: unified
    counterexample for all $\Delta \geq 3$ with $\Delta(G) = \Delta$ and $\delta(G) = \Delta - 1$.
* **Positive low-degree theorems (`Papers/arxiv_1202_0681/CubicPositive.lean`)**:
  * `Papers.arxiv_1202_0681.almostRegularMatchingProperty_of_isRegularOfDegree_three`: Corollary 2 holds unconditionally for all finite loopless $3$-regular multigraphs.
  * `Papers.arxiv_1202_0681.almostRegularMatchingProperty_of_minDegree_ge_three_maxDegree_le_three`:
    the upper pure-degree endpoint $3 \leq \delta(G)$ and $\Delta(G) \leq 3$ holds unconditionally
    for all finite loopless multigraphs.
  * `Papers.arxiv_1202_0681.almostRegularMatchingProperty_of_maxDegree_le_two` and
    `Papers.arxiv_1202_0681.almostRegularMatchingProperty_of_isRegularOfDegree_two`: the lower
    pure-degree endpoint $\Delta(G) \leq 2$ (including all finite loopless $2$-regular multigraphs)
    holds unconditionally.

## Source & Attribution

* **Title**: *On maximum matchings in almost regular graphs*
* **Author**: Petros A. Petrosyan (Institute for Informatics and Automation Problems, National
  Academy of Sciences of Armenia; Department of Informatics and Applied Mathematics, Yerevan State
  University)
* **Source**: https://arxiv.org/abs/1202.0681 (`arXiv:1202.0681v2`, submitted 3 February 2012;
  compiled LaTeX source `Newnote.tex`)
* **Copyright**: Copyright © 2012 Petros A. Petrosyan, retained under the Creative Commons
  Attribution 3.0 Unported License.
* **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`,
  https://creativecommons.org/licenses/by/3.0/; full legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode).
* **Disclaimer of Warranties**: The original paper is provided under CC BY 3.0 without
  representations or warranties of any kind, as set forth in Sections 5 and 6 of
  https://creativecommons.org/licenses/by/3.0/legalcode.
* **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1202_0681.lean` and
  `Papers/arxiv_1202_0681/*.lean`) and companion documentation (`Papers/arxiv_1202_0681/README.md`
) are an AI-generated formalization adapted from the source
  preprint `arXiv:1202.0681v2`, translating and formalizing its mathematical definitions, graph
  constructions, theorems, and proofs in Lean 4 (including an explicit `8`-regular multigraph for
  the unbundled `fig.eps` figure and a formal counterexample and endpoint analysis for cited
  background Theorem 1). No endorsement by or affiliation with the original author is implied.

## Mathematical Scope and Summary

All definitions, constructions, lemmas, and theorems are formalized in
`namespace Papers.arxiv_1202_0681` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or conjecture
hypotheses.

Following the paper's standing convention (`Newnote.tex`, lines 118–119), graphs are modeled as
finite, undirected, loopless multigraphs on Mathlib's `Graph α β` carrier (`[G.Loopless]`,
`[Finite V(G)]`, `[Finite E(G)]`), allowing parallel edges with distinct edge identities while
specializing seamlessly to simple graphs via `Graph.ofSimpleGraph`.

Two source-specific points in `arXiv:1202.0681v2` are addressed explicitly:

1. **Missing figure file `fig.eps` (`\label{8-regular graph}`, `Newnote.tex`, line 301)**: The
   PostScript file `fig.eps` for the `8`-regular counterexample in Section 2 was not included in
   the `arXiv:1202.0681v2` source archive. `EvenRegularCounterexample.lean` constructs an explicit
   `28`-vertex `8`-regular loopless multigraph (`eightRegularGraph`, with `4` hub vertices and `8`
   multi-edge triangles) and proves via the `Fin 3` subindex-pigeonhole method indicated in
   `Newnote.tex` (lines 294–297) that every maximum matching leaves `4` unsaturated vertices, two
   of which share a hub neighbor.
2. **Statement discrepancy in cited background Theorem 1 (`\label{mytheorem1}`, `Newnote.tex`,
   lines 98–102 and 133–137; see `## Formalization Notes`)**: While Corollary 2 holds
   unconditionally for all finite loopless `3`-regular multigraphs
   (`almostRegularMatchingProperty_of_isRegularOfDegree_three`) and every finite loopless
   multigraph with `maxDegree G ≤ 2` also satisfies the matching property
   (`almostRegularMatchingProperty_of_maxDegree_le_two`), the mixed regime
   `minDegree G = 2, maxDegree G = 3` admits counterexamples even among finite, simple, connected
   `(3, 2)`-biregular bipartite graphs (`subcubicCounterexampleGraph` on `25` vertices in
   `ConjectureRefutations.lean`). Consequently, Conjecture 3 fails for
   all `Δ(G) - δ(G) = 1` with `Δ(G) ≥ 3` (`exists_almost_regular_counterexample_of_ge_three`), as
   well as for `Δ(G) ≥ 4` (`exists_almost_regular_counterexample_of_ge_four`) and for all
   `d`-regular multigraphs with `d ≥ 7` (`exists_regular_counterexample_of_ge_seven`).

## Module Structure and Source Correspondence

*Note on LaTeX numbering*: In `Newnote.tex` (lines 30–38), `corollary` and `conjecture` share the
`theorem` counter, so the compiled environments are numbered Theorem 1,
Corollary 2, Conjecture 3, Theorem 4, Theorem 5, and Theorem 6.

| Source location (`Newnote.tex`, `arXiv:1202.0681v2`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1: extremal degrees, maximum matchings, `(a, b)`-biregular bipartite graphs, and shared matching/pigeonhole lemmas (lines 118–128, 202–208, 255–276) | `Papers/arxiv_1202_0681/Defs.lean` | `maxDegree`, `minDegree`, `IsMaximumMatching`, `unsaturatedVerts`, `HasCommonNeighbor`, `UnsaturatedCommonNeighborFree`, `AllUnsaturatedShareCommonNeighbor`, `AlmostRegularMatchingProperty`, `IsBiregularWith`, `IsBiregularBipartite`, `IsHubTriangleGraph` |
| Theorem 1 (`\label{mytheorem1}`, lines 133–137) and Corollary 2 (`\label{mycorollary1}`, lines 139–142): positive low-degree and cubic matching theorems | `Papers/arxiv_1202_0681/CubicPositive.lean` | `almostRegularMatchingProperty_of_maxDegree_le_two`, `almostRegularMatchingProperty_of_isRegularOfDegree_two`, `almostRegularMatchingProperty_of_isRegularOfDegree_three`, `almostRegularMatchingProperty_of_minDegree_ge_three_maxDegree_le_three` |
| Theorem 4 (`\label{mytheorem2}`, lines 181–224) and Picouleau's `(5, 4)`-biregular graph (`\cite{b2}`, lines 105–107, 152–154, 289–291) | `Papers/arxiv_1202_0681/BipartiteCounterexample.lean` | `bipartiteGraph`, `isBiregularBipartite_bipartiteGraph`, `allUnsaturatedShareCommonNeighbor_bipartiteGraph`, `exists_biregular_allUnsaturatedShareCommonNeighbor`, `picouleauGraph`, `exists_biregular_five_four_allUnsaturatedShareCommonNeighbor` |
| Theorem 5(1)–(2) (`\label{mytheorem3}`, lines 226–287): `(2r + 1)`-regular multigraph `G_{2r+1}` and `(2r + 1, 2r)`-almost-regular multigraph `H_{2r+1, 2r}` for `r ≥ 3` | `Papers/arxiv_1202_0681/OddAndAlmostRegular.lean` | `oddRegularGraph`, `isRegularOfDegree_oddRegularGraph`, `not_almostRegularMatchingProperty_oddRegularGraph`, `exists_odd_regular_not_almostRegularMatchingProperty`, `oddAlmostRegularGraph`, `maxDegree_oddAlmostRegularGraph`, `minDegree_oddAlmostRegularGraph`, `exists_odd_almost_regular_not_almostRegularMatchingProperty`, `exists_odd_regular_and_almost_regular_counterexamples` |
| Figure 1 (`\label{8-regular graph}`, lines 294–305) and Theorem 6 (`\label{mytheorem4}`, lines 307–360): `8`-regular multigraph and `(2r)`-regular multigraph `F_{2r}` for `r ≥ 5` | `Papers/arxiv_1202_0681/EvenRegularCounterexample.lean` | `eightRegularGraph`, `isRegularOfDegree_eightRegularGraph`, `exists_eight_regular_not_almostRegularMatchingProperty`, `evenRegularGraph`, `isRegularOfDegree_evenRegularGraph`, `allUnsaturatedShareCommonNeighbor_evenRegularGraph`, `exists_even_regular_allUnsaturatedShareCommonNeighbor` |
| Conjecture 3 (`\label{vahanconjecture}`, lines 146–149), `(δ, Δ) = (2, 3)` counterexample, cubic witness, and unified refutations (lines 108–109, 289–293, 362–364) | `Papers/arxiv_1202_0681/ConjectureRefutations.lean` | `cubicNonPerfectGraph`, `almostRegularMatchingProperty_cubicNonPerfectGraph`, `subcubicCounterexampleGraph`, `exists_subcubic_bipartite_not_almostRegularMatchingProperty`, `MkrtchyanPetrosyanVardanyanConjecture`, `not_mkrtchyanPetrosyanVardanyanConjecture`, `exists_almost_regular_counterexample_of_ge_four`, `exists_almost_regular_counterexample_of_ge_three`, `exists_regular_counterexample_of_ge_seven` |

# Further Analysis on the Total Number of Subtrees of Trees (`arXiv:1204.6152v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record five statement discrepancies identified during the Lean 4 formalization of Shuchao Li and Shujing Wang, *Further analysis on the total number of subtrees of trees* (`MS.tex`, `arXiv:1204.6152v1`). Each item below is accompanied by a compiling Lean 4 counterexample on genuine `SimpleGraph` trees in [`Errata.lean`](Papers/arxiv_1204_6152/Errata.lean) and a sharp amended theorem proved under standard Lean axioms.

---

### 1. Theorem 1.2 (`MS.tex`, Section 1, line 186; Section 4, lines 584 & 607): Product vs. Sum of Binomial Coefficients

- **Source statement**: For $n \ge 2$ and $1 \le d \le n - 1$, Theorem 1.2 states that the extremal tree $\hat{T}_{n, i}^d$ ($i = \lfloor d/2 \rfloor + 1$ or $\lceil d/2 \rceil + 1$) has
  $$2^{n-d-1}\left(\left\lfloor\frac{d}{2}\right\rfloor + 1\right)\left(\left\lceil\frac{d}{2}\right\rceil + 1\right) + \binom{\lfloor d/2 \rfloor + 1}{2}\binom{\lceil d/2 \rceil + 1}{2} + n - d - 1$$
  subtrees, multiplying the two binomial terms instead of adding them. In Section 4 (line 607), $F(\hat{T}_{n,i}^d - x)$ for the forest $(n - d - 1)P_1 \cup P_{\lfloor d/2 \rfloor} \cup P_{\lceil d/2 \rceil}$ is likewise written as a product of the two path subtree counts rather than their sum.
- **Note**: For disjoint components $G_1 \sqcup G_2$, $F(G_1 \sqcup G_2) = F(G_1) + F(G_2)$, so the two binomial terms should be added rather than multiplied.
- **Counterexample (`Errata.lean`, `erratum_thm1_2_product_vs_sum`)**: Take $n = 4$ and $d = 3$. The tree $T = \hat{T}_{4,2}^3 \cong P_4$ (`pathStarTree 3 0 ⟨1, _⟩`) has $4$ vertices and diameter $3$, and its total number of subtrees is $\binom{5}{2} = 10$, whereas the printed formula evaluates to
  $$2^0 \cdot 2 \cdot 3 + \binom{2}{2}\binom{3}{2} + 0 = 6 + 1 \cdot 3 + 0 = 9 \ne 10.$$
- **Amended formalization ([`DiameterMax.lean`](Papers/arxiv_1204_6152/DiameterMax.lean))**: `subtreeCount_pathStarTree` and `subtreeCount_pathStarTree_mid` establish the exact count
  $$F(\hat{T}_{n,i}^d) = 2^{n-d-1}\left(\left\lfloor\frac{d}{2}\right\rfloor + 1\right)\left(\left\lceil\frac{d}{2}\right\rceil + 1\right) + \binom{\lfloor d/2 \rfloor + 1}{2} + \binom{\lceil d/2 \rceil + 1}{2} + n - d - 1,$$
  and `IsTree.subtreeCount_le_pathStarTree_mid` / `IsTree.subtreeCount_eq_pathStarTree_mid_iff` prove the sharp upper bound and uniqueness characterization on $\mathscr{T}_{n,d}$.

---

### 2. Theorem 1.3(iii) (`MS.tex`, Section 1, line 223): Spine Length and Binomial Term in $F(P_{2p-1}(a, b))$

- **Source statement**: For $1 \le p \le q$ with $p + q = n$, Theorem 1.3(iii) states that the extremal tree $P_{2p-1}\!\left(\lfloor\frac{n-2p+1}{2}\rfloor, \lceil\frac{n-2p+1}{2}\rceil\right)$ has
  $$(2p - 1)\left(2^{\lfloor\frac{n-2p+1}{2}\rfloor} + 2^{\lceil\frac{n-2p+1}{2}\rceil}\right) + \binom{n - 2p + 1}{2} + 2^{n - 2p + 1} + n - 2p + 1$$
  subtrees.
- **Note**: Substituting $m = 2p - 1$ and $k = n - 2p + 1$ into Claim 2 of Section 3 (`MS.tex`, line 538), $F(P_m(a, b)) = (2^a + 2^b)(m - 1) + 2^k + k + \binom{m - 1}{2}$, yields $m - 1 = 2p - 2$ rather than $2p - 1$ in the first factor and $\binom{2p - 2}{2}$ rather than $\binom{n - 2p + 1}{2}$ in the binomial term.
- **Counterexample (`Errata.lean`, `erratum_thm1_3_iii_binomial`)**: Take $p = q = 3$ and $n = 6$. Then $n - 2p + 1 = 1$, $a = \lfloor 1/2 \rfloor = 0$, $b = \lceil 1/2 \rceil = 1$, and $P_5(0, 1) \cong P_6$ (`dumbbellTree 5 0 1`) is a $6$-vertex tree with $(3, 3)$-bipartition and $\binom{7}{2} = 21$ subtrees. The printed formula evaluates to
  $$5 \cdot (2^0 + 2^1) + \binom{1}{2} + 2^1 + 1 = 15 + 0 + 2 + 1 = 18 \ne 21$$
  (and evaluates to $13 \ne 21$ if both exponents are set to $0$).
- **Amended formalization ([`BipartiteMin.lean`](Papers/arxiv_1204_6152/BipartiteMin.lean))**: `subtreeCount_bipartiteMinDumbbell` proves the exact formula
  $$(2p - 2)\left(2^{\lfloor\frac{n-2p+1}{2}\rfloor} + 2^{\lceil\frac{n-2p+1}{2}\rceil}\right) + \binom{2p - 2}{2} + 2^{n - 2p + 1} + n - 2p + 1$$
  for all $1 \le p$ and $2p - 1 \le n$, and `IsTree.subtreeCount_bipartiteMinDumbbell_le` / `IsTree.subtreeCount_eq_bipartiteMinDumbbell_iff` establish the extremal characterization on $\mathscr{P}_n^{p,q}$.

---

### 3. Theorem 1.4 (`MS.tex`, Section 1, lines 228–251; Section 6, lines 922–930): Division by Zero at $q = 2$

- **Source statement**: Theorem 1.4 defines complete $q$-ary trees for positive integers $n, q$ with $q \ge 2$ (`MS.tex`, line 228) and gives the closed-form subtree count of $\hat{T}_n^q$ (`MS.tex`, lines 248 & 930) as
  $$\frac{2^{q-2}(2^{q-1}-1)^2(2^{(n-1)(q-2)}-1)}{(2^{q-2}-1)^2} - \frac{n-1}{2^{q-2}-1} + 2^q + nq - 3n + 3.$$
- **Note**: At $q = 2$, the geometric-series ratio is $2^{q-2} = 1$, so the denominators $(2^{q-2}-1)^2$ and $2^{q-2}-1$ vanish. When $q = 2$, every non-leaf vertex has degree $2$, so $\mathscr{A}_n^2 = \{\hat{T}_n^2\} = \{P_{n+2}\}$ and $F(\hat{T}_n^2) = \binom{n+3}{2}$.
- **Counterexample (`Errata.lean`, `erratum_thm1_4_q_eq_two`)**: At $n = 1, q = 2$, `qAryCaterpillar 1 2` is a complete $2$-ary tree with $1$ non-leaf vertex and $6$ subtrees while $2^{2-2} - 1 = 0$; at $n = 2, q = 2$, `qAryCaterpillar 2 2` has $\binom{5}{2} = 10$ subtrees while the truncated natural-number expression evaluates to $5 \ne 10$.
- **Amended formalization ([`QAryCount.lean`](Papers/arxiv_1204_6152/QAryCount.lean), [`QAryTrees.lean`](Papers/arxiv_1204_6152/QAryTrees.lean))**:
  - `subtreeCount_qAryCaterpillar_cleared` proves the denominator-cleared identity valid for all $n \ge 1$ and $q \ge 2$.
  - `subtreeCount_qAryCaterpillar_two` proves $F(\hat{T}_n^2) = \binom{n+3}{2}$ for all $n \ge 0$.
  - `dvd_qAryCaterpillar_num` and `subtreeCount_qAryCaterpillar` prove the closed-form expression for all $n \ge 1$ and $q \ge 3$.
  - `IsCompleteQAryTree.subtreeCount_qAryCaterpillar_le_and_eq_iff` proves extremal minimality and uniqueness for all $n \ge 1$ and $q \ge 2$.

---

### 4. Lemma 2.10 (`MS.tex`, Section 2, lines 401–406): Non-Leaf Endpoints of the Path $P_r$

- **Source statement**: Lemma 2.10 states that given a tree $T$ containing a path $P_r = v_1 v_2 \ldots v_r$, there exists a vertex $v_i \in V_{P_r} \setminus \{v_1, v_r\}$ such that
  $$f_T(v_1) < \cdots < f_T(v_{i-1}) < f_T(v_i) \ge f_T(v_{i+1}) > \cdots > f_T(v_r).$$
- **Note**: In the proof (`MS.tex`, line 425), Lemma 2.7 is invoked to deduce that the maximum index $i$ cannot be $1$ or $r$. That step requires $v_1$ and $v_r$ to be leaves of $T$ (as well as $r \ge 3$ so that $V_{P_r} \setminus \{v_1, v_r\}$ is nonempty). Without requiring $v_1$ and $v_r$ to be leaves, $f_T$ can be strictly monotonic along the entire path. (In every application of Lemma 2.10 in Sections 3 and 5, $P_r$ is a longest path of $T$, so its endpoints $v_1$ and $v_r$ are indeed leaves.)
- **Counterexample (`Errata.lean`, `erratum_lem2_10_nonleaf_endpoints`)**: Let $T = \hat{T}_{9,3}^4$ (`pathStarTree 4 4 ⟨2, _⟩`), formed by attaching $4$ pendant leaves to the middle vertex $v_2$ of $P_5 = v_0 v_1 v_2 v_3 v_4$. Along the path $P_3 = v_0 v_1 v_2$ (where $v_2$ is not a leaf of $T$),
  $$f_T(v_0) = 50 < 98 = f_T(v_1) < 144 = f_T(v_2),$$
  so no interior vertex $v_i \in \{v_1\}$ satisfies $f_T(v_i) \ge f_T(v_{i+1})$.
- **Amended formalization ([`PathBranching.lean`](Papers/arxiv_1204_6152/PathBranching.lean))**: `IsTree.exists_unimodal_index_of_isPath` proves the unimodality statement under the explicit hypotheses that $p$ is a path of length at least $2$ (`r ≥ 3`) whose endpoints $x, y$ are leaves of $T$.

---

### 5. Theorem 1.3(ii) (`MS.tex`, Section 1, lines 198–200 & 218–221): Empty Complement Class $\mathscr{P}_4^{2,2} \setminus \{D(2,2)\}$ at $(p, q) = (2, 2)$

- **Source statement**: For $q \ge p = 2$, Section 1 (`MS.tex`, lines 198–200) defines $B(2, q)$ as the tree obtained from $P_4$ by attaching $q - 2$ pendant edges to an end vertex of $P_4$, and Theorem 1.3(ii) (`MS.tex`, lines 218–221) states that for $q \ge p \ge 2$, precisely the graph $B(p, q)$ maximizes the total number of subtrees among $\mathscr{P}_n^{p,q} \setminus \{D(p, q)\}$.
- **Note**: At the boundary $p = q = 2$ ($n = 4$), $B(2, 2)$ attaches $0$ pendant edges to $P_4$, so $B(2, 2) \cong P_4 \cong D(2, 2)$. Moreover, every $4$-vertex tree with a $(2, 2)$-bipartition is isomorphic to $D(2, 2)$, so the class $\mathscr{P}_4^{2,2} \setminus \{D(2, 2)\}$ is empty and $B(2, 2) \notin \mathscr{P}_4^{2,2} \setminus \{D(2, 2)\}$.
- **Counterexample (`Errata.lean`, `erratum_thm1_3_ii_p_eq_q_eq_two`)**: Proves that `secondDoubleStarTree 2 2` is a $4$-vertex tree with a $(2, 2)$-bipartition satisfying `Nonempty (secondDoubleStarTree 2 2 ≃g pathGraph 4)` and `Nonempty (secondDoubleStarTree 2 2 ≃g doubleStarTree 2 2)`, and that every $4$-vertex tree `T` with `HasBipartitionSize T 2 2` satisfies `Nonempty (T ≃g doubleStarTree 2 2)`.
- **Amended formalization ([`TreeFamilies.lean`](Papers/arxiv_1204_6152/TreeFamilies.lean), [`BipartiteMax.lean`](Papers/arxiv_1204_6152/BipartiteMax.lean))**:
  - `hasBipartitionSize_secondDoubleStarTree` and `subtreeCount_secondDoubleStarTree` hold for all $p \ge 2$ and $q \ge 2$ (evaluating to $2^{4-2} + 4 + 2 = 10 = F(P_4)$ at $p = q = 2$).
  - `not_nonempty_iso_secondDoubleStarTree_doubleStarTree` proves $B(p, q) \not\cong D(p, q)$ (confirming $B(p, q) \in \mathscr{P}_{p+q}^{p,q} \setminus \{D(p, q)\}$) for all $p \ge 2$ and $q \ge 3$.
  - `IsTree.subtreeCount_le_secondDoubleStarTree` and `IsTree.subtreeCount_eq_secondDoubleStarTree_iff` establish the sharp second-extremal upper bound and uniqueness characterization for all $2 \le p \le q$ with $3 \le q$.

## Source & Attribution

- **Title**: *Further analysis on the total number of subtrees of trees*
- **Author(s)**: Shuchao Li, Shujing Wang
- **Copyright**: Copyright © 2012 Shuchao Li, Shujing Wang (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1204.6152 (`arXiv:1204.6152v1`); arXiv math.CO (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This formalization covers all definitions, Section 2 structural lemmas (Lemmas 2.1–2.10 and Corollary 2.4), Section 3–6 main extremal theorems and claims (Theorems 1.1–1.4, Corollary 5.1, and Corollary 6.1), and exact subtree enumeration formulas of Shuchao Li and Shujing Wang, *Further analysis on the total number of subtrees of trees* (`MS.tex`, `arXiv:1204.6152v1`).

- **Axioms**: Every theorem, lemma, and counterexample in `Papers.arxiv_1204_6152` is proved with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), including an unconditional proof of Theorem 1.2 (diameter maximizer, cited from Yan and Ye in the paper).
- **Carriers**: All graph-theoretic notions are formalized directly on `Mathlib`'s `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.Iso`, `SimpleGraph.Walk`, `SimpleGraph.diam`, `SimpleGraph.leafFinset`, `SimpleGraph.IsLeaf`, `SimpleGraph.IsBipartiteWith`, `pathGraph`, and `starGraph`, together with `PaperLib`'s `SimpleGraph.spiderGraph` and `SimpleGraph.doubleStar`.
- **Formalization notes**: Five closed-form or boundary discrepancies in `MS.tex` (`arXiv:1204.6152v1`) are illustrated by explicit compiling Lean counterexamples in [`Errata.lean`](Papers/arxiv_1204_6152/Errata.lean) (see `## Formalization Notes`) and proved in sharp amended form in the main modules.

---

## Module Map

All declarations are encapsulated in `namespace Papers.arxiv_1204_6152`:

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| [`SubtreeCount.lean`](Papers/arxiv_1204_6152/SubtreeCount.lean) | Section 2 (`f_T(u)`, `f_T(u * v)`, `f_T(u / v)`, `F(T)`) | `IsSubtreeSet`, `subtreeSets`, `subtreeCount`, `subtreeCountAt`, `subtreeCountContaining`, `subtreeCountAvoiding`, `subtreeCount_eq_at_add_delete`, `subtreeCount_eq_two_vert_decomp` |
| [`BranchDecomp.lean`](Papers/arxiv_1204_6152/BranchDecomp.lean) | Section 2 branch decompositions & basic formulas | `branchSet`, `IsTree.subtreeCountAt_eq_prod_branches`, `IsTree.subtreeCount_deleteVertex_eq_sum_branches`, `subtreeCountAt_pathGraph`, `subtreeCount_pathGraph`, `subtreeCount_starGraph` |
| [`WedgeSum.lean`](Papers/arxiv_1204_6152/WedgeSum.lean) | Section 2 vertex identification (`T_1 · T_2`) | `wedgeGraph`, `isTree_wedgeGraph`, `subtreeCountAt_wedgeGraph_root`, `subtreeCount_wedgeGraph`, `subtreeCountAt_wedgeGraph_inl`, `isoWedgeGraphOfSplit` |
| [`TreeFamilies.lean`](Papers/arxiv_1204_6152/TreeFamilies.lean) | Section 1, 5 & 6 tree classes and extremal graphs | `HasBipartitionSize`, `IsCompleteQAryTree`, `IsNLeafBinaryTree`, `balancedSpider` (`T_n^k`), `dumbbellTree` (`P_m(a, b)`), `pathStarTree` (`\hat{T}_{n,k}^d`), `doubleStarTree` (`D(p, q)`), `threeInternalTree` (`T(x, y, z)`), `secondDoubleStarTree` (`B(p, q)`), `qAryCaterpillar` (`\hat{T}_n^q`) |
| [`PathBranching.lean`](Papers/arxiv_1204_6152/PathBranching.lean) | Section 2, Lemma 2.2 & Lemma 2.10 | `pathBranchSet`, `IsTree.subtreeCountAt_eq_sum_prod_pathBranchSet`, `IsTree.subtreeCountAt_le_of_pathBranchSet`, `IsTree.subtreeCountAt_eq_of_pathBranchSet_iff`, `IsTree.two_mul_subtreeCountAt_gt_add`, `IsTree.exists_unimodal_index_of_isPath` |
| [`Switching.lean`](Papers/arxiv_1204_6152/Switching.lean) | Section 2, Lemma 2.3, Corollary 2.4, and Lemmas 2.5–2.9 | `doubleWedge`, `subtreeCount_doubleWedge_lt`, `subtreeCount_wedgeGraph_lt_of_subtreeCountAt_lt`, `attachToPath`, `subtreeCount_attachToPath_strictMono`, `IsTree.subtreeCountAt_le_of_isLeaf`, `IsTree.subtreeCountAt_addPendant_lt_of_mem_path`, `rerouteEdges`, `IsTree.subtreeCount_lt_rerouteEdges_or` |
| [`PathMinimality.lean`](Papers/arxiv_1204_6152/PathMinimality.lean) | Section 2, Lemma 2.1 & boundary classifications | `IsTree.choose_le_subtreeCount`, `IsTree.subtreeCount_eq_choose_iff_iso_pathGraph`, `IsTree.nonempty_iso_pathGraph_of_card_leafFinset_eq_two`, `IsTree.exists_iso_starGraph_of_card_leafFinset_eq_pred` |
| [`SpiderAndDumbbell.lean`](Papers/arxiv_1204_6152/SpiderAndDumbbell.lean) | Section 1 & Section 3, Theorem 1.1(i) | `subtreeCount_spiderGraph`, `subtreeCount_balancedSpider`, `IsTree.subtreeCount_le_balancedSpider`, `IsTree.subtreeCount_eq_balancedSpider_iff` |
| [`DumbbellExtremal.lean`](Papers/arxiv_1204_6152/DumbbellExtremal.lean) | Section 1 & Section 3, Theorem 1.1(ii) & Section 3 Claims 1–2 | `subtreeCount_dumbbellTree`, `subtreeCount_dumbbellTree_gt_of_two_le_sub`, `subtreeCount_balancedDumbbell`, `IsTree.subtreeCount_dumbbellTree_le`, `IsTree.subtreeCount_eq_dumbbellTree_iff` |
| [`DiameterMax.lean`](Papers/arxiv_1204_6152/DiameterMax.lean) | Section 1 & Section 4, Theorem 1.2 | `subtreeCount_pathStarTree`, `subtreeCount_pathStarTree_mid`, `IsTree.subtreeCount_le_pathStarTree_mid`, `IsTree.subtreeCount_eq_pathStarTree_mid_iff` |
| [`BipartiteMax.lean`](Papers/arxiv_1204_6152/BipartiteMax.lean) | Section 1 & Section 5, Theorem 1.3(i)–(ii), Section 5 Claims 1–2, Remark 1, Corollary 5.1 | `subtreeCount_doubleStarTree`, `subtreeCount_threeInternalTree`, `subtreeCount_secondDoubleStarTree`, `subtreeCount_threeInternalTree_lt_of_two_le`, `IsTree.subtreeCount_le_doubleStarTree`, `IsTree.subtreeCount_eq_doubleStarTree_iff`, `IsTree.subtreeCount_le_secondDoubleStarTree`, `IsTree.subtreeCount_eq_secondDoubleStarTree_iff`, `IsTree.subtreeCount_le_starGraph`, `IsTree.subtreeCount_eq_starGraph_iff` |
| [`BipartiteMin.lean`](Papers/arxiv_1204_6152/BipartiteMin.lean) | Section 1 & Section 5, Theorem 1.3(iii) & Section 5 Claim 3 | `subtreeCount_bipartiteMinDumbbell`, `IsTree.subtreeCount_bipartiteMinDumbbell_le`, `IsTree.subtreeCount_eq_bipartiteMinDumbbell_iff` |
| [`QAryCount.lean`](Papers/arxiv_1204_6152/QAryCount.lean) | Section 1 & Section 6, exact count of `\hat{T}_n^q` | `subtreeCount_qAryCaterpillar_two`, `qAryHalfTail`, `subtreeCount_qAryCaterpillar_cleared`, `dvd_qAryCaterpillar_num`, `subtreeCount_qAryCaterpillar` |
| [`QAryTrees.lean`](Papers/arxiv_1204_6152/QAryTrees.lean) | Section 1 & Section 6, Theorem 1.4, Remark 2 & Corollary 6.1 | `IsCompleteQAryTree.subtreeCount_qAryCaterpillar_le_and_eq_iff`, `IsCompleteQAryTree.subtreeCount_qAryCaterpillar_le`, `IsCompleteQAryTree.subtreeCount_eq_qAryCaterpillar_iff`, `subtreeCount_binaryCaterpillar`, `IsNLeafBinaryTree.subtreeCount_binaryCaterpillar_le`, `IsNLeafBinaryTree.subtreeCount_eq_binaryCaterpillar_iff`, `IsCompleteQAryTree.subtreeCount_binaryCaterpillar_le`, `IsCompleteQAryTree.subtreeCount_eq_binaryCaterpillar_iff` |
| [`Errata.lean`](Papers/arxiv_1204_6152/Errata.lean) | Counterexamples to 5 source discrepancies | `erratum_thm1_2_product_vs_sum`, `erratum_thm1_3_iii_binomial`, `erratum_thm1_4_q_eq_two`, `erratum_lem2_10_nonleaf_endpoints`, `IsTree.nonempty_iso_doubleStarTree_two_two`, `erratum_thm1_3_ii_p_eq_q_eq_two` |

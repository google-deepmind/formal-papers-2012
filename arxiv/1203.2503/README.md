# The Expected Value under the Yule Model of the Squared Path-Difference Distance

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The expected value under the Yule model of the squared path-difference distance* by Gabriel Cardona, Arnau Mir, and Francesc Rosselló (`arXiv:1203.2503v1`).

## Formalization Notes

The notes below record discrepancies found during the Lean 4 formalization of *The expected value under the Yule model of the squared path-difference distance* by Gabriel Cardona, Arnau Mir, and Francesc Rosselló (`arXiv:1203.2503v1`).

### 1. Summation Index Typo in the Definition of $S^{(2)}(T)$

- **Source location**: `main.tex`, Appendix, line 364 (`arXiv:1203.2503v1`).
- **Printed statement**:
  $$S^{(2)}(T) = \sum_{1 \le i < j \le n} \delta_T(i)^2.$$
- **Intended mathematical definition**:
  $$S^{(2)}(T) = \sum_{i = 1}^{n} \delta_T(i)^2.$$
- **Context in the source paper**: Line 364 appears to be a copy-paste typo from the double-sum notation used for $D^{(2)}(T) = \sum_{1 \le i < j \le n} d_T(i, j)^2$ on line 155. Every subsequent step in the paper's Appendix uses the single sum $\sum_{i=1}^n \delta_T(i)^2$: specifically, the expansion $S^{(2)}(T \,\widehat{\ }\, T') = \sum_{i=1}^n \delta_{T\,\widehat{\ }\, T'}(i)^2$ on line 398 in the proof of Lemma `rec`(1), the decomposition of $\sum_{1 \le i \le k,\, k+1 \le j \le n} (\delta_T(i) + \delta_{T'}(j) + 2)^2$ on lines 427–433 in the proof of Lemma `rec`(2), and Proposition `EY:S2` on line 442.
- **Counterexample in Lean** (`Papers/arxiv_1203_2503/MainResults.lean`):
  - `sackinSqMisprint` models the literal printed formula $\sum_{1 \le i < j \le n+1} \delta_T(i)^2$ on `PhylogeneticTree n` ($N = n + 1$ leaves).
  - `sackinSqMisprint_counterexample_one` shows that on the unique two-leaf phylogenetic tree `default : PhylogeneticTree 1` ($N = 2$ leaves, where $\delta_T(1) = \delta_T(2) = 1$), `sackinSqMisprint default = 1` whereas the intended squared Sackin index is `sackinSq default = 2`.
  - `expected_sackinSqMisprint_one_ne` confirms that the Yule expectation of `sackinSqMisprint` on `PhylogeneticTree 1` is `1`, disagreeing with Proposition `EY:S2` (`expectedSackinSq 1 = 2`).
  - `sackinSqMisprint_counterexample_two` gives an additional counterexample on `PhylogeneticTree 2` ($N = 3$ leaves), where `sackinSqMisprint` evaluates to `6` while `sackinSq` evaluates to `9`.
- **Formalized form**: The formalization defines `sackinSq` in `Papers/arxiv_1203_2503/TreeRecursions.lean` using the intended single sum $\sum_{i=1}^{n+1} \delta_T(i)^2$, under which Lemma `rec` (1)–(2), Proposition `EY:S2`, Theorem `EY:D2`, Proposition `prop:EN2`, and Theorem `th:main` all hold unconditionally.

## Source & Attribution

- **Title**: *The expected value under the Yule model of the squared path-difference distance*
- **Author(s)**: Gabriel Cardona, Arnau Mir, Francesc Rosselló
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1203.2503 (`arXiv:1203.2503v1`); arXiv q-bio.PE (2012)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Convention

In the shared phylogenetic-tree library, `PhylogeneticTree n` denotes the finite type of canonical nonplanar fully resolved rooted phylogenetic trees with $N = n + 1$ leaves labelled $1, \dots, n + 1$ and $n$ internal branch vertices. Consequently, the paper's leaf-count parameter $n \ge 2$ corresponds to $N = n + 1$ with `1 ≤ n`.

## Module Map

- `Papers/arxiv_1203_2503.lean` — Root module re-exporting all submodules below.
- `Papers/arxiv_1203_2503/HarmonicIdentities.lean` — Second-order harmonic numbers `harmonicSq`, `ℝ`-cast wrappers `harmonicReal` and `harmonicSqReal`, and all six harmonic summation identities of Lemma `lem:sumharm` (`sum_harmonic_Icc`, `sum_mul_harmonic_Icc`, `sum_harmonic_div_succ_Icc`, `sum_mul_harmonic_mul_harmonic_sub`, `sum_harmonic_sq_sub_harmonicSq`, `sum_mul_harmonic_sq_sub_harmonicSq`) together with their `ℝ`-cast corollaries.
- `Papers/arxiv_1203_2503/TreeRecursions.lean` — Squared Sackin index `sackinSqShape` / `sackinSq` and total squared pairwise path distance `totalLeafDistSqShape` / `totalLeafDistSq`, their root-split recurrences (`rec_sackinSq`, `rec_totalLeafDistSq`, Lemma `rec` (1)–(2)), and closed-form Yule expectations `expectedSackinSq_eq` (Proposition `EY:S2`) and `expectedTotalLeafDistSq_eq` (Theorem `EY:D2`) over `ℚ` and `ℝ`.
- `Papers/arxiv_1203_2503/MainResults.lean` — Rational and real-valued expected squared path-difference distances `expectedPathDiffSqRat` and `expectedPathDiffSq`, expected total pairwise path distance `expectedTotalLeafDist`, Proposition `prop:EN2` (`expectedPathDiffSqRat_eq_sub_sq`, `expectedPathDiffSq_eq_sub_sq_raw`, `expectedPathDiffSq_eq_sub_sq`), Theorem `th:main` (`expectedPathDiffSqRat_eq`, `expectedPathDiffSq_eq`), concrete checks for $N = 1, 2, 3$ leaves (`expectedPathDiffSq_zero`, `expectedPathDiffSq_one`, `expectedPathDiffSq_two`, `expectedPathDiffSqRat_two_direct`), and the counterexample for the misprinted summation index in $S^{(2)}(T)$ (`sackinSqMisprint_counterexample_one`).

### Reusable Library Dependencies

The underlying phylogenetic-tree combinatorics and Yule probability model reside in:

- `PaperLib.Combinatorics.PhylogeneticTree.Shape` (`BinaryTreeShape`, `PhylogeneticTree`)
- `PaperLib.Combinatorics.PhylogeneticTree.PathDistance` (`PhylogeneticTree.leafDepth`, `PhylogeneticTree.leafDist`, `PhylogeneticTree.pathDiffSq`, `PhylogeneticTree.pathDiffDist`)
- `PaperLib.Combinatorics.PhylogeneticTree.YuleModel` (`PhylogeneticTree.yuleProb`, `PhylogeneticTree.sum_yuleProb_eq_one`, `PhylogeneticTree.sum_leafDist_yuleProb_eq`, `PhylogeneticTree.expectedSackinIndex`, `PhylogeneticTree.expectedTotalLeafDist`)

## Main Declarations

- `Papers.arxiv_1203_2503.expectedTotalLeafDist_eq`:
  $$\mathbb{E}_Y[D_N] = 2N(N+1)H_N - 4N^2 \quad (N = n + 1).$$
- `Papers.arxiv_1203_2503.expectedSackinSq_eq` (`Proposition EY:S2`):
  $$\mathbb{E}_Y[S_N^{(2)}] = 4N(H_N^2 - H_N^{(2)}) - 6N(H_N - 1) \quad (N = n + 1).$$
- `Papers.arxiv_1203_2503.expectedTotalLeafDistSq_eq` (`Theorem EY:D2`):
  $$\mathbb{E}_Y[D_N^{(2)}] = 8N(N+1)(H_N^2 - H_N^{(2)}) - 2N(15N+7)H_N + 45N^2 - N \quad (N = n + 1).$$
- `Papers.arxiv_1203_2503.expectedPathDiffSq_eq_sub_sq_raw`, `Papers.arxiv_1203_2503.expectedPathDiffSq_eq_sub_sq` (`Proposition prop:EN2`):
  $$\mathbb{E}_Y[N_N^2] = 2\left(\mathbb{E}_Y[D_N^{(2)}] - \frac{\mathbb{E}_Y[D_N]^2}{\binom{N}{2}}\right) \quad (N = n + 1 \ge 2).$$
- `Papers.arxiv_1203_2503.expectedPathDiffSq_eq` (`Theorem th:main`):
  $$\mathbb{E}_Y[N_N^2] = \frac{2N}{N-1}\Big(2(N^2 + 24N + 7)H_N + 13N^2 - 46N + 1 - 16(N+1)H_N^2 - 8(N^2-1)H_N^{(2)}\Big) \quad (N = n + 1 \ge 2).$$

## Verification & Scope

- Every numbered definition, lemma, proposition, and theorem in `arXiv:1203.2503v1`—including the cited Yule expectations $\mathbb{E}_Y[S_n]$ and $\mathbb{E}_Y[D_n]$, Lemma `lem:sumharm` (1)–(6), Lemma `rec` (1)–(2), Proposition `EY:S2`, Theorem `EY:D2`, Proposition `prop:EN2`, and Theorem `th:main`—is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Direct finite evaluations for $N = 1, 2, 3$ leaves (`expectedPathDiffSq_zero`, `expectedPathDiffSq_one`, `expectedPathDiffSq_two`, and `expectedPathDiffSqRat_two_direct`) are verified in `MainResults.lean`; the external Python brute-force checks for $n = 3, \dots, 7$ referenced in the Conclusions are not invoked.
- One typographical slip in the definition of $S^{(2)}(T)$ in the Appendix of `arXiv:1203.2503v1` is documented with a counterexample in `## Formalization Notes`.

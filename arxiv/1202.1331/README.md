# Integer Subsets with High Volume and Low Perimeter (`arXiv:1202.1331`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 (`v4.36.0`) formalization of Patrick Devlin, *"Integer Subsets with High Volume and Low Perimeter"* (`arXiv:1202.1331`, submitted `2012-02-06`, unversioned source metadata), proving all definitions, lemmas, propositions, theorems, corollaries, and the 177-row exception table from the compiled source `Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer strictly to the compiled TeX text before `\end{document}` in `Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex` (`arXiv:1202.1331`, submitted `2012-02-06`, unversioned source metadata).

---

### 1. Missing Nonemptiness Hypothesis in `Proposition \ref{lowerBoundForQ}` (Lines 166–170)

- **Source statement**: For any finite subset $A \subseteq \{0, 1, \dots\}$, `Proposition \ref{lowerBoundForQ}` states
  $$\sqrt{2\mathrm{vol}(A)} + 1/2 \le \frac{-1 + \sqrt{1 + 8\mathrm{vol}(A)}}{2} + 1 \le \mathrm{per}(A^c).$$
- **Note**: The proof invokes the immediately preceding lemma (lines 156–162), which explicitly assumes $A \neq \emptyset$ so that $A$ has a maximum element $m$ and $m + 1 \in \partial A^c$. When $A = \emptyset$, we have $\mathrm{vol}(\emptyset) = 0$ and $\mathrm{per}(\emptyset^c) = \mathrm{per}(\mathbb{N}) = \mathrm{vol}(\{0\}) = 0$, whereas $(-1 + \sqrt{1 + 8 \cdot 0})/2 + 1 = 1$ and $\sqrt{2 \cdot 0} + 1/2 = 1/2$. The second part of the proposition ($n \ge 1$) is unaffected because $\mathrm{vol}(A) = n \ge 1$ forces $A \neq \emptyset$.
- **Formalization & counterexample**:
  - `Papers.arxiv_1202_1331.lowerBoundForQ_empty_counterexample` (`Basic.lean`) proves that `(∅ : Set ℕ)` is finite with `vol ∅ = 0` and `per ∅ᶜ = 0`, contradicting `(-1 + Real.sqrt (1 + 8 * 0)) / 2 + 1 ≤ 0`.
  - `Papers.arxiv_1202_1331.sqrt_two_mul_vol_add_half_le_per_compl` (`Basic.lean`) formalizes the amended bound with the hypothesis `hne : A.Nonempty`.

---

### 2. Boundary Value $\sigma(0; 0) = 0$ vs. $\sigma(0; 0) = 1$ (Line 262)

- **Source statement**: In the piecewise boundary-condition display for $\sigma(n; k)$ on line 262, the first branch specifies $\sigma(0; 0) = 0$.
- **Note**: By the definition on lines 124 and 242,
  $$\sigma(n; k) = \min_{A \subseteq \{0, \dots, k\}} \{\mathrm{per}(A^c) : \mathrm{vol}(A) = n \text{ and } k \in A\}.$$
  For $n = k = 0$, the unique subset $A \subseteq \{0\}$ with $0 \in A$ and $\mathrm{vol}(A) = 0$ is $A = \{0\}$. Its complement $\{0\}^c = \{1, 2, \dots\}$ has discrete boundary $\partial(\{0\}^c) = \{1\}$, giving $\mathrm{per}(\{0\}^c) = 1 \neq 0$. Note that line 259 remarks on taking care with $\sigma(0; 0)$ and avoids invoking it in the main recurrence (lines 264–266), where $n \ge 2$ and $k < n$ ensure $n - k \ge 1$.
- **Formalization & witness**:
  - `Papers.arxiv_1202_1331.boundedMinComplPerMax_zero_zero` and `Papers.arxiv_1202_1331.boundedMinComplPerMax_zero_zero_ne_zero` (`HelperRecurrences.lean`) prove `boundedMinComplPerMax 0 0 = 1` and `boundedMinComplPerMax 0 0 ≠ 0`.

---

### 3. Typographical Variable Name $t - 3$ for $k - 3$ in $\sigma(n; k)$ Recurrence (Line 266)

- **Source statement**: The displayed recurrence for $\sigma(n; k)$ on line 266 writes
  $$\sigma(n; k) = k + 1 + \min \big\{ k - 1 + q(n - k; t - 3),\ \sigma(n - k; k - 2),\ \sigma(n - k; k - 1) - k \big\}.$$
- **Note**: The variable $t$ is unbound in that equation; comparing with the identical recurrence derived on line 255 confirms $t - 3$ is a typographical slip for $k - 3$. For example, at $n = 5, k = 4$ (satisfying $n \ge 2$ and $2 \le k < n$) and $t = 3 \neq k$, $\sigma(5; 4) = 10$ whereas substituting $t - 3 = 0$ yields $5 + \min\{3 + q(1; 0), \sigma(1; 2), \sigma(1; 3) - 4\} = \infty$.
- **Formalization & counterexample**:
  - `Papers.arxiv_1202_1331.boundedMinComplPerMax_rec` (`HelperRecurrences.lean`) formalizes the recurrence with `(k : ℤ) - 3`, and `Papers.arxiv_1202_1331.boundedMinComplPerMax_rec_literal_t_counterexample` (`HelperRecurrences.lean`) proves the $n = 5, k = 4, t = 3$ refutation of the literal $t - 3$ expression.

---

### 4. Domain of $\log_2 \log_2 n$ at $n = 1$ in `Theorem \ref{theirResult}` / `\eqref{theirBounds}` (Lines 74–79)

- **Source statement**: Citing Miller et al. (2011), `Theorem \ref{theirResult}` states that for all $n \ge 1$,
  $$\sqrt{2}n^{1/2} - 1/2 < P(n) < \sqrt{2}n^{1/2} + (2n^{1/4} + 8)\log_2 \log_2 n + 58.$$
- **Note**: At $n = 1$, $\log_2 1 = 0 \notin (0, \infty)$ lies outside the real domain of the outer base-$2$ logarithm (and under the extended-real convention $\log_2 0 = -\infty$, the upper bound would read $P(1) = 1 < -\infty$, which is false).
- **Formalization & witness**:
  - `Papers.arxiv_1202_1331.theirBounds` and `Papers.arxiv_1202_1331.theirResult` (`UpperBounds.lean`) state the upper bound for `2 ≤ n` (where $0 < \log_2 n$), while `lowerBoundForP` covers all `1 ≤ n` and `Papers.arxiv_1202_1331.theirResult_one` (`UpperBounds.lean`) records `minPer 1 = 1` together with `Real.logb 2 1 = 0` and `¬ 0 < Real.logb 2 1`.

---

### 5. Missing Unchanged-Entry Marker `\uc{}` on $P(0) = 0$ in `Table \ref{table:exceptions}` (Line 681)

- **Source statement**: Row `n = 0` of `Table \ref{table:exceptions}` (line 681) prints `0 & 0 & 0`, without `\uc{...}` around the $P(0)$ entry, whereas the introductory sentence (line 674) states that entries of the form `\uc{123}` mark values that satisfy the recurrence formula in `Theorem \ref{bestResult}`.
- **Note**: At $n = 0$, $f(0) = 0$, $g(0) = 0$, $P(0) = 0$, and $Q(0) = 0$, so $P(0) = 0 = 0 + 0 = f(0) + Q(g(0))$ satisfies the first recurrence equation (while $Q(0) = 0 \neq 1 = 1 + f(0) + P(g(0))$ fails the second).
- **Formalization & witness**:
  - `Papers.arxiv_1202_1331.minPer_zero_rec_eq` (`BestResult.lean`) and `Papers.arxiv_1202_1331.tableRows_zero_p_eq` (`Exceptions.lean`) prove `minPer 0 = triCeil 0 + minComplPer (triDeficit 0) ∧ minComplPer 0 ≠ 1 + triCeil 0 + minPer (triDeficit 0)` and the matching identity on `predP 0` / `predQ 0`.

## Source & Attribution

- **Title**: *Integer Subsets with High Volume and Low Perimeter*
- **Author(s)**: Patrick Devlin
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1202.1331 (`arXiv:1202.1331v1`); arXiv math.CO (2012)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All definitions and declarations are isolated inside `namespace Papers.arxiv_1202_1331` and verified solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

For a subset $A \subseteq \mathbb{N}$, its discrete boundary is $\partial A = \{z \in A : z = 0 \lor z - 1 \notin A \lor z + 1 \notin A\}$, its volume is $\mathrm{vol}(A) = \sum_{z \in A} z \in \mathbb{N}_\infty$, and its perimeter is $\mathrm{per}(A) = \mathrm{vol}(\partial A)$. The extremal functions $P(n) = \min_{\mathrm{vol}(A) = n} \mathrm{per}(A)$ (`minPer`) and $Q(n) = \min_{\mathrm{vol}(A) = n} \mathrm{per}(A^c)$ (`minComplPer`) are related via the triangular ceiling $f(n) = \lfloor \sqrt{2n} + 1/2 \rfloor = [\sqrt{2n}]$ (`triCeil`) and triangular deficit $g(n) = f(n)(f(n)+1)/2 - n$ (`triDeficit`).

The main theorem (`Theorem \ref{bestResult}`, formalized as `bestResult`, `bestResult_gt_149894`, `bestResult_iff`, and `table_exceptions_exact`) proves that for every $n \in \mathbb{N}$ outside the 177 tabulated exceptions `exceptionSet` (and in particular for all $n > 149{,}894$),
$$P(n) = f(n) + Q(g(n)) \qquad \text{and} \qquad Q(n) = 1 + f(n) + P(g(n)),$$
and establishes the global bound $-1 \le Q(n) - P(n) \le 2$ for all $n \ge 0$ (`qpDiff`).

## Module Structure

| Module | Source Coverage | Main Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_1202_1331.Basic` | Sections 2 & 3 | `boundary`, `vol`, `per`, `finBoundary`, `minPer`, `minComplPer`, `boundedMinPer`, `boundedMinComplPer`, `boundedMinComplPerMax`, `max_le_per_le_vol_le_triangular`, `lowerBoundForP`, `max_add_one_le_per_compl`, `lowerBoundForQ`, `lowerBoundForQ_empty_counterexample` |
| `Papers.arxiv_1202_1331.Triangular` | Sections 1, 2, 6, 7 | `triCeil`, `triDeficit`, `orbitSteps`, `existsUnique_triCeil_triDeficit`, `triCeil_eq_ceil_quad`, `sqrt_two_mul_ne_add_half`, `triCeil_eq_round_sqrt`, `triDeficit_iterate_le`, `triCeil_sub_triCeil`, `triDeficit_sub_triCeil` |
| `Papers.arxiv_1202_1331.HelperRecurrences` | Section 4 | `boundedMinPer_eq_minPer_of_le`, `boundedMinPer_rec`, `minPer_eq_min_boundedMinPer`, `boundedMinComplPer_eq_iInf_max`, `minComplPer_eq_iInf_max`, `boundedMinComplPerMax_zero_zero`, `boundedMinComplPerMax_diag`, `boundedMinComplPerMax_rec` |
| `Papers.arxiv_1202_1331.DirectRecurrences` | Sections 5, 6, 7 | `minPer_eq_iInf_goodRec`, `minComplPer_eq_iInf_goodRec`, `triCeil_le_minPer`, `triCeil_add_one_le_minComplPer`, `boundedMinPer_eq_top_of_lt_triCeil`, `helperBound_p`, `helperBound_q`, `piBound` |
| `Papers.arxiv_1202_1331.UpperBounds` | Sections 1 & 6 | `minPer_le_triCeil_add_minComplPer_triDeficit`, `minComplPer_le_one_add_triCeil_add_minPer_triDeficit`, `goodUpperBounds`, `minPer_le_iterate`, `myBounds`, `minPer_isEquivalent_sqrt_two_mul`, `minComplPer_isEquivalent_sqrt_two_mul`, `theirResult`, `theirBounds` |
| `Papers.arxiv_1202_1331.GoodRecurrences` | Section 7 | `minPer_goodLowerBound`, `minComplPer_goodLowerBound`, `goodLowerBounds`, `minPer_le_two_mul_sqrt_of_867_le`, `minComplPer_le_two_mul_sqrt_of_867_le`, `eventuallyHappens`, `eventuallyHappens_2500000`, `bestResult_ge_2500000` |
| `Papers.arxiv_1202_1331.Exceptions` | Appendix Table 1 & Section 4 | `tableRows`, `predPQ`, `predP`, `predQ`, `exceptionSet`, `tableRows_zero_p_eq`, `triCeil_add_le_boundedMinComplPerMax`, `le_boundedMinComplPerMax_of_two_le`, `pq_eq_predPQ_of_le_29` |
| `Papers.arxiv_1202_1331.BestResult` | Sections 1, 7 & Appendix | `pq_eq_predPQ`, `bestResult`, `bestResult_gt_149894`, `table_exceptions_exact`, `bestResult_iff`, `smallest_triCeil_triDeficit` |
| `Papers.arxiv_1202_1331.Corollaries` | Section 7 Corollaries | `corollary_triangular_array_rec`, `corollary_triangular_array_row`, `triangular_array_rows_zero_to_five`, `corollary_sub_triCeil`, `corollary_two_step`, `corollary_two_step_gt_149894`, `almostExplicit`, `qpDiff` |

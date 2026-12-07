# Difference between three quantities (`arXiv:1209.5012v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies in `main.tex` (`arXiv:1209.5012v1`) were identified during formalization and resolved with explicit counterexamples and corrected statements in [`Ternary.lean`](Papers/arxiv_1209_5012/Ternary.lean).

1. **Introductory cube-root-of-unity identity (`main.tex`, line 81)**
   - **Source statement**: For $[a, b, c] = a + b\theta + c\theta^2$ where $\theta$ is a primitive cube root of unity ($\theta^2 + \theta + 1 = 0$), the Introduction states $[a, b, c] = [a, d, f] + [d, a, f] + [d, f, c]$.
   - **Discrepancy & counterexample**: Expanding the right-hand side gives $[a, d, f] + [d, a, f] + [d, f, c] - [a, b, c] = a\theta + d(2 + \theta) + f(\theta + 2\theta^2) - b\theta$ ([`complexCubeDiff_printed_identity_discrepancy`](Papers/arxiv_1209_5012/Ternary.lean)), which is nonzero in general. At $(a, b, c, d, f) = (1, 0, 0, 0, 0)$, the left-hand side is $1$ while the right-hand side is $1 + \theta \neq 1$ ([`complexCubeDiff_printed_identity_counterexample`](Papers/arxiv_1209_5012/Ternary.lean)).
   - **Amended relations**: When $\theta^2 + \theta + 1 = 0$, the single-point replacement sum satisfies $[d, b, c] + [a, d, c] + [a, b, d] = 2[a, b, c]$ and the two-point decomposition satisfies $[a, d, f] + [d, b, c] - [d, d, f] = [a, b, c]$ ([`complexCubeDiff_true_decomposition`](Papers/arxiv_1209_5012/Ternary.lean)).

2. **Sign and factor transcription in equations `(1.5)` and `(1.6)` (`main.tex`, lines 133 and 137)**
   - **Source statement**: Clearing denominators in the partial fraction expansion `(1.3)` is printed as
     $$(x_3 - x_2)(x - x_2)(x - x_3) + (x - x_2)(x - x_1)(x_1 - x_2) + (x - x_3)(x - x_1)(x_3 - x_1) = V,$$
     where $V = (x_1 - x_2)(x_2 - x_3)(x_3 - x_1)$.
   - **Discrepancy & counterexample**: The second and third summands reverse the signs of $[x_1, x_2, x] = (x_2 - x_1)(x - x_1)(x - x_2)$ and $[x_1, x, x_3] = (x_1 - x_3)(x - x_1)(x - x_3)$, so the printed left-hand side equals $2[x, x_2, x_3] - V$ rather than $V$ ([`printed_eq16_expansion`](Papers/arxiv_1209_5012/Ternary.lean)). Evaluating on $\mathbb{R}$ at $(x_1, x_2, x_3, x) = (0, 1, 3, 2)$ yields $-10$ on the left-hand side versus $V = 6$ on the right-hand side ([`printed_eq16_counterexample`](Papers/arxiv_1209_5012/Ternary.lean)).
   - **Formalized statement**: Using the exact numerators from equation `(1.3)` gives
     $$(x_3 - x_2)(x - x_2)(x - x_3) + (x_1 - x_3)(x - x_1)(x - x_3) + (x_2 - x_1)(x - x_1)(x - x_2) = V,$$
     whose three summands equal $[x, x_2, x_3]$, $[x_1, x, x_3]$, and $[x_1, x_2, x]$ respectively ([`repaired_eq16`](Papers/arxiv_1209_5012/Ternary.lean)).

3. **Typographical misprints in Section 2 displays (`main.tex`, lines 305 and 382–387)**
   - **Source text**: The bottom-left entry of `(2.3)` prints $x_{n-1}$ for $x_1^{n-1}$ (line 305, whereas line 303 gives the general entry $x_k^l + x^l$). In the intermediate column-expansion step on lines 382–387, line 382 misprints the non-vanishing $k = 2$ term $[x_1, x, x_3 + x, \dots]$ as $[x, x_2, x\dots]$ (it actually evaluates to $[x_1, x, x_3, \dots, x_n]$ once all later $+x$ terms are expanded, as only branches selecting $x$ in a later column vanish by column repetition), and line 387 misprints $[x_1, x_2, x, x_4 + x, \dots] = [x, x_2, x_3, x_4 + x, \dots]$ (the $k = 3$ term $[x_1, x_2, x, x_4 + x, \dots, x_n + x]$ actually evaluates to $[x_1, x_2, x, x_4, \dots, x_n]$, again because only branches selecting $x$ in a later column vanish by column repetition). The final column expansion `(2.10)` and theorem `(2.11)` are unaffected and proved in [`NAry.lean`](Papers/arxiv_1209_5012/NAry.lean).

## Source & Attribution

- **Title**: *Difference between three quantities*
- **Author(s)**: Robert M. Yamaleev
- **Copyright**: Copyright © 2012 Robert M. Yamaleev (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1209.5012 (`arXiv:1209.5012v1`); arXiv math.HO (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, algebraic identities, partial fraction expansions, auxiliary matrix determinant proofs, `n`-ary generalizations (`n ≥ 2`), and straight-line distance invariance claims in Robert M. Yamaleev's *Difference between three quantities* (`arXiv:1209.5012v1`). All algebraic results are formalized over arbitrary commutative rings `R` (or fields `K` where division is required), specializing immediately to `ℝ`, while the straight-line geometric distance invariance results are stated on `ℝ` with `Real.dist`. Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor sign/index discrepancies in the source TeX are documented with counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Source Correspondence | Main Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_1209_5012.lean`](Papers/arxiv_1209_5012/) | Root umbrella | Re-exports `Ternary` and `NAry` |
| [`Papers/arxiv_1209_5012/Ternary.lean`](Papers/arxiv_1209_5012/Ternary.lean) | Introduction, Section 1 (`(1.1)`–`(1.9)`, `(1.20)`–`(1.22)`), Concluding remarks | [`binaryDiff`](Papers/arxiv_1209_5012/Ternary.lean), [`binaryDiff_decomposition`](Papers/arxiv_1209_5012/Ternary.lean), [`complexCubeDiff`](Papers/arxiv_1209_5012/Ternary.lean), [`cubicPoly`](Papers/arxiv_1209_5012/Ternary.lean), [`cubicPoly_eq_prod_roots`](Papers/arxiv_1209_5012/Ternary.lean), [`vandermondeMatrix3`](Papers/arxiv_1209_5012/Ternary.lean), [`ternaryDiff`](Papers/arxiv_1209_5012/Ternary.lean), [`ternaryDiff_eq_prod`](Papers/arxiv_1209_5012/Ternary.lean), [`partial_fraction_cubic`](Papers/arxiv_1209_5012/Ternary.lean), [`repaired_eq16`](Papers/arxiv_1209_5012/Ternary.lean), [`auxMatrix3`](Papers/arxiv_1209_5012/Ternary.lean), [`det_auxMatrix3_row_expansion`](Papers/arxiv_1209_5012/Ternary.lean), [`det_auxMatrix3_col_expansion`](Papers/arxiv_1209_5012/Ternary.lean), [`ternaryDiff_decomposition`](Papers/arxiv_1209_5012/Ternary.lean), [`ternaryDiff_dist_invariant`](Papers/arxiv_1209_5012/Ternary.lean) |
| [`Papers/arxiv_1209_5012/NAry.lean`](Papers/arxiv_1209_5012/NAry.lean) | Section 2 (`(2.1)`–`(2.11)`), Concluding remarks | [`paperVandermonde`](Papers/arxiv_1209_5012/NAry.lean), [`nAryDiff`](Papers/arxiv_1209_5012/NAry.lean), [`nAryDiff_eq_prod`](Papers/arxiv_1209_5012/NAry.lean), [`paperAuxVandermonde`](Papers/arxiv_1209_5012/NAry.lean), [`det_paperAuxVandermonde_row_split`](Papers/arxiv_1209_5012/NAry.lean), [`det_paperAuxVandermonde_reduced`](Papers/arxiv_1209_5012/NAry.lean), [`det_paperAuxVandermonde_row_expansion`](Papers/arxiv_1209_5012/NAry.lean), [`det_paperAuxVandermonde_col_expansion`](Papers/arxiv_1209_5012/NAry.lean), [`nAryDiff_decomposition`](Papers/arxiv_1209_5012/NAry.lean), [`nAryDiff_two_eq`](Papers/arxiv_1209_5012/NAry.lean), [`nAryDiff_three_eq_ternaryDiff`](Papers/arxiv_1209_5012/NAry.lean), [`nAryDiff_decomposition_three`](Papers/arxiv_1209_5012/NAry.lean), [`nAryDiff_add_const`](Papers/arxiv_1209_5012/NAry.lean), [`nAryDiff_dist_invariant`](Papers/arxiv_1209_5012/NAry.lean), [`nAryDiff_swap`](Papers/arxiv_1209_5012/NAry.lean) |

# Upper bounds of depth of monomial ideals (`arXiv:1206.3977v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Dorin Popescu**, *Upper bounds of depth of monomial ideals*, `arXiv:1206.3977v1` (`https://arxiv.org/abs/1206.3977`).

## Formalization Notes

1. **Additional hypothesis needed in Remark `\label{r}` (`main.tex`, lines 287–293)**:
   - **Location**: Remark `\label{r}` (`main.tex`, lines 289–291), under the standing assumptions (`main.tex`, line 220): $1 \le d$, $J \subsetneq I$ squarefree monomial ideals of $S = K[x_1, \dots, x_n]$ with $I$ generated in degrees $\ge d$ and $J$ generated in degrees $\ge d + 1$.
   - **Note**: Remark `\label{r}` states that under Corollary `\label{c}`, $\rho_{d+2}(I \setminus J) = 0$ implies $\mathrm{sdepth}_S(I / J) \le d + 1$ (and hence $\mathrm{depth}_S(I / J) \le d + 1$ if Stanley's conjecture holds). However, requiring $I$ to be generated in degrees $\ge d$ allows $\rho_d(I) = 0$ (and $\rho_{d+1}(I \setminus J) = 0$) when all minimal generators of $I$ have degree strictly greater than $d + 1$, in which case $\rho_{d+2}(I \setminus J) = 0$ alone does not prevent $\mathrm{sdepth}_S(I/J)$ and $\mathrm{depth}_S(I/J)$ from exceeding $d + 1$.
   - **Counterexample (`Fin 6` over $\mathbb{Q}$, $d = 1$)**: In [StanleyRemark.lean](Papers/arxiv_1206_3977/StanleyRemark.lean), `Papers.arxiv_1206_3977.remark_unrepaired_sdepth_counterexample` constructs $I = (x_0 x_1 x_2 x_3, x_4 x_5)$ and $J = (x_4 x_5)$ in $\mathbb{Q}[x_0, \dots, x_5]$ (`remarkCounterexampleI`, `remarkCounterexampleJ`). All standing hypotheses hold with $d = 1$ ($J \subsetneq I$, both nonzero proper squarefree monomial ideals, $I$ generated in degrees $\ge 1$, $J$ generated in degrees $\ge 2$) and $\rho_3(I \setminus J) = 0$, while $I / (I \cap J) \simeq_S S / J$ satisfies
     $$\mathrm{sdepth}_S(I / J) = \mathrm{depth}_S(I / J) = 5 > 2 = d + 1$$
     (and satisfies Stanley's conjecture) because $\rho_1(I) = 0$.
   - **Formalized statement**: Adding the nonvanishing hypothesis $\rho_d(I) > 0$ (or more generally $\exists k \le d + 1,\, \rho_k(I \setminus J) > 0$) restores both $\mathrm{sdepth}_S(I / J) \le d + 1$ and the conditional graded-depth bound under Stanley's conjecture, proved in [StanleyRemark.lean](Papers/arxiv_1206_3977/StanleyRemark.lean) as `stanleyDepth_idealFactor_le_add_one_of_eq_zero`, `stanleyDepth_idealFactor_le_add_one_of_exists_pos`, `posetStanleyDepth_le_add_one_of_eq_zero`, and `mvPolyGradedDepth_idealFactor_le_add_one_of_satisfiesStanleyConjecture`.

## Source & Attribution

- **Title**: *Upper bounds of depth of monomial ideals*
- **Author(s)**: Dorin Popescu
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1206.3977 (`arXiv:1206.3977v1`); arXiv math.AC (2012)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture hypotheses (not kernel axioms):** `MvPolynomial.SatisfiesStanleyConjecture` appears strictly as an explicit `Prop` binder in `Papers.arxiv_1206_3977.mvPolyGradedDepth_idealFactor_le_add_one_of_satisfiesStanleyConjecture` and `Papers.arxiv_1206_3977.mvPolyGradedDepth_idealFactor_le_add_one_of_exists_pos` (Remark `\label{r}`).

## Scope & Completeness

- **Results formalized**: 100% of the compiled mathematical statements and proofs in `main.tex` (`arXiv:1206.3977v1`) are formalized with zero `sorry`s:
  - Standing degree lower bound $\mathrm{depth}_S(I/J) \ge d$ (`MvPolynomial.le_mvPolyGradedDepth_idealFactor` in [Multigraded.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/KoszulComplex/Multigraded.lean)), proved directly via multigraded Koszul homology;
  - Theorem `\label{m0}`, the $t = d + 1$ specialization (`main.tex`, line 225), Proposition `\label{el}`, Lemma `\label{key}` (parts 1–3), Theorem `\label{m}`, the four-variable tightness example, and Corollary `\label{c}`;
  - Remark `\label{r}` (divisibility poset $P_{I \setminus J}$, poset Stanley depth $\mathrm{sdepth}_S(I/J)$, agreement with multigraded Stanley depth, conditional depth bound under `SatisfiesStanleyConjecture`, and the amended hypothesis $\rho_d(I) > 0$ backed by a six-variable counterexample; see `## Formalization Notes`).
- **Generalizations**: Two theorems strictly generalize the source statement by omitting standing hypotheses not used in the proof: `depth_eq_of_lt_alternatingRhoSum` omits `IsGeneratedInDegreeGe J (d + 1)`, and `depth_eq_add_one_of_principal_squarefree` omits `1 ≤ d`, `IsGeneratedInDegreeGe J (d + 1)`, and `J ≤ I` / `J < I` (holding for `idealFactor (Ideal.span {squarefreeMonomial K f}) J`).

## Module Map

All paper declarations live inside `namespace Papers.arxiv_1206_3977`, built atop canonical polynomial, depth, Koszul-homology, and Stanley-depth carriers in `Mathlib`, `TauCeti`, and `PaperLib`:

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_1206_3977.lean](Papers/arxiv_1206_3977/) | Paper entrypoint re-exporting all modules below |
| [KoszulSquarefree.lean](Papers/arxiv_1206_3977/KoszulSquarefree.lean) | Multidegree $(1,\dots,1)$ Koszul identification, $h_{n-m}$ linear maps, and Lemma `\label{key}` |
| [DepthBounds.lean](Papers/arxiv_1206_3977/DepthBounds.lean) | Alternating sum $\alpha_j$, Theorem `\label{m}`, Theorem `\label{m0}`, $t = d + 1$ bound, Corollary `\label{c}`, Proposition `\label{el}` |
| [ExampleIdeals.lean](Papers/arxiv_1206_3977/ExampleIdeals.lean) | Four-variable tightness example ($I = (x_0, x_2)$, $J = (x_0 x_3)$, $J' = J + (x_1 x_2 x_3)$) |
| [StanleyRemark.lean](Papers/arxiv_1206_3977/StanleyRemark.lean) | Divisibility poset $P_{I \setminus J}$, $\mathrm{sdepth}_S(I/J)$, Remark `\label{r}`, and `Fin 6` sharpness witness |

### Reusable Upstream Modules

- [PaperLib/RingTheory/KoszulComplex/Depth.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/KoszulComplex/Depth.lean): Koszul projective resolution, complementary Poincaré duality, and Bruns–Herzog depth sensitivity (`mvPolyGradedDepth` via Koszul homology).
- [PaperLib/RingTheory/KoszulComplex/Multigraded.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/KoszulComplex/Multigraded.lean): coordinate-projected $\mathbb{Z}^n$-multigrading of `koszulModuleComplex`, degreewise exactness equivalence, non-squarefree homotopy acyclicity, and unconditional proof of $\mathrm{depth}_S(I/(I\cap J)) \ge d$.
- [PaperLib/RingTheory/StanleyDepth/SquarefreePoset.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/StanleyDepth/SquarefreePoset.lean): `idealFactor I J`, `IsGeneratedInDegreeGe`, `squarefreeDiffCount` ($\rho_t(I \setminus J)$), `squarefreeIdealCount` ($\rho_t(I)$), and Herzog–Vlădoiu–Zheng interval-partition bounds.

## Source-to-Lean Result Index

| Source item (`main.tex`, `arXiv:1206.3977v1`) | Lean declaration (`Papers.arxiv_1206_3977` unless noted) |
|:--- |:--- |
| Standing bound $\mathrm{depth}_S(I/J) \ge d$ (`L220`) | `MvPolynomial.le_mvPolyGradedDepth_idealFactor` |
| Theorem `\label{m0}` (`L221–222`) | `depth_eq_of_squarefreeIdealCount_gt` |
| $t = d + 1$ specialization (`L225`) | `depth_le_add_one_of_add_lt_squarefreeDiffCount`, `depth_eq_add_one_of_add_lt_squarefreeDiffCount` |
| Proposition `\label{el}` (`L231–240`) | `depth_eq_add_one_of_principal_squarefree`, `exists_principal_squarefree_depth_eq_add_one` |
| Maps $h_{n-d-i}$ & Lemma `\label{key}` (`L242–263`) | `koszulSquarefreeMap`, `koszulSquarefree_exact_of_lt_depth`, `squarefreeDiffCount_eq_finrank_add_of_lt_depth`, `mvPolyGradedDepth_le_of_finrank_add_lt` |
| Theorem `\label{m}` (`L265–276`) | `alternatingRhoSum`, `depth_eq_of_lt_alternatingRhoSum` |
| Example (`L278–281`, `Fin 4`) | `tightnessExampleI`, `tightnessExampleJ`, `tightnessExampleJ'`, `mvPolyGradedDepth_tightnessExampleIJ`, `mvPolyGradedDepth_tightnessExampleIJ'` |
| Corollary `\label{c}` (`L283–285`) | `squarefreeIdealCount_le_and_le_of_add_two_le_depth` |
| Remark `\label{r}` (`L287–293`) | `posetStanleyDepth`, `posetStanleyDepth_eq_stanleyDepth`, `stanleyDepth_idealFactor_le_add_one_of_eq_zero`, `mvPolyGradedDepth_idealFactor_le_add_one_of_satisfiesStanleyConjecture`, `remark_unrepaired_sdepth_counterexample` |

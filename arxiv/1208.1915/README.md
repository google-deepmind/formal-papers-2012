# Formalization of `arXiv:1208.1915`: *Ascent sequences and 3-nonnesting set partitions*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Ascent sequences and 3-nonnesting set partitions*
- **Author(s)**: Sherry H. F. Yan
- **Copyright**: Copyright © 2012 Sherry H. F. Yan (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1208.1915 (`arXiv:1208.1915v2`); arXiv math.CO (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository entry formalizes every definition, construction, lemma, theorem, and worked example in `main.tex` (`arXiv:1208.1915`, dated 2012-08-09). All results are proved in full **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero extra axioms.

In Section 3.1, the intermediate implication claimed in the source proof of Theorem 3.4 (`main.tex`, lines 545–552: $x_{i+1} > x_{j+1} \implies a_i \ge a_j$) is false as stated (refuted by `phiPrime_getElem_gt_not_imp_coord_ge`); Theorem 3.4 itself holds and is proved via valley-bottom monotonicity (`README.md#formalization-notes`).

## Module Map

### `Papers/arxiv_1208_1915/` (`namespace Papers.arxiv_1208_1915`)

- [Papers/arxiv_1208_1915.lean](Papers/arxiv_1208_1915/): umbrella module re-exporting the entire formalization.
- [Defs.lean](Papers/arxiv_1208_1915/Defs.lean): bounded-column vacillating sequences (`VacillatingBoundedSeq`, `VacillatingTwoColSeq`), `01`-filling predicates on `YoungDiagram.staircase n` (`IsRowExactFilling`, `IsAtMostOneRowColFilling`, `NoNEChainFilling`), triangular filling sets `NSet n` / `NCoord n` (`nSetEquivNCoord`), and the interval-partition equivalence `finpartitionIccEquivFin`.
- [StaircaseGrowth.lean](Papers/arxiv_1208_1915/StaircaseGrowth.lean): Section 2 growth diagrams for Ferrers shapes (`ferrersFillingGrowthEquiv`), longest NE-/SE-chain characterizations (`rowLen_zero_rectGrowth_eq_sSup_neChain`, `colLen_zero_rectGrowth_eq_sSup_seChain`), local cell properties `(a)`–`(f)` (`growthForward_local_properties`), row-add and vacillating staircase bijections (`rowExactFillingEquivRowAddSeq`, `atMostOneRowColFillingEquivVacillating`, `rowExactNoNEChainEquivRowAddBoundedSeq`, `atMostOneRowColNoNEChainEquivVacillatingBounded`), and `3`-nonnesting set partition reduction (`kNonnestingIccEquivAtMostOneNoNEChain`, `threeNonnestingIccEquivVacillatingTwoColSeq`).
- [PrimitiveBijection.lean](Papers/arxiv_1208_1915/PrimitiveBijection.lean): Section 3.1 explicit bijection between `210`-avoiding primitive ascent sequences and `NSet n` (`phiCoord`, `phi`, `phiPrimeCoord`, `phiPrime`, `phiCoordEquiv`, `phiEquiv`), plus the erratum counterexample `phiPrime_getElem_gt_not_imp_coord_ge`.
- [TwoColExpansion.lean](Papers/arxiv_1208_1915/TwoColExpansion.lean): Section 3.2 canonical two-column horizontal strip `addTwoColHorizStrip`, run-interval decomposition (`runPrefixSum`, `runIndexOf`, `expandByRuns`), and forward bijection `psi : {x : AscentSequence (n + 1) // x.Avoids210} → VacillatingTwoColSeq n`.
- [BackwardSequence.lean](Papers/arxiv_1208_1915/BackwardSequence.lean): Section 3.2 active-step filtering (`activeSteps`, `activeEndpoint`, `psiPrimeRuns`), lifted row-add sequence `psiPrimeRowAddSeq`, and inverse map `psiPrime : VacillatingTwoColSeq n → {x : AscentSequence (n + 1) // x.Avoids210}`.
- [MainBijection.lean](Papers/arxiv_1208_1915/MainBijection.lean): Section 3.2 mutual-inverse proofs (`psiPrime_psi`, `psi_psiPrime`, `psiEquiv`), main partition bijections (`avoids210EquivThreeNonnestingIcc`, `threeNoncrossingIccEquivThreeNonnestingIcc`, `avoids210EquivThreeNoncrossingIcc`), equinumerosity statements (`card_avoids210_eq_card_threeNonnesting`, `card_avoids210_eq_card_threeNoncrossing`), and the non-vacuity check `workedExample_section3_nonvacuous` on `x = 0012303222353`.

### Upstream Shared Modules Reused

- `PaperLib.Order.Partition.ArcDiagram`: `Finpartition` linear arc representation, `IsKNonnesting`, and `IsKNoncrossing`.
- `PaperLib.Order.Partition.VacillatingTableau`: `YoungDiagram.VacillatingSeq` and the Chen–Deng–Du–Stanley–Yan crossing/nesting bijection `Finpartition.isKNoncrossingEquivIsKNonnesting`.
- `PaperLib.Combinatorics.Enumerative.AscentSequence`: `Combinatorics.AscentSequence`, `Combinatorics.PrimitiveAscentSequence`, `List.Avoids210`, and the run-length equivalence `Combinatorics.ascentSequenceRunEquiv`.
- `PaperLib.Combinatorics.Young.{GrowthLocalRule,RectangularGrowth,FerrersGrowthDiagram,FerrersChain}`: Fomin/Krattenthaler forward and backward local cell rules, rectangular growth, Ferrers shape boundary growth diagrams, and NE-/SE-chains.

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_1208_1915.*`) |
| :--- | :--- |
| Conjecture 1.1 | `card_avoids210_eq_card_threeNonnesting`, `card_avoids210_eq_card_threeNoncrossing`, `avoids210EquivThreeNoncrossingIcc` |
| Theorem 2.1 | `ferrersFillingGrowthEquiv`, `interlacedBy_iff_colLen_le_and_le_succ`, `isVerticalStrip_iff_rowLen_le_and_le_succ` |
| Theorem 2.2 | `rowLen_zero_rectGrowth_eq_sSup_neChain`, `colLen_zero_rectGrowth_eq_sSup_seChain`, `rowLen_zero_ferrersGrowthBoundary_eq_sSup_neChain`, `colLen_zero_ferrersGrowthBoundary_eq_sSup_seChain` |
| Lemma 2.3 | `growthForward_local_properties`, `isSingleSquareAdd_ferrersGrowthBoundary_right_iff`, `isSingleSquareAdd_ferrersGrowthBoundary_down_iff` |
| Theorem 2.4 | `rowExactFillingEquivRowAddSeq` |
| Theorem 2.5 | `atMostOneRowColFillingEquivVacillating` |
| Theorem 2.6 | `rowExactNoNEChainEquivRowAddBoundedSeq`, `nSetEquivRowAddTwoColSeq` |
| Theorem 2.7 | `atMostOneRowColNoNEChainEquivVacillatingBounded` |
| Theorem 2.8 | `kNonnestingIccEquivAtMostOneNoNEChain`, `threeNonnestingIccEquivVacillatingTwoColSeq` |
| Lemma 3.1 | `phiCoordFun_succ_lt_of_le` |
| Theorem 3.2 | `isNCoord_phiCoordFun`, `phiCoord`, `phi` |
| Lemma 3.3 | `phiPrimeIntSeq_eq_ascentCount_add_sub`, `phiPrimeIntSeq_getElem_lt_of_lt`, `phiPrimeIntSeq_getElem_lt_of_le` |
| Theorem 3.4 | `phiPrimeIntSeq_getElem_nonneg`, `isPrimitiveAscentSequence_phiPrimeList`, `avoids210_phiPrimeList`, `phiPrimeCoord`, `phiPrime` |
| Theorem 3.5 | `phiPrime_phi`, `phi_phiPrime`, `phiCoordEquiv`, `phiEquiv` |
| Formula (3.1) | `expandByRuns`, `expandByRuns_eq_even_of_mem`, `expandByRuns_eq_odd_of_mem` |
| Theorem 3.6 | `psi`, `psiPrime`, `psiPrime_psi`, `psi_psiPrime`, `psiEquiv` |
| Section 3.2 example (Figure 6) | `workedExample_section3_nonvacuous` |
| Theorem 3.7 (line 780) | `avoids210EquivThreeNonnestingIcc` |

## Formalization Notes

### Statement and Proof Discrepancies (`arXiv:1208.1915`)

All entries below refer to the source preprint `main.tex` (`arXiv:1208.1915`, dated 2012-08-09).

### 1. Proof of Theorem 3.4 (Section 3.1, `main.tex` lines 545–552)

### Source Statement

In the proof that $\phi'(F) = x_1 x_2 \ldots x_{n+1}$ avoids the pattern $210$ whenever $F = \{(1, a_1), \ldots, (n, a_n)\} \in \mathcal{N}(\Delta_n)$, the preprint states:

> "We claim that for any integers $i, j$ with $i < j$, if $x_{i+1} > x_{j+1}$, then $a_i \geq a_j$."

It attempts to deduce $a_i - a_j \geq j - i - (\mathrm{asc}(x_1 \ldots x_{j+1}) - \mathrm{asc}(x_1 \ldots x_{i+1})) - 1 \geq 0$ from $x_{i+1} > x_{j+1}$ and $\mathrm{asc}(x_{i+1} \ldots x_{j+1}) \leq j - i - 1$.

### Discrepancy and Counterexample

By Lemma 3.3, $x_{i+1} = \mathrm{asc}(x_1 \ldots x_{i+1}) + a_i - i$ and $x_{j+1} = \mathrm{asc}(x_1 \ldots x_{j+1}) + a_j - j$. Subtracting the two equations yields
$$x_{i+1} - x_{j+1} = a_i - a_j + (j - i) - \mathrm{asc}(x_{i+1} \ldots x_{j+1}),$$
so the inequality in the source proof has the difference $a_i - a_j$ with the reversed sign: $x_{i+1} > x_{j+1}$ only bounds $a_j - a_i = (j - i) - \mathrm{asc}(x_{i+1} \ldots x_{j+1}) - (x_{i+1} - x_{j+1})$, and does not imply $a_i \geq a_j$.

A concrete counterexample is formalized and verified in `Papers/arxiv_1208_1915/PrimitiveBijection.lean`:

- **`Papers.arxiv_1208_1915.phiPrime_getElem_gt_not_imp_coord_ge`**: for $n = 5$, let $x = [0, 1, 2, 0, 2, 1] \in \mathcal{PA}_6(210)$ and $F = \phi(x) = \{(1, 1), (2, 2), (3, 1), (4, 3), (5, 3)\} \in \mathcal{N}(\Delta_5)$, so $\phi'(F) = x$. Then for indices $i = 2 < 5 = j$ (zero-based indices $1$ and $4$ in `NCoord 5`),
  $$x_3 = 2 > 1 = x_6 \qquad \text{while} \qquad a_2 = 2 < 3 = a_5.$$

### Resolution in Formalization

Theorem 3.4 itself ($\phi'(F) \in \mathcal{PA}_{n+1}(210)$ for all $F \in \mathcal{N}(\Delta_n)$) remains true. In `Papers/arxiv_1208_1915/PrimitiveBijection.lean`, $210$-avoidance of $\phi'(F)$ is proved directly by establishing monotonicity across descent bottoms ($x_{d_1 + 1} \leq x_{d_2 + 1}$ whenever $d_1 \leq d_2$ are descent positions with $a_{d_r - 1} \geq a_{d_r}$) and reducing any putative $210$-pattern via the minimal descent inside the span (`avoids210_phiPrimeList`).

### 2. Formalization Notes (Minor Citation and Boundary Observations)

- **Theorem 3.5 (Section 3.1, `main.tex` line 576)**: when $a_{i-1} < a_i$, the inequality $x_{i+1} > x_i$ in the source cites Lemma 3.1 (which proves $a_i \geq a_j \implies x_{i+1} > x_{j+1}$ for $i < j$). The required inequality holds directly from the adjacent-index coordinate formula $x_{i+1} - x_i = a_i - a_{i-1} \geq 1$.
- **$n = 0$ boundary**: Section 3.1 restricts $\phi : \mathcal{PA}_{n+1}(210) \to \mathcal{N}(\Delta_n)$ to $n \geq 1$, whereas Theorem 3.6 covers $n \geq 0$ ($\mathcal{A}_{n+1}(210)$ and $\mathcal{V}_n$) and Theorem 3.7 covers all $n$. In the formalization, `phiEquiv` and `phiCoordEquiv` hold uniformly for all $n : \mathbb{N}$ (both sides being singletons at $n = 0$), and `avoids210EquivThreeNonnestingIcc` covers all $n : \mathbb{N}$ including $n = 0$.

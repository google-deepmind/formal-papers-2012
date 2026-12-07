# Classification of poset-block spaces admitting MacWilliams-type identity (`arXiv:1202.6409v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Classification of poset-block spaces admitting MacWilliams-type identity*
- **Author(s)**: Jerry Anderson Pinheiro, Marcelo Firer
- **Copyright**: Copyright © 2012 Jerry Anderson Pinheiro, Marcelo Firer (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1202.6409 (`arXiv:1202.6409v1`); DOI: https://doi.org/10.1109/TIT.2012.2210192; arXiv cs.IT (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete Lean 4 formalization of Pinheiro and Firer (2012), *Classification of poset-block spaces admitting MacWilliams-type identity* (`arXiv:1202.6409v1`, compiled from `bare_jrnl.tex`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All definitions and theorems are stated on canonical shared carriers from `TauCeti.InformationTheory.Coding.{Basic,EuclideanDual,CharacterSum,Krawtchouk}`, `PaperLib.Order.UpperLower.HierarchicalPoset`, and `PaperLib.InformationTheory.Coding.PosetBlock`. Every paper-specific declaration resides in `namespace Papers.arxiv_1202_6409`.

## Formalization Notes

- **Positive block dimensions (`∀ j, 0 < π j`)**: In the source (`bare_jrnl.tex:84, 133, 217, 279`), each block space $\mathbb{F}_q^{k_j}$ is nonempty with unit basis vectors $e_{s(i,j,1)}$. Accordingly, the necessity theorems (`lema3i`, `lema4i`, `teorema2i`, `teorema22i`, `necessary_cond`), `classification_iff`, and the `*_of_admitsMacWilliams` corollaries carry `(hπ : ∀ j, 0 < π j)`. Lemma 1 (`posetBlockWeight_dual_eq_card_iff`, `posetBlockWeight_dual_eq_card_iff_forall`, `suffixLevelDim_pow_dvd_card_orthogonal_dual_weight`), `sufficient_cond`, `lema1j`, and `weightDistribution_euclideanDual` hold without requiring `∀ j, 0 < π j`.
- **Complex rational guards**: Intermediate identities involving $x^{-1}$, $(1 - x)^{-1}$, and $Q_i(x) = (1 - x) / (1 + \gamma_i x)$ (`sum_hadamardTransform_dualWeightFactor`, `leveledWeightEnumerator_euclideanDual_eq`) explicitly assume `x ≠ 0`, `x ≠ 1`, and `∀ i ∈ Icc 1 (posetHeight P), 1 + (q ^ d_i - 1) * x ≠ 0`. Polynomial equality in `sufficient_cond` and `lema1j` is deduced on `Polynomial ℤ` by cofinite complex evaluation.
- **Figure 1 (`figura.eps`, `bare_jrnl.tex:303`)**: Illustrative diagram of a 3-level hierarchical poset-block space with equal block dimensions per level; carries no additional mathematical claim.
- **Lemma 8 proof index typo (`bare_jrnl.tex:488`)**: In the proof of Lemma 8, the source prints $m - \widehat{m_{i+1}} + m_i = m - \widehat{m_i}$ where $\widehat{m_{i-1}}$ is intended. The statement of Lemma 8 (Eq. (12)) and the proof conclusion are unaffected; the formalization uses the exact identity `Fintype.card ι - suffixLevelCard P (i - 1) + levelCard P i = Fintype.card ι - suffixLevelCard P i` (`suffixLevelCard_sub_succ`).

## Module Inventory

- `Papers/arxiv_1202_6409/Defs.lean`: Poset rank/height/levels/dimensions, hierarchical posets (`IsHierarchical`), equal level dimensions (`EqualLevelDims`), natural labeling linear isometry (`exists_naturalLabeling`, `naturalLabelingLinearEquiv`), support levels (`topSupportLevel`, `bottomSupportLevel`), subcodes (`subcodeLevel`, `subcodeLevelStrict`), and leveled weight enumerators (`leveledWeightEnumerator`, `levelWeightEnumerator`).
- `Papers/arxiv_1202_6409/Necessary.lean`: Section 2 counterexample (`example1_not_admitsMacWilliams`) and necessary conditions (`posetBlockWeight_dual_eq_card_iff`, `posetBlockWeight_dual_eq_card_iff_forall`, `suffixLevelDim_pow_dvd_card_orthogonal_dual_weight`, `lema3i`, `lema4i`, `teorema2i`, `teorema22i`, `necessary_cond`).
- `Papers/arxiv_1202_6409/Sufficient.lean`: Additive character orthogonality, discrete Poisson summation, Hadamard transform decomposition (`levelPrefixSum_eq`, `sum_hadamardTransform_dualWeightFactor`, `sum_coeffC_mul_card_subcodeLevel`, `sum_term_mul_card_subcodeLevel`), leveled MacWilliams formula (`leveledWeightEnumerator_euclideanDual_eq`), and `sufficient_cond`.
- `Papers/arxiv_1202_6409/WeightDistribution.lean`: Combined classification (`classification_iff`), Krawtchouk generating polynomial bridge, `lema1j`, dual weight distribution formula (`natCard_mul_weightDistribution_euclideanDual`, `weightDistribution_euclideanDual`), and unit-block/antichain specializations.

## Source Correspondence

| Source Item (`bare_jrnl.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_1202_6409.*`) |
|:--- |:--- |
| §1 Poset-block weight, dual poset, rank, levels, dims (`L71–138`) | `PosetBlock.{dualOrder,posetBlockWeight}`, `posetRank`, `posetHeight`, `posetLevel`, `levelCard`, `levelDim`, `IsHierarchical`, `EqualLevelDims`, `exists_naturalLabeling`, `naturalLabelingLinearEquiv`, `posetBlockMinDist` |
| §1 Dual code, weight enumerator, MW-I (`L139–162`) | `Submodule.euclideanDual`, `PosetBlock.{posetBlockWeightPolynomial,AdmitsMacWilliamsIdentity}`, `leveledWeightEnumerator`, `topSupportLevel` |
| Example 1 (`L175–184`) | `example1Poset`, `example1Pi`, `example1Code1`, `example1Code2`, `example1_isHierarchical`, `example1_weightPoly_code1`, `example1_weightPoly_code2`, `example1_weightPoly_dual1`, `example1_weightPoly_dual2`, `example1_not_admitsMacWilliams` |
| Lemma 1 (`L188–206`) | `posetBlockWeight_dual_eq_card_iff`, `posetBlockWeight_dual_eq_card_iff_forall`, `suffixLevelDim_pow_dvd_card_orthogonal_dual_weight` |
| Lemma 2 (`L208–242`) | `lema3i` |
| Lemma 3 (`L245–264`) | `peeledOrder`, `peeledPi`, `lema4i` |
| Proposition 1 (`L268–270`) | `teorema2i` |
| Proposition 2 (`L274–294`) | `teorema22i` |
| Theorem 1 (`L299–301`) | `necessary_cond` |
| §2.2 Dual weights, subcodes, level enumerators, Eqs. (3)–(5) (`L312–348`) | `posetBlockWeight_dual_eq_of_bottomSupportLevel`, `subcodeLevel`, `subcodeLevelStrict`, `levelWeightEnumerator`, `leveledWeightEnumerator_eq_sum_level`, `weightPoly_subcodeLevel_sub_eq_levelWeightEnumerator` |
| §2.2 Additive characters, Lemmas 4–6, Eq. (6) (`L351–390`) | `IsUnitNormAddChar`, `isUnitNormAddChar_of_finite`, `exists_nontrivial_unitNormAddChar`, `lemma23_dotProduct`, `lemma24_code`, `hadamardTransform`, `discretePoissonSummation` |
| §2.2 `B_i`, `S_{i-1}`, Eqs. (7)–(8) (`L393–413`) | `dualWeightFactor`, `sum_dual_dualWeightFactor`, `levelZeroPrefixSet`, `levelPrefixSum`, `hadamardTransform_dualWeightFactor` |
| Lemma 7 (`L417–458`) | `levelPrefixSum_eq` |
| Lemma 8, Eq. (12) (`L460–500`) | `qTransformRatio`, `macWilliamsCoeffA`, `macWilliamsCoeffC`, `sum_hadamardTransform_dualWeightFactor` |
| Lemma 9, Eq. (16) (`L502–533`) | `gFun`, `sum_coeffC_mul_card_subcodeLevel` |
| Lemma 10 (`L537–551`) | `hFun`, `sum_term_mul_card_subcodeLevel` |
| Theorem 2, Eq. (17) (`L564–585`) | `leveledWeightEnumerator_euclideanDual_eq`, `sufficient_cond`, `classification_iff` |
| §2.3 Krawtchouk GF Eq. (18) & Lemma 11, Eq. (19) (`L588–641`) | `krawtchouk_generating_poly`, `krawtchoukWeightSum`, `lema1j`, `lema1j_of_admitsMacWilliams` |
| §2.3 Eq. (24), Theorem 3 & remarks (`L642–664`) | `dualWeightPoly_decomposition`, `natCard_mul_weightDistribution_euclideanDual`, `weightDistribution_euclideanDual`, `weightDistribution_euclideanDual_of_admitsMacWilliams`, `weightDistribution_euclideanDual_unitBlock`, `weightDistribution_euclideanDual_discreteOrder` |

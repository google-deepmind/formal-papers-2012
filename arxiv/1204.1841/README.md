# Strong Skew Commutativity Preserving Maps on Von Neumann Algebras (`arXiv:1204.1841`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiaofei Qi and Jinchuan Hou, *"Strong skew commutativity preserving maps on von Neumann algebras"* (`arXiv:1204.1841`, DOI: `10.1016/j.jmaa.2012.07.036`). Every definition, lemma, and theorem of Sections 1–3 is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatized theorems or custom axioms.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Strong skew commutativity preserving maps on von Neumann algebras*
- **Author(s)**: Xiaofei Qi, Jinchuan Hou
- **Copyright**: Copyright © 2012 Xiaofei Qi, Jinchuan Hou (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1204.1841 (`arXiv:1204.1841v1`); DOI: https://doi.org/10.1016/j.jmaa.2012.07.036; arXiv math.OA (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Paper Modules (`Papers.arxiv_1204_1841`)

- `Papers/arxiv_1204_1841.lean`: root entrypoint exporting the paper modules.
- `Papers/arxiv_1204_1841/Defs.lean`: skew Lie product `skewLie`, `IsStrongSkewCommPreserving`, central symmetric locus `centralSelfAdjoint`, `IsFirstKindOver` / `IsSecondKindOver`, Peirce corner `peirceBlock`, `peirce_decomp`, and `skewLie_proj_triple`.
- `Papers/arxiv_1204_1841/PrimeStarRing.lean`: Section 2 characterization of surjective SSCP maps on unital prime `*`-rings with a nontrivial symmetric idempotent, unital prime `*`-algebras with second-kind involution, and factor von Neumann algebras, plus positive and sharpness witnesses.
- `Papers/arxiv_1204_1841/VonNeumann.lean`: Section 3 characterization of surjective SSCP maps on von Neumann algebras without Type `I₁` central summands, Miers's core-free/off-diagonal lemmas, central-annihilation lemma, Steps 1–7, and positive/sharpness witnesses.
- `## Formalization Notes`: formalization notes record (`None.`).

### Supporting `PaperLib` Modules

- `PaperLib/RingTheory/TwoSidedIdeal/MaxLeftQuotient.lean`: dense left ideals (`Ideal.IsDense`) and the Utumi maximal left ring of quotients `Ring.MaxLeftQuotient`.
- `PaperLib/RingTheory/TwoSidedIdeal/ExtendedCentroid.lean`: extended centroid `Ring.ExtendedCentroid`, field structure over prime rings, and the two-sided Martindale–Brešar functional identity linear dependence theorem (`Theorem A.7` of Brešar–Chebotar–Martindale).
- `PaperLib/RingTheory/PrimeInvolution/Basic.lean`: first- and second-kind involutions and prime `*`-ring central element lemmas.
- `PaperLib/Analysis/CStarAlgebra/ProjectionSpan.lean`: existence of nontrivial `*`-projections in non-scalar C*-algebras of real rank zero.
- `PaperLib/Analysis/VonNeumannAlgebra/TypeOneSummand.lean`: Type `I₁` central summand predicate (`HasTypeIOneCentralSummand`), real rank zero, and factor primality (`isPrimeRing_of_isFactor`).
- `PaperLib/Analysis/VonNeumannAlgebra/CentralCarrier.lean`: central carrier `centralCarrier`, projection core `projCore`, core-free projections `IsCoreFree`, Miers's lemmas, corner off-diagonal centrality criterion, and the corner-center theorem `exists_mem_center_mul_eq_of_commute_corner`.

## Statement Correspondence

| Source Result (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1 definitions (`L53-54`, `L87-91`, `L115-131`) | `Papers.arxiv_1204_1841.skewLie`, `IsStrongSkewCommPreserving`, `centralSelfAdjoint`, `IsFirstKindOver`, `IsSecondKindOver` |
| Theorem 2.1 (`L178-187`) & Lemma 2.9 (`L401-418`) | `Papers.arxiv_1204_1841.exists_map_centralSelfAdjoint_of_sscp`, `exists_map_center_of_sscp` |
| Lemma 2.2 (`L198-208`) | `Ring.ExtendedCentroid.mem_span_right_of_sum_mul_coeHom_mul_eq_of_linearIndependent_left`, `mem_span_left_of_sum_mul_coeHom_mul_eq_of_linearIndependent_right`, `exists_smul_eq_of_mul_coeHom_mul_eq` |
| Lemma 2.3 (`L218-233`) | `Papers.arxiv_1204_1841.mem_centralSelfAdjoint_iff_apply_mem`, `image_centralSelfAdjoint_eq` |
| Lemma 2.4 (`L236-248`) | `Papers.arxiv_1204_1841.add_sub_mem_centralSelfAdjoint`, `exists_centralSelfAdjoint_add` |
| Lemma 2.5 (`L263-309`) | `Papers.arxiv_1204_1841.isSelfAdjoint_apply_proj`, `exists_extendedCentroid_proj_form` |
| Lemma 2.6 (`L317-344`) | `Papers.arxiv_1204_1841.apply_mem_peirceBlock_proj_one_sub`, `apply_mem_peirceBlock_one_sub_proj` |
| Lemma 2.7 (`L346-380`) | `Papers.arxiv_1204_1841.apply_mem_peirceBlock_proj_proj`, `apply_mem_peirceBlock_one_sub_one_sub` |
| Lemma 2.8 (`L382-399`) | `Papers.arxiv_1204_1841.extendedCentroid_proj_scalar_sq_eq_one` |
| Theorem 2.10 (`L426-447`) | `Papers.arxiv_1204_1841.isStrongSkewCommPreserving_iff_of_isSecondKindOver` |
| Theorem 2.11 (`L456-460`) | `Papers.arxiv_1204_1841.isStrongSkewCommPreserving_iff_of_isFactor` |
| Theorem 3.1 (`L469-474`, `L564-843`) | `Papers.arxiv_1204_1841.isStrongSkewCommPreserving_iff_exists_centralSelfAdjoint_sq_one`, `isStrongSkewCommPreserving_iff_exists_mem_center_selfAdjoint_sq_one` |
| Lemma 3.2 (`L499-503`) | `Papers.arxiv_1204_1841.exists_coreFree_centralCarrier_eq`, `exists_coreFree_centralCarrier_one` |
| Lemma 3.3 (`L506-510`) | `Papers.arxiv_1204_1841.mem_center_of_commute_offDiag` |
| Claim (`L539-541`) | `Papers.arxiv_1204_1841.isCentralStarProjection_of_proj_mul_one_sub_eq_zero` |
| Lemma 3.4 (`L512-560`) | `Papers.arxiv_1204_1841.eq_zero_of_mem_center_mul_proj_mul_one_sub_eq_zero` |

## Concrete Witnesses

- `Papers.arxiv_1204_1841.matrix_complex_two_witness`: prime second-kind witness on `Matrix (Fin 2) (Fin 2) ℂ`.
- `Papers.arxiv_1204_1841.top_euclideanSpace_two_factor_witness` & `top_complex_one_dim_factor_witness`: factor von Neumann algebra witnesses in non-scalar and one-dimensional regimes.
- `Papers.arxiv_1204_1841.not_sscp_form_of_prod_matrix_complex` & `not_eq_or_neg_of_real_shift`: sharpness counterexamples showing primeness and second-kind / nontrivial-idempotent assumptions are necessary.
- `Papers.arxiv_1204_1841.positive_witness_top_euclideanSpace_two` & `sharpness_coreFree_diagVonNeumannAlgebra`: concrete Type `I`-free positive witness and diagonal Type `I₁` core-free sharpness witness.

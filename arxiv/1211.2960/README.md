# Iterative Decoding of Generalized Parallel Concatenated Block Codes Using Cyclic Permutations

Lean 4 (`v4.36.0`) formalization of the mathematical constructions, analytical derivations, complexity bounds, and iterative decoding properties in Hamid Allouch, Idriss Chana, and Mostafa Belkasmi, *Iterative decoding of Generalized Parallel Concatenated Block codes using cyclic permutations* (`arXiv:1211.2960`).

## Source & Attribution

- **Title**: *Iterative decoding of Generalized Parallel Concatenated Block codes using cyclic permutations*
- **Author(s)**: Hamid Allouch, Idriss Chana, Mostafa Belkasmi
- **Copyright**: Copyright © 2012 Hamid Allouch, Idriss Chana, Mostafa Belkasmi (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1211.2960 (`arXiv:1211.2960`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All declarations live under `namespace Papers.arxiv_1211_2960`, exported via `Papers/arxiv_1211_2960.lean`, and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

The formalization covers every analytical definition, construction, equation `(1)`–`(12)`, complexity table (`Table 1`), code parameter table (`Table 2`), and iterative turbo-decoding step in Sections 1–4 of `paper.md`, built on canonical coding-theory carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`TauCeti.LinearCode`, `TauCeti.IsCyclicCode`, `TauCeti.cyclicShiftPerm`, `TauCeti.cyclicShiftEquiv`, `TauCeti.permutationAut`, `CodingTheory.systematicCode`, `Coding.linearCodeRate`, `TauCeti.binaryBCHCode`, and `TauCeti.sphere_packing_bound`). Section 5 of the paper presents empirical Monte-Carlo AWGN bit-error-rate (BER) simulation plots (`Figs. 8–14`); those numerical simulation curves are empirical experiments outside formal theorem scope, while the underlying BPSK codeword-equivariance property justifying all-zero codeword simulation is formally proved in `IterativeDecoding.lean`.

## Structure and Main Results

| Source section / item (`paper.md`) | Module | Key Lean declarations (`Papers.arxiv_1211_2960.*`) |
| :--- | :--- | :--- |
| Sec. 1–2.1: Cyclic stabilization & `k`-window shift (`paper.md:19,35`) | `ComponentDecoder.lean` | `cyclicShiftEquiv_pow_mem_permutationAut`, `cyclicShift_decode_mem`, `cyclicWindowScore`, `exists_max_cyclicWindowScore` |
| Eq. (1): Reliability magnitude sorting (`paper.md:42–48`) | `ComponentDecoder.lean` | `reliabilitySortPerm`, `reliabilitySortedWord`, `reliabilitySortedWord_antitone`, `sum_sq_reliabilitySortedWord` |
| Sec. 2.1, Fig. 1: Threshold-stopping light SIHO decoder (`paper.md:36–38`) | `ComponentDecoder.lean` | `exhaustiveDecode`, `lightStopIndex`, `lightThresholdDecode`, `lightEvalCount`, `lightThresholdDecode_cost_lt_of_exists`, `lightThresholdDecode_eq_exhaustive_of_forall_ge` |
| Sec. 2.2, Table 1: Complexity comparison (`paper.md:79–98`) | `ComponentDecoder.lean` | `sihoUnitCost`, `sihoComplexityV5`, `sihoComplexityV6`, `sihoComplexityLight`, `sihoComplexityLight_lt_v5`, `sihoComplexityLight_lt_v6`, `sihoComplexityGain_v5` |
| Sec. 3.1, Eq. (2): Destructive Euclidean distance (`paper.md:106–111`) | `SoleymaniSoftOutput.lean` | `destructiveSet`, `destructiveDist`, `constructiveDist`, `destructiveDist_add_constructiveDist`, `mem_destructiveSet_iff_of_bipolar`, `destructiveDist_comp_equiv`, `destructiveDist_mul_bipolar` |
| Sec. 3.2, Eq. (7): AWGN BPSK Gaussian Bayes posterior (`paper.md:144–147`) | `SoleymaniSoftOutput.lean` | `awgnGaussianDensity`, `awgnBitPosteriorPlus`, `awgnBitPosteriorMinus`, `awgnGaussianDensity_bayes_plus`, `awgnGaussianDensity_bayes_minus` |
| Sec. 3.2, Eqs. (4)–(10): Measure-theoretic posterior derivation (`paper.md:125–169`) | `SoleymaniSoftOutput.lean` | `total_prob_decision_decomp`, `bayes_correct_decision`, `correct_decision_bit_prob_eq`, `correct_decision_bit_prob_ne`, `bayes_wrong_decision`, `soleymaniAppPlus`, `soleymaniAppMinus`, `soleymani_app_from_measure` |
| Sec. 3.2, Eqs. (11)–(12): Soleymani extrinsic output (`paper.md:171–182`) | `SoleymaniSoftOutput.lean` | `pyndiahExtrinsic`, `soleymaniExtrinsic`, `pyndiahExtrinsic_soleymaniApp_eq`, `mul_soleymaniExtrinsic_eq`, `mul_soleymaniExtrinsic_pos`, `soleymaniExtrinsic_mul_bipolar`, `mul_soleymaniExtrinsic_strictMono_conf`, `mul_soleymaniExtrinsic_strictAnti_agreement` |
| Sec. 4.1, Figs. 5–6: GPCB linear code, rate & distance (`paper.md:186–206`) | `GPCBCode.lean` | `GPCBCoord`, `gpcbParityMatrix`, `gpcbEncoder`, `gpcbCode`, `mem_gpcbCode_iff_constituents`, `finrank_gpcbCode`, `card_gpcbCoord`, `linearCodeRate_gpcbCode`, `linearCodeRate_gpcbCode_indep`, `hammingNorm_gpcbEncoder`, `max_hammingMinDist_le_gpcbCode` |
| Sec. 4.1 & 5: Interleaver families (`paper.md:190,258,312`) | `GPCBCode.lean` | `blockInterleaver`, `cyclicInterleaver`, `diagonalInterleaver` |
| Sec. 4.1, Table 2: GPCB & BCH parameters (`paper.md:208–231`) | `GPCBCode.lean` | `table2_gpcb_parameters`, `bch_63_51_5_parameters`, `bch_127_106_7_parameters`, `bch_255_215_11_parameters`, `gpcbCodewordLen_bch63_51_M200_ne_14000`, `not_exists_binary_linearCode_63_51_7` |
| Sec. 4.2, Fig. 7: Pyndiah–Soleymani iterative turbo decoder (`paper.md:233–245`) | `IterativeDecoding.lean` | `ComponentSIHODecoder`, `boundedDistSIHO`, `boundedDistSIHO_equivariant`, `componentSISOExtrinsic`, `gpcbHalfIter1`, `gpcbHalfIter2`, `gpcbTurboStep`, `gpcbTurboExtrinsic`, `gpcbTurboSoftOutput`, `gpcbTurboHardDecision`, `gpcbTurboSoftOutput_zero_conf`, `gpcbTurbo_reinforces_correct`, `gpcbTurbo_codeword_equivariant`, `gpcbTurbo_hammingDist_invariant` |

Each module also includes an unconditional non-degenerate intended-domain witness theorem (`componentDecoder_nonvacuity_witness`, `soleymaniSoftOutput_nonvacuity_witness`, `gpcbCode_hamming74_nonvacuity_witness`, and `iterativeDecoding_hamming74_nonvacuity_witness`).

## Formalization Notes

1. **Table 2 codeword length for `BCH(63, 51)` at `M = 200` (`paper.md:216`, `arXiv:1211.2960`):** Table 2 prints `GPCB-BCH(14000, 10200)`, whereas the paper's GPCB length formula `L = M · (n₁ + n₂ - k)` (`paper.md:205`) evaluates to `200 · (63 + 63 - 51) = 15000` (with information length `N = 200 · 51 = 10200`). This arithmetic discrepancy is formally recorded in `Papers.arxiv_1211_2960.gpcbCodewordLen_bch63_51_M200_ne_14000`, while `table2_gpcb_parameters` verifies the repaired entry `(15000, 10200)` alongside all other entries of Table 2 and the `M = 50` entry `(3750, 2550)` from Section 5.1.
2. **Table 2 minimum distance label for `BCH(63, 51)` (`paper.md:213` vs. Fig. 4 at `paper.md:77`, `arXiv:1211.2960`):** Table 2 lists the component code as `BCH(63, 51, 7)`, whereas Fig. 4 (`paper.md:77`) gives `BCH(63, 51, 5)`. By the Hamming sphere-packing bound (`TauCeti.sphere_packing_bound`), `2^51 · V_2(63, 3) = 2^51 · 41728 > 2^63`, so no binary linear `[63, 51]` code has minimum Hamming distance `≥ 7`. This is formally proved in `Papers.arxiv_1211_2960.not_exists_binary_linearCode_63_51_7`, and `Papers.arxiv_1211_2960.bch_63_51_5_parameters` establishes `51 ≤ finrank` and `5 ≤ d_min < 7` for `TauCeti.binaryBCHCode` at `m = 6, t = 2`.
3. **Conditional-probability notation in Equations (5) and (8) (`paper.md:132,152`, `arXiv:1211.2960`):** In the source preprint, the conditioning bars are omitted in `P(x_j = ±1, D = X, R) · P(D = X, R)` and `P(x_j = ±1, D ≠ X, R) · P(D ≠ X | R)` where the surrounding text explicitly applies Bayes' rule given `R`. In `SoleymaniSoftOutput.lean` (`bayes_correct_decision`, `bayes_wrong_decision`, `soleymani_app_from_measure`), these steps are formalized using conditional probability `ProbabilityTheory.cond`.

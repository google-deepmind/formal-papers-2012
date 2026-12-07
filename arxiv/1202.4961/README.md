# Strongly Universal String Hashing Is Fast (`arXiv:1202.4961`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, theorems, propositions,
optimization equations, carry-less / Barrett reduction results, and counterexamples in Daniel
Lemire and Owen Kaser, *"Strongly universal string hashing is fast"* (`arXiv:1202.4961`).

## Source & Attribution

- **Title**: *Strongly universal string hashing is fast*
- **Author(s)**: Daniel Lemire, Owen Kaser
- **Copyright**: Copyright © 2012 Daniel Lemire, Owen Kaser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1202.4961 (`arXiv:1202.4961`); DOI: https://doi.org/10.1093/comjnl/bxt070
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical content of `main.tex`
(Sections 1–4, Section 5.5, and the algebraic identities underlying Appendices A–B). Empirical CPU
throughput benchmarks, microarchitectural discussions, and benchmark plots (Sections 5.1–5.4,
Section 6, and missing plot figures) are empirical measurements rather than mathematical claims and
are outside formalization scope.

### Upstream Carriers Reused

- `CslibFrontier.Probability.PairwiseIndependentHash` (`Cslib.Probability.IsPairwiseIndependentHash`) — strongly universal (`2`-independent) hash families.
- `CslibFrontier.Probability.HashFamily` (`Cslib.Probability.IsUniversalHash`) and `CslibFrontier.Probability.UniversalHash` (`Cslib.Probability.IsTwoUniversal`) — universal hash families.
- `CslibFrontier.Foundations.Data.BitString.{Basic,Binary}` (`Cslib.BitString.equivFin`) — bit-string projections.
- `CslibFrontier.Foundations.FieldTheory.Finite.{BinaryField,Trinomial}` (`Cslib.polyOfCode`, `Cslib.clmul`) — binary polynomial coding and carry-less multiplication over `GF(2)[X]`.

### Module Structure

- `Papers/arxiv_1202_4961.lean` — root entry point re-exporting all submodules.
- `Papers/arxiv_1202_4961/Basic.lean` — Section 1 universality properties and counterexamples,
  Stinson's lower bound on strongly universal families, and Section 2 finite-field **Multilinear**,
  **Multilinear-HM** (Equation 1), variable-length counterexample and repair, and characteristic-2
  squaring failure.
- `Papers/arxiv_1202_4961/AlmostInvertible.lean` — Proposition 1
  and Example 1 (`((6 * x + 10) % 64) / 4 = 5` has solutions `{2, 23, 34, 55}`).
- `Papers/arxiv_1202_4961/Multilinear.lean` — Theorem 1 for
  integer **Multilinear** (fixed-length, variable-length, and append-1), Dietzfelbinger's scheme,
  **Multilinear 2-by-2**, and fixed-length **Multilinear-HM** (even and odd length).
- `Papers/arxiv_1202_4961/Counterexamples.lean` — disproof and sharp repairs for literal
  variable-length **Multilinear-HM**, Section 3 falsification of the folklore XOR scheme
  (`576 / 4096 > 1 / 8`), and Section 5.5 non-uniformity and LSB-collision analysis of NH.
- `Papers/arxiv_1202_4961/WordSizeOptimization.lean` — Section 3.2 word-size optimization,
  Equations (2) and (3), asymptotic convergence of Stinson's random-bit ratio to `1`, and the
  `z = 32, a = 3 / 2` minimizer `62`.
- `Papers/arxiv_1202_4961/Carryless.lean` — Section 4 carry-less multiplication and binary-field
  Barrett reduction, **GF Multilinear** (Equation 4), **GF Multilinear-HM**, random-bit comparison,
  Appendix B 32-bit Barrett polynomial properties, and a concrete irreducible Barrett witness.

## Formalization Notes

### Variable-Length `Multilinear-HM` (`arXiv:1202.4961`, `main.tex:171-174`, `main.tex:310-316`, `main.tex:321-322`)

Both Section 2 (`main.tex:171-174`, Equation 1) and Theorem 1 (`\label{thm:multilinearisstrong}`,
`main.tex:310-316`) state that **Multilinear-HM** is strongly universal over variable-length
strings not ending with zero, and the proof (`main.tex:321-322`) justifies the variable-length case
by padding the shorter string with zeros without changing its hash value.

Unlike **Multilinear** (where multiplying by a padded zero character yields `m_{i+1} * 0 = 0`),
padding a string with `(0, 0)` in **Multilinear-HM** introduces an additional nonzero random
product `(m_{2i} + 0)(m_{2i+1} + 0) = m_{2i} m_{2i+1}`. Consequently, when the hash sums only up
to `⌈|s| / 2⌉` pairs (as in the literal formula and Appendix A's loop stopping at `endp`), the
variable-length family fails strong universality (and over finite fields fails even `2`-universality)
on the distinct non-zero-ending strings `[0, 1]` and `[0, 1, 0, 1]`:

- **Finite-field disproofs (`Basic.lean`)**:
  - `Papers.arxiv_1202_4961.not_isTwoUniversal_fieldMultilinearHMVar`: for every finite field `F`
    and `2 ≤ N`, the collision probability of `[0, 1]` and `[0, 1, 0, 1]` is
    `(2|F| - 1) / |F|² > 1 / |F|`.
  - `Papers.arxiv_1202_4961.not_isPairwiseIndependentHash_fieldMultilinearHMVar`: corollary
    refuting strong universality over every finite field `F`.
- **Integer-arithmetic disproofs (`Counterexamples.lean`)**:
  - `Papers.arxiv_1202_4961.not_isPairwiseIndependentHash_multilinearHMVarHash`: for every
    nontrivial bit-width `1 ≤ L ≤ K` and every `2 ≤ N`, the joint probability at `(0, 0)` on
    `[0, 1]` and `[0, 1, 0, 1]` strictly exceeds `2 ^ (-2 * (K + 1 - L))`.
  - `Papers.arxiv_1202_4961.multilinearHMVarHash_counterexample_K2_L2`: concrete witness at
    `K = 2, L = 2`, where the joint `(0, 0)` count is `20 / 64 = 5 / 16 ≠ 1 / 4`.

Fixed-length **Multilinear-HM** (both even length `2k` and odd length `2k + 1` padded with one
zero) is strongly universal as claimed (`isPairwiseIndependentHash_fieldMultilinearHM`,
`isPairwiseIndependentHash_multilinearHMHash`, `isPairwiseIndependentHash_multilinearHMOddHash`,
`isPairwiseIndependentHash_gfMultilinearHMHash`). We also formalize sharp variable-length repairs:

- **Fixed-length zero-padding repair**: zero-padding every variable-length string of length at most
  `2N` (not ending with `0`) to the common even length `2N` before summing all `N` pairs restores
  strong universality over every finite field
  (`Papers.arxiv_1202_4961.isPairwiseIndependentHash_fieldMultilinearHMPadded`) and over
  `ℤ / 2^K ℤ` (`Papers.arxiv_1202_4961.isPairwiseIndependentHash_multilinearHMPaddedHash`).
- **Length-keyed variable-length repair**: keeping the literal sum up to `⌈|s| / 2⌉` and adding one
  length term `m_len * |s|` restores strong universality over `ℤ / 2^K ℤ` whenever `2N < 2^L`
  (`Papers.arxiv_1202_4961.isPairwiseIndependentHash_multilinearHMLengthKeyedHash`).

## Claim-by-Claim Mapping

| Paper Reference | Formalized Declaration (`Papers.arxiv_1202_4961.*`) | Module |
|---|---|---|
| §1 Bit-subset / LSB preservation (`main.tex:87-97`) | `isPairwiseIndependentHash_restrictBits`, `isPairwiseIndependentHash_lowBits` | `Basic.lean` |
| §1 Universal-not-uniform example (`main.tex:103-105`) | `isTwoUniversal_introNonUniformFamily`, `not_isPairwiseIndependentHash_introNonUniformFamily` | `Basic.lean` |
| §1 Universal-LSB-failure example (`main.tex:105-108`) | `isTwoUniversal_introIdentityFamily`, `not_isUniversalHash_introIdentityFamily_lowBits` | `Basic.lean` |
| §2 / §3.2 Stinson lower bound (`main.tex:162-163, 548`) | `stinson_lower_bound` | `Basic.lean` |
| §2 Finite-field Multilinear (`main.tex:152-166`) | `isPairwiseIndependentHash_fieldMultilinear`, `isPairwiseIndependentHash_fieldMultilinearVar`, `isPairwiseIndependentHash_fieldMultilinearVar_appendOne` | `Basic.lean` |
| §2 Eq. (1) Multilinear-HM (`main.tex:169-174`) | `isPairwiseIndependentHash_fieldMultilinearHM`, `isPairwiseIndependentHash_fieldMultilinearHMOdd`, `not_isTwoUniversal_fieldMultilinearHMVar`, `isPairwiseIndependentHash_fieldMultilinearHMPadded` | `Basic.lean` |
| §2 Char-2 squaring failure (`main.tex:179-186`) | `fieldSquareHash_eq_add_sum_sq`, `fieldSquareHash_swap_eq`, `not_isUniversalHash_fieldSquareHash` | `Basic.lean` |
| §3 Proposition 1 | `card_filter_almostInvertible`, `card_filter_almostInvertible_of_trailingZeros_le` | `AlmostInvertible.lean` |
| §3 Example 1 (`main.tex:281-299`) | `example_almostInvertible_sols`, `example_almostInvertible_card` | `AlmostInvertible.lean` |
| §3 Theorem 1 Multilinear | `isPairwiseIndependentHash_multilinearHash`, `isPairwiseIndependentHash_multilinearVarHash`, `isPairwiseIndependentHash_multilinearVarHash_appendOne` | `Multilinear.lean` |
| §3 Dietzfelbinger & 2-by-2 (`main.tex:380-413`) | `isPairwiseIndependentHash_dietzfelbingerHash`, `isPairwiseIndependentHash_multilinearTwoByTwoHash` | `Multilinear.lean` |
| §3 Theorem 1 Multilinear-HM | `isPairwiseIndependentHash_multilinearHMHash`, `isPairwiseIndependentHash_multilinearHMOddHash` | `Multilinear.lean` |
| §3 Variable-length Multilinear-HM disproof & repairs | `not_isPairwiseIndependentHash_multilinearHMVarHash`, `multilinearHMVarHash_counterexample_K2_L2`, `isPairwiseIndependentHash_multilinearHMPaddedHash`, `isPairwiseIndependentHash_multilinearHMLengthKeyedHash` | `Counterexamples.lean` |
| §3 Folklore XOR counterexample (`main.tex:415-426`) | `folkloreXorHash_K6_L3_collision_card`, `not_isTwoUniversal_folkloreXorHash_K6_L3` | `Counterexamples.lean` |
| §3.2 Eq. (2) Random-bit minimization (`main.tex:546-581`) | `randBitsCount_le_randBitsUpper`, `randBitsUpper_min_le`, `randBitsUpper_eq_min_iff`, `stinsonRatio_tendsto_one` | `WordSizeOptimization.lean` |
| §3.2 Eq. (3) Cost-model minimization (`main.tex:603-626`) | `hasDerivAt_costModel`, `costModel_strictAntiOn`, `costModel_strictMonoOn`, `costModel_min_le`, `costModel_eq_min_iff`, `costModel_example_z32_a3div2` | `WordSizeOptimization.lean` |
| §4 Barrett reduction & Appendix B (`main.tex:685-696, 1233`) | `polyOfCode_barrettReduce`, `barrettReduce_eq_shift_and`, `polyOfCode_appendixBPolyCode`, `natDegree_appendixBPolyCode`, `barrettCond_appendixBPolyCode` | `Carryless.lean` |
| §4 Eq. (4) GF Multilinear & GF Multilinear-HM (`main.tex:670-713`) | `gfMultilinearRaw_lt_two_pow_sub_one`, `isPairwiseIndependentHash_gfMultilinearHash`, `isPairwiseIndependentHash_gfMultilinearVarHash`, `isPairwiseIndependentHash_gfMultilinearHMHash`, `isPairwiseIndependentHash_gfMultilinearHMOddHash`, `carryless_randBits_lt_multilinear`, `irreducible_barrett_witness_L3` | `Carryless.lean` |
| §5.5 NH non-uniformity & LSB collisions (`main.tex:1063-1070`) | `nhHash_zero_card`, `not_isPairwiseIndependentHash_nhHash`, `nhHash_lsb_collision_iff_L6`, `nhHash_lsb_collision_pairs_L6`, `not_isUniversalHash_nhHash_lsb` | `Counterexamples.lean` |

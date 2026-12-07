# Comparison of Bucket Sort and RADIX Sort (`arXiv:1206.3511`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Comparison of Bucket Sort and RADIX Sort*
- **Author(s)**: Panu Horsmalahti
- **Copyright**: Copyright © 2012 Panu Horsmalahti (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1206.3511 (`arXiv:1206.3511v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the sorting-algorithm theory in Section 2 (*Sorting Algorithm Theory*,
`main.tex:78-245`) and the corresponding theoretical comparisons in Sections 1, 3, and 4 of Panu
Horsmalahti's *Comparison of Bucket Sort and RADIX Sort* (`arXiv:1206.3511`), proved in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, algorithms, loop invariants, correctness and stability theorems, exact step
counts, asymptotic complexity bounds, and cross-algorithm comparisons in Section 2 are formalized
and proved without `sorry`. The empirical C++ runtime and memory benchmarks in Section 3
(`main.tex:246-350`, Tables 1–2 and Figures 5–6) are hardware measurements outside the scope of
formal proof; their theoretical explanations (linear time of bucket sort on already-sorted inputs,
input-order invariance and range monotonicity of RADIX sort, and linear insertion-sort cost on
equal-key buckets) are proved mathematically in `Comparison.lean`, `BucketSort.lean`, and
`RadixSort.lean`.

## Module Structure

- `Papers/arxiv_1206_3511.lean`: Root re-export module for `Papers.arxiv_1206_3511`.
- `Papers/arxiv_1206_3511/Asymptotics.lean`: Definitions 1–3 (`O`, `Ω`, `Θ`), Mathlib
  `Asymptotics.IsBigO` / `Asymptotics.IsTheta` equivalences, general correctness and stability
  specifications (`IsSortingAlgo`, `IsStableSort`, uniqueness and lexicographic composition),
  and the `Ω(n log₂ n)` comparison-based sorting lower bound via
  `Cslib.Query.IsSort.lowerBound_infinite`.
- `Papers/arxiv_1206_3511/InsertionSort.lean`: Algorithm 1 (`INSERTION-SORT`, `main.tex:133-150`)
  modeled in `Cslib.Algorithms.Lean.TimeM`, correctness, stability, agreement with Mathlib's
  `List.insertionSort`, exact step identity `(n - 1) + inversionCount`, `O(n²)` / `Θ(n²)` worst
  case, `Ω(n)` / `Θ(n)` best case on sorted inputs, and recall of `Cslib.Query.insertionSort`.
- `Papers/arxiv_1206_3511/BucketSort.lean`: Algorithm 2 (`BUCKET-SORT`, `main.tex:158-175`),
  boundary analysis of `bucketIndex`, generic monotone bucket sort stability, linear
  sum-of-squares `Θ(n)` criterion (`main.tex:180`), exact uniform average-case identity
  `∑_f ∑_b |f⁻¹(b)|² = (2n - 1) n^n` giving `Θ(n)` average time, `Θ(n)` deterministic time on
  already-sorted inputs, `Θ(n²)` worst case, and `Θ(n + r)` direct-address bucket sort.
- `Papers/arxiv_1206_3511/CountingSort.lean`: Algorithm 3 (`COUNTING-SORT`, `main.tex:192-217`),
  all four loops in `TimeM ℕ`, verified loop invariants (`main.tex:189`), correctness and
  stability bridged directly to `CslibFrontier.Algorithms.Sorting.Counting`, and exact `Θ(n + k)`
  complexity (`main.tex:243`).
- `Papers/arxiv_1206_3511/RadixSort.lean`: Algorithm 4 (`RADIX-SORT`, `main.tex:229-240`),
  generic base-`k` LSD stability and correctness, counting-sort instantiation with exact
  `Θ(d(n + k))` input-order-invariant time (`main.tex:119, 243`), range monotonicity, multi-field
  `DateRecord` chronological sorting (`main.tex:222`), and base-2 bridge to
  `CslibFrontier.Algorithms.WordRAM.RadixSort`.
- `Papers/arxiv_1206_3511/Comparison.lean`: Cross-algorithm equivalence (`all_four_sorts_eq`),
  sorted-vs-reverse and equal-key bucket comparisons, and unconditional non-degenerate
  non-vacuity witnesses across all headline definitions and theorems.

## Upstream Libraries Reused

- **Mathlib**: `Asymptotics.IsBigO`, `Asymptotics.IsTheta`, `List.insertionSort`, `List.Perm`,
  `List.Pairwise`, `Nat.clog`, `Nat.log`, `Real.logb`.
- **Cslib**: `Cslib.Algorithms.Lean.TimeM`, `Cslib.Query.IsSort.lowerBound_infinite`,
  `Cslib.Query.insertionSort`, `Cslib.Query.insertionSort_isSort`,
  `Cslib.Query.insertionSort_upperBound`.
- **CslibFrontier**: `Cslib.CostIsBigO`, `Cslib.Algorithms.CountingSort.{position, count_lt_succ,
  sum_count_eq_count_lt, position_lt, position_lt_same, position_lt_key, position_injective,
  position_bijective}`, `Cslib.Algorithms.WordRAM.RadixSort.{digit, partition, passes, exec}`.

## Formalization Notes

During formalization of `arXiv:1206.3511` (`main.tex`), four
statement discrepancies in the compiled preprint required clarification or repair; each is
accompanied by a compiling witness or counterexample under standard Lean axioms:

1. **Omitted positivity `c > 0` in Definition 2 (`main.tex:99-102`)**:
   Whereas Definition 1 (`main.tex:91-94`) explicitly requires `c > 0`,
   Definition 2 writes "there exist constant `c, N` such that `f(n) ≥ c g(n)` for all `n ≥ N`"
   without requiring `c > 0`. Taking `c = 0` makes the literal wording hold for every nonnegative
   `f` and arbitrary `g` (witnessed by `Papers.arxiv_1206_3511.isBigOmegaLiteral_of_nonneg` and
   `Papers.arxiv_1206_3511.isBigOmegaLiteral_one_sq`). Adding the standard condition `c > 0`
   in `Papers.arxiv_1206_3511.IsBigOmega` restores equivalence with `g = O(f)`
   (`isBigOmega_iff_isBigO`, `isBigOmega_iff_mathlib`) and rules out `1 = Ω(n²)`
   (`not_isBigOmega_one_sq`).

2. **Lower-bound notation typo (`main.tex:115`)**:
   Line 115 states that comparison-based sorting algorithms have "a lower bound of `O(n log n)`",
   where `Ω(n log n)` is intended (as in Section 2.1's description of `Ω`-notation and the cited
   reference). `Papers.arxiv_1206_3511.clog_factorial_isBigOmega_n_log_n` and
   `Papers.arxiv_1206_3511.comparison_sort_lower_bound_omega` formalize the sharp `Ω(n log₂ n)`
   lower bound via `Cslib.Query.IsSort.lowerBound_infinite`.

3. **Inclusive upper endpoint `A[i] = M` in Algorithm 2 (`main.tex:156, 165-170`)**:
   Section 2.3 states that each integer lies "between `0` and `M`" and places `A[i]` into bucket
   `B[n · A[i] / M]`, then sorts and concatenates `B[0], ..., B[n - 1]`. When `A[i] = M` (`M > 0`),
   the bucket index equals `n ∉ {0, ..., n - 1}`, dropping `M` from the output (witnessed by
   `Papers.arxiv_1206_3511.bucketSort_inclusive_upper_bound_omits_max` and
   `Papers.arxiv_1206_3511.bucketSort_inclusive_upper_bound_example`). Replacing the inclusive
   bound by the strict bound `0 ≤ key a < M` (equivalently dividing by `M + 1` for inclusive
   `0 .. M`) ensures every index lies in `0 .. n - 1` (`bucketIndex_lt`) and gives full
   correctness and stability (`bucketSortAlg_correct_and_stable`).

4. **Bucket-sort average-case vs. worst-case complexity (`main.tex:119` vs. `main.tex:154-183`)**:
   Line 119 states that "Normal bucket sort has time complexity of `Θ(n + r)` ... The average time
   complexity is the same as the worst case for both algorithms." For the `r`-bucket direct-address
   variant (`directBucketSortM`), both average-case and worst-case time are indeed `Θ(n + r)`
   (`directBucketSortM_isBigTheta`). However, for Algorithm 2 (`bucketSortAlgM`, which uses `n`
   buckets and insertion sort per bucket), the uniform average-case complexity is `Θ(n)`
   (`sum_sq_bucket_sizes_uniform`, `bucketSort_uniform_expected_bound_isBigTheta`), while the
   worst-case complexity is `Θ(n²)` and strictly not `O(n)`
   (`bucketSortAlgM_worstCase_isBigTheta_sq`, `bucketSortAlgM_worstCase_not_isBigO_linear`).
   For RADIX sort (`radixSortAlgM`), best-case, average-case, and worst-case complexities all
   coincide at `Θ(d(n + k))` (`radixSortAlgM_isBigTheta`, `radixSortAlgM_time_eq_of_length_eq`).

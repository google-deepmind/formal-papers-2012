module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panu Horsmalahti, "Comparison of Bucket
   Sort and RADIX Sort", arXiv:1206.3511, https://arxiv.org/abs/1206.3511. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1206_3511.BucketSort
public import Papers.arxiv_1206_3511.RadixSort

import Mathlib.Tactic.Linarith

/-!
# Theoretical Comparison of Bucket Sort and RADIX Sort, and Non-Vacuity Witnesses

This module brings together the cross-algorithm theoretical comparison results of Panu
Horsmalahti, *Comparison of Bucket Sort and RADIX Sort* (`arXiv:1206.3511`, Sections 2–4) and
provides concrete, unconditional, non-degenerate joint-hypothesis non-vacuity witnesses for all
headline definitions and theorems:

- `all_four_sorts_eq`: on valid inputs, Algorithms 1–4 (`insertionSortAlg`, `bucketSortAlg`,
  `countingSortAlg`, `radixSortAlg`) and Mathlib's `List.insertionSort` produce the exact same
  output list by uniqueness of stable sorting.
- `bucket_vs_radix_sorted_input_contrast`: contrasts RADIX sort's complete input-order
  invariance (`main.tex:52, 74, 327, 363`) with Bucket sort's linear `Θ(n)` behavior on already-
  sorted inputs vs. `Θ(n²)` worst-case behavior on reverse-sorted colliding inputs.
- `equal_key_bucket_linear_time`: explains why a bucket containing many copies of the same value
  (such as `n / 3` repeated values in Test Case 6, `main.tex:262, 347`) incurs linear insertion-
  sort cost rather than quadratic cost.
- Concrete intended-domain non-vacuity witnesses for stability on key-value records with duplicate
  keys, chronological `DateRecord` sorting, asymptotic predicates, and `Cslib.Query.IsSort`.
-/

public section

namespace Papers.arxiv_1206_3511

/-! ## Cross-Algorithm Equivalence and Theoretical Comparison -/

/-- All four algorithms in Section 2 (`insertionSortAlg`, `bucketSortAlg`, `countingSortAlg`,
`radixSortAlg`) produce the exact same sorted list (and match Mathlib's `List.insertionSort`)
whenever their range hypotheses hold. -/
theorem all_four_sorts_eq {α : Type*} (key : α → ℕ) {M K k d : ℕ} (hk : 0 < k) {xs : List α}
    (hM : ∀ a ∈ xs, key a < M) (hK : ∀ a ∈ xs, key a ≤ K) (hR : ∀ a ∈ xs, key a < k ^ d) :
    insertionSortAlg key xs = bucketSortAlg key M xs ∧
      bucketSortAlg key M xs = countingSortAlg key K xs ∧
      countingSortAlg key K xs = radixSortAlg key k d xs ∧
      radixSortAlg key k d xs = List.insertionSort (fun a b ↦ key a ≤ key b) xs := by
  have hIns := insertionSortAlg_isStableSort key
  have hBkt := bucketSortAlg_correct_and_stable key M hM
  have hCnt := countingSortAlg_correct_and_stable key K hK
  have hRdx := radixSortAlg_correct_and_stable key hk d hR
  have h1 : insertionSortAlg key xs = bucketSortAlg key M xs :=
    eq_of_pairwise_of_filter_eq key (hIns.pairwise xs) hBkt.2.1 fun v ↦ by
      rw [hIns.filter_eq xs v, hBkt.2.2 v]
  have h2 : bucketSortAlg key M xs = countingSortAlg key K xs :=
    eq_of_pairwise_of_filter_eq key hBkt.2.1 hCnt.2.1 fun v ↦ by
      rw [hBkt.2.2 v, hCnt.2.2 v]
  have h3 : countingSortAlg key K xs = radixSortAlg key k d xs :=
    eq_of_pairwise_of_filter_eq key hCnt.2.1 hRdx.2.1 fun v ↦ by
      rw [hCnt.2.2 v, hRdx.2.2 v]
  have h4 : radixSortAlg key k d xs = List.insertionSort (fun a b ↦ key a ≤ key b) xs := by
    rw [← h3, ← h2, ← h1, insertionSortAlg_eq_mathlib]
  exact ⟨h1, h2, h3, h4⟩

/-- Theoretical contrast on sorted vs. reverse-sorted inputs (`main.tex:52, 74, 327, 363`):
for every `n ≥ 2`, `k ≥ 2`, and `d`:
1. RADIX sort takes the exact same number of steps on already-sorted `List.range n` and on
   reverse-sorted `(List.range n).reverse`;
2. Bucket sort (with range `M = n²`) runs in at most `4n` steps on already-sorted `List.range n`,
   whereas on reverse-sorted `(List.range n).reverse` it takes `3n + (n - 1) + n(n - 1)/2` steps. -/
theorem bucket_vs_radix_sorted_input_contrast (n k d : ℕ) (hn : 2 ≤ n) (hk : 0 < k) :
    (radixSortAlgM id k d (List.range n)).time =
        (radixSortAlgM id k d (List.range n).reverse).time ∧
      (bucketSortAlgM id (n ^ 2) (List.range n)).time ≤ 4 * n ∧
      (bucketSortAlgM id (n ^ 2) (List.range n).reverse).time =
        3 * n + (n - 1) + n * (n - 1) / 2 := by
  have hlen : (List.range n).length = (List.range n).reverse.length := by simp
  have hradix := radixSortAlgM_time_eq_of_length_eq id hk d hlen
  have hbound : ∀ a ∈ List.range n, id a < n ^ 2 := by
    intro a ha
    rw [List.mem_range] at ha
    have hlt : n < n ^ 2 := by nlinarith
    exact lt_trans ha hlt
  have hsorted : (List.range n).Pairwise (fun a b : ℕ ↦ id a ≤ id b) :=
    List.pairwise_lt_range.imp fun h ↦ h.le
  have hbucket_sorted := (bucketSortAlgM_time_of_sorted id (n ^ 2) hbound hsorted).2
  rw [List.length_range] at hbucket_sorted
  exact ⟨hradix, hbucket_sorted, bucketSortAlgM_worstCase_time n hn⟩

/-- Equal-key bucket linearity (`main.tex:262, 347`, Test Case 6): when a bucket consists of `m`
elements all sharing the same key `v`, Algorithm 1 insertion sort performs zero inner shifts and
finishes in `m - 1` steps rather than `Θ(m²)`. -/
theorem equal_key_bucket_linear_time {α : Type*} (key : α → ℕ) {bucket : List α} {v : ℕ}
    (hall : ∀ a ∈ bucket, key a = v) :
    (insertionSortAlgM key bucket).time = bucket.length - 1 :=
  insertionSortAlgM_time_of_all_eq key hall

/-! ## Concrete Non-Degenerate Non-Vacuity Witnesses -/

/-- Sample non-degenerate list of `(key, tag)` records with repeated keys (`5` and `23`), used
to witness correctness and stability of all four algorithms simultaneously. -/
def sampleTaggedRecords : List (ℕ × ℕ) :=
  [(23, 1), (5, 2), (23, 3), (12, 4), (5, 5)]

/-- Expected stable sorted output of `sampleTaggedRecords`, preserving `(5, 2)` before `(5, 5)`
and `(23, 1)` before `(23, 3)`. -/
def sampleTaggedRecordsSorted : List (ℕ × ℕ) :=
  [(5, 2), (5, 5), (12, 4), (23, 1), (23, 3)]

/-- Unconditional non-degenerate joint-hypothesis witness verifying that all four algorithms
(Insertion Sort, Bucket Sort with `M = 100`, Counting Sort with `k = 30`, and base-10 RADIX Sort
with `d = 2`) satisfy their domain hypotheses on `sampleTaggedRecords` and produce the exact
same stably sorted output `sampleTaggedRecordsSorted`. -/
theorem four_algorithms_nonvacuity_witness :
    insertionSortAlg Prod.fst sampleTaggedRecords = sampleTaggedRecordsSorted ∧
      bucketSortAlg Prod.fst 100 sampleTaggedRecords = sampleTaggedRecordsSorted ∧
      countingSortAlg Prod.fst 30 sampleTaggedRecords = sampleTaggedRecordsSorted ∧
      radixSortAlg Prod.fst 10 2 sampleTaggedRecords = sampleTaggedRecordsSorted := by
  have hM : ∀ a ∈ sampleTaggedRecords, a.1 < 100 := by decide
  have hK : ∀ a ∈ sampleTaggedRecords, a.1 ≤ 30 := by decide
  have hR : ∀ a ∈ sampleTaggedRecords, a.1 < 10 ^ 2 := by decide
  have ⟨h1, h2, h3, h4⟩ := all_four_sorts_eq Prod.fst (by decide : 0 < 10) hM hK hR
  have hmath : List.insertionSort (fun a b : ℕ × ℕ ↦ a.1 ≤ b.1) sampleTaggedRecords =
      sampleTaggedRecordsSorted := by
    simp [sampleTaggedRecords, sampleTaggedRecordsSorted]
  exact ⟨by rw [h1, h2, h3, h4, hmath], by rw [h2, h3, h4, hmath],
    by rw [h3, h4, hmath], by rw [h4, hmath]⟩

/-- Sample non-degenerate list of calendar records for multi-field radix sorting
(`main.tex:222`). -/
def sampleDateRecords : List DateRecord :=
  [⟨2012, 6, 15⟩, ⟨2011, 12, 31⟩, ⟨2012, 6, 3⟩, ⟨2012, 1, 20⟩]

/-- Expected chronologically sorted output for `sampleDateRecords`. -/
def sampleDateRecordsSorted : List DateRecord :=
  [⟨2011, 12, 31⟩, ⟨2012, 1, 20⟩, ⟨2012, 6, 3⟩, ⟨2012, 6, 15⟩]

/-- Concrete non-degenerate witness for multi-field `(year, month, day)` radix sorting
(`main.tex:222`). -/
theorem dateRecord_radixSort_nonvacuity_witness :
    IsStableSort DateRecord.lexKey
        (insertionSortAlg DateRecord.year ∘ insertionSortAlg DateRecord.month ∘
          insertionSortAlg DateRecord.day) ∧
      (insertionSortAlg DateRecord.year ∘ insertionSortAlg DateRecord.month ∘
          insertionSortAlg DateRecord.day) sampleDateRecords = sampleDateRecordsSorted := by
  refine ⟨dateRecord_radixSort_isStableSort _ _ _
    (insertionSortAlg_isStableSort DateRecord.day)
    (insertionSortAlg_isStableSort DateRecord.month)
    (insertionSortAlg_isStableSort DateRecord.year), ?_⟩
  simp only [Function.comp_apply, insertionSortAlg_eq_mathlib]
  simp [sampleDateRecords, sampleDateRecordsSorted]

/-- Concrete non-degenerate joint witness inhabiting `IsBigO`, `IsBigOmega`, `IsBigTheta`,
`IsStableSort`, and `Cslib.Query.IsSort` on intended-domain objects (`ℕ` and `List ℕ`). -/
theorem core_predicates_nonvacuity_witness :
    IsBigO (fun n : ℕ ↦ 2 * (n : ℝ) ^ 2) (fun n : ℕ ↦ (n : ℝ) ^ 2) ∧
      IsBigOmega (fun n : ℕ ↦ (Nat.clog 2 (Nat.factorial n) : ℝ))
        (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 (n : ℝ)) ∧
      IsBigTheta (fun n : ℕ ↦ ((insertionSortAlgM id (List.range n)).time : ℝ))
        (fun n : ℕ ↦ (n : ℝ)) ∧
      IsStableSort (id : ℕ → ℕ) (insertionSortAlg id) ∧
      Cslib.Query.IsSort (Cslib.Query.insertionSort (α := ℕ)) :=
  ⟨isBigO_two_mul_sq, clog_factorial_isBigOmega_n_log_n,
    insertionSortAlgM_bestCase_isBigTheta, insertionSortAlg_isStableSort id,
    Cslib.Query.insertionSort_isSort⟩

end Papers.arxiv_1206_3511

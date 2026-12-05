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

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_1206_3511.InsertionSort

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bucket Sort (Section 2.3, Algorithm 2)

This module formalizes Section 2.3 ("Bucket sort", `main.tex:154-183`, Algorithm 2
`\label{bucketalgo}`) and the bucket-sort complexity statements in Section 2.1 (`main.tex:117, 119`)
of Panu Horsmalahti, *Comparison of Bucket Sort and RADIX Sort* (`arXiv:1206.3511`):

- `bucketIndex n M a = n * a / M`: the bucket map from `main.tex:156, 165`, including a
  counterexample showing that an inclusive upper bound `a = M` sends elements to out-of-range
  bucket `n ∉ {0, ..., n - 1}`, and the sharp repair `a < M` (equivalently dividing by `M + 1`).
- `bucketSortWithM`: generic `m`-bucket sort parameterized by a monotone bucket map and an
  arbitrary per-bucket sorting subroutine, proving correctness and stability whenever the
  underlying sort is stable (`main.tex:117, 182`).
- `bucketSortAlgM`: Algorithm 2 (`m = n` buckets with `insertionSortAlgM` per bucket), proving:
  - correctness, stability, and exact step count;
  - `Θ(n)` time when buckets are equidistributed (`|B[b]| = 1`) or satisfy the linear
    sum-of-squares condition `∑ |B[b]|² ≤ K * n` (`main.tex:180`);
  - exact uniform average-case identity `∑_f ∑_b |f⁻¹(b)|² = (2n - 1) n^n`, yielding `Θ(n)`
    average-case running time (`main.tex:180`);
  - `Θ(n)` deterministic time on already-sorted inputs (`main.tex:52, 327`) and linear cost on
    equal-key buckets (`main.tex:347`);
  - `Θ(n²)` worst-case time when all elements collide in one bucket in reverse order, refuting the
    literal `main.tex:119` remark that average-case equals worst-case for Algorithm 2;
  - `directBucketSortM`: the `r`-bucket direct-address variant achieving exact `Θ(n + r)` time
    in both average and worst case (`main.tex:119`).
-/

public section

namespace Papers.arxiv_1206_3511

open Cslib.Algorithms.Lean Filter

/-! ## Bucket Index Map and Inclusive Upper-Bound Discrepancy (`main.tex:156, 165`) -/

/-- Bucket index formula `⌊n * a / M⌋` from `main.tex:156, 165`. -/
def bucketIndex (n M a : ℕ) : ℕ :=
  n * a / M

/-- When `0 < n` and `a < M` (strict upper bound), `bucketIndex n M a` lies in `0 .. n - 1`. -/
theorem bucketIndex_lt {n M a : ℕ} (hn : 0 < n) (ha : a < M) :
    bucketIndex n M a < n := by
  have hmul : n * a < M * n := by
    rw [Nat.mul_comm M n]
    exact Nat.mul_lt_mul_of_pos_left ha hn
  exact Nat.div_lt_of_lt_mul hmul

/-- `bucketIndex` is monotone in the integer key `a`. -/
theorem bucketIndex_mono (n M : ℕ) {a b : ℕ} (hab : a ≤ b) :
    bucketIndex n M a ≤ bucketIndex n M b :=
  Nat.div_le_div_right (Nat.mul_le_mul_left n hab)

/-- At the inclusive upper endpoint `a = M` (`0 < M`), `bucketIndex n M M = n`, which falls
outside the concatenated range `0 .. n - 1` (`main.tex:165, 170`). -/
theorem bucketIndex_self {n M : ℕ} (hM : 0 < M) :
    bucketIndex n M M = n :=
  Nat.mul_div_cancel n hM

/-- The `b`-th bucket extracted from `xs` in input order under bucket map `bucketOf`. -/
def bucketOfList {α : Type*} (bucketOf : α → ℕ) (xs : List α) (b : ℕ) : List α :=
  xs.filter (fun a ↦ decide (bucketOf a = b))

/-- Discrepancy witness for `main.tex:156, 165-170`: for any `M > 0` and any input list `xs`,
concatenating buckets `B[0], ..., B[n-1]` indexed by `n * a / M` never contains `M` because
`n * M / M = n ∉ {0, ..., n - 1}`. In particular, whenever `M ∈ xs`, `M` is dropped from the
output. -/
theorem bucketSort_inclusive_upper_bound_omits_max {M : ℕ} (hM : 0 < M) (xs : List ℕ) :
    M ∉ ((List.range xs.length).map (bucketOfList (bucketIndex xs.length M) xs)).flatten := by
  rw [List.mem_flatten]
  rintro ⟨l, hl, hMl⟩
  rw [List.mem_map] at hl
  rcases hl with ⟨b, hb, rfl⟩
  rw [List.mem_range] at hb
  simp only [bucketOfList, List.mem_filter, decide_eq_true_eq] at hMl
  rw [bucketIndex_self hM] at hMl
  omega

/-- Concrete counterexample for `main.tex:156, 165-170`: on `xs = [2, 10, 5]` with `M = 10`,
element `10` lies in `xs` yet is dropped when concatenating buckets `B[0], B[1], B[2]`. -/
theorem bucketSort_inclusive_upper_bound_example :
    10 ∈ ([2, 10, 5] : List ℕ) ∧
      10 ∉ ((List.range 3).map (bucketOfList (bucketIndex 3 10) [2, 10, 5])).flatten :=
  ⟨by simp, by
    simpa using bucketSort_inclusive_upper_bound_omits_max (M := 10) (by decide) [2, 10, 5]⟩

/-! ## Generic Bucket Sort (`bucketSortWithM`) -/

/-- Step-counted sorting and concatenation of a list of buckets. -/
def sortBucketsM {α : Type*} (subSort : List α → TimeM ℕ (List α)) :
    List (List α) → TimeM ℕ (List α)
  | [] => pure []
  | b :: bs => do
    let sb ← subSort b
    let rest ← sortBucketsM subSort bs
    pure (sb ++ rest)

/-- Generic `m`-bucket sort tracked in `TimeM ℕ`: charges `m + 2 * xs.length` for initializing
`m` buckets, distributing `n` elements in order, and concatenating the `n` sorted elements, plus
the exact `TimeM` cost of sorting each bucket with `subSort`. -/
def bucketSortWithM {α : Type*} (m : ℕ) (bucketOf : α → ℕ)
    (subSort : List α → TimeM ℕ (List α)) (xs : List α) : TimeM ℕ (List α) := do
  TimeM.tick (m + 2 * xs.length)
  sortBucketsM subSort ((List.range m).map (bucketOfList bucketOf xs))

/-- Pure output list of `bucketSortWithM`. -/
def bucketSortWith {α : Type*} (m : ℕ) (bucketOf : α → ℕ)
    (subSort : List α → List α) (xs : List α) : List α :=
  ((List.range m).map (fun b ↦ subSort (bucketOfList bucketOf xs b))).flatten

private theorem sortBucketsM_ret {α : Type*} (subSort : List α → TimeM ℕ (List α))
    (bs : List (List α)) :
    (sortBucketsM subSort bs).ret = (bs.map (fun b ↦ (subSort b).ret)).flatten := by
  induction bs with
  | nil => simp [sortBucketsM]
  | cons b rest ih =>
    simp [sortBucketsM, ih]

private theorem sortBucketsM_time {α : Type*} (subSort : List α → TimeM ℕ (List α))
    (bs : List (List α)) :
    (sortBucketsM subSort bs).time = (bs.map (fun b ↦ (subSort b).time)).sum := by
  induction bs with
  | nil => simp [sortBucketsM]
  | cons b rest ih =>
    simp [sortBucketsM, ih]

/-- Pure return value of `bucketSortWithM`. -/
theorem bucketSortWithM_ret {α : Type*} (m : ℕ) (bucketOf : α → ℕ)
    (subSort : List α → TimeM ℕ (List α)) (xs : List α) :
    (bucketSortWithM m bucketOf subSort xs).ret =
      bucketSortWith m bucketOf (fun b ↦ (subSort b).ret) xs := by
  simp [bucketSortWithM, bucketSortWith, sortBucketsM_ret, List.map_map, Function.comp_def]

private theorem list_sum_map_range (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ b ∈ Finset.range m, f b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

/-- Exact time formula for `bucketSortWithM`. -/
theorem bucketSortWithM_time {α : Type*} (m : ℕ) (bucketOf : α → ℕ)
    (subSort : List α → TimeM ℕ (List α)) (xs : List α) :
    (bucketSortWithM m bucketOf subSort xs).time =
      m + 2 * xs.length + ∑ b ∈ Finset.range m, (subSort (bucketOfList bucketOf xs b)).time := by
  simp only [bucketSortWithM, TimeM.time_bind, TimeM.time_tick, sortBucketsM_time, List.map_map,
    Function.comp_def]
  rw [list_sum_map_range]

private theorem buckets_flatten_perm {α : Type*} (m : ℕ) (bucketOf : α → ℕ) (xs : List α)
    (hbound : ∀ a ∈ xs, bucketOf a < m) :
    ((List.range m).map (bucketOfList bucketOf xs)).flatten.Perm xs := by
  induction m generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons a _ => exact absurd (hbound a List.mem_cons_self) (Nat.not_lt_zero _)
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton]
    let xsLt := xs.filter (fun a ↦ decide (bucketOf a < m))
    have hmap : (List.range m).map (bucketOfList bucketOf xs) =
        (List.range m).map (bucketOfList bucketOf xsLt) := by
      refine List.map_congr_left fun b hb ↦ ?_
      rw [List.mem_range] at hb
      simp only [bucketOfList, xsLt, List.filter_filter]
      congr 1
      funext a
      by_cases hab : bucketOf a = b <;> simp [hab, hb]
    rw [hmap]
    have hlt_perm : ((List.range m).map (bucketOfList bucketOf xsLt)).flatten.Perm xsLt := by
      refine ih xsLt fun a ha ↦ ?_
      simp only [xsLt, List.mem_filter, decide_eq_true_eq] at ha
      exact ha.2
    have hcomp : bucketOfList bucketOf xs m =
        xs.filter (fun a ↦ !decide (bucketOf a < m)) := by
      refine List.filter_congr fun a ha ↦ ?_
      have hlt := hbound a ha
      by_cases hm : bucketOf a = m
      · simp [hm]
      · have hltm : bucketOf a < m := by omega
        simp [hm, hltm]
    rw [hcomp]
    exact (hlt_perm.append_right _).trans (List.filter_append_perm _ xs)

private theorem perm_flatten_map {α : Type*} {bs : List (List α)} {f : List α → List α}
    (hf : ∀ b ∈ bs, (f b).Perm b) :
    (bs.map f).flatten.Perm bs.flatten := by
  induction bs with
  | nil => simp
  | cons b rest ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact (hf b List.mem_cons_self).append
      (ih fun b' hb' ↦ hf b' (List.mem_cons_of_mem b hb'))

/-- Permutation correctness of `bucketSortWith`. -/
theorem bucketSortWith_perm {α : Type*} (m : ℕ) (bucketOf : α → ℕ)
    (subSort : List α → List α) (hperm : ∀ l, (subSort l).Perm l)
    {xs : List α} (hbound : ∀ a ∈ xs, bucketOf a < m) :
    (bucketSortWith m bucketOf subSort xs).Perm xs := by
  unfold bucketSortWith
  have h1 : ((List.range m).map (fun b ↦ subSort (bucketOfList bucketOf xs b))).flatten.Perm
      ((List.range m).map (bucketOfList bucketOf xs)).flatten := by
    change ((List.range m).map (subSort ∘ bucketOfList bucketOf xs)).flatten.Perm _
    rw [← List.map_map]
    exact perm_flatten_map fun l _ ↦ hperm l
  exact h1.trans (buckets_flatten_perm m bucketOf xs hbound)

/-- Sortedness of `bucketSortWith` for any monotone bucket map and valid per-bucket sort. -/
theorem bucketSortWith_pairwise {α κ : Type*} [LinearOrder κ] (key : α → κ) (m : ℕ)
    (bucketOf : α → ℕ) (hmono : ∀ a b, key a ≤ key b → bucketOf a ≤ bucketOf b)
    (subSort : List α → List α) (hsort : IsSortingAlgo key subSort) (xs : List α) :
    (bucketSortWith m bucketOf subSort xs).Pairwise (fun a b ↦ key a ≤ key b) := by
  unfold bucketSortWith
  rw [List.pairwise_flatten]
  refine ⟨fun l hl ↦ ?_, ?_⟩
  · rw [List.mem_map] at hl
    rcases hl with ⟨b, _, rfl⟩
    exact hsort.pairwise _
  · rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {b₁ b₂} hlt x hx y hy ↦ ?_
    have hx' : x ∈ bucketOfList bucketOf xs b₁ := (hsort.perm _).mem_iff.mp hx
    have hy' : y ∈ bucketOfList bucketOf xs b₂ := (hsort.perm _).mem_iff.mp hy
    simp only [bucketOfList, List.mem_filter, decide_eq_true_eq] at hx' hy'
    by_contra hnot
    have hyx : key y ≤ key x := le_of_not_ge hnot
    have hbm := hmono y x hyx
    omega

/-- Stability of `bucketSortWith` (`main.tex:117, 182`): if the bucket map is monotone in `key`
and the per-bucket sort is stable, then bucket sort preserves the relative order of equal keys. -/
theorem bucketSortWith_filter {α κ : Type*} [LinearOrder κ] (key : α → κ) (m : ℕ)
    (bucketOf : α → ℕ) (hmono : ∀ a b, key a ≤ key b → bucketOf a ≤ bucketOf b)
    (subSort : List α → List α) (hstable : IsStableSort key subSort)
    {xs : List α} (hbound : ∀ a ∈ xs, bucketOf a < m) (k : κ) :
    (bucketSortWith m bucketOf subSort xs).filter (fun a ↦ decide (key a = k)) =
      xs.filter (fun a ↦ decide (key a = k)) := by
  unfold bucketSortWith
  rw [List.filter_flatten, List.map_map]
  have hstep : (fun b ↦ (subSort (bucketOfList bucketOf xs b)).filter
        (fun a ↦ decide (key a = k))) =
      (fun b ↦ (bucketOfList bucketOf xs b).filter (fun a ↦ decide (key a = k))) := by
    funext b
    exact hstable.filter_eq _ k
  change ((List.range m).map (fun b ↦ (subSort (bucketOfList bucketOf xs b)).filter
      (fun a ↦ decide (key a = k)))).flatten = _
  rw [hstep]
  by_cases hne : ∃ a₀ ∈ xs, key a₀ = k
  · rcases hne with ⟨a₀, ha₀, hka₀⟩
    set b₀ := bucketOf a₀
    have hb₀ : b₀ < m := hbound a₀ ha₀
    have hkey_b : ∀ a ∈ xs, key a = k → bucketOf a = b₀ := by
      intro a _ hka
      have h1 : key a ≤ key a₀ := by rw [hka, hka₀]
      have h2 : key a₀ ≤ key a := by rw [hka, hka₀]
      exact le_antisymm (hmono a a₀ h1) (hmono a₀ a h2)
    have hother : ∀ b : ℕ, b ≠ b₀ →
        (bucketOfList bucketOf xs b).filter (fun a ↦ decide (key a = k)) = [] := by
      intro b hne_b
      rw [List.filter_eq_nil_iff]
      intro a ha
      simp only [bucketOfList, List.mem_filter, decide_eq_true_eq] at ha ⊢
      intro hka
      exact hne_b (ha.2.symm.trans (hkey_b a ha.1 hka))
    have hself : (bucketOfList bucketOf xs b₀).filter (fun a ↦ decide (key a = k)) =
        xs.filter (fun a ↦ decide (key a = k)) := by
      simp only [bucketOfList, List.filter_filter]
      refine List.filter_congr fun a ha ↦ ?_
      by_cases hka : key a = k
      · simp [hka, hkey_b a ha hka]
      · simp [hka]
    have hsplit : List.range m =
        List.range b₀ ++ b₀ :: (List.range (m - b₀ - 1)).map (fun i ↦ b₀ + 1 + i) := by
      have hm : m = b₀ + 1 + (m - b₀ - 1) := by omega
      conv_lhs => rw [hm]
      rw [List.range_add, List.range_succ]
      simp [List.append_assoc]
    rw [hsplit, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, hself]
    have hleft : ((List.range b₀).map
        (fun b ↦ (bucketOfList bucketOf xs b).filter (fun a ↦ decide (key a = k)))).flatten =
          [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl
      rw [List.mem_map] at hl
      rcases hl with ⟨b, hb, rfl⟩
      rw [List.mem_range] at hb
      exact hother b (by omega)
    have hright : (((List.range (m - b₀ - 1)).map (fun i ↦ b₀ + 1 + i)).map
        (fun b ↦ (bucketOfList bucketOf xs b).filter (fun a ↦ decide (key a = k)))).flatten =
          [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl
      rw [List.mem_map] at hl
      rcases hl with ⟨b, hb, rfl⟩
      rw [List.mem_map] at hb
      rcases hb with ⟨i, _, rfl⟩
      exact hother (b₀ + 1 + i) (by omega)
    rw [hleft, hright, List.nil_append, List.append_nil]
  · push Not at hne
    have hxs : xs.filter (fun a ↦ decide (key a = k)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      simp [hne a ha]
    rw [hxs, List.flatten_eq_nil_iff]
    intro l hl
    rw [List.mem_map] at hl
    rcases hl with ⟨b, _, rfl⟩
    rw [List.filter_eq_nil_iff]
    intro a ha
    simp only [bucketOfList, List.mem_filter, decide_eq_true_eq] at ha ⊢
    exact hne a ha.1

/-! ## Algorithm 2: Bucket Sort with Insertion Sort (`main.tex:154-183`) -/

/-- Algorithm 2 (`BUCKET-SORT(A)`, `main.tex:158-175`): creates `n = xs.length` buckets indexed
by `n * key a / M`, sorts each bucket with Algorithm 1 (`insertionSortAlgM`), and concatenates
the buckets `B[0], ..., B[n-1]`. -/
def bucketSortAlgM {α : Type*} (key : α → ℕ) (M : ℕ) (xs : List α) : TimeM ℕ (List α) :=
  bucketSortWithM xs.length (fun a ↦ bucketIndex xs.length M (key a)) (insertionSortAlgM key) xs

/-- Pure output list of Algorithm 2 (`BUCKET-SORT`). -/
def bucketSortAlg {α : Type*} (key : α → ℕ) (M : ℕ) (xs : List α) : List α :=
  (bucketSortAlgM key M xs).ret

/-- Correctness and stability of Algorithm 2 (`BUCKET-SORT`, `main.tex:156-182`) for inputs
satisfying the sharp strict upper bound `∀ a ∈ xs, key a < M`. -/
theorem bucketSortAlg_correct_and_stable {α : Type*} (key : α → ℕ) (M : ℕ) {xs : List α}
    (hbound : ∀ a ∈ xs, key a < M) :
    (bucketSortAlg key M xs).Perm xs ∧
      (bucketSortAlg key M xs).Pairwise (fun a b ↦ key a ≤ key b) ∧
      ∀ k : ℕ, (bucketSortAlg key M xs).filter (fun a ↦ decide (key a = k)) =
        xs.filter (fun a ↦ decide (key a = k)) := by
  have hret : bucketSortAlg key M xs =
      bucketSortWith xs.length (fun a ↦ bucketIndex xs.length M (key a))
        (insertionSortAlg key) xs := by
    simpa [bucketSortAlg, bucketSortAlgM, insertionSortAlgM_ret] using
      bucketSortWithM_ret xs.length (fun a ↦ bucketIndex xs.length M (key a))
        (insertionSortAlgM key) xs
  rw [hret]
  have hidx : ∀ a ∈ xs, bucketIndex xs.length M (key a) < xs.length := by
    intro a ha
    have hpos : 0 < xs.length := List.length_pos_of_mem ha
    exact bucketIndex_lt hpos (hbound a ha)
  have hmono : ∀ a b : α, key a ≤ key b →
      bucketIndex xs.length M (key a) ≤ bucketIndex xs.length M (key b) :=
    fun _ _ hab ↦ bucketIndex_mono xs.length M hab
  have hstab := insertionSortAlg_isStableSort key
  exact ⟨bucketSortWith_perm _ _ _ hstab.perm hidx,
    bucketSortWith_pairwise key _ _ hmono _ hstab.isSortingAlgo xs,
    bucketSortWith_filter key _ _ hmono _ hstab hidx⟩

/-- Exact step count of Algorithm 2 (`BUCKET-SORT`). -/
theorem bucketSortAlgM_time_eq {α : Type*} (key : α → ℕ) (M : ℕ) (xs : List α) :
    (bucketSortAlgM key M xs).time =
      3 * xs.length +
        ∑ b ∈ Finset.range xs.length,
          (insertionSortAlgM key
            (bucketOfList (fun a ↦ bucketIndex xs.length M (key a)) xs b)).time := by
  have h := bucketSortWithM_time xs.length (fun a ↦ bucketIndex xs.length M (key a))
    (insertionSortAlgM key) xs
  simpa [bucketSortAlgM, show xs.length + 2 * xs.length = 3 * xs.length by omega] using h

/-- Lower and sum-of-squares upper bounds for Algorithm 2 (`main.tex:180`). -/
theorem bucketSortAlgM_time_bounds {α : Type*} (key : α → ℕ) (M : ℕ) (xs : List α) :
    3 * xs.length ≤ (bucketSortAlgM key M xs).time ∧
      (bucketSortAlgM key M xs).time ≤
        3 * xs.length +
          ∑ b ∈ Finset.range xs.length,
            (bucketOfList (fun a ↦ bucketIndex xs.length M (key a)) xs b).length ^ 2 := by
  rw [bucketSortAlgM_time_eq]
  refine ⟨Nat.le_add_right _ _, Nat.add_le_add_left ?_ _⟩
  exact Finset.sum_le_sum fun b _ ↦ insertionSortAlgM_time_le_sq key _

/-- Equidistributed case (`main.tex:180`): when each of the `n` buckets receives exactly `1`
element, Algorithm 2 runs in exact time `3 * n` (`Θ(n)`). -/
theorem bucketSortAlgM_time_of_equidistributed {α : Type*} (key : α → ℕ) (M : ℕ) (xs : List α)
    (hequi : ∀ b < xs.length,
      (bucketOfList (fun a ↦ bucketIndex xs.length M (key a)) xs b).length = 1) :
    (bucketSortAlgM key M xs).time = 3 * xs.length := by
  rw [bucketSortAlgM_time_eq]
  have hzero : ∑ b ∈ Finset.range xs.length,
      (insertionSortAlgM key
        (bucketOfList (fun a ↦ bucketIndex xs.length M (key a)) xs b)).time = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hlen := hequi b (Finset.mem_range.mp hb)
    cases hbucket : bucketOfList (fun a ↦ bucketIndex xs.length M (key a)) xs b with
    | nil => simp [hbucket] at hlen
    | cons x rest =>
      cases rest with
      | nil => exact insertionSortAlgM_time_singleton key x
      | cons _ _ => simp [hbucket] at hlen
  omega

/-- Linear sum-of-squares criterion (`main.tex:180`): for any family of inputs `xs n` of length
`n` whose sum of squared bucket sizes is bounded by `K * n`, Algorithm 2 runs in `Θ(n)` time. -/
theorem bucketSortAlgM_isBigTheta_of_sum_sq_linear {α : Type*} (key : α → ℕ) (M : ℕ → ℕ)
    (xs : ℕ → List α) (hlen : ∀ n, (xs n).length = n) (K : ℕ)
    (hsq : ∀ n, ∑ b ∈ Finset.range n,
      (bucketOfList (fun a ↦ bucketIndex n (M n) (key a)) (xs n) b).length ^ 2 ≤ K * n) :
    IsBigTheta (fun n : ℕ ↦ ((bucketSortAlgM key (M n) (xs n)).time : ℝ))
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine isBigTheta_of_bounds (c₁ := 3) (c₂ := (3 + K : ℕ)) (by positivity) (by positivity)
    (N := 0) (fun n _ ↦ ?_) (fun n _ ↦ ?_)
  · have hlo := (bucketSortAlgM_time_bounds key (M n) (xs n)).1
    rw [hlen n] at hlo
    exact_mod_cast hlo
  · have hhi := (bucketSortAlgM_time_bounds key (M n) (xs n)).2
    rw [hlen n] at hhi
    have hbound : (bucketSortAlgM key (M n) (xs n)).time ≤ (3 + K) * n := by
      have := hsq n
      calc
        (bucketSortAlgM key (M n) (xs n)).time
            ≤ 3 * n + ∑ b ∈ Finset.range n,
                (bucketOfList (fun a ↦ bucketIndex n (M n) (key a)) (xs n) b).length ^ 2 := hhi
        _ ≤ 3 * n + K * n := Nat.add_le_add_left this _
        _ = (3 + K) * n := by ring
    exact_mod_cast hbound

/-- Already-sorted speedup (`main.tex:52, 327`): if `xs` is already nondecreasing by `key`
(with `key < M`), every bucket is already sorted, so Algorithm 2 runs in deterministic linear
time `3n ≤ time ≤ 4n` regardless of bucket imbalance. -/
theorem bucketSortAlgM_time_of_sorted {α : Type*} (key : α → ℕ) (M : ℕ) {xs : List α}
    (hbound : ∀ a ∈ xs, key a < M) (hsorted : xs.Pairwise (fun a b ↦ key a ≤ key b)) :
    3 * xs.length ≤ (bucketSortAlgM key M xs).time ∧
      (bucketSortAlgM key M xs).time ≤ 4 * xs.length := by
  rw [bucketSortAlgM_time_eq]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have hsum_le : ∑ b ∈ Finset.range xs.length,
      (insertionSortAlgM key
        (bucketOfList (fun a ↦ bucketIndex xs.length M (key a)) xs b)).time ≤ xs.length := by
    have h1 : ∑ b ∈ Finset.range xs.length,
        (insertionSortAlgM key
          (bucketOfList (fun a ↦ bucketIndex xs.length M (key a)) xs b)).time ≤
        ∑ b ∈ Finset.range xs.length,
          (bucketOfList (fun a ↦ bucketIndex xs.length M (key a)) xs b).length := by
      refine Finset.sum_le_sum fun b _ ↦ ?_
      have hb_sorted : (bucketOfList (fun a ↦ bucketIndex xs.length M (key a)) xs b).Pairwise
          (fun a c ↦ key a ≤ key c) := hsorted.filter _
      rw [insertionSortAlgM_time_of_sorted key hb_sorted]
      exact Nat.sub_le _ 1
    have h2 : ∑ b ∈ Finset.range xs.length,
        (bucketOfList (fun a ↦ bucketIndex xs.length M (key a)) xs b).length = xs.length := by
      have hidx : ∀ a ∈ xs, bucketIndex xs.length M (key a) < xs.length :=
        fun a ha ↦ bucketIndex_lt (List.length_pos_of_mem ha) (hbound a ha)
      have hperm := buckets_flatten_perm xs.length (fun a ↦ bucketIndex xs.length M (key a)) xs hidx
      have hlen_eq := hperm.length_eq
      rw [List.length_flatten, List.map_map] at hlen_eq
      simpa only [Function.comp_def, list_sum_map_range] using hlen_eq
    omega
  omega

/-! ## Uniform Average-Case Complexity of Bucket Sort (`main.tex:180`, CLRS §8.4) -/

/-- Exact combinatorial identity for uniform bucket assignments: over all `n^n` assignments
`f : Fin n → Fin n` of `n` elements into `n` buckets (`n ≥ 1`), the sum of `∑_b |f⁻¹(b)|²`
equals `(2n - 1) * n^n`. Thus the expected sum of squared bucket sizes is `2n - 1 = Θ(n)`. -/
theorem sum_sq_bucket_sizes_uniform (n : ℕ) (hn : 0 < n) :
    ∑ f : Fin n → Fin n,
      ∑ b : Fin n, (Finset.univ.filter (fun i : Fin n ↦ f i = b)).card ^ 2 =
      (2 * n - 1) * n ^ n := by
  have hinner : ∀ f : Fin n → Fin n,
      ∑ b : Fin n, (Finset.univ.filter (fun i : Fin n ↦ f i = b)).card ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, if f i = f j then 1 else 0 := by
    intro f
    have hsq : ∀ b : Fin n, (Finset.univ.filter (fun i : Fin n ↦ f i = b)).card ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, if f i = b ∧ f j = b then 1 else 0 := by
      intro b
      rw [sq, Finset.card_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hi : f i = b <;> by_cases hj : f j = b <;> simp [hi, hj]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : f i = f j
    · simp only [hij, ↓reduceIte, and_self]
      simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hij
      · rfl
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hswap : (∑ i : Fin n, ∑ f : Fin n → Fin n, ∑ j : Fin n, if f i = f j then 1 else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        (Finset.univ.filter (fun f : Fin n → Fin n ↦ f i = f j)).card := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_filter]
  rw [hswap]
  have hpair : ∀ i j : Fin n,
      (Finset.univ.filter (fun f : Fin n → Fin n ↦ f i = f j)).card =
        if i = j then n ^ n else n ^ (n - 1) := by
    intro i j
    split_ifs with hij
    · subst hij
      simp
    · let e : {f : Fin n → Fin n // f i = f j} ≃ ({k : Fin n // k ≠ j} → Fin n) :=
        { toFun := fun f k ↦ f.1 k.1
          invFun := fun g ↦ ⟨fun k ↦ if hk : k = j then g ⟨i, hij⟩ else g ⟨k, hk⟩, by
            simp [hij]⟩
          left_inv := fun ⟨f, hf⟩ ↦ by
            ext k
            by_cases hk : k = j
            · subst hk
              simpa [hij] using congrArg Fin.val hf
            · simp [hk]
          right_inv := fun g ↦ by
            funext ⟨k, hk⟩
            simp [hk] }
      have hcard : (Finset.univ.filter (fun f : Fin n → Fin n ↦ f i = f j)).card =
          Fintype.card {f : Fin n → Fin n // f i = f j} := by
        rw [Fintype.card_subtype]
      rw [hcard, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
      have hsub : Fintype.card {k : Fin n // k ≠ j} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        simp
      rw [hsub]
  simp_rw [hpair]
  have hrow : ∀ i : Fin n, (∑ j : Fin n, if i = j then n ^ n else n ^ (n - 1)) =
      n ^ n + (n - 1) * n ^ (n - 1) := by
    intro i
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have h1 : (Finset.univ.filter (fun j : Fin n ↦ i = j)).card = 1 := by
      have : Finset.univ.filter (fun j : Fin n ↦ i = j) = {i} := by
        ext j
        simp [eq_comm]
      rw [this, Finset.card_singleton]
    have h2 : (Finset.univ.filter (fun j : Fin n ↦ ¬ i = j)).card = n - 1 := by
      have : Finset.univ.filter (fun j : Fin n ↦ ¬ i = j) = Finset.univ.erase i := by
        ext j
        simp [eq_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [h1, h2, one_mul]
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_add]
  have hpow : n * ((n - 1) * n ^ (n - 1)) = (n - 1) * n ^ n := by
    have hn_pow : n * n ^ (n - 1) = n ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    calc
      n * ((n - 1) * n ^ (n - 1)) = (n - 1) * (n * n ^ (n - 1)) := by ring
      _ = (n - 1) * n ^ n := by rw [hn_pow]
  rw [hpow, ← add_mul]
  congr 1
  omega

/-- Expected value of the Algorithm 2 upper-bound `3n + ∑_b |B[b]|²` over all `n^n` uniform
bucket assignments is `5n - 1 = Θ(n)` (`main.tex:180`, CLRS §8.4). -/
theorem bucketSort_uniform_expected_bound_isBigTheta :
    IsBigTheta
      (fun n : ℕ ↦
        if n = 0 then 0
        else 3 * (n : ℝ) +
          ((∑ f : Fin n → Fin n,
            ∑ b : Fin n, (Finset.univ.filter (fun i : Fin n ↦ f i = b)).card ^ 2 : ℕ) : ℝ) /
            ((n ^ n : ℕ) : ℝ))
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine isBigTheta_of_bounds (c₁ := 4) (c₂ := 5) (by positivity) (by positivity) (N := 1)
    (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · have hne : n ≠ 0 := by omega
    simp only [hne, ↓reduceIte, sum_sq_bucket_sizes_uniform n (by omega)]
    have hpow_pos : (0 : ℝ) < ((n ^ n : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_pos (by omega : 0 < n)
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ hpow_pos.ne', Nat.cast_sub (by omega)]
    push_cast
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · have hne : n ≠ 0 := by omega
    simp only [hne, ↓reduceIte, sum_sq_bucket_sizes_uniform n (by omega)]
    have hpow_pos : (0 : ℝ) < ((n ^ n : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_pos (by omega : 0 < n)
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ hpow_pos.ne', Nat.cast_sub (by omega)]
    push_cast
    linarith

/-! ## Worst-Case `Θ(n²)` vs. Direct-Address `Θ(n + r)` (`main.tex:119`) -/

/-- Worst-case input family for Algorithm 2: `(List.range n).reverse` with range `M = n²`
(`n ≥ 2`). Every element satisfies `a < n²` and hashes into bucket `0` (`n * a / n² = a / n = 0`),
forcing Algorithm 2 to execute `3n + (n - 1) + n(n - 1)/2` steps (`Θ(n²)`). -/
theorem bucketSortAlgM_worstCase_time (n : ℕ) (hn : 2 ≤ n) :
    (bucketSortAlgM id (n ^ 2) (List.range n).reverse).time =
      3 * n + (n - 1) + n * (n - 1) / 2 := by
  have hlen : (List.range n).reverse.length = n := by simp
  rw [bucketSortAlgM_time_eq, hlen]
  have hzero_idx : ∀ a ∈ (List.range n).reverse, bucketIndex n (n ^ 2) a = 0 := by
    intro a ha
    rw [List.mem_reverse, List.mem_range] at ha
    unfold bucketIndex
    rw [sq, Nat.mul_div_mul_left a n (by omega : 0 < n)]
    exact Nat.div_eq_of_lt ha
  have hb0 : bucketOfList (fun a ↦ bucketIndex n (n ^ 2) (id a)) (List.range n).reverse 0 =
      (List.range n).reverse := by
    unfold bucketOfList
    rw [List.filter_eq_self]
    intro a ha
    simpa [id_eq] using hzero_idx a ha
  have hb_pos : ∀ b : ℕ, 0 < b →
      bucketOfList (fun a ↦ bucketIndex n (n ^ 2) (id a)) (List.range n).reverse b = [] := by
    intro b hb
    unfold bucketOfList
    rw [List.filter_eq_nil_iff]
    intro a ha
    simp only [id_eq, decide_eq_true_eq]
    rw [hzero_idx a ha]
    exact hb.ne
  have hsum : ∑ b ∈ Finset.range n,
      (insertionSortAlgM id
        (bucketOfList (fun a ↦ bucketIndex n (n ^ 2) (id a)) (List.range n).reverse b)).time =
      (insertionSortAlgM id (List.range n).reverse).time := by
    rw [Finset.sum_eq_single 0]
    · rw [hb0]
    · intro b _ hb
      rw [hb_pos b (Nat.pos_of_ne_zero hb)]
      exact insertionSortAlgM_time_nil id
    · intro h0
      exact absurd (Finset.mem_range.mpr (by omega)) h0
  rw [hsum, insertionSortAlgM_time_eq, hlen, inversionCount_range_reverse]
  omega

/-- Discrepancy witness for `main.tex:119`: Algorithm 2's worst-case running time is `Θ(n²)`
and strictly NOT `O(n)`, whereas its uniform average-case running time is `Θ(n)`. -/
theorem bucketSortAlgM_worstCase_isBigTheta_sq :
    IsBigTheta (fun n : ℕ ↦ ((bucketSortAlgM id (n ^ 2) (List.range n).reverse).time : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine isBigTheta_of_bounds (c₁ := 1 / 4) (c₂ := 5) (by positivity) (by positivity) (N := 2)
    (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · rw [bucketSortAlgM_worstCase_time n hn]
    have hnat : n ^ 2 ≤ 4 * (3 * n + (n - 1) + n * (n - 1) / 2) := by
      have hdiv : n * (n - 1) ≤ 2 * (n * (n - 1) / 2) + 1 := by omega
      have hsq : n ^ 2 = n * n := sq n
      have hsub : n * (n - 1) + n = n * n := by
        cases n with
        | zero => omega
        | succ m => simp [Nat.mul_succ]
      omega
    have hreal : ((n ^ 2 : ℕ) : ℝ) ≤ (4 * (3 * n + (n - 1) + n * (n - 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal ⊢
    linarith
  · rw [bucketSortAlgM_worstCase_time n hn]
    have hnat : 3 * n + (n - 1) + n * (n - 1) / 2 ≤ 5 * n ^ 2 := by
      have hdiv : n * (n - 1) / 2 ≤ n ^ 2 := by
        have : n * (n - 1) ≤ n ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
        omega
      have hlin : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
      omega
    exact_mod_cast hnat

/-- Algorithm 2's worst-case running time is not `O(n)`, contrasting with its `Θ(n)` uniform
average-case bound (`main.tex:119, 180`). -/
theorem bucketSortAlgM_worstCase_not_isBigO_linear :
    ¬ IsBigO (fun n : ℕ ↦ ((bucketSortAlgM id (n ^ 2) (List.range n).reverse).time : ℝ))
      (fun n : ℕ ↦ (n : ℝ)) := by
  intro hO
  obtain ⟨c₁, hc₁, N₁, hlo⟩ :=
    isBigOmega_iff.mp (isBigTheta_iff_bigO_and_bigOmega.mp bucketSortAlgM_worstCase_isBigTheta_sq).2
  obtain ⟨c₂, hc₂, N₂, hhi⟩ := isBigO_iff.mp hO
  obtain ⟨m, hm⟩ := exists_nat_gt (max (max (N₁ : ℝ) (N₂ : ℝ)) (c₂ / c₁ + 1))
  have hm1 : N₁ ≤ m := by
    have : (N₁ : ℝ) < m := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hm
    exact_mod_cast this.le
  have hm2 : N₂ ≤ m := by
    have : (N₂ : ℝ) < m := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hm
    exact_mod_cast this.le
  have hm3 : c₂ / c₁ < m :=
    lt_of_lt_of_le (by linarith) (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hm))
  have hm_pos : (0 : ℝ) < m := lt_trans (by positivity) hm3
  have h1 := hlo m hm1
  have h2 := hhi m hm2
  have h3 : c₁ * (m : ℝ) ^ 2 ≤ c₂ * (m : ℝ) := h1.trans h2
  have h4 : c₂ < c₁ * (m : ℝ) := by
    have := mul_lt_mul_of_pos_left hm3 hc₁
    rwa [mul_div_cancel₀ _ hc₁.ne'] at this
  have h5 : c₂ * (m : ℝ) < c₁ * (m : ℝ) ^ 2 := by nlinarith [h4, hm_pos]
  exact not_le.mpr h5 h3

/-- Direct-address ("normal") `r`-bucket sort (`main.tex:119`): uses one bucket per integer key
in `0 .. r - 1` so every bucket contains only equal keys and requires no comparison sorting. -/
def directBucketSortM {α : Type*} (key : α → ℕ) (r : ℕ) (xs : List α) : TimeM ℕ (List α) :=
  bucketSortWithM r key pure xs

/-- Correctness and stability of direct-address `r`-bucket sort (`main.tex:119`). -/
theorem directBucketSort_correct_and_stable {α : Type*} (key : α → ℕ) (r : ℕ) {xs : List α}
    (hbound : ∀ a ∈ xs, key a < r) :
    (directBucketSortM key r xs).ret.Perm xs ∧
      (directBucketSortM key r xs).ret.Pairwise (fun a b ↦ key a ≤ key b) ∧
      ∀ k : ℕ, (directBucketSortM key r xs).ret.filter (fun a ↦ decide (key a = k)) =
        xs.filter (fun a ↦ decide (key a = k)) := by
  have hret : (directBucketSortM key r xs).ret = bucketSortWith r key id xs := by
    change (bucketSortWithM r key pure xs).ret = bucketSortWith r key (fun b ↦ b) xs
    simpa using bucketSortWithM_ret r key pure xs
  rw [hret]
  have hperm := bucketSortWith_perm r key id (fun l ↦ List.Perm.refl l) hbound
  have hpw : (bucketSortWith r key id xs).Pairwise (fun a b ↦ key a ≤ key b) := by
    unfold bucketSortWith
    rw [List.pairwise_flatten]
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · rw [List.mem_map] at hl
      rcases hl with ⟨b, _, rfl⟩
      rw [List.pairwise_iff_getElem]
      intro i j hi hj _
      have hi' := (List.mem_filter.mp (List.getElem_mem hi)).2
      have hj' := (List.mem_filter.mp (List.getElem_mem hj)).2
      simp only [decide_eq_true_eq] at hi' hj'
      rw [hi', hj']
    · rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp fun {b₁ b₂} hlt x hx y hy ↦ ?_
      simp only [id_eq, bucketOfList, List.mem_filter, decide_eq_true_eq] at hx hy
      omega
  have hstab : ∀ k : ℕ, (bucketSortWith r key id xs).filter (fun a ↦ decide (key a = k)) =
      xs.filter (fun a ↦ decide (key a = k)) := by
    intro k
    unfold bucketSortWith
    rw [List.filter_flatten, List.map_map]
    by_cases hk : k < r
    · have hsplit : List.range r =
          List.range k ++ k :: (List.range (r - k - 1)).map (fun i ↦ k + 1 + i) := by
        have hr : r = k + 1 + (r - k - 1) := by omega
        conv_lhs => rw [hr]
        rw [List.range_add, List.range_succ]
        simp [List.append_assoc]
      change ((List.range r).map (fun b ↦ (bucketOfList key xs b).filter
          (fun a ↦ decide (key a = k)))).flatten = _
      rw [hsplit, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]
      have hself : (bucketOfList key xs k).filter (fun a ↦ decide (key a = k)) =
          xs.filter (fun a ↦ decide (key a = k)) := by
        simp [bucketOfList, List.filter_filter]
      have hother : ∀ b : ℕ, b ≠ k →
          (bucketOfList key xs b).filter (fun a ↦ decide (key a = k)) = [] := by
        intro b hb
        rw [List.filter_eq_nil_iff]
        intro a ha
        simp only [bucketOfList, List.mem_filter, decide_eq_true_eq] at ha ⊢
        omega
      have hleft : ((List.range k).map (fun b ↦ (bucketOfList key xs b).filter
          (fun a ↦ decide (key a = k)))).flatten = [] := by
        rw [List.flatten_eq_nil_iff]
        intro l hl
        rw [List.mem_map] at hl
        rcases hl with ⟨b, hb, rfl⟩
        exact hother b (by rw [List.mem_range] at hb; omega)
      have hright : (((List.range (r - k - 1)).map (fun i ↦ k + 1 + i)).map
          (fun b ↦ (bucketOfList key xs b).filter (fun a ↦ decide (key a = k)))).flatten = [] := by
        rw [List.flatten_eq_nil_iff]
        intro l hl
        rw [List.mem_map] at hl
        rcases hl with ⟨b, hb, rfl⟩
        rw [List.mem_map] at hb
        rcases hb with ⟨i, _, rfl⟩
        exact hother (k + 1 + i) (by omega)
      rw [hself, hleft, hright, List.nil_append, List.append_nil]
    · have hxs : xs.filter (fun a ↦ decide (key a = k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        have := hbound a ha
        simp only [decide_eq_true_eq]
        omega
      rw [hxs, List.flatten_eq_nil_iff]
      intro l hl
      rw [List.mem_map] at hl
      rcases hl with ⟨b, _, rfl⟩
      dsimp only [Function.comp_def, id_eq]
      rw [List.filter_eq_nil_iff]
      intro a ha
      simp only [bucketOfList, List.mem_filter, decide_eq_true_eq] at ha ⊢
      have := hbound a ha.1
      omega
  exact ⟨hperm, hpw, hstab⟩

/-- Exact time of direct-address `r`-bucket sort (`main.tex:119`): `r + 2 * xs.length`,
independent of input order, giving `Θ(n + r)` in both worst case and average case. -/
theorem directBucketSortM_time_eq {α : Type*} (key : α → ℕ) (r : ℕ) (xs : List α) :
    (directBucketSortM key r xs).time = r + 2 * xs.length := by
  have h := bucketSortWithM_time r key pure xs
  simpa [directBucketSortM] using h

/-- Direct-address bucket sort achieves exact `Θ(n + r)` complexity along any sequence `(n_m, r_m)`
of input lengths and ranges (`main.tex:119`). -/
theorem directBucketSortM_isBigTheta {α : Type*} (key : α → ℕ) (r : ℕ → ℕ) (xs : ℕ → List α) :
    IsBigTheta (fun m : ℕ ↦ ((directBucketSortM key (r m) (xs m)).time : ℝ))
      (fun m : ℕ ↦ ((xs m).length : ℝ) + (r m : ℝ)) := by
  refine isBigTheta_of_bounds (c₁ := 1) (c₂ := 2) one_pos (by positivity) (N := 0)
    (fun m _ ↦ ?_) (fun m _ ↦ ?_)
  · rw [directBucketSortM_time_eq, one_mul]
    push_cast
    linarith
  · rw [directBucketSortM_time_eq]
    push_cast
    linarith

end Papers.arxiv_1206_3511

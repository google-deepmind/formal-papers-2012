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

public import Cslib.Algorithms.Lean.Query.Sort.Insertion.Lemmas
public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_1206_3511.Asymptotics

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Insertion Sort (Section 2.2, Algorithm 1)

This module formalizes Section 2.2 ("Insertion sort", `main.tex:123-150`, Algorithm 1
`\label{insertionsort}`) of Panu Horsmalahti, *Comparison of Bucket Sort and RADIX Sort*
(`arXiv:1206.3511`):

- `insertBackM`, `insertionSortLoopM`, and `insertionSortAlgM`: a step-counted `TimeM ℕ`
  implementation of Algorithm 1 scanning the already-sorted prefix right-to-left and shifting
  elements strictly greater than `key`.
- Correctness (`insertionSortAlg_isStableSort`), including permutation, sortedness, stability
  (`main.tex:130`), and exact agreement with Mathlib's `List.insertionSort`.
- Exact inversion-count runtime identity `(insertionSortAlgM key xs).time = (xs.length - 1) +
  inversionCount key xs`, yielding the `O(n²)` / `Θ(n²)` worst-case bound, the `Ω(n)` / `Θ(n)`
  best-case bound on already-sorted inputs (`main.tex:130`), linear time on equal-key inputs,
  and direct bridges to `Cslib.Query.insertionSort` and `Cslib.CostIsBigO`.
-/

public section

namespace Papers.arxiv_1206_3511

open Cslib.Algorithms.Lean Filter

/-! ## Algorithm 1 (`INSERTION-SORT(A)`, `main.tex:133-150`) -/

/-- Backward insertion step of Algorithm 1 (`main.tex:138-144`) on a reversed sorted prefix
`rev = A[0..j-1].reverse`: compares and shifts past elements strictly greater than `key x`
(1 tick per check) and stops immediately after the last element with `key b ≤ key x`. -/
def insertBackM {α κ : Type*} [LinearOrder κ] (key : α → κ) (x : α) :
    List α → TimeM ℕ (List α)
  | [] => do
    TimeM.tick 1
    pure [x]
  | b :: rest => do
    TimeM.tick 1
    if key x < key b then
      let rest' ← insertBackM key x rest
      pure (b :: rest')
    else
      pure (x :: b :: rest)

/-- Outer loop of Algorithm 1 (`main.tex:137-145`) accumulating the reversed sorted prefix `rev`
as elements of `remaining` are inserted left-to-right. -/
def insertionSortLoopM {α κ : Type*} [LinearOrder κ] (key : α → κ) :
    List α → List α → TimeM ℕ (List α)
  | rev, [] => pure rev.reverse
  | rev, x :: rest => do
    let rev' ← insertBackM key x rev
    insertionSortLoopM key rev' rest

/-- Algorithm 1 (`INSERTION-SORT(A)`, `main.tex:133-150`) tracked in `Cslib.Algorithms.Lean.TimeM`.
Starts with the 1-element prefix `[x₀]` and inserts `A[1], ..., A[n-1]` in order. -/
def insertionSortAlgM {α κ : Type*} [LinearOrder κ] (key : α → κ) :
    List α → TimeM ℕ (List α)
  | [] => pure []
  | x :: xs => insertionSortLoopM key [x] xs

/-- Pure output list of Algorithm 1 (`INSERTION-SORT`). -/
def insertionSortAlg {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs : List α) : List α :=
  (insertionSortAlgM key xs).ret

/-- Projection lemma relating `(insertionSortAlgM key xs).ret` to `insertionSortAlg key xs`. -/
theorem insertionSortAlgM_ret {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs : List α) :
    (insertionSortAlgM key xs).ret = insertionSortAlg key xs := by rfl

/-- Algorithm 1 takes `0` steps on the empty list. -/
@[simp] theorem insertionSortAlgM_time_nil {α κ : Type*} [LinearOrder κ] (key : α → κ) :
    (insertionSortAlgM key []).time = 0 := by rfl

/-- Algorithm 1 takes `0` steps on a singleton list. -/
@[simp] theorem insertionSortAlgM_time_singleton {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (x : α) :
    (insertionSortAlgM key [x]).time = 0 := by rfl

/-- Number of key inversions `i < j` with `key (xs[j]) < key (xs[i])` in a list `xs`. -/
def inversionCount {α κ : Type*} [LinearOrder κ] (key : α → κ) : List α → ℕ
  | [] => 0
  | x :: xs => (xs.filter (fun y ↦ decide (key y < key x))).length + inversionCount key xs

/-! ## Correctness and Stability (`main.tex:130`) -/

private theorem insertBackM_ret_perm {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (x : α) (rev : List α) :
    (insertBackM key x rev).ret.Perm (x :: rev) := by
  induction rev with
  | nil => simp [insertBackM]
  | cons b rest ih =>
    simp only [insertBackM, TimeM.ret_bind]
    split_ifs
    · simpa only [TimeM.ret_bind, TimeM.ret_pure] using
        (ih.cons b).trans (List.Perm.swap x b rest)
    · exact List.Perm.refl _

private theorem insertBackM_ret_pairwise {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (x : α) {rev : List α} (hrev : rev.Pairwise (fun a b ↦ key b ≤ key a)) :
    (insertBackM key x rev).ret.Pairwise (fun a b ↦ key b ≤ key a) := by
  induction rev with
  | nil => simp [insertBackM]
  | cons b rest ih =>
    simp only [insertBackM, TimeM.ret_bind]
    obtain ⟨hb, hrest⟩ := List.pairwise_cons.mp hrev
    split_ifs with hlt
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, ih hrest⟩
      have hmem := (insertBackM_ret_perm key x rest).mem_iff.mp hy
      rcases List.mem_cons.mp hmem with rfl | hyrest
      · exact hlt.le
      · exact hb y hyrest
    · simp only [TimeM.ret_pure, List.pairwise_cons]
      have hbx : key b ≤ key x := not_lt.mp hlt
      refine ⟨fun y hy ↦ ?_, hb, hrest⟩
      rcases List.mem_cons.mp hy with rfl | hyrest
      · exact hbx
      · exact (hb y hyrest).trans hbx

private theorem insertBackM_ret_filter {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (x : α) (rev : List α) (k : κ) :
    (insertBackM key x rev).ret.filter (fun a ↦ decide (key a = k)) =
      (x :: rev).filter (fun a ↦ decide (key a = k)) := by
  induction rev with
  | nil => simp [insertBackM]
  | cons b rest ih =>
    simp only [insertBackM, TimeM.ret_bind]
    split_ifs with hlt
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.filter_cons]
      rw [ih]
      simp only [List.filter_cons]
      by_cases hbk : key b = k
      · have hxk : key x ≠ k := by
          intro h
          rw [h, hbk] at hlt
          exact lt_irrefl k hlt
        simp [hbk, hxk]
      · simp [hbk]
    · rfl

private theorem insertionSortLoopM_ret_perm {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (rev xs : List α) :
    (insertionSortLoopM key rev xs).ret.Perm (rev.reverse ++ xs) := by
  induction xs generalizing rev with
  | nil => simp [insertionSortLoopM]
  | cons x rest ih =>
    simp only [insertionSortLoopM, TimeM.ret_bind]
    have h1 := ih (insertBackM key x rev).ret
    have h2 : (insertBackM key x rev).ret.reverse.Perm (rev.reverse ++ [x]) :=
      (List.reverse_perm _).trans
        ((insertBackM_ret_perm key x rev).trans
          ((List.perm_append_singleton x rev).symm.trans
            ((List.reverse_perm rev).symm.append_right [x])))
    exact h1.trans ((h2.append_right rest).trans (by simp))

private theorem insertionSortLoopM_ret_pairwise {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {rev : List α} (hrev : rev.Pairwise (fun a b ↦ key b ≤ key a)) (xs : List α) :
    (insertionSortLoopM key rev xs).ret.Pairwise (fun a b ↦ key a ≤ key b) := by
  induction xs generalizing rev with
  | nil =>
    simpa [insertionSortLoopM, List.pairwise_reverse] using hrev
  | cons x rest ih =>
    simp only [insertionSortLoopM, TimeM.ret_bind]
    exact ih (insertBackM_ret_pairwise key x hrev)

private theorem insertionSortLoopM_ret_filter {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (rev xs : List α) (k : κ) :
    (insertionSortLoopM key rev xs).ret.filter (fun a ↦ decide (key a = k)) =
      (rev.reverse ++ xs).filter (fun a ↦ decide (key a = k)) := by
  induction xs generalizing rev with
  | nil => simp [insertionSortLoopM]
  | cons x rest ih =>
    simp only [insertionSortLoopM, TimeM.ret_bind]
    rw [ih (insertBackM key x rev).ret]
    simp only [List.filter_append, List.filter_reverse, insertBackM_ret_filter]
    by_cases hxk : key x = k <;> simp [hxk]

/-- Algorithm 1 (`INSERTION-SORT`, `main.tex:123-150`) is a correct, stable sorting algorithm. -/
theorem insertionSortAlg_isStableSort {α κ : Type*} [LinearOrder κ] (key : α → κ) :
    IsStableSort key (insertionSortAlg key) := by
  rw [isStableSort_iff, isSortingAlgo_iff]
  refine ⟨⟨fun xs ↦ ?_, fun xs ↦ ?_⟩, fun xs k ↦ ?_⟩
  · cases xs with
    | nil => simp [insertionSortAlg, insertionSortAlgM]
    | cons x rest =>
      simpa [insertionSortAlg, insertionSortAlgM] using insertionSortLoopM_ret_perm key [x] rest
  · cases xs with
    | nil => simp [insertionSortAlg, insertionSortAlgM]
    | cons x rest =>
      simpa [insertionSortAlg, insertionSortAlgM] using
        insertionSortLoopM_ret_pairwise key (List.pairwise_singleton _ x) rest
  · cases xs with
    | nil => simp [insertionSortAlg, insertionSortAlgM]
    | cons x rest =>
      simpa [insertionSortAlg, insertionSortAlgM] using
        insertionSortLoopM_ret_filter key [x] rest k

/-- Algorithm 1 (`insertionSortAlg`) produces the exact same sorted list as Mathlib's
`List.insertionSort` on every input list. -/
theorem insertionSortAlg_eq_mathlib {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs : List α) :
    insertionSortAlg key xs = List.insertionSort (fun a b ↦ key a ≤ key b) xs :=
  (insertionSortAlg_isStableSort key).eq_of_isStableSort
    (mathlib_insertionSort_isStableSort key) xs

/-! ## Exact Step Count, Worst-Case `O(n²)`, and Best-Case `Ω(n)` (`main.tex:130`) -/

private theorem insertBackM_time_eq {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (x : α) {rev : List α} (hrev : rev.Pairwise (fun a b ↦ key b ≤ key a)) :
    (insertBackM key x rev).time =
      (rev.filter (fun b ↦ decide (key x < key b))).length + 1 := by
  induction rev with
  | nil => simp [insertBackM]
  | cons b rest ih =>
    simp only [insertBackM, TimeM.time_bind, TimeM.time_tick]
    obtain ⟨hb, hrest⟩ := List.pairwise_cons.mp hrev
    split_ifs with hlt
    · simp only [TimeM.time_bind, TimeM.time_pure, List.filter_cons, hlt, decide_true, ↓reduceIte,
        List.length_cons]
      rw [ih hrest]
      omega
    · have hempty : (b :: rest).filter (fun a ↦ decide (key x < key a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        simp only [decide_eq_true_eq, not_lt]
        have hbx : key b ≤ key x := not_lt.mp hlt
        rcases List.mem_cons.mp ha with rfl | harest
        · exact hbx
        · exact (hb a harest).trans hbx
      simp [hempty]

private theorem inversionCount_append_singleton {α κ : Type*} [LinearOrder κ]
    (key : α → κ) (l : List α) (x : α) :
    inversionCount key (l ++ [x]) =
      inversionCount key l + (l.filter (fun b ↦ decide (key x < key b))).length := by
  induction l with
  | nil => simp [inversionCount]
  | cons a as ih =>
    simp only [List.cons_append, inversionCount, List.filter_append, List.length_append,
      List.filter_cons, List.filter_nil, ih]
    by_cases hxa : key x < key a
    · simp only [hxa, decide_true, ↓reduceIte, List.length_cons, List.length_nil]
      omega
    · simp only [hxa, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]
      omega

private theorem insertionSortLoopM_time_eq {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {prefixList rev : List α} (hperm : rev.Perm prefixList)
    (hrev : rev.Pairwise (fun a b ↦ key b ≤ key a)) (xs : List α) :
    inversionCount key prefixList + (insertionSortLoopM key rev xs).time =
      xs.length + inversionCount key (prefixList ++ xs) := by
  induction xs generalizing prefixList rev with
  | nil => simp [insertionSortLoopM]
  | cons x rest ih =>
    simp only [insertionSortLoopM, TimeM.time_bind, List.length_cons]
    have hstep := insertBackM_time_eq key x hrev
    have hfilt : (rev.filter (fun b ↦ decide (key x < key b))).length =
        (prefixList.filter (fun b ↦ decide (key x < key b))).length :=
      (hperm.filter _).length_eq
    have hperm' : (insertBackM key x rev).ret.Perm (prefixList ++ [x]) :=
      (insertBackM_ret_perm key x rev).trans
        ((hperm.cons x).trans (List.perm_append_singleton x prefixList).symm)
    have hrev' := insertBackM_ret_pairwise key x hrev
    have hrec := ih hperm' hrev'
    rw [inversionCount_append_singleton] at hrec
    have happ : (prefixList ++ [x]) ++ rest = prefixList ++ x :: rest := by simp
    rw [happ] at hrec
    omega

/-- Exact runtime formula for Algorithm 1 (`INSERTION-SORT`): on any list `xs`, the total step
count equals `(xs.length - 1) + inversionCount key xs`. -/
theorem insertionSortAlgM_time_eq {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs : List α) :
    (insertionSortAlgM key xs).time = (xs.length - 1) + inversionCount key xs := by
  cases xs with
  | nil => simp [insertionSortAlgM, inversionCount]
  | cons x rest =>
    have h := insertionSortLoopM_time_eq key (prefixList := [x]) (rev := [x])
      (List.Perm.refl [x]) (List.pairwise_singleton _ x) rest
    have h0 : inversionCount key [x] = 0 := by simp [inversionCount]
    rw [h0, zero_add, List.singleton_append] at h
    simpa [insertionSortAlgM] using h

/-- Lower bound on every input: Algorithm 1 performs at least `xs.length - 1` steps. -/
theorem insertionSortAlgM_time_ge {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs : List α) :
    xs.length - 1 ≤ (insertionSortAlgM key xs).time := by
  rw [insertionSortAlgM_time_eq]
  exact Nat.le_add_right _ _

/-- Sorted inputs have zero inversions. -/
theorem inversionCount_eq_zero_of_pairwise {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {xs : List α} (h : xs.Pairwise (fun a b ↦ key a ≤ key b)) :
    inversionCount key xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨hx, hrest⟩ := List.pairwise_cons.mp h
    have hempty : rest.filter (fun y ↦ decide (key y < key x)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      simp only [decide_eq_true_eq, not_lt]
      exact hx y hy
    simp [inversionCount, hempty, ih hrest]

/-- Inputs where all elements share the same key have zero inversions. -/
theorem inversionCount_eq_zero_of_all_eq {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {xs : List α} {v : κ} (h : ∀ a ∈ xs, key a = v) :
    inversionCount key xs = 0 := by
  apply inversionCount_eq_zero_of_pairwise
  rw [List.pairwise_iff_getElem]
  intro i j hi hj _
  rw [h _ (List.getElem_mem hi), h _ (List.getElem_mem hj)]

/-- Best-case exact runtime (`main.tex:130`): on an already-sorted input `xs`, Algorithm 1
performs zero shifts and takes exactly `xs.length - 1` steps. -/
theorem insertionSortAlgM_time_of_sorted {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {xs : List α} (h : xs.Pairwise (fun a b ↦ key a ≤ key b)) :
    (insertionSortAlgM key xs).time = xs.length - 1 := by
  rw [insertionSortAlgM_time_eq, inversionCount_eq_zero_of_pairwise key h, add_zero]

/-- On inputs where all elements share the same key, Algorithm 1 runs in linear time
`xs.length - 1` (zero inner shifts). -/
theorem insertionSortAlgM_time_of_all_eq {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {xs : List α} {v : κ} (h : ∀ a ∈ xs, key a = v) :
    (insertionSortAlgM key xs).time = xs.length - 1 := by
  rw [insertionSortAlgM_time_eq, inversionCount_eq_zero_of_all_eq key h, add_zero]

/-- Best-case asymptotic complexity (`main.tex:130`): on already-sorted lists `List.range n`,
insertion sort runs in `Ω(n)` (in fact `Θ(n)`) time. -/
theorem insertionSortAlgM_bestCase_isBigTheta :
    IsBigTheta (fun n : ℕ ↦ ((insertionSortAlgM id (List.range n)).time : ℝ))
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine isBigTheta_of_bounds (c₁ := 1 / 2) (c₂ := 1) (by positivity) one_pos (N := 2)
    (fun n hn ↦ ?_) (fun n _ ↦ ?_)
  · have hsorted : (List.range n).Pairwise (fun a b : ℕ ↦ id a ≤ id b) :=
      List.pairwise_lt_range.imp fun h ↦ h.le
    rw [insertionSortAlgM_time_of_sorted id hsorted, List.length_range]
    have : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    linarith
  · have hsorted : (List.range n).Pairwise (fun a b : ℕ ↦ id a ≤ id b) :=
      List.pairwise_lt_range.imp fun h ↦ h.le
    rw [insertionSortAlgM_time_of_sorted id hsorted, List.length_range, one_mul]
    exact_mod_cast Nat.sub_le n 1

/-- Every list of length `n` has at most `n * (n - 1) / 2` inversions. -/
theorem inversionCount_le {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs : List α) :
    inversionCount key xs ≤ xs.length * (xs.length - 1) / 2 := by
  induction xs with
  | nil => simp [inversionCount]
  | cons x rest ih =>
    simp only [inversionCount, List.length_cons, Nat.add_sub_cancel]
    have hfl : (rest.filter (fun y ↦ decide (key y < key x))).length ≤ rest.length :=
      List.length_filter_le _ _
    have htri : rest.length + rest.length * (rest.length - 1) / 2 =
        (rest.length + 1) * rest.length / 2 := by
      have h1 : rest.length * (rest.length - 1) / 2 = Nat.choose rest.length 2 :=
        (Nat.choose_two_right rest.length).symm
      have h2 : (rest.length + 1) * rest.length / 2 = Nat.choose (rest.length + 1) 2 := by
        simpa using (Nat.choose_two_right (rest.length + 1)).symm
      rw [h1, h2, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    omega

/-- Pointwise worst-case step bound for Algorithm 1: at most `xs.length ^ 2` steps on every
input list (`main.tex:130`). -/
theorem insertionSortAlgM_time_le_sq {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs : List α) :
    (insertionSortAlgM key xs).time ≤ xs.length ^ 2 := by
  rw [insertionSortAlgM_time_eq]
  have hinv := inversionCount_le key xs
  have hsq : ∀ m : ℕ, (m - 1) + m * (m - 1) / 2 ≤ m ^ 2 := by
    intro m
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hdiv : (k + 1) * k / 2 ≤ k * k := by
        have : (k + 1) * k ≤ 2 * (k * k) + 1 := by nlinarith
        omega
      have : (k + 1) ^ 2 = k * k + 2 * k + 1 := by ring
      omega
  exact (Nat.add_le_add_left hinv _).trans (hsq xs.length)

/-- Worst-case asymptotic cost bound (`main.tex:130`) expressed via `Cslib.CostIsBigO`:
Algorithm 1 runs in `O(n²)` time on all inputs. -/
theorem insertionSortAlgM_costIsBigO_sq {α κ : Type*} [LinearOrder κ] (key : α → κ) :
    Cslib.CostIsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ 2) List.length
      (fun xs : List α ↦ (insertionSortAlgM key xs).time) :=
  costIsBigO_of_isBigO (F := fun n ↦ n ^ 2)
    (fun _ _ h ↦ Nat.pow_le_pow_left h 2)
    (fun n ↦ by positivity)
    (isBigO_iff.mpr ⟨1, one_pos, 0, fun n _ ↦ by simp⟩)
    (insertionSortAlgM_time_le_sq key)

/-- On reverse-sorted inputs `(List.range n).reverse`, `inversionCount` attains the maximum
`n * (n - 1) / 2`. -/
theorem inversionCount_range_reverse (n : ℕ) :
    inversionCount id (List.range n).reverse = n * (n - 1) / 2 := by
  induction n with
  | zero => simp [inversionCount]
  | succ m ih =>
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      inversionCount, Nat.add_sub_cancel]
    have hall : (List.range m).reverse.filter (fun y ↦ decide (id y < id m)) =
        (List.range m).reverse := by
      rw [List.filter_eq_self]
      intro y hy
      simp only [List.mem_reverse, List.mem_range] at hy
      simp [hy]
    rw [hall, List.length_reverse, List.length_range, ih]
    have h1 : m * (m - 1) / 2 = Nat.choose m 2 := (Nat.choose_two_right m).symm
    have h2 : (m + 1) * m / 2 = Nat.choose (m + 1) 2 := by
      simpa using (Nat.choose_two_right (m + 1)).symm
    rw [h1, h2, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Worst-case asymptotic tightness (`main.tex:130`): on reverse-sorted inputs
`(List.range n).reverse`, Algorithm 1 takes `Θ(n²)` time. -/
theorem insertionSortAlgM_worstCase_isBigTheta :
    IsBigTheta (fun n : ℕ ↦ ((insertionSortAlgM id (List.range n).reverse).time : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine isBigTheta_of_bounds (c₁ := 1 / 4) (c₂ := 1) (by positivity) one_pos (N := 2)
    (fun n hn ↦ ?_) (fun n _ ↦ ?_)
  · rw [insertionSortAlgM_time_eq, List.length_reverse, List.length_range,
      inversionCount_range_reverse]
    have hnat : n ^ 2 ≤ 4 * ((n - 1) + n * (n - 1) / 2) := by
      have hdiv : n * (n - 1) ≤ 2 * (n * (n - 1) / 2) + 1 := by omega
      have hsq : n ^ 2 = n * n := sq n
      have hsub : n * (n - 1) + n = n * n := by
        cases n with
        | zero => omega
        | succ m => simp [Nat.mul_succ]
      omega
    have hreal : ((n ^ 2 : ℕ) : ℝ) ≤ (4 * ((n - 1) + n * (n - 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal ⊢
    linarith
  · have hle := insertionSortAlgM_time_le_sq id (List.range n).reverse
    rw [List.length_reverse, List.length_range] at hle
    rw [one_mul]
    exact_mod_cast hle

/-- Recall of Cslib's query-complexity verification of insertion sort
(`Cslib.Query.insertionSort_isSort` and `Cslib.Query.insertionSort_upperBound`). -/
theorem cslib_query_insertionSort_correct_and_quad (α : Type) :
    Cslib.Query.IsSort (Cslib.Query.insertionSort (α := α)) ∧
      Cslib.Query.UpperBound (Cslib.Query.insertionSort (α := α)) List.length (· ^ 2) :=
  ⟨Cslib.Query.insertionSort_isSort, Cslib.Query.insertionSort_upperBound⟩

end Papers.arxiv_1206_3511

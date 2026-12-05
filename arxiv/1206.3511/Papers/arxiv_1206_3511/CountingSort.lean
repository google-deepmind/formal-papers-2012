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
public import CslibFrontier.Algorithms.Sorting.Counting
public import Papers.arxiv_1206_3511.Asymptotics

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting Sort (Section 2.4, Algorithm 3)

This module formalizes Section 2.4 ("Counting sort", `main.tex:184-217`, Algorithm 3
`\label{countingalgo}`) and the `Θ(n + k)` counting-pass bound (`main.tex:243`) of Panu
Horsmalahti, *Comparison of Bucket Sort and RADIX Sort* (`arXiv:1206.3511`):

- `countingInitM`, `countingHistM`, `countingPrefixM`, `countingScatterLoopM`, and
  `countingSortAlgM`: exact four-loop `TimeM ℕ` implementation of Algorithm 3 (`COUNTING-SORT`)
  for keys in `0 .. k`, plus `countingSortRangeM` for digits in `0 .. k - 1` (`main.tex:243`).
- Loop invariants (`main.tex:189`): after Loop 2, `C[i]` holds the multiplicity of `i`; after
  Loop 3, `C[i]` holds the number of elements with key `≤ i`; after Loop 4, each element at
  index `j` lands at `Cslib.Algorithms.CountingSort.position (keyAt key xs) xs.length j`.
- Correctness and stability (`countingSortAlg_correct_and_stable`, `main.tex:187`), proved by
  bridging directly to `CslibFrontier.Algorithms.Sorting.Counting`.
- Exact step count `2n + 2k + 1` (and `2n + 2k - 1` for `0 .. k - 1`), giving exact `Θ(n + k)`
  asymptotic complexity (`main.tex:243`) and `Cslib.CostIsBigO`.
-/

public section

namespace Papers.arxiv_1206_3511

open Cslib.Algorithms.Lean Cslib.Algorithms.CountingSort Filter

/-! ## Algorithm 3 (`COUNTING-SORT(A, B, k)`, `main.tex:192-217`) -/

/-- Helper extracting the key of the `j`-th element of `xs` (totalized to `0` out of bounds). -/
def keyAt {α : Type*} (key : α → ℕ) (xs : List α) (j : ℕ) : ℕ :=
  match xs[j]? with
  | some a => key a
  | none => 0

/-- Loop 1 of Algorithm 3 (`main.tex:197-199`): initializes `C[0..k] := 0` in `k + 1` steps. -/
def countingInitM (k : ℕ) : TimeM ℕ (ℕ → ℕ) := do
  TimeM.tick (k + 1)
  pure (fun _ ↦ 0)

/-- Loop 2 of Algorithm 3 (`main.tex:201-203`): increments `C[key a]` for each element `a` of `xs`
in `xs.length` steps. -/
def countingHistM {α : Type*} (key : α → ℕ) : List α → (ℕ → ℕ) → TimeM ℕ (ℕ → ℕ)
  | [], C => pure C
  | a :: rest, C => do
    TimeM.tick 1
    countingHistM key rest (Function.update C (key a) (C (key a) + 1))

/-- Inner step of Loop 3 (`main.tex:205-207`): computes prefix sums `C[i] := C[i] + C[i-1]`. -/
def countingPrefixLoopM : ℕ → ℕ → (ℕ → ℕ) → TimeM ℕ (ℕ → ℕ)
  | 0, _, C => pure C
  | steps + 1, i, C => do
    TimeM.tick 1
    countingPrefixLoopM steps (i + 1) (Function.update C i (C i + C (i - 1)))

/-- Loop 3 of Algorithm 3 (`main.tex:205-207`): runs `i := 1 .. k` in `k` steps. -/
def countingPrefixM (k : ℕ) (C : ℕ → ℕ) : TimeM ℕ (ℕ → ℕ) :=
  countingPrefixLoopM k 1 C

/-- Loop 4 of Algorithm 3 (`main.tex:209-212`): scans `j = m - 1` down to `0`, writing `A[j]` to
0-indexed slot `C[key A[j]] - 1` and decrementing `C[key A[j]]`, in `m` steps. -/
def countingScatterLoopM {α : Type*} (key : α → ℕ) (xs : List α) :
    (m : ℕ) → m ≤ xs.length → (ℕ → ℕ) → (ℕ → Option α) → TimeM ℕ ((ℕ → ℕ) × (ℕ → Option α))
  | 0, _, C, B => pure (C, B)
  | m + 1, hm, C, B => do
    TimeM.tick 1
    let a := xs[m]'(Nat.lt_of_succ_le hm)
    let pos := C (key a) - 1
    let B' := Function.update B pos (some a)
    let C' := Function.update C (key a) pos
    countingScatterLoopM key xs m (Nat.le_of_succ_le hm) C' B'

/-- Complete four-loop Algorithm 3 (`COUNTING-SORT(A, B, k)`, `main.tex:192-217`) for keys in
`0 .. k`, tracked in `Cslib.Algorithms.Lean.TimeM`. -/
def countingSortAlgM {α : Type*} (key : α → ℕ) (k : ℕ) (xs : List α) : TimeM ℕ (List α) :=
  let r₀ := countingInitM k
  let r₁ := countingHistM key xs r₀.ret
  let r₂ := countingPrefixM k r₁.ret
  let r₃ := countingScatterLoopM key xs xs.length le_rfl r₂.ret (fun _ ↦ none)
  ⟨(List.range xs.length).filterMap r₃.ret.2, r₀.time + r₁.time + r₂.time + r₃.time⟩

/-- Pure output list of Algorithm 3 (`COUNTING-SORT`). -/
def countingSortAlg {α : Type*} (key : α → ℕ) (k : ℕ) (xs : List α) : List α :=
  (countingSortAlgM key k xs).ret

/-- Digit-range specialization of Algorithm 3 (`main.tex:243`) for keys strictly below `k`
(i.e. digits in `0 .. k - 1`, using `k` count slots when `0 < k`). -/
def countingSortRangeM {α : Type*} (key : α → ℕ) (k : ℕ) (xs : List α) : TimeM ℕ (List α) :=
  countingSortAlgM key (k - 1) xs

/-- Pure output list of `countingSortRangeM`. -/
def countingSortRange {α : Type*} (key : α → ℕ) (k : ℕ) (xs : List α) : List α :=
  (countingSortRangeM key k xs).ret

/-- Projection lemma relating `(countingSortRangeM key k xs).ret` to
`countingSortRange key k xs`. -/
theorem countingSortRangeM_ret {α : Type*} (key : α → ℕ) (k : ℕ) (xs : List α) :
    (countingSortRangeM key k xs).ret = countingSortRange key k xs := by rfl

/-! ## Exact Loop Invariants and Step Counts (`main.tex:189, 243`) -/

private theorem keyAt_eq {α : Type*} (key : α → ℕ) (xs : List α) {j : ℕ} (hj : j < xs.length) :
    keyAt key xs j = key xs[j] := by
  simp [keyAt, List.getElem?_eq_getElem hj]

private theorem countingHistM_time {α : Type*} (key : α → ℕ) (xs : List α) (C : ℕ → ℕ) :
    (countingHistM key xs C).time = xs.length := by
  induction xs generalizing C with
  | nil => simp [countingHistM]
  | cons a rest ih =>
    simp only [countingHistM, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

private theorem countingPrefixLoopM_time (steps i : ℕ) (C : ℕ → ℕ) :
    (countingPrefixLoopM steps i C).time = steps := by
  induction steps generalizing i C with
  | zero => simp [countingPrefixLoopM]
  | succ s ih =>
    simp only [countingPrefixLoopM, TimeM.time_bind, TimeM.time_tick, ih]
    omega

private theorem countingScatterLoopM_time {α : Type*} (key : α → ℕ) (xs : List α)
    (m : ℕ) (hm : m ≤ xs.length) (C : ℕ → ℕ) (B : ℕ → Option α) :
    (countingScatterLoopM key xs m hm C B).time = m := by
  induction m generalizing C B with
  | zero => simp [countingScatterLoopM]
  | succ m ih =>
    simp only [countingScatterLoopM, TimeM.time_bind, TimeM.time_tick, ih]
    omega

/-- Exact step count of Algorithm 3 (`COUNTING-SORT(A, B, k)`):
`(k + 1) + n + k + n = 2n + 2k + 1`, matching the four loops in `main.tex:197-212`. -/
theorem countingSortAlgM_time_eq {α : Type*} (key : α → ℕ) (k : ℕ) (xs : List α) :
    (countingSortAlgM key k xs).time = 2 * xs.length + 2 * k + 1 := by
  simp only [countingSortAlgM, countingInitM, countingPrefixM, TimeM.time_bind, TimeM.time_tick,
    TimeM.time_pure, countingHistM_time, countingPrefixLoopM_time, countingScatterLoopM_time]
  omega

/-- Exact step count of `countingSortRangeM` for `0 < k` (digits in `0 .. k - 1`, `main.tex:243`):
`2n + 2k - 1`. -/
theorem countingSortRangeM_time_eq {α : Type*} (key : α → ℕ) {k : ℕ} (hk : 0 < k) (xs : List α) :
    (countingSortRangeM key k xs).time = 2 * xs.length + 2 * k - 1 := by
  unfold countingSortRangeM
  rw [countingSortAlgM_time_eq]
  omega

private theorem countingHistM_ret {α : Type*} (key : α → ℕ) (xs : List α) (C : ℕ → ℕ) (v : ℕ) :
    (countingHistM key xs C).ret v = C v + (xs.filter (fun a ↦ decide (key a = v))).length := by
  induction xs generalizing C with
  | nil => simp [countingHistM]
  | cons a rest ih =>
    simp only [countingHistM, TimeM.ret_bind, ih, List.filter_cons]
    by_cases h : key a = v
    · simp only [h, Function.update_self, decide_true, ↓reduceIte, List.length_cons]
      omega
    · simp only [Function.update_of_ne (Ne.symm h), h, decide_false, Bool.false_eq_true,
        ↓reduceIte]

private theorem count_keyAt_eq_filter_length {α : Type*} (key : α → ℕ) (xs : List α) (v : ℕ) :
    Nat.count (fun j ↦ keyAt key xs j = v) xs.length =
      (xs.filter (fun a ↦ decide (key a = v))).length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.length_cons, Nat.count_eq_card_filter_range]
    have hsplit : (Finset.range (rest.length + 1)).filter (fun j ↦ keyAt key (a :: rest) j = v) =
        (if key a = v then {0} else ∅) ∪
          ((Finset.range rest.length).filter (fun j ↦ keyAt key rest j = v)).image
            Nat.succ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      cases j with
      | zero =>
        by_cases h : key a = v <;> simp [keyAt, h]
      | succ j' =>
        by_cases h : key a = v <;> simp [keyAt, h]
    have hdisj : Disjoint (if key a = v then ({0} : Finset ℕ) else ∅)
        (((Finset.range rest.length).filter (fun j ↦ keyAt key rest j = v)).image Nat.succ) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      split_ifs at hx1 with h
      · simp only [Finset.mem_singleton] at hx1
        subst hx1
        simp at hx2
      · simp at hx1
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Nat.succ_injective, ← Nat.count_eq_card_filter_range, ih,
      List.filter_cons]
    by_cases h : key a = v
    · simp only [h, ↓reduceIte, Finset.card_singleton, decide_true, List.length_cons]
      omega
    · simp only [h, ↓reduceIte, Finset.card_empty, zero_add, decide_false, Bool.false_eq_true]

/-- Loop 2 invariant (`main.tex:189`): after the second loop, `C[v]` holds the exact number of
input elements with key equal to `v`. -/
theorem countingHist_invariant {α : Type*} (key : α → ℕ) (xs : List α) (v : ℕ) :
    (countingHistM key xs (fun _ ↦ 0)).ret v = Nat.count (fun j ↦ keyAt key xs j =
      v) xs.length := by
  rw [countingHistM_ret, zero_add, count_keyAt_eq_filter_length]

private theorem countingPrefixLoopM_ret_spec (steps i : ℕ) (orig C : ℕ → ℕ) (hi : 0 < i)
    (hlo : ∀ u < i, C u = ∑ t ∈ Finset.range (u + 1), orig t)
    (hhi : ∀ u, i ≤ u → C u = orig u) :
    ∀ u < i + steps, (countingPrefixLoopM steps i C).ret u =
      ∑ t ∈ Finset.range (u + 1), orig t := by
  induction steps generalizing i C with
  | zero =>
    intro u hu
    exact hlo u hu
  | succ s ih =>
    intro u hu
    simp only [countingPrefixLoopM, TimeM.ret_bind]
    refine ih (i + 1) (Function.update C i (C i + C (i - 1))) (by omega) ?_ ?_ u (by omega)
    · intro w hw
      by_cases hwi : w = i
      · subst hwi
        rw [Function.update_self, hhi w le_rfl, hlo (w - 1) (by omega),
          show w - 1 + 1 = w by omega, Finset.sum_range_succ, add_comm]
      · rw [Function.update_of_ne hwi]
        exact hlo w (by omega)
    · intro w hw
      rw [Function.update_of_ne (by omega)]
      exact hhi w (by omega)

/-- Loop 3 invariant (`main.tex:189`): after the third loop, for every `v ≤ k`, `C[v]` holds the
number of input elements with key `≤ v` (i.e. `< v + 1`), verified via
`Cslib.Algorithms.CountingSort.sum_count_eq_count_lt`. -/
theorem countingPrefix_invariant {α : Type*} (key : α → ℕ) (k : ℕ) (xs : List α) {v : ℕ}
    (hv : v ≤ k) :
    (countingPrefixM k (countingHistM key xs (fun _ ↦ 0)).ret).ret v =
      Nat.count (fun j ↦ keyAt key xs j < v + 1) xs.length := by
  unfold countingPrefixM
  have h := countingPrefixLoopM_ret_spec k 1 (countingHistM key xs (fun _ ↦ 0)).ret
    (countingHistM key xs (fun _ ↦ 0)).ret one_pos
    (fun u hu ↦ by
      have hu0 : u = 0 := by omega
      subst hu0
      simp)
    (fun _ _ ↦ rfl) v (by omega)
  rw [h]
  simp_rw [countingHist_invariant]
  exact Cslib.Algorithms.CountingSort.sum_count_eq_count_lt (keyAt key xs) xs.length (v + 1)

private theorem countingScatterLoopM_invariant {α : Type*} (key : α → ℕ) (k : ℕ) (xs : List α)
    (hbound : ∀ a ∈ xs, key a ≤ k) (m : ℕ) (hm : m ≤ xs.length) (C : ℕ → ℕ) (B : ℕ → Option α)
    (hC : ∀ v ≤ k, C v =
      Nat.count (fun j ↦ keyAt key xs j < v) xs.length +
        Nat.count (fun j ↦ keyAt key xs j = v) m)
    (hB : ∀ j : ℕ, m ≤ j → (hj : j < xs.length) →
      B (position (keyAt key xs) xs.length j) = some xs[j]) :
    ∀ j : ℕ, (hj : j < xs.length) →
      (countingScatterLoopM key xs m hm C B).ret.2 (position (keyAt key xs) xs.length j) =
        some xs[j] := by
  induction m generalizing C B with
  | zero =>
    intro j hj
    simpa [countingScatterLoopM] using hB j (Nat.zero_le j) hj
  | succ m ih =>
    simp only [countingScatterLoopM, TimeM.ret_bind]
    set a := xs[m]'(Nat.lt_of_succ_le hm)
    have hka_le : key a ≤ k := hbound a (List.getElem_mem (Nat.lt_of_succ_le hm))
    have hka_eq : keyAt key xs m = key a := keyAt_eq key xs (Nat.lt_of_succ_le hm)
    have hpos_eq : C (key a) - 1 = position (keyAt key xs) xs.length m := by
      have hCm := hC (key a) hka_le
      have hcnt : Nat.count (fun j ↦ keyAt key xs j = key a) (m + 1) =
          Nat.count (fun j ↦ keyAt key xs j = key a) m + 1 := by
        simp [Nat.count_succ, hka_eq]
      rw [hCm, hcnt]
      unfold position
      rw [hka_eq]
      omega
    refine ih (Nat.le_of_succ_le hm) _ _ ?_ ?_
    · intro v hv
      by_cases hveq : v = key a
      · subst hveq
        rw [Function.update_self, hpos_eq]
        unfold position
        rw [hka_eq]
      · rw [Function.update_of_ne hveq, hC v hv]
        have hcnt : Nat.count (fun j ↦ keyAt key xs j = v) (m + 1) =
            Nat.count (fun j ↦ keyAt key xs j = v) m := by
          simp [Nat.count_succ, hka_eq, Ne.symm hveq]
        rw [hcnt]
    · intro j hmj hj
      by_cases hjm : j = m
      · subst hjm
        rw [← hpos_eq, Function.update_self]
      · have hne : position (keyAt key xs) xs.length j ≠
            position (keyAt key xs) xs.length m := by
          intro heq
          have hinj := position_injective (keyAt key xs) xs.length
            (a₁ := ⟨j, hj⟩) (a₂ := ⟨m, Nat.lt_of_succ_le hm⟩) heq
          exact hjm (congrArg Fin.val hinj)
        rw [hpos_eq, Function.update_of_ne hne]
        exact hB j (by omega) hj

/-- Stable scatter permutation on `Fin xs.length` determined by
`Cslib.Algorithms.CountingSort.position`. -/
noncomputable def countingScatterPerm {α : Type*} (key : α → ℕ) (xs : List α) :
    Equiv.Perm (Fin xs.length) :=
  Equiv.ofBijective _ (position_bijective (keyAt key xs) xs.length)

/-- Loop 4 bridge theorem (`main.tex:189, 209-212`): after Algorithm 3 executes all four loops,
every input element `xs[j]` sits at the exact stable scatter position
`Cslib.Algorithms.CountingSort.position (keyAt key xs) xs.length j`. -/
theorem countingSortAlg_scatter_spec {α : Type*} (key : α → ℕ) (k : ℕ) {xs : List α}
    (hbound : ∀ a ∈ xs, key a ≤ k) :
    countingSortAlg key k xs =
      (List.finRange xs.length).map
        (fun p : Fin xs.length ↦ xs[((countingScatterPerm key xs).symm p).val]) := by
  let e := countingScatterPerm key xs
  unfold countingSortAlg countingSortAlgM
  simp only [countingInitM, TimeM.ret_bind, TimeM.ret_pure]
  set C₁ := (countingHistM key xs (fun _ ↦ 0)).ret
  set C₂ := (countingPrefixM k C₁).ret
  set res := (countingScatterLoopM key xs xs.length le_rfl C₂ (fun _ ↦ none)).ret
  have hB_spec : ∀ j : ℕ, (hj : j < xs.length) →
      res.2 (position (keyAt key xs) xs.length j) = some xs[j] := by
    refine countingScatterLoopM_invariant key k xs hbound xs.length le_rfl C₂ (fun _ ↦ none)
      ?_ (fun j hmj hj ↦ absurd hj (Nat.not_lt.mpr hmj))
    intro v hv
    change (countingPrefixM k (countingHistM key xs (fun _ ↦ 0)).ret).ret v = _
    rw [countingPrefix_invariant key k xs hv]
    exact count_lt_succ (keyAt key xs) xs.length v
  have hBp : ∀ p : Fin xs.length, res.2 p.val = some xs[(e.symm p).val] := by
    intro p
    have heq : position (keyAt key xs) xs.length (e.symm p).val = p.val := by
      have := e.apply_symm_apply p
      exact congrArg Fin.val this
    rw [← heq]
    exact hB_spec (e.symm p).val (e.symm p).isLt
  have hrange : List.range xs.length = (List.finRange xs.length).map Fin.val :=
    List.ext_getElem (by simp) (by simp)
  rw [hrange, List.filterMap_map]
  have hcongr : (List.finRange xs.length).filterMap (res.2 ∘ Fin.val) =
      (List.finRange xs.length).filterMap (some ∘ fun p : Fin xs.length ↦ xs[(e.symm p).val]) := by
    refine List.filterMap_congr fun p _ ↦ hBp p
  rw [hcongr, ← List.filterMap_map, List.filterMap_some]

/-! ## Correctness, Stability, and `Θ(n + k)` Complexity (`main.tex:187, 243`) -/

/-- Correctness and stability of Algorithm 3 (`COUNTING-SORT`, `main.tex:184-217`): for inputs
with keys in `0 .. k`, the output is a permutation of `xs`, sorted nondecreasingly by `key`, and
preserves the exact input order of elements with equal keys. -/
theorem countingSortAlg_correct_and_stable {α : Type*} (key : α → ℕ) (k : ℕ) {xs : List α}
    (hbound : ∀ a ∈ xs, key a ≤ k) :
    (countingSortAlg key k xs).Perm xs ∧
      (countingSortAlg key k xs).Pairwise (fun a b ↦ key a ≤ key b) ∧
      ∀ v : ℕ, (countingSortAlg key k xs).filter (fun a ↦ decide (key a = v)) =
        xs.filter (fun a ↦ decide (key a = v)) := by
  let e : Equiv.Perm (Fin xs.length) := countingScatterPerm key xs
  have hspec : countingSortAlg key k xs =
      (List.finRange xs.length).map (fun p : Fin xs.length ↦ xs[(e.symm p).val]) :=
    countingSortAlg_scatter_spec key k hbound
  have hxs_eq : xs = (List.finRange xs.length).map (fun i : Fin xs.length ↦ xs[i.val]) := by
    exact (List.map_getElem_finRange xs).symm
  have hperm : (countingSortAlg key k xs).Perm xs := by
    rw [hspec]
    conv_rhs => rw [hxs_eq]
    have hcomp : (fun p : Fin xs.length ↦ xs[(e.symm p).val]) =
        (fun i : Fin xs.length ↦ xs[i.val]) ∘ e.symm := rfl
    rw [hcomp, ← List.map_map]
    exact (Equiv.Perm.map_finRange_perm e.symm).map _
  have hpw : (countingSortAlg key k xs).Pairwise (fun a b ↦ key a ≤ key b) := by
    rw [hspec, List.pairwise_map]
    refine (List.pairwise_lt_finRange xs.length).imp fun {p₁ p₂} hlt ↦ ?_
    set i := e.symm p₁
    set j := e.symm p₂
    have hpos_lt : position (keyAt key xs) xs.length i.val <
        position (keyAt key xs) xs.length j.val := by
      have hi : position (keyAt key xs) xs.length i.val = p₁.val :=
        congrArg Fin.val (e.apply_symm_apply p₁)
      have hj : position (keyAt key xs) xs.length j.val = p₂.val :=
        congrArg Fin.val (e.apply_symm_apply p₂)
      rw [hi, hj]
      exact hlt
    by_contra hnot
    have hkj_lt : keyAt key xs j.val < keyAt key xs i.val := by
      rw [keyAt_eq key xs j.isLt, keyAt_eq key xs i.isLt]
      exact lt_of_not_ge hnot
    have hcontra := position_lt_key (keyAt key xs) j.isLt hkj_lt
    omega
  have hstab : ∀ v : ℕ, (countingSortAlg key k xs).filter (fun a ↦ decide (key a = v)) =
      xs.filter (fun a ↦ decide (key a = v)) := by
    intro v
    rw [hspec]
    conv_rhs => rw [hxs_eq]
    rw [List.filter_map, List.filter_map]
    have hidx_eq : ((List.finRange xs.length).filter
        (fun p : Fin xs.length ↦ decide (key xs[(e.symm p).val] = v))).map e.symm =
        (List.finRange xs.length).filter (fun i : Fin xs.length ↦ decide (key xs[i.val] = v)) := by
      have hp_perm : (((List.finRange xs.length).filter
          (fun p : Fin xs.length ↦ decide (key xs[(e.symm p).val] = v))).map e.symm).Perm
          ((List.finRange xs.length).filter
            (fun i : Fin xs.length ↦ decide (key xs[i.val] = v))) := by
        change (((List.finRange xs.length).filter
          ((fun i : Fin xs.length ↦ decide (key xs[i.val] = v)) ∘ e.symm)).map e.symm).Perm _
        rw [← List.filter_map]
        exact (Equiv.Perm.map_finRange_perm e.symm).filter _
      have hp_lhs : (((List.finRange xs.length).filter
          (fun p : Fin xs.length ↦ decide (key xs[(e.symm p).val] = v))).map e.symm).Pairwise
          (· < ·) := by
        rw [List.pairwise_map]
        refine ((List.pairwise_lt_finRange xs.length).filter _).imp_of_mem
          fun {p₁ p₂} hp₁ hp₂ hlt ↦ ?_
        simp only [List.mem_filter, decide_eq_true_eq] at hp₁ hp₂
        by_contra hnot
        have hge : e.symm p₂ ≤ e.symm p₁ := le_of_not_gt hnot
        rcases eq_or_lt_of_le hge with heq | hlt'
        · have : p₂ = p₁ := e.symm.injective heq
          exact lt_irrefl p₁ (this ▸ hlt)
        · have hk_eq : keyAt key xs (e.symm p₂).val = keyAt key xs (e.symm p₁).val := by
            rw [keyAt_eq key xs (e.symm p₂).isLt, keyAt_eq key xs (e.symm p₁).isLt, hp₁.2, hp₂.2]
          have hpos := position_lt_same (keyAt key xs) xs.length hlt' hk_eq
          have hp1_eq : position (keyAt key xs) xs.length (e.symm p₁).val = p₁.val :=
            congrArg Fin.val (e.apply_symm_apply p₁)
          have hp2_eq : position (keyAt key xs) xs.length (e.symm p₂).val = p₂.val :=
            congrArg Fin.val (e.apply_symm_apply p₂)
          rw [hp1_eq, hp2_eq] at hpos
          exact lt_asymm hlt hpos
      have hp_rhs : ((List.finRange xs.length).filter
          (fun i : Fin xs.length ↦ decide (key xs[i.val] = v))).Pairwise (· < ·) :=
        (List.pairwise_lt_finRange xs.length).filter _
      exact hp_perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ absurd h2 (not_lt_of_gt h1)) hp_lhs hp_rhs
    have hmap_comp : ((List.finRange xs.length).filter
        (fun p : Fin xs.length ↦ decide (key xs[(e.symm p).val] = v))).map
        (fun p : Fin xs.length ↦ xs[(e.symm p).val]) =
        (((List.finRange xs.length).filter
          (fun p : Fin xs.length ↦ decide (key xs[(e.symm p).val] = v))).map e.symm).map
          (fun i : Fin xs.length ↦ xs[i.val]) := by
      rw [List.map_map]
      rfl
    simp only [Function.comp_def]
    rw [hmap_comp, hidx_eq]
  exact ⟨hperm, hpw, hstab⟩

/-- Correctness and stability of `countingSortRange` for keys in `0 .. k - 1`
(`main.tex:243`). -/
theorem countingSortRange_correct_and_stable {α : Type*} (key : α → ℕ) (k : ℕ)
    {xs : List α} (hbound : ∀ a ∈ xs, key a < k) :
    (countingSortRange key k xs).Perm xs ∧
      (countingSortRange key k xs).Pairwise (fun a b ↦ key a ≤ key b) ∧
      ∀ v : ℕ, (countingSortRange key k xs).filter (fun a ↦ decide (key a = v)) =
        xs.filter (fun a ↦ decide (key a = v)) :=
  countingSortAlg_correct_and_stable key (k - 1) fun a ha ↦ Nat.le_sub_one_of_lt (hbound a ha)

/-- Tight `Θ(n + k)` bounds for `countingSortRangeM` (`main.tex:243`): for `0 < k`,
`n + k ≤ time ≤ 2 * (n + k)`. -/
theorem countingSortRangeM_time_bounds {α : Type*} (key : α → ℕ) {k : ℕ} (hk : 0 < k)
    (xs : List α) :
    xs.length + k ≤ (countingSortRangeM key k xs).time ∧
      (countingSortRangeM key k xs).time ≤ 2 * (xs.length + k) := by
  rw [countingSortRangeM_time_eq key hk]
  omega

/-- Asymptotic `Θ(n + k)` complexity of counting sort (`main.tex:243`) along any sequence of
inputs and positive digit ranges `k_m ≥ 1`. -/
theorem countingSortRangeM_isBigTheta {α : Type*} (key : α → ℕ) (k : ℕ → ℕ)
    (hk : ∀ m, 0 < k m) (xs : ℕ → List α) :
    IsBigTheta (fun m : ℕ ↦ ((countingSortRangeM key (k m) (xs m)).time : ℝ))
      (fun m : ℕ ↦ ((xs m).length : ℝ) + (k m : ℝ)) := by
  refine isBigTheta_of_bounds (c₁ := 1) (c₂ := 2) one_pos (by positivity) (N := 0)
    (fun m _ ↦ ?_) (fun m _ ↦ ?_)
  · have hlo := (countingSortRangeM_time_bounds key (hk m) (xs m)).1
    rw [one_mul]
    exact_mod_cast hlo
  · have hhi := (countingSortRangeM_time_bounds key (hk m) (xs m)).2
    exact_mod_cast hhi

/-- Multivariate `Cslib.CostIsBigO` bound for Algorithm 3: `O(n + k)` on `(n, k) ∈ ℕ × ℕ`. -/
theorem countingSortAlgM_costIsBigO {α : Type*} (key : α → ℕ) :
    Cslib.CostIsBigO atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) + (p.2 : ℝ) + 1)
      (fun x : ℕ × List α ↦ (x.2.length, x.1))
      (fun x : ℕ × List α ↦ (countingSortAlgM key x.1 x.2).time) := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun p : ℕ × ℕ ↦ 2 * p.1 + 2 * p.2 + 1) ?_ ?_ ?_
  · intro p q hpq
    exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left 2 hpq.1) (Nat.mul_le_mul_left 2 hpq.2)) 1
  · refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    linarith
  · intro ⟨k, xs⟩
    rw [countingSortAlgM_time_eq]

end Papers.arxiv_1206_3511

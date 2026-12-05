module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, "Stackable and queueable
   permutations", arXiv:1201.6580, https://arxiv.org/abs/1201.6580v1. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Rotate

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod

/-!
# The Cycle Lemma and Catalan Enumeration of Dyck Words

This module formalizes the `(2n + 1)` binomial identity for the Catalan numbers, Raney's Cycle
Lemma for `±1` sequences consisting of `n + 1` ones and `n` minus-ones, and the resulting
`(2n + 1)`-to-`1` cyclic-rotation correspondence with Dyck words of semilength `n`.

## Main declarations

* `Papers.arxiv_1201_6580.catalan_mul_two_mul_add_one`,
  `Papers.arxiv_1201_6580.catalan_eq_choose_div_two_mul_add_one`:
  the identity `catalan n * (2 * n + 1) = (2 * n + 1).choose (n + 1)` and quotient form
  `catalan n = (2 * n + 1).choose (n + 1) / (2 * n + 1)`.
* `Papers.arxiv_1201_6580.IsCycleSeq`, `Papers.arxiv_1201_6580.CycleSeq`,
  `Papers.arxiv_1201_6580.card_cycleSeq`:
  lists of `n + 1` entries equal to `1` and `n` entries equal to `-1`, together with their
  `Fintype` structure of cardinality `(2 * n + 1).choose (n + 1)`.
* `Papers.arxiv_1201_6580.HasNonnegPartialSums`,
  `Papers.arxiv_1201_6580.HasNonnegNonemptyPartialSums`,
  `Papers.arxiv_1201_6580.HasPosNonemptyPartialSums`:
  partial-sum positivity and non-negativity predicates on integer lists.
* `Papers.arxiv_1201_6580.cycleSeq_nonneg_not_unique_one`,
  `Papers.arxiv_1201_6580.cycleSeq_nonneg_not_unique_of_pos`:
  counterexamples for `n = 1` and all `n ≥ 1` showing that non-negativity of partial sums does not
  determine a unique cyclic rotation of a `CycleSeq n` and need not yield a Dyck path after
  discarding the leading `1`.
* `Papers.arxiv_1201_6580.existsUnique_rotate_hasPosNonemptyPartialSums`:
  Raney's Cycle Lemma establishing a unique rotation with strictly positive nonempty partial sums.
* `Papers.arxiv_1201_6580.cycleSeqEquivDyckProdFin`,
  `Papers.arxiv_1201_6580.card_dyckWord_mul_two_mul_add_one`:
  the explicit bijection `CycleSeq n ≃ { d : DyckWord // d.semilength = n } × Fin (2 * n + 1)` and
  the direct deduction `Fintype.card { d : DyckWord // d.semilength = n } * (2 * n + 1) =
  (2 * n + 1).choose (n + 1)`.

## Source correspondence

* `knuth.tex` (`arXiv:1201.6580v1`), Section 2 (line 76) and
  Section 4 (lines 352–356): formula `C_n = \frac{1}{2n+1}\binom{2n+1}{n+1}` and the parenthetical
  Cycle Lemma proof enumerating Dyck paths of length `2n`.

## Formalization Notes

* In `knuth.tex` (`arXiv:1201.6580v1`), Section 4, lines 354–356, the
  parenthetical summary writes: "Pick a sequence consisting of `n+1` `1`'s and `n` `-1`'s; take the
  unique rotation for which all partial sums are non-negative; discard the initial `1`; convert to
  a Dyck path." Because the sequence starts with an extra `1` before that initial `1` is discarded,
  requiring partial sums only to be non-negative (`≥ 0`) rather than strictly positive (`≥ 1`) on
  nonempty prefixes does not select a unique rotation whenever `n ≥ 1`: for instance, when `n = 1`,
  both rotations `[1, 1, -1]` and `[1, -1, 1]` have non-negative partial sums, and discarding the
  initial `1` of `[1, -1, 1]` leaves `[-1, 1]`, whose first partial sum is `-1 < 0`
  (`cycleSeq_nonneg_not_unique_one`, `cycleSeq_nonneg_not_unique_of_pos`). Requiring all nonempty
  partial sums to be strictly positive (`HasPosNonemptyPartialSums`) restores uniqueness and makes
  the tail after the initial `1` have non-negative partial sums
  (`existsUnique_rotate_hasPosNonemptyPartialSums`, `cycleSeqEquivDyckProdFin`).
-/

@[expose] public section

namespace Papers.arxiv_1201_6580

/-! ### Doyle's `(2n + 1)` Catalan binomial identity -/

/-- Multiplying the `n`-th Catalan number by `2 * n + 1` gives `(2 * n + 1).choose (n + 1)`. -/
theorem catalan_mul_two_mul_add_one (n : ℕ) :
    catalan n * (2 * n + 1) = (2 * n + 1).choose (n + 1) := by
  apply Nat.mul_left_cancel (Nat.succ_pos n)
  calc
    (n + 1) * (catalan n * (2 * n + 1))
      = (2 * n + 1) * ((n + 1) * catalan n) := by ring
    _ = (2 * n + 1) * (2 * n).choose n := by
      rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
    _ = (2 * n + 1).choose (n + 1) * (n + 1) := Nat.add_one_mul_choose_eq (2 * n) n
    _ = (n + 1) * (2 * n + 1).choose (n + 1) := mul_comm _ _

/-- The `n`-th Catalan number equals `(2 * n + 1).choose (n + 1) / (2 * n + 1)`. -/
theorem catalan_eq_choose_div_two_mul_add_one (n : ℕ) :
    catalan n = (2 * n + 1).choose (n + 1) / (2 * n + 1) := by
  rw [← catalan_mul_two_mul_add_one, Nat.mul_div_cancel _ (by positivity)]

/-! ### `±1` Cycle-Lemma sequences (`IsCycleSeq`, `CycleSeq`) -/

/-- Predicate characterizing integer lists whose entries are all `1` or `-1`, with `n + 1` entries
equal to `1` and `n` entries equal to `-1`. -/
def IsCycleSeq (n : ℕ) (w : List ℤ) : Prop :=
  (∀ x ∈ w, x = 1 ∨ x = -1) ∧ w.count 1 = n + 1 ∧ w.count (-1) = n

/-- Definitional unfolding of `IsCycleSeq`. -/
theorem isCycleSeq_def (n : ℕ) (w : List ℤ) :
    IsCycleSeq n w = ((∀ x ∈ w, x = 1 ∨ x = -1) ∧ w.count 1 = n + 1 ∧ w.count (-1) = n) :=
  rfl

/-- Logical characterization of `IsCycleSeq`. -/
@[simp, grind =]
theorem isCycleSeq_iff {n : ℕ} {w : List ℤ} :
    IsCycleSeq n w ↔ (∀ x ∈ w, x = 1 ∨ x = -1) ∧ w.count 1 = n + 1 ∧ w.count (-1) = n :=
  Iff.rfl

/-- Computable decidability of `IsCycleSeq n w`. -/
instance instDecidableIsCycleSeq (n : ℕ) (w : List ℤ) : Decidable (IsCycleSeq n w) :=
  decidable_of_iff _ isCycleSeq_iff.symm

private theorem length_eq_count_one_add_count_neg_one {u : List ℤ}
    (hu : ∀ x ∈ u, x = 1 ∨ x = -1) :
    u.length = u.count 1 + u.count (-1) := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    have hx : x = 1 ∨ x = -1 := hu x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y = 1 ∨ y = -1 := fun y hy ↦ hu y (List.mem_cons_of_mem x hy)
    rcases hx with rfl | rfl <;> simp [ih hxs] <;> omega

private theorem sum_eq_count_one_sub_count_neg_one {u : List ℤ}
    (hu : ∀ x ∈ u, x = 1 ∨ x = -1) :
    u.sum = (u.count 1 : ℤ) - (u.count (-1) : ℤ) := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    have hx : x = 1 ∨ x = -1 := hu x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y = 1 ∨ y = -1 := fun y hy ↦ hu y (List.mem_cons_of_mem x hy)
    rcases hx with rfl | rfl <;> simp [ih hxs] <;> omega

/-- Every sequence satisfying `IsCycleSeq n` has length `2 * n + 1`. -/
theorem IsCycleSeq.length_eq {n : ℕ} {w : List ℤ} (hw : IsCycleSeq n w) :
    w.length = 2 * n + 1 := by
  rw [length_eq_count_one_add_count_neg_one hw.1, hw.2.1, hw.2.2]
  omega

/-- Every sequence satisfying `IsCycleSeq n` has total sum `1`. -/
theorem IsCycleSeq.sum_eq_one {n : ℕ} {w : List ℤ} (hw : IsCycleSeq n w) :
    w.sum = 1 := by
  rw [sum_eq_count_one_sub_count_neg_one hw.1, hw.2.1, hw.2.2]
  push_cast
  ring

/-- Rotating a sequence satisfying `IsCycleSeq n` preserves `IsCycleSeq n`. -/
theorem IsCycleSeq.rotate {n : ℕ} {w : List ℤ} (hw : IsCycleSeq n w) (r : ℕ) :
    IsCycleSeq n (w.rotate r) := by
  refine ⟨fun x hx ↦ hw.1 x (List.mem_rotate.mp hx), ?_, ?_⟩
  · rw [(List.rotate_perm w r).count_eq, hw.2.1]
  · rw [(List.rotate_perm w r).count_eq, hw.2.2]

/-- The subtype of `±1` sequences of length `2 * n + 1` with `n + 1` ones and `n` minus-ones. -/
abbrev CycleSeq (n : ℕ) : Type := { w : List ℤ // IsCycleSeq n w }

private theorem count_eq_sum_map_ite {α : Type*} [DecidableEq α] (u : List α) (a : α) :
    u.count a = (u.map fun x ↦ if x = a then 1 else 0).sum := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, List.map_cons, List.sum_cons, ih, beq_iff_eq]
    split_ifs <;> omega

private theorem sum_ofFn_nat : ∀ {m : ℕ} (g : Fin m → ℕ),
    (List.ofFn g).sum = ∑ i : Fin m, g i
  | 0, _ => by simp
  | m + 1, g => by rw [List.ofFn_succ, List.sum_cons, sum_ofFn_nat, Fin.sum_univ_succ]

private theorem count_one_ofFn_ite {n : ℕ} (s : Finset (Fin (2 * n + 1))) :
    (List.ofFn fun i : Fin (2 * n + 1) ↦ if i ∈ s then (1 : ℤ) else -1).count 1 = s.card := by
  rw [count_eq_sum_map_ite, List.map_ofFn]
  have hfn :
      ((fun x : ℤ ↦ if x = 1 then (1 : ℕ) else 0) ∘
        fun i : Fin (2 * n + 1) ↦ if i ∈ s then (1 : ℤ) else -1) =
      fun i : Fin (2 * n + 1) ↦ if i ∈ s then 1 else 0 := by
    ext i
    simp only [Function.comp_apply]
    split_ifs <;> omega
  rw [hfn, sum_ofFn_nat]
  simp

private theorem isCycleSeq_ofFn_ite {n : ℕ} (s : Finset (Fin (2 * n + 1))) (hs : s.card = n + 1) :
    IsCycleSeq n (List.ofFn fun i : Fin (2 * n + 1) ↦ if i ∈ s then (1 : ℤ) else -1) := by
  let u := List.ofFn fun i : Fin (2 * n + 1) ↦ if i ∈ s then (1 : ℤ) else -1
  have hmem : ∀ x ∈ u, x = 1 ∨ x = -1 := by
    intro x hx
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    split_ifs <;> simp
  have hc1 : u.count 1 = n + 1 := by
    rw [count_one_ofFn_ite, hs]
  have hlen : u.length = 2 * n + 1 := List.length_ofFn
  have hcn1 : u.count (-1) = n := by
    have hsum := length_eq_count_one_add_count_neg_one hmem
    omega
  exact ⟨hmem, hc1, hcn1⟩

private theorem ofFn_onesPositions_eq {n : ℕ} (w : CycleSeq n) :
    (List.ofFn fun i : Fin (2 * n + 1) ↦
      if i ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) ↦
          w.1[j.val]'(by rw [w.2.length_eq]; exact j.isLt) = 1)
      then (1 : ℤ) else -1) = w.1 := by
  apply List.ext_getElem
  · simp [w.2.length_eq]
  · intro k hk1 hk2
    simp only [List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases w.2.1 w.1[k] (List.getElem_mem hk2) with h1 | hn1
    · simp [h1]
    · simp [hn1]

private theorem card_filter_getElem_eq_one {n : ℕ} (w : CycleSeq n) :
    (Finset.univ.filter fun i : Fin (2 * n + 1) ↦
      w.1[i.val]'(by rw [w.2.length_eq]; exact i.isLt) = 1).card = n + 1 := by
  rw [← count_one_ofFn_ite, ofFn_onesPositions_eq, w.2.2.1]

/-- Equivalence between `CycleSeq n` and `(n + 1)`-element subsets of `Fin (2 * n + 1)` recording
the indices of entries equal to `1`. -/
def cycleSeqEquivFinsetLen (n : ℕ) :
    CycleSeq n ≃ { s : Finset (Fin (2 * n + 1)) // s.card = n + 1 } where
  toFun w :=
    ⟨Finset.univ.filter fun i : Fin (2 * n + 1) ↦
        w.1[i.val]'(by rw [w.2.length_eq]; exact i.isLt) = 1,
      by exact card_filter_getElem_eq_one w⟩
  invFun s :=
    ⟨List.ofFn fun i : Fin (2 * n + 1) ↦ if i ∈ s.1 then (1 : ℤ) else -1,
      by exact isCycleSeq_ofFn_ite s.1 s.2⟩
  left_inv w := by exact Subtype.ext (ofFn_onesPositions_eq w)
  right_inv s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_ofFn]
    split_ifs with hi <;> simp [hi]

/-- Finite-type structure on `CycleSeq n`, transported from `(n + 1)`-subsets of
`Fin (2 * n + 1)`. -/
instance instFintypeCycleSeq (n : ℕ) : Fintype (CycleSeq n) :=
  Fintype.ofEquiv _ (cycleSeqEquivFinsetLen n).symm

/-- There are `(2 * n + 1).choose (n + 1)` sequences in `CycleSeq n`. -/
theorem card_cycleSeq (n : ℕ) :
    Fintype.card (CycleSeq n) = (2 * n + 1).choose (n + 1) := by
  rw [Fintype.card_congr (cycleSeqEquivFinsetLen n), Fintype.card_finset_len, Fintype.card_fin]

/-! ### Prefix-sum predicates & non-uniqueness under non-negativity -/

/-- Every prefix of `u` (including the empty prefix) has non-negative sum. -/
def HasNonnegPartialSums (u : List ℤ) : Prop :=
  ∀ k ≤ u.length, 0 ≤ (u.take k).sum

/-- Definitional unfolding of `HasNonnegPartialSums`. -/
theorem hasNonnegPartialSums_def (u : List ℤ) :
    HasNonnegPartialSums u = (∀ k ≤ u.length, 0 ≤ (u.take k).sum) :=
  rfl

/-- Logical characterization of `HasNonnegPartialSums`. -/
@[simp, grind =]
theorem hasNonnegPartialSums_iff {u : List ℤ} :
    HasNonnegPartialSums u ↔ ∀ k ≤ u.length, 0 ≤ (u.take k).sum :=
  Iff.rfl

/-- Computable decidability of `HasNonnegPartialSums u`. -/
instance instDecidableHasNonnegPartialSums (u : List ℤ) :
    Decidable (HasNonnegPartialSums u) :=
  decidable_of_iff (∀ k : Fin (u.length + 1), 0 ≤ (u.take k.val).sum)
    ⟨fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩,
      fun h k ↦ h k.val (Nat.le_of_lt_succ k.isLt)⟩

/-- Every nonempty prefix of `u` has non-negative sum. -/
def HasNonnegNonemptyPartialSums (u : List ℤ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ u.length → 0 ≤ (u.take k).sum

/-- Definitional unfolding of `HasNonnegNonemptyPartialSums`. -/
theorem hasNonnegNonemptyPartialSums_def (u : List ℤ) :
    HasNonnegNonemptyPartialSums u = (∀ k, 1 ≤ k → k ≤ u.length → 0 ≤ (u.take k).sum) :=
  rfl

/-- Logical characterization of `HasNonnegNonemptyPartialSums`. -/
@[simp, grind =]
theorem hasNonnegNonemptyPartialSums_iff {u : List ℤ} :
    HasNonnegNonemptyPartialSums u ↔ ∀ k, 1 ≤ k → k ≤ u.length → 0 ≤ (u.take k).sum :=
  Iff.rfl

/-- Computable decidability of `HasNonnegNonemptyPartialSums u`. -/
instance instDecidableHasNonnegNonemptyPartialSums (u : List ℤ) :
    Decidable (HasNonnegNonemptyPartialSums u) :=
  decidable_of_iff (∀ k : Fin (u.length + 1), 1 ≤ k.val → 0 ≤ (u.take k.val).sum)
    ⟨fun h k hk1 hkl ↦ h ⟨k, Nat.lt_succ_of_le hkl⟩ hk1,
      fun h k hk1 ↦ h k.val hk1 (Nat.le_of_lt_succ k.isLt)⟩

/-- Every nonempty prefix of `u` has strictly positive sum. -/
def HasPosNonemptyPartialSums (u : List ℤ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ u.length → 0 < (u.take k).sum

/-- Definitional unfolding of `HasPosNonemptyPartialSums`. -/
theorem hasPosNonemptyPartialSums_def (u : List ℤ) :
    HasPosNonemptyPartialSums u = (∀ k, 1 ≤ k → k ≤ u.length → 0 < (u.take k).sum) :=
  rfl

/-- Logical characterization of `HasPosNonemptyPartialSums`. -/
@[simp, grind =]
theorem hasPosNonemptyPartialSums_iff {u : List ℤ} :
    HasPosNonemptyPartialSums u ↔ ∀ k, 1 ≤ k → k ≤ u.length → 0 < (u.take k).sum :=
  Iff.rfl

/-- Computable decidability of `HasPosNonemptyPartialSums u`. -/
instance instDecidableHasPosNonemptyPartialSums (u : List ℤ) :
    Decidable (HasPosNonemptyPartialSums u) :=
  decidable_of_iff (∀ k : Fin (u.length + 1), 1 ≤ k.val → 0 < (u.take k.val).sum)
    ⟨fun h k hk1 hkl ↦ h ⟨k, Nat.lt_succ_of_le hkl⟩ hk1,
      fun h k hk1 ↦ h k.val hk1 (Nat.le_of_lt_succ k.isLt)⟩

/-- At `n = 1`, the sequence `[1, 1, -1]` in `CycleSeq 1` admits two distinct rotations (`0` and
`1`, giving `[1, 1, -1]` and `[1, -1, 1]`) that both start with `1` and satisfy both
`HasNonnegPartialSums` and `HasNonnegNonemptyPartialSums`, while discarding the initial `1` of
`[1, -1, 1]` yields `[-1, 1]` with negative first partial sum `-1`. -/
theorem cycleSeq_nonneg_not_unique_one :
    ∃ (w : CycleSeq 1) (r₁ r₂ : Fin 3),
      w.1 = [1, 1, -1] ∧
      r₁ = ⟨0, by omega⟩ ∧
      r₂ = ⟨1, by omega⟩ ∧
      r₁ ≠ r₂ ∧
      HasNonnegPartialSums (w.1.rotate r₁.val) ∧
      HasNonnegNonemptyPartialSums (w.1.rotate r₁.val) ∧
      HasNonnegPartialSums (w.1.rotate r₂.val) ∧
      HasNonnegNonemptyPartialSums (w.1.rotate r₂.val) ∧
      (w.1.rotate r₁.val).head? = some 1 ∧
      (w.1.rotate r₂.val).head? = some 1 ∧
      (w.1.rotate r₂.val).tail = [-1, 1] ∧
      (((w.1.rotate r₂.val).tail).take 1).sum = -1 ∧
      (((w.1.rotate r₂.val).tail).take 1).sum < 0 := by
  refine ⟨⟨[1, 1, -1], by decide⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
  decide

/-- For every `n ≥ 1`, there exist a sequence `w : CycleSeq n` and two distinct rotation indices
`r₁ ≠ r₂` in `Fin (2 * n + 1)` such that both rotated sequences start with `1` and satisfy both
`HasNonnegPartialSums` and `HasNonnegNonemptyPartialSums`, whereas discarding the initial `1` of
`w.1.rotate r₂.val` produces a list with a negative prefix sum. -/
theorem cycleSeq_nonneg_not_unique_of_pos {n : ℕ} (hn : 0 < n) :
    ∃ (w : CycleSeq n) (r₁ r₂ : Fin (2 * n + 1)),
      r₁ ≠ r₂ ∧
      HasNonnegPartialSums (w.1.rotate r₁.val) ∧
      HasNonnegNonemptyPartialSums (w.1.rotate r₁.val) ∧
      HasNonnegPartialSums (w.1.rotate r₂.val) ∧
      HasNonnegNonemptyPartialSums (w.1.rotate r₂.val) ∧
      (w.1.rotate r₁.val).head? = some 1 ∧
      (w.1.rotate r₂.val).head? = some 1 ∧
      ∃ k, 1 ≤ k ∧ k ≤ ((w.1.rotate r₂.val).tail).length ∧
        (((w.1.rotate r₂.val).tail).take k).sum < 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let wList : List ℤ := List.replicate (m + 2) 1 ++ List.replicate (m + 1) (-1)
  have hw : IsCycleSeq (m + 1) wList := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact Or.inl (List.eq_of_mem_replicate hx)
      · exact Or.inr (List.eq_of_mem_replicate hx)
    · simp [wList, List.count_replicate]
    · simp [wList, List.count_replicate]
  let r₁ : Fin (2 * (m + 1) + 1) := ⟨0, by omega⟩
  let r₂ : Fin (2 * (m + 1) + 1) := ⟨1, by omega⟩
  have hrot1 :
      wList.rotate 1 =
        List.replicate (m + 1) (1 : ℤ) ++ List.replicate (m + 1) (-1 : ℤ) ++
          List.replicate 1 (1 : ℤ) := by
    change (1 :: (List.replicate (m + 1) 1 ++ List.replicate (m + 1) (-1))).rotate 1 = _
    rw [List.rotate_cons_succ, List.rotate_zero]
    rfl
  have hr1_nonneg : HasNonnegPartialSums (wList.rotate r₁.val) := by
    intro k hk
    simp only [r₁, List.rotate_zero, wList, List.take_append, List.length_replicate,
      List.take_replicate, List.sum_append, List.sum_replicate, nsmul_eq_mul] at hk ⊢
    omega
  have hr2_nonneg : HasNonnegPartialSums (wList.rotate r₂.val) := by
    intro k _hk
    simp only [r₂, hrot1, List.take_append, List.length_append, List.length_replicate,
      List.take_replicate, List.sum_append, List.sum_replicate, nsmul_eq_mul]
    omega
  refine ⟨⟨wList, hw⟩, r₁, r₂, ?_, hr1_nonneg, fun k _ hk ↦ hr1_nonneg k hk,
    hr2_nonneg, fun k _ hk ↦ hr2_nonneg k hk, ?_, ?_, 2 * m + 1, by omega, ?_, ?_⟩
  · simp [r₁, r₂]
  · simp [r₁, wList, List.replicate_succ]
  · simp [r₂, hrot1, List.replicate_succ]
  · simp [r₂, hrot1, List.replicate_succ]
    omega
  · have htail :
        (wList.rotate r₂.val).tail =
          List.replicate m (1 : ℤ) ++ List.replicate (m + 1) (-1 : ℤ) ++
            List.replicate 1 (1 : ℤ) := by
      simp [r₂, hrot1, List.replicate_succ]
    rw [htail]
    simp only [List.take_append, List.length_append, List.length_replicate,
      List.take_replicate, List.sum_append, List.sum_replicate, nsmul_eq_mul]
    omega

/-! ### Sharp repaired Raney Cycle Lemma & combinatorial Dyck-word bijection -/

/-- Return the largest index in `Fin (m + 1)` attaining the minimum value of `f`. -/
def lastArgMin : {m : ℕ} → (Fin (m + 1) → ℤ) → Fin (m + 1)
  | 0, _ => 0
  | m + 1, f =>
    let r₀ := lastArgMin (fun i : Fin (m + 1) ↦ f i.castSucc)
    if f (Fin.last (m + 1)) ≤ f r₀.castSucc then Fin.last (m + 1) else r₀.castSucc

private theorem lastArgMin_spec :
    ∀ {m : ℕ} (f : Fin (m + 1) → ℤ),
      (∀ i, f (lastArgMin f) ≤ f i) ∧ (∀ i, lastArgMin f < i → f (lastArgMin f) < f i)
  | 0, f => by
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · have hi0 : i = 0 := Fin.ext (by omega)
      rw [hi0, lastArgMin]
    · have hi0 : i = 0 := Fin.ext (by omega)
      rw [hi0, lastArgMin] at hi
      exact absurd hi (lt_irrefl _)
  | m + 1, f => by
    obtain ⟨hmin, hlt⟩ := lastArgMin_spec (fun i : Fin (m + 1) ↦ f i.castSucc)
    set r₀ := lastArgMin (fun i : Fin (m + 1) ↦ f i.castSucc)
    simp only [lastArgMin]
    split_ifs with hlast
    · refine ⟨fun i ↦ ?_, fun i hi ↦ absurd hi (not_lt.mpr (Fin.le_last i))⟩
      refine Fin.lastCases le_rfl (fun j ↦ hlast.trans (hmin j)) i
    · push Not at hlast
      refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
      · refine Fin.lastCases hlast.le (fun j ↦ hmin j) i
      · refine Fin.lastCases (fun _ ↦ hlast) (fun j hj ↦ hlt j ?_) i hi
        exact Fin.castSucc_lt_castSucc_iff.mp hj

private theorem eq_lastArgMin_of_spec {m : ℕ} {f : Fin (m + 1) → ℤ} {r : Fin (m + 1)}
    (hr_min : ∀ i, f r ≤ f i) (hr_lt : ∀ i, r < i → f r < f i) :
    r = lastArgMin f := by
  obtain ⟨hl_min, hl_lt⟩ := lastArgMin_spec f
  rcases lt_trichotomy r (lastArgMin f) with h | h | h
  · exact absurd (hr_lt _ h) (not_lt.mpr (hl_min r))
  · exact h
  · exact absurd (hl_lt _ h) (not_lt.mpr (hr_min _))

private theorem rotate_take_sum_le {u : List ℤ} {r k : ℕ}
    (hr : r ≤ u.length) (hk : k ≤ u.length - r) :
    ((u.rotate r).take k).sum = (u.take (r + k)).sum - (u.take r).sum := by
  rw [List.rotate_eq_drop_append_take hr,
    List.take_append_of_le_length (by rw [List.length_drop]; exact hk)]
  have hsplit : u.take (r + k) = u.take r ++ (u.drop r).take k := List.take_add
  have hsum := congrArg List.sum hsplit
  rw [List.sum_append] at hsum
  omega

private theorem rotate_take_sum_gt {u : List ℤ} {r k : ℕ}
    (hr : r ≤ u.length) (hk1 : u.length - r ≤ k) (hk2 : k ≤ u.length) :
    ((u.rotate r).take k).sum =
      u.sum - (u.take r).sum + (u.take (k - (u.length - r))).sum := by
  rw [List.rotate_eq_drop_append_take hr, List.take_append, List.length_drop,
    List.take_of_length_le (by rw [List.length_drop]; exact hk1), List.take_take,
    Nat.min_eq_left (by omega), List.sum_append]
  have hfull : u.sum = (u.take r).sum + (u.drop r).sum := by
    conv_lhs => rw [← List.take_append_drop r u, List.sum_append]
  omega

private theorem hasPosNonemptyPartialSums_rotate_iff_spec {n : ℕ} (w : CycleSeq n)
    (r : Fin (2 * n + 1)) :
    HasPosNonemptyPartialSums (w.1.rotate r.val) ↔
      (∀ i : Fin (2 * n + 1), (w.1.take r.val).sum ≤ (w.1.take i.val).sum) ∧
      (∀ i : Fin (2 * n + 1), r < i → (w.1.take r.val).sum < (w.1.take i.val).sum) := by
  have hlen : w.1.length = 2 * n + 1 := w.2.length_eq
  have hsum : w.1.sum = 1 := w.2.sum_eq_one
  have hr_le : r.val ≤ w.1.length := by omega
  constructor
  · intro hpos
    have hpos' : ∀ k, 1 ≤ k → k ≤ 2 * n + 1 → 0 < ((w.1.rotate r.val).take k).sum := by
      intro k hk1 hk2
      exact hpos k hk1 (by rw [List.length_rotate, hlen]; exact hk2)
    have hlt : ∀ i : Fin (2 * n + 1), r < i →
        (w.1.take r.val).sum < (w.1.take i.val).sum := by
      intro i hri
      have hk := hpos' (i.val - r.val) (by omega) (by omega)
      rw [rotate_take_sum_le hr_le (by omega),
        show r.val + (i.val - r.val) = i.val by omega] at hk
      omega
    refine ⟨fun i ↦ ?_, hlt⟩
    rcases lt_trichotomy r i with hri | rfl | hir
    · exact (hlt i hri).le
    · exact le_rfl
    · rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · have hk := hpos' (2 * n + 1 - r.val) (by omega) (by omega)
        rw [rotate_take_sum_le hr_le (by omega),
          show r.val + (2 * n + 1 - r.val) = w.1.length by omega,
          List.take_length, hsum] at hk
        rw [hi0, List.take_zero, List.sum_nil]
        omega
      · have hk := hpos' (2 * n + 1 - r.val + i.val) (by omega) (by omega)
        rw [rotate_take_sum_gt hr_le (by omega) (by omega), hsum,
          show 2 * n + 1 - r.val + i.val - (w.1.length - r.val) = i.val by omega] at hk
        omega
  · rintro ⟨hmin, hlt⟩ k hk1 hk2
    rw [List.length_rotate, hlen] at hk2
    rcases lt_trichotomy k (2 * n + 1 - r.val) with hkl | hke | hkg
    · rw [rotate_take_sum_le hr_le (by omega)]
      have hi := hlt ⟨r.val + k, by omega⟩ (by simp [Fin.lt_def]; omega)
      dsimp only at hi
      omega
    · rw [hke, rotate_take_sum_le hr_le (by omega),
        show r.val + (2 * n + 1 - r.val) = w.1.length by omega,
        List.take_length, hsum]
      have h0 := hmin ⟨0, by omega⟩
      simp only [List.take_zero, List.sum_nil] at h0
      omega
    · rw [rotate_take_sum_gt hr_le (by omega) (by omega), hsum]
      have hm := hmin ⟨k - (w.1.length - r.val), by omega⟩
      dsimp only at hm
      omega

/-- The unique cyclic rotation index `r : Fin (2 * n + 1)` for which `w.1.rotate r.val` has
strictly positive nonempty partial sums, computed as the largest index attaining the minimum
prefix sum of `w.1`. -/
def canonicalRotation {n : ℕ} (w : CycleSeq n) : Fin (2 * n + 1) :=
  lastArgMin (m := 2 * n) fun i : Fin (2 * n + 1) ↦ (w.1.take i.val).sum

/-- Rotating `w : CycleSeq n` by `canonicalRotation w` yields strictly positive nonempty partial
sums. -/
theorem hasPosNonemptyPartialSums_rotate_canonicalRotation {n : ℕ} (w : CycleSeq n) :
    HasPosNonemptyPartialSums (w.1.rotate (canonicalRotation w).val) := by
  rw [hasPosNonemptyPartialSums_rotate_iff_spec, canonicalRotation]
  exact lastArgMin_spec (m := 2 * n) (fun i : Fin (2 * n + 1) ↦ (w.1.take i.val).sum)

/-- A rotation index `r : Fin (2 * n + 1)` produces strictly positive nonempty partial sums on
`w : CycleSeq n` if and only if `r = canonicalRotation w`. -/
theorem hasPosNonemptyPartialSums_rotate_iff {n : ℕ} (w : CycleSeq n) (r : Fin (2 * n + 1)) :
    HasPosNonemptyPartialSums (w.1.rotate r.val) ↔ r = canonicalRotation w := by
  constructor
  · intro hr
    obtain ⟨hmin, hlt⟩ := (hasPosNonemptyPartialSums_rotate_iff_spec w r).mp hr
    rw [canonicalRotation]
    exact eq_lastArgMin_of_spec (m := 2 * n) hmin hlt
  · rintro rfl
    exact hasPosNonemptyPartialSums_rotate_canonicalRotation w

/-- **Raney's Cycle Lemma** for `CycleSeq n`: every sequence of `n + 1` ones and `n` minus-ones
has a unique cyclic rotation `r : Fin (2 * n + 1)` all of whose nonempty prefixes have strictly
positive sum. -/
theorem existsUnique_rotate_hasPosNonemptyPartialSums {n : ℕ} (w : CycleSeq n) :
    ∃! r : Fin (2 * n + 1), HasPosNonemptyPartialSums (w.1.rotate r.val) :=
  ⟨canonicalRotation w, hasPosNonemptyPartialSums_rotate_canonicalRotation w,
    fun _ hr ↦ (hasPosNonemptyPartialSums_rotate_iff w _).mp hr⟩

/-- Map a `DyckStep` to `1` (for `U`) or `-1` (for `D`). -/
def dyckStepToInt : DyckStep → ℤ
  | .U => 1
  | .D => -1

/-- Evaluation of `dyckStepToInt` on `DyckStep.U`. -/
@[simp]
theorem dyckStepToInt_U : dyckStepToInt .U = 1 := rfl

/-- Evaluation of `dyckStepToInt` on `DyckStep.D`. -/
@[simp]
theorem dyckStepToInt_D : dyckStepToInt .D = -1 := rfl

/-- Map an integer step (`1` or `-1`) to `DyckStep.U` (when equal to `1`) or `DyckStep.D`
otherwise. -/
def intToDyckStep (x : ℤ) : DyckStep :=
  if x = 1 then .U else .D

/-- Evaluation of `intToDyckStep` on `1`. -/
@[simp]
theorem intToDyckStep_one : intToDyckStep 1 = .U := rfl

/-- Evaluation of `intToDyckStep` on `-1`. -/
@[simp]
theorem intToDyckStep_neg_one : intToDyckStep (-1) = .D := rfl

private theorem intToDyckStep_dyckStepToInt (s : DyckStep) :
    intToDyckStep (dyckStepToInt s) = s := by
  cases s <;> rfl

private theorem map_intToDyckStep_dyckStepToInt (l : List DyckStep) :
    (l.map dyckStepToInt).map intToDyckStep = l := by
  rw [List.map_map]
  convert List.map_id l
  ext s
  exact intToDyckStep_dyckStepToInt s

private theorem map_dyckStepToInt_intToDyckStep {u : List ℤ}
    (hu : ∀ x ∈ u, x = 1 ∨ x = -1) :
    (u.map intToDyckStep).map dyckStepToInt = u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = 1 ∨ x = -1 := hu x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y = 1 ∨ y = -1 := fun y hy ↦ hu y (List.mem_cons_of_mem x hy)
    rcases hx with rfl | rfl <;> simp [ih hxs]

private theorem mem_map_dyckStepToInt {l : List DyckStep} {x : ℤ}
    (hx : x ∈ l.map dyckStepToInt) :
    x = 1 ∨ x = -1 := by
  rw [List.mem_map] at hx
  rcases hx with ⟨s, _, rfl⟩
  cases s <;> simp

private theorem count_one_map_dyckStepToInt (l : List DyckStep) :
    (l.map dyckStepToInt).count 1 = l.count .U := by
  induction l with
  | nil => rfl
  | cons s ls ih => cases s <;> simp [ih]

private theorem count_neg_one_map_dyckStepToInt (l : List DyckStep) :
    (l.map dyckStepToInt).count (-1) = l.count .D := by
  induction l with
  | nil => rfl
  | cons s ls ih => cases s <;> simp [ih]

private theorem count_U_map_intToDyckStep {u : List ℤ} (hu : ∀ x ∈ u, x = 1 ∨ x = -1) :
    (u.map intToDyckStep).count .U = u.count 1 := by
  rw [← count_one_map_dyckStepToInt, map_dyckStepToInt_intToDyckStep hu]

private theorem count_D_map_intToDyckStep {u : List ℤ} (hu : ∀ x ∈ u, x = 1 ∨ x = -1) :
    (u.map intToDyckStep).count .D = u.count (-1) := by
  rw [← count_neg_one_map_dyckStepToInt, map_dyckStepToInt_intToDyckStep hu]

private theorem isCycleSeq_cons_dyckWord {n : ℕ} (d : DyckWord) (hd : d.semilength = n) :
    IsCycleSeq n ((1 : ℤ) :: d.toList.map dyckStepToInt) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl rfl
    · exact mem_map_dyckStepToInt hx
  · rw [List.count_cons_self, count_one_map_dyckStepToInt, ← hd]
    rfl
  · rw [List.count_cons_of_ne (by decide), count_neg_one_map_dyckStepToInt,
      ← DyckWord.semilength_eq_count_D, hd]

private theorem hasPosNonemptyPartialSums_cons_dyckWord (d : DyckWord) :
    HasPosNonemptyPartialSums ((1 : ℤ) :: d.toList.map dyckStepToInt) := by
  intro k hk1 _hk2
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [List.take_succ_cons, List.sum_cons, ← List.map_take,
    sum_eq_count_one_sub_count_neg_one (fun _ hx ↦ mem_map_dyckStepToInt hx),
    count_one_map_dyckStepToInt, count_neg_one_map_dyckStepToInt]
  have hle := d.count_D_le_count_U i
  omega

private theorem cons_tail_of_isCycleSeq_of_pos {n : ℕ} {v : List ℤ}
    (hv : IsCycleSeq n v) (hpos : HasPosNonemptyPartialSums v) :
    (1 : ℤ) :: v.tail = v := by
  rcases v with _ | ⟨x, tl⟩
  · have hlen := hv.length_eq
    simp at hlen
  · have h1 : 0 < x := by
      have hk := hpos 1 le_rfl (by simp)
      simpa using hk
    rcases hv.1 x List.mem_cons_self with rfl | rfl
    · rfl
    · omega

private theorem tail_map_count_U_eq_count_D {n : ℕ} {v : List ℤ}
    (hv : IsCycleSeq n v) (hpos : HasPosNonemptyPartialSums v) :
    (v.tail.map intToDyckStep).count .U = (v.tail.map intToDyckStep).count .D := by
  have hcons : (1 : ℤ) :: v.tail = v := cons_tail_of_isCycleSeq_of_pos hv hpos
  have hmem : ∀ x ∈ v.tail, x = 1 ∨ x = -1 := fun x hx ↦
    hv.1 x (hcons ▸ List.mem_cons_of_mem 1 hx)
  have hc1 : v.tail.count 1 = n := by
    have h := hv.2.1
    rw [← hcons, List.count_cons_self] at h
    omega
  have hcn1 : v.tail.count (-1) = n := by
    have h := hv.2.2
    rw [← hcons, List.count_cons_of_ne (by decide)] at h
    exact h
  rw [count_U_map_intToDyckStep hmem, count_D_map_intToDyckStep hmem, hc1, hcn1]

private theorem tail_map_count_D_le_count_U {n : ℕ} {v : List ℤ}
    (hv : IsCycleSeq n v) (hpos : HasPosNonemptyPartialSums v) (i : ℕ) :
    ((v.tail.map intToDyckStep).take i).count .D ≤
      ((v.tail.map intToDyckStep).take i).count .U := by
  have hcons : (1 : ℤ) :: v.tail = v := cons_tail_of_isCycleSeq_of_pos hv hpos
  have hmem : ∀ x ∈ v.tail, x = 1 ∨ x = -1 := fun x hx ↦
    hv.1 x (hcons ▸ List.mem_cons_of_mem 1 hx)
  rcases le_or_gt i v.tail.length with hi | hi
  · have hmem_take : ∀ x ∈ v.tail.take i, x = 1 ∨ x = -1 :=
      fun x hx ↦ hmem x (List.mem_of_mem_take hx)
    rw [← List.map_take, count_D_map_intToDyckStep hmem_take,
      count_U_map_intToDyckStep hmem_take]
    have hk := hpos (i + 1) (by omega) (by rw [← hcons, List.length_cons]; omega)
    rw [← hcons, List.take_succ_cons, List.sum_cons,
      sum_eq_count_one_sub_count_neg_one hmem_take] at hk
    omega
  · rw [List.take_of_length_le (by rw [List.length_map]; omega),
      tail_map_count_U_eq_count_D hv hpos]

private theorem tail_map_count_U_eq {n : ℕ} {v : List ℤ}
    (hv : IsCycleSeq n v) (hpos : HasPosNonemptyPartialSums v) :
    (v.tail.map intToDyckStep).count .U = n := by
  have hcons : (1 : ℤ) :: v.tail = v := cons_tail_of_isCycleSeq_of_pos hv hpos
  have hmem : ∀ x ∈ v.tail, x = 1 ∨ x = -1 := fun x hx ↦
    hv.1 x (hcons ▸ List.mem_cons_of_mem 1 hx)
  have hc1 : v.tail.count 1 = n := by
    have h := hv.2.1
    rw [← hcons, List.count_cons_self] at h
    omega
  rw [count_U_map_intToDyckStep hmem, hc1]

private theorem rotate_sub_rotate_cancel {u : List ℤ} {L : ℕ} (hu : u.length = L) (s : Fin L) :
    (u.rotate ((L - s.val) % L)).rotate s.val = u := by
  rw [List.rotate_rotate, ← List.rotate_mod, hu, Nat.mod_add_mod,
    Nat.sub_add_cancel s.isLt.le, Nat.mod_self, List.rotate_zero]

private theorem rotate_add_sub_cancel {u : List ℤ} {L : ℕ} (hu : u.length = L) (s : Fin L) :
    (u.rotate s.val).rotate ((L - s.val) % L) = u := by
  rw [List.rotate_rotate, ← List.rotate_mod, hu, Nat.add_mod_mod,
    Nat.add_sub_cancel' s.isLt.le, Nat.mod_self, List.rotate_zero]

/-- Explicit combinatorial bijection between `CycleSeq n` and pairs `(d, s)` consisting of a Dyck
word `d` of semilength `n` and a cyclic rotation index `s : Fin (2 * n + 1)`. The forward map
rotates `w` by `s = canonicalRotation w`, discards its leading `1`, and converts `1 ↦ U`,
`-1 ↦ D`; the inverse map prepends `1` to the `±1` encoding of `d` and rotates right by `s`. -/
def cycleSeqEquivDyckProdFin (n : ℕ) :
    CycleSeq n ≃ { d : DyckWord // d.semilength = n } × Fin (2 * n + 1) where
  toFun w :=
    (⟨{ toList := ((w.1.rotate (canonicalRotation w).val).tail).map intToDyckStep
        count_U_eq_count_D := by
          exact tail_map_count_U_eq_count_D (w.2.rotate (canonicalRotation w).val)
            (hasPosNonemptyPartialSums_rotate_canonicalRotation w)
        count_D_le_count_U := by
          exact tail_map_count_D_le_count_U (w.2.rotate (canonicalRotation w).val)
            (hasPosNonemptyPartialSums_rotate_canonicalRotation w) },
      by
        exact tail_map_count_U_eq (w.2.rotate (canonicalRotation w).val)
          (hasPosNonemptyPartialSums_rotate_canonicalRotation w)⟩,
      canonicalRotation w)
  invFun p :=
    ⟨((1 : ℤ) :: p.1.1.toList.map dyckStepToInt).rotate ((2 * n + 1 - p.2.val) % (2 * n + 1)),
      by exact (isCycleSeq_cons_dyckWord p.1.1 p.1.2).rotate _⟩
  left_inv w := by
    apply Subtype.ext
    set s := canonicalRotation w
    have hcons :
        (1 : ℤ) :: (w.1.rotate s.val).tail = w.1.rotate s.val :=
      cons_tail_of_isCycleSeq_of_pos (w.2.rotate s.val)
        (hasPosNonemptyPartialSums_rotate_canonicalRotation w)
    have hmem : ∀ x ∈ (w.1.rotate s.val).tail, x = 1 ∨ x = -1 := fun x hx ↦
      (w.2.rotate s.val).1 x (hcons ▸ List.mem_cons_of_mem 1 hx)
    change ((1 : ℤ) :: (((w.1.rotate s.val).tail).map intToDyckStep).map dyckStepToInt).rotate
        ((2 * n + 1 - s.val) % (2 * n + 1)) = w.1
    rw [map_dyckStepToInt_intToDyckStep hmem, hcons,
      rotate_add_sub_cancel w.2.length_eq s]
  right_inv := fun ⟨d, s⟩ ↦ by
    set v : List ℤ := (1 : ℤ) :: d.1.toList.map dyckStepToInt
    have hv_cyc : IsCycleSeq n v := isCycleSeq_cons_dyckWord d.1 d.2
    have hv_pos : HasPosNonemptyPartialSums v := hasPosNonemptyPartialSums_cons_dyckWord d.1
    let w : CycleSeq n :=
      ⟨v.rotate ((2 * n + 1 - s.val) % (2 * n + 1)), hv_cyc.rotate _⟩
    have hrot : w.1.rotate s.val = v :=
      rotate_sub_rotate_cancel hv_cyc.length_eq s
    have hs : canonicalRotation w = s := by
      symm
      rw [← hasPosNonemptyPartialSums_rotate_iff w s, hrot]
      exact hv_pos
    ext : 1
    · apply Subtype.ext
      apply DyckWord.ext
      change ((w.1.rotate (canonicalRotation w).val).tail).map intToDyckStep = d.1.toList
      rw [hs, hrot]
      exact map_intToDyckStep_dyckStepToInt d.1.toList
    · exact hs

/-- Evaluating the inverse of `cycleSeqEquivDyckProdFin` on `(d, s)` prepends `1` to the `±1`
encoding of `d` and rotates by `(2 * n + 1 - s.val) % (2 * n + 1)`. -/
@[simp]
theorem cycleSeqEquivDyckProdFin_symm_val (n : ℕ)
    (d : { d : DyckWord // d.semilength = n }) (s : Fin (2 * n + 1)) :
    ((cycleSeqEquivDyckProdFin n).symm (d, s)).1 =
      ((1 : ℤ) :: d.1.toList.map dyckStepToInt).rotate ((2 * n + 1 - s.val) % (2 * n + 1)) :=
  rfl

/-- The second component of `cycleSeqEquivDyckProdFin n w` is `canonicalRotation w`. -/
@[simp]
theorem cycleSeqEquivDyckProdFin_snd (n : ℕ) (w : CycleSeq n) :
    (cycleSeqEquivDyckProdFin n w).2 = canonicalRotation w :=
  rfl

/-- The underlying `DyckStep` list of the first component of `cycleSeqEquivDyckProdFin n w` is
obtained by rotating `w` by `canonicalRotation w`, discarding the initial `1`, and mapping steps
via `intToDyckStep`. -/
@[simp]
theorem cycleSeqEquivDyckProdFin_fst_toList (n : ℕ) (w : CycleSeq n) :
    (cycleSeqEquivDyckProdFin n w).1.1.toList =
      ((w.1.rotate (canonicalRotation w).val).tail).map intToDyckStep :=
  rfl

/-- Direct Cycle-Lemma proof that `(2 * n + 1)` times the number of Dyck words of semilength `n`
equals `(2 * n + 1).choose (n + 1)`, deduced from `cycleSeqEquivDyckProdFin` and
`card_cycleSeq`. -/
theorem card_dyckWord_mul_two_mul_add_one (n : ℕ) :
    Fintype.card { d : DyckWord // d.semilength = n } * (2 * n + 1) =
      (2 * n + 1).choose (n + 1) := by
  calc
    Fintype.card { d : DyckWord // d.semilength = n } * (2 * n + 1)
      = Fintype.card ({ d : DyckWord // d.semilength = n } × Fin (2 * n + 1)) := by
        rw [Fintype.card_prod, Fintype.card_fin]
    _ = Fintype.card (CycleSeq n) :=
        (Fintype.card_congr (cycleSeqEquivDyckProdFin n)).symm
    _ = (2 * n + 1).choose (n + 1) := card_cycleSeq n

end Papers.arxiv_1201_6580

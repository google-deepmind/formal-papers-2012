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

public import CslibFrontier.Algorithms.WordRAM.RadixSort.Model
public import CslibFrontier.Algorithms.WordRAM.RadixSort.Program
public import Papers.arxiv_1206_3511.CountingSort

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# LSD RADIX Sort (Section 2.5, Algorithm 4)

This module formalizes Section 2.5 ("RADIX sort", `main.tex:220-244`, Algorithm 4
`\label{radixalgo}`) and the RADIX-sort complexity statements in Section 2.1 (`main.tex:117, 119`)
of Panu Horsmalahti, *Comparison of Bucket Sort and RADIX Sort* (`arXiv:1206.3511`):

- `digitBase k i v = (v / k ^ i) % k`: base-`k` digit extraction, generalizing binary
  `Cslib.Algorithms.WordRAM.RadixSort.digit`.
- `radixSortWithM`: generic `d`-pass least-significant-digit (LSD) radix sort parameterized by
  any stable digit-sorting subroutine (`main.tex:227, 231-236`), proving the pass-by-pass
  stability invariant modulo `k^m` and full correctness + stability for keys `< k^d`.
- `radixSortAlgM`: Algorithm 4 instantiated with counting sort (`countingSortRangeM`,
  `main.tex:224, 243`), proving exact step count `d * (2n + 2k - 1)`, exact `Θ(d(n + k))`
  complexity (`main.tex:119, 243`), complete input-order invariance (`main.tex:52, 74, 327, 363`),
  range monotonicity via `digitsNeeded k M = Nat.log k M + 1` (`main.tex:327, 345`), and exact
  equivalence with `Cslib.Algorithms.WordRAM.RadixSort.passes` at base `k = 2`.
- `DateRecord` three-pass `(day, month, year)` lexicographic record sorting (`main.tex:222`).
-/

public section

namespace Papers.arxiv_1206_3511

open Cslib.Algorithms.Lean

/-! ## Base-`k` Digits and Generic LSD RADIX Sort (`main.tex:220-240`) -/

/-- The `i`-th base-`k` digit (0-indexed from least significant) of `v`. -/
def digitBase (k i v : ℕ) : ℕ :=
  (v / k ^ i) % k

/-- Every base-`k` digit is strictly less than `k` when `0 < k`. -/
theorem digitBase_lt {k : ℕ} (hk : 0 < k) (i v : ℕ) : digitBase k i v < k :=
  Nat.mod_lt _ hk

/-- For base `k = 2`, `digitBase 2` coincides identically with
`Cslib.Algorithms.WordRAM.RadixSort.digit`. -/
theorem digitBase_two_eq (i v : ℕ) :
    digitBase 2 i v = Cslib.Algorithms.WordRAM.RadixSort.digit i v := by rfl

/-- Base-`k` digit decomposition of `v % k ^ (i + 1)`. -/
theorem mod_pow_succ_eq (k i v : ℕ) :
    v % k ^ (i + 1) = v % k ^ i + k ^ i * digitBase k i v := by
  rw [Nat.pow_succ, Nat.mod_mul, digitBase]

private theorem mod_pow_succ_le_iff {k : ℕ} (hk : 0 < k) (i u v : ℕ) :
    u % k ^ (i + 1) ≤ v % k ^ (i + 1) ↔
      toLex (digitBase k i u, u % k ^ i) ≤
        toLex (digitBase k i v, v % k ^ i) := by
  simp only [mod_pow_succ_eq, Prod.Lex.le_iff, ofLex_toLex]
  have hpow : 0 < k ^ i := Nat.pow_pos hk
  have hu : u % k ^ i < k ^ i := Nat.mod_lt u hpow
  have hv : v % k ^ i < k ^ i := Nat.mod_lt v hpow
  constructor
  · intro hle
    rcases lt_trichotomy (digitBase k i u) (digitBase k i v) with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, by rw [heq] at hle; omega⟩
    · have h1 : k ^ i * digitBase k i v + k ^ i ≤ k ^ i * digitBase k i u := by
        simpa [Nat.mul_add, mul_one] using Nat.mul_le_mul_left (k ^ i) hgt
      have h2 : v % k ^ i + k ^ i * digitBase k i v < k ^ i * digitBase k i u :=
        lt_of_lt_of_le (by rw [Nat.add_comm]; exact Nat.add_lt_add_left hv _) h1
      have h3 : v % k ^ i + k ^ i * digitBase k i v < u % k ^ i + k ^ i * digitBase k i u :=
        lt_of_lt_of_le h2 (Nat.le_add_left _ _)
      exact absurd hle (not_le.mpr h3)
  · rintro (hlt | ⟨heq, hrem⟩)
    · have h1 : k ^ i * digitBase k i u + k ^ i ≤ k ^ i * digitBase k i v := by
        simpa [Nat.mul_add, mul_one] using Nat.mul_le_mul_left (k ^ i) hlt
      have h2 : u % k ^ i + k ^ i * digitBase k i u < k ^ i * digitBase k i v :=
        lt_of_lt_of_le (by rw [Nat.add_comm]; exact Nat.add_lt_add_left hu _) h1
      exact le_of_lt (lt_of_lt_of_le h2 (Nat.le_add_left _ _))
    · rw [heq]
      omega

private theorem mod_pow_succ_eq_iff {k : ℕ} (hk : 0 < k) (i u v : ℕ) :
    u % k ^ (i + 1) = v % k ^ (i + 1) ↔
      toLex (digitBase k i u, u % k ^ i) =
        toLex (digitBase k i v, v % k ^ i) := by
  constructor
  · intro heq
    exact le_antisymm
      ((mod_pow_succ_le_iff hk i u v).mp heq.le)
      ((mod_pow_succ_le_iff hk i v u).mp heq.ge)
  · intro heq
    exact le_antisymm
      ((mod_pow_succ_le_iff hk i u v).mpr heq.le)
      ((mod_pow_succ_le_iff hk i v u).mpr heq.ge)

/-- Generic `d`-pass LSD RADIX sort (Algorithm 4, `main.tex:229-240`) parameterized by base `k`,
key `key`, and a step-counted digit-sorting subroutine `digitSort`. Performs passes
`0, 1, ..., d - 1` from least significant digit to most significant digit. -/
def radixSortWithM {α : Type*} (k : ℕ) (key : α → ℕ)
    (digitSort : (α → ℕ) → List α → TimeM ℕ (List α)) : ℕ → List α → TimeM ℕ (List α)
  | 0, xs => pure xs
  | d + 1, xs => do
    let ys ← radixSortWithM k key digitSort d xs
    digitSort (fun a ↦ digitBase k d (key a)) ys

/-- Pure output list of `radixSortWithM`. -/
def radixSortWith {α : Type*} (k : ℕ) (key : α → ℕ)
    (digitSort : (α → ℕ) → List α → List α) : ℕ → List α → List α
  | 0, xs => xs
  | d + 1, xs => digitSort (fun a ↦ digitBase k d (key a)) (radixSortWith k key digitSort d xs)

/-- Pure return value of `radixSortWithM`. -/
theorem radixSortWithM_ret {α : Type*} (k : ℕ) (key : α → ℕ)
    (digitSort : (α → ℕ) → List α → TimeM ℕ (List α)) (d : ℕ) (xs : List α) :
    (radixSortWithM k key digitSort d xs).ret =
      radixSortWith k key (fun f l ↦ (digitSort f l).ret) d xs := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp [radixSortWithM, radixSortWith, ih]

/-- Pass-by-pass inductive invariant of Algorithm 4 (`main.tex:224-227`): after `m` LSD passes
with any stable base-`k` digit sort (`0 < k`), the output is a stable sort of `xs` with respect
to the low-order residue `fun a ↦ key a % k ^ m`. -/
theorem radixSortWith_mod_isStableSort {α : Type*} {k : ℕ} (hk : 0 < k) (key : α → ℕ)
    (digitSort : (α → ℕ) → List α → List α)
    (hdigit : ∀ f : α → ℕ, (∀ a, f a < k) → IsStableSort f (digitSort f)) (m : ℕ) :
    IsStableSort (fun a ↦ key a % k ^ m) (radixSortWith k key digitSort m) := by
  induction m with
  | zero =>
    rw [isStableSort_iff, isSortingAlgo_iff]
    refine ⟨⟨fun xs ↦ List.Perm.refl xs, fun xs ↦ ?_⟩, fun _ _ ↦ rfl⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj _
    simp [radixSortWith, Nat.mod_one]
  | succ m ih =>
    have hd : IsStableSort (fun a ↦ digitBase k m (key a))
        (digitSort (fun a ↦ digitBase k m (key a))) :=
      hdigit (fun a ↦ digitBase k m (key a)) (fun a ↦ digitBase_lt hk m (key a))
    have hlex := hd.comp_lex ih
    rw [isStableSort_iff, isSortingAlgo_iff]
    refine ⟨⟨fun xs ↦ hlex.perm xs, fun xs ↦ ?_⟩, fun xs r ↦ ?_⟩
    · exact (hlex.pairwise xs).imp fun h ↦ (mod_pow_succ_le_iff hk m _ _).mpr h
    · by_cases hr : r < k ^ (m + 1)
      · have hfilt : ∀ l : List α,
            l.filter (fun a ↦ decide (key a % k ^ (m + 1) = r)) =
              l.filter (fun a ↦ decide (toLex (digitBase k m (key a), key a % k ^ m) =
                toLex (digitBase k m r, r % k ^ m))) := by
          intro l
          refine List.filter_congr fun a _ ↦ ?_
          have hr_mod : r % k ^ (m + 1) = r := Nat.mod_eq_of_lt hr
          have hiff : key a % k ^ (m + 1) = r ↔
              toLex (digitBase k m (key a), key a % k ^ m) =
                toLex (digitBase k m r, r % k ^ m) := by
            conv_lhs => rw [← hr_mod]
            exact mod_pow_succ_eq_iff hk m (key a) r
          simp [hiff]
        rw [hfilt, hfilt]
        exact hlex.filter_eq xs (toLex (digitBase k m r, r % k ^ m))
      · have hnil : ∀ l : List α, l.filter (fun a ↦ decide (key a % k ^ (m + 1) = r)) = [] := by
          intro l
          rw [List.filter_eq_nil_iff]
          intro a _
          have hlt : key a % k ^ (m + 1) < k ^ (m + 1) := Nat.mod_lt _ (Nat.pow_pos hk)
          simp only [decide_eq_true_eq]
          omega
        rw [hnil, hnil]

/-- Main correctness and stability theorem for Algorithm 4 (`RADIX-SORT`, `main.tex:225, 227`):
if `0 < k`, `digitSort` stably sorts keys in `0 .. k - 1`, and every element has at most `d`
base-`k` digits (`key a < k ^ d`), then `d` passes produce a sorted, stable permutation of `xs`. -/
theorem radixSortWith_correct_and_stable {α : Type*} {k : ℕ} (hk : 0 < k) (key : α → ℕ)
    (digitSort : (α → ℕ) → List α → List α)
    (hdigit : ∀ f : α → ℕ, (∀ a, f a < k) → IsStableSort f (digitSort f)) (d : ℕ)
    {xs : List α} (hbound : ∀ a ∈ xs, key a < k ^ d) :
    (radixSortWith k key digitSort d xs).Perm xs ∧
      (radixSortWith k key digitSort d xs).Pairwise (fun a b ↦ key a ≤ key b) ∧
      ∀ v : ℕ, (radixSortWith k key digitSort d xs).filter (fun a ↦ decide (key a = v)) =
        xs.filter (fun a ↦ decide (key a = v)) := by
  have hmod := radixSortWith_mod_isStableSort hk key digitSort hdigit d
  have hperm : (radixSortWith k key digitSort d xs).Perm xs := hmod.perm xs
  have hpw : (radixSortWith k key digitSort d xs).Pairwise (fun a b ↦ key a ≤ key b) :=
    (hmod.pairwise xs).imp_of_mem fun {a b} ha hb hle ↦ by
      have ha' := hbound a (hperm.mem_iff.mp ha)
      have hb' := hbound b (hperm.mem_iff.mp hb)
      rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hle
  have hstab : ∀ v : ℕ, (radixSortWith k key digitSort d xs).filter (fun a ↦ decide (key a = v)) =
      xs.filter (fun a ↦ decide (key a = v)) := by
    intro v
    by_cases hv : v < k ^ d
    · have hlhs : (radixSortWith k key digitSort d xs).filter (fun a ↦ decide (key a = v)) =
          (radixSortWith k key digitSort d xs).filter (fun a ↦ decide (key a % k ^ d = v)) := by
        refine List.filter_congr fun a ha ↦ ?_
        rw [Nat.mod_eq_of_lt (hbound a (hperm.mem_iff.mp ha))]
      have hrhs : xs.filter (fun a ↦ decide (key a = v)) =
          xs.filter (fun a ↦ decide (key a % k ^ d = v)) := by
        refine List.filter_congr fun a ha ↦ ?_
        rw [Nat.mod_eq_of_lt (hbound a ha)]
      rw [hlhs, hrhs, hmod.filter_eq xs v]
    · have hlhs : (radixSortWith k key digitSort d xs).filter (fun a ↦ decide (key a = v)) =
          [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        have ha' := hbound a (hperm.mem_iff.mp ha)
        simp only [decide_eq_true_eq]
        omega
      have hrhs : xs.filter (fun a ↦ decide (key a = v)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        have ha' := hbound a ha
        simp only [decide_eq_true_eq]
        omega
      rw [hlhs, hrhs]
  exact ⟨hperm, hpw, hstab⟩

/-! ## Algorithm 4 with Counting Sort (`main.tex:224, 243`) -/

/-- Algorithm 4 (`RADIX-SORT(A, d)`) instantiated with Algorithm 3 (`countingSortRangeM`) on
base-`k` digits `0 .. k - 1` (`main.tex:224, 243`). -/
def radixSortAlgM {α : Type*} (key : α → ℕ) (k d : ℕ) (xs : List α) : TimeM ℕ (List α) :=
  radixSortWithM k key (fun f l ↦ countingSortRangeM f k l) d xs

/-- Pure output list of `radixSortAlgM`. -/
def radixSortAlg {α : Type*} (key : α → ℕ) (k d : ℕ) (xs : List α) : List α :=
  (radixSortAlgM key k d xs).ret

/-- Correctness and stability of Algorithm 4 with counting sort (`main.tex:224-227, 243`). -/
theorem radixSortAlg_correct_and_stable {α : Type*} (key : α → ℕ) {k : ℕ} (hk : 0 < k) (d : ℕ)
    {xs : List α} (hbound : ∀ a ∈ xs, key a < k ^ d) :
    (radixSortAlg key k d xs).Perm xs ∧
      (radixSortAlg key k d xs).Pairwise (fun a b ↦ key a ≤ key b) ∧
      ∀ v : ℕ, (radixSortAlg key k d xs).filter (fun a ↦ decide (key a = v)) =
        xs.filter (fun a ↦ decide (key a = v)) := by
  have hret : radixSortAlg key k d xs =
      radixSortWith k key (fun f l ↦ countingSortRange f k l) d xs := by
    simpa [radixSortAlg, radixSortAlgM, countingSortRangeM_ret] using
      radixSortWithM_ret k key (fun f l ↦ countingSortRangeM f k l) d xs
  rw [hret]
  refine radixSortWith_correct_and_stable hk key (fun f l ↦ countingSortRange f k l) ?_ d hbound
  intro f hf
  rw [isStableSort_iff, isSortingAlgo_iff]
  refine ⟨⟨fun l ↦ (countingSortRange_correct_and_stable f k fun a _ ↦ hf a).1,
    fun l ↦ (countingSortRange_correct_and_stable f k fun a _ ↦ hf a).2.1⟩,
    fun l v ↦ (countingSortRange_correct_and_stable f k fun a _ ↦ hf a).2.2 v⟩

/-- Exact step count of Algorithm 4 with counting sort (`main.tex:243`):
`d * (2n + 2k - 1)` for every `0 < k`, independent of input contents. -/
theorem radixSortAlgM_time_eq {α : Type*} (key : α → ℕ) {k : ℕ} (hk : 0 < k) (d : ℕ)
    (xs : List α) :
    (radixSortAlgM key k d xs).time = d * (2 * xs.length + 2 * k - 1) := by
  unfold radixSortAlgM
  induction d with
  | zero => simp [radixSortWithM]
  | succ d ih =>
    simp only [radixSortWithM, TimeM.time_bind]
    have hperm : (radixSortWithM k key (fun f l ↦ countingSortRangeM f k l) d xs).ret.Perm xs := by
      rw [radixSortWithM_ret]
      have hfun : (fun (f : α → ℕ) (l : List α) ↦ (countingSortRangeM f k l).ret) =
          (fun (f : α → ℕ) (l : List α) ↦ countingSortRange f k l) := by
        funext f l
        exact countingSortRangeM_ret f k l
      rw [hfun]
      have hmod := radixSortWith_mod_isStableSort hk key (fun f l ↦ countingSortRange f k l)
        (fun f hf ↦ isStableSort_iff.mpr
          ⟨isSortingAlgo_iff.mpr
            ⟨fun l ↦ (countingSortRange_correct_and_stable f k fun a _ ↦ hf a).1,
              fun l ↦ (countingSortRange_correct_and_stable f k fun a _ ↦ hf a).2.1⟩,
            fun l v ↦ (countingSortRange_correct_and_stable f k fun a _ ↦ hf a).2.2 v⟩) d
      exact hmod.perm xs
    rw [ih, countingSortRangeM_time_eq _ hk, hperm.length_eq, ← Nat.succ_mul]

/-- Tight `Θ(d(n + k))` step bounds for Algorithm 4 (`main.tex:119, 243`):
for `0 < k`, `d * (n + k) ≤ time ≤ 2 * d * (n + k)`. -/
theorem radixSortAlgM_time_bounds {α : Type*} (key : α → ℕ) {k : ℕ} (hk : 0 < k) (d : ℕ)
    (xs : List α) :
    d * (xs.length + k) ≤ (radixSortAlgM key k d xs).time ∧
      (radixSortAlgM key k d xs).time ≤ 2 * (d * (xs.length + k)) := by
  rw [radixSortAlgM_time_eq key hk]
  constructor
  · exact Nat.mul_le_mul_left d (by omega)
  · rw [← Nat.mul_assoc, Nat.mul_comm 2 d, Nat.mul_assoc]
    exact Nat.mul_le_mul_left d (by omega)

/-- Asymptotic `Θ(d(n + k))` complexity of RADIX sort (`main.tex:119, 243`) along any sequence
of inputs `xs m`, digit counts `d m`, and positive radices `k m ≥ 1`. -/
theorem radixSortAlgM_isBigTheta {α : Type*} (key : α → ℕ) (k d : ℕ → ℕ)
    (hk : ∀ m, 0 < k m) (xs : ℕ → List α) :
    IsBigTheta (fun m : ℕ ↦ ((radixSortAlgM key (k m) (d m) (xs m)).time : ℝ))
      (fun m : ℕ ↦ (d m : ℝ) * (((xs m).length : ℝ) + (k m : ℝ))) := by
  refine isBigTheta_of_bounds (c₁ := 1) (c₂ := 2) one_pos (by positivity) (N := 0)
    (fun m _ ↦ ?_) (fun m _ ↦ ?_)
  · have hlo := (radixSortAlgM_time_bounds key (hk m) (d m) (xs m)).1
    rw [one_mul]
    exact_mod_cast hlo
  · have hhi := (radixSortAlgM_time_bounds key (hk m) (d m) (xs m)).2
    exact_mod_cast hhi

/-- Input-order invariance of RADIX sort (`main.tex:52, 74, 119, 327, 363`): any two input lists
of the same length (e.g. an already-sorted list and an arbitrary unsorted permutation) incur the
exact same step count. Hence average-case, best-case, and worst-case complexities coincide. -/
theorem radixSortAlgM_time_eq_of_length_eq {α : Type*} (key : α → ℕ) {k : ℕ} (hk : 0 < k)
    (d : ℕ) {xs ys : List α} (hlen : xs.length = ys.length) :
    (radixSortAlgM key k d xs).time = (radixSortAlgM key k d ys).time := by
  rw [radixSortAlgM_time_eq key hk, radixSortAlgM_time_eq key hk, hlen]

/-- Number of base-`k` digits sufficient to represent all integers in `0 .. M` (`2 ≤ k`). -/
def digitsNeeded (k M : ℕ) : ℕ :=
  Nat.log k M + 1

/-- Every integer `a ≤ M` satisfies `a < k ^ digitsNeeded k M` when `2 ≤ k`. -/
theorem lt_pow_digitsNeeded {k M a : ℕ} (hk : 2 ≤ k) (ha : a ≤ M) :
    a < k ^ digitsNeeded k M :=
  lt_of_le_of_lt ha (Nat.lt_pow_succ_log_self (by omega : 1 < k) M)

/-- Range monotonicity of RADIX sort (`main.tex:52, 327, 345, 363`): smaller maximum key range
`M₁ ≤ M₂` requires no more passes and therefore no more time. -/
theorem radixSortAlgM_time_mono_range {α : Type*} (key : α → ℕ) {k M₁ M₂ : ℕ}
    (hk : 2 ≤ k) (hM : M₁ ≤ M₂) (xs : List α) :
    (radixSortAlgM key k (digitsNeeded k M₁) xs).time ≤
      (radixSortAlgM key k (digitsNeeded k M₂) xs).time := by
  rw [radixSortAlgM_time_eq key (by omega), radixSortAlgM_time_eq key (by omega)]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.log_mono_right hM) 1)

/-! ## Multi-Field Record Sorting (`main.tex:222`) and `CslibFrontier` Base-2 Bridge -/

/-- Three-field calendar record `(year, month, day)` illustrating multi-field radix sorting
(`main.tex:222`). -/
@[ext]
structure DateRecord where
  /-- Calendar year (most significant field). -/
  year : ℕ
  /-- Calendar month (middle field). -/
  month : ℕ
  /-- Calendar day (least significant field). -/
  day : ℕ
  deriving DecidableEq

/-- Lexicographic comparison key for `DateRecord`: `(year, (month, day))`. -/
def DateRecord.lexKey (r : DateRecord) : Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (r.year, toLex (r.month, r.day))

/-- Multi-field radix sorting (`main.tex:222`): stably sorting `DateRecord` lists first by `day`,
then by `month`, and finally by `year` produces a stable chronological sort. -/
theorem dateRecord_radixSort_isStableSort
    (sortDay sortMonth sortYear : List DateRecord → List DateRecord)
    (hDay : IsStableSort DateRecord.day sortDay)
    (hMonth : IsStableSort DateRecord.month sortMonth)
    (hYear : IsStableSort DateRecord.year sortYear) :
    IsStableSort DateRecord.lexKey (sortYear ∘ sortMonth ∘ sortDay) :=
  hYear.comp_lex (hMonth.comp_lex hDay)

/-- Base-2 equivalence with `CslibFrontier.Algorithms.WordRAM.RadixSort.passes`: for radix
`k = 2` and `key = id`, Algorithm 4 (`radixSortAlg`) produces the exact same list as
`Cslib.Algorithms.WordRAM.RadixSort.passes`. -/
theorem radixSortAlg_base2_eq_wordRAM_passes (d : ℕ) (xs : List ℕ) :
    radixSortAlg id 2 d xs = Cslib.Algorithms.WordRAM.RadixSort.passes d xs := by
  have hret : radixSortAlg id 2 d xs =
      radixSortWith 2 id (fun f l ↦ countingSortRange f 2 l) d xs := by
    simpa [radixSortAlg, radixSortAlgM, countingSortRangeM_ret] using
      radixSortWithM_ret 2 id (fun f l ↦ countingSortRangeM f 2 l) d xs
  rw [hret]
  clear hret
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [radixSortWith, Cslib.Algorithms.WordRAM.RadixSort.passes]
    rw [ih]
    set ys := Cslib.Algorithms.WordRAM.RadixSort.passes d xs
    have hcount : IsStableSort (fun a : ℕ ↦ digitBase 2 d a)
        (countingSortRange (fun a : ℕ ↦ digitBase 2 d a) 2) := by
      rw [isStableSort_iff, isSortingAlgo_iff]
      refine ⟨⟨fun l ↦ (countingSortRange_correct_and_stable _ 2
          (fun a _ ↦ digitBase_lt (by decide) d a)).1,
        fun l ↦ (countingSortRange_correct_and_stable _ 2
          (fun a _ ↦ digitBase_lt (by decide) d a)).2.1⟩,
        fun l v ↦ (countingSortRange_correct_and_stable _ 2
          (fun a _ ↦ digitBase_lt (by decide) d a)).2.2 v⟩
    have hpart : IsStableSort (fun a : ℕ ↦ digitBase 2 d a)
        (Cslib.Algorithms.WordRAM.RadixSort.partition d) := by
      rw [isStableSort_iff, isSortingAlgo_iff]
      refine ⟨⟨fun l ↦ Cslib.Algorithms.WordRAM.RadixSort.partition_perm d l, fun l ↦ ?_⟩,
        fun l v ↦ ?_⟩
      · unfold Cslib.Algorithms.WordRAM.RadixSort.partition
        rw [List.pairwise_append]
        refine ⟨?_, ?_, fun u hu v hv ↦ ?_⟩
        · rw [List.pairwise_iff_getElem]
          intro i j hi hj _
          have hi' := (Cslib.Algorithms.WordRAM.RadixSort.mem_select.mp (List.getElem_mem hi)).2
          have hj' := (Cslib.Algorithms.WordRAM.RadixSort.mem_select.mp (List.getElem_mem hj)).2
          rw [digitBase_two_eq, digitBase_two_eq, hi', hj']
        · rw [List.pairwise_iff_getElem]
          intro i j hi hj _
          have hi' := (Cslib.Algorithms.WordRAM.RadixSort.mem_select.mp (List.getElem_mem hi)).2
          have hj' := (Cslib.Algorithms.WordRAM.RadixSort.mem_select.mp (List.getElem_mem hj)).2
          rw [digitBase_two_eq, digitBase_two_eq, hi', hj']
        · rw [Cslib.Algorithms.WordRAM.RadixSort.mem_select] at hu hv
          rw [digitBase_two_eq, digitBase_two_eq, hu.2, hv.2]
          decide
      · unfold Cslib.Algorithms.WordRAM.RadixSort.partition
          Cslib.Algorithms.WordRAM.RadixSort.select
        rw [List.filter_append, List.filter_filter, List.filter_filter]
        rcases v with _ | _ | v'
        · have h0 : l.filter (fun a ↦ decide (digitBase 2 d a = 0) &&
              decide (Cslib.Algorithms.WordRAM.RadixSort.digit d a = 0)) =
              l.filter (fun a ↦ decide (digitBase 2 d a = 0)) := by
            refine List.filter_congr fun a _ ↦ ?_
            rw [digitBase_two_eq]
            simp
          have h1 : l.filter (fun a ↦ decide (digitBase 2 d a = 0) &&
              decide (Cslib.Algorithms.WordRAM.RadixSort.digit d a = 1)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro a _
            rw [digitBase_two_eq]
            by_cases h : Cslib.Algorithms.WordRAM.RadixSort.digit d a = 0 <;> simp [h]
          rw [h0, h1, List.append_nil]
        · have h0 : l.filter (fun a ↦ decide (digitBase 2 d a = 1) &&
              decide (Cslib.Algorithms.WordRAM.RadixSort.digit d a = 0)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro a _
            rw [digitBase_two_eq]
            by_cases h : Cslib.Algorithms.WordRAM.RadixSort.digit d a = 1 <;> simp [h]
          have h1 : l.filter (fun a ↦ decide (digitBase 2 d a = 1) &&
              decide (Cslib.Algorithms.WordRAM.RadixSort.digit d a = 1)) =
              l.filter (fun a ↦ decide (digitBase 2 d a = 1)) := by
            refine List.filter_congr fun a _ ↦ ?_
            rw [digitBase_two_eq]
            simp
          rw [h0, h1, List.nil_append]
        · have hnone : ∀ (p : ℕ → Bool),
              l.filter (fun a ↦ decide (digitBase 2 d a = v' + 2) && p a) = [] := by
            intro p
            rw [List.filter_eq_nil_iff]
            intro a _
            have hlt := digitBase_lt (by decide : 0 < 2) d a
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            omega
          have hnil : l.filter (fun a ↦ decide (digitBase 2 d a = v' + 2)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro a _
            have hlt := digitBase_lt (by decide : 0 < 2) d a
            simp only [decide_eq_true_eq]
            omega
          rw [hnone, hnone, hnil, List.nil_append]
    exact hcount.eq_of_isStableSort hpart ys

/-- Recall of `CslibFrontier`'s verified WordRAM binary radix sorter execution theorem
(`Cslib.Algorithms.WordRAM.RadixSort.exec`) connecting the abstract model to a concrete
`O(d · n)` WordRAM machine program. -/
theorem wordRAM_radixSort_exec_recall {w base keyBits : ℕ} (xs : List ℕ)
    (x : Cslib.WordRAM.Data 16)
    (hn : x.regs Cslib.Algorithms.WordRAM.RadixSort.len = xs.length)
    (hs : x.regs Cslib.Algorithms.WordRAM.RadixSort.src = base)
    (hd : x.regs Cslib.Algorithms.WordRAM.RadixSort.dst = base + xs.length)
    (hb : x.regs Cslib.Algorithms.WordRAM.RadixSort.bits = keyBits)
    (hmem : Cslib.WordRAM.Block.HoldsList base xs x.mem)
    (hkeys : ∀ v ∈ xs, v < 2 ^ keyBits)
    (hwords : ∀ v ∈ xs, Cslib.WordRAM.Fits w v)
    (hfit : Cslib.WordRAM.Fits w (base + 2 * xs.length))
    (hbits : Cslib.WordRAM.Fits w keyBits)
    (h2 : Cslib.WordRAM.Fits w 2) :
    ∃ y, Cslib.WordRAM.ExecWithin w Cslib.Algorithms.WordRAM.RadixSort.code x y
        (Cslib.Algorithms.WordRAM.RadixSort.timeBound xs.length keyBits) ∧
      Cslib.WordRAM.Block.HoldsList (y.regs Cslib.Algorithms.WordRAM.RadixSort.src)
        (radixSortAlg id 2 keyBits xs) y.mem ∧
      (radixSortAlg id 2 keyBits xs).Perm xs ∧
      (radixSortAlg id 2 keyBits xs).Pairwise (· ≤ ·) ∧
      (y.regs Cslib.Algorithms.WordRAM.RadixSort.src = base ∨
        y.regs Cslib.Algorithms.WordRAM.RadixSort.src = base + xs.length) ∧
      Cslib.WordRAM.Modifies (Cslib.WordRAM.Block.mk base (2 * xs.length)).footprint
        x.mem y.mem := by
  rw [radixSortAlg_base2_eq_wordRAM_passes]
  exact Cslib.Algorithms.WordRAM.RadixSort.exec xs x hn hs hd hb hmem hkeys hwords hfit hbits h2

end Papers.arxiv_1206_3511

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Bagheri Gh., Diane Donovan, E. S.
   Mahmoodian, "On the existence of 3-way k-homogeneous Latin trades", arXiv:1207.1969,
   https://arxiv.org/abs/1207.1969v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1207_1969.GeneralConstructions
public import PaperLib.Combinatorics.LatinSquare.LatinTrade

/-!
# Existence of `3`-Way `k`-Homogeneous Latin Trades for Small Odd `k`

Formalizes Section 3 ("Small odd `k`") of Bagheri Gh., Donovan, and Mahmoodian,
*On the existence of 3-way k-homogeneous Latin trades* (`arXiv:1207.1969v1`), establishing
complete existence of `(3, k, m)` homogeneous Latin trades for `k ∈ {5, 7, 9, 11, 13, 15}`
(excluding `m = 6` when `k = 5`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1207_1969.exists_trade_three_five`: existence of a `(3, 5, m)` homogeneous
  Latin trade for every `m ≥ 5` with `m ≠ 6`.
- `Papers.arxiv_1207_1969.exists_trade_three_odd_small`: existence of a `(3, k, m)`
  homogeneous Latin trade for every `k ∈ {7, 9, 11, 13}` and `m ≥ k`.
- `Papers.arxiv_1207_1969.exists_trade_three_fifteen`: existence of a `(3, 15, m)`
  homogeneous Latin trade for every `m ≥ 15`.

## Source correspondence

In `main.tex` (`arXiv:1207.1969v1`, Section 3, Subsection
"Small odd $k$", lines 917–1013):
- Proposition 4 (`\label{5}`, lines 919–947): `exists_trade_three_five`.
- Theorem 10 (`\label{7,9,11,13}`, lines 948–989): `exists_trade_three_odd_small`.
- Theorem 11 (`\label{15}`, lines 991–1013): `exists_trade_three_fifteen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1207_1969

open LatinTrade

/-! ### Range checker for modular circulant base rows -/

section RangeChecker

private def checkBaseRowModFrom (lo : ℕ) : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | 0, _ => true
  | n + 1, rows => checkBaseRowMod lo rows && checkBaseRowModFrom (lo + 1) n rows

private lemma exists_trade_three_of_checkBaseRowModFrom {lo n : ℕ}
    {rows : List (ℕ × ℕ × ℕ × ℕ)} (h : checkBaseRowModFrom lo n rows = true)
    {m : ℕ} (hlo : lo ≤ m) (hhi : m < lo + n) :
    ExistsHomogeneousLatinTrade 3 rows.length m := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    dsimp only [checkBaseRowModFrom] at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
    · exact exists_trade_three_of_checkBaseRowMod rows h.1
    · exact ih h.2 hlt (by omega)

end RangeChecker

/-! ### Case `k = 5` -/

section CaseFive

private def B_5_7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 3, 2, 1), (3, 2, 5, 2), (5, 7, 3, 3), (7, 5, 1, 4), (2, 1, 7, 5)]

private def B_5_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 6, 2, 1), (3, 2, 4, 2), (2, 4, 3, 3), (6, 3, 1, 4), (4, 1, 6, 7)]

private def B_5_9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 4, 3, 1), (4, 3, 8, 2), (7, 1, 4, 4), (3, 8, 7, 6), (8, 7, 1, 7)]

private def B_5_11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 6, 9, 1), (9, 2, 11, 5), (11, 1, 6, 6), (2, 11, 1, 7), (6, 9, 2, 9)]

/-- Existence of a `(3, 5, m)` homogeneous Latin trade for every `m ≥ 5` with `m ≠ 6`. -/
theorem exists_trade_three_five {m : ℕ} (hm5 : 5 ≤ m) (hm6 : m ≠ 6) :
    ExistsHomogeneousLatinTrade 3 5 m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have h5 : ExistsHomogeneousLatinTrade 3 5 5 := exists_trade_k_k (by omega : 3 ≤ 5)
    rcases (by omega : m = 5 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ 12 ≤ m) with
      rfl | rfl | rfl | rfl | rfl | rfl | hm12
    · exact h5
    · exact exists_trade_three_of_checkBaseRowMod B_5_7 (by decide)
    · exact exists_trade_three_of_checkBaseRowMod B_5_8 (by decide)
    · exact exists_trade_three_of_checkBaseRowMod B_5_9 (by decide)
    · exact exists_trade_add h5 h5
    · exact exists_trade_three_of_checkBaseRowMod B_5_11 (by decide)
    · have hsub : ExistsHomogeneousLatinTrade 3 5 (m - 5) :=
        ih (m - 5) (by omega) (by omega) (by omega)
      have hsum := exists_trade_add hsub h5
      simpa [Nat.sub_add_cancel (by omega : 5 ≤ m)] using hsum

end CaseFive

/-! ### Cases `k ∈ {7, 9, 11, 13}` -/

section SmallOddCases

private def B_7_m : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (1, 4, 2, 1), (3, 1, 4, 2), (2, 3, 6, 3), (6, 5, 1, 4),
    (8, 2, 3, 5), (4, 8, 5, 6), (5, 6, 8, 8) ]

private def B_9_10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (1, 7, 9, 1), (3, 2, 8, 2), (2, 4, 5, 3), (7, 6, 4, 4), (9, 3, 2, 5),
    (8, 9, 7, 6), (4, 1, 6, 7), (6, 5, 1, 8), (5, 8, 3, 9) ]

private def B_9_m : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (1, 5, 4, 1), (3, 4, 6, 2), (2, 3, 1, 3), (6, 2, 5, 4), (8, 1, 2, 5),
    (4, 7, 8, 6), (11, 6, 3, 7), (5, 11, 7, 8), (7, 8, 11, 11) ]

private def B_11_m : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (6, 1, 2, 1), (1, 7, 4, 2), (7, 2, 1, 3), (2, 8, 7, 4),
    (8, 3, 10, 5), (3, 9, 5, 6), (9, 4, 11, 7), (4, 10, 3, 8),
    (10, 5, 9, 9), (5, 11, 6, 10), (11, 6, 8, 11) ]

private def B_13_m : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (7, 1, 2, 1), (1, 8, 4, 2), (8, 2, 1, 3), (2, 9, 3, 4),
    (9, 3, 8, 5), (3, 10, 11, 6), (10, 4, 13, 7), (4, 11, 12, 8),
    (11, 5, 6, 9), (5, 12, 10, 10), (12, 6, 5, 11), (6, 13, 7, 12),
    (13, 7, 9, 13) ]

/-- Existence of a `(3, k, m)` homogeneous Latin trade for `k ∈ {7, 9, 11, 13}` and every
`m ≥ k`. -/
theorem exists_trade_three_odd_small {k m : ℕ} (hk : k ∈ ({7, 9, 11, 13} : Set ℕ))
    (hm : k ≤ m) : ExistsHomogeneousLatinTrade 3 k m := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rcases (by omega : m = 7 ∨ (8 ≤ m ∧ m < 8 + 8) ∨ 2 * 8 ≤ m) with
      rfl | ⟨hlo, hhi⟩ | hm16
    · exact exists_trade_k_k (by omega : 3 ≤ 7)
    · exact exists_trade_three_of_checkBaseRowModFrom (lo := 8) (n := 8) (rows := B_7_m)
        (by decide) hlo hhi
    · exact exists_trade_three_of_checkBaseRowUnbounded B_7_m hm16 (by decide)
  · rcases (by omega : m = 9 ∨ m = 10 ∨ (11 ≤ m ∧ m < 11 + 11) ∨ 2 * 11 ≤ m) with
      rfl | rfl | ⟨hlo, hhi⟩ | hm22
    · exact exists_trade_k_k (by omega : 3 ≤ 9)
    · exact exists_trade_three_of_checkBaseRowMod B_9_10 (by decide)
    · exact exists_trade_three_of_checkBaseRowModFrom (lo := 11) (n := 11) (rows := B_9_m)
        (by decide) hlo hhi
    · exact exists_trade_three_of_checkBaseRowUnbounded B_9_m hm22 (by decide)
  · rcases (by omega : (11 ≤ m ∧ m < 11 + 11) ∨ 2 * 11 ≤ m) with ⟨hlo, hhi⟩ | hm22
    · exact exists_trade_three_of_checkBaseRowModFrom (lo := 11) (n := 11) (rows := B_11_m)
        (by decide) hlo hhi
    · exact exists_trade_three_of_checkBaseRowUnbounded B_11_m hm22 (by decide)
  · rcases (by omega : (13 ≤ m ∧ m < 13 + 13) ∨ 2 * 13 ≤ m) with ⟨hlo, hhi⟩ | hm26
    · exact exists_trade_three_of_checkBaseRowModFrom (lo := 13) (n := 13) (rows := B_13_m)
        (by decide) hlo hhi
    · exact exists_trade_three_of_checkBaseRowUnbounded B_13_m hm26 (by decide)

end SmallOddCases

/-! ### Case `k = 15` -/

section CaseFifteen

private def B_15_17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (5, 2, 12, 3), (7, 15, 11, 4), (9, 17, 4, 5), (11, 13, 14, 6),
    (13, 16, 5, 7), (15, 11, 13, 8), (17, 14, 6, 9), (2, 12, 16, 10),
    (4, 9, 7, 11), (6, 8, 15, 12), (8, 10, 17, 13), (10, 7, 8, 14),
    (12, 6, 10, 15), (14, 5, 9, 16), (16, 4, 2, 17) ]

private def B_15_19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (1, 2, 11, 1), (3, 4, 2, 2), (5, 17, 4, 3), (7, 10, 9, 4),
    (9, 15, 14, 5), (11, 9, 13, 6), (13, 19, 10, 7), (15, 13, 5, 8),
    (17, 6, 1, 9), (19, 14, 3, 10), (2, 11, 15, 11), (4, 1, 7, 12),
    (6, 3, 19, 13), (10, 7, 17, 15), (14, 5, 6, 17) ]

private def B_15_m : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (1, 5, 4, 1), (3, 1, 2, 2), (2, 9, 11, 3), (6, 11, 3, 4),
    (8, 6, 7, 5), (4, 14, 10, 6), (11, 4, 8, 7), (5, 3, 6, 8),
    (14, 7, 5, 9), (16, 10, 1, 10), (7, 2, 16, 11), (19, 8, 9, 12),
    (21, 16, 19, 13), (9, 19, 21, 14), (10, 21, 14, 19) ]

/-- Existence of a `(3, 15, m)` homogeneous Latin trade for every `m ≥ 15`. -/
theorem exists_trade_three_fifteen {m : ℕ} (hm : 15 ≤ m) :
    ExistsHomogeneousLatinTrade 3 15 m := by
  rcases (by omega : m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨
      (21 ≤ m ∧ m < 21 + 21) ∨ 2 * 21 ≤ m) with
    rfl | rfl | rfl | rfl | rfl | rfl | ⟨hlo, hhi⟩ | hm42
  · exact exists_trade_k_k (by omega : 3 ≤ 15)
  · exact exists_trade_three_k_k_add_one (by omega : 11 ≤ 15)
  · exact exists_trade_three_of_checkBaseRowMod B_15_17 (by decide)
  · exact (exists_trade_four_way (k₁ := 5) (k₂ := 3) (m₁ := 6) (m₂ := 3)
      (by omega) (by omega) (fun h ↦ by omega) (by omega) (by omega) (fun h ↦ by omega)).of_le
      (by omega : 3 ≤ 4)
  · exact exists_trade_three_of_checkBaseRowMod B_15_19 (by decide)
  · exact (exists_trade_four_way (k₁ := 5) (k₂ := 3) (m₁ := 5) (m₂ := 4)
      (by omega) (by omega) (fun h ↦ by omega) (by omega) (by omega) (fun h ↦ by omega)).of_le
      (by omega : 3 ≤ 4)
  · exact exists_trade_three_of_checkBaseRowModFrom (lo := 21) (n := 21) (rows := B_15_m)
      (by decide) hlo hhi
  · exact exists_trade_three_of_checkBaseRowUnbounded B_15_m hm42 (by decide)

end CaseFifteen

end Papers.arxiv_1207_1969

end

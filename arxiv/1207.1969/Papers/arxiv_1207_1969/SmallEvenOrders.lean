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

import PaperLib.Combinatorics.LatinSquare.IdempotentMols
import Mathlib.Tactic.IntervalCases

/-!
# Small Even Orders for 3-Way Homogeneous Latin Trades

Formalization of the small-even-order existence results in Section 3.1 of Bagheri Gh., Donovan,
and Mahmoodian, *On the existence of 3-way k-homogeneous Latin trades* (`arXiv:1207.1969v1`),
under standard Lean axioms.

## Main declarations

- `exists_trade_three_four`: existence of `(3, 4, m)` homogeneous Latin trades for every `m ≥ 4`
  except possibly `m ∈ {6, 7, 11}`.
- `exists_trade_three_even_small`: existence of `(3, k, m)` homogeneous Latin trades for every
  `k ∈ {6, 8, 10, 12}` and `m ≥ k`.

## Source correspondence

In `main.tex` (`arXiv:1207.1969v1`, Section 3.1, *Small even `k`*):
- Proposition 1 (lines 489–501): `exists_trade_three_four`.
- Theorem 9 (`\label{6,8,9,10,12}`, lines 812–913): `exists_trade_three_even_small`.

## Proof notes

For `k = 10` and `k = 12` in Theorem 9, the source proof explicitly treats
`l ∈ [k + 2, 2 * k - 1]` (`l = 12..19` and `l = 14..23`); the remaining endpoint `l = k + 1`
(`l = 11` and `l = 13`) required by Theorem 8 follows immediately from Theorems 3
and 4 (`exists_trade_k_k_add_one_of_mols` with `MOLS(11) ≥ 4`, and `exists_trade_three_k_k_add_one`
for `k = 12 ≥ 11`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1207_1969

open LatinSquare LatinTrade

/-! ### Order four existence (`k = 4`) -/

section OrderFour

/-- Existence of a `(3, 4, m)` homogeneous Latin trade for every `m ≥ 4` with `m ∉ {6, 7, 11}`. -/
theorem exists_trade_three_four {m : ℕ} (hm4 : 4 ≤ m) (hm6 : m ≠ 6) (hm7 : m ≠ 7)
    (hm11 : m ≠ 11) : ExistsHomogeneousLatinTrade 3 4 m := by
  have hM : ExistsMols 4 5 := existsMols_four_of_coprime_six (by decide : Nat.Coprime 5 6)
  have h4 : ExistsHomogeneousLatinTrade 3 4 4 := exists_trade_k_k (by omega : 3 ≤ 4)
  have h5 : ExistsHomogeneousLatinTrade 3 4 5 := exists_trade_k_k_add_one_of_mols hM
  rcases lt_or_ge m 16 with hm16 | hm16
  · interval_cases m
    · exact h4
    · exact h5
    · exact (hm6 rfl).elim
    · exact (hm7 rfl).elim
    · exact exists_trade_add h4 h4
    · exact exists_trade_add h4 h5
    · exact exists_trade_add h5 h5
    · exact (hm11 rfl).elim
    · exact exists_trade_add h4 (exists_trade_add h4 h4)
    · exact exists_trade_add h4 (exists_trade_add h4 h5)
    · exact exists_trade_add h4 (exists_trade_add h5 h5)
    · exact exists_trade_add h5 (exists_trade_add h5 h5)
  · exact exists_trade_sq_le_of_mols hM (by omega : 4 ^ 2 ≤ m)

end OrderFour

/-! ### Small even orders `k ∈ {6, 8, 10, 12}` -/

section SmallEvenOrders

private abbrev BaseRows := List (ℕ × ℕ × ℕ × ℕ)

private abbrev baseRow6_7 : BaseRows :=
  [(1, 5, 4, 1), (3, 4, 2, 2), (5, 3, 1, 3), (7, 2, 5, 4), (2, 1, 7, 5), (4, 7, 3, 6)]

private abbrev baseRow6_9 : BaseRows :=
  [(1, 8, 3, 1), (3, 2, 1, 2), (2, 5, 6, 3), (6, 3, 2, 4), (8, 6, 5, 5), (5, 1, 8, 7)]

private abbrev baseRow6_11 : BaseRows :=
  [(1, 6, 3, 1), (3, 2, 7, 2), (6, 4, 1, 3), (2, 7, 4, 4), (7, 3, 6, 5), (4, 1, 2, 10)]

private abbrev baseRow8_9 : BaseRows :=
  [(1, 8, 7, 1), (3, 2, 9, 2), (2, 4, 3, 3), (7, 1, 6, 4), (9, 7, 4, 5), (8, 9, 1, 6),
    (4, 6, 8, 7), (6, 3, 2, 8)]

private abbrev baseRow8_11 : BaseRows :=
  [(1, 5, 4, 1), (3, 2, 11, 2), (2, 4, 5, 3), (6, 1, 3, 4), (8, 3, 2, 5), (4, 8, 6, 6),
    (11, 6, 8, 7), (5, 11, 1, 8)]

private abbrev baseRow8_13 : BaseRows :=
  [(1, 5, 3, 1), (3, 1, 5, 2), (2, 6, 11, 3), (6, 4, 2, 4), (8, 3, 4, 5), (4, 8, 6, 6),
    (11, 2, 8, 7), (5, 11, 1, 10)]

private abbrev baseRow8_15 : BaseRows :=
  [(1, 11, 4, 1), (3, 2, 6, 2), (2, 4, 3, 3), (6, 7, 2, 4), (8, 3, 7, 5), (4, 8, 1, 6),
    (11, 6, 8, 7), (7, 1, 11, 12)]

private abbrev baseRow10_13 : BaseRows :=
  [(1, 11, 6, 1), (3, 2, 13, 2), (2, 4, 3, 3), (6, 8, 7, 4), (8, 7, 4, 5), (4, 5, 2, 6),
    (11, 3, 8, 7), (13, 6, 5, 8), (5, 1, 11, 9), (7, 13, 1, 10)]

private abbrev baseRow10_15 : BaseRows :=
  [(1, 6, 5, 1), (3, 2, 4, 2), (2, 4, 14, 3), (6, 8, 3, 4), (8, 1, 2, 5), (4, 3, 6, 6),
    (11, 5, 8, 7), (5, 7, 11, 8), (14, 11, 7, 9), (7, 14, 1, 11)]

private abbrev baseRow10_17 : BaseRows :=
  [(1, 6, 4, 1), (3, 2, 6, 2), (2, 7, 14, 3), (6, 1, 2, 4), (8, 4, 5, 5), (4, 8, 3, 6),
    (11, 5, 8, 7), (5, 11, 7, 8), (14, 3, 11, 9), (7, 14, 1, 13)]

private abbrev baseRow10_19 : BaseRows :=
  [(1, 6, 2, 1), (3, 2, 6, 2), (2, 4, 14, 3), (6, 8, 7, 4), (8, 7, 3, 5), (4, 3, 5, 6),
    (11, 5, 4, 7), (5, 11, 8, 8), (14, 1, 11, 9), (7, 14, 1, 15)]

private abbrev baseRow12_17 : BaseRows :=
  [(1, 16, 4, 1), (3, 7, 2, 2), (2, 4, 14, 3), (6, 8, 3, 4), (8, 5, 11, 5), (4, 3, 10, 6),
    (11, 1, 8, 7), (5, 14, 6, 8), (14, 11, 5, 9), (16, 6, 7, 10), (7, 10, 16, 11),
    (10, 2, 1, 16)]

private abbrev baseRow12_19 : BaseRows :=
  [(1, 16, 7, 1), (3, 2, 6, 2), (2, 4, 3, 3), (6, 9, 1, 4), (8, 7, 4, 5), (4, 3, 11, 6),
    (11, 5, 2, 7), (5, 11, 9, 8), (14, 8, 5, 9), (16, 14, 8, 10), (7, 6, 14, 11),
    (9, 1, 16, 14)]

private abbrev baseRow12_23 : BaseRows :=
  [(1, 7, 5, 1), (3, 2, 8, 2), (2, 4, 1, 3), (6, 9, 3, 4), (8, 1, 7, 5), (4, 3, 9, 6),
    (11, 5, 2, 7), (5, 11, 4, 8), (14, 8, 6, 9), (16, 14, 11, 10), (7, 6, 16, 11),
    (9, 16, 14, 14)]

private lemma exists_trade_three_two_mul {k₂ m₂ : ℕ} (hk₂ : 3 ≤ k₂) (hm₂ : k₂ ≤ m₂) :
    ExistsHomogeneousLatinTrade 3 (2 * k₂) (2 * m₂) :=
  (exists_trade_four_way (by omega) le_rfl (fun _ ↦ ⟨1, rfl⟩)
    (by omega) hm₂ (fun h ↦ by omega)).of_le (by omega)

private lemma exists_trade_three_six {m : ℕ} (hm : 6 ≤ m) :
    ExistsHomogeneousLatinTrade 3 6 m := by
  refine exists_trade_of_range (by omega : 3 ≤ 6) (fun l hl1 hl2 ↦ ?_) hm
  interval_cases l
  · exact exists_trade_three_of_checkBaseRowMod baseRow6_7 (by decide)
  · exact exists_trade_three_two_mul (k₂ := 3) (m₂ := 4) (by omega) (by omega)
  · exact exists_trade_three_of_checkBaseRowMod baseRow6_9 (by decide)
  · exact exists_trade_three_two_mul (k₂ := 3) (m₂ := 5) (by omega) (by omega)
  · exact exists_trade_three_of_checkBaseRowMod baseRow6_11 (by decide)

private lemma exists_trade_three_eight {m : ℕ} (hm : 8 ≤ m) :
    ExistsHomogeneousLatinTrade 3 8 m := by
  refine exists_trade_of_range (by omega : 3 ≤ 8) (fun l hl1 hl2 ↦ ?_) hm
  interval_cases l
  · exact exists_trade_three_of_checkBaseRowMod baseRow8_9 (by decide)
  · exact exists_trade_three_two_mul (k₂ := 4) (m₂ := 5) (by omega) (by omega)
  · exact exists_trade_three_of_checkBaseRowMod baseRow8_11 (by decide)
  · exact exists_trade_three_two_mul (k₂ := 4) (m₂ := 6) (by omega) (by omega)
  · exact exists_trade_three_of_checkBaseRowMod baseRow8_13 (by decide)
  · exact exists_trade_three_two_mul (k₂ := 4) (m₂ := 7) (by omega) (by omega)
  · exact exists_trade_three_of_checkBaseRowMod baseRow8_15 (by decide)

private lemma exists_trade_three_ten {m : ℕ} (hm : 10 ≤ m) :
    ExistsHomogeneousLatinTrade 3 10 m := by
  refine exists_trade_of_range (by omega : 3 ≤ 10) (fun l hl1 hl2 ↦ ?_) hm
  interval_cases l
  · exact exists_trade_k_k_add_one_of_mols
      (existsMols_four_of_coprime_six (by decide : Nat.Coprime 11 6))
  · exact exists_trade_three_two_mul (k₂ := 5) (m₂ := 6) (by omega) (by omega)
  · exact exists_trade_three_of_checkBaseRowMod baseRow10_13 (by decide)
  · exact exists_trade_three_two_mul (k₂ := 5) (m₂ := 7) (by omega) (by omega)
  · exact exists_trade_three_of_checkBaseRowMod baseRow10_15 (by decide)
  · exact exists_trade_three_two_mul (k₂ := 5) (m₂ := 8) (by omega) (by omega)
  · exact exists_trade_three_of_checkBaseRowMod baseRow10_17 (by decide)
  · exact exists_trade_three_two_mul (k₂ := 5) (m₂ := 9) (by omega) (by omega)
  · exact exists_trade_three_of_checkBaseRowMod baseRow10_19 (by decide)

private lemma exists_trade_three_twelve {m : ℕ} (hm : 12 ≤ m) :
    ExistsHomogeneousLatinTrade 3 12 m := by
  refine exists_trade_of_range (by omega : 3 ≤ 12) (fun l hl1 hl2 ↦ ?_) hm
  interval_cases l
  · exact exists_trade_three_k_k_add_one (by omega : 11 ≤ 12)
  · exact exists_trade_three_two_mul (k₂ := 6) (m₂ := 7) (by omega) (by omega)
  · exact (exists_trade_four_way (k₁ := 4) (k₂ := 3) (m₁ := 5) (m₂ := 3)
      (by omega) (by omega) (fun h ↦ by omega)
      (by omega) (by omega) (fun h ↦ by omega)).of_le (by omega)
  · exact exists_trade_three_two_mul (k₂ := 6) (m₂ := 8) (by omega) (by omega)
  · exact exists_trade_three_of_checkBaseRowMod baseRow12_17 (by decide)
  · exact exists_trade_three_two_mul (k₂ := 6) (m₂ := 9) (by omega) (by omega)
  · exact exists_trade_three_of_checkBaseRowMod baseRow12_19 (by decide)
  · exact exists_trade_three_two_mul (k₂ := 6) (m₂ := 10) (by omega) (by omega)
  · exact (exists_trade_four_way (k₁ := 4) (k₂ := 3) (m₁ := 7) (m₂ := 3)
      (by omega) (by omega) (fun h ↦ by omega)
      (by omega) (by omega) (fun h ↦ by omega)).of_le (by omega)
  · exact exists_trade_three_two_mul (k₂ := 6) (m₂ := 11) (by omega) (by omega)
  · exact exists_trade_three_of_checkBaseRowMod baseRow12_23 (by decide)

/-- Existence of a `(3, k, m)` homogeneous Latin trade for every `k ∈ {6, 8, 10, 12}` and
`m ≥ k`. -/
theorem exists_trade_three_even_small {k m : ℕ} (hk : k ∈ ({6, 8, 10, 12} : Set ℕ))
    (hm : k ≤ m) : ExistsHomogeneousLatinTrade 3 k m := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact exists_trade_three_six hm
  · exact exists_trade_three_eight hm
  · exact exists_trade_three_ten hm
  · exact exists_trade_three_twelve hm

end SmallEvenOrders

end Papers.arxiv_1207_1969

end

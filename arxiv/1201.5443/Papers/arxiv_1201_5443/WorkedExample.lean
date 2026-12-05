module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sohail Abid, Shahid Abid, "Dynamic Session
   Key Exchange Method using Two S-Boxes", arXiv:1201.5443, https://arxiv.org/abs/1201.5443.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1201_5443.Defs

import Mathlib.Tactic.FinCases

/-!
# Worked Example (`P = 5, Q = 29, n = 3`) and Arithmetic Discrepancies

Verifies the worked example in Section 2 and Section 3.1
of `arXiv:1201.5443` with `P = 5`, `Q = 29`, `n = 3`:

- Complete entry-by-entry verification of all six rows of `S1(5, 29, 3)` in `ZMod 29`.
- Explicit proofs of the two arithmetic discrepancies in the source table
  (Section 2, Figure 2):
  - `S133 = 5 * 5 - 3 mod 29 = 22 ≠ 21` (the paper records `21`),
  - `S135 = 5 * 7 - 3 mod 29 = 3` (the paper computes `32 = 3` in Section 2,
    but prints unreduced `32` in Figure 2 and the `3 × 3` subbox).
- Verification that the corrected `3 × 3` subbox of `S1(5, 29, 3)` at offset `(2, 3)`
  is duplicate-free (`paperExample_s1Subbox_injective`), yielding the canonical
  `SessionConfig 3` (`paperExampleConfig`).
- Verification of the paper's `S2` `3 × 3` subbox (`offset (1, 1)`) and key-exchange
  exchanges `17 ↔ 0x3b` (Section 2) and `22 ↔ 0x4c` (Section 3.1, corrected from `21`).

## Main definitions

- `Papers.arxiv_1201_5443.paperLayer2`
- `Papers.arxiv_1201_5443.paperLayer3`
- `Papers.arxiv_1201_5443.paperExampleConfig`

## Main results

- `Papers.arxiv_1201_5443.paperExample_row0` through `paperExample_row5`
- `Papers.arxiv_1201_5443.paperExample_s133_eq_22_ne_21`
- `Papers.arxiv_1201_5443.paperExample_s135_eq_3`
- `Papers.arxiv_1201_5443.paperExample_s1Subbox_injective`
- `Papers.arxiv_1201_5443.paperExample_encode_17`
- `Papers.arxiv_1201_5443.paperExample_decode_3b`
- `Papers.arxiv_1201_5443.paperExample_encode_22`
- `Papers.arxiv_1201_5443.paperExample_decode_4c`
-/

public section

namespace Papers.arxiv_1201_5443

/-- Layer-2 offset `(2, 3)` selecting the `3 × 3` subbox of `S1(5, 29, 3)`
in Section 2. -/
def paperLayer2 : SubboxOffset 3 where
  row := 2
  col := 3
  row_add_le := by decide
  col_add_le := by decide

/-- Row coordinate of `paperLayer2`. -/
@[simp]
theorem paperLayer2_row : paperLayer2.row = 2 := by
  rfl

/-- Column coordinate of `paperLayer2`. -/
@[simp]
theorem paperLayer2_col : paperLayer2.col = 3 := by
  rfl

/-- Layer-3 offset `(1, 1)` selecting the `3 × 3` subbox of `S2`
(`3b..5b / 4c..6c / 5d..7d`) in Section 2. -/
def paperLayer3 : SubboxOffset 3 where
  row := 1
  col := 1
  row_add_le := by decide
  col_add_le := by decide

/-- Row coordinate of `paperLayer3`. -/
@[simp]
theorem paperLayer3_row : paperLayer3.row = 1 := by
  rfl

/-- Column coordinate of `paperLayer3`. -/
@[simp]
theorem paperLayer3_col : paperLayer3.col = 1 := by
  rfl

/-- Row 0 of `S1(5, 29, 3)` is `[5, 9, 16, 22, 23, 28]` (Section 2, Figure 2). -/
theorem paperExample_row0 :
    s1Box 5 29 3 0 0 = 5 ∧ s1Box 5 29 3 0 1 = 9 ∧ s1Box 5 29 3 0 2 = 16 ∧
    s1Box 5 29 3 0 3 = 22 ∧ s1Box 5 29 3 0 4 = 23 ∧ s1Box 5 29 3 0 5 = 28 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s1Box_row0_zero]; decide
  all_goals (rw [s1Box_row0_of_ne_zero 5 29 3 (by decide)]; decide)

/-- Row 1 of `S1(5, 29, 3)` is `[2, 28, 25, 22, 19, 16]` (Section 2, Figure 2). -/
theorem paperExample_row1 :
    s1Box 5 29 3 1 0 = 2 ∧ s1Box 5 29 3 1 1 = 28 ∧ s1Box 5 29 3 1 2 = 25 ∧
    s1Box 5 29 3 1 3 = 22 ∧ s1Box 5 29 3 1 4 = 19 ∧ s1Box 5 29 3 1 5 = 16 := by
  simp only [s1Box_row1]
  decide

/-- Row 2 of `S1(5, 29, 3)` is `[8, 11, 14, 17, 20, 23]` (Section 2, Figure 2). -/
theorem paperExample_row2 :
    s1Box 5 29 3 2 0 = 8 ∧ s1Box 5 29 3 2 1 = 11 ∧ s1Box 5 29 3 2 2 = 14 ∧
    s1Box 5 29 3 2 3 = 17 ∧ s1Box 5 29 3 2 4 = 20 ∧ s1Box 5 29 3 2 5 = 23 := by
  simp only [s1Box_row2]
  decide

/-- Row 3 of `S1(5, 29, 3)` is `[7, 12, 17, 22, 27, 3]` (Section 2, Figure 2,
correcting the paper's `21` at `(3, 3)` and unreduced `32` at `(3, 5)`). -/
theorem paperExample_row3 :
    s1Box 5 29 3 3 0 = 7 ∧ s1Box 5 29 3 3 1 = 12 ∧ s1Box 5 29 3 3 2 = 17 ∧
    s1Box 5 29 3 3 3 = 22 ∧ s1Box 5 29 3 3 4 = 27 ∧ s1Box 5 29 3 3 5 = 3 := by
  simp only [s1Box_row3]
  decide

/-- Row 4 of `S1(5, 29, 3)` is `[4, 5, 6, 7, 8, 9]` (Section 2, Figure 2). -/
theorem paperExample_row4 :
    s1Box 5 29 3 4 0 = 4 ∧ s1Box 5 29 3 4 1 = 5 ∧ s1Box 5 29 3 4 2 = 6 ∧
    s1Box 5 29 3 4 3 = 7 ∧ s1Box 5 29 3 4 4 = 8 ∧ s1Box 5 29 3 4 5 = 9 := by
  simp only [s1Box_row4]
  decide

/-- Row 5 of `S1(5, 29, 3)` is `[13, 18, 23, 28, 4, 9]` (Section 2, Figure 2). -/
theorem paperExample_row5 :
    s1Box 5 29 3 5 0 = 13 ∧ s1Box 5 29 3 5 1 = 18 ∧ s1Box 5 29 3 5 2 = 23 ∧
    s1Box 5 29 3 5 3 = 28 ∧ s1Box 5 29 3 5 4 = 4 ∧ s1Box 5 29 3 5 5 = 9 := by
  simp only [s1Box_row5]
  decide

/-- Arithmetic discrepancy in Section 2 (Figure 2):
the paper writes `5 × 5 - 3 mod 29 =
  21`, whereas the formula evaluates to `22 ≠ 21` in `ZMod 29`. -/
theorem paperExample_s133_eq_22_ne_21 :
    s1Box 5 29 3 3 3 = (22 : ZMod 29) ∧ s1Box 5 29 3 3 3 ≠ (21 : ZMod 29) := by
  simp only [s1Box_row3]
  decide

/-- Reduction discrepancy in Section 2 (Figure 2):
`5 × 7 - 3 mod 29` equals `3` in `ZMod 29` (whereas Figure 2 and the `3 × 3` subbox print
the unreduced integer `32 ≥ 29`). -/
theorem paperExample_s135_eq_3 :
    s1Box 5 29 3 3 5 = (3 : ZMod 29) ∧ (5 * 7 - 3) % 29 = 3 ∧ 29 ≤ 32 := by
  simp only [s1Box_row3]
  decide

/-- Verification of the paper's `3 × 3` `S2` subbox at offset `(1, 1)` (Section 2):
`[[0x3b, 0x4b, 0x5b], [0x4c, 0x5c, 0x6c], [0x5d, 0x6d, 0x7d]]`. -/
theorem paperExample_s2Subbox :
    (s2Subbox paperLayer3 0 0).val = 0x3b ∧ (s2Subbox paperLayer3 0 1).val = 0x4b ∧
    (s2Subbox paperLayer3 0 2).val = 0x5b ∧ (s2Subbox paperLayer3 1 0).val = 0x4c ∧
    (s2Subbox paperLayer3 1 1).val = 0x5c ∧ (s2Subbox paperLayer3 1 2).val = 0x6c ∧
    (s2Subbox paperLayer3 2 0).val = 0x5d ∧ (s2Subbox paperLayer3 2 1).val = 0x6d ∧
    (s2Subbox paperLayer3 2 2).val = 0x7d := by
  simp only [s2Subbox_apply, s2Box_val, SubboxOffset.rowAt_val, SubboxOffset.colAt_val,
    paperLayer3]
  decide

private def invPaperSubbox (z : ZMod 29) : Fin 3 × Fin 3 :=
  match z.val with
  | 17 => (0, 0)
  | 20 => (0, 1)
  | 23 => (0, 2)
  | 22 => (1, 0)
  | 27 => (1, 1)
  | 3 => (1, 2)
  | 7 => (2, 0)
  | 8 => (2, 1)
  | 9 => (2, 2)
  | _ => (0, 0)

private theorem invPaperSubbox_leftInverse :
    Function.LeftInverse invPaperSubbox (Function.uncurry (s1Subbox 5 29 3 paperLayer2)) := by
  rintro ⟨i, j⟩
  fin_cases i
  · change invPaperSubbox (s1Subbox 5 29 3 paperLayer2 0 j) = (0, j)
    have hr : paperLayer2.rowAt 0 = 2 := by apply Fin.ext; simp [paperLayer2_row]
    rw [s1Subbox_apply, hr, s1Box_row2]
    fin_cases j <;> (simp only [SubboxOffset.colAt_val, paperLayer2_col]; decide)
  · change invPaperSubbox (s1Subbox 5 29 3 paperLayer2 1 j) = (1, j)
    have hr : paperLayer2.rowAt 1 = 3 := by apply Fin.ext; simp [paperLayer2_row]
    rw [s1Subbox_apply, hr, s1Box_row3]
    fin_cases j <;> (simp only [SubboxOffset.colAt_val, paperLayer2_col]; decide)
  · change invPaperSubbox (s1Subbox 5 29 3 paperLayer2 2 j) = (2, j)
    have hr : paperLayer2.rowAt 2 = 4 := by apply Fin.ext; simp [paperLayer2_row]
    rw [s1Subbox_apply, hr, s1Box_row4]
    fin_cases j <;> (simp only [SubboxOffset.colAt_val, paperLayer2_col]; decide)

/-- The corrected `3 × 3` subbox of `S1(5, 29, 3)` at offset `(2, 3)` has 9 distinct entries
in `ZMod 29` (`[[17, 20, 23], [22, 27, 3], [7, 8, 9]]`). -/
theorem paperExample_s1Subbox_injective :
    Function.Injective (Function.uncurry (s1Subbox 5 29 3 paperLayer2)) :=
  invPaperSubbox_leftInverse.injective

/-- The paper's `3 × 3` worked session configuration (`P = 5, Q = 29, n = 3`,
Layer 2 at `(2, 3)`, Layer 3 at `(1, 1)`). -/
def paperExampleConfig : SessionConfig 3 where
  p := 5
  q := 29
  n := 3
  hp := by decide
  hq := by decide
  layer2 := paperLayer2
  layer2_inj := paperExample_s1Subbox_injective
  layer3 := paperLayer3

/-- Section 2 transmission example:
"When A send 17 to B, A send 3b to B." -/
theorem paperExample_encode_17 :
    encodeKey? 5 29 3 paperLayer2 paperLayer3 (17 : ZMod 29) = some ⟨0x3b, by decide⟩ := by
  have hs1 : s1Subbox 5 29 3 paperLayer2 0 0 = (17 : ZMod 29) := by
    rw [s1Subbox_apply]
    have hr : paperLayer2.rowAt 0 = 2 := by apply Fin.ext; simp [paperLayer2]
    have hc : paperLayer2.colAt 0 = 3 := by apply Fin.ext; simp [paperLayer2]
    rw [hr, hc, s1Box_row2]; decide
  have hs2 : s2Subbox paperLayer3 0 0 = ⟨0x3b, by decide⟩ := by
    apply Fin.ext
    exact paperExample_s2Subbox.1
  rw [← hs1, encodeKey?_s1Subbox paperExample_s1Subbox_injective 0 0, hs2]

/-- Section 2 reception example:
"B receives 3b and understand as 17." -/
theorem paperExample_decode_3b :
    decodeKey? 5 29 3 paperLayer2 paperLayer3 ⟨0x3b, by decide⟩ = some (17 : ZMod 29) :=
  decodeKey?_of_encodeKey?_eq_some paperExample_encode_17

/-- Section 3.1 transmission example (with corrected entry `22` at `(1, 0)`):
sending `22` transmits `0x4c`. -/
theorem paperExample_encode_22 :
    encodeKey? 5 29 3 paperLayer2 paperLayer3 (22 : ZMod 29) = some ⟨0x4c, by decide⟩ := by
  have hs1 : s1Subbox 5 29 3 paperLayer2 1 0 = (22 : ZMod 29) := by
    rw [s1Subbox_apply]
    have hr : paperLayer2.rowAt 1 = 3 := by apply Fin.ext; simp [paperLayer2]
    have hc : paperLayer2.colAt 0 = 3 := by apply Fin.ext; simp [paperLayer2]
    rw [hr, hc, s1Box_row3]; decide
  have hs2 : s2Subbox paperLayer3 1 0 = ⟨0x4c, by decide⟩ := by
    apply Fin.ext
    exact paperExample_s2Subbox.2.2.2.1
  rw [← hs1, encodeKey?_s1Subbox paperExample_s1Subbox_injective 1 0, hs2]

/-- Section 3.1 reception example (corrected):
receiving `0x4c` recovers `22`. -/
theorem paperExample_decode_4c :
    decodeKey? 5 29 3 paperLayer2 paperLayer3 ⟨0x4c, by decide⟩ = some (22 : ZMod 29) :=
  decodeKey?_of_encodeKey?_eq_some paperExample_encode_22

end Papers.arxiv_1201_5443

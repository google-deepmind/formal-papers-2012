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
public import Papers.arxiv_1207_1969.NonExistenceFourSixSeven
public import Papers.arxiv_1207_1969.SmallEvenOrders
public import Papers.arxiv_1207_1969.SmallOddOrders
public import PaperLib.Combinatorics.LatinSquare.LatinTrade

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# General Cases and Main Existence Theorem for 3-Way Homogeneous Latin Trades

Formalization of Section 3.3 (*General cases*) and the main summary theorem from Section 1 of
Bagheri Gh., Donovan, and Mahmoodian, *On the existence of 3-way k-homogeneous Latin trades*
(`arXiv:1207.1969v1`), under standard Lean axioms.

## Main declarations

- `exists_trade_three_sub_two`: existence of `(3, m - 2, m)` homogeneous Latin trades for every
  `m ≥ 7` with `m % 6 = 1`.
- `exOneBaseRow`, `exOneBaseRow_def`, `exists_trade_three_eleven_thirteen_ex`: explicit circulant
  base row and existence proof for a `(3, 11, 13)` homogeneous Latin trade.
- `exists_trade_three_five_mul`: existence of `(3, k, 5 * l)` homogeneous Latin trades for every
  `l ≠ 6` and `4 ≤ k ≤ 5 * l`.
- `exists_trade_three_seven_mul`: existence of `(3, k, 7 * l)` homogeneous Latin trades for every
  `l ≠ 6` and `5 ≤ k ≤ 7 * l`.
- `not_exists_trade_three_three_five`, `not_exists_trade_three_three_seven`: non-existence of
  `(3, 3, 5)` and `(3, 3, 7)` homogeneous Latin trades.
- `main_theorem`: the main existence and non-existence classification for `(3, k, m)` homogeneous
  Latin trades (`3 ≤ k ≤ m`).

## Source correspondence

In `main.tex` (`arXiv:1207.1969v1`):
- Theorem 1 (`\label{main}`, lines 282–300): `main_theorem`, together with errata counterexamples
  `not_exists_trade_three_three_five` and `not_exists_trade_three_three_seven`.
- Theorem 12 (`\label{m-2}`, lines 1019–1034): `exists_trade_three_sub_two`.
- Example 1 (lines 1037–1044): `exOneBaseRow`, `exists_trade_three_eleven_thirteen_ex`.
- Theorem 13 (`\label{5m}`, lines 1047–1089): `exists_trade_three_five_mul`.
- Theorem 14 (`\label{7m}`, lines 1093–1142): `exists_trade_three_seven_mul`.

## Formalization Notes

- **Theorem 1 (`\label{main}`, lines 294–297)**: Under the ambient assumption `m ≥ k ≥ 3`, the
  final two itemized clauses state existence for "`m` a multiple of `5`, except possibly for
  `m = 30`" and "`m` a multiple of `7`, except possibly for `m = 42` and `(3, 4, 7)`", omitting
  the divisibility requirement at the boundary `k = 3` (whereas Theorem 13 requires `4 ≤ k` and
  Theorem 14 requires `5 ≤ k`). When `k = 3`, Corollary 1 (`\label{khom}`,
  `exists_trade_mu_mu_m_iff`) shows that a `(3, 3, m)` homogeneous Latin trade exists if and only
  if `3 ∣ m`; in particular, neither `(3, 3, 5)` nor `(3, 3, 7)` exists
  (`not_exists_trade_three_three_five`, `not_exists_trade_three_three_seven`). In `main_theorem`,
  both divisibility clauses add `(k = 3 → 3 ∣ m)`, covering both `k = 3` when `3 ∣ m` (via
  Corollary 1) and all `4 ≤ k ≤ m` (via Theorem 13, Proposition 1, and Theorem 14).
-/

public section

namespace Papers.arxiv_1207_1969

open LatinTrade

/-! ### Circulant construction for `(3, m - 2, m)` when `m ≡ 1 (mod 6)` -/

section SubTwoModSix

private def subTwoSym0Nat (q l : ℕ) : ℕ :=
  if 2 * l + 1 < 6 * q + 7 then 2 * l + 1 else 2 * l + 1 - (6 * q + 7)

private def subTwoSym1Nat (q l : ℕ) : ℕ :=
  if l < 3 * q then
    let i := l / 3
    if l % 3 = 0 then 6 * i + 2 else if l % 3 = 1 then 6 * i + 4 else 6 * i + 3
  else if l < 3 * q + 5 then
    let t := l - 3 * q
    if t = 0 then 6 * q + 2 else if t = 1 then 6 * q + 5 else if t = 2 then 6 * q + 3
    else if t = 3 then 1 else 0
  else
    let i := (l - (3 * q + 5)) / 3
    let r := (l - (3 * q + 5)) % 3
    if r = 0 then 6 * i + 5 else if r = 1 then 6 * i + 7 else 6 * i + 6

private def subTwoSym2Nat (q l : ℕ) : ℕ :=
  if l < 3 * q then
    let i := l / 3
    if l % 3 = 0 then 6 * i + 3 else if l % 3 = 1 then 6 * i + 2 else 6 * i + 4
  else if l < 3 * q + 5 then
    let t := l - 3 * q
    if t = 0 then 6 * q + 3 else if t = 1 then 6 * q + 2 else if t = 2 then 0
    else if t = 3 then 6 * q + 5 else 1
  else
    let i := (l - (3 * q + 5)) / 3
    let r := (l - (3 * q + 5)) % 3
    if r = 0 then 6 * i + 6 else if r = 1 then 6 * i + 5 else 6 * i + 7

private def subTwoDiff1Nat (q l : ℕ) : ℕ :=
  if l < 3 * q then
    let i := l / 3
    if l % 3 = 0 then 3 * i + 1 else if l % 3 = 1 then 3 * i + 2 else 3 * i
  else if l < 3 * q + 5 then
    let t := l - 3 * q
    if t = 0 then 3 * q + 1 else if t = 1 then 3 * q + 3 else if t = 2 then 3 * q
    else if t = 3 then 3 * q + 4 else 3 * q + 2
  else
    let i := (l - (3 * q + 5)) / 3
    let r := (l - (3 * q + 5)) % 3
    if r = 0 then 3 * q + 5 + 3 * i + 1 else if r = 1 then 3 * q + 5 + 3 * i + 2
    else 3 * q + 5 + 3 * i

private def subTwoDiff2Nat (q l : ℕ) : ℕ :=
  if l < 3 * q then
    let i := l / 3
    if l % 3 = 0 then 3 * i + 2 else if l % 3 = 1 then 3 * i else 3 * i + 1
  else if l < 3 * q + 5 then
    let t := l - 3 * q
    if t = 0 then 3 * q + 2 else if t = 1 then 3 * q else if t = 2 then 3 * q + 4
    else if t = 3 then 3 * q + 1 else 3 * q + 3
  else
    let i := (l - (3 * q + 5)) / 3
    let r := (l - (3 * q + 5)) % 3
    if r = 0 then 3 * q + 5 + 3 * i + 2 else if r = 1 then 3 * q + 5 + 3 * i
    else 3 * q + 5 + 3 * i + 1

private def subTwoSymNat (q : ℕ) : Fin 3 → ℕ → ℕ
  | 0 => subTwoSym0Nat q
  | 1 => subTwoSym1Nat q
  | 2 => subTwoSym2Nat q

private lemma subTwo_eval_low0 {q i : ℕ} (hi : i < q) :
    subTwoSym0Nat q (3 * i) = 6 * i + 1 ∧ subTwoSym1Nat q (3 * i) = 6 * i + 2 ∧
      subTwoSym2Nat q (3 * i) = 6 * i + 3 ∧ subTwoDiff1Nat q (3 * i) = 3 * i + 1 ∧
      subTwoDiff2Nat q (3 * i) = 3 * i + 2 := by
  have h0 : 2 * (3 * i) + 1 < 6 * q + 7 := by omega
  have h1 : 3 * i < 3 * q := by omega
  have hm : (3 * i) % 3 = 0 ∧ (3 * i) / 3 = i := ⟨by omega, by omega⟩
  simp [subTwoSym0Nat, subTwoSym1Nat, subTwoSym2Nat, subTwoDiff1Nat, subTwoDiff2Nat,
    h0, h1, hm.1, hm.2]; omega

private lemma subTwo_eval_low1 {q i : ℕ} (hi : i < q) :
    subTwoSym0Nat q (3 * i + 1) = 6 * i + 3 ∧ subTwoSym1Nat q (3 * i + 1) = 6 * i + 4 ∧
      subTwoSym2Nat q (3 * i + 1) = 6 * i + 2 ∧ subTwoDiff1Nat q (3 * i + 1) = 3 * i + 2 ∧
      subTwoDiff2Nat q (3 * i + 1) = 3 * i := by
  have h0 : 2 * (3 * i + 1) + 1 < 6 * q + 7 := by omega
  have h1 : 3 * i + 1 < 3 * q := by omega
  have hm : (3 * i + 1) % 3 = 1 ∧ (3 * i + 1) / 3 = i := ⟨by omega, by omega⟩
  simp [subTwoSym0Nat, subTwoSym1Nat, subTwoSym2Nat, subTwoDiff1Nat, subTwoDiff2Nat,
    h0, h1, hm.1, hm.2]; omega

private lemma subTwo_eval_low2 {q i : ℕ} (hi : i < q) :
    subTwoSym0Nat q (3 * i + 2) = 6 * i + 5 ∧ subTwoSym1Nat q (3 * i + 2) = 6 * i + 3 ∧
      subTwoSym2Nat q (3 * i + 2) = 6 * i + 4 ∧ subTwoDiff1Nat q (3 * i + 2) = 3 * i ∧
      subTwoDiff2Nat q (3 * i + 2) = 3 * i + 1 := by
  have h0 : 2 * (3 * i + 2) + 1 < 6 * q + 7 := by omega
  have h1 : 3 * i + 2 < 3 * q := by omega
  have hm : (3 * i + 2) % 3 = 2 ∧ (3 * i + 2) / 3 = i := ⟨by omega, by omega⟩
  simp [subTwoSym0Nat, subTwoSym1Nat, subTwoSym2Nat, subTwoDiff1Nat, subTwoDiff2Nat,
    h0, h1, hm.1, hm.2]; omega

private lemma subTwo_eval_mid0 (q : ℕ) :
    subTwoSym0Nat q (3 * q) = 6 * q + 1 ∧ subTwoSym1Nat q (3 * q) = 6 * q + 2 ∧
      subTwoSym2Nat q (3 * q) = 6 * q + 3 ∧ subTwoDiff1Nat q (3 * q) = 3 * q + 1 ∧
      subTwoDiff2Nat q (3 * q) = 3 * q + 2 := by
  have h : 2 * (3 * q) + 1 < 6 * q + 7 ∧ 3 * q < 3 * q + 5 := ⟨by omega, by omega⟩
  simp [subTwoSym0Nat, subTwoSym1Nat, subTwoSym2Nat, subTwoDiff1Nat, subTwoDiff2Nat, h.1, h.2]
  omega

private lemma subTwo_eval_mid1 (q : ℕ) :
    subTwoSym0Nat q (3 * q + 1) = 6 * q + 3 ∧ subTwoSym1Nat q (3 * q + 1) = 6 * q + 5 ∧
      subTwoSym2Nat q (3 * q + 1) = 6 * q + 2 ∧ subTwoDiff1Nat q (3 * q + 1) = 3 * q + 3 ∧
      subTwoDiff2Nat q (3 * q + 1) = 3 * q := by
  have h0 : 2 * (3 * q + 1) + 1 < 6 * q + 7 ∧ ¬ 3 * q + 1 < 3 * q := ⟨by omega, by omega⟩
  have h2 : 3 * q + 1 < 3 * q + 5 ∧ 3 * q + 1 - 3 * q = 1 := ⟨by omega, by omega⟩
  simp [subTwoSym0Nat, subTwoSym1Nat, subTwoSym2Nat, subTwoDiff1Nat, subTwoDiff2Nat,
    h0.1, h0.2, h2.1, h2.2]; omega

private lemma subTwo_eval_mid2 (q : ℕ) :
    subTwoSym0Nat q (3 * q + 2) = 6 * q + 5 ∧ subTwoSym1Nat q (3 * q + 2) = 6 * q + 3 ∧
      subTwoSym2Nat q (3 * q + 2) = 0 ∧ subTwoDiff1Nat q (3 * q + 2) = 3 * q ∧
      subTwoDiff2Nat q (3 * q + 2) = 3 * q + 4 := by
  have h0 : 2 * (3 * q + 2) + 1 < 6 * q + 7 ∧ ¬ 3 * q + 2 < 3 * q := ⟨by omega, by omega⟩
  have h2 : 3 * q + 2 < 3 * q + 5 ∧ 3 * q + 2 - 3 * q = 2 := ⟨by omega, by omega⟩
  simp [subTwoSym0Nat, subTwoSym1Nat, subTwoSym2Nat, subTwoDiff1Nat, subTwoDiff2Nat,
    h0.1, h0.2, h2.1, h2.2]; omega

private lemma subTwo_eval_mid3 (q : ℕ) :
    subTwoSym0Nat q (3 * q + 3) = 0 ∧ subTwoSym1Nat q (3 * q + 3) = 1 ∧
      subTwoSym2Nat q (3 * q + 3) = 6 * q + 5 ∧ subTwoDiff1Nat q (3 * q + 3) = 3 * q + 4 ∧
      subTwoDiff2Nat q (3 * q + 3) = 3 * q + 1 := by
  have h0 : ¬ 2 * (3 * q + 3) + 1 < 6 * q + 7 ∧ 2 * (3 * q + 3) + 1 - (6 * q + 7) = 0 :=
    ⟨by omega, by omega⟩
  have h1 : ¬ 3 * q + 3 < 3 * q ∧ 3 * q + 3 < 3 * q + 5 ∧ 3 * q + 3 - 3 * q = 3 :=
    ⟨by omega, by omega, by omega⟩
  simp [subTwoSym0Nat, subTwoSym1Nat, subTwoSym2Nat, subTwoDiff1Nat, subTwoDiff2Nat,
    h0.1, h0.2, h1.1, h1.2.1, h1.2.2]

private lemma subTwo_eval_mid4 (q : ℕ) :
    subTwoSym0Nat q (3 * q + 4) = 2 ∧ subTwoSym1Nat q (3 * q + 4) = 0 ∧
      subTwoSym2Nat q (3 * q + 4) = 1 ∧ subTwoDiff1Nat q (3 * q + 4) = 3 * q + 2 ∧
      subTwoDiff2Nat q (3 * q + 4) = 3 * q + 3 := by
  have h0 : ¬ 2 * (3 * q + 4) + 1 < 6 * q + 7 ∧ 2 * (3 * q + 4) + 1 - (6 * q + 7) = 2 :=
    ⟨by omega, by omega⟩
  have h1 : ¬ 3 * q + 4 < 3 * q ∧ 3 * q + 4 < 3 * q + 5 ∧ 3 * q + 4 - 3 * q = 4 :=
    ⟨by omega, by omega, by omega⟩
  simp [subTwoSym0Nat, subTwoSym1Nat, subTwoSym2Nat, subTwoDiff1Nat, subTwoDiff2Nat,
    h0.1, h0.2, h1.1, h1.2.1, h1.2.2]

private lemma subTwo_eval_high0 (q i : ℕ) :
    subTwoSym0Nat q (3 * q + 5 + 3 * i) = 6 * i + 4 ∧
      subTwoSym1Nat q (3 * q + 5 + 3 * i) = 6 * i + 5 ∧
      subTwoSym2Nat q (3 * q + 5 + 3 * i) = 6 * i + 6 ∧
      subTwoDiff1Nat q (3 * q + 5 + 3 * i) = 3 * q + 5 + 3 * i + 1 ∧
      subTwoDiff2Nat q (3 * q + 5 + 3 * i) = 3 * q + 5 + 3 * i + 2 := by
  have h0 : ¬ 2 * (3 * q + 5 + 3 * i) + 1 < 6 * q + 7 ∧
      2 * (3 * q + 5 + 3 * i) + 1 - (6 * q + 7) = 6 * i + 4 := ⟨by omega, by omega⟩
  have h1 : ¬ 3 * q + 5 + 3 * i < 3 * q ∧ ¬ 3 * q + 5 + 3 * i < 3 * q + 5 ∧
      3 * q + 5 + 3 * i - (3 * q + 5) = 3 * i := ⟨by omega, by omega, by omega⟩
  have hm : (3 * i) % 3 = 0 ∧ (3 * i) / 3 = i := ⟨by omega, by omega⟩
  simp [subTwoSym0Nat, subTwoSym1Nat, subTwoSym2Nat, subTwoDiff1Nat, subTwoDiff2Nat,
    h0.1, h0.2, h1.1, h1.2.1, h1.2.2, hm.1, hm.2]

private lemma subTwo_eval_high1 (q i : ℕ) :
    subTwoSym0Nat q (3 * q + 5 + 3 * i + 1) = 6 * i + 6 ∧
      subTwoSym1Nat q (3 * q + 5 + 3 * i + 1) = 6 * i + 7 ∧
      subTwoSym2Nat q (3 * q + 5 + 3 * i + 1) = 6 * i + 5 ∧
      subTwoDiff1Nat q (3 * q + 5 + 3 * i + 1) = 3 * q + 5 + 3 * i + 2 ∧
      subTwoDiff2Nat q (3 * q + 5 + 3 * i + 1) = 3 * q + 5 + 3 * i := by
  have h0 : ¬ 2 * (3 * q + 5 + 3 * i + 1) + 1 < 6 * q + 7 ∧
      2 * (3 * q + 5 + 3 * i + 1) + 1 - (6 * q + 7) = 6 * i + 6 := ⟨by omega, by omega⟩
  have h1 : ¬ 3 * q + 5 + 3 * i + 1 < 3 * q ∧ ¬ 3 * q + 5 + 3 * i + 1 < 3 * q + 5 ∧
      3 * q + 5 + 3 * i + 1 - (3 * q + 5) = 3 * i + 1 := ⟨by omega, by omega, by omega⟩
  have hm : (3 * i + 1) % 3 = 1 ∧ (3 * i + 1) / 3 = i := ⟨by omega, by omega⟩
  simp [subTwoSym0Nat, subTwoSym1Nat, subTwoSym2Nat, subTwoDiff1Nat, subTwoDiff2Nat,
    h0.1, h0.2, h1.1, h1.2.1, h1.2.2, hm.1, hm.2]

private lemma subTwo_eval_high2 (q i : ℕ) :
    subTwoSym0Nat q (3 * q + 5 + 3 * i + 2) = 6 * i + 8 ∧
      subTwoSym1Nat q (3 * q + 5 + 3 * i + 2) = 6 * i + 6 ∧
      subTwoSym2Nat q (3 * q + 5 + 3 * i + 2) = 6 * i + 7 ∧
      subTwoDiff1Nat q (3 * q + 5 + 3 * i + 2) = 3 * q + 5 + 3 * i ∧
      subTwoDiff2Nat q (3 * q + 5 + 3 * i + 2) = 3 * q + 5 + 3 * i + 1 := by
  have h0 : ¬ 2 * (3 * q + 5 + 3 * i + 2) + 1 < 6 * q + 7 ∧
      2 * (3 * q + 5 + 3 * i + 2) + 1 - (6 * q + 7) = 6 * i + 8 := ⟨by omega, by omega⟩
  have h1 : ¬ 3 * q + 5 + 3 * i + 2 < 3 * q ∧ ¬ 3 * q + 5 + 3 * i + 2 < 3 * q + 5 ∧
      3 * q + 5 + 3 * i + 2 - (3 * q + 5) = 3 * i + 2 := ⟨by omega, by omega, by omega⟩
  have hm : (3 * i + 2) % 3 = 2 ∧ (3 * i + 2) / 3 = i := ⟨by omega, by omega⟩
  simp [subTwoSym0Nat, subTwoSym1Nat, subTwoSym2Nat, subTwoDiff1Nat, subTwoDiff2Nat,
    h0.1, h0.2, h1.1, h1.2.1, h1.2.2, hm.1, hm.2]

private lemma subTwo_cases {q l : ℕ} (hl : l < 6 * q + 5) :
    (∃ i < q, l = 3 * i) ∨ (∃ i < q, l = 3 * i + 1) ∨ (∃ i < q, l = 3 * i + 2) ∨
      l = 3 * q ∨ l = 3 * q + 1 ∨ l = 3 * q + 2 ∨ l = 3 * q + 3 ∨ l = 3 * q + 4 ∨
      (∃ i < q, l = 3 * q + 5 + 3 * i) ∨ (∃ i < q, l = 3 * q + 5 + 3 * i + 1) ∨
      (∃ i < q, l = 3 * q + 5 + 3 * i + 2) := by
  rcases (by omega : l < 3 * q ∨ (3 * q ≤ l ∧ l < 3 * q + 5) ∨ 3 * q + 5 ≤ l) with
    h1 | ⟨h2a, h2b⟩ | h3
  · rcases (by omega : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2) with hr | hr | hr
    · exact Or.inl ⟨l / 3, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨l / 3, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨l / 3, by omega, by omega⟩))
  · omega
  · let i := (l - (3 * q + 5)) / 3
    rcases (by omega : (l - (3 * q + 5)) % 3 = 0 ∨ (l - (3 * q + 5)) % 3 = 1 ∨
        (l - (3 * q + 5)) % 3 = 2) with hr | hr | hr
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, by omega, by omega⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨i, by omega, by omega⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr ⟨i, by omega, by omega⟩)))))))))

private abbrev SubTwoProp (q l : ℕ) : Prop :=
  (∀ r, subTwoSymNat q r l < 6 * q + 7) ∧
    subTwoDiff1Nat q l < 6 * q + 5 ∧ subTwoDiff2Nat q l < 6 * q + 5 ∧
    (subTwoSym0Nat q l ≠ subTwoSym1Nat q l ∧ subTwoSym0Nat q l ≠ subTwoSym2Nat q l ∧
      subTwoSym1Nat q l ≠ subTwoSym2Nat q l) ∧
    (subTwoSym1Nat q l = subTwoDiff1Nat q l + (l + 1) ∨
      subTwoSym1Nat q l + (6 * q + 7) = subTwoDiff1Nat q l + (l + 1)) ∧
    (subTwoSym2Nat q l = subTwoDiff2Nat q l + (l + 1) ∨
      subTwoSym2Nat q l + (6 * q + 7) = subTwoDiff2Nat q l + (l + 1)) ∧
    subTwoDiff1Nat q (subTwoDiff2Nat q l) = l ∧
    subTwoDiff2Nat q (subTwoDiff1Nat q l) = l ∧
    subTwoSym2Nat q l = subTwoSym1Nat q (subTwoDiff2Nat q l) ∧
    (subTwoSym1Nat q l ≠ 6 * q + 4 ∧ subTwoSym1Nat q l ≠ 6 * q + 6)

private lemma subTwo_all_props {q l : ℕ} (hl : l < 6 * q + 5) : SubTwoProp q l := by
  have checkCase {s0 s1 s2 d1 d2 : ℕ}
      (he : subTwoSym0Nat q l = s0 ∧ subTwoSym1Nat q l = s1 ∧ subTwoSym2Nat q l = s2 ∧
        subTwoDiff1Nat q l = d1 ∧ subTwoDiff2Nat q l = d2)
      (hb : s0 < 6 * q + 7 ∧ s1 < 6 * q + 7 ∧ s2 < 6 * q + 7 ∧ d1 < 6 * q + 5 ∧ d2 < 6 * q + 5)
      (hne : s0 ≠ s1 ∧ s0 ≠ s2 ∧ s1 ≠ s2)
      (ha1 : s1 = d1 + (l + 1) ∨ s1 + (6 * q + 7) = d1 + (l + 1))
      (ha2 : s2 = d2 + (l + 1) ∨ s2 + (6 * q + 7) = d2 + (l + 1))
      (hc12 : subTwoDiff1Nat q d2 = l) (hc21 : subTwoDiff2Nat q d1 = l)
      (hsy : s2 = subTwoSym1Nat q d2) (hmem : s1 ≠ 6 * q + 4 ∧ s1 ≠ 6 * q + 6) :
      SubTwoProp q l := by
    rcases he with ⟨e0, e1, e2, ed1, ed2⟩
    refine ⟨fun r ↦ by fin_cases r <;> simp [subTwoSymNat, e0, e1, e2, hb.1, hb.2.1, hb.2.2.1],
      ed1 ▸ hb.2.2.2.1, ed2 ▸ hb.2.2.2.2, ?_, e1 ▸ ed1 ▸ ha1, e2 ▸ ed2 ▸ ha2,
      by rw [ed2, hc12], by rw [ed1, hc21], by rw [e2, ed2, hsy], e1 ▸ hmem⟩
    rw [e0, e1, e2]; exact hne
  rcases subTwo_cases hl with
    ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ |
    rfl | rfl | rfl | rfl | rfl |
    ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact checkCase (subTwo_eval_low0 hi) ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ (by omega) (by omega) (subTwo_eval_low2 hi).2.2.2.1
      (subTwo_eval_low1 hi).2.2.2.2 (subTwo_eval_low2 hi).2.1.symm ⟨by omega, by omega⟩
  · exact checkCase (subTwo_eval_low1 hi) ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ (by omega) (by omega) (subTwo_eval_low0 hi).2.2.2.1
      (subTwo_eval_low2 hi).2.2.2.2 (subTwo_eval_low0 hi).2.1.symm ⟨by omega, by omega⟩
  · exact checkCase (subTwo_eval_low2 hi) ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ (by omega) (by omega) (subTwo_eval_low1 hi).2.2.2.1
      (subTwo_eval_low0 hi).2.2.2.2 (subTwo_eval_low1 hi).2.1.symm ⟨by omega, by omega⟩
  · exact checkCase (subTwo_eval_mid0 q) ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ (by omega) (by omega) (subTwo_eval_mid2 q).2.2.2.1
      (subTwo_eval_mid1 q).2.2.2.2 (subTwo_eval_mid2 q).2.1.symm ⟨by omega, by omega⟩
  · exact checkCase (subTwo_eval_mid1 q) ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ (by omega) (by omega) (subTwo_eval_mid0 q).2.2.2.1
      (subTwo_eval_mid3 q).2.2.2.2 (subTwo_eval_mid0 q).2.1.symm ⟨by omega, by omega⟩
  · exact checkCase (subTwo_eval_mid2 q) ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ (by omega) (by omega) (subTwo_eval_mid4 q).2.2.2.1
      (subTwo_eval_mid0 q).2.2.2.2 (subTwo_eval_mid4 q).2.1.symm ⟨by omega, by omega⟩
  · exact checkCase (subTwo_eval_mid3 q) ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ (by omega) (by omega) (subTwo_eval_mid1 q).2.2.2.1
      (subTwo_eval_mid4 q).2.2.2.2 (subTwo_eval_mid1 q).2.1.symm ⟨by omega, by omega⟩
  · exact checkCase (subTwo_eval_mid4 q) ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ (by omega) (by omega) (subTwo_eval_mid3 q).2.2.2.1
      (subTwo_eval_mid2 q).2.2.2.2 (subTwo_eval_mid3 q).2.1.symm ⟨by omega, by omega⟩
  · exact checkCase (subTwo_eval_high0 q i) ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ (by omega) (by omega) (subTwo_eval_high2 q i).2.2.2.1
      (subTwo_eval_high1 q i).2.2.2.2 (subTwo_eval_high2 q i).2.1.symm ⟨by omega, by omega⟩
  · exact checkCase (subTwo_eval_high1 q i) ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ (by omega) (by omega) (subTwo_eval_high0 q i).2.2.2.1
      (subTwo_eval_high2 q i).2.2.2.2 (subTwo_eval_high0 q i).2.1.symm ⟨by omega, by omega⟩
  · exact checkCase (subTwo_eval_high2 q i) ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ (by omega) (by omega) (subTwo_eval_high1 q i).2.2.2.1
      (subTwo_eval_high0 q i).2.2.2.2 (subTwo_eval_high1 q i).2.1.symm ⟨by omega, by omega⟩

private lemma subTwoSym0Nat_inj {q l₁ l₂ : ℕ}
    (h : subTwoSym0Nat q l₁ = subTwoSym0Nat q l₂) : l₁ = l₂ := by
  dsimp [subTwoSym0Nat] at h; split_ifs at h <;> omega

private lemma subTwoSym0Nat_diff_add (q l : ℕ) :
    subTwoSym0Nat q l = l + (l + 1) ∨ subTwoSym0Nat q l + (6 * q + 7) = l + (l + 1) := by
  dsimp [subTwoSym0Nat]; split_ifs <;> omega

private lemma subTwoSym0Nat_mem_iff {q v : ℕ} (hv : v < 6 * q + 7) :
    (∃ l < 6 * q + 5, subTwoSym0Nat q l = v) ↔ v ≠ 6 * q + 4 ∧ v ≠ 6 * q + 6 := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨?_, ?_⟩ <;> (dsimp [subTwoSym0Nat]; split_ifs <;> omega)
  · rintro ⟨h4, h6⟩
    by_cases hodd : v % 2 = 1
    · refine ⟨v / 2, by omega, ?_⟩
      have hlt : 2 * (v / 2) + 1 < 6 * q + 7 := by omega
      simp [subTwoSym0Nat, hlt]; omega
    · refine ⟨3 * q + 3 + v / 2, by omega, ?_⟩
      have hlt : ¬ 2 * (3 * q + 3 + v / 2) + 1 < 6 * q + 7 := by omega
      simp [subTwoSym0Nat, hlt]; omega

private lemma subTwoSym1Nat_mem_iff {q v : ℕ} (hv : v < 6 * q + 7) :
    (∃ l < 6 * q + 5, subTwoSym1Nat q l = v) ↔ v ≠ 6 * q + 4 ∧ v ≠ 6 * q + 6 := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact (subTwo_all_props hl).2.2.2.2.2.2.2.2.2
  · rintro ⟨h4, h6⟩
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 6 * q + 2 ∨ v = 6 * q + 3 ∨ v = 6 * q + 5 ∨
        (2 ≤ v ∧ v < 6 * q + 2)) with rfl | rfl | rfl | rfl | rfl | ⟨hlo, hhi⟩
    · exact ⟨3 * q + 4, by omega, (subTwo_eval_mid4 q).2.1⟩
    · exact ⟨3 * q + 3, by omega, (subTwo_eval_mid3 q).2.1⟩
    · exact ⟨3 * q, by omega, (subTwo_eval_mid0 q).2.1⟩
    · exact ⟨3 * q + 2, by omega, (subTwo_eval_mid2 q).2.1⟩
    · exact ⟨3 * q + 1, by omega, (subTwo_eval_mid1 q).2.1⟩
    · let i := (v - 2) / 6
      have hi : i < q := by omega
      rcases (by omega : (v - 2) % 6 = 0 ∨ (v - 2) % 6 = 1 ∨ (v - 2) % 6 = 2 ∨
          (v - 2) % 6 = 3 ∨ (v - 2) % 6 = 4 ∨ (v - 2) % 6 = 5) with hu | hu | hu | hu | hu | hu
      · exact ⟨3 * i, by omega, (subTwo_eval_low0 hi).2.1.trans (by omega)⟩
      · exact ⟨3 * i + 2, by omega, (subTwo_eval_low2 hi).2.1.trans (by omega)⟩
      · exact ⟨3 * i + 1, by omega, (subTwo_eval_low1 hi).2.1.trans (by omega)⟩
      · exact ⟨3 * q + 5 + 3 * i, by omega, (subTwo_eval_high0 q i).2.1.trans (by omega)⟩
      · exact ⟨3 * q + 5 + 3 * i + 2, by omega, (subTwo_eval_high2 q i).2.1.trans (by omega)⟩
      · exact ⟨3 * q + 5 + 3 * i + 1, by omega, (subTwo_eval_high1 q i).2.1.trans (by omega)⟩

private lemma zmod_eq_imp_nat {m a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (a : ZMod m) = (b : ZMod m)) : a = b := by
  have : NeZero m := ⟨by omega⟩
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval

private lemma zmod_sub_eq_of_add_or {m a c d : ℕ} (h : a = d + c ∨ a + m = d + c) :
    (a : ZMod m) - (c : ZMod m) = (d : ZMod m) := by
  apply sub_eq_iff_eq_add.mpr
  rcases h with rfl | h'
  · push_cast; rfl
  · have hcast := congrArg (Nat.cast (R := ZMod m)) h'
    push_cast at hcast
    simpa [ZMod.natCast_self] using hcast

private lemma exists_trade_three_sub_two_aux (q : ℕ) :
    ExistsHomogeneousLatinTrade 3 (6 * q + 5) (6 * q + 7) := by
  let m := 6 * q + 7
  let k := 6 * q + 5
  have : NeZero m := ⟨by omega⟩
  let col : Fin k → ZMod m := fun l ↦ ((l.val + 1 : ℕ) : ZMod m)
  let sym : Fin 3 → Fin k → ZMod m := fun r l ↦ ((subTwoSymNat q r l.val : ℕ) : ZMod m)
  have hdiff0 : ∀ l : Fin k, sym 0 l - col l = (l.val : ZMod m) := fun l ↦
    zmod_sub_eq_of_add_or (subTwoSym0Nat_diff_add q l.val)
  have hdiff1 : ∀ l : Fin k, sym 1 l - col l = (subTwoDiff1Nat q l.val : ZMod m) := fun l ↦
    zmod_sub_eq_of_add_or (subTwo_all_props l.isLt).2.2.2.2.1
  have hdiff2 : ∀ l : Fin k, sym 2 l - col l = (subTwoDiff2Nat q l.val : ZMod m) := fun l ↦
    zmod_sub_eq_of_add_or (subTwo_all_props l.isLt).2.2.2.2.2.1
  have htrade : IsHomogeneousLatinTrade k (circulantTrade col sym) := by
    refine isHomogeneousLatinTrade_circulantTrade 0 ?_ ?_ ?_ ?_ ?_ ?_
    · intro l₁ l₂ heq
      have h12 : l₁.val + 1 = l₂.val + 1 :=
        zmod_eq_imp_nat (by omega) (by omega) heq
      exact Fin.ext (by omega)
    · intro r₁ r₂ hr l heq
      have hp := subTwo_all_props l.isLt
      have heq' : subTwoSymNat q r₁ l.val = subTwoSymNat q r₂ l.val :=
        zmod_eq_imp_nat (hp.1 r₁) (hp.1 r₂) heq
      have hne := hp.2.2.2.1
      fin_cases r₁ <;> fin_cases r₂ <;> dsimp [subTwoSymNat] at heq' hr <;> omega
    · intro l₁ l₂ heq
      have heq' : subTwoSym0Nat q l₁.val = subTwoSym0Nat q l₂.val :=
        zmod_eq_imp_nat ((subTwo_all_props l₁.isLt).1 0) ((subTwo_all_props l₂.isLt).1 0) heq
      exact Fin.ext (subTwoSym0Nat_inj heq')
    · intro l₁ l₂ heq
      dsimp only at heq
      rw [hdiff0, hdiff0] at heq
      exact Fin.ext (zmod_eq_imp_nat (by omega) (by omega) heq)
    · have hrng10 : Set.range (sym 1) = Set.range (sym 0) := by
        ext x; simp only [Set.mem_range]
        constructor
        · rintro ⟨l, rfl⟩
          have hv : subTwoSym1Nat q l.val < 6 * q + 7 := (subTwo_all_props l.isLt).1 1
          obtain ⟨l₀, hl₀, hEq⟩ := (subTwoSym0Nat_mem_iff hv).mpr
            ((subTwoSym1Nat_mem_iff hv).mp ⟨l.val, l.isLt, rfl⟩)
          exact ⟨⟨l₀, hl₀⟩, congrArg (Nat.cast (R := ZMod m)) hEq⟩
        · rintro ⟨l, rfl⟩
          have hv : subTwoSym0Nat q l.val < 6 * q + 7 := (subTwo_all_props l.isLt).1 0
          obtain ⟨l₁, hl₁, hEq⟩ := (subTwoSym1Nat_mem_iff hv).mpr
            ((subTwoSym0Nat_mem_iff hv).mp ⟨l.val, l.isLt, rfl⟩)
          exact ⟨⟨l₁, hl₁⟩, congrArg (Nat.cast (R := ZMod m)) hEq⟩
      have hrng21 : Set.range (sym 2) = Set.range (sym 1) := by
        ext x; simp only [Set.mem_range]; constructor
        · rintro ⟨l, rfl⟩
          have hp := subTwo_all_props l.isLt
          refine ⟨⟨subTwoDiff2Nat q l.val, hp.2.2.1⟩, ?_⟩
          dsimp [sym, subTwoSymNat]
          rw [← hp.2.2.2.2.2.2.2.2.1]
        · rintro ⟨l, rfl⟩
          have hp := subTwo_all_props l.isLt
          refine ⟨⟨subTwoDiff1Nat q l.val, hp.2.1⟩, ?_⟩
          dsimp [sym, subTwoSymNat]
          rw [(subTwo_all_props hp.2.1).2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1]
      intro r; fin_cases r
      · rfl
      · exact hrng10
      · exact hrng21.trans hrng10
    · intro r; fin_cases r
      · rfl
      · change Set.range (fun l ↦ sym 1 l - col l) = Set.range (fun l ↦ sym 0 l - col l)
        ext x; simp only [Set.mem_range]; simp_rw [hdiff0, hdiff1]; constructor
        · rintro ⟨l, rfl⟩
          exact ⟨⟨subTwoDiff1Nat q l.val, (subTwo_all_props l.isLt).2.1⟩, rfl⟩
        · rintro ⟨l, rfl⟩
          have hp := subTwo_all_props l.isLt
          refine ⟨⟨subTwoDiff2Nat q l.val, hp.2.2.1⟩, ?_⟩
          dsimp only
          rw [hp.2.2.2.2.2.2.1]
      · change Set.range (fun l ↦ sym 2 l - col l) = Set.range (fun l ↦ sym 0 l - col l)
        ext x; simp only [Set.mem_range]; simp_rw [hdiff0, hdiff2]; constructor
        · rintro ⟨l, rfl⟩
          exact ⟨⟨subTwoDiff2Nat q l.val, (subTwo_all_props l.isLt).2.2.1⟩, rfl⟩
        · rintro ⟨l, rfl⟩
          have hp := subTwo_all_props l.isLt
          refine ⟨⟨subTwoDiff1Nat q l.val, hp.2.1⟩, ?_⟩
          dsimp only
          rw [hp.2.2.2.2.2.2.2.1]
  exact htrade.existsHomogeneousLatinTrade (Fintype.card_fin 3) (ZMod.card m)

/-- For every `m ≥ 7` with `m % 6 = 1`, there exists a `(3, m - 2, m)` homogeneous Latin trade. -/
theorem exists_trade_three_sub_two {m : ℕ} (hmod : m % 6 = 1) (hm7 : 7 ≤ m) :
    ExistsHomogeneousLatinTrade 3 (m - 2) m := by
  let q := (m - 7) / 6
  have hm_eq : m = 6 * q + 7 := by omega
  have hk_eq : m - 2 = 6 * q + 5 := by omega
  rw [hk_eq, hm_eq]
  exact exists_trade_three_sub_two_aux q

end SubTwoModSix

/-! ### Explicit `(3, 11, 13)` circulant base-row example -/

section ExampleElevenThirteen

/-- Explicit `11`-element `3`-way circulant base row `(a₁, a₂, a₃, c)` of order `13`. -/
@[expose] def exOneBaseRow : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (1, 2, 3, 1), (3, 4, 2, 2), (5, 3, 4, 3), (7, 8, 9, 4),
    (9, 11, 8, 5), (11, 9, 13, 6), (13, 1, 11, 7), (2, 13, 1, 8),
    (4, 5, 6, 9), (6, 7, 5, 10), (8, 6, 7, 11) ]

/-- Definitional unfolding of `exOneBaseRow`. -/
lemma exOneBaseRow_def :
    exOneBaseRow =
      [ (1, 2, 3, 1), (3, 4, 2, 2), (5, 3, 4, 3), (7, 8, 9, 4),
        (9, 11, 8, 5), (11, 9, 13, 6), (13, 1, 11, 7), (2, 13, 1, 8),
        (4, 5, 6, 9), (6, 7, 5, 10), (8, 6, 7, 11) ] := rfl

/-- Existence of a `(3, 11, 13)` homogeneous Latin trade witnessed by `exOneBaseRow`. -/
theorem exists_trade_three_eleven_thirteen_ex : ExistsHomogeneousLatinTrade 3 11 13 := by
  have h : ExistsHomogeneousLatinTrade 3 exOneBaseRow.length 13 :=
    exists_trade_three_of_checkBaseRowMod exOneBaseRow (by rw [exOneBaseRow_def]; decide)
  rwa [exOneBaseRow_def] at h

end ExampleElevenThirteen

/-! ### Multiples of `5` and `7` -/

private lemma exists_trade_three_six_to_thirteen {k m : ℕ} (hk6 : 6 ≤ k) (hk13 : k ≤ 13)
    (hm : k ≤ m) : ExistsHomogeneousLatinTrade 3 k m := by
  rcases (by omega : (k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12) ∨ (k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13)) with
    heven | hodd
  · rcases heven with rfl | rfl | rfl | rfl <;> exact exists_trade_three_even_small (by simp) hm
  · rcases hodd with rfl | rfl | rfl | rfl <;> exact exists_trade_three_odd_small (by simp) hm

section MultiplesOfFiveAndSeven

private def threeStep (a b c x y z i : ℕ) : ℕ :=
  if i < a then x else if i < b then y else if i < c then z else 0

private lemma sum_fin_threeStep {l a b c x y z : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcl : c ≤ l) :
    ∑ i : Fin l, threeStep a b c x y z i.val = a * x + (b - a) * y + (c - b) * z := by
  induction l generalizing a b c with
  | zero =>
    obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := ⟨by omega, by omega, by omega⟩
    simp
  | succ l ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∀ i : Fin l,
        threeStep a b c x y z (Fin.castSucc i).val =
          threeStep (min a l) (min b l) (min c l) x y z i.val := fun i ↦ by
      have hi : i.val < l := i.isLt; dsimp [threeStep]
      have ha_iff : (i.val < a) ↔ (i.val < min a l) := by omega
      have hb_iff : (i.val < b) ↔ (i.val < min b l) := by omega
      have hc_iff : (i.val < c) ↔ (i.val < min c l) := by omega
      by_cases h1 : i.val < a <;> by_cases h2 : i.val < b <;> by_cases h3 : i.val < c <;>
        simp [h1, h2, h3, ha_iff.mp, hb_iff.mp, hc_iff.mp]
    simp_rw [hcongr]; rw [ih (by omega) (by omega) (by omega)]; dsimp [threeStep]
    by_cases hla : l < a
    · obtain ⟨hma, hmb, hmc⟩ : min a l = l ∧ min b l = l ∧ min c l = l :=
        ⟨by omega, by omega, by omega⟩
      rw [hma, hmb, hmc]
      obtain ⟨rfl, rfl, rfl⟩ : a = l + 1 ∧ b = l + 1 ∧ c = l + 1 := ⟨by omega, by omega, by omega⟩
      simp [Nat.add_one_mul]
    · by_cases hlb : l < b
      · obtain ⟨hma, hmb, hmc⟩ : min a l = a ∧ min b l = l ∧ min c l = l :=
          ⟨by omega, by omega, by omega⟩
        have hsub : l + 1 - a = (l - a) + 1 := by omega
        rw [hma, hmb, hmc]
        obtain ⟨rfl, rfl⟩ : b = l + 1 ∧ c = l + 1 := ⟨by omega, by omega⟩
        simp only [hla, ↓reduceIte, Nat.sub_self, zero_mul, add_zero, lt_add_iff_pos_right,
          zero_lt_one, hsub, Nat.add_one_mul, add_assoc]
      · by_cases hlc : l < c
        · obtain ⟨hma, hmb, hmc⟩ : min a l = a ∧ min b l = b ∧ min c l = l :=
            ⟨by omega, by omega, by omega⟩
          have hsub : l + 1 - b = (l - b) + 1 := by omega
          rw [hma, hmb, hmc]
          obtain rfl : c = l + 1 := by omega
          simp only [hla, hlb, ↓reduceIte, lt_add_iff_pos_right, zero_lt_one, hsub,
            Nat.add_one_mul, add_assoc]
        · obtain ⟨hma, hmb, hmc⟩ : min a l = a ∧ min b l = b ∧ min c l = c :=
            ⟨by omega, by omega, by omega⟩
          simp [hla, hlb, hlc, hma, hmb, hmc]

private lemma exists_trade_three_block_five {u : ℕ} (hu : u = 0 ∨ u = 4 ∨ u = 5) :
    ExistsHomogeneousLatinTrade 3 u 5 := by
  rcases hu with rfl | rfl | rfl
  · exact isHomogeneousLatinTrade_zero 3 5
  · exact exists_trade_three_four (by omega) (by omega) (by omega) (by omega)
  · exact exists_trade_k_k (by omega)

private lemma exists_trade_three_sum_five {l k a b : ℕ} (hl2 : l ≠ 2) (hl6 : l ≠ 6)
    (hab : a ≤ b) (hbl : b ≤ l) (hk : a * 5 + (b - a) * 4 = k) :
    ExistsHomogeneousLatinTrade 3 k (5 * l) := by
  have hsum := exists_trade_sum (μ := 3) (l := l) (p := 5) hl2 hl6
    (fun i ↦ threeStep a b b 5 4 0 i.val) fun i ↦ by
      apply exists_trade_three_block_five; dsimp [threeStep]; split_ifs <;> omega
  rw [sum_fin_threeStep hab le_rfl hbl, Nat.sub_self, zero_mul, add_zero, hk,
    Nat.mul_comm] at hsum
  exact hsum

/-- For every `l ≠ 6` and `4 ≤ k ≤ 5 * l`, there exists a `(3, k, 5 * l)` homogeneous Latin
trade. -/
theorem exists_trade_three_five_mul {l k : ℕ} (hl6 : l ≠ 6) (hk4 : 4 ≤ k) (hkm : k ≤ 5 * l) :
    ExistsHomogeneousLatinTrade 3 k (5 * l) := by
  rcases (by omega : l = 1 ∨ l = 2 ∨ 3 ≤ l) with rfl | rfl | hl3
  · rcases (by omega : k = 4 ∨ k = 5) with rfl | rfl
    · exact exists_trade_three_four (by omega) (by omega) (by omega) (by omega)
    · exact exists_trade_k_k (by omega)
  · rcases (by omega : k = 4 ∨ k = 5 ∨ (6 ≤ k ∧ k ≤ 10)) with rfl | rfl | ⟨h6, h10⟩
    · exact exists_trade_three_four (by omega) (by omega) (by omega) (by omega)
    · exact exists_trade_three_five (by omega) (by omega)
    · exact exists_trade_three_six_to_thirteen h6 (by omega) (by omega)
  · rcases eq_or_lt_of_le hkm with rfl | hklt
    · exact exists_trade_k_k (by omega)
    · by_cases hk_sp : k = 6 ∨ k = 7 ∨ k = 11
      · rcases hk_sp with rfl | rfl | rfl <;>
          exact exists_trade_three_six_to_thirteen (by omega) (by omega) hkm
      · let q := k / 5
        have hl2 : l ≠ 2 := by omega
        rcases (by omega : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4) with
          hr | hr | hr | hr | hr
        · exact exists_trade_three_sum_five (a := q) (b := q) hl2 hl6 le_rfl (by omega) (by omega)
        · exact exists_trade_three_sum_five (a := q - 3) (b := q + 1) hl2 hl6 (by omega)
            (by omega) (by omega)
        · exact exists_trade_three_sum_five (a := q - 2) (b := q + 1) hl2 hl6 (by omega)
            (by omega) (by omega)
        · exact exists_trade_three_sum_five (a := q - 1) (b := q + 1) hl2 hl6 (by omega)
            (by omega) (by omega)
        · exact exists_trade_three_sum_five (a := q) (b := q + 1) hl2 hl6 (by omega)
            (by omega) (by omega)

private lemma exists_trade_three_block_seven {u : ℕ} (hu : u = 0 ∨ u = 5 ∨ u = 6 ∨ u = 7) :
    ExistsHomogeneousLatinTrade 3 u 7 := by
  rcases hu with rfl | rfl | rfl | rfl
  · exact isHomogeneousLatinTrade_zero 3 7
  · exact exists_trade_three_five (by omega) (by omega)
  · exact exists_trade_three_even_small (by simp) (by omega)
  · exact exists_trade_k_k (by omega)

private lemma exists_trade_three_sum_seven {l k a b c y z : ℕ} (hl2 : l ≠ 2) (hl6 : l ≠ 6)
    (hab : a ≤ b) (hbc : b ≤ c) (hcl : c ≤ l)
    (hy : y = 0 ∨ y = 5 ∨ y = 6 ∨ y = 7) (hz : z = 0 ∨ z = 5 ∨ z = 6 ∨ z = 7)
    (hk : a * 7 + (b - a) * y + (c - b) * z = k) :
    ExistsHomogeneousLatinTrade 3 k (7 * l) := by
  have hsum := exists_trade_sum (μ := 3) (l := l) (p := 7) hl2 hl6
    (fun i ↦ threeStep a b c 7 y z i.val) fun i ↦ by
      apply exists_trade_three_block_seven; dsimp [threeStep]; split_ifs
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact hy
      · exact hz
      · exact Or.inl rfl
  rw [sum_fin_threeStep hab hbc hcl, hk, Nat.mul_comm] at hsum
  exact hsum

/-- For every `l ≠ 6` and `5 ≤ k ≤ 7 * l`, there exists a `(3, k, 7 * l)` homogeneous Latin
trade. -/
theorem exists_trade_three_seven_mul {l k : ℕ} (hl6 : l ≠ 6) (hk5 : 5 ≤ k) (hkm : k ≤ 7 * l) :
    ExistsHomogeneousLatinTrade 3 k (7 * l) := by
  rcases (by omega : l = 1 ∨ l = 2 ∨ 3 ≤ l) with rfl | rfl | hl3
  · rcases (by omega : k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl
    · exact exists_trade_three_five (by omega) (by omega)
    · exact exists_trade_three_even_small (by simp) (by omega)
    · exact exists_trade_k_k (by omega)
  · rcases (by omega : k = 5 ∨ (6 ≤ k ∧ k ≤ 13) ∨ k = 14) with rfl | ⟨h6, h13⟩ | rfl
    · exact exists_trade_three_five (by omega) (by omega)
    · exact exists_trade_three_six_to_thirteen h6 h13 (by omega)
    · exact exists_trade_k_k (by omega)
  · rcases eq_or_lt_of_le hkm with rfl | hklt
    · exact exists_trade_k_k (by omega)
    · by_cases hk_sp : k = 8 ∨ k = 9
      · rcases hk_sp with rfl | rfl <;>
          exact exists_trade_three_six_to_thirteen (by omega) (by omega) hkm
      · let q := k / 7
        have hl2 : l ≠ 2 := by omega
        rcases (by omega : k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 3 ∨ k % 7 = 4 ∨
            k % 7 = 5 ∨ k % 7 = 6) with hr | hr | hr | hr | hr | hr | hr
        · exact exists_trade_three_sum_seven (a := q) (b := q) (c := q) (y := 0) (z := 0)
            hl2 hl6 le_rfl le_rfl (by omega) (by omega) (by omega) (by omega)
        · exact exists_trade_three_sum_seven (a := q - 2) (b := q + 1) (c := q + 1) (y := 5)
            (z := 0) hl2 hl6 (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
        · exact exists_trade_three_sum_seven (a := q - 2) (b := q) (c := q + 1) (y := 5)
            (z := 6) hl2 hl6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact exists_trade_three_sum_seven (a := q - 1) (b := q + 1) (c := q + 1) (y := 5)
            (z := 0) hl2 hl6 (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
        · exact exists_trade_three_sum_seven (a := q - 1) (b := q) (c := q + 1) (y := 6)
            (z := 5) hl2 hl6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact exists_trade_three_sum_seven (a := q) (b := q + 1) (c := q + 1) (y := 5)
            (z := 0) hl2 hl6 (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
        · exact exists_trade_three_sum_seven (a := q) (b := q + 1) (c := q + 1) (y := 6)
            (z := 0) hl2 hl6 (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)

end MultiplesOfFiveAndSeven

/-! ### Main existence and non-existence classification -/

section MainTheorem

/-- There is no `3`-way `3`-homogeneous Latin trade of order `5`. -/
theorem not_exists_trade_three_three_five : ¬ ExistsHomogeneousLatinTrade 3 3 5 := by
  rw [exists_trade_mu_mu_m_iff (by omega) (by omega)]; omega

/-- There is no `3`-way `3`-homogeneous Latin trade of order `7`. -/
theorem not_exists_trade_three_three_seven : ¬ ExistsHomogeneousLatinTrade 3 3 7 := by
  rw [exists_trade_mu_mu_m_iff (by omega) (by omega)]; omega

/-- Main existence and non-existence classification for `(3, k, m)` homogeneous Latin trades with
`3 ≤ k ≤ m`. -/
theorem main_theorem {k m : ℕ} (hk : 3 ≤ k) (hm : k ≤ m) :
    (k = 4 → m ≠ 6 → m ≠ 7 → m ≠ 11 → ExistsHomogeneousLatinTrade 3 k m) ∧
    (k = 5 → m ≠ 6 → ExistsHomogeneousLatinTrade 3 k m) ∧
    (6 ≤ k → k ≤ 13 → ExistsHomogeneousLatinTrade 3 k m) ∧
    (k = 15 → ExistsHomogeneousLatinTrade 3 k m) ∧
    (4 ≤ k → k ^ 2 ≤ m → ExistsHomogeneousLatinTrade 3 k m) ∧
    (5 ∣ m → m ≠ 30 → (k = 3 → 3 ∣ m) → ExistsHomogeneousLatinTrade 3 k m) ∧
    (7 ∣ m → m ≠ 42 → ¬ (k = 4 ∧ m = 7) → (k = 3 → 3 ∣ m) →
      ExistsHomogeneousLatinTrade 3 k m) ∧
    ¬ ExistsHomogeneousLatinTrade 3 4 6 ∧
    ¬ ExistsHomogeneousLatinTrade 3 4 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, not_exists_trade_three_four_six,
    not_exists_trade_three_four_seven⟩
  · rintro rfl hm6 hm7 hm11; exact exists_trade_three_four hm hm6 hm7 hm11
  · rintro rfl hm6; exact exists_trade_three_five hm hm6
  · intro hk6 hk13; exact exists_trade_three_six_to_thirteen hk6 hk13 hm
  · rintro rfl; exact exists_trade_three_fifteen hm
  · intro hk4 hsq
    rcases (by omega : k = 4 ∨ k = 5 ∨ (6 ≤ k ∧ k ≤ 10) ∨ 11 ≤ k) with
      rfl | rfl | ⟨hk6, hk10⟩ | hk11
    · exact exists_trade_three_four hm (by omega) (by omega) (by omega)
    · exact exists_trade_three_five hm (by omega)
    · exact exists_trade_three_six_to_thirteen hk6 (by omega) hm
    · exact exists_trade_three_sq_le hk11 hsq
  · rintro ⟨l, rfl⟩ hm30 hk3
    rcases eq_or_lt_of_le hk with rfl | hk4
    · exact (exists_trade_mu_mu_m_iff (by omega) (by omega)).mpr (hk3 rfl)
    · exact exists_trade_three_five_mul (by omega) hk4 hm
  · rintro ⟨l, rfl⟩ hm42 hnot47 hk3
    rcases (by omega : k = 3 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | hk5
    · exact (exists_trade_mu_mu_m_iff (by omega) (by omega)).mpr (hk3 rfl)
    · exact exists_trade_three_four hm (by omega) (by omega) (by omega)
    · exact exists_trade_three_seven_mul (by omega) hk5 hm

end MainTheorem

end Papers.arxiv_1207_1969

end

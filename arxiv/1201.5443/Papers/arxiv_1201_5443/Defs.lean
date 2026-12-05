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

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange

/-!
# Core Definitions for Dynamic Session Key Exchange Using Two S-Boxes

Formalizes the core algebraic objects of Sohail Abid and Shahid Abid,
"Dynamic Session Key Exchange Method Using Two S-Boxes" (`arXiv:1201.5443`,
Sections 1–3):

- The standard public `6 × 6` box `S2` (Section 1, Figure 1a–1c).
- The secret `6 × 6` box `S1(P, Q, n)` over `ZMod Q` (Section 2, Figure 2).
- Contiguous `k × k` subbox offsets (`SubboxOffset k`), covering `k ∈ {3, 4, 5}`
  (Section 2, `ValidBoxSize`).
- The three-layer session configuration (`SessionConfig k`) and computable
  encoding/decoding maps (`encodeKey?`, `decodeKey?`, `decodeS2Pos?`).

## Main definitions

- `Papers.arxiv_1201_5443.ValidBoxSize`
- `Papers.arxiv_1201_5443.SubboxOffset`
- `Papers.arxiv_1201_5443.s2Box`
- `Papers.arxiv_1201_5443.s1Box`
- `Papers.arxiv_1201_5443.s1Subbox`
- `Papers.arxiv_1201_5443.s2Subbox`
- `Papers.arxiv_1201_5443.SessionConfig`
- `Papers.arxiv_1201_5443.decodeS2Pos?`
- `Papers.arxiv_1201_5443.encodeKey?`
- `Papers.arxiv_1201_5443.decodeKey?`
-/

public section

namespace Papers.arxiv_1201_5443

/-- Valid subbox side lengths specified in Section 2:
"take any `3 × 3` or `4 × 4` or `5 × 5` box from `S2` Box". -/
def ValidBoxSize (k : ℕ) : Prop :=
  k = 3 ∨ k = 4 ∨ k = 5

/-- Characterization of `ValidBoxSize`. -/
theorem validBoxSize_iff (k : ℕ) : ValidBoxSize k ↔ k = 3 ∨ k = 4 ∨ k = 5 := by
  rfl

/-- Every valid paper box size satisfies `2 ≤ k`. -/
theorem ValidBoxSize.two_le {k : ℕ} (hk : ValidBoxSize k) : 2 ≤ k := by
  rcases (validBoxSize_iff k).mp hk with rfl | rfl | rfl <;> omega

/-- Every valid paper box size satisfies `k ≤ 6`. -/
theorem ValidBoxSize.le_six {k : ℕ} (hk : ValidBoxSize k) : k ≤ 6 := by
  rcases (validBoxSize_iff k).mp hk with rfl | rfl | rfl <;> omega

/-- A contiguous `k × k` subbox offset `(row, col)` inside a `6 × 6` S-box
(Section 2). -/
@[ext]
structure SubboxOffset (k : ℕ) where
  /-- Top-left row index in `Fin 6`. -/
  row : Fin 6
  /-- Top-left column index in `Fin 6`. -/
  col : Fin 6
  /-- The `k` rows beginning at `row` remain within the `6 × 6` grid. -/
  row_add_le : row.val + k ≤ 6
  /-- The `k` columns beginning at `col` remain within the `6 × 6` grid. -/
  col_add_le : col.val + k ≤ 6
  deriving DecidableEq

namespace SubboxOffset

/-- Map a local row index `i : Fin k` to its global row index in `Fin 6`. -/
def rowAt {k : ℕ} (w : SubboxOffset k) (i : Fin k) : Fin 6 :=
  ⟨w.row.val + i.val, by have := w.row_add_le; have := i.isLt; omega⟩

/-- Map a local column index `j : Fin k` to its global column index in `Fin 6`. -/
def colAt {k : ℕ} (w : SubboxOffset k) (j : Fin k) : Fin 6 :=
  ⟨w.col.val + j.val, by have := w.col_add_le; have := j.isLt; omega⟩

/-- Value of the global row index `w.rowAt i`. -/
@[simp]
theorem rowAt_val {k : ℕ} (w : SubboxOffset k) (i : Fin k) :
    (w.rowAt i).val = w.row.val + i.val := by
  rfl

/-- Value of the global column index `w.colAt j`. -/
@[simp]
theorem colAt_val {k : ℕ} (w : SubboxOffset k) (j : Fin k) :
    (w.colAt j).val = w.col.val + j.val := by
  rfl

/-- The row index map `w.rowAt` is injective. -/
theorem rowAt_injective {k : ℕ} (w : SubboxOffset k) : Function.Injective w.rowAt := by
  intro i₁ i₂ h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp only [rowAt_val] at hv
  omega

/-- The column index map `w.colAt` is injective. -/
theorem colAt_injective {k : ℕ} (w : SubboxOffset k) : Function.Injective w.colAt := by
  intro j₁ j₂ h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp only [colAt_val] at hv
  omega

/-- Top-left offset `(0, 0)` for any `k ≤ 6`. -/
def topLeft {k : ℕ} (hk : k ≤ 6) : SubboxOffset k where
  row := 0
  col := 0
  row_add_le := by simpa using hk
  col_add_le := by simpa using hk

/-- Value of `(topLeft hk).row`. -/
@[simp]
theorem topLeft_row {k : ℕ} (hk : k ≤ 6) : (topLeft hk).row = 0 := by
  rfl

/-- Value of `(topLeft hk).col`. -/
@[simp]
theorem topLeft_col {k : ℕ} (hk : k ≤ 6) : (topLeft hk).col = 0 := by
  rfl

/-- Equivalence between `SubboxOffset k` and pairs of valid row and column offsets. -/
def equivProd (k : ℕ) :
    SubboxOffset k ≃ { r : Fin 6 // r.val + k ≤ 6 } × { c : Fin 6 // c.val + k ≤ 6 } where
  toFun w := (⟨w.row, w.row_add_le⟩, ⟨w.col, w.col_add_le⟩)
  invFun p := ⟨p.1.1, p.2.1, p.1.2, p.2.2⟩
  left_inv w := by cases w; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

instance instFintype (k : ℕ) : Fintype (SubboxOffset k) :=
  Fintype.ofEquiv _ (equivProd k).symm

/-- For `1 ≤ k ≤ 6`, `SubboxOffset k` is equivalent to `Fin (7 - k) × Fin (7 - k)`. -/
def equivFinProd {k : ℕ} (hk₁ : 1 ≤ k) (hk₆ : k ≤ 6) :
    SubboxOffset k ≃ Fin (7 - k) × Fin (7 - k) where
  toFun w :=
    (⟨w.row.val, by have := w.row_add_le; omega⟩,
     ⟨w.col.val, by have := w.col_add_le; omega⟩)
  invFun p :=
    ⟨⟨p.1.val, by have := p.1.isLt; omega⟩,
     ⟨p.2.val, by have := p.2.isLt; omega⟩,
     by dsimp only; have := p.1.isLt; omega,
     by dsimp only; have := p.2.isLt; omega⟩
  left_inv w := by
    ext <;> rfl
  right_inv p := by
    rcases p with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
    rfl

/-- Value of the row coordinate under `equivFinProd`. -/
@[simp]
theorem equivFinProd_fst_val {k : ℕ} (hk₁ : 1 ≤ k) (hk₆ : k ≤ 6) (w : SubboxOffset k) :
    ((equivFinProd hk₁ hk₆ w).1).val = w.row.val := by
  rfl

/-- Value of the column coordinate under `equivFinProd`. -/
@[simp]
theorem equivFinProd_snd_val {k : ℕ} (hk₁ : 1 ≤ k) (hk₆ : k ≤ 6) (w : SubboxOffset k) :
    ((equivFinProd hk₁ hk₆ w).2).val = w.col.val := by
  rfl

/-- Row coordinate of `(equivFinProd hk₁ hk₆).symm p`. -/
@[simp]
theorem equivFinProd_symm_row_val {k : ℕ} (hk₁ : 1 ≤ k) (hk₆ : k ≤ 6)
    (p : Fin (7 - k) × Fin (7 - k)) :
    ((equivFinProd hk₁ hk₆).symm p).row.val = p.1.val := by
  rfl

/-- Column coordinate of `(equivFinProd hk₁ hk₆).symm p`. -/
@[simp]
theorem equivFinProd_symm_col_val {k : ℕ} (hk₁ : 1 ≤ k) (hk₆ : k ≤ 6)
    (p : Fin (7 - k) × Fin (7 - k)) :
    ((equivFinProd hk₁ hk₆).symm p).col.val = p.2.val := by
  rfl

/-- Number of contiguous `k × k` subboxes in a `6 × 6` S-box is `(7 - k) ^ 2`
for `1 ≤ k ≤ 6`. -/
theorem card_eq {k : ℕ} (hk₁ : 1 ≤ k) (hk₆ : k ≤ 6) :
    Fintype.card (SubboxOffset k) = (7 - k) ^ 2 := by
  rw [Fintype.card_congr (equivFinProd hk₁ hk₆), Fintype.card_prod, Fintype.card_fin, sq]

/-- `SubboxOffset k` is nonempty whenever `k ≤ 6`. -/
theorem nonempty_of_le {k : ℕ} (hk : k ≤ 6) : Nonempty (SubboxOffset k) :=
  ⟨topLeft hk⟩

end SubboxOffset

/-- The public standard `6 × 6` S-box `S2` (Section 1, Figure 1a–1c).
Entry `(i, j)` is the two-hex-digit byte `16 * (i + j + 1) + (10 + i)`,
ranging from `0x1a` at `(0, 0)` to `0xbf` at `(5, 5)`. -/
def s2Box : Matrix (Fin 6) (Fin 6) (Fin 256) :=
  Matrix.of fun i j ↦ ⟨16 * (i.val + j.val + 1) + (10 + i.val), by omega⟩

/-- Byte value of `s2Box i j`. -/
@[simp]
theorem s2Box_val (i j : Fin 6) :
    (s2Box i j).val = 16 * (i.val + j.val + 1) + (10 + i.val) := by
  rfl

/-- The secret `6 × 6` S-box `S1` constructed from `(p, q, n)` modulo `q`
(Section 2, Figure 2). -/
def s1Box (p q n : ℕ) : Matrix (Fin 6) (Fin 6) (ZMod q) :=
  Matrix.of fun i j ↦
    match i.val with
    | 0 => if j.val = 0 then (p : ZMod q) else (p : ZMod q) ^ (n + j.val - 1)
    | 1 => (p : ZMod q) - ((j.val + 1 : ℕ) : ZMod q) * (n : ZMod q)
    | 2 => (p : ZMod q) + ((j.val + 1 : ℕ) : ZMod q) * (n : ZMod q)
    | 3 => ((j.val + 2 : ℕ) : ZMod q) * (p : ZMod q) - (n : ZMod q)
    | 4 => (p : ZMod q) + ((j.val + 2 : ℕ) : ZMod q) - (n : ZMod q)
    | _ => ((j.val + 2 : ℕ) : ZMod q) * (p : ZMod q) + (n : ZMod q)

/-- Row 0, column 0 of `S1`: `S100 = p mod q` (Section 2). -/
@[simp]
theorem s1Box_row0_zero (p q n : ℕ) : s1Box p q n 0 0 = (p : ZMod q) := by
  rfl

/-- Row 0, positive column `j` of `S1`: `S10j = p^(n + j - 1) mod q` (Section 2). -/
theorem s1Box_row0_of_ne_zero (p q n : ℕ) {j : Fin 6} (hj : j ≠ 0) :
    s1Box p q n 0 j = (p : ZMod q) ^ (n + j.val - 1) := by
  simp [s1Box, hj]

/-- Row 1 of `S1`: `S11j = p - (j + 1) * n mod q` (Section 2). -/
@[simp]
theorem s1Box_row1 (p q n : ℕ) (j : Fin 6) :
    s1Box p q n 1 j = (p : ZMod q) - ((j.val + 1 : ℕ) : ZMod q) * (n : ZMod q) := by
  rfl

/-- Row 2 of `S1`: `S12j = p + (j + 1) * n mod q` (Section 2). -/
@[simp]
theorem s1Box_row2 (p q n : ℕ) (j : Fin 6) :
    s1Box p q n 2 j = (p : ZMod q) + ((j.val + 1 : ℕ) : ZMod q) * (n : ZMod q) := by
  rfl

/-- Row 3 of `S1`: `S13j = (j + 2) * p - n mod q` (Section 2). -/
@[simp]
theorem s1Box_row3 (p q n : ℕ) (j : Fin 6) :
    s1Box p q n 3 j = ((j.val + 2 : ℕ) : ZMod q) * (p : ZMod q) - (n : ZMod q) := by
  rfl

/-- Row 4 of `S1`: `S14j = p + (j + 2) - n mod q` (Section 2). -/
@[simp]
theorem s1Box_row4 (p q n : ℕ) (j : Fin 6) :
    s1Box p q n 4 j = (p : ZMod q) + ((j.val + 2 : ℕ) : ZMod q) - (n : ZMod q) := by
  rfl

/-- Row 5 of `S1`: `S15j = (j + 2) * p + n mod q` (Section 2). -/
@[simp]
theorem s1Box_row5 (p q n : ℕ) (j : Fin 6) :
    s1Box p q n 5 j = ((j.val + 2 : ℕ) : ZMod q) * (p : ZMod q) + (n : ZMod q) := by
  rfl

/-- The `k × k` subbox selected from `S1(p, q, n)` at Layer-2 offset `w₁`. -/
def s1Subbox (p q n : ℕ) {k : ℕ} (w₁ : SubboxOffset k) : Matrix (Fin k) (Fin k) (ZMod q) :=
  (s1Box p q n).submatrix w₁.rowAt w₁.colAt

/-- Entry evaluation of `s1Subbox`. -/
@[simp]
theorem s1Subbox_apply (p q n : ℕ) {k : ℕ} (w₁ : SubboxOffset k) (i j : Fin k) :
    s1Subbox p q n w₁ i j = s1Box p q n (w₁.rowAt i) (w₁.colAt j) := by
  rfl

/-- The `k × k` subbox selected from the public `S2` box at Layer-3 offset `w₂`. -/
def s2Subbox {k : ℕ} (w₂ : SubboxOffset k) : Matrix (Fin k) (Fin k) (Fin 256) :=
  s2Box.submatrix w₂.rowAt w₂.colAt

/-- Entry evaluation of `s2Subbox`. -/
@[simp]
theorem s2Subbox_apply {k : ℕ} (w₂ : SubboxOffset k) (i j : Fin k) :
    s2Subbox w₂ i j = s2Box (w₂.rowAt i) (w₂.colAt j) := by
  rfl

/-- Complete three-layer DSKE session configuration of size `k × k`
(Sections 2–3). -/
@[ext]
structure SessionConfig (k : ℕ) where
  /-- Layer 1 secret prime `P`. -/
  p : ℕ
  /-- Layer 1 secret prime modulus `Q`. -/
  q : ℕ
  /-- Layer 1 secret small integer `n`. -/
  n : ℕ
  /-- Primality of `P` (Section 2). -/
  hp : p.Prime
  /-- Primality of `Q` (Section 2). -/
  hq : q.Prime
  /-- Layer 2 per-session `k × k` subbox offset in `S1`. -/
  layer2 : SubboxOffset k
  /-- Duplicate-free requirement on the selected `S1` subbox (Section 2). -/
  layer2_inj : Function.Injective (Function.uncurry (s1Subbox p q n layer2))
  /-- Layer 3 per-session `k × k` subbox offset in `S2`. -/
  layer3 : SubboxOffset k

/-- Set of session key values present in the selected `k × k` subbox of `S1`. -/
abbrev KeyAlphabet (p q n : ℕ) {k : ℕ} (w₁ : SubboxOffset k) : Type :=
  { m : ZMod q // ∃ pos : Fin k × Fin k, s1Subbox p q n w₁ pos.1 pos.2 = m }

/-- Outcome of one honest DSKE session key exchange: the public transcript byte sent over
the channel together with the keys held by Alice and Bob (Sections 2–3). -/
@[ext]
structure SessionOutcome (K : Type) where
  /-- Transmitted `S2` byte observed on the public channel. -/
  transcript : Fin 256
  /-- Session key chosen by Alice. -/
  aliceKey : K
  /-- Session key recovered by Bob from the transcript. -/
  bobKey : K

/-- Recover the unique global `S2` coordinates `(row, col)` of a valid `S2` byte,
or `none` if `c` does not occur in `s2Box`. -/
def decodeS2GlobalPos? (c : Fin 256) : Option (Fin 6 × Fin 6) :=
  let lo := c.val % 16
  let hi := c.val / 16
  if hlo : 10 ≤ lo ∧ lo < 16 then
    let r := lo - 10
    if hhi : r + 1 ≤ hi ∧ hi - r - 1 < 6 then
      some (⟨r, by omega⟩, ⟨hi - r - 1, hhi.2⟩)
    else none
  else none

/-- `decodeS2GlobalPos?` is a left inverse of `s2Box`. -/
@[simp]
theorem decodeS2GlobalPos?_s2Box (i j : Fin 6) :
    decodeS2GlobalPos? (s2Box i j) = some (i, j) := by
  have hi : i.val < 6 := i.isLt
  have hj : j.val < 6 := j.isLt
  have hmod : (s2Box i j).val % 16 = 10 + i.val := by
    simp only [s2Box_val]
    omega
  have hdiv : (s2Box i j).val / 16 = i.val + j.val + 1 := by
    simp only [s2Box_val]
    omega
  unfold decodeS2GlobalPos?
  simp only [hmod, hdiv]
  have h1 : 10 ≤ 10 + i.val ∧ 10 + i.val < 16 := by omega
  have h2 : 10 + i.val - 10 + 1 ≤ i.val + j.val + 1 ∧
      i.val + j.val + 1 - (10 + i.val - 10) - 1 < 6 := by omega
  rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
  congr 1
  apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega

/-- If `decodeS2GlobalPos? c = some (i, j)`, then `s2Box i j = c`. -/
theorem s2Box_of_decodeS2GlobalPos?_eq_some {c : Fin 256} {i j : Fin 6}
    (h : decodeS2GlobalPos? c = some (i, j)) : s2Box i j = c := by
  unfold decodeS2GlobalPos? at h
  dsimp only at h
  split_ifs at h with h1 h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨hi, hj⟩
  apply Fin.ext
  have hiv : i.val = c.val % 16 - 10 := by simpa using congrArg Fin.val hi.symm
  have hjv : j.val = c.val / 16 - (c.val % 16 - 10) - 1 := by
    simpa using congrArg Fin.val hj.symm
  simp only [s2Box_val, hiv, hjv]
  omega

/-- Recover the local coordinates `(i, j) : Fin k × Fin k` of a ciphertext `c`
inside the Layer-3 subbox `s2Subbox w₂`, or `none` if `c` is not in that subbox. -/
def decodeS2Pos? {k : ℕ} (w₂ : SubboxOffset k) (c : Fin 256) : Option (Fin k × Fin k) :=
  match decodeS2GlobalPos? c with
  | none => none
  | some (r, col) =>
    if hr : w₂.row.val ≤ r.val ∧ r.val - w₂.row.val < k then
      if hc : w₂.col.val ≤ col.val ∧ col.val - w₂.col.val < k then
        some (⟨r.val - w₂.row.val, hr.2⟩, ⟨col.val - w₂.col.val, hc.2⟩)
      else none
    else none

/-- `decodeS2Pos? w₂` recovers `(i, j)` from `s2Subbox w₂ i j`. -/
theorem decodeS2Pos?_s2Subbox {k : ℕ} (w₂ : SubboxOffset k) (i j : Fin k) :
    decodeS2Pos? w₂ (s2Subbox w₂ i j) = some (i, j) := by
  unfold decodeS2Pos?
  rw [s2Subbox_apply, decodeS2GlobalPos?_s2Box]
  dsimp only
  have hi : i.val < k := i.isLt
  have hj : j.val < k := j.isLt
  have hr : w₂.row.val ≤ (w₂.rowAt i).val ∧ (w₂.rowAt i).val - w₂.row.val < k := by
    simp only [SubboxOffset.rowAt_val]; omega
  have hc : w₂.col.val ≤ (w₂.colAt j).val ∧ (w₂.colAt j).val - w₂.col.val < k := by
    simp only [SubboxOffset.colAt_val]; omega
  rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hc)]
  congr 1
  apply Prod.ext <;> apply Fin.ext <;>
    simp only [SubboxOffset.rowAt_val, SubboxOffset.colAt_val] <;> omega

/-- If `decodeS2Pos? w₂ c = some (i, j)`, then `s2Subbox w₂ i j = c`. -/
theorem s2Subbox_of_decodeS2Pos?_eq_some {k : ℕ} {w₂ : SubboxOffset k}
    {c : Fin 256} {i j : Fin k} (h : decodeS2Pos? w₂ c = some (i, j)) :
    s2Subbox w₂ i j = c := by
  unfold decodeS2Pos? at h
  cases hglob : decodeS2GlobalPos? c with
  | none => simp [hglob] at h
  | some rc =>
    rcases rc with ⟨r, col⟩
    simp only [hglob] at h
    split_ifs at h with hr hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hi, hj⟩
    have hsr : w₂.rowAt i = r := by
      apply Fin.ext
      have hiv : r.val - w₂.row.val = i.val := by simpa using congrArg Fin.val hi
      simp only [SubboxOffset.rowAt_val]
      omega
    have hsc : w₂.colAt j = col := by
      apply Fin.ext
      have hjv : col.val - w₂.col.val = j.val := by simpa using congrArg Fin.val hj
      simp only [SubboxOffset.colAt_val]
      omega
    rw [s2Subbox_apply, hsr, hsc]
    exact s2Box_of_decodeS2GlobalPos?_eq_some hglob

/-- Find the local coordinates `(i, j)` of key `m` in `s1Subbox p q n w₁`,
returning `none` if `m` does not occur in the subbox. -/
def findS1Pos? (p q n : ℕ) {k : ℕ} (w₁ : SubboxOffset k) (m : ZMod q) :
    Option (Fin k × Fin k) :=
  (List.finRange k).findSome? fun i ↦
    (List.finRange k).findSome? fun j ↦
      if s1Subbox p q n w₁ i j = m then some (i, j) else none

/-- If `findS1Pos? p q n w₁ m = some (i, j)`, then `s1Subbox p q n w₁ i j = m`. -/
theorem s1Subbox_of_findS1Pos?_eq_some {p q n k : ℕ} {w₁ : SubboxOffset k}
    {m : ZMod q} {i j : Fin k} (h : findS1Pos? p q n w₁ m = some (i, j)) :
    s1Subbox p q n w₁ i j = m := by
  unfold findS1Pos? at h
  rw [List.findSome?_eq_some_iff] at h
  rcases h with ⟨_, _, i', _, hi', _⟩
  rw [List.findSome?_eq_some_iff] at hi'
  rcases hi' with ⟨_, _, j', _, hj', _⟩
  split_ifs at hj' with heq
  simp only [Option.some.injEq, Prod.mk.injEq] at hj'
  rcases hj' with ⟨rfl, rfl⟩
  exact heq

/-- Whenever `s1Subbox p q n w₁` is duplicate-free, `findS1Pos?` recovers `(i, j)`
from `s1Subbox p q n w₁ i j`. -/
theorem findS1Pos?_s1Subbox {p q n k : ℕ} {w₁ : SubboxOffset k}
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁)))
    (i j : Fin k) :
    findS1Pos? p q n w₁ (s1Subbox p q n w₁ i j) = some (i, j) := by
  cases hres : findS1Pos? p q n w₁ (s1Subbox p q n w₁ i j) with
  | some pos =>
    have heq := s1Subbox_of_findS1Pos?_eq_some hres
    have hpos : pos = (i, j) := hInj heq
    rw [hpos]
  | none =>
    exfalso
    unfold findS1Pos? at hres
    rw [List.findSome?_eq_none_iff] at hres
    have hi := hres i (List.mem_finRange i)
    rw [List.findSome?_eq_none_iff] at hi
    have hj := hi j (List.mem_finRange j)
    simp at hj

/-- DSKE session encoder: map a session key `m : ZMod q` in `s1Subbox p q n w₁`
to the corresponding byte in `s2Subbox w₂` (Section 2). -/
def encodeKey? (p q n : ℕ) {k : ℕ} (w₁ w₂ : SubboxOffset k) (m : ZMod q) :
    Option (Fin 256) :=
  (findS1Pos? p q n w₁ m).map fun pos ↦ s2Subbox w₂ pos.1 pos.2

/-- DSKE session decoder: map a transmitted byte `c : Fin 256` in `s2Subbox w₂`
back to the corresponding key in `s1Subbox p q n w₁` (Section 2). -/
def decodeKey? (p q n : ℕ) {k : ℕ} (w₁ w₂ : SubboxOffset k) (c : Fin 256) :
    Option (ZMod q) :=
  (decodeS2Pos? w₂ c).map fun pos ↦ s1Subbox p q n w₁ pos.1 pos.2

/-- Encoding a subbox entry `(i, j)` produces `s2Subbox w₂ i j` when `S1` is duplicate-free. -/
theorem encodeKey?_s1Subbox {p q n k : ℕ} {w₁ w₂ : SubboxOffset k}
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁)))
    (i j : Fin k) :
    encodeKey? p q n w₁ w₂ (s1Subbox p q n w₁ i j) = some (s2Subbox w₂ i j) := by
  rw [encodeKey?, findS1Pos?_s1Subbox hInj i j]
  rfl

/-- Decoding a subbox ciphertext `s2Subbox w₂ i j` recovers `s1Subbox p q n w₁ i j`. -/
theorem decodeKey?_s2Subbox (p q n : ℕ) {k : ℕ} (w₁ w₂ : SubboxOffset k) (i j : Fin k) :
    decodeKey? p q n w₁ w₂ (s2Subbox w₂ i j) = some (s1Subbox p q n w₁ i j) := by
  rw [decodeKey?, decodeS2Pos?_s2Subbox]
  rfl

/-- Correctness of DSKE decoding after encoding (Sections 2–3):
when the `S1` subbox is duplicate-free, decoding the encoded ciphertext recovers `m`. -/
theorem decodeKey?_of_encodeKey?_eq_some {p q n k : ℕ} {w₁ w₂ : SubboxOffset k}
    {m : ZMod q} {c : Fin 256}
    (h : encodeKey? p q n w₁ w₂ m = some c) :
    decodeKey? p q n w₁ w₂ c = some m := by
  unfold encodeKey? at h
  cases hpos : findS1Pos? p q n w₁ m with
  | none => simp [hpos] at h
  | some pos =>
    simp only [hpos, Option.map_some, Option.some.injEq] at h
    subst h
    rw [decodeKey?_s2Subbox, s1Subbox_of_findS1Pos?_eq_some hpos]

/-- Correctness of DSKE encoding after decoding (Sections 2–3):
when the `S1` subbox is duplicate-free, re-encoding a decoded key recovers `c`. -/
theorem encodeKey?_of_decodeKey?_eq_some {p q n k : ℕ} {w₁ w₂ : SubboxOffset k}
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁)))
    {c : Fin 256} {m : ZMod q}
    (h : decodeKey? p q n w₁ w₂ c = some m) :
    encodeKey? p q n w₁ w₂ m = some c := by
  unfold decodeKey? at h
  cases hpos : decodeS2Pos? w₂ c with
  | none => simp [hpos] at h
  | some pos =>
    simp only [hpos, Option.map_some, Option.some.injEq] at h
    subst h
    rw [encodeKey?_s1Subbox hInj, s2Subbox_of_decodeS2Pos?_eq_some hpos]

end Papers.arxiv_1201_5443

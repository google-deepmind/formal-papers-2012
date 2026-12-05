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
# Algebraic Structure, Injectivity, and Collisions of the `S1` and `S2` Boxes

Formalizes the structural properties of the public `6 × 6` box `S2` and secret
`6 × 6` box `S1(P, Q, n)` from Sections 1–2 of `arXiv:1201.5443`:

- Global injectivity of `S2` (`s2Box_injective`) and of every `k × k` subbox of `S2`
  (`s2Subbox_injective`).
- Row-wise injectivity of the five linear rows (Rows 1–5) of `S1(P, Q, n)` whenever
  `5 < Q` and `P, n` are coprime to `Q`.
- Necessary collision bounds refining Section 2:
  1. Pigeonhole bound (`s1Box_not_injective_of_lt_36`): any `Q < 36` forces collisions in `S1`.
  2. Sharp small-`n` structural collision (`s1Box_not_injective_of_le_seven`): for every
     `P, Q` (even arbitrarily large primes) and every `n ≤ 7`, the full `6 × 6` box `S1`
     necessarily repeats `S1(0, 0) = P mod Q`.
  3. Sharpness at `n = 8` (`s1Box_17_89_8_injective`): for primes `P = 17, Q = 89` and `n = 8`,
     all 36 entries of `S1` are distinct in `ZMod 89`, yielding non-degenerate `SessionConfig k`
     witnesses for all paper sizes `k ∈ {3, 4, 5}`.

## Main results

- `Papers.arxiv_1201_5443.s2Box_injective`
- `Papers.arxiv_1201_5443.s2Subbox_injective`
- `Papers.arxiv_1201_5443.s1Box_row1_injective`
- `Papers.arxiv_1201_5443.s1Box_row2_injective`
- `Papers.arxiv_1201_5443.s1Box_row3_injective`
- `Papers.arxiv_1201_5443.s1Box_row4_injective`
- `Papers.arxiv_1201_5443.s1Box_row5_injective`
- `Papers.arxiv_1201_5443.s1Box_not_injective_of_lt_36`
- `Papers.arxiv_1201_5443.s1Box_not_injective_of_le_seven`
- `Papers.arxiv_1201_5443.s1Box_17_89_8_injective`
- `Papers.arxiv_1201_5443.exists_sessionConfig_of_validBoxSize`
-/

public section

namespace Papers.arxiv_1201_5443

/-- All 36 entries of the public `6 × 6` box `S2` are pairwise distinct
(Section 1, Figure 1a–1c). -/
theorem s2Box_injective : Function.Injective (Function.uncurry s2Box) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h' := congrArg decodeS2GlobalPos? h
  simpa [Function.uncurry] using h'

/-- Equality of two entries of `S2` holds iff their row and column indices coincide. -/
theorem s2Box_eq_iff (i₁ j₁ i₂ j₂ : Fin 6) :
    s2Box i₁ j₁ = s2Box i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro h
    exact Prod.mk.inj (s2Box_injective (a₁ := (i₁, j₁)) (a₂ := (i₂, j₂)) h)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every contiguous `k × k` subbox of `S2` has pairwise distinct entries. -/
theorem s2Subbox_injective {k : ℕ} (w₂ : SubboxOffset k) :
    Function.Injective (Function.uncurry (s2Subbox w₂)) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  change s2Subbox w₂ i₁ j₁ = s2Subbox w₂ i₂ j₂ at h
  have h' := congrArg (decodeS2Pos? w₂) h
  rw [decodeS2Pos?_s2Subbox, decodeS2Pos?_s2Subbox] at h'
  exact Option.some.inj h'

/-- If the full `6 × 6` box `S1(p, q, n)` is injective, then every `k × k` subbox is injective. -/
theorem s1Subbox_injective_of_s1Box_injective {p q n k : ℕ} (w₁ : SubboxOffset k)
    (hInj : Function.Injective (Function.uncurry (s1Box p q n))) :
    Function.Injective (Function.uncurry (s1Subbox p q n w₁)) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  simp only [Function.uncurry, s1Subbox_apply] at h
  have h' : (w₁.rowAt i₁, w₁.colAt j₁) = (w₁.rowAt i₂, w₁.colAt j₂) :=
    hInj (a₁ := (w₁.rowAt i₁, w₁.colAt j₁)) (a₂ := (w₁.rowAt i₂, w₁.colAt j₂)) h
  rcases Prod.mk.inj h' with ⟨hr, hc⟩
  exact Prod.ext (w₁.rowAt_injective hr) (w₁.colAt_injective hc)

private theorem natCast_fin6_injective {q : ℕ} (hq : 5 < q) :
    Function.Injective (fun j : Fin 6 ↦ (j.val : ZMod q)) := by
  intro j₁ j₂ h
  apply Fin.ext
  have h₁ : j₁.val < q := lt_of_lt_of_le j₁.isLt hq
  have h₂ : j₂.val < q := lt_of_lt_of_le j₂.isLt hq
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] at hv

/-- Row 1 of `S1` (`p - (j + 1) * n mod q`) is injective whenever `5 < q` and `Nat.Coprime n q`. -/
theorem s1Box_row1_injective {p q n : ℕ} (hq : 5 < q) (hn : Nat.Coprime n q) :
    Function.Injective (fun j : Fin 6 ↦ s1Box p q n 1 j) := by
  intro j₁ j₂ h
  simp only [s1Box_row1, sub_right_inj] at h
  have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hn
  have h1 : ((j₁.val + 1 : ℕ) : ZMod q) = ((j₂.val + 1 : ℕ) : ZMod q) := hu.mul_right_cancel h
  push_cast at h1
  exact natCast_fin6_injective hq (add_right_cancel h1)

/-- Row 2 of `S1` (`p + (j + 1) * n mod q`) is injective whenever `5 < q` and `Nat.Coprime n q`. -/
theorem s1Box_row2_injective {p q n : ℕ} (hq : 5 < q) (hn : Nat.Coprime n q) :
    Function.Injective (fun j : Fin 6 ↦ s1Box p q n 2 j) := by
  intro j₁ j₂ h
  simp only [s1Box_row2, add_right_inj] at h
  have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hn
  have h1 : ((j₁.val + 1 : ℕ) : ZMod q) = ((j₂.val + 1 : ℕ) : ZMod q) := hu.mul_right_cancel h
  push_cast at h1
  exact natCast_fin6_injective hq (add_right_cancel h1)

/-- Row 3 of `S1` (`(j + 2) * p - n mod q`) is injective whenever `5 < q` and `Nat.Coprime p q`. -/
theorem s1Box_row3_injective {p q n : ℕ} (hq : 5 < q) (hp : Nat.Coprime p q) :
    Function.Injective (fun j : Fin 6 ↦ s1Box p q n 3 j) := by
  intro j₁ j₂ h
  simp only [s1Box_row3, sub_left_inj] at h
  have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hp
  have h1 : ((j₁.val + 2 : ℕ) : ZMod q) = ((j₂.val + 2 : ℕ) : ZMod q) := hu.mul_right_cancel h
  push_cast at h1
  exact natCast_fin6_injective hq (add_right_cancel h1)

/-- Row 4 of `S1` (`p + (j + 2) - n mod q`) is injective whenever `5 < q`. -/
theorem s1Box_row4_injective {p q n : ℕ} (hq : 5 < q) :
    Function.Injective (fun j : Fin 6 ↦ s1Box p q n 4 j) := by
  intro j₁ j₂ h
  simp only [s1Box_row4, sub_left_inj, add_right_inj] at h
  push_cast at h
  exact natCast_fin6_injective hq (add_right_cancel h)

/-- Row 5 of `S1` (`(j + 2) * p + n mod q`) is injective whenever `5 < q` and `Nat.Coprime p q`. -/
theorem s1Box_row5_injective {p q n : ℕ} (hq : 5 < q) (hp : Nat.Coprime p q) :
    Function.Injective (fun j : Fin 6 ↦ s1Box p q n 5 j) := by
  intro j₁ j₂ h
  simp only [s1Box_row5, add_left_inj] at h
  have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hp
  have h1 : ((j₁.val + 2 : ℕ) : ZMod q) = ((j₂.val + 2 : ℕ) : ZMod q) := hu.mul_right_cancel h
  push_cast at h1
  exact natCast_fin6_injective hq (add_right_cancel h1)

/-- Pigeonhole collision bound (Section 2): whenever `0 < q < 36` (including the
worked example `q = 29`), the `6 × 6` box `S1(p, q, n)` necessarily contains repeated entries. -/
theorem s1Box_not_injective_of_lt_36 (p q n : ℕ) (hq0 : q ≠ 0) (hq : q < 36) :
    ¬ Function.Injective (Function.uncurry (s1Box p q n)) := by
  have : NeZero q := ⟨hq0⟩
  intro hInj
  have hle := Fintype.card_le_of_injective _ hInj
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card] at hle
  omega

/-- Structural collision at `n = 0`: `S1(1, 0) = S1(0, 0) = p mod q`. -/
theorem s1Box_collision_zero (p q : ℕ) :
    s1Box p q 0 1 0 = s1Box p q 0 0 0 := by
  simp

/-- Structural collision at `n = 1`: `S1(0, 1) = S1(0, 0) = p mod q`. -/
theorem s1Box_collision_one (p q : ℕ) :
    s1Box p q 1 0 1 = s1Box p q 1 0 0 := by
  rw [s1Box_row0_of_ne_zero p q 1 (by decide), s1Box_row0_zero]
  simp

/-- Structural collision for every `2 ≤ n ≤ 7` and arbitrary `p, q` (however large):
`S1(4, n - 2) = p + n - n = p = S1(0, 0)` in `ZMod q`. -/
theorem s1Box_collision_of_mem_Icc (p q n : ℕ) (hn₂ : 2 ≤ n) (hn₇ : n ≤ 7) :
    s1Box p q n 4 ⟨n - 2, by omega⟩ = s1Box p q n 0 0 := by
  rw [s1Box_row4, s1Box_row0_zero]
  have hsub : n - 2 + 2 = n := by omega
  simp [hsub]

/-- Unavoidable small-`n` collision refinement of Section 2: for every `n ≤ 7` and every
pair of parameters `(p, q)` — even arbitrarily large primes — the full `6 × 6` box `S1(p, q, n)`
is never duplicate-free. -/
theorem s1Box_not_injective_of_le_seven (p q n : ℕ) (hn : n ≤ 7) :
    ¬ Function.Injective (Function.uncurry (s1Box p q n)) := by
  intro hInj
  by_cases h0 : n = 0
  · subst h0
    have heq := hInj (a₁ := (1, 0)) (a₂ := (0, 0)) (s1Box_collision_zero p q)
    exact absurd (congrArg Prod.fst heq) (by decide)
  · by_cases h1 : n = 1
    · subst h1
      have heq := hInj (a₁ := (0, 1)) (a₂ := (0, 0)) (s1Box_collision_one p q)
      exact absurd (congrArg Prod.snd heq) (by decide)
    · have heq :=
        hInj (a₁ := (4, ⟨n - 2, by omega⟩)) (a₂ := (0, 0))
          (s1Box_collision_of_mem_Icc p q n (by omega) hn)
      have h4 : (4 : Fin 6) = 0 := congrArg Prod.fst heq
      exact absurd h4 (by decide)

private def inv17_89_8 (z : ZMod 89) : Fin 6 × Fin 6 :=
  match z.val with
  | 1 => (1, 1)
  | 4 => (5, 3)
  | 5 => (3, 4)
  | 8 => (0, 1)
  | 9 => (1, 0)
  | 11 => (4, 0)
  | 12 => (4, 1)
  | 13 => (4, 2)
  | 14 => (4, 3)
  | 15 => (4, 4)
  | 16 => (4, 5)
  | 17 => (0, 0)
  | 21 => (5, 4)
  | 22 => (3, 5)
  | 25 => (2, 0)
  | 26 => (3, 0)
  | 33 => (2, 1)
  | 38 => (5, 5)
  | 41 => (2, 2)
  | 42 => (5, 0)
  | 43 => (3, 1)
  | 45 => (0, 5)
  | 47 => (0, 2)
  | 49 => (2, 3)
  | 55 => (0, 4)
  | 57 => (2, 4)
  | 58 => (1, 5)
  | 59 => (5, 1)
  | 60 => (3, 2)
  | 65 => (2, 5)
  | 66 => (1, 4)
  | 74 => (1, 3)
  | 76 => (5, 2)
  | 77 => (3, 3)
  | 82 => (1, 2)
  | 87 => (0, 3)
  | _ => (0, 0)

private theorem inv17_89_8_leftInverse :
    Function.LeftInverse inv17_89_8 (Function.uncurry (s1Box 17 89 8)) := by
  rintro ⟨i, j⟩
  fin_cases i
  · fin_cases j
    · change inv17_89_8 (s1Box 17 89 8 0 0) = (0, 0)
      rw [s1Box_row0_zero]; decide
    all_goals
      change inv17_89_8 (s1Box 17 89 8 0 _) = (0, _)
      rw [s1Box_row0_of_ne_zero 17 89 8 (by decide)]; decide
  · change inv17_89_8 (s1Box 17 89 8 1 j) = (1, j)
    rw [s1Box_row1]; fin_cases j <;> decide
  · change inv17_89_8 (s1Box 17 89 8 2 j) = (2, j)
    rw [s1Box_row2]; fin_cases j <;> decide
  · change inv17_89_8 (s1Box 17 89 8 3 j) = (3, j)
    rw [s1Box_row3]; fin_cases j <;> decide
  · change inv17_89_8 (s1Box 17 89 8 4 j) = (4, j)
    rw [s1Box_row4]; fin_cases j <;> decide
  · change inv17_89_8 (s1Box 17 89 8 5 j) = (5, j)
    rw [s1Box_row5]; fin_cases j <;> decide

/-- Sharpness witness at `n = 8`: for primes `P = 17` and `Q = 89`, all 36 entries of
the full `6 × 6` box `S1(17, 89, 8)` are pairwise distinct in `ZMod 89`. -/
theorem s1Box_17_89_8_injective :
    Function.Injective (Function.uncurry (s1Box 17 89 8)) :=
  inv17_89_8_leftInverse.injective

/-- Non-degenerate session configuration witness for any `k ≤ 6` (in particular all paper
sizes `k ∈ {3, 4, 5}`) using primes `P = 17`, `Q = 89`, `n = 8`. -/
def largePrimeSessionConfig {k : ℕ} (w₁ w₂ : SubboxOffset k) :
    SessionConfig k where
  p := 17
  q := 89
  n := 8
  hp := by decide
  hq := by decide
  layer2 := w₁
  layer2_inj := s1Subbox_injective_of_s1Box_injective w₁ s1Box_17_89_8_injective
  layer3 := w₂

/-- Joint non-vacuity across all valid paper box sizes `k ∈ {3, 4, 5}` (Section 2):
there exists a genuine `SessionConfig k` with prime `(P, Q)` and duplicate-free `S1` subbox. -/
theorem exists_sessionConfig_of_validBoxSize {k : ℕ} (hk : ValidBoxSize k) :
    Nonempty (SessionConfig k) :=
  ⟨largePrimeSessionConfig (SubboxOffset.topLeft hk.le_six) (SubboxOffset.topLeft hk.le_six)⟩

end Papers.arxiv_1201_5443

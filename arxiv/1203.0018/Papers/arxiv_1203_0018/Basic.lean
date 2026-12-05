module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantine Zelator, "The Rational Number
   n/p as a sum of two unit fractions", arXiv:1203.0018 (v1), https://arxiv.org/abs/1203.0018v1.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Defs

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Diophantine Equation $nxy = p(x + y)$ and Two-Term Unit Fractions: Foundations

This module formalizes the foundational definitions, introductory identities, rational
unit-fraction equivalence, and arithmetic lemma from Konstantine Zelator's paper
*The Rational Number $n/p$ as a sum of two unit fractions* (`arXiv:1203.0018v1`).

## Main declarations

- `Papers.arxiv_1203_0018.IsSolution`, `isSolution_def`, `isSolution_iff`, `isSolution_comm`:
  positive integer solutions `(x, y)` to the symmetric Diophantine equation
  `n * x * y = p * (x + y)`.
- `Papers.arxiv_1203_0018.solutionSet`, `solutionSet_def`, `mem_solutionSet_iff`:
  the set of positive integer solution pairs `(x, y) : ℕ × ℕ`.
- `Papers.arxiv_1203_0018.isSolution_iff_field`, `isSolution_iff_rat`:
  equivalence of `n * x * y = p * (x + y)` with the unit-fraction decomposition
  `n / p = 1 / x + 1 / y` in any characteristic-zero field and in `ℚ`.
- `Papers.arxiv_1203_0018.prime_gcd_eq_one_iff_not_dvd`:
  for prime `p`, `Nat.gcd p n = 1 ↔ ¬ p ∣ n`.
- `Papers.arxiv_1203_0018.intro_solution_two`, `intro_solution_three`:
  the particular positive integer solutions to `2 * x * y = n * (x + y)` (for odd `n`)
  and `3 * x * y = n * (x + y)` (for `n ≡ 2 [MOD 3]`) discussed in the introduction.
- `Papers.arxiv_1203_0018.unitFraction_split`, `unitFraction_split_rat`:
  the splitting identity `1 / k = 1 / (k + 1) + 1 / (k * (k + 1))`.
- `Papers.arxiv_1203_0018.euclid_lemma`:
  Euclid's lemma on divisibility of a product by a coprime divisor.

## Source correspondence

All references are to `main.tex` (`arXiv:1203.0018v1`):

- Section 1 (`main.tex:34-48`): `intro_solution_two`, `intro_solution_three`.
- Section 1 (`main.tex:51-61`, equation `E1` at `main.tex:81`):
  `IsSolution`, `solutionSet`, `isSolution_iff_field`, `isSolution_iff_rat`.
- Section 1 (`main.tex:71-73`): `unitFraction_split`, `unitFraction_split_rat`.
- Section 1 (`main.tex:78`): `prime_gcd_eq_one_iff_not_dvd`.
- Section 2, Lemma 1 (`main.tex:120-123`): `euclid_lemma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1203_0018

/-! ### 1. Positive Integer Solutions and Unit-Fraction Equivalence -/

/-- A pair `(x, y)` of natural numbers is a positive integer solution to the symmetric
Diophantine equation `n * x * y = p * (x + y)` when `0 < x`, `0 < y`, and
`n * x * y = p * (x + y)`. -/
def IsSolution (p n x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ n * x * y = p * (x + y)

/-- Definitional equality for `IsSolution`. -/
theorem isSolution_def (p n x y : ℕ) :
    IsSolution p n x y = (0 < x ∧ 0 < y ∧ n * x * y = p * (x + y)) := by
  rfl

/-- Unfolding characterization of `IsSolution`. -/
@[simp]
theorem isSolution_iff {p n x y : ℕ} :
    IsSolution p n x y ↔ 0 < x ∧ 0 < y ∧ n * x * y = p * (x + y) :=
  Iff.rfl

/-- Positivity of the first coordinate of a solution. -/
theorem IsSolution.pos_fst {p n x y : ℕ} (h : IsSolution p n x y) : 0 < x :=
  h.1

/-- Positivity of the second coordinate of a solution. -/
theorem IsSolution.pos_snd {p n x y : ℕ} (h : IsSolution p n x y) : 0 < y :=
  h.2.1

/-- The Diophantine equation `n * x * y = p * (x + y)` satisfied by a solution. -/
theorem IsSolution.eq_mul {p n x y : ℕ} (h : IsSolution p n x y) :
    n * x * y = p * (x + y) :=
  h.2.2

/-- Symmetry of solutions in `(x, y)`. -/
theorem IsSolution.symm {p n x y : ℕ} (h : IsSolution p n x y) :
    IsSolution p n y x := by
  refine ⟨h.2.1, h.1, ?_⟩
  have heq := h.2.2
  ring_nf at heq ⊢
  exact heq

/-- Symmetry equivalence for `IsSolution`. -/
theorem isSolution_comm {p n x y : ℕ} :
    IsSolution p n x y ↔ IsSolution p n y x :=
  ⟨IsSolution.symm, IsSolution.symm⟩

/-- The set of all positive integer solution pairs `(x, y) : ℕ × ℕ` to `n * x * y = p * (x + y)`. -/
def solutionSet (p n : ℕ) : Set (ℕ × ℕ) :=
  {q | IsSolution p n q.1 q.2}

/-- Definitional equality for `solutionSet`. -/
theorem solutionSet_def (p n : ℕ) :
    solutionSet p n = {q | IsSolution p n q.1 q.2} := by
  rfl

/-- Membership characterization for `solutionSet`. -/
theorem mem_solutionSet_iff {p n : ℕ} {q : ℕ × ℕ} :
    q ∈ solutionSet p n ↔ IsSolution p n q.1 q.2 :=
  Iff.rfl

/-- Over any field `K` of characteristic zero and for positive `p`, `(x, y)` is a positive
integer solution to `n * x * y = p * (x + y)` if and only if `0 < x`, `0 < y`, and
`(n : K) / p = 1 / x + 1 / y`. -/
theorem isSolution_iff_field (K : Type*) [Field K] [CharZero K] {p n x y : ℕ} (hp : 0 < p) :
    IsSolution p n x y ↔
      0 < x ∧ 0 < y ∧ (n : K) / (p : K) = 1 / (x : K) + 1 / (y : K) := by
  constructor
  · rintro ⟨hx, hy, heq⟩
    refine ⟨hx, hy, ?_⟩
    have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
    have hxK : (x : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hx)
    have hyK : (y : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hy)
    have heqK : (n : K) * x * y = (p : K) * (x + y) := by
      exact_mod_cast heq
    field_simp
    calc
      (n : K) * (x : K) * (y : K) = (p : K) * ((x : K) + (y : K)) := heqK
      _ = (p : K) * ((y : K) + (x : K)) := by ring
  · rintro ⟨hx, hy, heq⟩
    refine ⟨hx, hy, ?_⟩
    have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
    have hxK : (x : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hx)
    have hyK : (y : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hy)
    have hmul : (n : K) * x * y = (p : K) * (x + y) := by
      field_simp at heq
      calc
        (n : K) * (x : K) * (y : K) = (p : K) * ((y : K) + (x : K)) := heq
        _ = (p : K) * ((x : K) + (y : K)) := by ring
    exact_mod_cast hmul

/-- Over `ℚ` and for positive `p`, `(x, y)` is a positive integer solution to
`n * x * y = p * (x + y)` if and only if `0 < x`, `0 < y`, and
`(n : ℚ) / p = 1 / x + 1 / y`. -/
theorem isSolution_iff_rat {p n x y : ℕ} (hp : 0 < p) :
    IsSolution p n x y ↔
      0 < x ∧ 0 < y ∧ (n : ℚ) / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) :=
  isSolution_iff_field ℚ hp

/-- For a prime `p`, `Nat.gcd p n = 1` if and only if `p` does not divide `n`. -/
theorem prime_gcd_eq_one_iff_not_dvd {p n : ℕ} (hp : p.Prime) :
    Nat.gcd p n = 1 ↔ ¬ p ∣ n :=
  hp.coprime_iff_not_dvd

/-! ### 2. Introductory Solutions and Unit-Fraction Splitting Identity -/

/-- For an odd natural number `n`, the pair `((n + 1) / 2, n * ((n + 1) / 2))` equals
`((n - 1) / 2 + 1, n * ((n - 1) / 2 + 1))` and is a positive integer solution to
`2 * x * y = n * (x + y)`. -/
theorem intro_solution_two {n : ℕ} (hn : Odd n) :
    (n + 1) / 2 = (n - 1) / 2 + 1 ∧
      n * ((n - 1) / 2 + 1) = n * ((n + 1) / 2) ∧
      IsSolution n 2 ((n + 1) / 2) (n * ((n + 1) / 2)) := by
  rcases hn with ⟨k, rfl⟩
  have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h2 : (2 * k + 1 - 1) / 2 + 1 = k + 1 := by omega
  refine ⟨by rw [h1, h2], by rw [h1, h2], ?_⟩
  rw [isSolution_iff, h1]
  refine ⟨by omega, Nat.mul_pos (by omega) (by omega), ?_⟩
  ring

/-- For a natural number `n` with `n % 3 = 2`, the pair `((n + 1) / 3, n * ((n + 1) / 3))`
equals `((n - 2) / 3 + 1, n * ((n - 2) / 3 + 1))` and is a positive integer solution to
`3 * x * y = n * (x + y)`. -/
theorem intro_solution_three {n : ℕ} (hn : n % 3 = 2) :
    (n + 1) / 3 = (n - 2) / 3 + 1 ∧
      n * ((n - 2) / 3 + 1) = n * ((n + 1) / 3) ∧
      IsSolution n 3 ((n + 1) / 3) (n * ((n + 1) / 3)) := by
  have hq : n = 3 * (n / 3) + 2 := by omega
  set k := n / 3
  have h1 : (3 * k + 2 + 1) / 3 = k + 1 := by omega
  have h2 : (3 * k + 2 - 2) / 3 + 1 = k + 1 := by omega
  rw [hq]
  refine ⟨by rw [h1, h2], by rw [h1, h2], ?_⟩
  rw [isSolution_iff, h1]
  refine ⟨by omega, Nat.mul_pos (by omega) (by omega), ?_⟩
  ring

/-- Unit-fraction splitting identity `1 / k = 1 / (k + 1) + 1 / (k * (k + 1))` in any
characteristic-zero field `K` for a positive natural number `k`. -/
theorem unitFraction_split (K : Type*) [Field K] [CharZero K] {k : ℕ} (hk : 0 < k) :
    (1 : K) / (k : K) = 1 / ((k + 1 : ℕ) : K) + 1 / ((k * (k + 1) : ℕ) : K) := by
  have hkK : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hk1K : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hprod : ((k * (k + 1) : ℕ) : K) = (k : K) * ((k + 1 : ℕ) : K) := by
    push_cast
    ring
  rw [hprod]
  field_simp
  push_cast
  ring

/-- Rational unit-fraction splitting identity `1 / k = 1 / (k + 1) + 1 / (k * (k + 1))` for a
positive natural number `k`. -/
theorem unitFraction_split_rat {k : ℕ} (hk : 0 < k) :
    (1 : ℚ) / (k : ℚ) = 1 / ((k + 1 : ℕ) : ℚ) + 1 / ((k * (k + 1) : ℕ) : ℚ) :=
  unitFraction_split ℚ hk

/-! ### 3. Euclid's Lemma -/

/-- Euclid's lemma: if `a` divides `b * c` and `Nat.gcd a b = 1`, then `a` divides `c`. -/
theorem euclid_lemma {a b c : ℕ} (hdvd : a ∣ b * c) (hcop : Nat.gcd a b = 1) : a ∣ c :=
  (show Nat.Coprime a b from hcop).dvd_of_dvd_mul_left hdvd

end Papers.arxiv_1203_0018

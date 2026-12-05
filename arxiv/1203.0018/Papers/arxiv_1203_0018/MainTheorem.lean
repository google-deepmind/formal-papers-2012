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

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Card
public import Papers.arxiv_1203_0018.Basic

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Classification of Positive Integer Solutions to $nxy = p(x + y)$

This module formalizes Section 3 and Theorem 1 of Konstantine Zelator's paper
*The Rational Number $n/p$ as a sum of two unit fractions* (`arXiv:1203.0018v1`),
giving the complete classification of positive integer solutions to
$$n x y = p (x + y) \qquad \Longleftrightarrow \qquad \frac{n}{p} = \frac{1}{x} + \frac{1}{y}$$
for a prime `p` and an integer `n ≥ 2` with `Nat.gcd p n = 1`.

## Main declarations

- Solution verification and pairwise distinctness:
  `Papers.arxiv_1203_0018.isSolution_diag_two`,
  `Papers.arxiv_1203_0018.isSolution_div_left`,
  `Papers.arxiv_1203_0018.isSolution_div_right`,
  `Papers.arxiv_1203_0018.solutions_div_ne`,
  `Papers.arxiv_1203_0018.solutions_two_pairwise_ne`.
- Section 3 gcd reduction and case analysis:
  `Papers.arxiv_1203_0018.gcd_reduction`,
  `Papers.arxiv_1203_0018.prime_dvd_gcd_or_mul`,
  `Papers.arxiv_1203_0018.case1_subcase_left`,
  `Papers.arxiv_1203_0018.case1_classification`,
  `Papers.arxiv_1203_0018.case2_classification`,
  `Papers.arxiv_1203_0018.solution_classification`.
- Theorem 1 and its rational unit-fraction form:
  `Papers.arxiv_1203_0018.theorem_one_part_i`,
  `Papers.arxiv_1203_0018.theorem_one_part_ii`,
  `Papers.arxiv_1203_0018.theorem_one_part_iii`,
  `Papers.arxiv_1203_0018.theorem_one`,
  `Papers.arxiv_1203_0018.theorem_one_unitFraction`.
- Concrete intended-domain instances and hypothesis sharpness:
  `Papers.arxiv_1203_0018.solutionSet_three_two`,
  `Papers.arxiv_1203_0018.solutionSet_five_three`,
  `Papers.arxiv_1203_0018.solutionSet_two_three`,
  `Papers.arxiv_1203_0018.solutionSet_five_four`,
  `Papers.arxiv_1203_0018.isSolution_one_double`,
  `Papers.arxiv_1203_0018.isSolution_two_two_diag`,
  `Papers.arxiv_1203_0018.isSolution_four_three`.

## Source correspondence

All references are to `main.tex` (`arXiv:1203.0018v1`):

- Section 3, Part 1 (`main.tex:130-141`): `isSolution_diag_two`, `isSolution_div_left`,
  `isSolution_div_right`, `solutions_div_ne`, `solutions_two_pairwise_ne`.
- Section 3, equations `E2`–`E4` (`main.tex:143-175`): `gcd_reduction`, `prime_dvd_gcd_or_mul`.
- Section 3, Case 1, equations `E5`–`E8` (`main.tex:178-237`):
  `case1_subcase_left`, `case1_classification`.
- Section 3, Case 2, equations `E9`–`E12` (`main.tex:240-272`): `case2_classification`.
- Section 3 combined exhaustiveness (`main.tex:143-272`): `solution_classification`.
- Section 1, Theorem 1 (`main.tex:77-113`, equation `E1` at `main.tex:81`):
  `theorem_one_part_i`, `theorem_one_part_ii`, `theorem_one_part_iii`, `theorem_one`,
  `theorem_one_unitFraction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1203_0018

/-! ### 1. Verification of Listed Solutions and Pairwise Distinctness -/

/-- For every positive natural number `p`, `(p, p)` is a positive integer solution to
`2 * x * y = p * (x + y)`, with both sides equal to `2 * p ^ 2`. -/
theorem isSolution_diag_two {p : ℕ} (hp : 0 < p) : IsSolution p 2 p p := by
  rw [isSolution_iff]
  refine ⟨hp, hp, ?_⟩
  ring

private lemma div_pos_of_dvd_succ {p n : ℕ} (hdvd : n ∣ p + 1) : 0 < (p + 1) / n := by
  have hmul : n * ((p + 1) / n) = p + 1 := Nat.mul_div_cancel' hdvd
  exact Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hmul
    omega

/-- For positive `p` and any divisor `n` of `p + 1`, the pair `(p * ((p + 1) / n), (p + 1) / n)`
is a positive integer solution to `n * x * y = p * (x + y)`. -/
theorem isSolution_div_left {p n : ℕ} (hp : 0 < p) (hdvd : n ∣ p + 1) :
    IsSolution p n (p * ((p + 1) / n)) ((p + 1) / n) := by
  have hmul : n * ((p + 1) / n) = p + 1 := Nat.mul_div_cancel' hdvd
  have hq_pos : 0 < (p + 1) / n := div_pos_of_dvd_succ hdvd
  rw [isSolution_iff]
  refine ⟨Nat.mul_pos hp hq_pos, hq_pos, ?_⟩
  calc
    n * (p * ((p + 1) / n)) * ((p + 1) / n)
        = p * (n * ((p + 1) / n)) * ((p + 1) / n) := by ring
    _ = p * (p + 1) * ((p + 1) / n) := by rw [hmul]
    _ = p * (p * ((p + 1) / n) + (p + 1) / n) := by ring

/-- Symmetric counterpart of `isSolution_div_left`: for positive `p` and `n ∣ p + 1`, the pair
`((p + 1) / n, p * ((p + 1) / n))` is a positive integer solution to `n * x * y = p * (x + y)`. -/
theorem isSolution_div_right {p n : ℕ} (hp : 0 < p) (hdvd : n ∣ p + 1) :
    IsSolution p n ((p + 1) / n) (p * ((p + 1) / n)) :=
  (isSolution_div_left hp hdvd).symm

/-- For `2 ≤ p` and `n ∣ p + 1`, the two asymmetric solutions `(p * ((p + 1) / n), (p + 1) / n)`
and `((p + 1) / n, p * ((p + 1) / n))` are distinct. -/
theorem solutions_div_ne {p n : ℕ} (hp : 2 ≤ p) (hdvd : n ∣ p + 1) :
    (p * ((p + 1) / n), (p + 1) / n) ≠ ((p + 1) / n, p * ((p + 1) / n)) := by
  have hq_pos : 0 < (p + 1) / n := div_pos_of_dvd_succ hdvd
  intro heq
  have hfst : p * ((p + 1) / n) = (p + 1) / n := congrArg Prod.fst heq
  have h1 : p * ((p + 1) / n) = 1 * ((p + 1) / n) := by simpa using hfst
  have hp1 : p = 1 := Nat.eq_of_mul_eq_mul_right hq_pos h1
  omega

/-- For `3 ≤ p` with `2 ∣ p + 1`, the three pairs `(p, p)`, `(p * ((p + 1) / 2), (p + 1) / 2)`,
and `((p + 1) / 2, p * ((p + 1) / 2))` are pairwise distinct. -/
theorem solutions_two_pairwise_ne {p : ℕ} (hp : 3 ≤ p) (hodd : 2 ∣ p + 1) :
    (p, p) ≠ (p * ((p + 1) / 2), (p + 1) / 2) ∧
      (p, p) ≠ ((p + 1) / 2, p * ((p + 1) / 2)) ∧
      (p * ((p + 1) / 2), (p + 1) / 2) ≠ ((p + 1) / 2, p * ((p + 1) / 2)) := by
  have hlt : (p + 1) / 2 < p := by omega
  refine ⟨?_, ?_, solutions_div_ne (by omega) hodd⟩
  · intro heq
    have hsnd : p = (p + 1) / 2 := congrArg Prod.snd heq
    omega
  · intro heq
    have hfst : p = (p + 1) / 2 := congrArg Prod.fst heq
    omega

/-! ### 2. GCD Reduction and Case Analysis -/

/-- GCD reduction of a positive integer solution `(t₁, t₂)`: letting `d = Nat.gcd t₁ t₂`,
`u₁ = t₁ / d`, and `u₂ = t₂ / d`, we obtain `t₁ = d * u₁`, `t₂ = d * u₂`, `Nat.gcd u₁ u₂ = 1`,
and the reduced equation `p * (u₁ + u₂) = n * d * u₁ * u₂`. -/
theorem gcd_reduction {p n t₁ t₂ : ℕ} (hsol : IsSolution p n t₁ t₂) :
    let d := Nat.gcd t₁ t₂
    let u₁ := t₁ / d
    let u₂ := t₂ / d
    0 < d ∧ 0 < u₁ ∧ 0 < u₂ ∧ t₁ = d * u₁ ∧ t₂ = d * u₂ ∧
      Nat.gcd u₁ u₂ = 1 ∧ p * (u₁ + u₂) = n * d * u₁ * u₂ := by
  intro d u₁ u₂
  have ht₁ : 0 < t₁ := hsol.pos_fst
  have ht₂ : 0 < t₂ := hsol.pos_snd
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left t₂ ht₁
  have hd₁ : d ∣ t₁ := Nat.gcd_dvd_left t₁ t₂
  have hd₂ : d ∣ t₂ := Nat.gcd_dvd_right t₁ t₂
  have hmul₁ : t₁ = d * u₁ := (Nat.mul_div_cancel' hd₁).symm
  have hmul₂ : t₂ = d * u₂ := (Nat.mul_div_cancel' hd₂).symm
  have hu₁_pos : 0 < u₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hmul₁
    omega
  have hu₂_pos : 0 < u₂ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hmul₂
    omega
  have hcop_u : Nat.gcd u₁ u₂ = 1 := by
    have hmul_gcd : d * Nat.gcd u₁ u₂ = d * 1 := by
      calc
        d * Nat.gcd u₁ u₂ = Nat.gcd (d * u₁) (d * u₂) := (Nat.gcd_mul_left d u₁ u₂).symm
        _ = Nat.gcd t₁ t₂ := by rw [← hmul₁, ← hmul₂]
        _ = d := rfl
        _ = d * 1 := (mul_one d).symm
    exact Nat.eq_of_mul_eq_mul_left hd_pos hmul_gcd
  have heq : p * (u₁ + u₂) = n * d * u₁ * u₂ := by
    have hraw := hsol.eq_mul
    rw [hmul₁, hmul₂] at hraw
    have hd_eq : d * (p * (u₁ + u₂)) = d * (n * d * u₁ * u₂) := by
      calc
        d * (p * (u₁ + u₂)) = p * (d * u₁ + d * u₂) := by ring
        _ = n * (d * u₁) * (d * u₂) := hraw.symm
        _ = d * (n * d * u₁ * u₂) := by ring
    exact Nat.eq_of_mul_eq_mul_left hd_pos hd_eq
  exact ⟨hd_pos, hu₁_pos, hu₂_pos, hmul₁, hmul₂, hcop_u, heq⟩

/-- From the reduced equation `p * (u₁ + u₂) = n * d * u₁ * u₂` with prime `p` and
`Nat.gcd p n = 1`, Euclid's lemma yields `p ∣ u₁ * u₂ ∨ p ∣ d`. -/
theorem prime_dvd_gcd_or_mul {p n d u₁ u₂ : ℕ} (hp : p.Prime) (hcop : Nat.gcd p n = 1)
    (heq : p * (u₁ + u₂) = n * d * u₁ * u₂) :
    p ∣ u₁ * u₂ ∨ p ∣ d := by
  have hdvd_prod : p ∣ n * (d * (u₁ * u₂)) := by
    refine ⟨u₁ + u₂, ?_⟩
    calc
      n * (d * (u₁ * u₂)) = n * d * u₁ * u₂ := by ring
      _ = p * (u₁ + u₂) := heq.symm
  have hdvd_du : p ∣ d * (u₁ * u₂) := euclid_lemma hdvd_prod hcop
  rcases hp.dvd_mul.mp hdvd_du with hpd | hpu
  · exact Or.inr hpd
  · exact Or.inl hpu

/-- Case 1, Subcase 1a: if `p` is prime, `Nat.gcd u₁ u₂ = 1`, `p * (u₁ + u₂) = n * d * u₁ * u₂`,
and `p ∣ u₁`, then `u₁ = p`, `u₂ = 1`, `n ∣ p + 1`, and `d = (p + 1) / n`. -/
theorem case1_subcase_left {p n d u₁ u₂ : ℕ} (hp : p.Prime) (hcop_u : Nat.gcd u₁ u₂ = 1)
    (heq : p * (u₁ + u₂) = n * d * u₁ * u₂) (hpu₁ : p ∣ u₁) :
    u₁ = p ∧ u₂ = 1 ∧ n ∣ p + 1 ∧ d = (p + 1) / n := by
  rcases hpu₁ with ⟨v₁, rfl⟩
  have hcancel : p * v₁ + u₂ = n * d * v₁ * u₂ := by
    have hmul : p * (p * v₁ + u₂) = p * (n * d * v₁ * u₂) := by
      calc
        p * (p * v₁ + u₂) = n * d * (p * v₁) * u₂ := heq
        _ = p * (n * d * v₁ * u₂) := by ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  have hv₁_dvd_u₂ : v₁ ∣ u₂ := by
    have hsum : v₁ ∣ p * v₁ + u₂ := by
      rw [hcancel]
      exact ⟨n * d * u₂, by ring⟩
    exact (Nat.dvd_add_right ⟨p, by ring⟩).mp hsum
  have hv₁_dvd_u₁ : v₁ ∣ p * v₁ := ⟨p, by ring⟩
  have hv₁_eq : v₁ = 1 := by
    have h1 : v₁ ∣ Nat.gcd (p * v₁) u₂ := Nat.dvd_gcd hv₁_dvd_u₁ hv₁_dvd_u₂
    rw [hcop_u] at h1
    exact Nat.dvd_one.mp h1
  subst hv₁_eq
  rw [mul_one] at hcop_u hcancel
  have hu₂_dvd_p : u₂ ∣ p := by
    have hsum : u₂ ∣ p + u₂ := by
      rw [hcancel]
      exact ⟨n * d, by ring⟩
    exact (Nat.dvd_add_left ⟨1, by ring⟩).mp hsum
  have hu₂_eq : u₂ = 1 := by
    rcases hp.eq_one_or_self_of_dvd u₂ hu₂_dvd_p with h1 | hp_eq
    · exact h1
    · exfalso
      rw [hp_eq, Nat.gcd_self] at hcop_u
      exact hp.ne_one hcop_u
  subst hu₂_eq
  have hnd : p + 1 = n * d := by
    simpa [mul_one] using hcancel
  have hdvd : n ∣ p + 1 := ⟨d, hnd⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hnd
    omega
  have hd_eq : d = (p + 1) / n := by
    rw [hnd, Nat.mul_div_cancel_left d hn_pos]
  exact ⟨mul_one p, rfl, hdvd, hd_eq⟩

/-- Case 1 combined: if `p` is prime, `Nat.gcd u₁ u₂ = 1`, `p * (u₁ + u₂) = n * d * u₁ * u₂`,
and `p ∣ u₁ * u₂`, then `n ∣ p + 1` and `(d * u₁, d * u₂)` is either
`(p * ((p + 1) / n), (p + 1) / n)` or `((p + 1) / n, p * ((p + 1) / n))`. -/
theorem case1_classification {p n d u₁ u₂ : ℕ} (hp : p.Prime) (hcop_u : Nat.gcd u₁ u₂ = 1)
    (heq : p * (u₁ + u₂) = n * d * u₁ * u₂) (hpu : p ∣ u₁ * u₂) :
    n ∣ p + 1 ∧
      ((d * u₁, d * u₂) = (p * ((p + 1) / n), (p + 1) / n) ∨
        (d * u₁, d * u₂) = ((p + 1) / n, p * ((p + 1) / n))) := by
  rcases hp.dvd_mul.mp hpu with hpu₁ | hpu₂
  · rcases case1_subcase_left hp hcop_u heq hpu₁ with ⟨hu₁, hu₂, hdvd, hd⟩
    refine ⟨hdvd, Or.inl ?_⟩
    rw [hu₁, hu₂, hd, mul_one, mul_comm]
  · have hcop_u' : Nat.gcd u₂ u₁ = 1 := by rw [Nat.gcd_comm]; exact hcop_u
    have heq' : p * (u₂ + u₁) = n * d * u₂ * u₁ := by
      calc
        p * (u₂ + u₁) = p * (u₁ + u₂) := by ring
        _ = n * d * u₁ * u₂ := heq
        _ = n * d * u₂ * u₁ := by ring
    rcases case1_subcase_left hp hcop_u' heq' hpu₂ with ⟨hu₂, hu₁, hdvd, hd⟩
    refine ⟨hdvd, Or.inr ?_⟩
    rw [hu₁, hu₂, hd, mul_one, mul_comm]

/-- Case 2: if `p` is prime, `2 ≤ n`, `Nat.gcd u₁ u₂ = 1`, `p * (u₁ + u₂) = n * d * u₁ * u₂`,
and `p ∣ d`, then `n = 2` and `(d * u₁, d * u₂) = (p, p)`. -/
theorem case2_classification {p n d u₁ u₂ : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    (hcop_u : Nat.gcd u₁ u₂ = 1) (heq : p * (u₁ + u₂) = n * d * u₁ * u₂) (hpd : p ∣ d) :
    n = 2 ∧ (d * u₁, d * u₂) = (p, p) := by
  rcases hpd with ⟨δ, rfl⟩
  have hcancel : u₁ + u₂ = n * δ * u₁ * u₂ := by
    have hmul : p * (u₁ + u₂) = p * (n * δ * u₁ * u₂) := by
      calc
        p * (u₁ + u₂) = n * (p * δ) * u₁ * u₂ := heq
        _ = p * (n * δ * u₁ * u₂) := by ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  have hu₁_dvd_u₂ : u₁ ∣ u₂ := by
    have hsum : u₁ ∣ u₁ + u₂ := by
      rw [hcancel]
      exact ⟨n * δ * u₂, by ring⟩
    exact (Nat.dvd_add_right dvd_rfl).mp hsum
  have hu₂_dvd_u₁ : u₂ ∣ u₁ := by
    have hsum : u₂ ∣ u₁ + u₂ := by
      rw [hcancel]
      exact ⟨n * δ * u₁, by ring⟩
    exact (Nat.dvd_add_left dvd_rfl).mp hsum
  have hu₁_eq : u₁ = 1 := by
    have h1 : u₁ ∣ Nat.gcd u₁ u₂ := Nat.dvd_gcd dvd_rfl hu₁_dvd_u₂
    rw [hcop_u] at h1
    exact Nat.dvd_one.mp h1
  have hu₂_eq : u₂ = 1 := by
    have h1 : u₂ ∣ Nat.gcd u₁ u₂ := Nat.dvd_gcd hu₂_dvd_u₁ dvd_rfl
    rw [hcop_u] at h1
    exact Nat.dvd_one.mp h1
  subst hu₁_eq
  subst hu₂_eq
  have h2 : 2 = n * δ := by
    simpa [mul_one] using hcancel
  have hδ_pos : 0 < δ := by
    by_contra h
    have h0 : δ = 0 := by omega
    rw [h0, mul_zero] at h2
    omega
  have hn_le : n ≤ 2 := by
    calc
      n = n * 1 := (mul_one n).symm
      _ ≤ n * δ := Nat.mul_le_mul_left n hδ_pos
      _ = 2 := h2.symm
  have hn_eq : n = 2 := by omega
  have hδ_eq : δ = 1 := by
    rw [hn_eq] at h2
    omega
  refine ⟨hn_eq, ?_⟩
  rw [hδ_eq, mul_one, mul_one]

/-- Unified exhaustiveness classification: for prime `p`, `2 ≤ n`, and `Nat.gcd p n = 1`,
every positive integer solution `(t₁, t₂)` to `n * x * y = p * (x + y)` satisfies either
`n ∣ p + 1` with `(t₁, t₂)` one of the two asymmetric pairs, or `n = 2` with `(t₁, t₂) = (p, p)`. -/
theorem solution_classification {p n t₁ t₂ : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    (hcop : Nat.gcd p n = 1) (hsol : IsSolution p n t₁ t₂) :
    (n ∣ p + 1 ∧
        ((t₁, t₂) = (p * ((p + 1) / n), (p + 1) / n) ∨
          (t₁, t₂) = ((p + 1) / n, p * ((p + 1) / n)))) ∨
      (n = 2 ∧ (t₁, t₂) = (p, p)) := by
  have hred := gcd_reduction hsol
  dsimp only at hred
  rcases hred with ⟨_, _, _, ht₁, ht₂, hcop_u, heq⟩
  rcases prime_dvd_gcd_or_mul hp hcop heq with hpu | hpd
  · left
    have hcase1 := case1_classification hp hcop_u heq hpu
    rwa [← ht₁, ← ht₂] at hcase1
  · right
    have hcase2 := case2_classification hp hn hcop_u heq hpd
    rwa [← ht₁, ← ht₂] at hcase2

/-! ### 3. Main Theorem and Unit-Fraction Corollary -/

private lemma prime_two_dvd_succ_of_three_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    2 ∣ p + 1 := by
  have hne2 : p ≠ 2 := by omega
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact absurd rfl hne2
  · omega

private lemma prime_coprime_two_of_three_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Nat.gcd p 2 = 1 := by
  rw [prime_gcd_eq_one_iff_not_dvd hp]
  intro hdvd
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Main classification, Part (i): for a prime `p ≥ 3`, the equation `2 * x * y = p * (x + y)`
has exactly three distinct positive integer solutions, namely `(p, p)`,
`(p * ((p + 1) / 2), (p + 1) / 2)`, and `((p + 1) / 2, p * ((p + 1) / 2))`. -/
theorem theorem_one_part_i {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    solutionSet p 2 =
        {(p, p), (p * ((p + 1) / 2), (p + 1) / 2), ((p + 1) / 2, p * ((p + 1) / 2))} ∧
      (solutionSet p 2).ncard = 3 := by
  have hodd : 2 ∣ p + 1 := prime_two_dvd_succ_of_three_le hp hp3
  have hcop : Nat.gcd p 2 = 1 := prime_coprime_two_of_three_le hp hp3
  have hset : solutionSet p 2 =
      {(p, p), (p * ((p + 1) / 2), (p + 1) / 2), ((p + 1) / 2, p * ((p + 1) / 2))} := by
    ext ⟨x, y⟩
    rw [mem_solutionSet_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hsol
      rcases solution_classification hp (by omega) hcop hsol with ⟨_, h1 | h2⟩ | ⟨_, h3⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
      · exact Or.inl h3
    · rintro (h1 | h2 | h3)
      · cases h1
        exact isSolution_diag_two hp.pos
      · cases h2
        exact isSolution_div_left hp.pos hodd
      · cases h3
        exact isSolution_div_right hp.pos hodd
  refine ⟨hset, ?_⟩
  rw [hset]
  rcases solutions_two_pairwise_ne hp3 hodd with ⟨h12, h13, h23⟩
  have hnot1 : (p, p) ∉
      ({(p * ((p + 1) / 2), (p + 1) / 2), ((p + 1) / 2, p * ((p + 1) / 2))} : Set (ℕ × ℕ)) := by
    simp [h12, h13]
  have hnot2 : (p * ((p + 1) / 2), (p + 1) / 2) ∉
      ({((p + 1) / 2, p * ((p + 1) / 2))} : Set (ℕ × ℕ)) := by
    simp [h23]
  rw [Set.ncard_insert_of_notMem hnot1, Set.ncard_insert_of_notMem hnot2, Set.ncard_singleton]

/-- Main classification, Part (ii): for a prime `p` and `n ≥ 3` with `n ∣ p + 1`, the equation
`n * x * y = p * (x + y)` has exactly two distinct positive integer solutions, namely
`(p * ((p + 1) / n), (p + 1) / n)` and `((p + 1) / n, p * ((p + 1) / n))`. -/
theorem theorem_one_part_ii {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) (hdvd : n ∣ p + 1) :
    solutionSet p n =
        {(p * ((p + 1) / n), (p + 1) / n), ((p + 1) / n, p * ((p + 1) / n))} ∧
      (solutionSet p n).ncard = 2 := by
  have hcop : Nat.gcd p n = 1 := by
    rw [prime_gcd_eq_one_iff_not_dvd hp]
    intro hpn
    have hp_dvd_succ : p ∣ p + 1 := dvd_trans hpn hdvd
    have hp_dvd_one : p ∣ 1 := (Nat.dvd_add_right dvd_rfl).mp hp_dvd_succ
    exact hp.ne_one (Nat.dvd_one.mp hp_dvd_one)
  have hset : solutionSet p n =
      {(p * ((p + 1) / n), (p + 1) / n), ((p + 1) / n, p * ((p + 1) / n))} := by
    ext ⟨x, y⟩
    rw [mem_solutionSet_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hsol
      rcases solution_classification hp (by omega) hcop hsol with ⟨_, h1 | h2⟩ | ⟨hn2, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · omega
    · rintro (h1 | h2)
      · cases h1
        exact isSolution_div_left hp.pos hdvd
      · cases h2
        exact isSolution_div_right hp.pos hdvd
  refine ⟨hset, ?_⟩
  rw [hset]
  have hne : (p * ((p + 1) / n), (p + 1) / n) ≠ ((p + 1) / n, p * ((p + 1) / n)) :=
    solutions_div_ne hp.two_le hdvd
  have hnot : (p * ((p + 1) / n), (p + 1) / n) ∉
      ({((p + 1) / n, p * ((p + 1) / n))} : Set (ℕ × ℕ)) := by
    simp [hne]
  rw [Set.ncard_insert_of_notMem hnot, Set.ncard_singleton]

/-- Main classification, Part (iii): for a prime `p` and `n ≥ 2` with `Nat.gcd p n = 1`, if
`¬ n ∣ p + 1`, then `n * x * y = p * (x + y)` has no positive integer solution. -/
theorem theorem_one_part_iii {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (hcop : Nat.gcd p n = 1)
    (hndvd : ¬ n ∣ p + 1) :
    solutionSet p n = ∅ := by
  ext ⟨x, y⟩
  rw [mem_solutionSet_iff]
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hsol
  rcases solution_classification hp hn hcop hsol with ⟨hdvd, _⟩ | ⟨hn2, _⟩
  · exact hndvd hdvd
  · subst hn2
    have hne2 : p ≠ 2 := by
      intro hp2
      subst hp2
      simp at hcop
    have hodd : 2 ∣ p + 1 := prime_two_dvd_succ_of_three_le hp (by have := hp.two_le; omega)
    exact hndvd hodd

/-- Complete classification of positive integer solutions to `n * x * y = p * (x + y)` for prime
`p`, `n ≥ 2`, and `Nat.gcd p n = 1`:
- if `n = 2` and `p ≥ 3`, there are exactly three distinct solutions;
- if `n ≥ 3` and `n ∣ p + 1`, there are exactly two distinct solutions;
- if `¬ n ∣ p + 1`, there are no solutions. -/
theorem theorem_one {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (hcop : Nat.gcd p n = 1) :
    (n = 2 → 3 ≤ p →
      solutionSet p n =
          {(p, p), (p * ((p + 1) / 2), (p + 1) / 2), ((p + 1) / 2, p * ((p + 1) / 2))} ∧
        (solutionSet p n).ncard = 3) ∧
    (3 ≤ n → n ∣ p + 1 →
      solutionSet p n =
          {(p * ((p + 1) / n), (p + 1) / n), ((p + 1) / n, p * ((p + 1) / n))} ∧
        (solutionSet p n).ncard = 2) ∧
    (¬ n ∣ p + 1 → solutionSet p n = ∅) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl hp3
    exact theorem_one_part_i hp hp3
  · intro hn3 hdvd
    exact theorem_one_part_ii hp hn3 hdvd
  · intro hndvd
    exact theorem_one_part_iii hp hn hcop hndvd

/-- Rational unit-fraction form of the main classification: for prime `p`, `n ≥ 2`, and
`Nat.gcd p n = 1`, the set of positive integer pairs `(x, y)` solving
`(n : ℚ) / p = 1 / x + 1 / y` equals `solutionSet p n` and satisfies the exact trichotomy of
`theorem_one`. -/
theorem theorem_one_unitFraction {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (hcop : Nat.gcd p n = 1) :
    {q : ℕ × ℕ | 0 < q.1 ∧ 0 < q.2 ∧
        (n : ℚ) / (p : ℚ) = 1 / (q.1 : ℚ) + 1 / (q.2 : ℚ)} = solutionSet p n ∧
      (n = 2 → 3 ≤ p →
        {q : ℕ × ℕ | 0 < q.1 ∧ 0 < q.2 ∧
            (n : ℚ) / (p : ℚ) = 1 / (q.1 : ℚ) + 1 / (q.2 : ℚ)} =
          {(p, p), (p * ((p + 1) / 2), (p + 1) / 2), ((p + 1) / 2, p * ((p + 1) / 2))}) ∧
      (3 ≤ n → n ∣ p + 1 →
        {q : ℕ × ℕ | 0 < q.1 ∧ 0 < q.2 ∧
            (n : ℚ) / (p : ℚ) = 1 / (q.1 : ℚ) + 1 / (q.2 : ℚ)} =
          {(p * ((p + 1) / n), (p + 1) / n), ((p + 1) / n, p * ((p + 1) / n))}) ∧
      (¬ n ∣ p + 1 →
        {q : ℕ × ℕ | 0 < q.1 ∧ 0 < q.2 ∧
            (n : ℚ) / (p : ℚ) = 1 / (q.1 : ℚ) + 1 / (q.2 : ℚ)} = ∅) := by
  have heq : {q : ℕ × ℕ | 0 < q.1 ∧ 0 < q.2 ∧
      (n : ℚ) / (p : ℚ) = 1 / (q.1 : ℚ) + 1 / (q.2 : ℚ)} = solutionSet p n := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, mem_solutionSet_iff]
    exact (isSolution_iff_rat hp.pos).symm
  rcases theorem_one hp hn hcop with ⟨h1, h2, h3⟩
  refine ⟨heq, ?_, ?_, ?_⟩
  · intro hn2 hp3
    rw [heq]
    exact (h1 hn2 hp3).1
  · intro hn3 hdvd
    rw [heq]
    exact (h2 hn3 hdvd).1
  · intro hndvd
    rw [heq]
    exact h3 hndvd

/-! ### 4. Concrete Intended-Domain Instances and Hypothesis Sharpness -/

/-- Concrete Part (i) witness: for `p = 3` and `n = 2`, the solution set is
`{(3, 3), (6, 2), (2, 6)}` of cardinality `3`. -/
theorem solutionSet_three_two :
    solutionSet 3 2 = {(3, 3), (6, 2), (2, 6)} ∧ (solutionSet 3 2).ncard = 3 := by
  simpa using theorem_one_part_i (by decide : Nat.Prime 3) (by omega)

/-- Concrete Part (ii) witness with odd prime: for `p = 5` and `n = 3`, the solution set is
`{(10, 2), (2, 10)}` of cardinality `2`. -/
theorem solutionSet_five_three :
    solutionSet 5 3 = {(10, 2), (2, 10)} ∧ (solutionSet 5 3).ncard = 2 := by
  simpa using theorem_one_part_ii (by decide : Nat.Prime 5) (by omega) (by decide)

/-- Concrete Part (ii) witness at the even prime `p = 2`: for `p = 2` and `n = 3`, the solution
set is `{(2, 1), (1, 2)}` of cardinality `2`. -/
theorem solutionSet_two_three :
    solutionSet 2 3 = {(2, 1), (1, 2)} ∧ (solutionSet 2 3).ncard = 2 := by
  simpa using theorem_one_part_ii (by decide : Nat.Prime 2) (by omega) (by decide)

/-- Concrete Part (iii) witness: for `p = 5` and `n = 4`, since `¬ 4 ∣ 6`, there is no positive
integer solution. -/
theorem solutionSet_five_four : solutionSet 5 4 = ∅ :=
  theorem_one_part_iii (by decide : Nat.Prime 5) (by omega) (by decide) (by decide)

/-- Sharpness of `2 ≤ n`: when `n = 1`, `(2 * p, 2 * p)` is an additional positive integer
solution to `1 * x * y = p * (x + y)` for every positive `p`. -/
theorem isSolution_one_double {p : ℕ} (hp : 0 < p) : IsSolution p 1 (2 * p) (2 * p) := by
  rw [isSolution_iff]
  refine ⟨by omega, by omega, ?_⟩
  ring

/-- Sharpness of `Nat.gcd p n = 1`: for `p = 2` and `n = 2`, `¬ 2 ∣ 3`, yet `(2, 2)` is a
positive integer solution to `2 * x * y = 2 * (x + y)`. -/
theorem isSolution_two_two_diag : ¬ (2 : ℕ) ∣ 2 + 1 ∧ IsSolution 2 2 2 2 := by
  refine ⟨by decide, ?_⟩
  rw [isSolution_iff]
  omega

/-- Sharpness of primality of `p`: for composite `p = 4` and `n = 3`, `Nat.gcd 4 3 = 1` and
`¬ 3 ∣ 5`, yet `(2, 4)` is a positive integer solution to `3 * x * y = 4 * (x + y)`. -/
theorem isSolution_four_three :
    Nat.gcd 4 3 = 1 ∧ ¬ (3 : ℕ) ∣ 4 + 1 ∧ IsSolution 4 3 2 4 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [isSolution_iff]
  omega

end Papers.arxiv_1203_0018

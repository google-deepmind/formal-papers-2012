module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantine Zelator, "The Diophantine
   Equation arctan(1/x)+arctan(m/y)= arctan(1/k)", arXiv:1203.6380 (v1),
   https://arxiv.org/abs/1203.6380v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1203_6380.Preliminaries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diophantine Arctangent Equation: Main Theorem (Theorem 1)

Formalizes Section 4 of Konstantine Zelator,
*The Diophantine Equation $\arctan(1/x)+\arctan(\ell/y)=\arctan(1/k)$* (`arXiv:1203.6380v1`):
the complete parametric classification and exact count of positive integer solutions to
Equation (1) in terms of the positive divisors of $k^2 + 1$ (Theorem 1(a)), together with the
two-solution specialization when $k^2 + 1 = p$ is prime (Theorem 1(b)) and the four-solution
specialization when $k^2 + 1 = p_1 p_2$ is a product of two distinct primes (Theorem 1(c)).

## Main declarations

- `Papers.arxiv_1203_6380.divisorParam_isArctanSolution`: every positive divisor $d \mid k^2 + 1$
  yields a positive integer solution `divisorParam k ℓ d` to Equation (1).
- `Papers.arxiv_1203_6380.isArctanSolution_exists_divisor`: every positive integer solution
  `(x, y)` to Equation (1) equals `divisorParam k ℓ d` for some $d \in (k^2 + 1).\mathrm{divisors}$.
- `Papers.arxiv_1203_6380.solutionFinset`: the finite set of all positive integer solutions
  to Equation (1) for fixed parameters $(k, \ell)$.
- `Papers.arxiv_1203_6380.theorem1_part_a`,
  `Papers.arxiv_1203_6380.card_solutionFinset`: Theorem 1(a) parametric characterization and
  exact count $N = \#(k^2 + 1).\mathrm{divisors}$.
- `Papers.arxiv_1203_6380.theorem1_part_b`,
  `Papers.arxiv_1203_6380.card_solutionFinset_of_prime`: Theorem 1(b) when $k^2 + 1 = p$ is
  prime.
- `Papers.arxiv_1203_6380.theorem1_part_c`,
  `Papers.arxiv_1203_6380.card_solutionFinset_of_prime_mul_prime`: Theorem 1(c) when
  $k^2 + 1 = p_1 p_2$ with $p_1 \ne p_2$ prime.

## Source correspondence

- `main.tex`, Section 4, Theorem 1 (lines 157–187) and its proof
  (lines 189–331).

## Formalization Notes

None for Theorem 1(a)–(c); the minor typographical slip `\arctan(1/y_d)` for `\arctan(\ell/y_d)`
in Equation (3) on line 213 of the proof is noted in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_1203_6380

@[expose] public section

section Theorem1PartA

/-- Forward direction of Theorem 1(a): if `0 < k`, `0 < ℓ`, `Nat.Coprime ℓ (k ^ 2 + 1)`, and
`d ∣ k ^ 2 + 1`, then `divisorParam k ℓ d` satisfies Equation (1). -/
theorem divisorParam_isArctanSolution {k ℓ d : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hcop : Nat.Coprime ℓ (k ^ 2 + 1)) (hd : d ∣ k ^ 2 + 1) :
    IsArctanSolution k ℓ (divisorParam k ℓ d).1 (divisorParam k ℓ d).2 := by
  have hk2_ne : k ^ 2 + 1 ≠ 0 := Nat.succ_ne_zero (k ^ 2)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hk2_ne)
  have hq_pos : 0 < (k ^ 2 + 1) / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hd_pos
  have hx_pos : 0 < (divisorParam k ℓ d).1 := by
    simp only [divisorParam_fst]
    omega
  have hy_pos : 0 < (divisorParam k ℓ d).2 := by
    simp only [divisorParam_snd]
    omega
  have hcop_d : Nat.Coprime ℓ d := hcop.coprime_dvd_right hd
  have hcop_y : Nat.Coprime ℓ (divisorParam k ℓ d).2 := by
    simp only [divisorParam_snd]
    rw [Nat.mul_comm k ℓ]
    exact (Nat.coprime_mul_left_add_right ℓ d k).mpr hcop_d
  rw [isArctanSolution_iff]
  refine ⟨hx_pos, hy_pos, hcop_y, ?_⟩
  rw [arctan_eq_iff_diophantine hk hℓ hx_pos hy_pos]
  simp only [divisorParam_fst, divisorParam_snd]
  refine ⟨by nlinarith, ?_⟩
  rw [Nat.add_sub_cancel_left]
  apply Nat.eq_of_mul_eq_mul_left hd_pos
  have hmul : d * ((k ^ 2 + 1) / d) = k ^ 2 + 1 := Nat.mul_div_cancel' hd
  calc
    d * ((k * ℓ + d) * (ℓ * ((k ^ 2 + 1) / d)))
        = (k * ℓ + d) * ℓ * (d * ((k ^ 2 + 1) / d)) := by ring
    _ = (k * ℓ + d) * ℓ * (k ^ 2 + 1) := by rw [hmul]
    _ = ℓ * (d + d * k ^ 2 + k * ℓ * (k ^ 2 + 1)) := by ring
    _ = ℓ * (d + d * k ^ 2 + k * ℓ * (d * ((k ^ 2 + 1) / d))) := by rw [hmul]
    _ = d * (ℓ * (1 + k * (k + ℓ * ((k ^ 2 + 1) / d)))) := by ring

/-- Converse direction of Theorem 1(a): every positive integer solution `(x, y)` to Equation (1)
is of the form `divisorParam k ℓ d` for some divisor `d ∈ (k ^ 2 + 1).divisors`. -/
theorem isArctanSolution_exists_divisor {k ℓ x y : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hsol : IsArctanSolution k ℓ x y) :
    ∃ d ∈ (k ^ 2 + 1).divisors, (x, y) = divisorParam k ℓ d := by
  rw [isArctanSolution_iff] at hsol
  rcases hsol with ⟨hx, hy, hcop_y, heq⟩
  rw [arctan_eq_iff_diophantine hk hℓ hx hy] at heq
  rcases heq with ⟨hkx, hdioph⟩
  have hdvd_prod : y ∣ ℓ * (1 + k * x) := ⟨x - k, hdioph.symm⟩
  have hdvd_lin : y ∣ 1 + k * x := euclid_lemma hdvd_prod hcop_y.symm
  obtain ⟨v, hv⟩ := hdvd_lin
  have hv_pos : 0 < v := by
    by_contra hv0
    have hv_eq : v = 0 := by omega
    subst hv_eq
    simp at hv
  have hy_sub : y * (x - k) = y * (ℓ * v) := by
    calc
      y * (x - k) = ℓ * (1 + k * x) := hdioph
      _ = ℓ * (y * v) := by rw [hv]
      _ = y * (ℓ * v) := by ring
  have hxk : x - k = ℓ * v := Nat.eq_of_mul_eq_mul_left hy hy_sub
  have hx_eq : x = k + ℓ * v := by omega
  have hk2_eq : k ^ 2 + 1 + (k * ℓ) * v = y * v := by
    calc
      k ^ 2 + 1 + (k * ℓ) * v = 1 + k * (k + ℓ * v) := by ring
      _ = 1 + k * x := by rw [← hx_eq]
      _ = y * v := hv
  have hkl_lt_y : k * ℓ < y := by
    by_contra hle
    have hy_le : y ≤ k * ℓ := by omega
    have hmul_le : y * v ≤ (k * ℓ) * v := Nat.mul_le_mul_right v hy_le
    omega
  refine ⟨y - k * ℓ, ?_, ?_⟩
  · rw [Nat.mem_divisors]
    refine ⟨⟨v, ?_⟩, Nat.succ_ne_zero (k ^ 2)⟩
    have hsub_mul : (y - k * ℓ) * v = y * v - (k * ℓ) * v := Nat.mul_sub_right_distrib y (k * ℓ) v
    omega
  · have hd_pos : 0 < y - k * ℓ := by omega
    have hdv : (y - k * ℓ) * v = k ^ 2 + 1 := by
      have hsub_mul : (y - k * ℓ) * v = y * v - (k * ℓ) * v :=
        Nat.mul_sub_right_distrib y (k * ℓ) v
      omega
    have hdiv_eq : (k ^ 2 + 1) / (y - k * ℓ) = v := by
      rw [← hdv, Nat.mul_div_cancel_left v hd_pos]
    ext
    · simp only [divisorParam_fst, hdiv_eq, hx_eq]
    · simp only [divisorParam_snd]
      omega

/-- The finite set of all positive integer solutions `(x, y)` to Equation (1), constructed as
the image of `(k ^ 2 + 1).divisors` under `divisorParam k ℓ`. -/
def solutionFinset (k ℓ : ℕ) : Finset (ℕ × ℕ) :=
  (k ^ 2 + 1).divisors.image (divisorParam k ℓ)

/-- Theorem 1(a) membership characterization: `(x, y) ∈ solutionFinset k ℓ` if and only if
`IsArctanSolution k ℓ x y`. -/
theorem mem_solutionFinset {k ℓ x y : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hcop : Nat.Coprime ℓ (k ^ 2 + 1)) :
    (x, y) ∈ solutionFinset k ℓ ↔ IsArctanSolution k ℓ x y := by
  constructor
  · intro hmem
    rw [solutionFinset, Finset.mem_image] at hmem
    rcases hmem with ⟨d, hd_mem, hpair⟩
    have hd : d ∣ k ^ 2 + 1 := Nat.dvd_of_mem_divisors hd_mem
    have hsol := divisorParam_isArctanSolution hk hℓ hcop hd
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact hsol
  · intro hsol
    rcases isArctanSolution_exists_divisor hk hℓ hsol with ⟨d, hd_mem, hpair⟩
    rw [solutionFinset, Finset.mem_image]
    exact ⟨d, hd_mem, hpair.symm⟩

/-- Theorem 1(a) pointwise characterization: `(x, y)` is a positive integer solution to
Equation (1) if and only if `(x, y) = divisorParam k ℓ d` for some divisor `d ∣ k ^ 2 + 1`. -/
theorem theorem1_part_a {k ℓ x y : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hcop : Nat.Coprime ℓ (k ^ 2 + 1)) :
    IsArctanSolution k ℓ x y ↔ ∃ d, d ∣ k ^ 2 + 1 ∧ (x, y) = divisorParam k ℓ d := by
  rw [← mem_solutionFinset hk hℓ hcop, solutionFinset, Finset.mem_image]
  constructor
  · rintro ⟨d, hd_mem, hpair⟩
    exact ⟨d, Nat.dvd_of_mem_divisors hd_mem, hpair.symm⟩
  · rintro ⟨d, hd, hpair⟩
    exact ⟨d, Nat.mem_divisors.mpr ⟨hd, Nat.succ_ne_zero (k ^ 2)⟩, hpair.symm⟩

/-- Theorem 1(a) count: Equation (1) has exactly `N = (k ^ 2 + 1).divisors.card` distinct
positive integer solutions. -/
theorem card_solutionFinset (k ℓ : ℕ) :
    (solutionFinset k ℓ).card = (k ^ 2 + 1).divisors.card := by
  rw [solutionFinset, Finset.card_image_of_injective]
  intro d₁ d₂ h
  exact divisorParam_inj.mp h

end Theorem1PartA

section Theorem1PartsBC

/-- Theorem 1(b) explicit solution set: if `k ^ 2 + 1 = p` is prime, then the solutions to
Equation (1) are `(k + ℓ * (k ^ 2 + 1), k * ℓ + 1)` and `(k + ℓ, k * ℓ + k ^ 2 + 1)`. -/
theorem theorem1_part_b {k ℓ p : ℕ} (hp : Nat.Prime p) (hkp : k ^ 2 + 1 = p) :
    solutionFinset k ℓ =
      {(k + ℓ * (k ^ 2 + 1), k * ℓ + 1), (k + ℓ, k * ℓ + k ^ 2 + 1)} := by
  rw [solutionFinset, hkp, hp.divisors, Finset.image_insert, Finset.image_singleton]
  simp only [divisorParam_def, ← hkp, Nat.div_one, Nat.div_self (Nat.succ_pos (k ^ 2)), mul_one,
    add_assoc]

/-- Theorem 1(b) count: if `k ^ 2 + 1 = p` is prime, then Equation (1) has exactly `2`
distinct positive integer solutions. -/
theorem card_solutionFinset_of_prime {k ℓ p : ℕ} (hp : Nat.Prime p) (hkp : k ^ 2 + 1 = p) :
    (solutionFinset k ℓ).card = 2 := by
  rw [card_solutionFinset, hkp, hp.divisors, Finset.card_pair hp.one_lt.ne]

/-- Theorem 1(c) explicit solution set: if `k ^ 2 + 1 = p₁ * p₂` is a product of two distinct
primes `p₁` and `p₂`, then the solutions to Equation (1) are the four pairs
`(k + ℓ * (k ^ 2 + 1), k * ℓ + 1)`, `(k + ℓ, k * ℓ + k ^ 2 + 1)`,
`(k + ℓ * p₂, k * ℓ + p₁)`, and `(k + ℓ * p₁, k * ℓ + p₂)`. -/
theorem theorem1_part_c {k ℓ p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hne : p₁ ≠ p₂) (hkp : k ^ 2 + 1 = p₁ * p₂) :
    solutionFinset k ℓ =
      {(k + ℓ * (k ^ 2 + 1), k * ℓ + 1), (k + ℓ, k * ℓ + k ^ 2 + 1),
        (k + ℓ * p₂, k * ℓ + p₁), (k + ℓ * p₁, k * ℓ + p₂)} := by
  have hdiv : (p₁ * p₂).divisors = {1, p₁, p₂, p₁ * p₂} := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton, ne_eq,
      mul_eq_zero, hp₁.ne_zero, hp₂.ne_zero, or_self, not_false_eq_true, and_true]
    constructor
    · intro hdvd
      by_cases hp1_dvd : p₁ ∣ d
      · rcases hp1_dvd with ⟨q, rfl⟩
        have hq_dvd : q ∣ p₂ := (Nat.mul_dvd_mul_iff_left hp₁.pos).mp hdvd
        rcases hp₂.eq_one_or_self_of_dvd q hq_dvd with rfl | rfl
        · exact Or.inr (Or.inl (mul_one p₁))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · have hcop1 : Nat.Coprime p₁ d := hp₁.coprime_iff_not_dvd.mpr hp1_dvd
        have hd_dvd2 : d ∣ p₂ := euclid_lemma hdvd hcop1.symm
        rcases hp₂.eq_one_or_self_of_dvd d hd_dvd2 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (h1 | h2 | h3 | h4)
      · rw [h1]; exact one_dvd (p₁ * p₂)
      · rw [h2]; exact dvd_mul_right p₁ p₂
      · rw [h3]; exact dvd_mul_left p₂ p₁
      · rw [h4]
  rw [solutionFinset, hkp, hdiv]
  simp only [Finset.image_insert, Finset.image_singleton, divisorParam_def, ← hkp, Nat.div_one,
    Nat.div_self (Nat.succ_pos (k ^ 2)), mul_one, add_assoc]
  have hq1 : (p₁ * p₂) / p₁ = p₂ := Nat.mul_div_cancel_left p₂ hp₁.pos
  have hq2 : (p₁ * p₂) / p₂ = p₁ := Nat.mul_div_cancel p₁ hp₂.pos
  have h1 : (k ^ 2 + 1) / p₁ = p₂ := by rw [hkp, hq1]
  have h2 : (k ^ 2 + 1) / p₂ = p₁ := by rw [hkp, hq2]
  rw [h1, h2]
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Theorem 1(c) count: if `k ^ 2 + 1 = p₁ * p₂` is a product of two distinct primes `p₁` and
`p₂`, then Equation (1) has exactly `4` distinct positive integer solutions. -/
theorem card_solutionFinset_of_prime_mul_prime {k ℓ p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁)
    (hp₂ : Nat.Prime p₂) (hne : p₁ ≠ p₂) (hkp : k ^ 2 + 1 = p₁ * p₂) :
    (solutionFinset k ℓ).card = 4 := by
  have hcop_p : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  rw [card_solutionFinset, hkp, hcop_p.card_divisors_mul, hp₁.divisors, hp₂.divisors,
    Finset.card_pair hp₁.one_lt.ne, Finset.card_pair hp₂.one_lt.ne]

end Theorem1PartsBC

section NonVacuityChecks

/-- Intended-domain check on Theorem 1(b): for `k = 2, ℓ = 1` (`k ^ 2 + 1 = 5` prime),
`(3, 7)` and `(7, 3)` are the exact two solutions to Equation (1). -/
theorem nonvacuity_prime_case :
    IsArctanSolution 2 1 3 7 ∧ IsArctanSolution 2 1 7 3 ∧
      solutionFinset 2 1 = {(7, 3), (3, 7)} ∧ (solutionFinset 2 1).card = 2 := by
  have hp : Nat.Prime 5 := by decide
  have hcop : Nat.Coprime 1 (2 ^ 2 + 1) := Nat.coprime_one_left 5
  have hset : solutionFinset 2 1 = {(7, 3), (3, 7)} := by
    simpa using theorem1_part_b (k := 2) (ℓ := 1) hp rfl
  refine ⟨?_, ?_, hset, card_solutionFinset_of_prime hp rfl⟩
  · exact (mem_solutionFinset (by decide) (by decide) hcop).mp (by simp [hset])
  · exact (mem_solutionFinset (by decide) (by decide) hcop).mp (by simp [hset])

/-- Intended-domain check on Theorem 1(c): for `k = 3, ℓ = 1` (`k ^ 2 + 1 = 10 = 2 * 5`),
Equation (1) has `4` distinct solutions `(13, 4), (4, 13), (8, 5), (5, 8)`. -/
theorem nonvacuity_semiprime_case :
    solutionFinset 3 1 = {(13, 4), (4, 13), (8, 5), (5, 8)} ∧ (solutionFinset 3 1).card = 4 := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := by decide
  refine ⟨?_, card_solutionFinset_of_prime_mul_prime hp2 hp5 (by decide) rfl⟩
  simpa using theorem1_part_c (k := 3) (ℓ := 1) hp2 hp5 (by decide) rfl

end NonVacuityChecks

end

end Papers.arxiv_1203_6380

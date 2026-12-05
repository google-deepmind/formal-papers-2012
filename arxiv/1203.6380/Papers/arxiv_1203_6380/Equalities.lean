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

public import Papers.arxiv_1203_6380.MainTheorem

/-!
# Diophantine Arctangent Equation: Parametric and Numerical Equalities (Section 5)

Formalizes Section 5 ("A listing of nine equalities", lines 334–388) and the motivating Unal
identity of Section 1 (lines 60–68) of Konstantine Zelator,
*The Diophantine Equation $\arctan(1/x)+\arctan(\ell/y)=\arctan(1/k)$* (`arXiv:1203.6380v1`).

## Main declarations

- `Papers.arxiv_1203_6380.equality_1`, `Papers.arxiv_1203_6380.equality_2`: general parametric
  arctangent identities obtained from Theorem 1 at $d = 1$ and $d = k^2 + 1$.
- `Papers.arxiv_1203_6380.equality_3`: $\arctan(1/3) + \arctan(1/2) = \pi/4$ ($k = \ell = 1$).
- `Papers.arxiv_1203_6380.equality_4`, `Papers.arxiv_1203_6380.unal_solutions_k2_l1`:
  $\arctan(1/3) + \arctan(1/7) = \arctan(1/2)$ ($k = 2, \ell = 1$) and full solution set.
- `Papers.arxiv_1203_6380.equality_5`,
  `Papers.arxiv_1203_6380.equality_5_source_counterexample`: repaired identity
  $\arctan(1/13) + \arctan(1/4) = \arctan(1/3)$ for $k = 3, \ell = 1, d = 1$, together with
  disproof of the source misprint $\arctan(1/11) + \arctan(1/4) = \arctan(1/3)$.
- `Papers.arxiv_1203_6380.equality_6`: $\arctan(1/8) + \arctan(1/5) = \arctan(1/3)$
  ($k = 3, \ell = 1, d = 2$).
- `Papers.arxiv_1203_6380.equality_7`, `Papers.arxiv_1203_6380.equality_8`:
  $\arctan(1/38) + \arctan(2/9) = \arctan(1/4)$ and
  $\arctan(1/6) + \arctan(2/25) = \arctan(1/4)$ ($k = 4, \ell = 2$).
- `Papers.arxiv_1203_6380.equality_9`: $\arctan(1/43) + \arctan(1/7) = \arctan(1/6)$
  ($k = 6, \ell = 1$).

## Source correspondence

- `main.tex`, Section 1 (lines 60–68) and Section 5 (lines 334–388).

## Formalization Notes

In Section 5, Item 5 (`main.tex` line 365), the text prints `\arctan(1/11) + \arctan(1/4) =
\arctan(1/3)` for $\ell = 1, k = 3, d = 1$; evaluating $k + \ell(k^2 + 1) = 3 + 1 \cdot 10 = 13$
gives $\arctan(1/13) + \arctan(1/4) = \arctan(1/3)$ (`equality_5`), whereas
$\arctan(1/11) + \arctan(1/4) \ne \arctan(1/3)$ (`equality_5_source_counterexample`). See
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_1203_6380

@[expose] public section

section ParametricEqualities

/-- Section 5, Equality 1 (`d = 1` specialization of Theorem 1): for positive integers `k, ℓ`
with `Nat.Coprime ℓ (k ^ 2 + 1)`,
`arctan (1 / (k + ℓ * (k ^ 2 + 1))) + arctan (ℓ / (k * ℓ + 1)) = arctan (1 / k)`. -/
theorem equality_1 {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (hcop : Nat.Coprime ℓ (k ^ 2 + 1)) :
    Real.arctan (1 / ((k + ℓ * (k ^ 2 + 1) : ℕ) : ℝ)) +
      Real.arctan ((ℓ : ℝ) / ((k * ℓ + 1 : ℕ) : ℝ)) =
      Real.arctan (1 / (k : ℝ)) := by
  have hsol := divisorParam_isArctanSolution hk hℓ hcop (one_dvd (k ^ 2 + 1))
  rw [isArctanSolution_iff] at hsol
  simpa only [divisorParam_fst, divisorParam_snd, Nat.div_one] using hsol.2.2.2

/-- Section 5, Equality 2 (`d = k ^ 2 + 1` specialization of Theorem 1): for positive integers
`k, ℓ` with `Nat.Coprime ℓ (k ^ 2 + 1)`,
`arctan (1 / (k + ℓ)) + arctan (ℓ / (k * ℓ + k ^ 2 + 1)) = arctan (1 / k)`. -/
theorem equality_2 {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (hcop : Nat.Coprime ℓ (k ^ 2 + 1)) :
    Real.arctan (1 / ((k + ℓ : ℕ) : ℝ)) +
      Real.arctan ((ℓ : ℝ) / ((k * ℓ + k ^ 2 + 1 : ℕ) : ℝ)) =
      Real.arctan (1 / (k : ℝ)) := by
  have hsol := divisorParam_isArctanSolution hk hℓ hcop (dvd_refl (k ^ 2 + 1))
  rw [isArctanSolution_iff] at hsol
  simpa only [divisorParam_fst, divisorParam_snd, Nat.div_self (Nat.succ_pos (k ^ 2)),
    mul_one, add_assoc] using hsol.2.2.2

end ParametricEqualities

section NumericalEqualities

/-- Section 5, Equality 3 (`k = 1, ℓ = 1, d = 1`):
`arctan (1 / 3) + arctan (1 / 2) = π / 4`. -/
theorem equality_3 :
    Real.arctan (1 / 3) + Real.arctan (1 / 2) = Real.pi / 4 := by
  have h := equality_1 (k := 1) (ℓ := 1) (by decide) (by decide) (Nat.coprime_one_left 2)
  norm_num [arctan_one_eq] at h
  exact h

/-- Section 5, Equality 4 (`k = 2, ℓ = 1, d = 5`):
`arctan (1 / 3) + arctan (1 / 7) = arctan (1 / 2)`. -/
theorem equality_4 :
    Real.arctan (1 / 3) + Real.arctan (1 / 7) = Real.arctan (1 / 2) := by
  have h := equality_2 (k := 2) (ℓ := 1) (by decide) (by decide) (Nat.coprime_one_left 5)
  norm_num at h
  exact h

/-- Section 1 motivating classification (`k = 2, ℓ = 1`): `(3, 7)` and `(7, 3)` are the exact
solutions to Equation (1) for `k = 2, ℓ = 1`. -/
theorem unal_solutions_k2_l1 (x y : ℕ) :
    IsArctanSolution 2 1 x y ↔ (x = 7 ∧ y = 3) ∨ (x = 3 ∧ y = 7) := by
  have hp : Nat.Prime 5 := by decide
  have hcop : Nat.Coprime 1 (2 ^ 2 + 1) := Nat.coprime_one_left 5
  rw [← mem_solutionFinset (by decide) (by decide) hcop,
    theorem1_part_b (k := 2) (ℓ := 1) hp rfl]
  simp [Prod.ext_iff]

/-- Section 5, Equality 5 (repaired for `k = 3, ℓ = 1, d = 1`, where
`k + ℓ * (k ^ 2 + 1) = 3 + 1 * 10 = 13`):
`arctan (1 / 13) + arctan (1 / 4) = arctan (1 / 3)`. -/
theorem equality_5 :
    Real.arctan (1 / 13) + Real.arctan (1 / 4) = Real.arctan (1 / 3) := by
  have h := equality_1 (k := 3) (ℓ := 1) (by decide) (by decide) (Nat.coprime_one_left 10)
  norm_num at h
  exact h

/-- Counterexample disproving the misprinted Section 5, Item 5 formula
`arctan (1 / 11) + arctan (1 / 4) = arctan (1 / 3)` on the paper's actual domain `(k = 3, ℓ = 1)`
with `Nat.Coprime 1 (3 ^ 2 + 1)`. -/
theorem equality_5_source_counterexample :
    Real.arctan (1 / 11) + Real.arctan (1 / 4) ≠ Real.arctan (1 / 3) ∧
      ¬ IsArctanSolution 3 1 11 4 := by
  have hne : Real.arctan (1 / 11) + Real.arctan (1 / 4) ≠ Real.arctan (1 / 3) := by
    intro heq
    have h11 : (1 : ℝ) / 11 = 1 / ((11 : ℕ) : ℝ) := by norm_num
    have h4 : (1 : ℝ) / 4 = ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) := by norm_num
    have h3 : (1 : ℝ) / 3 = 1 / ((3 : ℕ) : ℝ) := by norm_num
    rw [h11, h4, h3, arctan_eq_iff_diophantine (by decide) (by decide) (by decide) (by decide)]
      at heq
    omega
  refine ⟨hne, fun hsol ↦ ?_⟩
  rw [isArctanSolution_iff] at hsol
  norm_num at hsol
  exact hne hsol

/-- Section 5, Equality 6 (`k = 3, ℓ = 1, d = 2`):
`arctan (1 / 8) + arctan (1 / 5) = arctan (1 / 3)`. -/
theorem equality_6 :
    Real.arctan (1 / 8) + Real.arctan (1 / 5) = Real.arctan (1 / 3) := by
  have hsol := divisorParam_isArctanSolution (k := 3) (ℓ := 1) (d := 2)
    (by decide) (by decide) (Nat.coprime_one_left 10) (by decide)
  rw [isArctanSolution_iff] at hsol
  have heq := hsol.2.2.2
  norm_num [divisorParam_fst, divisorParam_snd] at heq
  exact heq

/-- Section 5, Equality 7 (`k = 4, ℓ = 2, d = 1`):
`arctan (1 / 38) + arctan (2 / 9) = arctan (1 / 4)`. -/
theorem equality_7 :
    Real.arctan (1 / 38) + Real.arctan (2 / 9) = Real.arctan (1 / 4) := by
  have h := equality_1 (k := 4) (ℓ := 2) (by decide) (by decide) (by decide)
  norm_num at h
  exact h

/-- Section 5, Equality 8 (`k = 4, ℓ = 2, d = 17`):
`arctan (1 / 6) + arctan (2 / 25) = arctan (1 / 4)`. -/
theorem equality_8 :
    Real.arctan (1 / 6) + Real.arctan (2 / 25) = Real.arctan (1 / 4) := by
  have h := equality_2 (k := 4) (ℓ := 2) (by decide) (by decide) (by decide)
  norm_num at h
  exact h

/-- Section 5, Equality 9 (`k = 6, ℓ = 1, d = 1`):
`arctan (1 / 43) + arctan (1 / 7) = arctan (1 / 6)`. -/
theorem equality_9 :
    Real.arctan (1 / 43) + Real.arctan (1 / 7) = Real.arctan (1 / 6) := by
  have h := equality_1 (k := 6) (ℓ := 1) (by decide) (by decide) (Nat.coprime_one_left 37)
  norm_num at h
  exact h

end NumericalEqualities

end

end Papers.arxiv_1203_6380

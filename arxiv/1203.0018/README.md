# The Rational Number $n/p$ as a Sum of Two Unit Fractions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Konstantine Zelator, *The Rational Number $n/p$ as a sum of two unit fractions* (`arXiv:1203.0018v1`).

## Source & Attribution

- **Title**: *The Rational Number n/p as a sum of two unit fractions*
- **Author(s)**: Konstantine Zelator
- **Copyright**: Copyright © 2012 Konstantine Zelator (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1203.0018 (`arXiv:1203.0018v1`); arXiv math.GM (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled statements in `arXiv:1203.0018v1` (Section 1 introductory identities and particular solutions, Section 2 Lemma 1, and Section 3 proof of Theorem 1 parts (i)–(iii)) are formalized in Lean 4 inside `namespace Papers.arxiv_1203_0018` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical `Mathlib` types (`ℕ`, `ℚ`, `Nat.Prime`, `Nat.gcd`, `Set (ℕ × ℕ)`, and `Set.ncard`).

## Module Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction, eq. `(E1)` & unit fractions) | `Papers/arxiv_1203_0018/Basic.lean` | `IsSolution`, `solutionSet`, `isSolution_iff_field`, `isSolution_iff_rat`, `prime_gcd_eq_one_iff_not_dvd`, `intro_solution_two`, `intro_solution_three`, `unitFraction_split`, `unitFraction_split_rat` |
| Section 2 (Lemma 1: Euclid's lemma) | `Papers/arxiv_1203_0018/Basic.lean` | `euclid_lemma` |
| Section 3 (Proof of Theorem 1: verification, gcd reduction, Case 1, Case 2) | `Papers/arxiv_1203_0018/MainTheorem.lean` | `isSolution_diag_two`, `isSolution_div_left`, `isSolution_div_right`, `solutions_div_ne`, `solutions_two_pairwise_ne`, `gcd_reduction`, `prime_dvd_gcd_or_mul`, `case1_subcase_left`, `case1_classification`, `case2_classification`, `solution_classification` |
| Section 1 (Theorem 1, parts (i)–(iii)) | `Papers/arxiv_1203_0018/MainTheorem.lean` | `theorem_one_part_i`, `theorem_one_part_ii`, `theorem_one_part_iii`, `theorem_one`, `theorem_one_unitFraction` |
| Umbrella re-export | `Papers/arxiv_1203_0018.lean` | Re-exports `Basic` and `MainTheorem` |

## Proof Notes

- In Section 3, Case 1 (`main.tex:225-236`), the subbranch $u_2 = p$ under $p \mid u_1$ and $\gcd(u_1, u_2) = 1$ is immediately ruled out by $\gcd(p, p) = p \neq 1$; the diagonal solution $(p, p)$ with $n = 2$ arises solely in Case 2 ($p \mid d$).
- In Section 3, Case 2 (`main.tex:270-271`), the conclusion printed as $u_1 = u_2 = p$ corresponds to $t_1 = t_2 = p$ (with $u_1 = u_2 = 1$ and $d = p$).
- Every compiled theorem and lemma statement in `arXiv:1203.0018v1` holds as stated; see `## Formalization Notes`.

# Formalization of `arXiv:1203.6380v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Konstantine Zelator,
*The Diophantine Equation $\arctan(1/x)+\arctan(\ell/y)=\arctan(1/k)$* (`arXiv:1203.6380v1`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` (`arXiv:1203.6380v1`).

### 1. Section 5, Item 5 (`main.tex` line 365)

- **Source statement**: For $\ell = 1$ and $k = 3$, Item 5 of Section 5 writes
  $$\arctan\left(\frac{1}{11}\right) + \arctan\left(\frac{1}{4}\right) = \arctan\left(\frac{1}{3}\right).$$
- **Discrepancy & repair**: Evaluating the Theorem 1(a) formula $(x_d, y_d) = (k + \ell \cdot \frac{k^2 + 1}{d}, k\ell + d)$ at $k = 3, \ell = 1, d = 1$ gives $x_1 = 3 + 1 \cdot (3^2 + 1) = 13$ and $y_1 = 3 \cdot 1 + 1 = 4$, whereas
  $$\arctan\left(\frac{1}{11}\right) + \arctan\left(\frac{1}{4}\right) = \arctan\left(\frac{15}{43}\right) \ne \arctan\left(\frac{1}{3}\right).$$
  The amended identity $\arctan(1/13) + \arctan(1/4) = \arctan(1/3)$ is formalized as `Papers.arxiv_1203_6380.equality_5`, and the refutation of the printed $(11, 4)$ identity on the paper's domain $(k = 3, \ell = 1)$ is formalized as `Papers.arxiv_1203_6380.equality_5_source_counterexample`.

### 2. Minor Typographical Slips in `main.tex`

- **Section 2(b)(ii) (`main.tex` line 100)**: The left-hand side prints $0 < \theta < \frac{\pi}{r}$ where $\frac{\pi}{4}$ is intended (matching the right-hand side on line 103 and the usage on line 221). Formalized with $\pi / 4$ in `Papers.arxiv_1203_6380.arctan_lt_pi_div_four_iff`.
- **Section 3, Result 2(i) (`main.tex` line 144)**: The product expression prints $\prod_{i=1}^t (e_i+1) \ldots (e_1+1) \ldots (e_t+1)$, duplicating the expanded factors after the $\prod$ symbol. Formalized as $\prod_{p \mid n} (e_p + 1)$ in `Papers.arxiv_1203_6380.card_divisors_eq_prod_factorization`.
- **Section 4, Equation (3) (`main.tex` line 213)**: Inside the proof of Theorem 1(a), $\theta_2$ is written $\arctan(1/y_d)$ instead of $\arctan(\ell/y_d)$ (matching Equation (1) and Equation (4) on line 225).
- **Section 5 intro (`main.tex` line 337)**: Reads "produces two inequalities" where two equalities (Items 1 and 2) are intended.

## Source & Attribution

- **Title**: *The Diophantine Equation arctan(1/x)+arctan(m/y)= arctan(1/k)*
- **Author(s)**: Konstantine Zelator
- **Copyright**: Copyright © 2012 Konstantine Zelator (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1203.6380 (`arXiv:1203.6380v1`); arXiv math.GM (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, preliminaries, main theorems (Theorem 1(a)–(c)), and parametric/numerical arctangent equalities (Section 5, Equalities 1–9, with Section 5 Item 5 repaired as documented in `## Formalization Notes`) from the compiled LaTeX source (`main.tex`, `arXiv:1203.6380v1`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Module Structure

- `Papers/arxiv_1203_6380.lean`: root module re-exporting all formalization components.
- `Papers/arxiv_1203_6380/Preliminaries.lean`:
  - `IsArctanSolution`: positive integer solution predicate for Equation (1),
    $\arctan(1/x) + \arctan(\ell/y) = \arctan(1/k)$ with $\gcd(\ell, y) = 1$.
  - `divisorParam`: parametric pair $(k + \ell \cdot ((k^2 + 1) / d), k\ell + d)$ for $d \mid k^2 + 1$.
  - `isArctanSolution_symm`: symmetry $(x, y) \mapsto (y, x)$ when $\ell = 1$.
  - `tan_add_of_ne_half_pi`, `arctan_one_eq`, `arctan_lt_pi_div_four_iff`, `arctan_lt_pi_div_two_iff`: Section 2 trigonometric preliminaries.
  - `arctan_eq_iff_diophantine`: equivalence between the arctangent sum identity and the integer Diophantine equation $y(x - k) = \ell(1 + kx)$ ($k < x$).
  - `euclid_lemma`, `card_divisors_eq_prod_factorization`, `card_divisors_of_squarefree`: Section 3 number-theoretic preliminaries (Result 1 and Result 2(i)–(ii)).
- `Papers/arxiv_1203_6380/MainTheorem.lean`:
  - `divisorParam_isArctanSolution` & `isArctanSolution_exists_divisor`: bidirectional proof of Theorem 1(a).
  - `solutionFinset`, `mem_solutionFinset`, `theorem1_part_a`, `card_solutionFinset`: complete classification and exact divisor count $N = \#(k^2 + 1).\mathrm{divisors}$ (Theorem 1(a)).
  - `theorem1_part_b` & `card_solutionFinset_of_prime`: two-solution characterization when $k^2 + 1 = p$ is prime (Theorem 1(b)).
  - `theorem1_part_c` & `card_solutionFinset_of_prime_mul_prime`: four-solution characterization when $k^2 + 1 = p_1 p_2$ is a product of two distinct primes (Theorem 1(c)).
- `Papers/arxiv_1203_6380/Equalities.lean`:
  - `equality_1`, `equality_2`: general parametric identities for $d = 1$ and $d = k^2 + 1$.
  - `equality_3`–`equality_9`, `unal_solutions_k2_l1`, `equality_5_source_counterexample`: numerical equalities of Section 5 and the Section 1 classification for $(k, \ell) = (2, 1)$.

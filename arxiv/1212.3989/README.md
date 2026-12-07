# Generalizations of Poly-Bernoulli Numbers and Polynomials (`arXiv:1212.3989`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hassan Jolany, M. R. Darafsheh, and R. Eizadi Alikelaye,
*Generalizations of poly-Bernoulli numbers and polynomials*, `arXiv:1212.3989`.

## Formalization Notes

The notes below record the three printed statement discrepancies identified while formalizing Hassan
Jolany, M. R. Darafsheh, and R. Eizadi Alikelaye, *Generalizations of poly-Bernoulli numbers and
polynomials* (`arXiv:1212.3989`, `main.tex`), together with
compiling Lean counterexamples on positive real parameters and proofs of the amended statements.

### 1. Theorem 1, Equation `(12)` (`main.tex`, lines 227–233)

- **Printed statement**:
  $$B_j^{(k)}(a, b) = \sum_{i=1}^{j} (-1)^{j-i} (\ln a + \ln b)^i (\ln b)^{j-i} \binom{j}{i} B_j^{(k)}.$$
- **Note**: In the printed display of Theorem 1, the lower summation index is written as
  $i = 1$ (omitting the $i = 0$ term $(-1)^j (\ln b)^j B_0^{(k)}$) and the poly-Bernoulli factor
  inside the sum is printed as $B_j^{(k)}$ rather than $B_i^{(k)}$. Immediately below in the
  paper's own proof (`main.tex`, lines 284–288), the Cauchy product calculation derives the exact
  formula with summation starting at $i = 0$ and factor $B_i^{(k)}$.
- **Counterexample**: At $(k, j, a, b) = (1, 1, e, e^2)$ (which satisfies $0 < a < b$ and
  $ab = e^3 \ne 1$), $B_1^{(1)}(e, e^2) = -1/2$, whereas the printed sum evaluates to
  $\binom{1}{1} (\ln e + \ln e^2)^1 B_1^{(1)} = 3 \cdot \frac{1}{2} = 3/2 \ne -1/2$.
- **Formalization**: Disproved as printed in `Papers.arxiv_1212_3989.erratum1_printed_eq12_false`;
  the amended formula starting at $i = 0$ with $B_i^{(k)}$ is proved in
  `Papers.arxiv_1212_3989.thm1_genPolyBernoulliNum_eq_sum`.

### 2. Theorem 3, Equation `(19)` (`main.tex`, lines 411–420)

- **Printed statement**:
  $$B_n^{(k)}(x; a, b, c) = \sum_{l=0}^n \sum_{j=0}^l (-1)^{l-j} \binom{n}{l} \binom{l}{j} (\ln c)^{n-l} (\ln b)^{l-j} (\ln a + \ln b)^j B_j^{(k)} x^{n-k}.$$
- **Note**: The final power of $x$ is printed as $x^{n-k}$ (using the poly-Bernoulli order
  $k$) instead of $x^{n-l}$ (using the outer summation index $l$), as required by substituting the
  corrected Equation `(12)` for $B_l^{(k)}(a, b)$ into Equation `(13)`.
- **Counterexample**: At $(k, n, x, a, b, c) = (1, 2, 2, e, e^2, e)$ (satisfying $0 < a < b$,
  $ab = e^3 \ne 1$, $c > 0$, and $1 = k \le n = 2$), $B_2^{(1)}(2, e, e^2, e) = 3/2$, whereas the
  printed double sum pulls out $2^{2-1} = 2$ from every term and evaluates to $-1 \ne 3/2$.
- **Formalization**: Disproved as printed in `Papers.arxiv_1212_3989.erratum2_printed_eq19_false`;
  the amended identity with $x^{n-l}$ is proved in
  `Papers.arxiv_1212_3989.thm3_genPolyBernoulliFun_eq_double_sum`.

### 3. Theorem 5 (`main.tex`, lines 468–475 and line 542)

- **Printed statement**:
  $$B_n^{(k_1)}(x + y, 1, b, b) = \frac{1}{2} \sum_{k=0}^n \binom{n}{k} \bigl[B_n^{(k_1)}(y, 1, b, b) + B_n^{(k_1)}(y + 1, 1, b, b)\bigr] E_{n-k}(x, 1, b, b).$$
- **Note**: Inside the sum over $0 \le k \le n$, the poly-Bernoulli degree index is printed
  as $n$ rather than the summation index $k$. In the paper's own proof (`main.tex`, lines 511–536),
  each intermediate step carries $B_k^{(k_1)}(y; 1, b, b)$ and $B_k^{(k_1)}(y + 1; 1, b, b)$ (after
  reindexing $j \mapsto n - k$), and Corollary 1 (`main.tex`, line 547) specializes that $k$-indexed
  sum to $B_k$.
- **Counterexample**: At $(k_1, n, x, y, b) = (1, 1, 0, 0, e)$ (satisfying $b > 0$),
  $B_1^{(1)}(0, 1, e, e) = B_1(0) = -1/2$, whereas $B_1^{(1)}(0, 1, e, e) + B_1^{(1)}(1, 1, e, e)
  = B_1(0) + B_1(1) = -1/2 + 1/2 = 0$, so the printed sum vanishes ($0 \ne -1/2$).
- **Formalization**: Disproved as printed in `Papers.arxiv_1212_3989.erratum3_printed_thm5_false`;
  the amended theorem with $B_k^{(k_1)}(y, 1, b, b) + B_k^{(k_1)}(y + 1, 1, b, b)$ is proved in
  `Papers.arxiv_1212_3989.thm5_genPolyBernoulliFun_add_eq_sum`.

### 4. Tacit Nondegeneracy Conditions Made Explicit

- In Definition 2 (`main.tex`, lines 203–213) and Theorem 1 Equations `(11)`, `(16)` / Theorem 3
  Equation `(18)`, the convergence bound $|t| < \frac{2\pi}{|\ln a + \ln b|}$ and denominator
  $\ln a + \ln b$ tacitly require $\ln a + \ln b \ne 0$, i.e., $ab \ne 1$ (since $a, b > 0$ and
  $a < b$ still allow $ab = 1$, e.g. $a = 1/2, b = 2$).
- In Theorem 4 Equation `(21)` (`main.tex`, lines 454–457), division by $(n + 1)\ln c$ tacitly
  requires $c \ne 1$. Both conditions are stated explicitly in the corresponding Lean signatures.

## Source & Attribution

- **Title**: *Generalizations of Poly-Bernoulli numbers and polynomials*
- **Author(s)**: Hassan Jolany, M. R. Darafsheh, R. Eizadi Alikelaye
- **Copyright**: Copyright © 2012 Hassan Jolany, M. R. Darafsheh, R. Eizadi Alikelaye (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1212.3989 (`arXiv:1212.3989v1`); International Journal of Mathematical Combinatorics (2010), Vol 2, 07-14
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, theorems, corollaries, and numbered
analytic and algebraic identities from Sections 1 and 2 of `arXiv:1212.3989` unconditionally in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero external axiom pillars:

1. **Integer-order poly-Bernoulli numbers and polynomials** ($B_n^{(k)}$ and $B_n^{(k)}(t)$ for
   $k \in \mathbb{Z}$, $n \in \mathbb{N}$): polynomial definitions, Stirling number formulas of
   Kaneko for $k \ge 0$ and $k < 0$, holomorphic generating kernel $F_k(z)$ on $|z| < 2\pi$,
   polylogarithm generating function $\frac{\mathrm{Li}_k(1 - e^{-x})}{1 - e^{-x}}$ (Equation `(*)`
   and Definition 1), and iterated integral representations for $k \ge 1$.
2. **Luo–Qi–Debnath generalized Euler polynomials** ($E_k(x, a, b, c)$): formal exponential
   generating series, difference equations at $a = 1$ and $b = c$, specialization to classical
   Euler polynomials, and convergent generating series for $|t| < \frac{\pi}{|\ln b - \ln a|}$.
3. **Three-parameter and two-parameter generalized poly-Bernoulli numbers and polynomials**
   ($B_n^{(k)}(a, b)$, $B_n^{(k)}(x, a, b)$, and $B_n^{(k)}(x, a, b, c)$): formal power-series and
   polynomial constructions, analytic polylogarithm generating series on
   $|t| < \frac{2\pi}{|\ln a + \ln b|}$ (Definition 2), and all recurrence, addition, binomial,
   derivative, integral, and generalized-Euler bridge identities of Theorems 1–5 and Corollary 1.

Three minor typographical discrepancies in the printed theorem displays of Section 2 (each
contradicted by the paper's own derivations or specializations) are documented with compiling
counterexamples on positive real parameters and repaired proofs in `## Formalization Notes`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| [PolyBernoulliPrelim.lean](Papers/arxiv_1212_3989/PolyBernoulliPrelim.lean) | Integer-order $B_n^{(k)}(t)$, Proposition 1, $E_k(x, a, b, c)$, $B_n^{(k)}(a, b)$, $B_n^{(k)}(x, a, b)$, $B_n^{(k)}(x, a, b, c)$ |
| [GeneratingKernel.lean](Papers/arxiv_1212_3989/GeneratingKernel.lean) | Holomorphic kernel $F_k(z)$ on $\|z\| < 2\pi$ and differential-difference recursion |
| [GeneratingSeries.lean](Papers/arxiv_1212_3989/GeneratingSeries.lean) | Polylogarithm series `(*)`, iterated integrals ($k \ge 1$), Definition 1 `(4)`, Definition 2 `(8)`–`(10)` |
| [MainTheorems.lean](Papers/arxiv_1212_3989/MainTheorems.lean) | Theorems 1–5, Equations `(11)`–`(21)`, Corollary 1, and Section 2 counterexamples |
| [../arxiv_1212_3989.lean](Papers/arxiv_1212_3989/) | Top-level module re-exporting the four submodules |

## Section-to-Declaration Correspondence

| Source Reference (`arXiv:1212.3989`) | Lean Declaration(s) (`Papers.arxiv_1212_3989`) |
|:--- |:--- |
| Sec. 1, Eqs. (1)–(2): classical Euler recurrences | `genEulerFun_one_exp_exp_add_one`, `genEulerFun_one_exp_exp_add_one_add` |
| Sec. 1, Eq. (3) & generating series of $E_k(x, a, b, c)$ | `genEulerSeries`, `genEulerPoly`, `genEulerFun`, `genEulerFun_one_same_add_one_add`, `hasSum_genEulerFun` |
| Sec. 1, Eq. `(*)`: $\frac{\mathrm{Li}_k(1 - e^{-x})}{1 - e^{-x}} = \sum_{n=0}^\infty B_n^{(k)} \frac{x^n}{n!}$ | `hasSum_polyBernoulli_eq_star`, `hasSum_re_polyBernoulli_eq_star` |
| Sec. 1, iterated integral for $k \ge 1$ | `polyBernoulliInnerIntegral`, `polyBernoulliIterIntegral`, `hasSum_polyBernoulliIterIntegral`, `polyBernoulliIterIntegral_eq_polylog` |
| Sec. 1, Definition 1, Eq. (4): $B_n^{(k)}(t)$ | `polyBernoulliPoly`, `polyBernoulliFun`, `def1_hasSum_polyBernoulliFun`, `def1_hasSum_polyBernoulliFun_complex` |
| Sec. 1, Proposition 1, Eqs. (5)–(7) (Kaneko) | `prop1_polyBernoulli_nonneg`, `prop1_polyBernoulli_neg`, `prop1_stirlingSecond_eq` |
| Sec. 1, Definition 2, Eqs. (8)–(10) | `genPolyBernoulliNum`, `genPolyBernoulliPoly2`, `genPolyBernoulliFun2`, `genPolyBernoulliPoly`, `genPolyBernoulliFun`, `def2_hasSum_genPolyBernoulliNum`, `def2_hasSum_genPolyBernoulliFun2`, `def2_hasSum_genPolyBernoulliFun` |
| Sec. 2, Theorem 1, Eq. (11) | `thm1_genPolyBernoulliNum_eq_polyBernoulliFun` |
| Sec. 2, Theorem 1, Eq. (12) (repaired) | `thm1_genPolyBernoulliNum_eq_sum`, `erratum1_printed_eq12_false` |
| Sec. 2, Theorem 1, Eq. (13) | `thm1_genPolyBernoulliFun_eq_sum` |
| Sec. 2, Theorem 1, Eq. (14) | `thm1_genPolyBernoulliFun_add_one` |
| Sec. 2, Theorem 1, Eq. (15) | `thm1_polyBernoulliFun_eq_genPolyBernoulliNum` |
| Sec. 2, Theorem 1, Eq. (16) | `thm1_genPolyBernoulliFun_eq_polyBernoulliFun` |
| Sec. 2, Theorem 2, Eq. (17) | `thm2_genPolyBernoulliFun_add`, `thm2_genPolyBernoulliFun_add_symm`, `thm2_hasSum_genPolyBernoulliFun_add`, `thm2_tsum_genPolyBernoulliFun_add` |
| Sec. 2, Theorem 3, Eq. (18) | `thm3_genPolyBernoulliFun_eq_sum` |
| Sec. 2, Theorem 3, Eq. (19) (repaired) | `thm3_genPolyBernoulliFun_eq_double_sum`, `erratum2_printed_eq19_false` |
| Sec. 2, Theorem 4, Eqs. (20)–(21) | `hasDerivAt_genPolyBernoulliFun`, `deriv_genPolyBernoulliFun`, `thm4_iteratedDeriv_genPolyBernoulliFun_descFactorial`, `thm4_iteratedDeriv_genPolyBernoulliFun`, `thm4_integral_genPolyBernoulliFun` |
| Sec. 2, Theorem 5 (repaired) | `thm5_genPolyBernoulliFun_add_eq_sum`, `erratum3_printed_thm5_false` |
| Sec. 2, Corollary 1 | `cor1_bernoulliFun_eq_sum` |

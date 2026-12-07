# A New Approach to Modified $q$-Bernstein Polynomials for Functions of Two Variables with Their Generating and Interpolation Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mehmet Acikgoz and Serkan Araci, *A new approach to modified $q$-Bernstein polynomials for functions of two variables with their generating and interpolation functions* (`arXiv:1205.4192v1`, May 18, 2012; published in *Turkish Journal of Analysis and Number Theory*, Vol. 1, No. 1, 2013, pp. 36–42).

## Formalization Notes

All citations below refer to the compiled source `main.tex` (`arXiv:1205.4192v1`).

1. **Section 2, Theorem 8 (lines 593–596 and 612–615) — Binomial product in the $y$-expansion**:
   In the expansion of $B_{k,j;n,m}(x, y; q)$ in powers of $[x]_q^l [y]_q^r$, the source prints the binomial coefficient product $\binom{m}{j}\binom{j}{r}$ in the inner sum over $r \in \{j, \dots, m\}$, which vanishes identically whenever $r > j$. Expanding $[1 - y]_q^{m - j} = (1 - q^{1 - y}[y]_q)^{m - j}$ via the binomial theorem and using $\binom{m}{j}\binom{m - j}{r - j} = \binom{m}{r}\binom{r}{j}$ yields $\binom{m}{r}\binom{r}{j}$ symmetrically to $\binom{n}{l}\binom{l}{k}$.
   - **Formalized statement**: `Papers.arxiv_1205_4192.modQBernstein2D_eq_sum_qBracket_pow` (`Recurrences.lean`).
   - **Counterexample witness**: `Papers.arxiv_1205_4192.modQBernstein2D_ne_typo_binomial_witness` (`Recurrences.lean`) exhibits the discrepancy on the standing domain at $n = m = 1$, $k = j = 0$, $q = 1/2 \in (0, 1)$, and $x = y = 1/2 \in [0, 1]$.

2. **Section 2, Eq. (94) (lines 792–794) — Exponent of $q$ in the iterated $q$-difference formula**:
   In the alternating Gaussian $q$-binomial expansion of $\Delta_q^n f(0)$, the factor inside the $k$-sum is printed as $q^{\binom{n}{2}}$ rather than $q^{\binom{k}{2}}$ (the correct factor $q^{\binom{j}{2}}$ is subsequently used on line 831).
   - **Formalized statement**: `Papers.arxiv_1205_4192.qDiffIter_zero_eq_sum` (`StirlingBernoulli.lean`).
   - **Counterexample witness**: `Papers.arxiv_1205_4192.qDiffIter_zero_ne_typo_sum_witness` (`StirlingBernoulli.lean`) verifies $\Delta_{1/2}^2 \mathrm{id}(0) = 1/2 \neq 1/4$ on $f = \mathrm{id} \in C([0, 1])$, $n = 2$, and $q = 1/2 \in (0, 1)$.

3. **Section 2, Theorem 11 (lines 804–818) — Index bounds and Gaussian $q$-binomial factors**:
   The normalized factorial-moment identity requires $l \le n$ and $l \le m$ (so that the denominators $\binom{n}{l}$ and $\binom{m}{l}$ are nonzero) and uses the Gaussian $q$-binomial coefficients $\binom{x}{k}_q \binom{y}{j}_q$ derived in Eqs. (98)–(99) rather than classical binomial coefficients $\binom{x}{k}\binom{y}{j}$.
   - **Formalized statements**: `Papers.arxiv_1205_4192.modQBernstein2D_moment_eq_sum_tildeQStirlingSecond` and `Papers.arxiv_1205_4192.modQBernstein2D_moment_eq_sum_tildeQStirlingSecond_unitInterval` (`StirlingBernoulli.lean`).
   - **Counterexample witness**: `Papers.arxiv_1205_4192.modQBernstein2D_moment_ne_classical_choose_witness` (`StirlingBernoulli.lean`) refutes the classical-binomial version on the standing domain at $q = 1/2 \in (0, 1)$, $x = y = 1/2 \in [0, 1]$, and $l = n = m = 1$.

4. **Section 3, Eq. (100) (lines 855–868) — Half-plane condition $\mathrm{Re}(s) > 0$ for Mellin integral convergence**:
   Convergence of $\int_0^\infty F_{k,j}(-t, q; x, y) t^{s - k - j - 1}\,dt$ near $t = 0$ requires $\mathrm{Re}(s) > 0$ (together with $[1 - x]_q + [1 - y]_q > 0$), whereas Definition 2 / Eq. (50) defines the analytic continuation of $S_q(s, k, j; x, y)$ to all $s \in \mathbb{C}$.
   - **Formalized statements**: `Papers.arxiv_1205_4192.hasMellin_modQGenFunC` and `Papers.arxiv_1205_4192.modQInterpFun_eq_mellin_integral` (`Interpolation.lean`).
   - **Counterexample witness**: `Papers.arxiv_1205_4192.not_integrableOn_mellin_modQGenFunC_zero_zero_of_re_nonpos` and `Papers.arxiv_1205_4192.not_integrableOn_mellin_modQGenFunC_witness` (`Interpolation.lean`) prove non-integrability whenever $\mathrm{Re}(s) \le 0$ and instantiate this on the standing domain at $s = -1/2$, $k = j = 0$, $q = x = y = 1/2$.

5. **Section 3, Boundary behavior as $(x, y) \to (1, 1)$ (lines 891–892) — Half-plane dependence**:
   As $(x, y) \to (1, 1)$ from $\{(x, y) \in \mathbb{R}^2 \mid x < 1 \wedge y < 1\}$, $\|S(s, k, j; x, y)\| \to +\infty$ holds when $\mathrm{Re}(s) > 0$, whereas $S(s, k, j; x, y) \to 0$ when $\mathrm{Re}(s) < 0$.
   - **Formalized statements**: `Papers.arxiv_1205_4192.tendsto_norm_classicalInterpFun_atTop` and `Papers.arxiv_1205_4192.tendsto_classicalInterpFun_zero_of_re_neg` (`Interpolation.lean`).

6. **Minor typographical conventions**:
   - In Section 1, Eq. (3) (line 163), the product of univariate Bernstein polynomials $B_{k,n}(x) B_{j,m}(y)$ is printed as $B_{k,n}(x, y) B_{j,m}(x, y)$ (`classicalBernstein2D_eq_mul_bernsteinPolynomial`).
   - In Section 2, Eq. (95) (line 799), the upper argument on the left-hand side of $\binom{x}{k}_q$ is printed as $n$ (`realQBinom`).
   - In Section 2, the $q$-Stirling generating function (line 826) writes $e^{[i]_q t}$ where the summation index is $j$ (`hasSum_tildeQStirlingSecond_div_factorial`).

## Source & Attribution

- **Title**: *A new approach to modified q-Bernstein polynomials for functions of two variables with their generating and interpolation functions*
- **Author(s)**: Mehmet Acikgoz, Serkan Araci
- **Copyright**: Copyright © 2012 Mehmet Acikgoz, Serkan Araci (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1205.4192 (`arXiv:1205.4192v1`); DOI: https://doi.org/10.12691/tjant-1-1-8; *Turkish Journal of Analysis and Number Theory*, 2013, Vol. 1, No. 1, 36–42
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, equations, and theorems in Sections 1–3 of `arXiv:1205.4192v1` (Definitions 1–2 and Theorems 1–11) are formalized inside `namespace Papers.arxiv_1205_4192` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where the source paper leaves domain or convergence hypotheses implicit (such as $\mathrm{Re}(s) > 0$ for convergence of the Mellin integral in Eq. (100), $l \le n, m$ in Theorem 11, or typographical index corrections in Theorem 8 and Eq. (94)), the theorems are stated with sharp hypotheses and accompanied by explicit counterexample witnesses documented in `## Formalization Notes`.

## Module Overview

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_1205_4192.lean`](Papers/arxiv_1205_4192/) | Sections 1–3 | Root module re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_1205_4192/Defs.lean) | Section 1 & Section 2 (Eqs. (1)–(5), (55)–(56), (59), (160), (900)–(901), Def. 1, Thm. 1) | Classical 2D Bernstein polynomials and operators on $C([0, 1]^2, \mathbb{R})$, $q$-brackets $[x]_q$ and $[x]_{-q}$, modified $q$-Bernstein polynomials $B_{k,j;n,m}(x, y; q)$ and operators $\mathbf{B}_{n,m}$, exponential generating functions, bivariate coefficient uniqueness, and $q \to 1$ limits |
| [`Recurrences.lean`](Papers/arxiv_1205_4192/Recurrences.lean) | Section 2 (Thms. 2, 3, 6, 7, 8, 9; Eqs. (151), (160)) | Four-term Pascal recurrence, reflection symmetry, operator evaluations on $1$ and $xy$, degree-elevation identity, adjacent-index ratio, power expansion in $[x]_q^l [y]_q^r$, and binomial inversion formula |
| [`ContourDerivative.lean`](Papers/arxiv_1205_4192/ContourDerivative.lean) | Section 2 (Thms. 4, 5; Eqs. (152)–(155)) | Complex double Cauchy circle-integral representation and mixed second partial derivative $\frac{\partial^2}{\partial x \partial y} B_{k,j;n,m}(x, y; q)$ |
| [`StirlingBernoulli.lean`](Papers/arxiv_1205_4192/StirlingBernoulli.lean) | Section 2 (Thms. 10, 11; Eqs. (80), (90)–(95), (98)–(99)) | Nörlund higher-order Bernoulli polynomials, Stirling numbers of the second kind, shift-difference and $q$-difference expansions, real Gaussian $q$-binomials, and Carlitz $q$-Stirling moment formulas |
| [`Interpolation.lean`](Papers/arxiv_1205_4192/Interpolation.lean) | Section 3 (Def. 2; Eqs. (50)–(52), (100)) | Two-variable modified $q$-interpolation function $S_q(s, k, j; x, y)$ and classical limit $S(s, k, j; x, y)$, Mellin transform derivation, values at nonpositive integers $s = -N$, boundary asymptotics as $(x, y) \to (1, 1)$, entire holomorphicity, and $m$-th $s$-derivatives |

# Formalization of `arXiv:1209.0628v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Serkan Araci, Mehmet Acikgoz, and Erdoğan Şen, *Some New Identities of Genocchi Numbers and
> Polynomials involving Bernoulli and Euler polynomials*, `arXiv:1209.0628v2` (published in
> *International Journal of Mathematics and Mathematical Sciences*, Volume 2014, Article ID 760613,
> 7 pages, DOI: `10.1155/2014/760613`).

## Formalization Notes

The notes below record algebraic, indexing, and sign discrepancies observed in the compiled source
`main.tex` of:

> Serkan Araci, Mehmet Acikgoz, and Erdoğan Şen, *Some New Identities of Genocchi Numbers and
> Polynomials involving Bernoulli and Euler polynomials*, `arXiv:1209.0628v2` (DOI:
> `10.1155/2014/760613`).

Every item below concerns a compiled mathematical statement or proof step in `arXiv:1209.0628v2`
that is false under the paper's standing assumptions ($n \ge 1$). For each item, the formalization
proves both a compiling counterexample on canonical carriers in
`Papers.arxiv_1209_0628.ErrataCounterexamples` (under standard Lean axioms) and the sharp
amended statement in the corresponding section module.

### Summary of Root Causes

Two recurring algebraic slips explain most discrepancies in Section 2:

1. **Boundary reflection at $x = 1$**: For Genocchi polynomials, the functional equation gives
   $G_r(1) = 2\delta_{1,r} - G_r$ (since $G_1(1) = 1 = 2 - 1$, whereas $G_r(1) = -G_r$ for all
   $r \neq 1$). Several coefficient derivations in Section 2 instead substitute $G_r(1) = 2 - G_r$
   for every summand $r$, altering the sum by $2$ at every index $r \neq 1$.
2. **Analogies with Bernoulli/Euler formulas ($G_0(x) = 0$ vs. $B_0(x) = E_0(x) = 1$)**: In
   Theorem 2.3 and Theorem 2.5 the degree of the auxiliary polynomial is at most $n - 1$, so the
   top basis coefficient vanishes; in Theorem 2.9, $G_0(x) = 0$ eliminates the $C_k x^{n-k}$ term
   that would appear in the Bernoulli/Euler analogue of Equation (34) and makes $p_n^{(n)}(x) = 0$.

---

### Section 2 Discrepancies

#### 1. Theorem 2.1 and Equations (23)–(24)

- **Source location**: `main.tex:300-311` (Theorem 2.1), `main.tex:327-334` (Equation (23)), and
  `main.tex:340-343` (Equation (24)).
- **Note**:
  1. In Equation (23) (`main.tex:329`), $\sum_{k=1}^n T_{k, n-k}$ is split as
     $\sum_{k=1}^{n-1} T_{k, n-k} + T_{k, 0}$ rather than $+ T_{n, 0}$, and in both Equation (23)
     and the statement of Theorem 2.1 (`main.tex:306-307`), the term $-2\frac{G_{k+1}}{k+1}$ is
     placed inside the outer sum $\sum_{k=1}^{n-1}$ instead of the single constant term
     $-2\frac{G_{n+1}}{n+1}$ outside the sum. At $n = 2$, $\int_0^1 p_2(x)\,\mathrm{d}x = 1/2$,
     whereas printed Equation (23) evaluates to $3/2$.
  2. In Equation (24) (`main.tex:341-343`) and Theorem 2.1 (`main.tex:308-309`),
     $G_{l-k+1}(1)$ is replaced by $2 - G_{l-k+1}$ instead of $2\delta_{1,l-k+1} - G_{l-k+1}$
     (multiplying the constant $2$ by the number of summands), the $x = 0$ term $G_{n-k+1}$ is
     written inside the sum (`main.tex:341` also omits the factor $G_{l-k+1}$ on $0^{n-l}$), and
     its sign is combined incorrectly. At $n = 2, k = 1$, $a_1 = 3$ whereas printed Equation (24)
     evaluates to $5$.
  3. Combining both discrepancies, at $n = 2, x = 0$ the left-hand side of Theorem 2.1 evaluates to
     $p_2(0) = -1$ whereas the printed right-hand side evaluates to $-3/4$.
- **Formalization**: `Papers.arxiv_1209_0628.theorem_2_1_bernoulli_expansion` (in
  `MomentsAndSums.lean`).
- **Counterexamples**:
  - `Papers.arxiv_1209_0628.counterexample_theorem_2_1`
  - `Papers.arxiv_1209_0628.counterexample_eq_23_a0`
  - `Papers.arxiv_1209_0628.counterexample_eq_24_a1`

#### 2. Corollary 2.2

- **Source location**: `main.tex:353-369`.
- **Note**: Corollary 2.2 substitutes Equation (18) ($G_{m+1}/(m+1) = E_m$) into the
  printed statement of Theorem 2.1, inheriting both discrepancies above. Moreover, keeping the
  lower summation bound $l = k - 1$ turns $(l - k + 1) E_{l - k}$ into $0 \cdot E_{-1}$ with
  undefined negative index $-1$ (whereas $G_0 = 0$ drops out of the sum). At $n = 2, x = 0$, the
  left-hand side equals $-1$, whereas for any rational value assigned to $E_{-1}$ the printed
  right-hand side equals $-3/4$.
- **Formalization**: `Papers.arxiv_1209_0628.corollary_2_2_euler_coeff` (in
  `MomentsAndSums.lean`, starting the inner sum at $l = k$).
- **Counterexample**: `Papers.arxiv_1209_0628.counterexample_corollary_2_2`.

#### 3. Theorem 2.3

- **Source location**: `main.tex:371-400`.
- **Note**: In the proof (`main.tex:394-397`), $G_{l-k}(1)$ is again replaced by
  $2 - G_{l-k}$ instead of $2\delta_{1,l-k} - G_{l-k}$, which turns $\sum_{l=k}^n G_{l-k}(1)$ into
  $2(n - k + 1) - \sum_{l=k}^n G_{l-k}$ rather than $2 - \sum_{l=k}^n G_{l-k}$ (for $k < n$),
  places $G_{n-k}$ inside the sum $\sum_{l=k}^{n-1}$ with the opposite sign (when $G_{n-k}$ from
  $x = 0$ actually cancels the $l = n$ term from $x = 1$), and keeps the $k = n$ summand
  $(n + 1)\binom{n}{n} E_n(x)$ whereas $b_n = 0$ since $\deg p_n \le n - 1$. At $n = 2, x = 0$, the
  left-hand side equals $-1$ while the printed right-hand side equals $-9/4$.
- **Formalization**: `Papers.arxiv_1209_0628.theorem_2_3_euler_expansion` (in
  `MomentsAndSums.lean`).
- **Counterexample**: `Papers.arxiv_1209_0628.counterexample_theorem_2_3`.

#### 4. Corollary 2.4

- **Source location**: `main.tex:405-418`.
- **Note**: Inherits the discrepancies of Theorem 2.3 and leaves $l = k$ in the inner sum
  (producing $(l - k) E_{l - k - 1} = 0 \cdot E_{-1}$; at $k = n$ the inner sum $\sum_{l=n}^{n-1}$
  is empty, although the summand expression writes $(n - k) E_{n - k - 1} = 0 \cdot E_{-1}$).
  At $n = 2, x = 0$, the left-hand side equals $-1$ while for every rational value assigned to
  $E_{-1}$ the printed right-hand side equals $-9/4$.
- **Formalization**: `Papers.arxiv_1209_0628.corollary_2_4_euler_coeff` (in
  `MomentsAndSums.lean`, starting the inner sum at $l = k + 1$).
- **Counterexample**: `Papers.arxiv_1209_0628.counterexample_corollary_2_4`.

#### 5. Theorem 2.5 and Equation (27)

- **Source location**: `main.tex:423-461` (Equation (27) at lines 449–456).
- **Note**:
  1. In both the theorem display (`main.tex:428`) and Equation (27) (`main.tex:454`), the index
     $G_{j-l+1}$ is transposed to $G_{l-j+1}$.
  2. Replacing $G_{j-l+1}(1)$ by $2 - G_{j-l+1}$ instead of $2\delta_{1,j-l+1} - G_{j-l+1}$
     introduces spurious factors of $2$ across all $j$.
  3. The $j = n$ boundary term from $p_n^{(l-1)}(0)$ equals $+\frac{2^{l-2}}{l!(n-l+1)!}G_{n-l+1}$,
     which cancels the $j = n$ summand $-\frac{2^{l-2}}{l!(n-l+1)!}G_{n-l+1}$ from $p_n^{(l-1)}(1)$
     (truncating the sum to $j = n - 1$). Instead, the printed display retains both the $j = n$
     inner summand (carrying $-G_{l-n+1}$ under the transposed index) and the separate
     $+\frac{2^{l-2}}{l!(n-l+1)!}G_{n-l+1}$ term outside the sum (so once `l - j + 1` is corrected
     to `j - l + 1`, the $j = n$ Genocchi terms cancel).
  (Minor notational notes in the proof: line 447 writes $k = 1, 2, \dots, n$ while line 449 uses
  $l$, and line 429 omits outer grouping parentheses around the $l$-summand.)
  At $n = 1, x = 0$, the left-hand side equals $1$, whereas the literal printed right-hand side
  evaluates to $5/2$ (and to $2$ even after correcting the transposed index).
- **Formalization**: `Papers.arxiv_1209_0628.theorem_2_5_genocchi_expansion` (in
  `FactorialSums.lean`).
- **Counterexamples**:
  - `Papers.arxiv_1209_0628.counterexample_theorem_2_5_literal`
  - `Papers.arxiv_1209_0628.counterexample_theorem_2_5_reindexed`

#### 6. Theorem 2.6 (Equation (28)) and Equations (30)–(31)

- **Source location**: `main.tex:463-511` (Theorem 2.6, Equation (28) at lines 466–475,
  Equation (30) at lines 487–495, Equation (31) at lines 499–506).
- **Note**:
  1. In Equation (30) (`main.tex:490-495`) and Theorem 2.6 (`main.tex:468-471`), the factor
     $\frac{1}{n!}$ is omitted from $T_{n,0}$ (giving $-2\frac{G_{n+1}}{n+1}$ instead of
     $-2\frac{G_{n+1}}{(n+1)!}$), and the factor $\frac{1}{l!(n-l)!}$ is omitted from the second
     term $2\frac{(-1)^{n-l+1} G_{n+1}}{(n+1)\binom{n}{l}}$ inside $\sum_{l=1}^{n-1}$. At $n = 3$,
     $\int_0^1 q_3(x)\,\mathrm{d}x = 1/6$ whereas printed Equation (30) gives $-1/4$.
  2. In Equation (31) (`main.tex:504-506`) and lines 472–474, $G_{l-k+1}(1)$ is replaced by
     $2 - G_{l-k+1}$ instead of $2\delta_{1,l-k+1} - G_{l-k+1}$.
  3. At $n = 2, x = 0$, the left-hand side equals $-1/2$ whereas the printed right-hand side of
     Theorem 2.6 equals $-7/6$.
- **Formalization**: `Papers.arxiv_1209_0628.theorem_2_6_bernoulli_expansion` (in
  `FactorialSums.lean`).
- **Counterexamples**:
  - `Papers.arxiv_1209_0628.counterexample_theorem_2_6`
  - `Papers.arxiv_1209_0628.counterexample_eq_30_a0`

#### 7. Corollary 2.7

- **Source location**: `main.tex:516-532`.
- **Note**: Inherits the discrepancies of Theorem 2.6 and leaves the inner sum starting at
  $l = k - 1$, where $\frac{2}{l-k+1} = 2/0$ divides by zero and $(l - k)! = (-1)!$ and
  $E_{l - k} = E_{-1}$ are evaluated at $-1$. Even after omitting the singular $l = k - 1$ summand
  (starting at $l = k$), at $n = 2, x = 0$ the left-hand side equals $-1/2$ while the printed
  right-hand side equals $-1$.
- **Formalization**: `Papers.arxiv_1209_0628.corollary_2_7_euler_coeff` (in
  `FactorialSums.lean`, starting the inner sum at $l = k$).
- **Counterexample**: `Papers.arxiv_1209_0628.counterexample_corollary_2_7_omitting_singular`.

#### 8. Corollary 2.8

- **Source location**: `main.tex:549-554`.
- **Note**: Refers to `"Theorem 2.4"` (`main.tex:552`) for Theorem 2.6 (Equation (28)), and
  inherits the printed right-hand side of Theorem 2.6. At $n = 2, x = 0$,
  $\frac{1}{2!} G_2(0) = -1/2$ whereas the referenced printed right-hand side evaluates to $-7/6$.
- **Formalization**: `Papers.arxiv_1209_0628.corollary_2_8_genocchi_double_arg` (in
  `FactorialSums.lean`).
- **Counterexample**: `Papers.arxiv_1209_0628.counterexample_corollary_2_8`.

#### 9. Theorem 2.9 and Equations (34) and (36)

- **Source location**: `main.tex:556-638` (Theorem 2.9, Equation (34) at lines 577–580,
  $p^{(n)}(x)$ at lines 590–597, coefficient derivation at lines 616–630, Equation (36) at lines
  633–634).
- **Note**:
  1. Equation (34) (`main.tex:577`) writes $C_k(x^{n-k} + G_{n-k}(x))$ in place of
     $C_k G_{n-k}(x)$ (retaining the $x^{n-k}$ term from the Bernoulli/Euler analogue where
     $B_0 = E_0 = 1$, whereas $G_0 = 0$). At $n = 2, k = 1, x = 1$, $p_2'(1) = 1$ whereas the
     printed formula gives $2$.
  2. Lines 590–597 state $p^{(n)}(x) = (p^{(n-1)}(x))' = C_{n-1}(x + G_1(x)) = C_{n-1} =
     (n - 1)! H_{n-1}$. Because $\deg p_n \le n - 1$, $p_n^{(n)}(x) = 0$; it is
     $p_n^{(n-1)}(x) = C_{n-1} G_1(x) = C_{n-1} = (n - 1)! H_{n-1}$ that equals $(n - 1)! H_{n-1}$
     (and line 627 accordingly evaluates $a_n$ from $p^{(n-1)}(1) + p^{(n-1)}(0) = 2 C_{n-1}$,
     written as $p^{(n)}(1) + p^{(n)}(0)$).
  3. Equation (36) (`main.tex:633-634`) omits the factor $\frac{1}{n}$ in the denominator,
     printing $\frac{\binom{n}{k}}{n - k + 1}(H_{n-1} - H_{n-k})$ instead of
     $\frac{\binom{n}{k}}{n(n - k + 1)}(H_{n-1} - H_{n-k})$. At $n = 2, k = 2$, $C_1 / 2! = 1/2$
     whereas the printed formula equals $1$.
  4. In lines 616–623 and the theorem statement (`main.tex:560-563`), the contribution
     $\frac{C_{k-1}}{2 k!}(G_{n-k+1}(1) + G_{n-k+1}(0))$ is retained for all $k$ (with the wrong
     Equation (36) expression), whereas $G_{n-k+1}(1) + G_{n-k+1}(0) = 0$ for all $1 \le k < n$
     (leaving only the $k = n$ term $\frac{H_{n-1}}{n} G_n(x)$); additionally, the inner sum
     replaces $G_{l-k+1}(1)$ by $2 - G_{l-k+1}$ instead of $2\delta_{1,l-k+1} - G_{l-k+1}$ and
     flips the outer sign from $+$ to $-$. At $n = 2, x = 0$, $p_2(0) = 0$ whereas the printed
     right-hand side evaluates to $-1$.
- **Adjusted formulations**:
  - `Papers.arxiv_1209_0628.iteratedDerivative_genocchiRecipPoly` (amended Equation (34))
  - `Papers.arxiv_1209_0628.harmonicCoeff_div_factorial` (amended Equation (36))
  - `Papers.arxiv_1209_0628.harmonicCoeff_top` ($C_{n-1} = (n - 1)! H_{n-1}$)
  - `Papers.arxiv_1209_0628.theorem_2_9_genocchi_expansion` (amended Theorem 2.9, in
    `HarmonicSums.lean`)
- **Counterexamples**:
  - `Papers.arxiv_1209_0628.counterexample_eq_34_derivative`
  - `Papers.arxiv_1209_0628.counterexample_p_nth_derivative`
  - `Papers.arxiv_1209_0628.counterexample_eq_36_harmonic_coeff`
  - `Papers.arxiv_1209_0628.counterexample_theorem_2_9`

#### 10. Corollary 2.10

- **Source location**: `main.tex:642-651`.
- **Note**: Substitutes Equation (18) into the printed statement of Theorem 2.9, inheriting
  its discrepancies. At $n = 2, x = 0$, the left-hand side equals $0$ while the printed right-hand
  side evaluates to $-1$.
- **Formalization**: `Papers.arxiv_1209_0628.corollary_2_10_euler_expansion` (in
  `HarmonicSums.lean`).
- **Counterexample**: `Papers.arxiv_1209_0628.counterexample_corollary_2_10`.

---

### Section 3 Discrepancies

#### 11. Constant Term of $G_4(x)$ and Cubic ($n = 3$) Matrix Display

- **Source location**: `main.tex:715` and `main.tex:741-752`.
- **Note**:
  1. Line 715 prints $G_4(x) = 4 x^3 - 6 x^2 - 1$, whereas $G_4(0) = G_4 = +1$ (already listed in
     Section 1 at line 97), so $G_4(x) = 4 x^3 - 6 x^2 + 1$.
  2. Line 747 prints the $(1, 4)$ entry (0-indexed `(0, 3)`) of the cubic ($n = 3$) transition matrix
     as $-1$ rather than $+1$, and lines 741–752 omit the coefficient column vector
     $(C_1, C_2, C_3, C_4)^{\mathsf{T}}$ from the matrix product display.
- **Adjusted formulations**:
  - `Papers.arxiv_1209_0628.genocchi_four`
  - `Papers.arxiv_1209_0628.genocchiMatrix_three`
  - `Papers.arxiv_1209_0628.cubic_matrix_representation` (in `MatrixFormulation.lean`)
- **Counterexamples**:
  - `Papers.arxiv_1209_0628.counterexample_sec3_genocchi_four`
  - `Papers.arxiv_1209_0628.counterexample_sec3_cubic_matrix`

## Source & Attribution

- **Title**: *Some New Identities of Genocchi Numbers and Polynomials involving Bernoulli and Euler polynomials*
- **Author(s)**: Serkan Araci, Mehmet Acikgoz, Erdoğan Şen
- **Copyright**: Copyright © 2012 Serkan Araci, Mehmet Acikgoz, Erdoğan Şen (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1209.0628 (`arXiv:1209.0628v2`); DOI: https://doi.org/10.1155/2014/760613; International Journal of Mathematics and Mathematical Sciences   Volume 2014, Article ID 760613, 7 pages
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_1209_0628/` reside inside `namespace Papers.arxiv_1209_0628`,
compile with zero `sorry`s, and depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

The formalization builds directly on canonical `Mathlib` and `PaperLib` objects:

- `genocchiNumber`, `Polynomial.genocchi`, `PowerSeries.genocchi`, and `PowerSeries.genocchiPoly`
  from `PaperLib.NumberTheory.BernoulliPolynomial.Genocchi`;
- `Polynomial.euler`, `Polynomial.uniformUmbralEval` from
  `PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial`;
- `PowerSeries.eulerPoly`, `eulerGenKernel`, and `hasSum_aeval_euler_mul_pow_div_factorial` from
  `PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating`;
- `bernoulli`, `Polynomial.bernoulli` from `Mathlib.NumberTheory.Bernoulli` and
  `Mathlib.NumberTheory.BernoulliPolynomials`;
- `harmonic` from `Mathlib.NumberTheory.Harmonic.Defs`;
- `Polynomial.degreeLE`, `Module.Basis`, `intervalIntegral`, and `Matrix` from `Mathlib`.

Several printed identities in Sections 2 and 3 of `arXiv:1209.0628v2` contain algebraic and sign
discrepancies (for example, substituting $G_r(1) = 2 - G_r$ in place of $G_r(1) = 2\delta_{1,r} - G_r$,
omitting normalizing factors, or a constant-term sign flip in $G_4(x)$). For each such result, the
corresponding module proves the sharp repaired mathematical identity while
`Papers.arxiv_1209_0628.ErrataCounterexamples` provides compiling counterexamples refuting the
literal printed formulas on the same canonical carriers (catalogued in `## Formalization Notes`).

Note on paper conventions:

- Following Equations (12)–(13) of `arXiv:1209.0628v2`, the paper writes $E_n := E_n(0)$ (the
  value of `Polynomial.euler n` at $0$), distinct from `eulerNumber n = 2^n * E_n(1/2)`.
- Throughout `arXiv:1209.0628v2`, $\mathbb{N}$ denotes $\{1, 2, \dots\}$ (e.g. $G_{2n+1} = 0$
  and $\int_0^1 G_n(x)\,\mathrm{d}x = -2 G_{n+1}/(n+1)$); the Lean theorems state the exact
  positivity hypotheses (`1 ≤ n`, `1 ≤ m`) explicitly where needed.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1209_0628.lean` | Public root export module |
| `Papers/arxiv_1209_0628/GenocchiBasic.lean` | Section 1 generating functions, Euler–Genocchi bridge, derivatives, integrals, addition and duplication formulas, boundary recurrences |
| `Papers/arxiv_1209_0628/Basis.lean` | Bernoulli, Euler, and Genocchi basis expansions on $\mathbb{Q}[X]$ and `Module.Basis` for `Polynomial.degreeLE ℚ n` |
| `Papers/arxiv_1209_0628/MomentsAndSums.lean` | Integral moments $I_{m,n}$, $J_{m,n}$, $T_{m,n}$ and amended Theorems 2.1, 2.3 and Corollaries 2.2, 2.4 |
| `Papers/arxiv_1209_0628/FactorialSums.lean` | Factorial-weighted family $q_n(X) = \frac{1}{n!}G_n(2X)$ and amended Theorems 2.5, 2.6 and Corollaries 2.7, 2.8 |
| `Papers/arxiv_1209_0628/HarmonicSums.lean` | Reciprocal-weighted family $p_n(X)$, harmonic coefficients $C_k$, and amended Theorem 2.9 and Corollary 2.10 |
| `Papers/arxiv_1209_0628/MatrixFormulation.lean` | Section 3 upper-triangular change-of-basis matrix `genocchiMatrix n`, determinant $(n+1)!$, explicit $G_3$, repaired $G_4$, and $n = 2, 3$ matrix representations |
| `Papers/arxiv_1209_0628/ErrataCounterexamples.lean` | Compiling counterexamples refuting each discrepant printed formula in Sections 2 and 3 |

## Source Correspondence

### Section 1 (Introduction)

| Paper reference (`main.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Eqs. (1), (2), (17) | `hasSum_genocchiNumber_complex`, `hasSum_aeval_genocchi_complex` | Complex EGFs on $\|t\| < \pi$ |
| $G_1,\dots,G_8$ and $G_{2n+1}=0$ | `genocchiNumber_seven`, `genocchiNumber_eight`, `genocchiNumber_two_mul_add_one_eq_zero` | Builds on `genocchiNumber_one`..`six` |
| Eq. (3) | `derivative_genocchi`, `derivative_genocchi_add_one`, `natDegree_genocchi_add_one`, `degree_genocchi_add_one` | Derivative and degree |
| Eq. (4) | `integral_aeval_genocchi` | Definite integral on $[b, a]$ |
| Eq. (5) | `Polynomial.eval_genocchi` (imported), `coeff_genocchi` | Explicit coefficients |
| Eq. (6) | `integral_aeval_genocchi_unit`, `uniformUmbralEval_genocchi` | Unit-interval integral ($n \ge 1$) |
| Eqs. (7)–(8) | `two_mul_X_pow_eq_genocchi_add` | Difference identity |
| Basis of $\mathcal{P}_n$ (L148–162) | `genocchiCoordEquiv`, `genocchiBasis`, `genocchiBasis_apply` | `Module.Basis` of `Polynomial.degreeLE ℚ n` |
| Eq. (9) | `bernoulliMoment`, `eulerMoment` | Monomial moments $I_{m,n}, J_{m,n}$ |
| Eq. (15) | `bernoulli_eval_one_sub_zero`, `euler_eval_one_add_zero` | Boundary recurrences |
| Eq. (18) | `genocchiNumber_div_succ_eq_eval_euler_zero`, `genocchi_add_one_eq_mul_euler` | Euler–Genocchi bridge |
| Eqs. (32)–(33) | `aeval_genocchi_add`, `genocchi_comp_X_add_C`, `genocchi_comp_two_mul_X` | Addition and duplication |

### Section 2 (Genocchi Numbers and Polynomials)

| Paper reference (`main.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Eq. (19) and recurrences | `genocchiMoment`, `genocchiMoment_succ`, `genocchiMoment_two_step` | Moment $T_{m,n}$ ($m \ge 1$) |
| Eq. (20) | `uniformUmbralEval_genocchi_mul_X_pow`, `genocchiMoment_eq_sum` | Closed form for $T_{m,n}$ |
| Eq. (21) | `genocchiPowerPoly`, `iteratedDerivative_genocchiPowerPoly` | First family and derivatives |
| Theorem 2.1, Eqs. (22), (23), (24) | `bernoulli_basis_expansion`, `theorem_2_1_bernoulli_expansion`, `counterexample_theorem_2_1`, `counterexample_eq_23_a0`, `counterexample_eq_24_a1` | Repaired; printed statement refuted (see `## Formalization Notes`) |
| Corollary 2.2 | `corollary_2_2_euler_coeff`, `counterexample_corollary_2_2` | Repaired (see `## Formalization Notes`) |
| Theorem 2.3 | `euler_basis_expansion`, `theorem_2_3_euler_expansion`, `counterexample_theorem_2_3` | Repaired (see `## Formalization Notes`) |
| Corollary 2.4 | `corollary_2_4_euler_coeff`, `counterexample_corollary_2_4` | Repaired (see `## Formalization Notes`) |
| Theorem 2.5, Eqs. (25), (26), (27) | `genocchiFactorialPoly`, `iteratedDerivative_genocchiFactorialPoly`, `genocchi_basis_expansion`, `theorem_2_5_genocchi_expansion`, `counterexample_theorem_2_5_literal`, `counterexample_theorem_2_5_reindexed` | Repaired (see `## Formalization Notes`) |
| Theorem 2.6, Eqs. (28), (29)–(31) | `theorem_2_6_bernoulli_expansion`, `counterexample_theorem_2_6`, `counterexample_eq_30_a0` | Repaired (see `## Formalization Notes`) |
| Corollary 2.7 | `corollary_2_7_euler_coeff`, `counterexample_corollary_2_7_omitting_singular` | Repaired (see `## Formalization Notes`) |
| Corollary 2.8 | `genocchiFactorialPoly_eq_double_arg`, `corollary_2_8_genocchi_double_arg`, `counterexample_corollary_2_8` | Repaired (see `## Formalization Notes`) |
| Theorem 2.9, Eqs. (34)–(36) | `genocchiRecipPoly`, `harmonicCoeff`, `harmonicCoeff_eq_harmonic_sub`, `harmonicCoeff_top`, `harmonicCoeff_div_factorial`, `iteratedDerivative_genocchiRecipPoly`, `theorem_2_9_genocchi_expansion`, `counterexample_eq_34_derivative`, `counterexample_p_nth_derivative`, `counterexample_eq_36_harmonic_coeff`, `counterexample_theorem_2_9` | Repaired (see `## Formalization Notes`) |
| Corollary 2.10 | `corollary_2_10_euler_expansion`, `counterexample_corollary_2_10` | Repaired (see `## Formalization Notes`) |

### Section 3 (Further Remarks)

| Paper reference (`main.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Eq. (37) and matrix factorization | `genocchiMatrix`, `genocchiMatrix_upperTriangular`, `genocchiMatrix_diag`, `det_genocchiMatrix`, `det_genocchiMatrix_ne_zero`, `aeval_genocchi_eq_powerRow_mul_genocchiMatrix`, `poly_eq_powerRow_mul_genocchiMatrix_mulVec`, `degreeLE_eval_eq_powerRow_mul_genocchiMatrix_mulVec` | General $n$ |
| Low-degree $G_1$–$G_4$ | `Polynomial.genocchi_one`, `Polynomial.genocchi_two` (imported), `genocchi_three`, `genocchi_four`, `counterexample_sec3_genocchi_four` | $G_4$ constant term repaired (`+1`, see `## Formalization Notes`) |
| Quadratic case ($n = 2$) | `genocchiMatrix_two`, `quadratic_matrix_representation` | Exact match |
| Cubic case ($n = 3$) | `genocchiMatrix_three`, `cubic_matrix_representation`, `counterexample_sec3_cubic_matrix` | Repaired $(1,4)$ entry and column vector (see `## Formalization Notes`) |

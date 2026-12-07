# On the Dirichlet's type of Eulerian polynomials (`arXiv:1207.1834v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Serkan Araci, Mehmet Acikgoz, and Deyao Gao, *On the Dirichlet's type of Eulerian polynomials* (`arXiv:1207.1834v1`), covering all mathematical definitions, generating functions, $p$-adic fermionic $q$-integral shift and distribution identities, Witt formulas, weight-zero $q$-Euler and $q$-Genocchi expansions, Mellin transforms, and Eulerian $L$-function interpolations from Sections 1–3 of `main.tex`.

Every theorem and definition in this formalization lives inside `namespace Papers.arxiv_1207_1834` and is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms. Where the source preprint contains typographical or regime discrepancies (such as $q^{d - l + 1}$ in place of $q^{d - 1 - l}$, the formal EGF sign $e^{t(1-x)}$ in place of $e^{t(x-1)}$, the $q^{-m}/q^{m-1}$ denominator typo, and the cross-regime Corollary 2.4 statement), both the repaired mathematical statements and explicit compiling counterexamples on $\mathbb{Q}_3$ and $\mathbb{C}$ (alongside the $q^2$-scaled printed variants where well-defined) are formalized; see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On the Dirichlet's type of Eulerian polynomials*
- **Author(s)**: Serkan Araci, Mehmet Acikgoz, Deyao Gao
- **Copyright**: Copyright © 2012 Serkan Araci, Mehmet Acikgoz, Deyao Gao (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1207.1834 (`arXiv:1207.1834v1`); DOI: https://doi.org/10.1007/s40096-014-0131-8; Mathematical Sciences 2014, 8:131
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Eulerian.lean`](Papers/arxiv_1207_1834/Eulerian.lean) | Classical Frobenius–Eulerian polynomials $\mathcal{A}_n(x)$, umbral recurrence (Eq. (2)), formal EGF (Eq. (1)), and counterexample `printed_eq19_ne_frobeniusEulerianEGF`. |
| [`FermionicShift.lean`](Papers/arxiv_1207_1834/FermionicShift.lean) | Fermionic $p$-adic $q$-integral shift equations (Eqs. (5)–(11)), $p$-adic exponential evaluation, Witt's formula for $\mathcal{A}_n(-q)$ (Eq. (10)), $3$-adic witnesses, and `printed_eq9_counterexample_padic_three`. |
| [`EulerianGenFun.lean`](Papers/arxiv_1207_1834/EulerianGenFun.lean) | Polymorphic primitive quadratic character `quadCharModThree`, complex generating functions `eulerianGenFun` and `printedEulerianGenFun` (Definition 1 / Eq. (13)), exponential series (Theorem 2.2 / Eq. (15)), Taylor coefficients and derivatives (Theorem 2.3 / Eq. (16)), and `printed_eq12_counterexample`. |
| [`EulerianLFunction.lean`](Papers/arxiv_1207_1834/EulerianLFunction.lean) | Eulerian $L$-functions `eulerianL` and `printedEulerianL` (Definition 2 / Eq. (20)), absolute convergence, entireness, normalized Mellin transform representations, negative-integer interpolation ($0 < n \lor 1 < d$, Theorem 3.1), and modulo-$3$ evaluations. |
| [`DirichletPadic.lean`](Papers/arxiv_1207_1834/DirichletPadic.lean) | Odd-$d$ projective limits and distribution laws for $I_{-q}$ and $I_{-q^{-1}}$ (including $p \mid d$), continuous $p$-adic character lift `padicContinuousMap`, exponential $q$-integral formula (Eq. (12)), and `printed_eq10_counterexample_padic_three`. |
| [`DirichletEulerian.lean`](Papers/arxiv_1207_1834/DirichletEulerian.lean) | Algebraic evaluations `eulerianEval` and `printedEulerianEval`, $d = 1$ specialization to `frobeniusEulerian`, formal EGF identities over characteristic-zero fields, and bridges to complex derivatives and Eulerian $L$-values. |
| [`DirichletLimits.lean`](Papers/arxiv_1207_1834/DirichletLimits.lean) | Odd-$d$ distribution identity for `eulerianEval` (Theorem 2.5 / Eq. (17)), projective-limit and $\mathbb{Z}_p$ Witt formulas (Theorem 2.1 / Eq. (14)), separated $p$-adic and complex partial-sum limits (Corollary 2.4), universal $p$-adic divergence `not_summable_printed_cor25_padic`, and counterexamples for Theorem 2.1 (Eq. (14)), Theorem 2.5 (Eq. (17)), and Corollary 2.4. |
| [`WeightZeroQPoly.lean`](Papers/arxiv_1207_1834/WeightZeroQPoly.lean) | Weight-zero $q$-Euler and $q$-Genocchi polynomials `weightZeroQEuler` and `weightZeroQGenocchi` (Eqs. (18)–(19)), $q = 1$ specializations to `Polynomial.euler` and `Polynomial.genocchi`, Corollary 2.6 expansions, and joint $\mathbb{Q}_3$/$\mathbb{C}_3$ witnesses. |

## Key Formalized Results

- **Classical Frobenius–Eulerian background (Section 1)**:
  - `Papers.arxiv_1207_1834.frobeniusEulerian`, `sum_choose_frobeniusEulerian_sub_mul`, `eq_eval_frobeniusEulerian_of_recurrence`, `exp_sub_mul_frobeniusEulerianEGF`, `frobeniusEulerianEGF_eq_mul_inv`
- **Fermionic $p$-adic $q$-integral shift & Witt formulas (Sections 1–2)**:
  - `fermionicQIntegral_add_natCast_eq`, `fermionicQIntegral_add_odd`, `fermionicQIntegral_add_even`, `fermionicQIntegral_shift_one`, `fermionicQIntegral_inv_shift_one`, `fermionicQIntegral_inv_add_odd`
  - `fermionicQIntegral_inv_exp`, `fermionicQIntegral_inv_pow`
- **Odd-$d$ distribution & Dirichlet $p$-adic formulas (Section 2)**:
  - `fermionicQIntegral_distribution_odd`, `fermionicQIntegral_inv_distribution_odd`, `padicContinuousMap`, `tendsto_fermionicQSum_inv_dirichlet_exp_odd`, `fermionicQIntegral_inv_dirichlet_exp`
  - `eulerianEval_distribution_odd`, `tendsto_fermionicQSum_inv_dirichlet_pow_odd`, `fermionicQIntegral_inv_dirichlet_pow`
  - `weightZeroQEuler`, `weightZeroQGenocchi`, `tendsto_weightZeroQGenocchi_div`, `weightZeroQEuler_one_eq_euler`, `weightZeroQGenocchi_one_eq_genocchi`, `eulerianEval_eq_sum_weightZeroQEuler`, `eulerianEval_eq_sum_weightZeroQGenocchi`
- **Complex generating functions & Eulerian $L$-functions (Sections 2–3)**:
  - `eulerianGenFun`, `printedEulerianGenFun`, `hasSum_eulerianGenFun`, `hasSum_printedEulerianGenFun`, `hasSum_eulerianGenFun_taylor`, `eulerianCoeff_series_eq`, `mk_eulerianEval_div_factorial`, `iteratedDeriv_eulerianGenFun_zero_eq_eulerianEval`
  - `eulerianL`, `printedEulerianL`, `differentiable_eulerianL`, `mellin_eulerianGenFun_div_Gamma`, `eulerianL_neg_nat_eq_eulerianEval`, `printedEulerianL_neg_nat_eq_printedEulerianEval`
- **Cross-regime limits, divergence & concrete witnesses**:
  - `tendsto_dirichlet_eulerian_partialSum_padic`, `tendsto_eulerian_partialSum_complex`, `not_summable_printed_cor25_padic`
  - `dirichlet_eulerian_witness_padic_three`, `dirichlet_eulerian_witness_padicComplex_three`

## Formalization Notes

All citations below refer to compiled text in `main.tex` (`arXiv:1207.1834v1`, Serkan Araci, Mehmet Acikgoz, Deyao Gao, *On the Dirichlet's type of Eulerian polynomials*). Every statement discrepancy below is backed by a compiling counterexample proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Sign of the exponential argument in Eq. (1) (Section 1, `main.tex:119-123`)

- **Source statement**: `main.tex:121` writes the formal exponential generating function of classical Frobenius–Eulerian polynomials as $(1 - x) / (e^{t(1 - x)} - x)$.
- **Discrepancy**: With $e^{t(1 - x)}$ in the denominator, the coefficient of $t^1 / 1!$ equals $-1$ rather than $\mathcal{A}_1(x) = 1$, which conflicts with the recurrence Eq. (2) (`main.tex:129-136`) and Witt's formula Eq. (10) (`main.tex:444-445`). The matching denominator is $e^{t(x - 1)} - x$.
- **Repaired formalization & counterexample**:
  - `Papers.arxiv_1207_1834.exp_sub_mul_frobeniusEulerianEGF` and `Papers.arxiv_1207_1834.frobeniusEulerianEGF_eq_mul_inv` (`Eulerian.lean`) prove the repaired identity for $(e^{(x - 1)t} - x)$.
  - `Papers.arxiv_1207_1834.printed_eq19_ne_frobeniusEulerianEGF` (`Eulerian.lean`) verifies at $x = -4 \in \mathbb{Q}$ that $(e^{(1 - (-4))X} - (-4))\,\mathrm{EGF}(-4) \neq 5$ and the $X^1$-coefficient of $5\,(e^{5X} + 4)^{-1}$ is $-1 \neq 1 = \mathcal{A}_1(-4)$.

### 2. Exponent $q^{d - l + 1}$ in Eq. (11) (Section 2, `main.tex:457-471`)

- **Source statement**: For odd $d \in \mathbb{N}$, `main.tex:469-470` prints
  $$I_{-q^{-1}}(f_d) + q^d I_{-q^{-1}}(f) = [2]_q \sum_{l = 0}^{d - 1} (-1)^l q^{d - l + 1} f(l).$$
- **Discrepancy**: Substituting $q \mapsto q^{-1}$ into Eq. (6) (`main.tex:408-410`) and multiplying both sides by $q^d$ yields $q^d (1 + q^{-1}) q^{-l} = (1 + q) q^{d - 1 - l}$, so the exponent of $q$ is $d - 1 - l$ rather than $d - l + 1$ (differing by a factor of $q^2$).
- **Repaired formalization & counterexample**:
  - `Papers.arxiv_1207_1834.fermionicQIntegral_inv_add_odd` (`FermionicShift.lean`) proves the shift identity with exponent $q^{d - 1 - l}$.
  - `Papers.arxiv_1207_1834.printed_eq9_counterexample_padic_three` (`FermionicShift.lean`) shows on $\mathbb{Q}_3$ at $p = d = 3$, $q = 4$ ($\|4 - 1\|_3 = 1/3 < 1$), and $f \equiv 1$ that the left-hand side equals $65$ whereas the printed right-hand sum equals $1040 \neq 65$.

### 3. Propagation of $q^{d - l + 1}$ into Eq. (12), Definition 1 (Eq. (13)), Theorem 2.1 (Eq. (14)), Theorem 2.5 (Eq. (17)), and Definition 2 (Eq. (20)) (Sections 2–3)

- **Source statements**:
  - Eq. (12) (`main.tex:496-505`) and Definition 1 / Eq. (13) (`main.tex:520-524`) inherit the exponent $q^{d - l + 1}$ from Eq. (11).
  - Theorem 2.1 / Eq. (14) (`main.tex:534-537`) equates $I_{-q^{-1}}(\chi(x) x^n)$ with $\frac{(-1)^n}{(1 + q)^n} \mathcal{A}_{n,\chi}(-q)$, and Theorem 2.5 / Eq. (17) (`main.tex:637-646`) equates the same expression with the distribution sum over $0 \le a < d$.
  - Definition 2 / Eq. (20) in Section 3 (`main.tex:730-734`) gives the prefactor $q / (1 + q)^{s - 1}$, matching the $q^2$-scaled printed normalization rather than the Witt-consistent prefactor $q^{-1} / (1 + q)^{s - 1}$.
- **Discrepancy & scope note**:
  - Because Definition 1 (Eq. (13)) carries $q^{d - l + 1}$ instead of $q^{d - 1 - l}$, the printed polynomial evaluation $\mathcal{A}_{n,\chi}^{\mathrm{pr}}(-q)$ equals $q^2 \mathcal{A}_{n,\chi}(-q)$, breaking Theorem 2.1 (Eq. (14)) and Theorem 2.5 (Eq. (17)) whenever $q^2 \neq 1$.
  - Separately, `main.tex:473` assumes $\chi$ has conductor $d$ equal to an odd multiple of $p$: continuity of $x \mapsto \chi(x)$ on $\mathbb{Z}_p$ (for $\mathbb{Z}_p$-integrals Eq. (12), Theorem 2.1 / Eq. (14)) uses $d \mid p^r$, whereas the projective-limit formulas on $\varprojlim_m \mathbb{Z}/d p^m \mathbb{Z}$ (`main.tex:199-209`) hold for every odd $d \in \mathbb{N}$ without requiring $d \mid p^r$.
- **Repaired formalization & counterexamples**:
  - Both normalizations are formalized and linked via `printedEulerianGenFun_eq_sq_mul`, `printedEulerianEval_eq_sq_mul`, and `printedEulerianL_eq_sq_mul`. Projective limits (`tendsto_fermionicQSum_inv_dirichlet_exp_odd`, `tendsto_fermionicQSum_inv_dirichlet_pow_odd`, `eulerianEval_distribution_odd`) are proved for all odd $d$, and $\mathbb{Z}_p$ integrals (`fermionicQIntegral_inv_dirichlet_exp`, `fermionicQIntegral_inv_dirichlet_pow`) are proved for $d \mid p^r$.
  - `Papers.arxiv_1207_1834.printed_eq10_counterexample_padic_three` (`DirichletPadic.lean`) shows on $\mathbb{Q}_3$ ($p = d = 3$, primitive character `quadCharModThree ℚ_[3]`, $q = 4$, $t = 0$) that $I_{-4^{-1}}(\chi(x) \exp(0)) = -5 / 13$ while the printed RHS of Eq. (12) gives $-80 / 13 \neq -5 / 13$.
  - `Papers.arxiv_1207_1834.printed_eq14_counterexample_padic_three` (`DirichletLimits.lean`) shows for Theorem 2.1 (Eq. (14)) at $p = d = 3$, $q = 4$ that $I_{-4^{-1}}(\chi(x) x^0) = -5 / 13$ vs printed RHS $-80 / 13$ (at $n = 0$), and $I_{-4^{-1}}(\chi(x) x^1) = -75 / 169$ vs printed RHS $-1200 / 169$ (at $n = 1$).
  - `Papers.arxiv_1207_1834.printed_eq16_counterexample_padic_three` (`DirichletLimits.lean`) shows for Theorem 2.5 (Eq. (17)) at $p = d = 3$, $q = 4$, $n = 0$ that the printed LHS gives $-80 / 13$ while the RHS distribution sum evaluates to $-5 / 13$.

### 4. Spurious $q^{-m}$ numerator in Theorem 2.2 / Eq. (15) (Section 2, `main.tex:560-566`)

- **Source statement**: `main.tex:561-565` prints
  $$\mathcal{F}_q(t \mid \chi) = [2]_q \sum_{m = 0}^{\infty} \frac{(-1)^m \chi(m) q^{-m} e^{-m(1 + q)t}}{q^{m - 1}}.$$
- **Discrepancy**: In the derivation immediately preceding (`main.tex:552-553`), the summand is $q \cdot (-1)^m \chi(m) q^{-m} e^{-m(1 + q)t} = (-1)^m \chi(m) e^{-m(1 + q)t} / q^{m - 1}$; keeping $q^{-m}$ in the numerator alongside $q^{m - 1}$ in the denominator turns $q^{1 - m}$ into $q^{1 - 2m}$.
- **Repaired formalization & counterexample**:
  - `Papers.arxiv_1207_1834.hasSum_eulerianGenFun` and `Papers.arxiv_1207_1834.hasSum_printedEulerianGenFun` (`EulerianGenFun.lean`) prove the repaired exponential series expansions for $\|q\| > 1$ and $\|e^{-(1 + q)t}\| < \|q\|$.
  - `Papers.arxiv_1207_1834.printed_eq12_counterexample` (`EulerianGenFun.lean`) verifies at $d = 3$, `quadCharModThree ℂ`, $q = 2$, and $t = 0$ that $\mathcal{F}_2^{\mathrm{pr}}(0 \mid \chi) = -4$, whereas the printed RHS series evaluates to $-24 / 13 \neq -4$.

### 5. Regime mismatch and $2 q^2$ factor in Corollary 2.4 (Section 2, `main.tex:589-601`)

- **Source statement**: For $n \in \mathbb{N}$, Corollary 2.4 (`main.tex:596-600`) claims
  $$\lim_{m \to \infty} \sum_{x = 1}^{p^m - 1} \frac{(-1)^x \chi(x) x^n}{q^x} = 2 \sum_{m = 1}^{\infty} \frac{(-1)^m \chi(m) m^n}{q^{m - 2}}.$$
- **Discrepancy**: The proof attempts to combine Theorem 2.1 / Eq. (14) (which holds in the $p$-adic ball $\|q - 1\|_p < 1$) with Theorem 2.3 / Eq. (16) (which holds in the complex Archimedean exterior $\|q\| > 1$):
  1. **In the $p$-adic regime ($\|q - 1\|_p < 1$)**: the left-hand partial sums $\sum_{x = 1}^{p^m - 1} (-1)^x \chi(x) x^n / q^x$ converge to $\frac{2q}{1 + q} I_{-q^{-1}}(\chi(x) x^n)$, whereas the right-hand infinite series diverges for **every** prime $p$, **every** modulus $d > 0$, **every** $n \in \mathbb{N}$, and **every** shift $c \in \mathbb{Z}$ because terms along $m = 1 + d p k$ all have norm $1$.
  2. **In the complex Archimedean regime ($\|q\| > 1$)**: the partial sums converge to $\sum_{m = 1}^{\infty} (-1)^m \chi(m) m^n / q^m$ directly, differing from the printed right-hand side by a factor of $2 q^2$.
- **Repaired formalization & counterexamples**:
  - Separated regime limits are proved in `tendsto_dirichlet_eulerian_partialSum_padic`, `tendsto_dirichlet_eulerian_partialSum_padic_printed`, and `tendsto_eulerian_partialSum_complex` (`DirichletLimits.lean`).
  - `Papers.arxiv_1207_1834.not_summable_printed_cor25_padic` (`DirichletLimits.lean`) proves universal $p$-adic divergence of the right-hand infinite series for all primes $p$, all $d > 0$, all ultrametric $\mathbb{Q}_p$-normed fields $K$, all $\|q - 1\| < 1$, all $n \in \mathbb{N}$, and all $c \in \mathbb{Z}$.
  - `Papers.arxiv_1207_1834.printed_cor25_padic_counterexample` (`DirichletLimits.lean`) gives a concrete $3$-adic witness on $\mathbb{Q}_3$ ($p = d = 3$, $q = 4$, $n = 1$) where the partial sums converge to $-120 / 169 \neq 0$ while the infinite series diverges.
  - `Papers.arxiv_1207_1834.printed_cor25_complex_counterexample` (`DirichletLimits.lean`) gives a concrete complex witness ($p = d = 3$, $q = 2$, $n = 1$) where the partial sums converge to $-2 / 3$ while $2 \sum_{m = 1}^{\infty} (-1)^m \chi(m) m / 2^{m - 2} = -16 / 3 \neq -2 / 3$.

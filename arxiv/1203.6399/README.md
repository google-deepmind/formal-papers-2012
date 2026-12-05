# Explicit Formulas involving $q$-Euler Numbers and Polynomials (`arXiv:1203.6399v1`)

Lean 4 formalization of Serkan Araci, Mehmet Acikgoz, and Jong Jin Seo, *"Explicit Formulas involving $q$-Euler Numbers and Polynomials"*, `arXiv:1203.6399v1` (*Abstract and Applied Analysis*, Volume 2012, Article ID 298531, 11 pages, DOI: `10.1155/2012/298531`).

## Scope & Verification Summary

- **Axioms**: Every definition, identity, integral evaluation, theorem, and counterexample is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope**: Formalizes all mathematical results of Sections 1–3 of `arXiv:1203.6399v1` (`main.tex`) inside `namespace Papers.arxiv_1203_6399`, stated over canonical Frobenius–Euler polynomials, $q$-analogues, fermionic $p$-adic $q$-integrals, and bosonic $q$-Volkenborn integrals on $\mathbb{Z}_p$.
- **Formalization Notes & Repairs**: Three printed identities in `arXiv:1203.6399v1` (**Theorem 3**, **Theorem 5**, and **Corollary 1**) carry typographical summation-limit and index slips that render their literal printed statements false. Each literal printed formula is shown not to hold as stated via counterexample (`theorem3_printed_counterexample` over $\mathbb{Q}$, `theorem5_printed_counterexample` over $\mathbb{Q}_3$, and `corollary1_printed_counterexample` over $\mathbb{Q}_5$), and the exact corrected identities are proved (`theorem3_qEulerPoly_parity_identity`, `theorem5_fermionic_parity_bilinear_qEuler`, and `corollary1_qVolkenborn_parity_bilinear_qEuler_qBernoulli`). In addition, the bosonic $q$-Volkenborn results (Section 1, **Theorem 6**, and **Corollary 1**) assume Kim's exponential-convergence disc $\lVert 1 - q \rVert < p^{-1/(p-1)}$ (`Padic.expRadius p`) rather than the paper's global standing condition $|q - 1|_p < 1$ over $\mathbb{C}_p$. See `## Formalization Notes` for full details.

## Module & Section Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_1203_6399/Preliminaries.lean) | Section 1 (`PRELIMINARIES`) | `qEulerNumber`, `qEulerPoly`, `qEulerNumber_umbral`, `qEulerPoly_eval_eq_sum`, `fermionicQIntegral_add_pow_eq_qEulerPoly`, `fermionicQIntegral_pow_eq_qEulerNumber`, `qBernoulliZeroWeightNumber`, `qBernoulliZeroWeightPoly`, `qBernoulliZeroWeightPoly_eq_sum`, `tendsto_qVolkenbornSum_add_pow` |
| [`GeneratingFunction.lean`](Papers/arxiv_1203_6399/GeneratingFunction.lean) | Section 2 (Generating function & Theorem 1) | `qEulerEGF`, `qEulerEGF_functional_eq`, `qEulerEGF_diff_op_eq`, `qEulerEGF_double_diff_op_eq`, `hasSum_qEulerPoly_div_factorial`, `sum_max_choose_mul_qEulerPoly`, `theorem1_sum_choose_div`, `eq9_antideriv_identity`, `intervalIntegral_qEulerPoly` |
| [`ParityIdentities.lean`](Papers/arxiv_1203_6399/ParityIdentities.lean) | Section 2 (Theorems 2 & 3) | `theorem2_sum_even_odd_div`, `qEulerPoly_odd_parity_decomp`, `theorem3_qEulerPoly_parity_identity` (repaired), `theorem3_qEulerPoly_parity_identity_eval`, `theorem3_printed_counterexample` |
| [`PadicIdentities.lean`](Papers/arxiv_1203_6399/PadicIdentities.lean) | Section 3 ($p$-adic $q$-integrals, Theorems 4–6 & Corollary 1) | `fermionicQIntegral_qEulerPoly`, `fermionicQIntegral_pow_mul_sub_one_pow`, `theorem4_fermionic_bilinear_qEuler`, `theorem5_fermionic_parity_bilinear_qEuler` (repaired), `qVolkenbornIntegral_qEulerPoly`, `qVolkenbornIntegral_pow_mul_sub_one_pow`, `theorem6_qVolkenborn_bilinear_qEuler_qBernoulli`, `corollary1_qVolkenborn_parity_bilinear_qEuler_qBernoulli` (repaired), `theorem5_printed_counterexample`, `corollary1_printed_counterexample` |

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex` of `arXiv:1203.6399v1` (Serkan Araci, Mehmet Acikgoz, Jong Jin Seo, *"Explicit Formulas involving $q$-Euler Numbers and Polynomials"*).

### 1. Theorem 3 (`main.tex:495-512`, Eq. (2.15))

- **Location**: Section 2, Theorem 3 (`main.tex:495-512`, Eq. (2.15)).
- **Note**: In the derivation from Eq. (2.14) (`main.tex:472-490`), two typographical slips appear when passing to Theorem 3 (Eq. (2.15)):
  1. In the second sum on the left-hand side, the upper summation limit is printed as $\lfloor k/2 \rfloor$ rather than $\lfloor (k + 1)/2 \rfloor$ (which already appears earlier in Eq. (2.14) at `main.tex:474`), omitting the $j = (k + 1)/2$ term whenever $k$ is odd.
  2. In the third term, the polynomial index in the second summand is printed as $\widetilde{E}_{2k - 2j + 1}(x)$ (with $+1$ instead of $-1$ and omitting the subscript $q$) rather than $\widetilde{E}_{2k - 2j - 1, q}(x)$ (which arises from substituting $2j + 1$ for $j$ in $2k - j$, matching Eq. (2.12)).
- **Counterexample**: [`Papers.arxiv_1203_6399.theorem3_printed_counterexample`](Papers/arxiv_1203_6399/ParityIdentities.lean) evaluates the literal printed identity over $\mathbb{Q}$ at $k = 1, q = 2, x = 0$: the printed left-hand side equals $26/27 \neq 0$, whereas the right-hand side equals $0$.
- **Formalized statement**: [`Papers.arxiv_1203_6399.theorem3_qEulerPoly_parity_identity`](Papers/arxiv_1203_6399/ParityIdentities.lean) (and pointwise [`theorem3_qEulerPoly_parity_identity_eval`](Papers/arxiv_1203_6399/ParityIdentities.lean)), replacing the upper limit of the second sum with $\lfloor (k + 1)/2 \rfloor$ and the index in the third sum with $2k - 2j - 1$.

### 2. Theorem 5 (`main.tex:670-694`)

- **Location**: Section 3, Theorem 5 (`main.tex:670-694`, derived via $I_4$ in `main.tex:620-666`).
- **Note**: Theorem 5 integrates Theorem 3 (Eq. (2.15)) with respect to the fermionic $p$-adic $q$-integral on $\mathbb{Z}_p$ and inherits the two slips from Theorem 3 together with one additional dummy-index slip in the third term:
  1. Upper summation limit $\lfloor k/2 \rfloor$ instead of $\lfloor (k + 1)/2 \rfloor$ in the second sum.
  2. In the first inner sum of the third term (`main.tex:637, 660, 687`), the summation index is printed as `j=0` instead of `l=0`.
  3. In the second inner sum of the third term (`main.tex:644-645, 662-663, 689-690`), the upper limit and index are printed as $2k - 2j + 1$ and $2k - 2j - l + 1$ (omitting the subscript $q$) instead of $2k - 2j - 1$ and $2k - 2j - 1 - l$ (with subscript $q$).
- **Counterexample**: [`Papers.arxiv_1203_6399.theorem5_printed_counterexample`](Papers/arxiv_1203_6399/PadicIdentities.lean) evaluates the literal printed identity in $\mathbb{Q}_3$ at $p = 3, q = 4, k = 1$: the printed left-hand side equals $-192/25$, whereas the printed right-hand side equals $-4088/625$.
- **Formalized statement**: [`Papers.arxiv_1203_6399.theorem5_fermionic_parity_bilinear_qEuler`](Papers/arxiv_1203_6399/PadicIdentities.lean).

### 3. Corollary 1 (`main.tex:832-857`)

- **Location**: Section 3, Corollary 1 (`main.tex:832-857`, derived via $I_5$ and $I_6$ in `main.tex:749-828`).
- **Note**: Corollary 1 applies the bosonic $q$-Volkenborn integral on $\mathbb{Z}_p$ to Theorem 3 (Eq. (2.15)) and inherits the same three typographical slips as Theorem 5: upper limit $\lfloor k/2 \rfloor$ instead of $\lfloor (k + 1)/2 \rfloor$ in the second sum, dummy index `j=0` instead of `l=0` in the first inner sum of the third term, and upper limit $2k - 2j + 1$ with index $2k - 2j - l + 1$ (omitting the subscript $q$) instead of $2k - 2j - 1$ with index $2k - 2j - 1 - l$ (with subscript $q$) in the second inner sum of the third term. (The intermediate derivation of $I_5$ at `main.tex:749-762` also contains minor prose/factor slips—referring to the fermionic integral and printing an extra leading $[2]_q$—while correctly evaluating the bosonic $q$-Volkenborn integral.) See Note 4 below regarding the convergence-disc hypothesis $\lVert 1 - q \rVert < p^{-1/(p-1)}$.
- **Counterexample**: [`Papers.arxiv_1203_6399.corollary1_printed_counterexample`](Papers/arxiv_1203_6399/PadicIdentities.lean) evaluates the literal printed identity in $\mathbb{Q}_5$ at $p = 5, q = 6, k = 1$: clearing denominators by $300125 \cdot \log_p(6)$ yields $276150 + 149070 \log_p(6) = 0$, i.e. $\log_p(6) = -276150 / 149070$, which differs from the $4$-term $5$-adic logarithm partial sum $-1465/12$ by $7169125/59628$ of $5$-adic norm $1/125$, whereas the $5$-adic logarithm tail has norm at most $1/625$.
- **Formalized statement**: [`Papers.arxiv_1203_6399.corollary1_qVolkenborn_parity_bilinear_qEuler_qBernoulli`](Papers/arxiv_1203_6399/PadicIdentities.lean).

### 4. Bosonic $q$-Volkenborn Convergence Disc (Section 1, Theorem 6, and Corollary 1)

- **Location**: Section 1 (`main.tex:124`, Eq. (1.1) at `main.tex:196-205`, and `main.tex:252-274`), Section 3 Theorem 6 (`main.tex:733-747`), and Corollary 1 (`main.tex:832-857`).
- **Note**: Section 1 (`main.tex:124`) states the standing assumption $|q - 1|_p < 1$ over $\mathbb{C}_p$. While $|q - 1|_p < 1$ suffices for the fermionic $p$-adic $q$-integral (Eq. (1.2), Theorems 4–5), Kim's bosonic $q$-Volkenborn integral (Eq. (1.1)) requires the tighter exponential-convergence disc $\lVert 1 - q \rVert < p^{-1/(p-1)}$ (`Padic.expRadius p`) in general over $\mathbb{C}_p$: on the annulus $p^{-1/(p-1)} \le |1 - q|_p < 1$, $\mathbb{C}_p$ contains primitive $p$-power roots of unity where $[p^N]_q = 0$, causing the denominator of the Riemann sum in Eq. (1.1) to vanish. Over $\mathbb{Q}_p$ for odd primes $p$, the value group is $p^{\mathbb{Z}}$, so $|1 - q|_p < 1$ is equivalent to $|1 - q|_p \le p^{-1} < p^{-1/(p-1)}$ and both discs coincide.
- **Formalized statements**: [`Papers.arxiv_1203_6399.qBernoulliZeroWeightNumber_zero`](Papers/arxiv_1203_6399/Preliminaries.lean), [`Papers.arxiv_1203_6399.qBernoulliZeroWeightPoly_eq_sum`](Papers/arxiv_1203_6399/Preliminaries.lean), [`Papers.arxiv_1203_6399.tendsto_qVolkenbornSum_add_pow`](Papers/arxiv_1203_6399/Preliminaries.lean), [`Papers.arxiv_1203_6399.theorem6_qVolkenborn_bilinear_qEuler_qBernoulli`](Papers/arxiv_1203_6399/PadicIdentities.lean), and [`Papers.arxiv_1203_6399.corollary1_qVolkenborn_parity_bilinear_qEuler_qBernoulli`](Papers/arxiv_1203_6399/PadicIdentities.lean) use the sharp convergence condition `‖1 - q‖ < Padic.expRadius p`.

## Source & Attribution

- **Title**: *Explicit Formulas involving q-Euler Numbers and Polynomials*
- **Author(s)**: Serkan Araci, Mehmet Acikgoz, Jong Jin Seo
- **Copyright**: Copyright © 2012 Serkan Araci, Mehmet Acikgoz, Jong Jin Seo (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1203.6399 (`arXiv:1203.6399v1`); DOI: https://doi.org/10.1155/2012/298531; Abstract and Applied Analysis, Volume 2012 (2012), Article ID 298531, 11 pages
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

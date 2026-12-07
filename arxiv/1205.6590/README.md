# A Note on the Frobenius–Euler Numbers and Polynomials Associated with Bernstein Polynomials (`arXiv:1205.6590v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Serkan Araci and Mehmet Acikgoz, *"A note on the Frobenius-Euler numbers and polynomials associated with Bernstein polynomials"* (`arXiv:1205.6590v1`, *Advanced Studies in Contemporary Mathematics* Vol. 22, No. 3, July 2012), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies observed in the compiled TeX source of Serkan Araci and Mehmet Acikgoz, *"A note on the Frobenius-Euler numbers and polynomials associated with Bernstein polynomials"* (`arXiv:1205.6590v1`, `main.tex`, which uses `\numberwithin{equation}{section}`), together with formal $3$-adic counterexamples on $\mathbb{Q}_3$ and the repaired Lean 4 statements formalized in `Papers/arxiv_1205_6590/`.

---

### 1. Reflection Symmetry of Frobenius–Euler Polynomials (`main.tex`, Section 2, line 316)

- **Source statement (`arXiv:1205.6590v1`, Section 2, line 316)**:
  $$H_n(-u^{-1}, 1 - x) = (-1)^n H_n(-u^{-1}, x).$$
- **Note**:
  Under the substitution $x \mapsto 1 - x$, the exponential generating function satisfies
  $$\frac{1 - v}{e^t - v} e^{(1 - x)t} = \frac{1 - v^{-1}}{e^{-t} - v^{-1}} e^{x(-t)},$$
  which replaces the parameter $v = -u^{-1}$ by its reciprocal $v^{-1} = -u$ alongside $t \mapsto -t$. Leaving the parameter un-inverted fails whenever $u \notin \{\pm 1\}$ and $n \ge 1$.
- **Formal counterexample**:
  `Papers.arxiv_1205_6590.counterexample_reflection_symmetry_line_316` (`Papers/arxiv_1205_6590/FrobeniusEulerMoments.lean`) at $p = 3$, $u = 4 \in \mathbb{Q}_3$, $n = 1$, $x = 0$:
  $$H_1(-4^{-1}, 1 - 0) = \frac{1}{5} \ne \frac{4}{5} = (-1)^1 H_1(-4^{-1}, 0).$$
- **Formalized statement**:
  `Papers.arxiv_1205_6590.frobeniusEuler_inv_neg_one_sub` (and `Bernoulli.eval_frobeniusEulerPoly_one_sub`): for $u \notin \{0, -1\}$,
  $$H_n(-u^{-1}, 1 - x) = (-1)^n H_n(-u, x).$$

---

### 2. Reflected Moment Formula in Theorem 2 (`main.tex`, Section 2, Eqs. (2.5) and (2.6), lines 346–362)

- **Source statement (`arXiv:1205.6590v1`, Section 2, Eq. (2.5) line 347 and Theorem 2 / Eq. (2.6) line 355)**:
  $$\int_{\mathbb{Z}_p} u^\eta (1 - \eta)^n\, d\mu_{-1}(\eta) = \frac{2}{u + 1} H_n(-u^{-1}, 2).$$
- **Note**:
  Applying Theorem 1 / Eq. (2.2) at $x = -1$ gives $\frac{2}{u + 1} (-1)^n H_n(-u^{-1}, -1)$ (line 346). Writing $-1 = 1 - 2$ and applying the reflection identity from Item 1 gives $(-1)^n H_n(-u^{-1}, 1 - 2) = H_n(-u, 2)$, inverting the parameter from $-u^{-1}$ to $-u$.
- **Formal counterexample**:
  `Papers.arxiv_1205_6590.counterexample_theorem_two_eq_15` (`Papers/arxiv_1205_6590/FrobeniusEulerMoments.lean`) at $p = 3$, $u = 4 \in \mathbb{Q}_3$, $n = 1$:
  $$\int_{\mathbb{Z}_3} 4^\eta (1 - \eta)^1\, d\mu_{-1}(\eta) = \frac{18}{25} \ne \frac{12}{25} = \frac{2}{4 + 1} H_1(-4^{-1}, 2).$$
- **Formalized statement**:
  `Papers.arxiv_1205_6590.eq_thirteen_fermionicIntegral_padicQPow_one_sub_pow` and `Papers.arxiv_1205_6590.theorem_two_fermionicIntegral_padicQPow_one_sub_pow`:
  $$\int_{\mathbb{Z}_p} u^\eta (1 - \eta)^n\, d\mu_{-1}(\eta) = \frac{2}{u + 1} H_n(-u, 2).$$

---

### 3. Expanded Evaluation in Eq. (2.7) and Corollary 1 (`main.tex`, Section 2, lines 378–400)

- **Source statement (`arXiv:1205.6590v1`, Section 2, Eq. (2.7) line 378 and Corollary 1 line 393)**:
  For $n \in \mathbb{N}$ ($n \ge 1$),
  $$\int_{\mathbb{Z}_p} u^\eta (1 - \eta)^n\, d\mu_{-1}(\eta) = \frac{2}{u + 1} + \frac{2}{u^2 + u} + \frac{2}{u^3 + u} H_n(-u^{-1}).$$
- **Note**:
  There are two compounding discrepancies in the printed formula. First, for $n \ge 1$, the two-step identity at parameter $-u$ is $H_n(-u, 2) = 1 + u + u^2 H_n(-u)$ (`Papers.arxiv_1205_6590.frobeniusEuler_neg_two`). Multiplying by $\frac{2}{u + 1}$ in Item 2 produces $\frac{2}{u + 1}(1 + u + u^2 H_n(-u)) = 2 + \frac{2 u^2}{u + 1} H_n(-u)$ rather than $\frac{2}{u + 1}(1 + u^{-1} + u^{-2} H_n(-u^{-1}))$. Second, the last term in Eq. (2.7) and Corollary 1 also prints a denominator typo $u^3 + u$ instead of $u^3 + u^2$ when expanding $\frac{2}{u + 1} u^{-2} H_n(-u^{-1})$ (Corollary 1 fails for all $u \ne 1$ even with $u^3 + u$ corrected to $u^3 + u^2$).
- **Formal counterexample**:
  `Papers.arxiv_1205_6590.counterexample_eq_eight_corollary_one` (`Papers/arxiv_1205_6590/FrobeniusEulerMoments.lean`) at $p = 3$, $u = 4 \in \mathbb{Q}_3$, $n = 1$:
  $$\int_{\mathbb{Z}_3} 4^\eta (1 - \eta)^1\, d\mu_{-1}(\eta) = \frac{18}{25} \ne \frac{81}{170} = \frac{2}{4 + 1} + \frac{2}{4^2 + 4} + \frac{2}{4^3 + 4} H_1(-4^{-1}).$$
- **Formalized statement**:
  `Papers.arxiv_1205_6590.eq_eight_corollary_one_fermionicIntegral_padicQPow_one_sub_pow`: for $n \ge 1$,
  $$\int_{\mathbb{Z}_p} u^\eta (1 - \eta)^n\, d\mu_{-1}(\eta) = 2 + \frac{2 u^2}{u + 1} H_n(-u) = \frac{2}{u + 1}\bigl(1 + u + u^2 H_n(-u)\bigr).$$

---

### 4. Parameter Propagation, Degree Bounds, and Integrand Typo in Section 3 (`main.tex:460-752`)

- **Source statements (`arXiv:1205.6590v1`, Section 3)**:
  1. **Eq. (3.3) (`main.tex:460-476`), Theorem 3 (`main.tex:505-515`), Theorem 4 (`main.tex:553-575`), Corollary 2 (`main.tex:600-616`), Theorem 5 (`main.tex:675-703`), and Corollary 3 (`main.tex:731-752`)**: substitute Corollary 1 (Item 3) term-by-term into expansions in $(1 - \eta)^{n - l}$ and $(1 - \eta)^{\sum_i n_i - l}$, inheriting $1 + u^{-1} + u^{-2} H_m(-u^{-1})$ instead of $1 + u + u^2 H_m(-u)$ (and inverted $u^2$ scaling in Corollary 3).
  2. **Theorem 3 (`main.tex:505-515`) and Corollary 3 (`main.tex:731-752`)**: Theorem 3's formal display omits the condition $k < n$ stated in the preceding prose (`main.tex:459`; at $k = n$, the $l = k$ summand has index $n - l = 0$, outside Corollary 1's $n \ge 1$ hypothesis). In Corollary 3, the upper binomial argument $\sum_{d=1}^s (n_d - k)$ equals $(\sum_{i=1}^s n_i) - s k$ over $\mathbb{Z}$, and is written as `(∑ i, n i) - s * k` in Lean to avoid `Nat.sub` truncation when some $n_i < k$; with that representation, Eqs. (3.5)–(3.6) hold unconditionally and Corollaries 2–3 hold under just $2k < n_1 + n_2$ and $s k < \sum_i n_i$ (without requiring $k \le n_i$).
  3. **Theorem 5 display (`main.tex:693`)**: prints $u^\eta$ twice inside the integrand ($\int_{\mathbb{Z}_p} u^\eta \prod_{i=1}^s B_{k, n_i}(\eta) u^\eta\, d\mu_{-1}(\eta)$), whereas the surrounding derivation (`main.tex:647`, `main.tex:714`) uses a single factor $u^\eta$.
- **Formal counterexamples**:
  - `Papers.arxiv_1205_6590.counterexample_theorem_three` (`Papers/arxiv_1205_6590/BernsteinIntegrals.lean`) at $p = 3$, $u = 4 \in \mathbb{Q}_3$, $n = 1$, $k = 0$: $\sum_{l=0}^1 \binom{1}{l}(-1)^l H_l(-4^{-1}) = \frac{9}{5} \ne \frac{6}{5}$ (likewise the $k$-cancelled Corollary 2 discrepancy at $n_1 = 1$, $n_2 = 0$, $k = 0$).
  - `Papers.arxiv_1205_6590.counterexample_theorem_four_and_corollary_two` (`Papers/arxiv_1205_6590/BernsteinIntegrals.lean`) at $p = 3$, $u = 4 \in \mathbb{Q}_3$, $n_1 = 1$, $n_2 = 0$, $k = 0$: Theorem 4's integral equals $\frac{18}{25} \ne \frac{81}{170}$.
  - `Papers.arxiv_1205_6590.counterexample_theorem_five_and_corollary_three` (`Papers/arxiv_1205_6590/BernsteinIntegrals.lean`) at $p = 3$, $u = 4 \in \mathbb{Q}_3$, $s = 2$, $n = (1, 0)$, $k = 0$: the single-$u^\eta$ integral equals $\frac{18}{25}$, whereas the double-$u^\eta$ integrand equals $\frac{66}{289} \ne \frac{18}{25}$.
- **Amended statements**:
  `Papers.arxiv_1205_6590.eq_eleven_fermionicIntegral_padicQPow_bernstein`, `Papers.arxiv_1205_6590.theorem_three_frobeniusEuler_bernstein_identity`, `Papers.arxiv_1205_6590.theorem_four_fermionicIntegral_padicQPow_bernstein_mul`, `Papers.arxiv_1205_6590.corollary_two_frobeniusEuler_bernstein_mul`, `Papers.arxiv_1205_6590.theorem_five_fermionicIntegral_padicQPow_bernstein_prod`, `Papers.arxiv_1205_6590.corollary_three_frobeniusEuler_bernstein_prod`, and `Papers.arxiv_1205_6590.corollary_three_frobeniusEuler_bernstein_prod_rescaled`.

## Source & Attribution

- **Title**: *A note on the Frobenius-Euler numbers and polynomials associated with Bernstein polynomials*
- **Author(s)**: Serkan Araci, Mehmet Acikgoz
- **Copyright**: Copyright © 2012 Serkan Araci, Mehmet Acikgoz (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1205.6590 (`arXiv:1205.6590v1`); Advanced Studies in Contemporary Mathematics Vol 22. No 3 (July) 2012
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

All sections (Sections 1–3) of `arXiv:1205.6590v1` are formalized in full over an odd prime $p \ne 2$, any complete ultrametric normed field extension $K / \mathbb{Q}_p$ (including $\mathbb{Q}_p$ and $\mathbb{C}_p$), and any parameter $u \in K$ with $\lVert u - 1 \rVert < 1$, using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`bernsteinPolynomial`, `PadicInt.fermionicIntegral`, `PadicInt.padicQPow`, `Bernoulli.frobeniusEulerNumber`, `Bernoulli.frobeniusEulerPoly`, and `Bernoulli.frobeniusEulerPolyEGF`).

Where the source paper contains parameter-inversion omissions in reflection identities (`-u⁻¹` vs. `-u` starting at Section 2, `main.tex:316`) or omitted domain bounds (sharp $n \ge 1$ in Corollary 1 and $k < n$ in Theorem 3), both the amended theorems and explicit $\mathbb{Q}_3$ counterexamples ($p = 3$, $u = 4$) to the un-repaired source formulas are formalized and documented in `## Formalization Notes`.

## Module Map

| Source Item (`arXiv:1205.6590v1`) | Lean Module | Main Declarations (`Papers.arxiv_1205_6590.*`) |
| --- | --- | --- |
| **Lemma 1** / Eq. (1.6) (`main.tex:234-251`, label: `equation 21`; Eqs. (1.4)–(1.5) at `main.tex:210-222`) | `Papers/arxiv_1205_6590/FrobeniusEulerMoments.lean` | `lemma_one_umbral_recurrence` (supported by `Bernoulli.frobeniusEulerNumber`, `Bernoulli.frobeniusEulerPoly`, `Bernoulli.frobeniusEulerPolyEGF` in `PaperLib.NumberTheory.BernoulliPolynomial.FrobeniusEuler`) |
| Eq. (2.1) (`main.tex:261-269`, label: `equation 22`) | `Papers/arxiv_1205_6590/FrobeniusEulerMoments.lean` | `padicQPowMonomial`, `fermionicIntegral_padicQPow_mul_pow`, `twistedMomentEGF`, `exp_sub_C_mul_momentEGF_eq` |
| **Theorem 1** / Eq. (2.2) (`main.tex:274-284`, label: `equation 23`) & Eq. (2.3) (`main.tex:304-308`, label: `equation 24`) | `Papers/arxiv_1205_6590/FrobeniusEulerMoments.lean` | `padicQPowShiftPow`, `theorem_one_fermionicIntegral_padicQPow_add_pow`, `eq_twenty_four_frobeniusEuler_inv_neg` |
| Reflection symmetry & Eq. (2.4) (`main.tex:316-328`, label: `equation 6`) | `Papers/arxiv_1205_6590/FrobeniusEulerMoments.lean` | `frobeniusEuler_inv_neg_one_sub`, `eq_six_frobeniusEuler_inv_neg_two`, `frobeniusEuler_neg_two` |
| **Theorem 2** / Eq. (2.6) (`main.tex:352-364`, label: `equation 15`) & Eq. (2.5) (`main.tex:331-348`, label: `equation 13`) | `Papers/arxiv_1205_6590/FrobeniusEulerMoments.lean` | `theorem_two_fermionicIntegral_padicQPow_one_sub_pow`, `eq_thirteen_fermionicIntegral_padicQPow_one_sub_pow` |
| **Corollary 1** (`main.tex:385-401`) & Eq. (2.7) (`main.tex:372-381`, label: `equation 8`) | `Papers/arxiv_1205_6590/FrobeniusEulerMoments.lean` | `eq_eight_corollary_one_fermionicIntegral_padicQPow_one_sub_pow` |
| Eqs. (3.1)–(3.4) (`main.tex:411-500`, labels: `equation 9`, `equation 10`, `equation 11`, `equation 12`) | `Papers/arxiv_1205_6590/BernsteinIntegrals.lean` | `bernsteinEval`, `padicQPowBernstein`, `eq_nine_bernstein_def`, `eq_ten_bernstein_flip`, `eq_eleven_fermionicIntegral_padicQPow_bernstein`, `eq_twelve_fermionicIntegral_padicQPow_bernstein` |
| **Theorem 3** (`main.tex:505-515`) | `Papers/arxiv_1205_6590/BernsteinIntegrals.lean` | `theorem_three_frobeniusEuler_bernstein_identity` |
| **Theorem 4** (`main.tex:553-575`) & Eq. (3.5) (`main.tex:578-596`, label: `equation 14`) | `Papers/arxiv_1205_6590/BernsteinIntegrals.lean` | `theorem_four_fermionicIntegral_padicQPow_bernstein_mul`, `eq_fourteen_fermionicIntegral_padicQPow_bernstein_mul` |
| **Corollary 2** (`main.tex:600-616`) | `Papers/arxiv_1205_6590/BernsteinIntegrals.lean` | `corollary_two_frobeniusEuler_bernstein_mul` |
| **Theorem 5** (`main.tex:675-703`) & Eq. (3.6) (`main.tex:707-726`, label: `equation 17`) | `Papers/arxiv_1205_6590/BernsteinIntegrals.lean` | `padicQPowBernsteinProd`, `theorem_five_fermionicIntegral_padicQPow_bernstein_prod`, `eq_seventeen_fermionicIntegral_padicQPow_bernstein_prod` |
| **Corollary 3** (`main.tex:731-752`) | `Papers/arxiv_1205_6590/BernsteinIntegrals.lean` | `corollary_three_frobeniusEuler_bernstein_prod`, `corollary_three_frobeniusEuler_bernstein_prod_rescaled` |

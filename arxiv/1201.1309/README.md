# $q$-Analogue of $p$-Adic $\log \Gamma$ type functions associated with Modified $q$-extension of Genocchi numbers with weight $\alpha$ and $\beta$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All source citations below refer to the compiled LaTeX equations `(1.1)`–`(1.19)` and theorem-like environments of `main.tex` from Serkan Aracı and Mehmet Acikgoz, *$q$-Analogue of $p$-Adic $\log \Gamma$ type functions associated with Modified $q$-extension of Genocchi numbers with weight $\alpha$ and $\beta$*, `arXiv:1201.1309v2` (revised January 20, 2012; the published journal version may revise numbering or correct typographical slips).

Every discrepancy listed below is witnessed by a compiling Lean counterexample on genuine $p$-adic carriers ($\mathbb{C}_3$ or $\mathbb{C}_5$) satisfying all standing assumptions of the paper in `Papers/arxiv_1201_1309/ErrataWitnesses.lean`, and its sharp amended form is proved in `Papers/arxiv_1201_1309/GenocchiEuler.lean` or `Papers/arxiv_1201_1309/LogGamma.lean`.

---

### 1. Eq. (1.10): Extra Factor $(n + 1)$ in the Series for $1 + \log(1 + x)$

- **Source location**: `main.tex`, Eq. (1.10), lines 408–416 (`arXiv:1201.1309v2`, Jan. 20, 2012).
- **Printed statement**:
  $$\bigl((1 + x)\log(1 + x)\bigr)' = 1 + \log(1 + x) = 1 + \sum_{n=1}^{\infty} \frac{(-1)^{n+1}}{n(n+1)} x^n.$$
- **Note**: The Taylor series of $\log(1 + x)$ on $\lvert x \rvert_p < 1$ is $\sum_{n=1}^{\infty} \frac{(-1)^{n+1}}{n} x^n$ without the extra denominator factor $(n + 1)$. The factor $(n + 1)$ appears only after termwise integration in Eqs. (1.11)–(1.12), which themselves are stated accurately.
- **Compiling counterexample**: `Papers.arxiv_1201_1309.eq1_10_counterexample` (`ErrataWitnesses.lean`), showing in $\mathbb{C}_5$ at $x = 5$ ($\lVert 5 \rVert_5 = 1/5 < 1$) that the discrepancy between $1 + \log(1 + 5)$ and the printed series has $5$-adic norm $1/5 \neq 0$.
- **Amended formalization**: `Papers.arxiv_1201_1309.hasDerivAt_one_add_mul_logOneAdd_eq_tsum` (`LogGamma.lean`).

---

### 2. Eq. (1.6): Omitted Exponent $n$ on $[t]_{q^\alpha}$ in $\widetilde{\xi}_{n,q}^{(\alpha)}$

- **Source location**: `main.tex`, Eq. (1.6), lines 347–355 (`arXiv:1201.1309v2`, Jan. 20, 2012).
- **Printed statement**:
  $$\widetilde{\xi}_{n,q}^{(\alpha)} = \int_{\mathbb{Z}_p} q^{-t} [t]_{q^\alpha}\, d\mu_{-q}(t).$$
- **Note**: The integrand omits the exponent $n$ on $[t]_{q^\alpha}$, making the right-hand side independent of $n$ and incompatible with Proposition 1 (Eq. (1.7), $\widetilde{\xi}_{n,q}^{(\alpha)} = g_{n+1,q}^{(\alpha,1)}/(n+1)$) and with Rim and Jeong [21], where the integrand is $q^{-t}[t]_{q^\alpha}^n$.
- **Compiling counterexample**: `Papers.arxiv_1201_1309.eq1_6_counterexample` (`ErrataWitnesses.lean`), showing in $\mathbb{C}_3$ at $q = 1$, $\alpha = 1$, $n = 0$ that the printed integral equals $-1/2$, whereas $g_{1,1}^{(1,1)} / 1 = G_1 = 1$.
- **Amended formalization**: `Papers.arxiv_1201_1309.modQEuler` and `Papers.arxiv_1201_1309.modQEuler_eq_modQGenocchi_div` (Proposition 1 / Eq. (1.7)) in `GenocchiEuler.lean`.

---

### 3. Theorem 2 (Eq. (1.18)): Shifted Genocchi Index $g_{n+1,q}^{(\alpha,\beta)}$ vs. $g_{n+2,q}^{(\alpha,\beta)}$

- **Source location**: `main.tex`, Theorem 2 (Eq. (1.18)), lines 554–576 (`arXiv:1201.1309v2`, Jan. 20, 2012).
- **Printed statement**: The $n$-th term ($n \ge 1$) of the series in Eq. (1.18) is written
  $$\frac{(-q^{\alpha x})^{n+1}}{n(n+1)(n+2)} \frac{g_{n+1,q}^{(\alpha,\beta)}}{[x]_{q^\alpha}^n}.$$
- **Note**: Integrating the $n$-th term $[\xi]_{q^\alpha}^{n+1}$ of Eq. (1.17) via Witt's formula Eq. (1.5) yields
  $$\int_{\mathbb{Z}_p} q^{-\beta \xi} [\xi]_{q^\alpha}^{n+1}\, d\mu_{-q^\beta}(\xi) = \frac{g_{n+2,q}^{(\alpha,\beta)}}{n + 2},$$
  so the numerator index is $g_{n+2,q}^{(\alpha,\beta)}$ rather than $g_{n+1,q}^{(\alpha,\beta)}$ (matching the factor $(n + 2)$ already present in the denominator).
- **Compiling counterexample**: `Papers.arxiv_1201_1309.thm2_counterexample` (`ErrataWitnesses.lean`), showing in $\mathbb{C}_5$ at $q = 26 \neq 1$, $\alpha = 1$, $\beta = 1$, $x = 5^{-1}$ ($\lVert q - 1 \rVert_5 = 1/25 < r_5$, $\lVert x \rVert_5 = 5 > 1$, $\lVert x \rVert_5 \lVert \alpha \rVert_5 \lVert q - 1 \rVert_5 = 1/5 < r_5$) that $G_{5,26}^{(1,1)}(5^{-1})$ differs from the printed right-hand side of Eq. (1.18) by an element of $5$-adic norm $1/5 \neq 0$.
- **Amended formalization**: `Papers.arxiv_1201_1309.modQLogGamma_eq_tsum_modQGenocchi` (`LogGamma.lean`).

---

### 4. Convergence Domain of the Asymptotic Expansions: $\lVert x \rVert_p > 1$ (Within the $q$-Power Convergence Disc) vs. $x \in \mathbb{C}_p \setminus \mathbb{Z}_p$

- **Source location**: `main.tex`, $q$-power convention (lines 163–165), Eq. (1.17) (lines 539–546), Theorem 2 / Eq. (1.18) (lines 554–576), Corollary 1 (lines 578–586), Theorem 3 / Eq. (1.19) (lines 588–600), and Corollary 2 (lines 602–611) (`arXiv:1201.1309v2`, Jan. 20, 2012).
- **Printed statement**: Theorem 2 (and the derived series in Eq. (1.17), Corollary 1, Theorem 3, and Corollary 2) is stated for all $x \in \mathbb{C}_p \setminus \mathbb{Z}_p$ under the standing condition $\lvert 1 - q \rvert_p < r_p = p^{-1/(p-1)}$.
- **Note**:
  1. While the integral $G_{p,q}^{(\alpha,\beta)}(x)$ and the functional equation (Theorem 1) hold on $\mathbb{C}_p \setminus \mathbb{Z}_p$ within the $q$-power convergence disc, substituting $q^{\alpha x}[\xi]_{q^\alpha} / [x]_{q^\alpha}$ into the series Eq. (1.12) for $(1 + z)\log(1 + z)$ requires $\lVert [\xi]_{q^\alpha} / [x]_{q^\alpha} \rVert_p < 1$ for all $\xi \in \mathbb{Z}_p$, which holds if and only if $\lVert x \rVert_p > 1$. When $x \in \mathbb{C}_p \setminus \mathbb{Z}_p$ has $\lVert x \rVert_p \le 1$ (for instance $\sqrt{2} \in \mathbb{C}_3 \setminus \mathbb{Z}_3$, where $\lVert \sqrt{2} \rVert_3 = 1$), the series in Eq. (1.17), Theorem 2 (Eq. (1.18)), Corollary 1, Theorem 3 (Eq. (1.19)), and Corollary 2 all diverge because $\lVert E_{2m+1}(0) \rVert_3 = \lVert G_{2m+2}/(2m+2) \rVert_3 = 1$ for all $m \ge 0$, so the general terms do not tend to $0$.
  2. Furthermore, on lines 163–165 the source introduces $q^x = \exp(x \log q)$ assuming $\lvert 1 - q \rvert_p < r_p$ and $\lvert x \rvert_p \le 1$, whereas $G_{p,q}^{(\alpha,\beta)}(x)$ and Theorems 1–3 evaluate $q^{\alpha x}$, $q^{\alpha \xi}$, and $q^{-\beta \xi}$ at general weights $\alpha, \beta \in \mathbb{C}_p$ and exterior points $\lvert x \rvert_p > 1$. Analytic convergence of $\exp(\alpha x \log q)$ requires the joint disc bound $\lVert x \rVert_p \lVert \alpha \rVert_p \lVert q - 1 \rVert_p < r_p$ (along with $\lVert \alpha \rVert_p \lVert q - 1 \rVert_p < r_p$ and $\lVert \beta \rVert_p \lVert q - 1 \rVert_p < r_p$): for example, in $\mathbb{C}_3$ with $q = 4$ ($\lVert 4 - 1 \rVert_3 = 1/3 < r_3$), $\alpha = 1$, and $x = 3^{-1}$ ($\lVert x \rVert_3 = 3 > 1$), one has $\lVert x \log q \rVert_3 = 1 \not< r_3$ and the exponential series for $q^{\alpha x}$ diverges.
- **Compiling counterexamples**: `Papers.arxiv_1201_1309.exists_sqrt_two_padicComplex_three_not_mem_padicInt`, `Papers.arxiv_1201_1309.norm_eulerZero_odd_padicComplex_three`, `Papers.arxiv_1201_1309.domain_not_summable_eq1_17`, `Papers.arxiv_1201_1309.domain_not_summable_cor1`, `Papers.arxiv_1201_1309.domain_not_summable_cor2`, and `Papers.arxiv_1201_1309.domain_not_summable_qPow_exp` (`ErrataWitnesses.lean`).
- **Amended formalization**: `Papers.arxiv_1201_1309.qBracket_add_mul_log_sub_one_eq_tsum`, `Papers.arxiv_1201_1309.modQLogGamma_eq_tsum_modQGenocchi`, `Papers.arxiv_1201_1309.modQLogGamma_one_eq_tsum_genocchi`, `Papers.arxiv_1201_1309.modQLogGamma_one_beta_eq_tsum_modQEuler`, and `Papers.arxiv_1201_1309.modQLogGamma_one_eq_tsum_eulerZero` (`LogGamma.lean`), stated on the sharp domain $1 < \lVert x \rVert$ with explicit $q$-power convergence-disc bounds.

---

### 5. Corollary 1: Missing Exponent $x^n$ and Shifted Index $G_{n+1}$

- **Source location**: `main.tex`, Corollary 1, lines 578–586 (`arXiv:1201.1309v2`, Jan. 20, 2012).
- **Printed statement**:
  $$G_{p,1}^{(\alpha,\beta)}(x) = \left(x + \frac{G_2}{2}\right)\log x + \sum_{n=1}^{\infty} \frac{(-1)^{n+1}}{n(n+1)(n+2)} \frac{G_{n+1}}{x} - x.$$
- **Note**: In addition to inheriting the index shift $G_{n+1}$ instead of $G_{n+2}$ from Theorem 2 (Note 3) and requiring $\lVert x \rVert_p > 1$ (Note 4), the denominator is printed as $x$ rather than $x^n$. Without the exponent $n$, the series diverges in $\mathbb{C}_3$ for every $x \neq 0$ (even when $\lVert x \rVert_3 > 1$); even after restoring $x^n$, the shifted numerator $G_{n+1}$ disagrees with $G_{p,1}(x)$.
- **Compiling counterexamples**:
  - `Papers.arxiv_1201_1309.cor1_printed_not_summable` (`ErrataWitnesses.lean`): the printed series with $G_{n+1}/x$ fails to be summable in $\mathbb{C}_3$ for every $x \neq 0$.
  - `Papers.arxiv_1201_1309.cor1_index_counterexample` (`ErrataWitnesses.lean`): even with $x^n$ restored, the shifted numerator $G_{n+1}$ differs from $G_{5,1}(5^{-1})$ in $\mathbb{C}_5$ by an element of norm $1/5 \neq 0$.
- **Amended formalization**: `Papers.arxiv_1201_1309.modQLogGamma_one_eq_tsum_genocchi` and `Papers.arxiv_1201_1309.tendsto_modQLogGamma_one_eq_tsum_genocchi` (`LogGamma.lean`).

---

### 6. Theorem 3 (Eq. (1.19)) and Corollary 2: Shifted Indices $\widetilde{\xi}_{n,q}^{(\alpha)}$ vs. $\widetilde{\xi}_{n+1,q}^{(\alpha)}$ and $E_n(0)$ vs. $E_{n+1}(0)$

- **Source location**: `main.tex`, Theorem 3 / Eq. (1.19) (lines 588–600) and Corollary 2 (lines 602–611) (`arXiv:1201.1309v2`, Jan. 20, 2012).
- **Printed statements**:
  - Theorem 3 (Eq. (1.19)) prints $\frac{(-q^{\alpha x})^{n+1}}{n(n+1)} \frac{\widetilde{\xi}_{n,q}^{(\alpha)}}{[x]_{q^\alpha}^n}$ for $n \ge 1$.
  - Corollary 2 prints $\frac{(-1)^{n+1}}{n(n+1)} \frac{E_n}{x^n}$ for $n \ge 1$.
- **Note**: Substituting Proposition 1 (Eq. (1.7), $\widetilde{\xi}_{n+1,q}^{(\alpha)} = g_{n+2,q}^{(\alpha,1)} / (n + 2)$) into the amended Theorem 2 (Eq. (1.18)) gives numerator $\widetilde{\xi}_{n+1,q}^{(\alpha)}$ in Theorem 3 and $E_{n+1}(0)$ in Corollary 2 (inheriting the index shift from Note 3).
- **Compiling counterexamples**:
  - `Papers.arxiv_1201_1309.thm3_counterexample` (`ErrataWitnesses.lean`): in $\mathbb{C}_5$ at $q = 26 \neq 1$, $\alpha = 1$, $x = 5^{-1}$, the printed right-hand side of Eq. (1.19) differs from $G_{5,26}^{(1,1)}(5^{-1})$ by an element of norm $1/5 \neq 0$.
  - `Papers.arxiv_1201_1309.cor2_counterexample` (`ErrataWitnesses.lean`): in $\mathbb{C}_5$ at $x = 5^{-1}$, the printed right-hand side of Corollary 2 differs from $G_{5,1}(5^{-1})$ by an element of norm $1/5 \neq 0$.
- **Amended formalization**: `Papers.arxiv_1201_1309.modQLogGamma_one_beta_eq_tsum_modQEuler`, `Papers.arxiv_1201_1309.modQLogGamma_one_eq_tsum_eulerZero`, and `Papers.arxiv_1201_1309.tendsto_modQLogGamma_one_eq_tsum_eulerZero` (`LogGamma.lean`).

## Source & Attribution

- **Title**: *$q$-Analogue of $p$-Adic $\log \Gamma$ type functions associated with Modified $q$-extension of Genocchi numbers with weight $\alpha$ and $\beta$*
- **Authors**: Serkan Aracı and Mehmet Acikgoz
- **Copyright**: Copyright © 2012 Serkan Aracı and Mehmet Acikgoz (retained under the Creative Commons Attribution 3.0 Unported License)
- **Source**: `arXiv:1201.1309v2` (submitted January 5, 2012; revised January 20, 2012; published in *Turkish Journal of Analysis and Number Theory*, Vol. 1, Issue 1, 2013), https://arxiv.org/abs/1201.1309v2 (canonical: https://arxiv.org/abs/1201.1309)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), https://creativecommons.org/licenses/by/3.0/ (full legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original work is offered as-is and the licensor makes no representations or warranties of any kind concerning the work, express, implied, statutory, or otherwise (see Sections 5–6 of the CC BY 3.0 legal code at https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1201_1309/`, together with this `README.md`, are an AI-generated mathematical formalization adapted from `arXiv:1201.1309v2`. All definitions, theorems, and proofs have been translated into Lean 4, with six printed formula, index, and domain discrepancies documented and proved in sharp repaired form in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the compiled mathematical definitions, $p$-adic $q$-integrals, identities, propositions, theorems, and corollaries of Aracı and Acikgoz (`arXiv:1201.1309v2`, January 20, 2012) over the $p$-adic complex numbers $\mathbb{C}_p$ for every odd prime $p \neq 2$.

- **Foundations**: Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or external postulates.
- **Analytic foundations**: Built on canonical $p$-adic objects: the $p$-adic complex numbers `PadicComplex` ($\mathbb{C}_p$), $p$-adic integers `PadicInt` ($\mathbb{Z}_p$), the $p$-adic exponential `Padic.exp`, the canonical Iwasawa $p$-adic logarithm `PadicComplex.iwasawaLog` (normalized by $\log_p(p) = 0$), Schikhof's uniformly differentiable functions `PadicInt.ContDiffOne` ($UD(\mathbb{Z}_p)$), the Volkenborn integral `PadicInt.volkenbornIntegral`, Kim's fermionic $p$-adic $q$-integral `PadicInt.fermionicQIntegral`, and classical Genocchi and Euler polynomials (`Polynomial.genocchi`, `Polynomial.euler`).
- **Scope & $p$-adic convergence boundaries**:
  - In Eq. (1.1), $[x]_q = (1 - q^x)/(1 - q)$ (`qBracket`) is defined on $\mathbb{C}_p$ with $\lim_{q \to 1} [x]_q = x$, while the signed bracket $[x]_{-q} = (1 - (-q)^x)/(1 + q)$ (`signedQBracket`) is formalized for integer exponents $x \in \mathbb{Z}$ (since $\lVert -q - 1 \rVert = 1 \not< r_p$ near $q = 1$, $(-q)^x$ does not extend analytically via $\exp(x \log(-q))$ to general $x \in \mathbb{Z}_p$ or $\mathbb{C}_p$, as witnessed by `norm_neg_sub_one_eq_one`).
  - The preprint states only $\lvert 1 - q \rvert_p < r_p = p^{-1/(p-1)}$ when defining $q^x = \exp(x \log q)$ for $\lvert x \rvert_p \le 1$; because the paper applies $q^{\alpha x}$, $q^{\alpha \xi}$, and $q^{-\beta \xi}$ with general weights $\alpha, \beta \in \mathbb{C}_p$ and $\lvert x \rvert_p > 1$, the theorems make explicit the exact analytic disc conditions $\lVert \alpha \rVert \lVert q - 1 \rVert < r_p$, $\lVert \beta \rVert \lVert q - 1 \rVert < r_p$, and $\lVert x \rVert \lVert \alpha \rVert \lVert q - 1 \rVert < r_p$ (whose necessity is witnessed by `domain_not_summable_qPow_exp`).
  - Eq. (1.3) (Stirling's classical asymptotic series over $\mathbb{R}/\mathbb{C}$, cited from [6, 8, 9, 25]) is motivating background rather than a theorem of the paper; as a literal `=` infinite series it diverges for every $x \neq 0$ and holds only asymptotically as $x \to \infty$, so it is not formalized as a Lean equality.
  - The prose remark immediately after Eq. (1.17) noting that $\alpha = 1$ recovers Kim [8] is the immediate specialization `(α := 1)` of `qBracket_add_mul_log_sub_one_eq_tsum`.
- **Amended statements**: Six minor discrepancies in the printed formulas of `arXiv:1201.1309v2` (concerning Eq. (1.10), Eq. (1.6), the asymptotic convergence domain $\lVert x \rVert > 1$ and $q$-power convergence disc vs. $\mathbb{C}_p \setminus \mathbb{Z}_p$, and off-by-one Genocchi/Euler indices in Theorem 2 / Eq. (1.18), Corollary 1, Theorem 3 / Eq. (1.19), and Corollary 2) are formalized in their sharp amended forms, accompanied by compiling counterexamples on $\mathbb{C}_3$ and $\mathbb{C}_5$ in `ErrataWitnesses.lean` and detailed notes in `## Formalization Notes`.
- **Note on classical notation**: Throughout the paper (Proposition 1 and Corollary 2), $E_n$ denotes Kim's Euler number $E_n(0) = G_{n+1}/(n+1) = (\text{Polynomial.euler } n).\text{eval } 0$ (as opposed to the secant Euler numbers $2^n E_n(1/2)$).

## Module Map

All declarations below reside in `namespace Papers.arxiv_1201_1309`.

| Source item (`arXiv:1201.1309v2`) | Module | Lean declaration(s) | Status |
|:--- |:--- |:--- |:--- |
| Eq. (1.1): $[x]_q$, $\lim_{q \to 1} [x]_q = x$, and $[n]_{-q}$ ($n \in \mathbb{Z}$) | `QCalculus.lean` | `qPow`, `qBracket`, `qBracket_eq_div`, `tendsto_qBracket_one`, `signedQBracket`, `signedQBracket_eq_div`, `norm_neg_sub_one_eq_one` | Exact (on $\mathbb{C}_p$ for $[x]_q$; on $\mathbb{Z}$ for $[n]_{-q}$) |
| $\mu_q(x + p^N \mathbb{Z}_p) = q^x / [p^N]_q$ & Eq. (1.2) & $I_1(f), I_{-q}(f), I_{-1}(f)$: bosonic $q$-distribution, bosonic and weighted fermionic $p$-adic $q$-integrals, and $q \to 1$ limits | `QCalculus.lean` | `bosonicQDist`, `bosonicQDist_sum`, `bosonicQDist_sum_of_norm_lt_expRadius`, `bosonicQSum`, `HasBosonicQIntegral`, `bosonicQIntegral`, `hasBosonicQIntegral`, `bosonicQIntegral_one`, `tendsto_bosonicQIntegral_one`, `tendsto_fermionicQIntegral_one`, `weightedFermionicQIntegral`, `tendsto_weightedFermionicQIntegral_one`, `tendsto_weightedFermionicQIntegral_qPow_one` | Exact (on $\lVert q - 1 \rVert < r_p$ and $UD(\mathbb{Z}_p)$ for bosonic $\mu_q, I_q$; on $C(\mathbb{Z}_p, \mathbb{C}_p)$ for fermionic) |
| Eq. (1.3): Classical Stirling asymptotic series (`cf. [6, 8, 9, 25]`) | — | — | Background motivation only (diverges as `=` series for $x \neq 0$) |
| Eq. (1.4): generating function for $g_{n,q}^{(\alpha,\beta)}(x)$ | `GenocchiEuler.lean` | `modQGenocchiPoly_generating` | Exact |
| Eq. (1.5): Witt's formula for $g_{n,q}^{(\alpha,\beta)}(x)$ and $g_{n,q}^{(\alpha,\beta)}$ | `GenocchiEuler.lean` | `modQGenocchiPoly`, `modQGenocchi`, `modQGenocchiPoly_witt`, `modQGenocchi_witt` | Exact |
| Eq. (1.6): modified $q$-Euler numbers $\widetilde{\xi}_{n,q}^{(\alpha)}$ | `GenocchiEuler.lean` | `modQEuler`, `modQEuler_eq_integral` | Repaired (Note 2) |
| Proposition 1 / Eq. (1.7): $\widetilde{\xi}_{n,q}^{(\alpha)} = g_{n+1,q}^{(\alpha,1)} / (n+1)$ | `GenocchiEuler.lean` | `modQEuler_eq_modQGenocchi_div` | Exact (with repaired Eq. (1.6)) |
| Eq. (1.8): $n$-step weighted fermionic shift identity | `QCalculus.lean` | `weightedFermionicQIntegral_add_natCast` | Exact (generalized to $C(\mathbb{Z}_p, \mathbb{C}_p)$) |
| Eq. (1.9): unit-shift weighted fermionic identity | `QCalculus.lean` | `weightedFermionicQIntegral_shift_add` | Exact (generalized to $C(\mathbb{Z}_p, \mathbb{C}_p)$) |
| Eq. (1.10): derivative of $(1 + x)\log(1 + x)$ | `LogGamma.lean` | `hasDerivAt_one_add_mul_logOneAdd_eq_tsum` | Repaired (Note 1) |
| Eqs. (1.11)–(1.12): series for $(1 + x)\log(1 + x)$ | `LogGamma.lean` | `one_add_mul_logOneAdd_eq_tsum_add_const`, `eq_zero_of_one_add_mul_logOneAdd_add_const` | Exact |
| Eqs. (1.13)–(1.15): $G_{p,q}$, $G_{p,q}^{(\alpha)}$, $G_{p,q}^{(\alpha,\beta)}$, and $G_{p,q}^{(1)} = G_{p,q}$ | `LogGamma.lean` | `kimQLogGamma`, `weightedQLogGamma`, `weightedQLogGamma_one_alpha`, `modQLogGamma`, `fermionicLogGamma`, `tendsto_modQLogGamma_one` | Exact |
| Theorem 1: $G_{p,q}^{(\alpha,\beta)}(x+1) + G_{p,q}^{(\alpha,\beta)}(x) = [2]_{q^\beta}[x]_{q^\alpha}(\log_p[x]_{q^\alpha} - 1)$ | `LogGamma.lean` | `modQLogGamma_add_one_add` | Exact on $\mathbb{C}_p \setminus \mathbb{Z}_p$ |
| Eq. (1.16): $[x + \xi]_{q^\alpha} = [x]_{q^\alpha} + q^{\alpha x}[\xi]_{q^\alpha}$ | `QCalculus.lean` | `qBracket_add`, `qBracket_weight_add` | Exact |
| Eq. (1.17): series expansion of $[x+\xi]_{q^\alpha}(\log_p[x+\xi]_{q^\alpha} - 1)$ | `LogGamma.lean` | `qBracket_add_mul_log_sub_one_eq_tsum` | Repaired domain $1 < \lVert x \rVert$ (Note 4) |
| Theorem 2 / Eq. (1.18): Stirling-type expansion in $g_{n+2,q}^{(\alpha,\beta)}$ | `LogGamma.lean` | `modQLogGamma_eq_tsum_modQGenocchi` | Repaired (Notes 3 & 4) |
| Corollary 1: $q \to 1$ expansion in classical Genocchi numbers $G_{n+2}/x^n$ | `LogGamma.lean` | `modQLogGamma_one_eq_tsum_genocchi`, `tendsto_modQLogGamma_one_eq_tsum_genocchi` | Repaired (Notes 4 & 5) |
| Theorem 3 / Eq. (1.19): $\beta = 1$ expansion in $\widetilde{\xi}_{n+1,q}^{(\alpha)}$ | `LogGamma.lean` | `modQLogGamma_one_beta_eq_tsum_modQEuler` | Repaired (Notes 4 & 6) |
| Corollary 2: $q \to 1$ expansion in Euler polynomial values $E_{n+1}(0)/x^n$ | `LogGamma.lean` | `modQLogGamma_one_eq_tsum_eulerZero`, `tendsto_modQLogGamma_one_eq_tsum_eulerZero` | Repaired (Notes 4 & 6) |
| Joint non-vacuity examples & discrepancy counterexamples | `ErrataWitnesses.lean` | Unnamed non-vacuity `example`s on $\mathbb{C}_5$; `eq1_10_counterexample`, `eq1_6_counterexample`, `thm2_counterexample`, `domain_not_summable_*`, `cor1_*`, `thm3_counterexample`, `cor2_counterexample` | Verified on $\mathbb{C}_3$ and $\mathbb{C}_5$ |

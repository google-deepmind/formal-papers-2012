# Formalization of `arXiv:1204.1996`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title:** *Analytic Continuation of weighted $q$-Genocchi numbers and polynomials*
- **Authors:** Serkan Aracı, Mehmet Acikgoz, Aynur Gürsul (2012)
- **Source:** [`arXiv:1204.1996v2`](https://arxiv.org/abs/1204.1996) (published in *Commun. Korean Math. Soc.* 28 (2013), No. 3, pp. 457–462, DOI [`10.4134/CKMS.2013.28.3.457`](https://doi.org/10.4134/CKMS.2013.28.3.457))
- **Lean modules:** `Papers.arxiv_1204_1996.*` (`QGenocchiPoly.lean`, `ClassicalGenocchiZeta.lean`, `WeightedQGenocchiZeta.lean`, `AnalyticContinuationPoly.lean`)

## Formalization Notes

Paper: Serkan Aracı, Mehmet Acikgoz, and Aynur Gürsul, *"Analytic Continuation of weighted $q$-Genocchi numbers and polynomials"*, [arXiv:1204.1996](https://arxiv.org/abs/1204.1996) (`arXiv:1204.1996v2`, 2012; published in *Commun. Korean Math. Soc.* 28 (2013), No. 3, pp. 457–462). All equation numbers follow the compiled section-numbered equations (`\numberwithin{equation}{section}`), and all line citations below refer to `main.tex` (`arXiv:1204.1996v2`).

---

### 1. Alternating $q$-Power Sum Identities (Section 2, Eqs. (2.6)–(2.7))

1. **Source locations**: `main.tex` lines 197–221 (`arXiv:1204.1996v2`):
   - Eq. (2.6) (even $k$): $q^k \frac{\widetilde{G}_{n+1,q}(k \mid \alpha)}{n + 1} - \frac{\widetilde{G}_{n+1,q}(\alpha)}{n + 1} = [2 : q] \sum_{l=0}^{k-1} (-1)^l q^{k-l-1} [l : q^\alpha]^n$.
   - Eq. (2.7) (odd $k$): $q^k \frac{\widetilde{G}_{n+1,q}(k \mid \alpha)}{n + 1} + \frac{\widetilde{G}_{n+1,q}(\alpha)}{n + 1} = [2 : q] \sum_{l=0}^{k-1} (-1)^l q^{k-l-1} [l : q^\alpha]^n$.
2. **Note**:
   - Shifting the summation index in $\widetilde{T}_q^{(\alpha)}(k, t)$ by $m \mapsto m + k$ gives $(-1)^k q^k \frac{\widetilde{G}_{n+1,q}(k \mid \alpha)}{n+1} = \frac{\widetilde{G}_{n+1,q}(\alpha)}{n+1} - [2 : q]\sum_{l=0}^{k-1} (-1)^l q^l [l : q^\alpha]^n$.
   - Thus the exponent of $q$ inside the finite sum is $l$ rather than $k - l - 1$, and for even $k$ the RHS carries an overall minus sign:
     - Even $k$: $-[2 : q]\sum_{l=0}^{k-1} (-1)^l q^l [l : q^\alpha]^n$.
     - Odd $k$: $+[2 : q]\sum_{l=0}^{k-1} (-1)^l q^l [l : q^\alpha]^n$.
   - At $q = 1/2, \alpha = 1, n = 1, k = 2$, the LHS of Eq. (2.6) equals $3/4$ whereas the printed RHS equals $-3/2$. At $q = 1/2, \alpha = 1, n = 1, k = 3$, the LHS of Eq. (2.7) equals $-3/16$ whereas the printed RHS equals $3/2$.
3. **Compiled Lean counterexamples & amended theorems** (`Papers/arxiv_1204_1996/QGenocchiPoly.lean`):
   - Counterexamples: `Papers.arxiv_1204_1996.printed_eq6_counterexample`, `Papers.arxiv_1204_1996.printed_eq7_counterexample`.
   - Amended identities: `Papers.arxiv_1204_1996.weightedQGenocchi_alternating_sum`, `Papers.arxiv_1204_1996.weightedQGenocchi_alternating_sum_even`, `Papers.arxiv_1204_1996.weightedQGenocchi_alternating_sum_odd`.

---

### 2. Expanded Alternating Sum Identities (Section 2, Eqs. (2.9)–(2.10))

1. **Source locations**: `main.tex` lines 230–249 (Eqs. (2.9) and (2.10), `arXiv:1204.1996v2`).
2. **Note**:
   - Substituting the binomial expansion (Eq. (2.8)) into Eqs. (2.6)–(2.7) yields a leading prefactor $q^k$ from Eq. (2.6)/(2.7). The printed displays in Eqs. (2.9)–(2.10) inherit the $q^{k-l-1}$ exponent from Eqs. (2.6)–(2.7), omit the $q^k$ factor in both $(q^{k + \alpha k n} \mp 1)$ (printing $(q^{\alpha k n} \mp 1)$) and $q^k (q^{\alpha k})^{-1}$ (printing $q^{-\alpha k}$), and print the fixed parameter $k$ instead of the summation index $j$ inside $\widetilde{G}_{k,q}(\alpha) [k : q^\alpha]^{n+1-k}$.
   - At $q = 1/2, \alpha = 1, n = 1, k = 2$, the printed LHS of Eq. (2.9) equals $-3/2$ while the printed RHS equals $-21/10$; at $q = 1/2, \alpha = 1, n = 0, k = 1$, the printed LHS of Eq. (2.10) equals $3/2$ while the printed RHS equals $4$.
3. **Compiled Lean counterexamples & amended theorems** (`Papers/arxiv_1204_1996/QGenocchiPoly.lean`):
   - Counterexamples: `Papers.arxiv_1204_1996.printed_eq9_counterexample`, `Papers.arxiv_1204_1996.printed_eq10_counterexample`.
   - Amended identities: `Papers.arxiv_1204_1996.weightedQGenocchi_expanded_sum_even`, `Papers.arxiv_1204_1996.weightedQGenocchi_expanded_sum_odd`.

---

### 3. Classical Genocchi-Zeta Factor $2$ and $n = 0$ Offset (Section 3, Eq. (3.3))

1. **Source location**: `main.tex` lines 277–286 (Eq. (3.3) and following display, `arXiv:1204.1996v2`): writes $\zeta_G(s) = \sum_{n=1}^\infty \frac{(-1)^n}{n^s}$ and $\zeta_G(-n) = \frac{G_{n+1}}{n+1}$.
2. **Note**:
   - In Eq. (3.3), the factor $2$ matching Eq. (3.1) and Eq. (3.2) is omitted: without it, $\sum_{n=1}^\infty (-1)^n / n^s = -\eta(s)$ evaluates at $s = -1$ to $-\eta(-1) = -1/4 \ne -1/2 = G_2 / 2$.
   - Even with the factor $2$ restored ($\zeta_G(s) = -2\eta(s)$), the sum starts at $n = 1$ rather than $n = 0$, so $\zeta_G(0) = -2\eta(0) = -1 \ne 1 = G_1 / 1$; the identity $\zeta_G(-n) = G_{n+1}/(n+1)$ holds for all $n \ge 1$.
3. **Compiled Lean counterexamples & amended theorems** (`Papers/arxiv_1204_1996/ClassicalGenocchiZeta.lean`):
   - Counterexamples: `Papers.arxiv_1204_1996.neg_dirichletEta_neg_one_ne_genocchi` and `Papers.arxiv_1204_1996.genocchiZeta_zero_ne_genocchi`.
   - Amended statement: `Papers.arxiv_1204_1996.genocchiZeta_neg_nat` ($n \ge 1$).

---

### 4. $n = 0$ Interpolation Offset for $\widetilde{\zeta}_{G,q}$ and $n = 1$ Offset for $\widetilde{G}_q$ (Section 3)

1. **Source locations**: `main.tex` lines 307–323 (`arXiv:1204.1996v2`):
   - Lines 312–316: states $\widetilde{\zeta}_{G,q}(-n \mid \alpha) = \frac{\widetilde{G}_{n+1,q}(\alpha)}{n + 1}$ for all $n, \alpha \in \mathbb{N} \cup \{0\}$.
   - Lines 318–323: states $\widetilde{G}_q(n : \alpha) = \widetilde{G}_{n,q}(\alpha)$ for all $n \ge 0$.
2. **Note**:
   - Because $\widetilde{\zeta}_{G,q}(s \mid \alpha) = [2 : q] \sum_{m=1}^\infty (-1)^m q^m / [m : q^\alpha]^s$ omits the $m = 0$ term ($= [2 : q]$ at $s = 0$), evaluating at $s = 0$ yields $\widetilde{\zeta}_{G,q}(0 \mid \alpha) = [2 : q]\sum_{m=1}^\infty (-1)^m q^m = -q \ne 1 = \widetilde{G}_{1,q}(\alpha)$ for every $\lvert q \rvert < 1$.
   - Consequently, $\widetilde{\zeta}_{G,q}(-n \mid \alpha) = \widetilde{G}_{n+1,q}(\alpha)/(n + 1)$ holds for all $n \ge 1$ and fails at $n = 0$; dually, $\widetilde{G}_q(n : \alpha) = \widetilde{G}_{n,q}(\alpha)$ holds at $n = 0$ and for all $n \ge 2$, while at $n = 1$ one has $\widetilde{G}_q(1 : \alpha) = -q \ne 1 = \widetilde{G}_{1,q}(\alpha)$.
3. **Compiled Lean counterexamples & amended theorems** (`Papers/arxiv_1204_1996/WeightedQGenocchiZeta.lean`):
   - Counterexamples: `Papers.arxiv_1204_1996.weightedQGenocchiZeta_zero_ne_genocchi` and `Papers.arxiv_1204_1996.weightedQGenocchiCont_one_ne_num_one`.
   - Amended statements: `Papers.arxiv_1204_1996.weightedQGenocchiZeta_neg_nat` ($n \ge 1$) and `Papers.arxiv_1204_1996.weightedQGenocchiCont_natCast` ($n \ne 1$).

---

### 5. Derivative Functional Equation (Section 3)

1. **Source locations**: `main.tex` lines 337–370 (`arXiv:1204.1996v2`):
   - Line 344: $\frac{\widetilde{G}'_q(s + 1 : \alpha)}{s + 1} = \widetilde{\zeta}'_{G,q}(-s \mid \alpha)$.
   - Line 359: $\frac{\widetilde{G}'_q(2n + 1 : \alpha)}{2n + 1} = \widetilde{\zeta}'_{G,q}(-2n \mid \alpha)$ for $n, \alpha \in \mathbb{N} \cup \{0\}$.
2. **Note**:
   - Differentiating $\widetilde{G}_q(s + 1 : \alpha) = (s + 1)\widetilde{\zeta}_{G,q}(-s \mid \alpha)$ with respect to $s$ by the product and chain rules gives
     $$\frac{\widetilde{G}'_q(s + 1 : \alpha)}{s + 1} = \frac{\widetilde{\zeta}_{G,q}(-s \mid \alpha)}{s + 1} - \widetilde{\zeta}'_{G,q}(-s \mid \alpha).$$
   - The printed displays omit the quotient-rule term $\frac{\widetilde{\zeta}_{G,q}(-s \mid \alpha)}{s+1}$ and carry the opposite sign on $\widetilde{\zeta}'_{G,q}(-s \mid \alpha)$. The inequality holds both at $n = 0$ ($s = 0$, $q = 1/4$, $\alpha = 1$) and at positive indices such as $n = 1$ ($s = 2$, $q = 1/8$, $\alpha = 1$), both with and without the sign on the derivative.
3. **Compiled Lean counterexamples & amended theorems** (`Papers/arxiv_1204_1996/WeightedQGenocchiZeta.lean`):
   - Counterexamples: `Papers.arxiv_1204_1996.printed_deriv_eq_counterexample_zero` and `Papers.arxiv_1204_1996.printed_deriv_eq_counterexample_two`.
   - Amended identities: `Papers.arxiv_1204_1996.hasDerivAt_weightedQGenocchiCont_add_one`, `Papers.arxiv_1204_1996.deriv_weightedQGenocchiCont_add_one_div`, and `Papers.arxiv_1204_1996.deriv_weightedQGenocchiCont_two_mul_add_one_div`.

---

### 6. Convergence Region for the Asymptotic Limit as $n \to \infty$ (Section 3)

1. **Source location**: `main.tex` lines 409–418 (`arXiv:1204.1996v2`, under the standing assumption $q \in \mathbb{C}$, $\lvert q \rvert < 1$).
2. **Note**:
   - The limit $\lim_{n\to\infty} \widetilde{\zeta}_{G,q}(n \mid \alpha) = -q[2 : q] = -q^2[2 : q^{-1}]$ requires the uniform tail bound $\inf_{m \ge 2} \lVert [m : q^\alpha] \rVert > 1$ (which holds automatically for $q \in (0, 1)$, and at $q = 0$ the limit is $0$).
   - Across the full open unit disk $\lvert q \rvert < 1$, $[2 : q^\alpha] = 1 + q^\alpha$ can satisfy $\lVert [2 : q^\alpha] \rVert < 1$: for instance at $q = -1/2$ ($\lvert q \rvert = 1/2 < 1$) and $\alpha = 1$, $[2 : -1/2] = 1/2$, causing $\lVert \widetilde{\zeta}_{G,-1/2}(n \mid 1) \rVert \to \infty$ rather than converging to $-(-1/2)^2[2 : -2] = 1/4$.
3. **Compiled Lean counterexample & amended theorems** (`Papers/arxiv_1204_1996/WeightedQGenocchiZeta.lean`):
   - Counterexample: `Papers.arxiv_1204_1996.not_tendsto_weightedQGenocchiZeta_neg_half`.
   - Amended statements: `Papers.arxiv_1204_1996.tendsto_weightedQGenocchiZeta_natCast`, `Papers.arxiv_1204_1996.tendsto_weightedQGenocchiCont_one_sub_div`, and `Papers.arxiv_1204_1996.tendsto_weightedQGenocchiZeta_natCast_of_nonneg`.

---

### 7. Section 4 Substitution Relation and Integer-Point Values of $\widetilde{G}_q(s, w : \alpha)$

1. **Source locations**: `main.tex` lines 453–473 (`arXiv:1204.1996v2`):
   - Line 454: $\widetilde{G}_q(k + s - [s] : \alpha) = \widetilde{\zeta}_{G,q}(-(k + s - [s]) \mid \alpha)$.
   - Lines 460–466: $\widetilde{G}_{s,q}(w \mid \alpha) \mapsto \widetilde{G}_q(s, w : \alpha)$ continuing $\widetilde{G}_{n,q}(x \mid \alpha)$.
2. **Discrepancies**:
   - At line 454, by definition $\widetilde{G}_q(u : \alpha) = u\,\widetilde{\zeta}_{G,q}(1 - u \mid \alpha)$, so both the prefactor $u$ and the $1 - u$ shift differ from $\widetilde{\zeta}_{G,q}(-u \mid \alpha)$: at $q = 1/2, \alpha = 1, u = 1$, $\widetilde{G}_{1/2}(1 : 1) = -1/2 \ne -2/5 = \widetilde{\zeta}_{G,1/2}(-1 \mid 1)$.
   - At $s = n \in \mathbb{N}$ ($\lvert q \rvert < 1, q \ne 0$), the $k = -1$ Gamma factor vanishes via $1/\Gamma(0) = 0$ (matching the limit from both sides on $[0, \infty)$), reducing $\widetilde{G}_q(n, w : \alpha)$ to the binomial sum using $\widetilde{G}_q(k : \alpha)$ instead of $\widetilde{G}_{k,q}(\alpha)$. Because $\widetilde{G}_q(1 : \alpha) = -q \ne 1 = \widetilde{G}_{1,q}(\alpha)$ while $\widetilde{G}_q(k : \alpha) = \widetilde{G}_{k,q}(\alpha)$ for all $k \ne 1$, the $k = 1$ summand produces the exact difference
     $$\widetilde{G}_{n,q}(w \mid \alpha) = \widetilde{G}_q(n, w : \alpha) + n\,(1 + q)\,[w : q^\alpha]^{n-1} \qquad (n \ge 1).$$
   - Equality holds at $n = 0$ and whenever $n \ge 2$ and $[w : q^\alpha] = 0$ (in particular at $w = 0$), but fails for all $w \in \mathbb{C}$ when $n = 1$ and for all $w$ with $[w : q^\alpha] \ne 0$ when $n \ge 2$ (e.g., $n = 2, q = 1/2, \alpha = 1, w = 1$, where $\widetilde{G}_{1/2}(2, 1 : 1) = -7/5 \ne 8/5 = \widetilde{G}_{2,1/2}(1 \mid 1)$).
3. **Compiled Lean counterexamples & exact characterization** (`Papers/arxiv_1204_1996/AnalyticContinuationPoly.lean`):
   - Counterexamples: `Papers.arxiv_1204_1996.weightedQGenocchiCont_ne_weightedQGenocchiZeta_neg`, `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_one_ne_poly`, and `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_two_ne_poly`.
   - Exact comparison: `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_natCast`, `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_natCast_add`, `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_natCast_eq`, and `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_at_zero_arg`.

---

### 8. Explicit Domain and Regularity Hypotheses

For formal precision, standard implicit domain restrictions are stated explicitly as hypotheses in the Lean signatures:

- **Eq. (2.2) (`main.tex` lines 160–165)**: At $\alpha = 0$, $[\alpha : q]^n = [0 : q]^n = 0$ for every $n \ge 1$ (an indeterminate $0/0$ denominator, whereas $\widetilde{G}_{n+1,q}(x \mid 0)/(n+1)$ is defined directly from the generating series, e.g. $-1/3$ at $q = 1/2, n = 1, x = 0$). The closed binomial form (`weightedQGenocchiPoly_succ_div_eq_binomial_sum`, `weightedQGenocchiNum_succ_div_eq_binomial_sum`) therefore includes $\alpha \ne 0$ (and $q \ne 0$ for general $x \in \mathbb{C}$, while holding at $q = 0$ when $x = 0$).
- **Eqs. (2.3) and (2.8) (`main.tex` lines 169–173, 224–228) and Section 4 (`main.tex` lines 460–481)**: The prefactor $q^{-\alpha x}$ (or $q^{-\alpha w}$) and the complex-power addition law $[m + x : q^\alpha] = q^{\alpha x}[m : q^\alpha] + [x : q^\alpha]$ carry the explicit nonzero-base hypothesis $q \ne 0$ (and for Section 4 one-variable $s$-regularity, either $q \ne 0$ or $w = 0$).
- **Eq. (3.2) (`main.tex` lines 270–274, 288–291)**: The source writes $0 \le x < 1$, where at $x = 0$ the $n = 0$ summand $2(-1)^0/(0 + x)^s$ is singular for $\mathrm{Re}(s) > 0$; `ClassicalGenocchiZeta.lean` formalizes $\zeta_G(s, x)$ on the natural non-singular interval $x \in (0, 1]$ (where $\zeta_G(-n, x) = G_{n+1}(x)/(n + 1)$ holds for all $n \in \mathbb{N}$).
- **Weighted $q$-Hurwitz-Zeta (`main.tex` lines 295–298)**: Entireness and termwise differentiation of $\widetilde{\zeta}_{G,q}(s, x \mid \alpha)$ include the non-vanishing denominator condition $\forall m \in \mathbb{N},\, [m + x : q^\alpha] \ne 0$ (which is shown to hold automatically for all real $x > 0$ in `weightedQInt_nat_add_ne_zero_of_ofReal_pos`).

## Source & Attribution

- **Title**: *Analytic Continuation of weighted $q$-Genocchi numbers and polynomials*
- **Author(s)**: Serkan Aracı, Mehmet Acikgoz, and Aynur Gürsul
- **Source**: [https://arxiv.org/abs/1204.1996](https://arxiv.org/abs/1204.1996) (formalized version: `arXiv:1204.1996v2`, 2012-04-09; journal publication: *Commun. Korean Math. Soc.* 28 (2013), No. 3, pp. 457–462, DOI `10.4134/CKMS.2013.28.3.457`)
- **Copyright**: Copyright © 2012 Serkan Aracı, Mehmet Acikgoz, and Aynur Gürsul (retained by the original authors / copyright holders under CC BY 3.0).
- **Source Paper License**: [Creative Commons Attribution 3.0 Unported (CC BY 3.0)](https://creativecommons.org/licenses/by/3.0/) ([legal code](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 3.0 subject to its disclaimer of warranties and limitation of liability (Sections 5–6 of [CC BY 3.0](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1204_1996/**/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, identities, convergence/analyticity properties, and proofs were translated into Lean 4 declarations with machine-checked proofs (and statement discrepancies recorded with compiling counterexamples and repaired forms in `## Formalization Notes`). Original paper source files are not redistributed here. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Sections 1–4 of `arXiv:1204.1996v2`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) atop `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.NumberTheory.BernoulliPolynomial.{QGenocchi,EulerGenerating,LerchFourier}` and `PaperLib.NumberTheory.DirichletEta.SpecialValues`).

**Scope note on the paper's abstract**: The abstract of `arXiv:1204.1996v2` mentions a formula expressing $\widetilde{\zeta}_{G,q}(s \mid \alpha)$ in terms of nested series of $\widetilde{\zeta}_{G,q}(n \mid \alpha)$; no such nested-series derivation or formula appears in Sections 1–4 of the preprint itself, so the formalization covers all mathematical content present in Sections 1–4.

## Build

```bash
lake build Papers_arxiv_1204_1996
```

## Module Layout

| Module | Lines | Scope |
|:--- | ---: |:--- |
| [`QGenocchiPoly.lean`](Papers/arxiv_1204_1996/QGenocchiPoly.lean) | 1301 | Sections 1–2: complex/weighted $q$-integers $[x : q]$ and $[x : q^\alpha]$, generating function $\widetilde{T}_q^{(\alpha)}(x, t)$, weighted $q$-Genocchi polynomials and numbers, Fubini expansion & uniqueness, explicit binomial formula, binomial addition expansion, repaired alternating sums (Eqs. (2.6)–(2.10)), and counterexamples |
| [`ClassicalGenocchiZeta.lean`](Papers/arxiv_1204_1996/ClassicalGenocchiZeta.lean) | 1218 | Section 3 (classical part): $G_{n+1} = (n+1)E_n$ and Bernoulli duplication bridges, generating function on $\lVert t\rVert < \pi$, Hurwitz zeta value $\zeta(0, a) = 1/2 - a$ on $(0, 1]$, entire $\zeta_G(s, x)$ and $\zeta_G(s) = -2\eta(s)$, negative-integer interpolation, and counterexamples |
| [`WeightedQGenocchiZeta.lean`](Papers/arxiv_1204_1996/WeightedQGenocchiZeta.lean) | 1482 | Section 3 (weighted $q$ part): entire $\widetilde{\zeta}_{G,q}(s, x \mid \alpha)$, $\widetilde{\zeta}_{G,q}(s \mid \alpha)$, and $\widetilde{G}_q(s : \alpha)$, negative-integer interpolation ($n \ne 1$), repaired derivative functional equations, asymptotic limit $-q^2[2 : q^{-1}]$ under $\inf_{m \ge 2}\lVert [m : q^\alpha]\rVert > 1$, and $q = -1/2$ divergence counterexample |
| [`AnalyticContinuationPoly.lean`](Papers/arxiv_1204_1996/AnalyticContinuationPoly.lean) | 808 | Section 4: piecewise-analytic continuation $\widetilde{G}_q(s, w : \alpha)$ for $s \in \mathbb{R}$, $w \in \mathbb{C}$, shifted-index sum, integer-point comparison with $\widetilde{G}_{n,q}(w \mid \alpha)$, $w = 0$ reduction, real-analyticity/$C^\infty$/differentiability on $(m, m+1)$, continuity across integers on $[0, \infty) \times \mathbb{C}$, and deformation continuity on $[1, 2] \times [-1/2, 1/2]$ |

## Source-to-Lean Correspondence

| Source Location (`arXiv:1204.1996v2`) | Paper Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`main.tex` L117–121) | Complex $q$-integer $[x : q]$ & weighted $q$-integer $[x : q^\alpha]$ | `QGenocchiPoly.lean`: `Papers.arxiv_1204_1996.qInt`, `Papers.arxiv_1204_1996.weightedQInt`, `Papers.arxiv_1204_1996.weightedQInt_add_of_norm_lt_one`, `Papers.arxiv_1204_1996.weightedQInt_ne_zero_of_pos`, `Papers.arxiv_1204_1996.norm_weightedQInt_nat_add_le` |
| Section 2, Eqs. (2.1), (2.4)–(2.5) (L150–192) | Generating function $\widetilde{T}_q^{(\alpha)}(x, t)$ & weighted $q$-Genocchi polynomials/numbers | `QGenocchiPoly.lean`: `Papers.arxiv_1204_1996.weightedQGenocchiGenFun`, `Papers.arxiv_1204_1996.weightedQGenocchiPoly`, `Papers.arxiv_1204_1996.weightedQGenocchiNum`, `Papers.arxiv_1204_1996.hasSum_weightedQGenocchiPoly_genFun`, `Papers.arxiv_1204_1996.hasSum_weightedQGenocchiPoly_genFun_zero_weight`, `Papers.arxiv_1204_1996.eq_weightedQGenocchiPoly_of_hasSum_genFun`, `Papers.arxiv_1204_1996.weightedQGenocchiGenFun_eq_mul_zero` |
| Section 2, Eq. (2.2) (L160–165) | Explicit binomial formula for $\widetilde{G}_{n+1,q}(x \mid \alpha)/(n+1)$ | `QGenocchiPoly.lean`: `Papers.arxiv_1204_1996.weightedQGenocchiPoly_succ_div_eq_binomial_sum`, `Papers.arxiv_1204_1996.weightedQGenocchiNum_succ_div_eq_binomial_sum`, `Papers.arxiv_1204_1996.weightedQGenocchiNum_two_alpha_one` |
| Section 2, Eqs. (2.3), (2.8) (L169–173, 224–228) | Binomial addition expansion for $\widetilde{G}_{n,q}(x \mid \alpha)$ | `QGenocchiPoly.lean`: `Papers.arxiv_1204_1996.weightedQGenocchiPoly_eq_sum_choose`, `Papers.arxiv_1204_1996.weightedQGenocchiPoly_natCast_eq_sum_choose` |
| Section 2, Eqs. (2.6)–(2.7), (2.9)–(2.10) (L197–249) | Alternating $q$-power sums & expanded forms (repaired + counterexamples) | `QGenocchiPoly.lean`: `Papers.arxiv_1204_1996.weightedQGenocchi_alternating_sum`, `Papers.arxiv_1204_1996.weightedQGenocchi_alternating_sum_even`, `Papers.arxiv_1204_1996.weightedQGenocchi_alternating_sum_odd`, `Papers.arxiv_1204_1996.weightedQGenocchi_expanded_sum_even`, `Papers.arxiv_1204_1996.weightedQGenocchi_expanded_sum_odd`, `Papers.arxiv_1204_1996.printed_eq6_counterexample`, `Papers.arxiv_1204_1996.printed_eq7_counterexample`, `Papers.arxiv_1204_1996.printed_eq9_counterexample`, `Papers.arxiv_1204_1996.printed_eq10_counterexample` |
| Section 3, Eq. (3.1) (L253–258) | Classical Genocchi generating function | `ClassicalGenocchiZeta.lean`: `Papers.arxiv_1204_1996.genocchi_succ_eq_mul_euler`, `Papers.arxiv_1204_1996.aeval_genocchi_eq_two_pow_mul_bernoulli_sub`, `Papers.arxiv_1204_1996.hasSum_genocchi_generating` |
| Section 3, Eq. (3.2) & L288–291 | Classical Hurwitz Genocchi-Zeta function $\zeta_G(s, x)$ & $\zeta_G(-n, x) = G_{n+1}(x)/(n+1)$ | `ClassicalGenocchiZeta.lean`: `Papers.arxiv_1204_1996.hurwitzZeta_zero_of_mem_Ioc`, `Papers.arxiv_1204_1996.genocchiHurwitzZeta`, `Papers.arxiv_1204_1996.differentiable_genocchiHurwitzZeta`, `Papers.arxiv_1204_1996.analyticOnNhd_genocchiHurwitzZeta`, `Papers.arxiv_1204_1996.hasSum_genocchiHurwitzZeta_of_one_lt_re`, `Papers.arxiv_1204_1996.tendsto_sum_genocchiHurwitzZeta_of_re_pos`, `Papers.arxiv_1204_1996.genocchiHurwitzZeta_neg_nat` |
| Section 3, Eq. (3.3) & L284–286 | Repaired classical Genocchi-Zeta function $\zeta_G(s) = -2\eta(s)$ & counterexamples | `ClassicalGenocchiZeta.lean`: `Papers.arxiv_1204_1996.genocchiZeta`, `Papers.arxiv_1204_1996.differentiable_genocchiZeta`, `Papers.arxiv_1204_1996.hasSum_genocchiZeta_of_one_lt_re`, `Papers.arxiv_1204_1996.genocchiZeta_neg_nat`, `Papers.arxiv_1204_1996.neg_dirichletEta_neg_one_ne_genocchi`, `Papers.arxiv_1204_1996.genocchiZeta_zero_ne_genocchi` |
| Section 3, L293–316 | Weighted $q$-Genocchi Hurwitz-Zeta $\widetilde{\zeta}_{G,q}(s, x \mid \alpha)$ & Zeta $\widetilde{\zeta}_{G,q}(s \mid \alpha)$ | `WeightedQGenocchiZeta.lean`: `Papers.arxiv_1204_1996.weightedQGenocchiHurwitzZeta`, `Papers.arxiv_1204_1996.differentiable_weightedQGenocchiHurwitzZeta`, `Papers.arxiv_1204_1996.weightedQGenocchiHurwitzZeta_neg_nat`, `Papers.arxiv_1204_1996.weightedQGenocchiZeta`, `Papers.arxiv_1204_1996.differentiable_weightedQGenocchiZeta`, `Papers.arxiv_1204_1996.weightedQGenocchiZeta_neg_nat`, `Papers.arxiv_1204_1996.weightedQGenocchiZeta_zero_ne_genocchi` |
| Section 3, L318–402 | Analytic continuation $\widetilde{G}_q(s : \alpha)$, functional equations, repaired derivative identity | `WeightedQGenocchiZeta.lean`: `Papers.arxiv_1204_1996.weightedQGenocchiCont`, `Papers.arxiv_1204_1996.weightedQGenocchiCont_natCast`, `Papers.arxiv_1204_1996.weightedQGenocchiCont_one_ne_num_one`, `Papers.arxiv_1204_1996.differentiable_weightedQGenocchiCont`, `Papers.arxiv_1204_1996.weightedQGenocchiCont_add_one_div`, `Papers.arxiv_1204_1996.weightedQGenocchiCont_one_sub_div`, `Papers.arxiv_1204_1996.weightedQGenocchiCont_one_sub_nat_div`, `Papers.arxiv_1204_1996.hasDerivAt_weightedQGenocchiCont_add_one`, `Papers.arxiv_1204_1996.deriv_weightedQGenocchiCont_add_one_div`, `Papers.arxiv_1204_1996.deriv_weightedQGenocchiCont_two_mul_add_one_div`, `Papers.arxiv_1204_1996.printed_deriv_eq_counterexample_zero`, `Papers.arxiv_1204_1996.printed_deriv_eq_counterexample_two` |
| Section 3, L404–426 | Asymptotic limit $\lim_{n\to\infty} \widetilde{\zeta}_{G,q}(n \mid \alpha) = -q^2[2 : q^{-1}]$ & $q = -1/2$ counterexample | `WeightedQGenocchiZeta.lean`: `Papers.arxiv_1204_1996.exists_norm_weightedQInt_ge_of_pos`, `Papers.arxiv_1204_1996.exists_norm_weightedQInt_ge_of_forall_one_lt`, `Papers.arxiv_1204_1996.tendsto_weightedQGenocchiZeta_natCast`, `Papers.arxiv_1204_1996.tendsto_weightedQGenocchiCont_one_sub_div`, `Papers.arxiv_1204_1996.tendsto_weightedQGenocchiZeta_natCast_of_nonneg`, `Papers.arxiv_1204_1996.tendsto_norm_weightedQGenocchiCont_neg_add_one_atTop`, `Papers.arxiv_1204_1996.not_tendsto_weightedQGenocchiZeta_neg_half` |
| Section 4, L431–473 | Shifted continuation $\widetilde{G}_q(s, w : \alpha)$ & Section 4 line-454 counterexample | `AnalyticContinuationPoly.lean`: `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont`, `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_eq_shifted`, `Papers.arxiv_1204_1996.weightedQGenocchiCont_ne_weightedQGenocchiZeta_neg` |
| Section 4, L475–482 | Integer-point discrepancy, $w = 0$ specialization, interval analyticity, continuity across integers, deformation continuity on $[1, 2] \times [-1/2, 1/2]$ | `AnalyticContinuationPoly.lean`: `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_natCast`, `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_natCast_add`, `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_natCast_eq`, `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_one_ne_poly`, `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_two_ne_poly`, `Papers.arxiv_1204_1996.weightedQGenocchiPolyCont_at_zero_arg`, `Papers.arxiv_1204_1996.analyticOnNhd_weightedQGenocchiPolyCont_Ioo`, `Papers.arxiv_1204_1996.contDiffOn_weightedQGenocchiPolyCont_Ioo`, `Papers.arxiv_1204_1996.differentiableOn_weightedQGenocchiPolyCont_Ioo`, `Papers.arxiv_1204_1996.continuousOn_weightedQGenocchiPolyCont_Ici`, `Papers.arxiv_1204_1996.continuousOn_weightedQGenocchiPolyCont_prod`, `Papers.arxiv_1204_1996.continuousOn_weightedQGenocchiPolyCont_deform` |

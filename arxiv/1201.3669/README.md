# Weighted $q$-Bernstein Polynomials and Modified $(\alpha, \beta)$-Weighted $q$-Genocchi Numbers (`arXiv:1201.3669v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below document mathematical discrepancies in `main.tex` (`arXiv:1201.3669v2`, dated January 20, 2012; equation numbers follow the compiled `\numberwithin{equation}{section}` numbering) under the paper's own standing assumptions ($p$ an odd prime, $\lVert q - 1 \rVert_p < 1$, $\alpha, \beta \in \mathbb{N}$). Every discrepancy is accompanied by a compiling counterexample in $\mathbb{Q}_3$ in [ErrataWitnesses.lean](Papers/arxiv_1201_3669/ErrataWitnesses.lean) and an amended statement proved in [GenocchiIdentities.lean](Papers/arxiv_1201_3669/GenocchiIdentities.lean) or [BernsteinIntegrals.lean](Papers/arxiv_1201_3669/BernsteinIntegrals.lean).

---

### 1. Non-convergence of the formal series on the third line of Equation (1.3)

- **Source location**: Section 1, Equation (1.3), third line (`main.tex`, lines 272–273).
- **Statement in source**:
  $$\frac{g_{n+1,q}^{(\alpha,\beta)}(x)}{n+1} = [2]_{q^\beta} \sum_{m=0}^\infty (-1)^m [m+x]_{q^\alpha}^n.$$
- **Note**: For $\lVert q - 1 \rVert_p < 1$, the sequence $(-1)^m [m + x]_{q^\alpha}^n$ does not converge to $0$ in $\mathbb{Q}_p$ (or $\mathbb{C}_p$) as $m \to \infty$, so the infinite series diverges in the $p$-adic topology (it is a formal generating-function identity rather than a $p$-adically convergent series). For example, at $p = 3$, $q = 4$, $\alpha = \beta = 1$, $x = 0$, the $m$-th term has constant $3$-adic norm $\lVert 5(-1)^m \rVert_3 = 1$ for $n = 0$, and along $m_k = 3^k + 1$ has $3$-adic norm $1$ for all sufficiently large $k$ when $n = 1$.
- **Lean counterexamples**: `Papers.arxiv_1201_3669.not_summable_eq_three_series_zero` and `Papers.arxiv_1201_3669.not_summable_eq_three_series_one` in [ErrataWitnesses.lean](Papers/arxiv_1201_3669/ErrataWitnesses.lean).
- **Formalized statement**: The fermionic $p$-adic $q$-integral definition on line 1 of eq. (1.3) (`modifiedQGenocchiPoly_succ_eq_fermionicIntegral`) and the closed finite binomial sum on line 2 of eq. (1.3) (`modifiedQGenocchiPoly_succ_eq_sum`, valid whenever $q^\alpha \ne 1$) both hold unconditionally on $\mathbb{Z}_p$ in [GenocchiDefs.lean](Papers/arxiv_1201_3669/GenocchiDefs.lean).

---

### 2. Boundary term at $n = 1$ and extraneous $q^{-\alpha}$ factor in Theorem 4

- **Source location**: Section 2, Theorem 4 (`main.tex`, lines 433–444).
- **Statement in source**: For all $n \in \mathbb{N}$ ($n \ge 1$),
  $$g_{n,q}^{(\alpha,\beta)}(2) = n [2]_{q^\beta} + \frac{g_{n,q}^{(\alpha,\beta)}}{q^\alpha}.$$
- **Note**: Expanding $q^{2\alpha} g_{n,q}^{(\alpha,\beta)}(2) = \bigl(q^\alpha(q^\alpha g_q^{(\alpha,\beta)} + 1) + 1\bigr)^n$ via Theorem 3 gives
  $$q^{2\alpha} g_{n,q}^{(\alpha,\beta)}(2) = n q^{2\alpha} [2]_{q^\beta} + q^{2\alpha} g_{n,q}^{(\alpha,\beta)} \quad (n > 1),$$
  with an extra Kronecker-delta term $-q^{2\alpha} [2]_{q^\beta}$ when $n = 1$ (since $-q^{2\alpha} \cdot q^{-\alpha}(q^\alpha g_q^{(\alpha,\beta)} + 1)^1 = q^{2\alpha} g_{1,q}^{(\alpha,\beta)} - q^{2\alpha}[2]_{q^\beta}$ by Theorem 3). Dividing by $q^{2\alpha}$ yields $g_{n,q}^{(\alpha,\beta)}(2) = n[2]_{q^\beta} + g_{n,q}^{(\alpha,\beta)}$ for $n > 1$, while $g_{1,q}^{(\alpha,\beta)}(2) = g_{1,q}^{(\alpha,\beta)} = \frac{1}{2}[2]_{q^\beta}$ at $n = 1$ (without the $q^{-\alpha}$ denominator). At $p = 3$, $q = 4$, $\alpha = \beta = 1$:
  - at $n = 1$, $g_{1,4}^{(1,1)}(2) = 5/2 \ne 45/8 = 1 \cdot [2]_4 + g_{1,4}^{(1,1)} / 4$;
  - at $n = 2$, $g_{2,4}^{(1,1)}(2) = 9 \ne 39/4 = 2 \cdot [2]_4 + g_{2,4}^{(1,1)} / 4$.
- **Lean counterexamples**: `Papers.arxiv_1201_3669.erratum_thm4_counterexample_one` and `Papers.arxiv_1201_3669.erratum_thm4_counterexample_two` in [ErrataWitnesses.lean](Papers/arxiv_1201_3669/ErrataWitnesses.lean).
- **Amended theorems**: `Papers.arxiv_1201_3669.modifiedQGenocchiPoly_zero_two`, `Papers.arxiv_1201_3669.modifiedQGenocchiPoly_one_two`, and `Papers.arxiv_1201_3669.modifiedQGenocchiPoly_two_of_one_lt` in [GenocchiIdentities.lean](Papers/arxiv_1201_3669/GenocchiIdentities.lean).

---

### 3. Boundary case $n = 0$ and $q^{\alpha - \beta}$ vs. $q^\beta$ in Equation (2.5) and Corollary 1

- **Source location**: Section 2, Equation (2.5) and Corollary 1 (`main.tex`, lines 490–521).
- **Statement in source**: For $n, \alpha \in \mathbb{N}^* = \mathbb{N} \cup \{0\}$,
  $$\int_{\mathbb{Z}_p} q^{-\beta\xi}[1-\xi]_{q^{-\alpha}}^n\,\mathrm{d}\mu_{-q^\beta}(\xi) = [2]_{q^\beta} + q^{\alpha-\beta}\frac{g_{n+1,q^{-1}}^{(\alpha,\beta)}}{n+1}.$$
- **Note**: Combining Theorem 5 ($(n + 1) q^{-\beta} I_{-q^\beta}(q^{-\beta\xi}[1-\xi]_{q^{-\alpha}}^n) = g_{n+1,q^{-1}}^{(\alpha,\beta)}(2)$) with the corrected Theorem 4 at $q^{-1}$ gives
  $$(n + 1) q^{-\beta} \int_{\mathbb{Z}_p} q^{-\beta\xi}[1-\xi]_{q^{-\alpha}}^n\,\mathrm{d}\mu_{-q^\beta}(\xi) = (n + 1)[2]_{q^{-\beta}} + g_{n+1,q^{-1}}^{(\alpha,\beta)} = (n + 1) q^{-\beta} [2]_{q^\beta} + g_{n+1,q^{-1}}^{(\alpha,\beta)}$$
  for $n \ge 1$ (since $[2]_{q^{-\beta}} = 1 + q^{-\beta} = q^{-\beta}(1 + q^\beta) = q^{-\beta}[2]_{q^\beta}$). Multiplying by $q^\beta / (n + 1)$ yields the coefficient $q^\beta$ (not $q^{\alpha - \beta}$) in front of $g_{n+1,q^{-1}}^{(\alpha,\beta)} / (n + 1)$ for $n \ge 1$, while for $n = 0$ the integral equals $[2]_{q^\beta} / 2$. At $p = 3$, $q = 4$, $\alpha = \beta = 1$:
  - at $n = 0$, LHS $= 5/2 \ne 45/8 =$ paper RHS (since $[2]_4 = 5$ and $g_{1,4^{-1}}^{(1,1)} = [2]_{4^{-1}} / 2 = 5/8$);
  - at $n = 1$, LHS $= 3 \ne 9/2 =$ paper RHS.
- **Lean counterexamples**: `Papers.arxiv_1201_3669.erratum_cor1_counterexample_zero` and `Papers.arxiv_1201_3669.erratum_cor1_counterexample_one` in [ErrataWitnesses.lean](Papers/arxiv_1201_3669/ErrataWitnesses.lean).
- **Amended theorems**: `Papers.arxiv_1201_3669.fermionicQIntegral_padicQBracket_inv_one_sub_zero` and `Papers.arxiv_1201_3669.fermionicQIntegral_padicQBracket_inv_one_sub_of_pos` in [GenocchiIdentities.lean](Papers/arxiv_1201_3669/GenocchiIdentities.lean).

---

### 4. Inherited factor $q^{\alpha - \beta}$ in place of $q^\beta$ in Equation (3.3) and Theorem 6

- **Source location**: Section 3, Equation (3.3) and Theorem 6 (`main.tex`, lines 594–652).
- **Statement in source**: Both eq. (3.3) and Theorem 6 apply Corollary 1 termwise for $k < n$ (so every exponent $n - l \ge 1$), inheriting $q^{\alpha - \beta}$ in place of $q^\beta$ in front of $g_{n-l+1,q^{-1}}^{(\alpha,\beta)} / (n - l + 1)$.
- **Note**: Substituting the amended Corollary 1 ($n - l \ge 1$ for $0 \le l \le k < n$) replaces $q^{\alpha - \beta}$ by $q^\beta$. At $p = 3$, $q = 4$, $\alpha = \beta = 1$, $n = 1$, $k = 0$, both eq. (3.3) and Theorem 6 evaluate LHS $= 3 \ne 9/2 =$ paper RHS.
- **Lean counterexamples**: `Papers.arxiv_1201_3669.erratum_eq11_counterexample` and `Papers.arxiv_1201_3669.erratum_thm6_counterexample` in [ErrataWitnesses.lean](Papers/arxiv_1201_3669/ErrataWitnesses.lean).
- **Amended theorems**: `Papers.arxiv_1201_3669.fermionicQIntegral_padicWeightedQBernstein_repaired` and `Papers.arxiv_1201_3669.sum_choose_modifiedQGenocchi_repaired` in [BernsteinIntegrals.lean](Papers/arxiv_1201_3669/BernsteinIntegrals.lean).

---

### 5. Inherited factor $q^{\alpha - \beta}$ in place of $q^\beta$ and Bernstein-index bounds in Theorem 7 and Corollary 2

- **Source location**: Section 3, Theorem 7, Equation (3.5), and Corollary 2 (`main.tex`, lines 698–777).
- **Statement in source**: Both Theorem 7 and Corollary 2 apply Corollary 1 to $[1-\xi]_{q^{-\alpha}}^{n_1 + n_2 - l}$ under $n_1 + n_2 > 2k$, inheriting $q^{\alpha - \beta}$ in place of $q^\beta$ in front of $g_{n_1+n_2-l+1,q^{-1}}^{(\alpha,\beta)} / (n_1 + n_2 - l + 1)$.
- **Note**: Under $n_1 + n_2 > 2k$ and $0 \le l \le 2k$, the exponent $n_1 + n_2 - l \ge 1$, so Corollary 1 supplies $q^\beta$ rather than $q^{\alpha - \beta}$. At $p = 3$, $q = 4$, $\alpha = \beta = 1$, $n_1 = n_2 = 1$, $k = 0$, $q^\beta = 4 \ne 1 = q^{\alpha - \beta}$ while $g_{3,4^{-1}}^{(1,1)} = -18/17 \ne 0$. In addition, Theorem 7 and eq. (3.5) assume the canonical Bernstein-polynomial index bounds $k \le n_1$ and $k \le n_2$ so that the degrees $n_1 - k$ and $n_2 - k$ in $B_{k,n_1}^{(\alpha)}$ and $B_{k,n_2}^{(\alpha)}$ are non-negative without `Nat.sub` truncation, while the purely combinatorial sum identity in Corollary 2 (`sum_choose_modifiedQGenocchi_mul_repaired`) holds under $2k < n_1 + n_2$ alone.
- **Lean counterexamples**: `Papers.arxiv_1201_3669.erratum_thm7_counterexample` and `Papers.arxiv_1201_3669.erratum_cor2_counterexample` in [ErrataWitnesses.lean](Papers/arxiv_1201_3669/ErrataWitnesses.lean).
- **Amended theorems**: `Papers.arxiv_1201_3669.fermionicQIntegral_padicWeightedQBernstein_mul_repaired` and `Papers.arxiv_1201_3669.sum_choose_modifiedQGenocchi_mul_repaired` in [BernsteinIntegrals.lean](Papers/arxiv_1201_3669/BernsteinIntegrals.lean).

---

### 6. Measure symbol $\mathrm{d}\mu_{-q}$, factor $q^{\alpha - \beta}$, and index bounds in Theorem 8 and Corollary 3

- **Source location**: Section 3, Theorem 8, Equation (3.6), and Corollary 3 (`main.tex`, lines 844–937).
- **Statement in source**: Theorem 8 writes the integrating measure on the left-hand side as $\mathrm{d}\mu_{-q}(\xi)$ instead of $\mathrm{d}\mu_{-q^\beta}(\xi)$, and both Theorem 8 and Corollary 3 inherit $q^{\alpha - \beta}$ in place of $q^\beta$ from Corollary 1.
- **Note**:
  1. The derivation immediately preceding Theorem 8 (`main.tex`, lines 815–831) and eq. (3.6) (`main.tex`, line 891) both integrate with respect to $\mathrm{d}\mu_{-q^\beta}(\xi)$. At $p = 3$, $q = 4$, $\alpha = 1$, $\beta = 2$, $s = 2$, $n_1 = n_2 = 1$, $k = 0$, the integral with $\mathrm{d}\mu_{-q}(\xi)$ equals $5$, whereas the integral with $\mathrm{d}\mu_{-q^\beta}(\xi)$ equals $61/5$.
  2. Even after restoring $\mathrm{d}\mu_{-q^\beta}(\xi)$, Corollary 1 for $n_1 + \cdots + n_s - l \ge 1$ yields the factor $q^\beta$ in place of $q^{\alpha - \beta}$ in both Theorem 8 and Corollary 3 (as witnessed at $p = 3$, $q = 4$, $\alpha = \beta = 1$, $s = 2$, $n_1 = n_2 = 1$, $k = 0$).
  3. Theorem 8, eq. (3.6), and Corollary 3 include the Bernstein-polynomial index bound $\forall i,\, k \le n_i$ (required both for the individual Bernstein degrees $n_i - k$ and to ensure $\sum_{i=1}^s (n_i - k) = \sum_{i=1}^s n_i - sk$ without `Nat.sub` truncation), and generalize $s \ge 2$ to arbitrary $s \in \mathbb{N}$ with $sk < \sum_{i=1}^s n_i$.
- **Lean counterexamples**: `Papers.arxiv_1201_3669.erratum_thm8_measure_mismatch`, `Papers.arxiv_1201_3669.erratum_thm8_weight_counterexample`, and `Papers.arxiv_1201_3669.erratum_cor3_counterexample` in [ErrataWitnesses.lean](Papers/arxiv_1201_3669/ErrataWitnesses.lean).
- **Amended theorems**: `Papers.arxiv_1201_3669.fermionicQIntegral_prod_padicWeightedQBernstein_repaired` and `Papers.arxiv_1201_3669.sum_choose_modifiedQGenocchi_prod_repaired` in [BernsteinIntegrals.lean](Papers/arxiv_1201_3669/BernsteinIntegrals.lean).

## Source & Attribution

- **Title**: *A note on the values of the weighted q-Bernstein polynomials and modified q-Genocchi numbers with weight alpha and beta via the p-adic q-integral on Zp*
- **Author(s)**: Serkan Araci, Mehmet Acikgoz
- **Copyright**: Copyright © 2012 Serkan Araci, Mehmet Acikgoz (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1201.3669 (`arXiv:1201.3669v2`); DOI: https://doi.org/10.1186/s13662-015-0369-y; Advances in Difference Equations 2015 2015:30
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, equations, theorems, and corollaries in Sections 1–3 of `main.tex` (`arXiv:1201.3669v2`, dated January 20, 2012). Every result is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_1201_3669` over an arbitrary odd prime $p \ne 2$ and ultrametric complete normed field extension $K / \mathbb{Q}_p$ (and over $\mathbb{R}$ for the real weighted $q$-Bernstein limit).

Six mathematical discrepancies in the source preprint—concerning $p$-adic convergence of the formal series on the third line of eq. (1.3), boundary cases at $n = 0$ and $n = 1$, a missing factor of $q^\alpha$ or $q^{\beta - \alpha}$ in Theorem 4, Corollary 1, Theorem 6, Theorem 7, Corollary 2, Theorem 8, and Corollary 3, and a measure symbol $\mathrm{d}\mu_{-q}$ in place of $\mathrm{d}\mu_{-q^\beta}$ in Theorem 8—are amended in the main statements and accompanied by explicit compiling $3$-adic counterexamples in `## Formalization Notes` and [ErrataWitnesses.lean](Papers/arxiv_1201_3669/ErrataWitnesses.lean).

## Module & Section Correspondence

| Source Reference (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_1201_3669.*`) |
|:--- |:--- |:--- |
| Section 1, Eq. (1.1) (lines 216–226) | [GenocchiDefs.lean](Papers/arxiv_1201_3669/GenocchiDefs.lean) | `inv_qInt_neg_prime_pow`, `fermionicQSum_eq_inv_qInt` |
| Section 1, Eq. (1.2) & $q \to 1$ limit (lines 235–251) | [GenocchiDefs.lean](Papers/arxiv_1201_3669/GenocchiDefs.lean) | `weightedQBernsteinReal`, `weightedQBernsteinReal_one_left`, `tendsto_weightedQBernsteinReal_one` |
| Section 1, Eq. (1.3) (lines 260–278) | [GenocchiDefs.lean](Papers/arxiv_1201_3669/GenocchiDefs.lean) | `modifiedQGenocchiPoly`, `modifiedQGenocchi`, `fermionicQIntegral_padicQPow_neg_mul_eq`, `modifiedQGenocchiPoly_succ_eq_sum`, `modifiedQGenocchiPoly_one_left` |
| Section 1, Eq. (1.4) (lines 292–297) | [GenocchiDefs.lean](Papers/arxiv_1201_3669/GenocchiDefs.lean) | `modifiedQGenocchi_zero`, `modifiedQGenocchiPoly_one_add_zero` |
| Section 2, Theorem 1 & Eqs. (2.1), (2.2) (lines 339–359) | [GenocchiIdentities.lean](Papers/arxiv_1201_3669/GenocchiIdentities.lean) | `modifiedQGenocchiUmbralEval`, `modifiedQGenocchiPoly_eq_sum`, `modifiedQGenocchiPoly_eq_umbral` |
| Section 2, Theorem 2 & Eq. (2.3) (lines 383–391) | [GenocchiIdentities.lean](Papers/arxiv_1201_3669/GenocchiIdentities.lean) | `modifiedQGenocchiPoly_inv_one_sub` |
| Section 2, Theorem 3 (lines 396–406) | [GenocchiIdentities.lean](Papers/arxiv_1201_3669/GenocchiIdentities.lean) | `modifiedQGenocchi_umbral_recurrence`, `modifiedQGenocchi_umbral_recurrence_poly` |
| Section 2, Theorem 4 (repaired, lines 433–444) | [GenocchiIdentities.lean](Papers/arxiv_1201_3669/GenocchiIdentities.lean) | `modifiedQGenocchiPoly_zero_two`, `modifiedQGenocchiPoly_one_two`, `modifiedQGenocchiPoly_two_of_one_lt` |
| Section 2, Theorem 5 & Eq. (2.4) (lines 469–482) | [GenocchiIdentities.lean](Papers/arxiv_1201_3669/GenocchiIdentities.lean) | `fermionicQIntegral_padicQBracket_inv_one_sub_eq` |
| Section 2, Eq. (2.5) & Corollary 1 (repaired, lines 490–521) | [GenocchiIdentities.lean](Papers/arxiv_1201_3669/GenocchiIdentities.lean) | `fermionicQIntegral_padicQBracket_inv_one_sub_zero`, `fermionicQIntegral_padicQBracket_inv_one_sub_of_pos` |
| Section 3, Eqs. (3.1)–(3.2) (lines 536–553) | [BernsteinIntegrals.lean](Papers/arxiv_1201_3669/BernsteinIntegrals.lean) | `padicWeightedQBernstein`, `padicWeightedQBernsteinMap`, `padicWeightedQBernstein_one_left`, `padicWeightedQBernstein_symm` |
| Section 3, Eqs. (3.3) (repaired), (3.4) & Theorem 6 (repaired, lines 594–652) | [BernsteinIntegrals.lean](Papers/arxiv_1201_3669/BernsteinIntegrals.lean) | `fermionicQIntegral_padicWeightedQBernstein_eq_sum`, `fermionicQIntegral_padicWeightedQBernstein_repaired`, `sum_choose_modifiedQGenocchi_repaired` |
| Section 3, Theorem 7 (repaired), Eq. (3.5) & Corollary 2 (repaired, lines 698–777) | [BernsteinIntegrals.lean](Papers/arxiv_1201_3669/BernsteinIntegrals.lean) | `fermionicQIntegral_padicWeightedQBernstein_mul_eq_sum`, `fermionicQIntegral_padicWeightedQBernstein_mul_repaired`, `sum_choose_modifiedQGenocchi_mul_repaired` |
| Section 3, Theorem 8 (repaired), Eq. (3.6) & Corollary 3 (repaired, lines 844–937) | [BernsteinIntegrals.lean](Papers/arxiv_1201_3669/BernsteinIntegrals.lean) | `fermionicQIntegral_prod_padicWeightedQBernstein_eq_sum`, `fermionicQIntegral_prod_padicWeightedQBernstein_repaired`, `sum_choose_modifiedQGenocchi_prod_repaired` |
| Non-vacuity & formalization notes witnesses | [ErrataWitnesses.lean](Papers/arxiv_1201_3669/ErrataWitnesses.lean) | `nonvacuity_joint_intended_domain_padic_three`, `nonvacuity_joint_intended_domain_complex_padic_three`, `not_summable_eq_three_series_zero`, `erratum_*` |

# A Finite Reflection Formula For A Polynomial Approximation To The Riemann Zeta Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stephen Crowley, *A Finite Reflection Formula For A Polynomial
Approximation To The Riemann Zeta Function* (`arXiv:1210.7357`).

## Source & Attribution

- **Title**: *A Finite Reflection Formula For A Polynomial Approximation To The Riemann Zeta Function*
- **Author(s)**: Stephen Crowley
- **Copyright**: Copyright © 2012 Stephen Crowley (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1210.7357 (`arXiv:1210.7357v1`); arXiv math.NT
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, algebraic identities, integral evaluations, polynomial
tables ($n = 2 \ldots 12$), residue formulas, asymptotic limits, reflection symmetries, and the
residue sign change between $N = 176$ and $N = 177$ from `HarmonicSawtoothFiniteReflection.tex`
(`arXiv:1210.7357`), using only standard Lean axioms. Four minor source discrepancies (in
Equations (1)/(3), (21), (22), and (26)) are formally documented with counterexamples and sharp
repaired statements in [Formalization Notes](#formalization-notes); in Equation (14) the typographical variable
$\Psi(n + 2)$ is read as $\Psi(N + 2)$. Figures 1–6 in the preprint are illustrative plots of the
formalized functions.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_1210_7357.lean` | Root export module for `Papers.arxiv_1210_7357` |
| `Papers/arxiv_1210_7357/Defs.lean` | Core definitions ($w(x)$, $\zeta_w(N; s)$, $\zeta_w(s)$, $\mathrm{Ei}_1$, $\chi(N; s)$, $a(N), b(N), c(N)$, $\nu(s)$) and master algebraic identities |
| `Papers/arxiv_1210_7357/MellinAndZeta.lean` | Mellin representation of $\zeta(s)$ (Eq. (1)), polygamma form (Eq. (2) line 3), convergence on $\operatorname{Re}(s) > 0, s \ne 1$ (Eq. (3)), zeros at $-1, 0$ (Eq. (4)), integer limits (Eq. (23)), and Erratum 1 counterexamples |
| `Papers/arxiv_1210_7357/IntegralsAndBernoulli.lean` | Logarithmic integral (Eq. (5)), integral over $[-1, 0]$ (Eq. (6)), polynomial table ($n = 2 \ldots 12$), critical-strip integral and $\mathrm{Ei}_1$ limit (Eqs. (7)–(9)), integer formulas for $\chi(N; n)$ (Eq. (21)), Bernoulli-number expansion (Eq. (22)), and Errata 2–3 counterexamples |
| `Papers/arxiv_1210_7357/ResidueFormulas.lean` | Complex residues $\operatorname{Res}_{s=0}(\chi(N; s)) = -\operatorname{Res}_{s=1}(\chi(N; s)^{-1})$ (Eq. (14)), $\operatorname{Res}_{s=2}(\chi(N; s)^{-1})$ (Eq. (16)), and vanishing limit as $N \to \infty$ (Eq. (17)) |
| `Papers/arxiv_1210_7357/ResidueAsymptotics.lean` | Limit $\lim_{N \to \infty} \operatorname{Res}_{s=0}(\chi(N; s)) = 1$ (Eq. (15)) and certified sign change $\operatorname{Res}_{s=0}(\chi(176; s)) < 0 < \operatorname{Res}_{s=0}(\chi(177; s))$ |
| `Papers/arxiv_1210_7357/ReflectionAndLimits.lean` | Reflection identities (Eqs. (10)–(12)), special-point limits at $0, \tfrac{1}{2}, 1, 2$ (Eq. (18)), unit modulus on $\operatorname{Re}(s) = \tfrac{1}{2}$ and conjugate symmetry (Eqs. (19)–(20)), successive-quotient limit at $s = 1$ (Eq. (24)), convergence to $\nu(s)$ (Eq. (25)), residues of $\nu(s)$ (Eq. (26)), and Erratum 4 counterexample |

## Main Formalized Results

- **Eq. (1)**: `Papers.arxiv_1210_7357.mellin_harmonicSawtooth_eq_riemannZeta`,
  `Papers.arxiv_1210_7357.zetaWInf_eq_riemannZeta`,
  `Papers.arxiv_1210_7357.integral_harmonicSawtooth_eq_tsum`,
  `Papers.arxiv_1210_7357.integral_sawtooth_subinterval`
- **Eqs. (2)–(4)**: `Papers.arxiv_1210_7357.zetaW_eq_alt`,
  `Papers.arxiv_1210_7357.zetaW_nat_eq_polygamma`,
  `Papers.arxiv_1210_7357.tendsto_zetaW_atTop`,
  `Papers.arxiv_1210_7357.tendsto_zetaW_neg_one`,
  `Papers.arxiv_1210_7357.tendsto_zetaW_zero`
- **Eqs. (5)–(6) & Table ($n = 2 \ldots 12$)**:
  `Papers.arxiv_1210_7357.pvLogIntegral_eq_integral_exp_sub_one_div`,
  `Papers.arxiv_1210_7357.integral_zetaW_neg_one_zero`,
  `Papers.arxiv_1210_7357.zetaW_one_sub_nat`,
  `Papers.arxiv_1210_7357.zetaW_one_sub_two` through `Papers.arxiv_1210_7357.zetaW_one_sub_twelve`
- **Eqs. (7)–(9)**: `Papers.arxiv_1210_7357.integral_zetaW_critical_strip`,
  `Papers.arxiv_1210_7357.expIntegralEi1_ofReal_eq_expIntegralE1`,
  `Papers.arxiv_1210_7357.tendsto_expIntegralEi1_diff_critical_strip`
- **Eqs. (10)–(12)**: `Papers.arxiv_1210_7357.zetaW_one_sub_eq_chiW_mul`,
  `Papers.arxiv_1210_7357.chiW_eq_ratio_explicit`,
  `Papers.arxiv_1210_7357.chiW_one_sub_eq_inv`
- **Eqs. (13)–(17) & Sign Change**:
  `Papers.arxiv_1210_7357.residue_chiW_zero_eq_expr`,
  `Papers.arxiv_1210_7357.residue_chiW_zero_eq_neg_residue_inv_one`,
  `Papers.arxiv_1210_7357.tendsto_residue_chiW_zero_one`,
  `Papers.arxiv_1210_7357.residue_chiW_zero_176_neg`,
  `Papers.arxiv_1210_7357.residue_chiW_zero_177_pos`,
  `Papers.arxiv_1210_7357.residue_chiW_inv_two`,
  `Papers.arxiv_1210_7357.tendsto_residue_chiW_inv_two`
- **Eqs. (18)–(20)**: `Papers.arxiv_1210_7357.tendsto_norm_chiW_zero`,
  `Papers.arxiv_1210_7357.tendsto_norm_iteratedDeriv_chiW_zero`,
  `Papers.arxiv_1210_7357.tendsto_chiW_half`,
  `Papers.arxiv_1210_7357.tendsto_chiW_one`,
  `Papers.arxiv_1210_7357.tendsto_chiW_two`,
  `Papers.arxiv_1210_7357.tendsto_deriv_chiW_one`,
  `Papers.arxiv_1210_7357.norm_chiW_critical_line`,
  `Papers.arxiv_1210_7357.chiW_add_mul_I_eq_conj_sub`
- **Eqs. (21)–(24)**: `Papers.arxiv_1210_7357.chiW_nat_eq_binom_polygamma`,
  `Papers.arxiv_1210_7357.chiW_nat_eq_repaired_sum_polygamma`,
  `Papers.arxiv_1210_7357.chiW_mul_zetaW_even_eq_bernoulli`,
  `Papers.arxiv_1210_7357.tendsto_zetaW_nat_N`,
  `Papers.arxiv_1210_7357.tendsto_zetaW_nat_n`,
  `Papers.arxiv_1210_7357.tendsto_chiW_succ_div_chiW_one`
- **Eqs. (25)–(26)**: `Papers.arxiv_1210_7357.tendsto_chiW_atTop_nuFn`,
  `Papers.arxiv_1210_7357.residue_nuFn_neg_even`,
  `Papers.arxiv_1210_7357.residue_nuFn_neg_even_eq_closed`,
  `Papers.arxiv_1210_7357.residue_nuFn_neg_odd`,
  `Papers.arxiv_1210_7357.residue_nuFn_zero`

## Formalization Notes

Source checked: `HarmonicSawtoothFiniteReflection.tex`
(`arXiv:1210.7357`, Stephen Crowley, *A Finite Reflection Formula For A Polynomial Approximation
To The Riemann Zeta Function*).

1. **Convergence domain of $\zeta_w(s)$ and $\lim_{N \to \infty} \zeta_w(N; s)$**
   (Equation (1), `HarmonicSawtoothFiniteReflection.tex:54`; Equation (3),
   `HarmonicSawtoothFiniteReflection.tex:87-88`, `arXiv:1210.7357`).
   - **Original claim**: $\zeta_w(s) = \zeta(s)$ and $\lim_{N \to \infty} \zeta_w(N; s) = \zeta(s)$
     for all $s$ with $-s \notin \mathbb{N}^*$.
   - **Counterexamples**: At $s = 0$ (which satisfies $-0 \notin \mathbb{N}^*$), every partial sum
     vanishes ($\zeta_w(N; 0) = 0$) and $\zeta_w(0) = 0 \ne -\tfrac{1}{2} = \zeta(0)$; at
     $s = -\tfrac{1}{2}$, $\operatorname{Re}(\zeta_w(N; -\tfrac{1}{2})) \to +\infty$ as
     $N \to \infty$, so $\zeta_w(N; -\tfrac{1}{2})$ does not converge. Formalized in
     `Papers.arxiv_1210_7357.zetaWInf_zero_ne_riemannZeta_zero`,
     `Papers.arxiv_1210_7357.not_tendsto_zetaW_zero_riemannZeta_zero`, and
     `Papers.arxiv_1210_7357.not_tendsto_zetaW_neg_half`.
   - **Repair**: Both identities hold on the sharp right half-plane $\operatorname{Re}(s) > 0$,
     $s \ne 1$, formalized in `Papers.arxiv_1210_7357.zetaWInf_eq_riemannZeta`,
     `Papers.arxiv_1210_7357.mellin_harmonicSawtooth_eq_riemannZeta`, and
     `Papers.arxiv_1210_7357.tendsto_zetaW_atTop`.

2. **Spurious leading minus sign in expanded numerator of $\chi(N; n)$**
   (Equation (21), line 3, `HarmonicSawtoothFiniteReflection.tex:322`, `arXiv:1210.7357`).
   - **Original claim**: The numerator $\zeta_w(N; 1 - n)$ is written as
     $-\sum_{m=1}^N \frac{1}{n}((n - 1) m^{n - 1} + m^n - (m + 1)^{n - 1} m)$.
   - **Counterexample**: At $N = 1, n = 3$, $\zeta_w(1; -2) = -\tfrac{1}{3}$, whereas the negated
     sum equals $+\tfrac{1}{3}$. Formalized in
     `Papers.arxiv_1210_7357.eq21_line3_sign_counterexample`.
   - **Repair**: Removing the extra leading minus sign restores equality for all $N \in \mathbb{N}$
     and integers $n \ge 2$, formalized in
     `Papers.arxiv_1210_7357.zetaW_one_sub_nat_eq_repaired_sum` and
     `Papers.arxiv_1210_7357.chiW_nat_eq_repaired_sum_polygamma`.

3. **Bernoulli-number index shift in $\chi(N; 2n)\,\zeta_w(N; 2n)$**
   (Equation (22), `HarmonicSawtoothFiniteReflection.tex:333-334`, `arXiv:1210.7357`).
   - **Original claim**: $\chi(N; 2n)\,\zeta_w(N; 2n) = B_{2n} (N + 1)^2 \frac{2n + 1}{2} + \ldots$.
   - **Counterexample**: For every $N \ge 1$, at $n = 1$ we have
     $\chi(N; 2)\,\zeta_w(N; 2) = \zeta_w(N; -1) = 0 \ne B_2 (N + 1)^2 \frac{3}{2}$; at $n = 2$
     we have $\chi(N; 4)\,\zeta_w(N; 4) = B_2 \frac{3}{2} (N + 1)^2 - \frac{1}{4}(N + 1)^3$, whose
     $(N + 1)^2$-coefficient $B_2 \frac{3}{2} = \frac{1}{4}$ differs from
     $B_4 \frac{5}{2} = -\frac{1}{12}$. Formalized in
     `Papers.arxiv_1210_7357.eq22_bernoulli_index_counterexample`.
   - **Repair**: For all $N \ge 1$ and $n \ge 2$, the $(N + 1)^2$-term of
     $\chi(N; 2n)\,\zeta_w(N; 2n)$ is $B_{2n - 2} (N + 1)^2 \frac{2n - 1}{2}$ (so
     $B_{2n} (N + 1)^2 \frac{2n + 1}{2}$ appears in $\chi(N; 2n + 2)\,\zeta_w(N; 2n + 2)$),
     formalized with all higher-order terms in
     `Papers.arxiv_1210_7357.chiW_mul_zetaW_even_eq_bernoulli`.

4. **Sign error in numerator of $\operatorname{Res}_{s = -n}(\nu(s))$ at negative even integers**
   (Equation (26), `HarmonicSawtoothFiniteReflection.tex:386`, `arXiv:1210.7357`).
   - **Original claim**: For even $n$, $\operatorname{Res}_{s = -n}(\nu(s)) = \zeta(1 - n) /
     \zeta'(-n)$.
   - **Counterexample**: At $n = 2$, $\operatorname{Res}_{s = -2}(\nu(s)) = \zeta(3) / \zeta'(-2)
     \ne \zeta(-1) / \zeta'(-2)$ because $\zeta(3) > 0 > -\tfrac{1}{12} = \zeta(-1)$ and
     $\zeta'(-2) \ne 0$. Formalized in `Papers.arxiv_1210_7357.eq26_counterexample_neg_two`.
     In addition, at $n = 0$ the pole of $\zeta(1 - s)$ at $s = 0$ yields
     $\operatorname{Res}_{s = 0}(\nu(s)) = 2$ (`Papers.arxiv_1210_7357.residue_nuFn_zero`).
   - **Repair**: For every positive even integer $n = 2k$ ($k \ge 1$),
     $\operatorname{Res}_{s = -2k}(\nu(s)) = \zeta(1 + 2k) / \zeta'(-2k) =
     (-1)^k \cdot 2 (2\pi)^{2k} / (2k)!$, while for every negative odd integer $-(2k + 1)$
     ($k \ge 0$), $\operatorname{Res}_{s = -(2k + 1)}(\nu(s)) = 0$. Formalized in
     `Papers.arxiv_1210_7357.residue_nuFn_neg_even`,
     `Papers.arxiv_1210_7357.residue_nuFn_neg_even_eq_closed`, and
     `Papers.arxiv_1210_7357.residue_nuFn_neg_odd`.

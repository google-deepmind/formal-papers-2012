# Identities involving $q$-Genocchi numbers and polynomials (`arXiv:1210.0847`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below refer strictly to the compiled LaTeX source `main.tex` (`arXiv:1210.0847`, publication date `2012-10-02`, before `\end{document}`). Every discrepancy is documented alongside its machine-checked counterexample in `Papers/arxiv_1210_0847/Counterexamples.lean` and its repaired formalization in the corresponding module.

### 1. Overlapping piecewise branches in the Section 1 umbral recurrence (`main.tex`, ll. 332–338)

- **Source location**: Section 1 (`main.tex`, ll. 332–338).
- **Note**: The piecewise umbral recurrence writes
  $$q(G_q + 1)^n + G_{n,q} = \begin{cases} 2, & \text{if } n = 1, \\ 0, & \text{if } n \ge 1, \end{cases}$$
  so the second branch overlaps with the first at $n = 1$ (instead of specifying $n > 1$ or $n \ge 2$). Evaluating the second branch at $n = 1$ yields $0$, whereas $q(G_q + 1)^1 + G_{1,q} = (1 + q) G_{1,q} = 2 \neq 0$ whenever $1 + q \neq 0$.
- **Lean counterexample**: `umbral_branch_overlap_ne_zero` (for any characteristic-zero field $F$ and $1 + q \neq 0$) and `umbral_branch_overlap_counterexample_rat` (at $q = 1 \in \mathbb{Q}$) in `Papers/arxiv_1210_0847/Counterexamples.lean`.
- **Formalized statement**: `qGenocchiNumber_umbral` and `eq_qGenocchiNumber_of_umbral` in `Papers/arxiv_1210_0847/Preliminaries.lean` (using `if n = 1 then 2 else 0` under `1 + q ≠ 0`).

### 2. Convergence domain `|\log q + t| < \pi` in Eq. `(2.1)` (`main.tex`, ll. 366–375)

- **Source location**: Section 2, Eq. `(2.1)` (`main.tex`, ll. 366–375).
- **Note**: Eq. `(2.1)` places the $p$-adic integral alongside the exponential generating series with the single complex side condition $|\log q + t| < \pi$. Two issues arise:
  1. Over $\mathbb{C}$, the region $|\log q + t| < \pi$ is centered at $-\log q$ rather than $t = 0$. When $\lvert \log q \rvert$ is large enough that a pole of $2t/(q e^t + 1)$ lies closer to $0$ than $t$, the Taylor series around $t = 0$ diverges at $t$ even though $|\log q + t| < \pi$ holds (for instance, at $q = -e^4$ and $t = -4 - \frac{\pi}{2} i$, $|\log q + t| = \frac{\pi}{2} < \pi$ while the pole $w = -4$ has $\lvert w \rvert = 4 < \lvert t \rvert$).
  2. Over $\mathbb{Q}_p$, the real bound $\pi$ does not govern $p$-adic convergence: the exponential $\exp_p(t(x + \xi))$ and the generating series require $\lVert t \rVert_p < r_p = p^{-1/(p-1)}$ and $\lVert x t \rVert_p < r_p$. At $p = 3$, $q = 1$, $x = 3^{-1}$, and $t = 1$, one has $\lVert q - 1 \rVert_3 = 0 < 1$ and $\lVert t \rVert_3 = 1 < \pi$, yet $\lVert t \rVert_3 \ge r_3$ and $\sum G_{n,1}(3^{-1}) t^n / n!$ diverges in $\mathbb{Q}_3$.
- **Lean counterexample**: `eq_100_complex_domain_counterexample` and `eq_100_padic_domain_counterexample` in `Papers/arxiv_1210_0847/Counterexamples.lean`.
- **Formalized statement**: `eq_100_padic_qGenocchiPoly` (for $\lVert t \rVert < \mathrm{Padic.expRadius}\ p$ and $\lVert x t \rVert < \mathrm{Padic.expRadius}\ p$), `hasSum_eval_qGenocchiPoly_div_factorial_of_ball` (on any disc around $0$ avoiding zeros of $q e^w + 1$), and `hasSum_eval_qGenocchiPoly_div_factorial_of_norm_log_add_lt_pi` (on $\lVert t \rVert < \pi - \lVert \mathrm{Complex.log}\ q \rVert$) in `Papers/arxiv_1210_0847/Preliminaries.lean`.

### 3. Binomial coefficient $\binom{n}{k}$ in Eq. `(2.7)` (`main.tex`, ll. 460–465)

- **Source location**: Section 2, Eq. `(2.7)` (`main.tex`, ll. 460–465).
- **Note**: Reindexing Eq. `(2.5)` from $k \in \{0, \dots, n-2\}$ to $k \in \{2, \dots, n\}$ replaces $n$ by $n - 2$, so the binomial coefficient should be $\binom{n-2}{k-2}$ rather than $\binom{n}{k}$. At $n = 3$, $q = 1$, $x = 0$, $y = 1$, the printed left-hand side equals $-3/2$, whereas the printed right-hand side equals $-1/2$.
- **Lean counterexample**: `eq_106_counterexample` in `Papers/arxiv_1210_0847/Counterexamples.lean`.
- **Formalized statement**: `eval_qGenocchiPoly_sum_Icc_two` and `qGenocchiPoly_sum_Icc_two` in `Papers/arxiv_1210_0847/Identities.lean` (for $2 \le n$ with $\binom{n-2}{k-2}$).

### 4. Exponent $n + 1$ and omitted $1/q$ factor in Eq. `(2.12)`, Theorem 6 / Eq. `(2.13)`, and Corollary 2 / Eq. `(2.14)` (`main.tex`, ll. 544–593)

- **Source location**: Section 2, Eq. `(2.12)` (`ll. 544–559`), Theorem 6 / Eq. `(2.13)` (`ll. 564–576`), and Corollary 2 / Eq. `(2.14)` (`ll. 582–593`).
- **Note**: Substituting $n \mapsto 2n$ into `(2.10)` yields $(2n + 2) \cdot 2 x^{2n+1}$ and $(2n + 2) \cdot 2 (x - 1)^{2n+1}$, and dividing by $(2n + 1)(2n + 2)$ cancels $2n + 2$. Instead, the printed expressions retain $(n + 2)$ and exponent $n + 1$, and omit the factor $1/q$ multiplying $x^{2n+1}$. At $n = 1$, $q = 1$, $x = 0$, the common left-hand side equals $-5/6$ while the printed right-hand sides equal $1/3$; at $n = 0$, $q = 4$, $x = 1$ (where $n + 1 = 2n + 1 = 1$ and $\lvert 1 - q\rvert_3 = 1/3 < 1$), the left-hand side equals $4/25$ while the printed right-hand side of `(2.12)`/`(2.13)` equals $83/50$.
- **Lean counterexample**: `eq_112_thm_6_cor_2_counterexample` and `eq_112_thm_6_missing_inv_q_counterexample` in `Papers/arxiv_1210_0847/Counterexamples.lean`.
- **Formalized statement**: `eval_qGenocchiPoly_sum_choose_two_mul_div_eq`, `qGenocchiPoly_sum_choose_two_mul_div_eq`, `aeval_genocchi_sum_choose_two_mul_even_div`, `genocchi_sum_choose_two_mul_even_div`, and `tendsto_q_one_sum_choose_two_mul_even_div` in `Papers/arxiv_1210_0847/Identities.lean`.

### 5. Coefficient $(q - 1)/q$, denominator $(2n + 3)(n + 1)$, and Corollary 3 subscript in Theorem 7 (`main.tex`, ll. 597–641)

- **Source location**: Section 2, derivation preceding Theorem 7 (`ll. 597–609`), Theorem 7 (`ll. 614–623`), and Corollary 3 (`ll. 628–641`).
- **Note**:
  1. In `ll. 602–607`, Eq. `(2.10)` is applied to $G_{2n+3,q}(x) + G_{2n+3,q}(x - 1)$ instead of $q G_{2n+3,q}(x) + G_{2n+3,q}(x - 1)$, producing the coefficient $(q - 1)/q$ on $G_{2n+3,q}(x)$ instead of $(q^2 - 1)/q$ (coming from $q - q^{-1}$).
  2. Theorem 7 (`l. 621`) replaces the denominator $(2n + 3)(2n + 2)$ by $(2n + 3)(n + 1)$.
  3. Corollary 3 (`l. 636–639`) omits the $q \to 1$ specialization on the left-hand side, keeping $G_{2k+2,q}(x)$ instead of $G_{2k+2}(x)$.
  At $n = 0$, $q = 4$, $x = 0$ (where $\lvert 1 - q\rvert_3 = 1/3 < 1$), the left-hand side equals $-16/25$, whereas the printed right-hand sides of `ll. 607–609`, Theorem 7, and Corollary 3 equal $-116/125$, $-107/125$, and $-1$, respectively.
- **Lean counterexample**: `thm_7_and_cor_3_counterexamples` in `Papers/arxiv_1210_0847/Counterexamples.lean`.
- **Formalized statement**: `eval_qGenocchiPoly_sum_choose_two_mul_add_one_div_eq`, `qGenocchiPoly_sum_choose_two_mul_add_one_div_eq`, `aeval_genocchi_sum_choose_two_mul_odd_div`, `genocchi_sum_choose_two_mul_odd_div`, and `tendsto_q_one_sum_choose_two_mul_odd_div` in `Papers/arxiv_1210_0847/Identities.lean`.

### 6. Omitted convergence and pole-avoidance hypotheses in Theorem 9 (`main.tex`, ll. 678–686)

- **Source location**: Section 3, Theorem 9 (`main.tex`, ll. 678–686).
- **Note**: Theorem 9 states $G_{n,q}(x) = \frac{n!}{2\pi i}\int_C \mathcal{F}_q(x, t)\frac{dt}{t^{n+1}}$ for an arbitrary Hankel loop $C$ starting and returning at $-\infty$ and encircling $0$ once positively, without convergence or pole-avoidance hypotheses:
  1. Along the negative real rays $(-\infty, -r]$, integrability fails unless $\mathrm{Re}(x) > 0$: at $q = 1$, $x = 0$, $n = 0$, $\mathcal{F}_1(0, -u) / (-u) = +2/(e^{-u} + 1) \to 2 \neq 0$ as $u \to \infty$, so the ray integrand is not integrable on $(1, \infty)$.
  2. Negative real $q < 0$ can introduce poles on the negative real axis (e.g. at $q = -2$, $t = -\ln 2$ satisfies $-2 e^{-\ln 2} + 1 = 0$).
  3. Any loop enclosing nonzero zeros of $q e^t + 1$ picks up extra residues: for $q = 1$, $x = 0$, $n = 0$ on the circle $C(0, 4)$ of radius $4 > \pi$, the circle encloses the simple poles $\pm \pi i$ of $2/(e^t + 1)$, giving $\frac{0!}{2\pi i}\oint_{C(0, 4)} \mathcal{F}_1(0, t)\,t^{-1}\,dt = -4 \neq 0 = G_{0,1}(0)$.
- **Lean counterexample**: `thm_9_ray_divergent_at_zero`, `thm_9_negative_ray_pole_at_neg_two`, and `thm_9_circleIntegral_pole_enclosure` in `Papers/arxiv_1210_0847/Counterexamples.lean`.
- **Formalized statement**: `circleIntegral_qGenocchiGenKernel` (circle radius avoiding zeros of $q e^t + 1$ in $\overline{B}(0, r)$) and `eq_theorem_9_hankelLoopIntegral` (under $\mathrm{Re}(x) > 0$, pole-free closed disc $\overline{B}(0, r)$, and pole-avoidance along $(-\infty, 0]$) in `Papers/arxiv_1210_0847/ComplexAnalysis.lean`.

### 7. Omitted oddness of $d$ and unscaled $q$ vs $q^d$ in the distribution derivation and Theorem 10 (`main.tex`, ll. 690–719)

- **Source location**: Section 3, distribution derivation (`ll. 690–704`) and Theorem 10 (`ll. 708–719`).
- **Note**: Splitting the alternating sum over $\xi = a + d \eta$ uses $(-1)^{a + d\eta} = (-1)^a (-1)^\eta$, which holds only when $d$ is odd; for even $d$, $(-1)^{d\eta} = 1$. Moreover, while `l. 701` writes $q^{d\xi}$, `l. 702` and Theorem 10 (`l. 717`) write $G_{n+1,q}((x+a)/d)$ and $G_{n,q}(x + a/d)$ instead of scaling the base parameter to $q^d$. Concrete witnesses show failure for even $d = 2$ (even at $q = 1$, where $q^d = q$) and for odd $d = 3$ with unscaled $q$ in both $\mathbb{Q}$ and $\mathbb{Q}_3$.
- **Lean counterexample**: `distribution_even_modulus_counterexample_rat`, `distribution_unscaled_q_counterexample_rat`, `distribution_padic_even_counterexample`, and `distribution_padic_unscaled_q_counterexample` in `Papers/arxiv_1210_0847/Counterexamples.lean`.
- **Formalized statement**: `fermionicIntegral_padicQPow_add_pow_distribution`, `eq_108_qGenocchiPoly_distribution`, and `thm_10_qGenocchiPoly` in `Papers/arxiv_1210_0847/DistributionAndZeta.lean` (for `Odd d`, `(d : F) ≠ 0`, `1 + q ≠ 0`, `1 + q^d ≠ 0`, with $G_{n, q^d}(x + a/d)$).

### 8. Discrepancies in Eq. `(3.4)`: prefactor $[2]_q$, starting index $n = 1$, unshifted $n^m$, and convergence domain (`main.tex`, ll. 724–738)

- **Source location**: Section 3, Eq. `(3.4)` (`main.tex`, ll. 724–738).
- **Note**: Expanding $\frac{2t}{q e^t + 1} e^{xt} = 2t \sum_{n=0}^\infty (-1)^n q^n e^{(n + x) t}$ gives $\frac{G_{m+1,q}(x)}{m + 1} = 2 \sum_{n=0}^\infty (-1)^n q^n (n + x)^m$ for $\lVert q \rVert < 1$. Printed Eq. `(3.4)` instead replaces $2$ by $[2]_q = 1 + q$, starts the sum at $n = 1$ (dropping the $n = 0$ term $2 x^m$), replaces $(n + x)^m$ by $n^m$ (removing all dependence on $x$), and omits $\lVert q \rVert < 1$. At $q = 1/2$, the printed right-hand side equals $-1/2 \neq 4/3$ for $m = 0, x = 0$ and $-1/3 \neq 8/9$ for $m = 1, x = 1$; at $q = 1$, the series diverges.
- **Lean counterexample**: `eq_118_printed_counterexamples` and `eq_118_divergent_outside_unit_disk` in `Papers/arxiv_1210_0847/Counterexamples.lean`.
- **Formalized statement**: `eq_118_hasSum_qGenocchiPoly`, `eq_118_tsum_qGenocchiPoly`, and `eq_118_hasSum_qGenocchiNumber` in `Papers/arxiv_1210_0847/DistributionAndZeta.lean`.

### 9. Missing $1/\Gamma(s)$, omitted $+ x$ shift, $n = 1$ lower limit, and omitted $\lVert q \rVert < 1$ in Eqs. `(3.5)`–`(3.6)` and closing interpolation (`main.tex`, ll. 748–773)

- **Source location**: Section 3, Eqs. `(3.5)`–`(3.6)` and the closing interpolation (`main.tex`, ll. 748–773).
- **Note**:
  1. In the middle equality of Eq. `(3.5)` (`ll. 752–753`), the factor $1/\Gamma(s)$ is omitted and $e^{-(n+x)t}$ is written as $e^{-nt}$. Consequently, the $n = 0$ integral $\int_0^\infty t^{s-1} \, dt$ diverges for every $s$, and for $n \ge 1$ the integral equals $\Gamma(s) n^{-s}$ rather than $n^{-s}$ (e.g. at $s = 3, n = 1$, it equals $\Gamma(3) = 2 \neq 1$).
  2. Eq. `(3.6)` (`ll. 759–760`) defines $\zeta(s, x : q) = 2 \sum_{n=1}^\infty (-1)^n q^n n^{-s}$, dropping $+ x$ and the $n = 0$ term and omitting $\lVert q \rVert < 1$. This contradicts the interpolation $\zeta(-n, x : q) = G_{n+1,q}(x)/(n + 1)$ (`l. 772`)—even at $s = 0, x = 0$ (where the missing $n = 0$ term leaves $-2/3 \neq 4/3$ at $q = 1/2$) as well as for $x \neq 0$ (e.g. at $q = 1/2$, $x = 1$, giving $-2/3 \neq 4/3$ at $s = 0$ and $-4/9 \neq 8/9$ at $s = -1$)—and the series diverges for $\lVert q \rVert \ge 1$ (e.g. at $q = 2, s = 2$). Likewise, the $q \to 1$ display (`ll. 763–766`) omits $+ x$ and the $n = 0$ term (giving $-2\eta(s)$ instead of $+2\eta(s)$ at $x = 1$) and holds as the left-hand Abel limit $q \to 1^-$.
- **Lean counterexample**: `eq_119_errata_counterexamples` and `eq_120_errata_counterexamples` in `Papers/arxiv_1210_0847/Counterexamples.lean`.
- **Formalized statement**: `qHurwitzZeta`, `differentiable_qHurwitzZeta`, `qHurwitzZeta_neg_natCast`, `eq_119_mellin_qHurwitzZeta`, and `tendsto_qHurwitzZeta_nhdsWithin_lt_eq_hurwitzZeta` in `Papers/arxiv_1210_0847/DistributionAndZeta.lean` (defining $\zeta(s, x : q) = 2 \sum_{n=0}^\infty (-1)^n q^n (n + x)^{-s}$ for $\lVert q \rVert < 1$, with $x > 0$ and $\mathrm{Re}(s) > 0$ in the Mellin representation and $q \to 1^-$ limits).

## Source & Attribution

- **Title**: *Identities involving q-Genocchi numbers and polynomials*
- **Author(s)**: Serkan Araci, Mehmet Acikgoz, Hassan Jolany, Yuan He
- **Copyright**: Copyright © 2012 Serkan Araci, Mehmet Acikgoz, Hassan Jolany, Yuan He (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1210.0847 (`arXiv:1210.0847v1`); Notes on Number Theory and Discrete Mathematics 20 (5), 64-74, 2014
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the compiled LaTeX source `main.tex` (`arXiv:1210.0847`, publication date `2012-10-02`, strictly before `\end{document}`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, algebraic identities, $p$-adic integral bridges, complex analytic generating/derivative/Hankel-contour formulas, $p$-adic distribution laws, $q$-Hurwitz zeta representations, and $q \to 1^-$ limit theorems of the paper are formalized on canonical Mathlib, `TauCeti`, and `PaperLib` carriers:
- Algebraic $q$-Genocchi numbers $G_{n,q}$ (`qGenocchiNumber`) and polynomials $G_{n,q}(X)$ (`qGenocchiPoly`) over arbitrary fields $F$, bridged to classical `Polynomial.genocchi` at $q = 1$ and to Frobenius–Euler polynomials $H_n(-q^{-1}, x)$ for $q \neq 0$, $1 + q \neq 0$.
- $p$-adic bosonic $q$-Volkenborn integrals (`PadicInt.qVolkenbornIntegral`), fermionic $q$-integrals (`PadicInt.fermionicQIntegral`), alternating fermionic integrals (`PadicInt.fermionicIntegral`), and the Witt-type moment representation (`eq_108_qGenocchiPoly`) over any complete ultrametric field extension $K / \mathbb{Q}_p$ with odd prime $p \neq 2$.
- Complex holomorphic generating kernel `qGenocchiGenKernel`, Cauchy circle integrals (`circleIntegral_qGenocchiGenKernel`), and an explicit $\varepsilon$-separated Hankel keyhole contour limit (`eq_theorem_9_hankelLoopIntegral`).
- $q$-Hurwitz zeta function `qHurwitzZeta` on $\lVert q \rVert < 1$, its Mellin transform representation (`eq_119_mellin_qHurwitzZeta`), negative-integer interpolation (`qHurwitzZeta_neg_natCast`), and $q \to 1^-$ Abel limits to Dirichlet eta and Hurwitz zeta.

Nine statements in `arXiv:1210.0847` contain algebraic or analytic discrepancies in their printed form; for each, `## Formalization Notes` documents the discrepancy, `Papers/arxiv_1210_0847/Counterexamples.lean` proves a concrete counterexample, and the main modules prove the amended statement under exact hypotheses.

## Module Architecture

| Module | Coverage | Main Declarations |
| --- | --- | --- |
| `Papers/arxiv_1210_0847.lean` | Root re-export umbrella | Re-exports all five submodules |
| `Papers/arxiv_1210_0847/Preliminaries.lean` | Section 1 (`main.tex` ll. 112–342) and Eq. `(2.1)` (`ll. 351–375`) | `qGenocchiNumber`, `qGenocchiPoly`, `eq_1_qVolkenbornIntegral`, `eq_2_fermionicQIntegral`, `eq_3_fermionicIntegral`, `eq_10_fermionicIntegral_shift`, `eq_108_qGenocchiPoly`, `qGenocchiSeries`, `qGenocchiPolySeries`, `eq_100_padic_qGenocchiPoly`, `qGenocchiGenKernel` |
| `Papers/arxiv_1210_0847/Identities.lean` | Section 2 (`main.tex` ll. 377–641): Thms. 1–7, Cors. 1–3, Eqs. `(2.2)`–`(2.14)` | `eval_qGenocchiPoly_add`, `eval_qGenocchiPoly_sum_choose_div_add`, `eval_qGenocchiPoly_sum_choose_two_mul_div`, `eval_qGenocchiPoly_sum_Icc_two`, `eval_qGenocchiPoly_div_eq_sum_add_one_div_two`, `q_mul_eval_qGenocchiPoly_add_one_add`, `eval_qGenocchiPoly_sum_choose_div`, `eval_qGenocchiPoly_sum_choose_two_mul_div_eq`, `eval_qGenocchiPoly_sum_choose_two_mul_add_one_div_eq`, `tendsto_q_one_sum_choose_div`, `tendsto_q_one_sum_choose_two_mul_even_div`, `tendsto_q_one_sum_choose_two_mul_odd_div` |
| `Papers/arxiv_1210_0847/ComplexAnalysis.lean` | Section 3 (`main.tex` ll. 643–686): Eqs. `(3.1)`–`(3.3)`, Thms. 8–9 | `eq_115_qGenocchiGenKernel_eq_tsum`, `eq_116_iteratedDeriv_qGenocchiGenKernel`, `eq_117_tendsto_iteratedDeriv_qGenocchiGenKernel`, `circleIntegral_qGenocchiGenKernel`, `hankelRayIntegrand`, `hankelLoopIntegral`, `eq_theorem_9_hankelLoopIntegral` |
| `Papers/arxiv_1210_0847/DistributionAndZeta.lean` | Section 3 (`main.tex` ll. 688–773): Distribution, Thm. 10, Eqs. `(3.4)`–`(3.6)`, $q \to 1^-$ limits | `fermionicIntegral_padicQPow_add_pow_distribution`, `eq_108_qGenocchiPoly_distribution`, `thm_10_qGenocchiPoly`, `eq_118_hasSum_qGenocchiPoly`, `qHurwitzZeta`, `differentiable_qHurwitzZeta`, `qHurwitzZeta_neg_natCast`, `eq_119_mellin_qHurwitzZeta`, `tendsto_qHurwitzZeta_nhdsWithin_lt`, `tendsto_qHurwitzZeta_nhdsWithin_lt_eq_hurwitzZeta` |
| `Papers/arxiv_1210_0847/Counterexamples.lean` | Discrepancy witnesses for items 1–9 in `## Formalization Notes` | `umbral_branch_overlap_counterexample_rat`, `eq_100_complex_domain_counterexample`, `eq_100_padic_domain_counterexample`, `eq_106_counterexample`, `eq_112_thm_6_cor_2_counterexample`, `thm_7_and_cor_3_counterexamples`, `thm_9_circleIntegral_pole_enclosure`, `distribution_even_modulus_counterexample_rat`, `eq_118_printed_counterexamples`, `eq_119_errata_counterexamples`, `eq_120_errata_counterexamples` |

## Statement-by-Statement Source Correspondence

| Source Reference (`main.tex`) | Status | Lean Carrier / Statement | Repaired / Additional Hypotheses | Counterexample Witness |
| --- | --- | --- | --- | --- |
| Sec. 1, Eqs. `(1.1)`–`(1.4)` (`ll. 257–308`) | Faithful | `eq_1_qVolkenbornIntegral`, `tendsto_qVolkenbornIntegral_one`, `eq_2_fermionicQIntegral`, `tendsto_fermionicQIntegral_one`, `eq_3_fermionicIntegral`, `eq_10_fermionicIntegral_shift` | Explicit `p ≠ 2`, `‖1 - q‖ < Padic.expRadius p` (for `(1.1)`), `‖q - 1‖ < 1` (for `(1.2)`), `ContDiffOne` / `ContinuousMap` | — |
| Sec. 1, Eq. `(1.5)` (`ll. 315–327`) | Faithful | `eq_108_qGenocchiPoly`, `eval_qGenocchiPoly_eq_sum_sub` | `p ≠ 2`, `‖q - 1‖ < 1` (`1 + q ≠ 0` implied); `eq_108_qGenocchiPoly_qPow` on `‖1 - q‖ < Padic.expRadius p` | — |
| Sec. 1, umbral recurrence (`ll. 332–338`) | Repaired | `qGenocchiNumber_umbral`, `eq_qGenocchiNumber_of_umbral` | Disjoint branches `if n = 1 then 2 else 0` (`n ≥ 2` for zero branch) and `1 + q ≠ 0` | `umbral_branch_overlap_ne_zero`, `umbral_branch_overlap_counterexample_rat` |
| Sec. 2, Eq. `(2.1)` (`ll. 366–375`) | Repaired | `eq_100_padic_qGenocchiPoly`, `hasSum_eval_qGenocchiPoly_div_factorial_of_ball`, `hasSum_eval_qGenocchiPoly_div_factorial_of_norm_log_add_lt_pi` | $p$-adic domain `‖t‖ < Padic.expRadius p`, `‖x * t‖ < Padic.expRadius p`; complex domain `ball 0 r` avoiding `q * exp w + 1 = 0` (or `‖t‖ < π - ‖log q‖`) | `eq_100_complex_domain_counterexample`, `eq_100_padic_domain_counterexample` |
| Sec. 2, Thm. 1 / `(2.2)` (`ll. 389–395`) | Faithful | `eval_qGenocchiPoly_add`, `qGenocchiPoly_comp_X_add_C` | — | — |
| Sec. 2, Thm. 2 / `(2.3)` & `(2.4)`–`(2.5)` (`ll. 411–442`) | Faithful | `eval_qGenocchiPoly_sum_choose_div_add`, `eval_qGenocchiPoly_sum_choose_div_sub`, `eval_qGenocchiPoly_sum_choose_mul_neg_one_pow_div` | `CharZero F` | — |
| Sec. 2, Thm. 3 / `(2.6)` & Thm. 4 / `(2.8)` (`ll. 447–484`) | Faithful | `eval_qGenocchiPoly_sum_choose_two_mul_div`, `eval_qGenocchiPoly_div_eq_sum_add_one_div_two` | `CharZero F` | — |
| Sec. 2, Eq. `(2.7)` (`ll. 460–465`) | Repaired | `eval_qGenocchiPoly_sum_Icc_two`, `qGenocchiPoly_sum_Icc_two` | Replaces $\binom{n}{k}$ by $\binom{n-2}{k-2}$ for `2 ≤ n` (`CharZero F`) | `eq_106_counterexample` |
| Sec. 2, `(2.9)`–`(2.10)`, Thm. 5 / `(2.11)`, Cor. 1 (`ll. 487–541`) | Faithful | `q_mul_sum_choose_div_eval_qGenocchiPoly`, `q_mul_eval_qGenocchiPoly_add_one_add`, `eval_qGenocchiPoly_sum_choose_div`, `aeval_genocchi_sum_choose_div`, `tendsto_q_one_sum_choose_div` | `CharZero F`, `1 + q ≠ 0` (for `(2.10)`), `q ≠ 0, 1 + q ≠ 0` (for Thm. 5) | — |
| Sec. 2, `(2.12)`, Thm. 6 / `(2.13)`, Cor. 2 / `(2.14)` (`ll. 544–593`) | Repaired | `eval_qGenocchiPoly_sum_choose_two_mul_div_eq`, `aeval_genocchi_sum_choose_two_mul_even_div`, `tendsto_q_one_sum_choose_two_mul_even_div` | `CharZero F`, `q ≠ 0, 1 + q ≠ 0` (for `(2.12)` and Thm. 6); replaces `2(n+2)x^{n+1}` with `2x^{2n+1}/q` and `2(n+2)(x-1)^{n+1}` with `2(x-1)^{2n+1}` (after dividing by `(2n+1)(2n+2)`) | `eq_112_thm_6_cor_2_counterexample`, `eq_112_thm_6_missing_inv_q_counterexample` |
| Sec. 2, Thm. 7 & Cor. 3 (`ll. 597–641`) | Repaired | `eval_qGenocchiPoly_sum_choose_two_mul_add_one_div_eq`, `aeval_genocchi_sum_choose_two_mul_odd_div`, `tendsto_q_one_sum_choose_two_mul_odd_div` | `CharZero F`, `q ≠ 0, 1 + q ≠ 0` (for Thm. 7); replaces `(q-1)/q` with `(q^2-1)/q`, denominator `(n+1)` with `(2n+2)`, and Cor. 3's $G_{2k+2,q}$ with $G_{2k+2}$ | `thm_7_and_cor_3_counterexamples` |
| Sec. 3, `(3.1)`–`(3.2)`, Thm. 8 / `(3.3)` (`ll. 647–670`) | Faithful | `eq_115_qGenocchiGenKernel_eq_tsum`, `eq_116_iteratedDeriv_qGenocchiGenKernel`, `eq_117_tendsto_iteratedDeriv_qGenocchiGenKernel` | Pole-free open disc around `0` (`1 + q ≠ 0` at `t = 0`) | — |
| Sec. 3, Thm. 9 (`ll. 678–686`) | Repaired | `circleIntegral_qGenocchiGenKernel`, `eq_theorem_9_hankelLoopIntegral` | Circle radius avoids poles of $q e^t + 1$; Hankel loop requires `0 < x.re` and ray pole-avoidance | `thm_9_ray_divergent_at_zero`, `thm_9_negative_ray_pole_at_neg_two`, `thm_9_circleIntegral_pole_enclosure` |
| Sec. 3, Distribution & Thm. 10 (`ll. 690–719`) | Repaired | `fermionicIntegral_padicQPow_add_pow_distribution`, `eq_108_qGenocchiPoly_distribution`, `thm_10_qGenocchiPoly` | Requires `Odd d` and replaces `q` by `q ^ d` inside $G_{n, q^d}(x + a/d)$ (`CharZero F` or `d ≠ 0`, `1 + q ≠ 0`, `1 + q^d ≠ 0`) | `distribution_even_modulus_counterexample_rat`, `distribution_unscaled_q_counterexample_rat`, `distribution_padic_even_counterexample`, `distribution_padic_unscaled_q_counterexample` |
| Sec. 3, Eq. `(3.4)` (`ll. 724–738`) | Repaired | `eq_118_hasSum_qGenocchiPoly`, `eq_118_tsum_qGenocchiPoly` | Requires `‖q‖ < 1`, prefactor `2` instead of `[2]_q`, index `n ≥ 0`, and `(n + x)^m` instead of `n^m` | `eq_118_printed_counterexamples`, `eq_118_divergent_outside_unit_disk` |
| Sec. 3, `(3.5)`–`(3.6)` & closing interpolation (`ll. 748–773`) | Repaired | `qHurwitzZeta`, `qHurwitzZeta_neg_natCast`, `eq_119_mellin_qHurwitzZeta`, `tendsto_qHurwitzZeta_nhdsWithin_lt_eq_hurwitzZeta` | Restores `1/Γ(s)` in `(3.5)`, replaces `n` with `n + x` and `n ≥ 1` with `n ≥ 0`, requires `‖q‖ < 1` and `x > 0` (`Re(s) > 0` for Mellin and $q \to 1^-$ limits) | `eq_119_errata_counterexamples`, `eq_120_errata_counterexamples` |

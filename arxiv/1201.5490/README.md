# Formalization of `arXiv:1201.5490v1`: Modified Dirichlet-Type Twisted $q$-Euler Numbers, Polynomials, and $p$-adic $L$-Functions

## Formalization Notes

The notes below record mathematical statement discrepancies and necessary side conditions observed when formalizing `main.tex` (`arXiv:1201.5490v1`, Serkan Araci, Mehmet Acikgoz, Hassan Jolany, *"On $p$-adic interpolating Function Associated with Modified Dirichlet's type of twisted $q$-Euler Numbers and Polynomials with weight $\alpha$"*). Each item cites the compiled source location, describes the discrepancy, and points to both a compiling genuine-carrier counterexample and the repaired formalization.

### 1. Missing Weight Exponent $\alpha$ in the Functional Equation (Section 2, lines 804–806)

- **Compiled statement**: Lines 804–806 state
  $$\mathcal{F}^{(\alpha)}(t, x, q, w \mid \chi) = e^{t[x]_{q^\alpha}} \mathcal{F}^{(\alpha)}(q^x t, q, w \mid \chi),$$
  writing $q^x t$ instead of $q^{\alpha x} t$ (and omitting the $x = 0$ evaluation point), even though lines 813–815 immediately expand using $q^{n\alpha x}$.
- **Counterexamples**:
  - Over $\mathbb{C}_3$ ($p = 3, d = 1, \chi = 1, q = 4, \alpha = 2, w = 1 \in T_3, x = 1$): [`counterexample_padic_functional_eq_missing_alpha`](Papers/arxiv_1201_5490/PadicGeneratingFunctions.lean).
  - Over $\mathbb{C}$ ($d = 1, \chi = 1, q = 1/3, \alpha = 2, w = 1/2, x = 1$): [`counterexample_functional_eq_missing_alpha_complex`](Papers/arxiv_1201_5490/ComplexGeneratingFunctions.lean).
- **Amended theorems**: [`modifiedDirichletGenFunPadic_functional_eq`](Papers/arxiv_1201_5490/PadicGeneratingFunctions.lean) and [`modifiedDirichletGenFunC_functional_eq`](Papers/arxiv_1201_5490/ComplexGeneratingFunctions.lean) replace $q^x t$ with $q_\alpha^x t$ at evaluation point $0$.

### 2. Missing Conductor Divisibility $d \mid n$ in the $n$-Step Difference Theorem (Section 2, Theorem at lines 866–885)

- **Compiled statement**: Lines 879–884 state
  $$w^n \widetilde{E}_{m,q}^{(\alpha,w)}(n \mid \chi) + (-1)^{n-1} \widetilde{E}_{m,q}^{(\alpha,w)}(\chi) = [2]_q \sum_{l=0}^{n-1} (-1)^{n-1-l} \chi(l) w^l [l]_{q^\alpha}^m$$
  for an arbitrary Dirichlet character $\chi$ of odd conductor $d$, implicitly treating $\chi(\xi + n)$ as $\chi(\xi)$ inside the shifted $X_d$-integral.
- **Counterexample**: Over $\mathbb{C}_5$ with $p = 5$, odd conductor $d = 3$, primitive quadratic character $\chi_3$, $q = q_\alpha = 6$, $w = 1 \in T_5$, $m = 0$, $n = 1$ ($3 \nmid 1$): [`exists_counterexample_difference_theorem_not_dvd`](Papers/arxiv_1201_5490/Combinatorial.lean).
- **Amended theorems**: [`modifiedDirichletEulerPoly_add_natCast_shifted`](Papers/arxiv_1201_5490/Combinatorial.lean) retains the shifted character $\chi(\xi + n)$ for arbitrary $n \ge 1$; [`modifiedDirichletEulerPoly_add_natCast_dvd`](Papers/arxiv_1201_5490/Combinatorial.lean) and [`modifiedDirichletEulerPoly_add_natCast_dvd_qInt`](Papers/arxiv_1201_5490/Combinatorial.lean) establish the stated formula under $d \mid n$; and [`modifiedEulerPoly_add_natCast`](Papers/arxiv_1201_5490/Combinatorial.lean) covers $d = 1$.

### 3. Convergence Domain of Complex Generating and Dirichlet Series on $T_p$ and Analytic Continuation Radius (Sections 2–3, lines 655–674, 700–722, 970–992, 1137–1144)

- **Compiled statements**:
  1. Theorem 1 / Eq. (2.3) (lines 655–674), Corollary 1 (lines 700–722), and Definition 2 / Eq. (3.1) (lines 970–992) write raw infinite sums $\sum_{m=0}^\infty (-1)^m w^m \chi(m) [x+m]_{q^\alpha}^n$ and $\sum_{m=0}^\infty (-1)^m \chi(m) w^m [m+x]_{q^\alpha}^{-s}$ for $w \in T_p$, claiming the latter is entire in $s \in \mathbb{C}$. Because $\lVert w \rVert = 1$ for $w \in T_p \subset \mathbb{C}$, when $\lVert q^\alpha \rVert < 1$ the $m \equiv 1 \pmod{d}$ terms have norm bounded away from $0$, so both raw complex series diverge.
  2. In Eq. (3.9) (lines 1137–1144), the binomial Euler-polynomial series for $\widetilde{\boldsymbol{H}}_q^{(\alpha)}(s, a, w \mid F)$ diverges for certain $q_\alpha$ with $1/2 \le \lVert q_\alpha \rVert < 1$ (specifically $q_\alpha = 2/3$ has a pole at $z = 27/19$ inside $|z| < 2$).
- **Counterexamples**:
  - Divergence of raw Euler-polynomial series on $T_p$: [`not_summable_modifiedDirichletEulerSeriesC_of_isPRootOfUnity`](Papers/arxiv_1201_5490/ComplexGeneratingFunctions.lean), [`not_summable_modifiedDirichletEulerSeriesC_at_isPRootOfUnity`](Papers/arxiv_1201_5490/ComplexGeneratingFunctions.lean), and [`not_summable_modifiedDirichletEulerSeriesC_conductor_three`](Papers/arxiv_1201_5490/ComplexGeneratingFunctions.lean).
  - Divergence of raw Dirichlet $L$-series on $T_p$: [`not_summable_modifiedDirichletLSeriesC_of_isPRootOfUnity`](Papers/arxiv_1201_5490/ComplexLCounterexamples.lean) and [`not_summable_modifiedDirichletLSeriesC_witnesses`](Papers/arxiv_1201_5490/ComplexLCounterexamples.lean).
  - Divergence of the Eq. (3.9) binomial series at $q_\alpha = 2/3$: [`not_summable_modifiedPartialZetaC_qAlpha_two_thirds`](Papers/arxiv_1201_5490/ComplexLCounterexamples.lean).
- **Formalized statement**: Absolute convergence is proved for $\lVert w \rVert < 1$ (`ComplexGeneratingFunctions.lean`, `ComplexLSeries.lean`), with rational/analytic continuations to $\lVert w \rVert \le 1$ (including $w \in T_p$ for odd $p$) provided by `modifiedDirichletEulerPolyC` and `modifiedDirichletLFunctionC` (entire in $s$ for $\lVert q_\alpha \rVert < 1/3$ or real $0 < q_\alpha < 1/2$ in `ComplexLFunction.lean`).

### 4. Two-Variable vs One-Variable Series Index, $d \mid F$ Divisibility, and $\chi(0) = 0$ at $s = 0$ (Section 3, lines 1023, 1119–1133, 1181–1189)

- **Compiled statements**:
  1. Line 1023 identifies the $x = 1$ two-variable series $\widetilde{\boldsymbol{L}}_q^{(\alpha,w)}(1, s \mid \chi)$ with the $m \ge 1$ one-variable series $\widetilde{\boldsymbol{L}}_q^{(\alpha,w)}(s \mid \chi)$ (which instead matches $x = 0$ away from $s = 0$, or at $s = 0$ when $\chi(0) = 0$; when $d = 1$, the $x = 0$ two-variable series has a jump discontinuity at $s = 0$).
  2. Corollary 2 / Eq. (3.8) (lines 1119–1133) decomposes $\widetilde{\boldsymbol{L}}_q^{(\alpha,w)}(s \mid \chi)$ into $F$-partial zeta functions without assuming $d \mid F$, and Theorem 9 at $s = 0$ (lines 1181–1189) sums over $0 \le a < F$ rather than $1 \le a \le F$ without requiring $d \mid F$ and $\chi(0) = 0$.
- **Counterexamples**: [`counterexample_twoVar_one_ne_oneVar_LFunctionSeriesC`](Papers/arxiv_1201_5490/ComplexLCounterexamples.lean), [`counterexample_not_dvd_F_corollary2_and_theorem9`](Papers/arxiv_1201_5490/ComplexLCounterexamples.lean), and [`counterexample_theorem9_d_one_and_jump_at_zero`](Papers/arxiv_1201_5490/ComplexLCounterexamples.lean).
- **Amended theorems**: [`modifiedDirichletLFunctionSeriesC_eq_twoVar_zero`](Papers/arxiv_1201_5490/ComplexLSeries.lean) (identifying $x = 0$ when $\chi(0) = 0 \lor s \ne 0$), [`modifiedDirichletLFunctionSeriesC_eq_sum_partialZeta`](Papers/arxiv_1201_5490/ComplexLSeries.lean) (under $d \mid F$), and [`modifiedDirichletLFunctionC_zero_eq`](Papers/arxiv_1201_5490/ComplexLValues.lean) / [`modifiedDirichletLFunctionC_zero_eq_range`](Papers/arxiv_1201_5490/ComplexLValues.lean).

### 5. Section 4 Interpolation Identities: $p \nmid a$ Filter, $[F]_{-q}$ Normalization, $(q^F, w^F)$ Arguments, and $F/p$ Summation Bound (Section 4, lines 1295–1405)

- **Compiled statements**:
  1. Eq. (4.1) (lines 1295–1302) sums over $0 \le a < F$ and Theorem 10 (lines 1382–1396) sums over $1 \le a \le F$, omitting the $p \nmid a$ restriction required for $\langle a \rangle_{q^\alpha}$ to lie in $1 + p\mathbb{Z}_p$ and for the Euler factor at $p$ to be removed.
  2. Eq. (4.2) (lines 1313–1318) omits $[F]_{-q}$ on the left, omits $w^a$ inside the sum, and evaluates $\boldsymbol{E}_{n,q}^{(\alpha,w)}(a/F)$ at $(q, w)$ instead of $(q^F, w^F)$. Likewise Eqs. (4.3)–(4.5) (lines 1335–1367) omit $w^a$ / $(w^p)^\eta$, use $(q, w)$ in place of $(q^F, w^F)$, sum up to $F/p$ instead of $F/p - 1$, and omit the $[F]_{-q}$ factor multiplying $\widetilde{E}_{n,q}^{(\alpha,w)}(\chi_n)$ in Eq. (4.5) and Theorem 10 (lines 1398–1403).
- **Counterexamples**:
  - Omitted $p \nmid a$ filter in Eq. (4.1) and Theorem 10: [`exists_counterexample_eq24_unfiltered`](Papers/arxiv_1201_5490/PadicLCounterexamples.lean).
  - Literal Eq. (4.2): [`exists_counterexample_eq25_literal`](Papers/arxiv_1201_5490/PadicLCounterexamples.lean).
- **Amended definitions and theorems**: [`padicEulerLFunction`](Papers/arxiv_1201_5490/PadicLFunction.lean), [`padicEulerLFunctionNormalized`](Papers/arxiv_1201_5490/PadicLFunction.lean) (normalized by $[F]_{-q}^{-1}$ and proved $F$-independent in [`padicEulerLFunctionNormalized_eq_of_dvd`](Papers/arxiv_1201_5490/PadicLInterpolation.lean)), [`modifiedDirichletEulerNumber_eq_distribution_of_dvd`](Papers/arxiv_1201_5490/PadicLInterpolation.lean), [`modifiedDirichletEulerSecondNumber`](Papers/arxiv_1201_5490/PadicLInterpolation.lean), [`sum_filter_dvd_eq_modifiedDirichletEulerSecondNumber`](Papers/arxiv_1201_5490/PadicLInterpolation.lean), [`sum_filter_not_dvd_eq_sub_secondNumber`](Papers/arxiv_1201_5490/PadicLInterpolation.lean), [`padicEulerLFunction_neg_natCast`](Papers/arxiv_1201_5490/PadicLInterpolation.lean), and [`padicEulerLFunctionNormalized_neg_natCast`](Papers/arxiv_1201_5490/PadicLInterpolation.lean).

## Source & Attribution

- **Title**: *p-adic interpolating function associated with modified Dirichlet's type of twisted q-euler numbers and polynomials with weight alpha* (compiled title: *On $p$-adic interpolating Function Associated with Modified Dirichlet's type of twisted $q$-Euler Numbers and Polynomials with weight $\alpha$*)
- **Author(s)**: Serkan Araci, Mehmet Acikgoz, Hassan Jolany
- **Copyright**: Copyright © 2012 Serkan Araci, Mehmet Acikgoz, Hassan Jolany (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1201.5490 (`arXiv:1201.5490v1`); DOI: https://doi.org/10.7153/jca-02-04; Journal of Classical Analysis 2 (2013) 35-48
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This directory formalizes all compiled definitions, constructions, intermediate identities, theorems, and corollaries of `main.tex` (`arXiv:1201.5490v1`) strictly inside `namespace Papers.arxiv_1201_5490` and purely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

Several statements in the preprint omit necessary convergence hypotheses, algebraic divisibility conditions, or normalization/parameter factors; in those places the formalization proves the sharp, mathematically corrected versions alongside explicit compiling counterexamples over $\mathbb{C}$ and $\mathbb{C}_p$ (detailed in `## Formalization Notes`). In particular:

- The complex generating-series, Hurwitz-zeta, and Dirichlet $q$-Euler $L$-series converge on $\lVert w \rVert < 1$, and their meromorphic/entire continuations to $\lVert w \rVert \le 1$ (including $w \in T_p$ for odd $p$) are given by `modifiedDirichletEulerPolyC` and `modifiedDirichletLFunctionC` (with entire convergence of the binomial Euler expansion proved for $\lVert q_\alpha \rVert < 1/3$ and for real $0 < q_\alpha < 1/2$).
- The functional equation uses $q_\alpha^x t$ rather than $q^x t$; the Section 2 $n$-step difference theorem (Theorem 4) requires $d \mid n$ (or retains $\chi(\xi + n)$ inside the integral).
- The Section 3 partial-zeta decomposition (Corollary 2) and $s = 0$ evaluation (Theorem 9) require $d \mid F$ (and $\chi(0) = 0$ when indexing $0 \le a < F$).
- The Section 4 $p$-adic $L$-function `padicEulerLFunction` excludes multiples of $p$ (`¬ p ∣ a`) in its outer sum, carries the `[F]_{-q}` factor on the main Euler number term (removed in the $F$-independent `padicEulerLFunctionNormalized`), evaluates the coset Euler polynomials at `(q^F, w^F)` with `w^a` / `(w^p)^η` weights, and sums the second Euler number over `0 ≤ η < F / p`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [ProfiniteSpace.lean](Papers/arxiv_1201_5490/ProfiniteSpace.lean) | $p$-power torsion group $T_p$ (`IsPRootOfUnity`), profinite ring $X_d$ (`Xd`), fermionic $p$-adic $q$-integral `fermionicQIntegralXd` (Eqs. (1.1)–(1.4)), and $q$-power/$q$-bracket norm bounds. |
| [Defs.lean](Papers/arxiv_1201_5490/Defs.lean) | Modified twisted $q$-Euler polynomials/numbers (`modifiedEulerPoly`, `modifiedEulerPolyRat`, `modifiedDirichletEulerPoly`), rational closed form (`modifiedDirichletEulerClosedForm`), and Witt's formula (Theorem 2 / Eq. (2.7)). |
| [Combinatorial.lean](Papers/arxiv_1201_5490/Combinatorial.lean) | $q$-binomial translation formulas (Eq. (1.7), Theorem 3 / Eq. (2.8)), repaired $n$-step difference identities (Theorem 4) and $d \nmid n$ counterexample, and odd-conductor distribution theorems (Theorem 5 / Eq. (2.10)). |
| [ComplexGeneratingFunctions.lean](Papers/arxiv_1201_5490/ComplexGeneratingFunctions.lean) | Complex $q$-bracket and $q \to 1$ limit, Park's generating function and analyticity on $\lVert t + \log(qw) \rVert < \pi / d$ (Eqs. (1.4)–(1.5)), exponential generating series (Eq. (1.8), Def. 1 / Eqs. (2.1)–(2.2), Thm. 1 / Eq. (2.3), Cor. 1), continuation to $T_p$, functional equation, and divergence/functional-equation counterexamples. |
| [PadicGeneratingFunctions.lean](Papers/arxiv_1201_5490/PadicGeneratingFunctions.lean) | $p$-adic Park generating function and exponential generating functions (Eq. (1.8), Def. 1 / Eqs. (2.1)–(2.2)), Taylor coefficient uniqueness, repaired $p$-adic functional equation and $\alpha = 2$ counterexample, factored $q$-bracket closed form (Cor. 1), and nontrivial $T_p$ witness in $\mathbb{C}_p$. |
| [TeichmullerTwist.lean](Papers/arxiv_1201_5490/TeichmullerTwist.lean) | Kummer/Teichmüller character $\omega$ (`teichmullerChar`), diamond projections $\langle a \rangle$ and $\langle a \rangle_{q^\alpha}$, twisted primitive character $\chi_n$, Washington's disc $T$ (`washingtonDisc`), Washington's power-series limit lemma (`tendsto_tsum_washingtonDisc`, `tendsto_tsum_washingtonDisc_of_norm_lt`), and ultrametric `Ring.choose` bounds. |
| [ComplexLSeries.lean](Papers/arxiv_1201_5490/ComplexLSeries.lean) | Convergent 2-variable and 1-variable complex $q$-Euler $L$-series (`modifiedDirichletLSeriesC`, `modifiedDirichletLFunctionSeriesC`), Mellin integral representation (Eq. (1.9)), Hurwitz-zeta relation (Eq. (1.10), Thm. 7 / Eq. (3.4)), and partial-zeta decomposition (Eqs. (3.5)–(3.7), Cor. 2 / Eq. (3.8)). |
| [ComplexLFunction.lean](Papers/arxiv_1201_5490/ComplexLFunction.lean) | Binomial Euler-polynomial analytic continuation (`modifiedPartialZetaC`, `modifiedDirichletLFunctionC`, Eqs. (3.9)–(3.10)), entire differentiability, and agreement with the Dirichlet series on $\lVert w \rVert < 1$. |
| [ComplexLValues.lean](Papers/arxiv_1201_5490/ComplexLValues.lean) | Exact special values of `modifiedPartialZetaC` and `modifiedDirichletLFunctionC` at negative integers (Eq. (3.7) / Thm. 8, Eq. (3.11)) and at $s = 0$ (Thm. 9) including $w \in T_p$. |
| [ComplexLCounterexamples.lean](Papers/arxiv_1201_5490/ComplexLCounterexamples.lean) | Concrete counterexamples over $\mathbb{C}$ for raw series divergence on $T_p$, two-variable $x = 1$ vs one-variable $m \ge 1$ series, $d \nmid F$, $\chi(0) \ne 0$ / jump at $s = 0$, and $q_\alpha = 2/3$ binomial divergence in Eq. (3.9). |
| [PadicLFunction.lean](Papers/arxiv_1201_5490/PadicLFunction.lean) | Modified $p$-adic twisted $q$-Euler $L$-function `padicEulerLFunction` (Eq. (4.1), plus `1 ≤ a ≤ F` equivalence `padicEulerLFunction_eq_sum_Icc`) and `[F]_{-q}`-normalized `padicEulerLFunctionNormalized`, summability, bounded power-series analyticity, and continuity on `washingtonDisc p K`. |
| [PadicLInterpolation.lean](Papers/arxiv_1201_5490/PadicLInterpolation.lean) | General $M$-coset distribution, second modified Euler numbers `modifiedDirichletEulerSecondNumber`, repaired Eqs. (4.2)–(4.5) and Main $p$-adic Interpolation Theorem (Theorem 10) at $s = -n$, and $F$-independence of `padicEulerLFunctionNormalized` on `washingtonDisc p K`. |
| [PadicLCounterexamples.lean](Papers/arxiv_1201_5490/PadicLCounterexamples.lean) | Joint non-vacuity witness over $\mathbb{C}_5$ (`p = 5, f = 3, F = 15, q = 6, q_α = 36, w ≠ 1, n = 4`) and explicit counterexamples refuting literal Eq. (4.2) and unfiltered Eq. (4.1). |

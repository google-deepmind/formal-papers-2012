# $q$-Dedekind-Type Daehee–Changhee Sums with Weight $\alpha$ (`arXiv:1211.2350v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Serkan Araci, Mehmet Acikgoz, and Ayhan Esi, *"A note on the $q$-Dedekind-type Daehee-Changhee sums with weight $\alpha$ arising from modified $q$-Genocchi polynomials with weight $\alpha$"* (`arXiv:1211.2350v1`), strictly inside `namespace Papers.arxiv_1211_2350` and exported through [`Papers/arxiv_1211_2350.lean`](Papers/arxiv_1211_2350/).

## Source & Attribution

- **Title**: *A note on the q-Dedekind-type Daehee-Changhee sums with weight alpha arising from modified q-Genocchi polynomials with weight alpha*
- **Author(s)**: Serkan Araci, Mehmet Acikgoz, Ayhan Esi
- **Copyright**: Copyright © 2012 Serkan Araci, Mehmet Acikgoz, Ayhan Esi (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1211.2350 (`arXiv:1211.2350v1`); J. Assam Acad. Math. Vol. 5(2012), pp: 47-54 ISSN 2229-3884
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Generality**: Rather than restricting only to $\mathbb{C}_p$, the formalization works over an arbitrary odd prime $p \ne 2$ (`[Fact p.Prime]`, `hp2 : p ≠ 2`) and an arbitrary complete ultrametric normed field extension $K / \mathbb{Q}_p$ (`[NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]`), which covers $\mathbb{Q}_p$, $\mathbb{Q}_3$, $\mathbb{C}_3$, and $\mathbb{C}_p$, and formulates $q$-rational expressions division-safely via `QAnalogue.qInt` so they extend continuously to $q = 1$.
- **Statement discrepancies**: Several formulas in `arXiv:1211.2350v1` (`main.tex`) contain printed discrepancies (omitted index shifts/normalizations, missing oddness/base-rescaling factors, and missing $p$-punctured signs/prefactors). In each case, the formalization proves the repaired theorem, proves necessity of the repaired hypotheses, and provides compiling $\mathbb{Q}_3$ counterexamples refuting the literal printed statement; see [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Source location (`main.tex`) | Lean module | Key declarations (`Papers.arxiv_1211_2350.*`) |
| :--- | :--- | :--- |
| §1 (ll. 155–170, 236–243), §2 Eq. (2.2) (ll. 407–424) | [`WeightedDistribution.lean`](Papers/arxiv_1211_2350/WeightedDistribution.lean) | `tendsto_fermionicQSum_mul_odd`, `fermionicQIntegral_distribution_odd`, `not_fermionicQIntegral_distribution_even`, `padicQBracket_natCast_mul`, `fermionicQIntegral_pow_bracket_distribution_odd`, `not_fermionicQIntegral_pow_bracket_distribution_two_three_four` |
| §1 Eqs. (1.1)–(1.2), $q \to 1$ limit (ll. 172–218) | [`ModifiedQGenocchi.lean`](Papers/arxiv_1211_2350/ModifiedQGenocchi.lean) | `genocchi_succ_eq_mul_euler`, `modifiedQGenocchiTwoWeightPoly`, `modifiedQGenocchiTwoWeightNumber`, `modifiedQGenocchiPoly`, `modifiedQGenocchiNumber`, `modifiedQGenocchiPoly_one_q`, `norm_modifiedQGenocchiPoly_sub_genocchi_le`, `tendsto_modifiedQGenocchiPoly_one` |
| §1 Eqs. (1.3)–(1.6), classical D-C sums (ll. 220–252) | [`ModifiedQGenocchiIdentities.lean`](Papers/arxiv_1211_2350/ModifiedQGenocchiIdentities.lean) | `one_sub_zpow_pow_mul_modifiedQGenocchiPoly_succ`, `modifiedQGenocchiNumber_succ_eq_sum`, `modifiedQGenocchiPoly_succ_eq_sum`, `modifiedQGenocchiPoly_eq_sum_choose`, `modifiedQGenocchiPoly_distribution_odd`, `modifiedQGenocchiPoly_distribution_literal_base_ne_three_four`, `periodicEuler`, `dedekindDCSum` |
| §2 Teichmüller character & angle bracket (ll. 283–315) | [`PadicInterpolation.lean`](Papers/arxiv_1211_2350/PadicInterpolation.lean) | `teichmullerChar`, `eq_teichmullerChar_iff`, `tendsto_pow_pow_prime_teichmullerChar`, `padicQAngle`, `padicQAnglePow`, `teichmullerUnit_inv_mul_padicQAnglePow_of_dvd` |
| §2 scaled kernel, Eq. (2.3), punctured split (ll. 333–340, 426–476) | [`ScaledGenocchiSplit.lean`](Papers/arxiv_1211_2350/ScaledGenocchiSplit.lean) | `scaledGenocchiIntegral`, `scaledGenocchiIntegral_mul_prime`, `scaledGenocchiIntegral_distribution_prime`, `padicPuncturedIndex`, `invModNat`, `invModNat_mul_mod_eq`, `scaledGenocchiIntegral_punctured_sum`, `scaledGenocchiIntegral_punctured_three_four_discrepancy` |
| §2 $\widetilde{A}_q^{(\alpha)}$ interpolation (ll. 317–347) | [`PadicGenocchiInterp.lean`](Papers/arxiv_1211_2350/PadicGenocchiInterp.lean) | `padicGenocchiInterp`, `padicGenocchiInterp_summable`, `padicGenocchiInterp_continuous`, `padicGenocchiInterp_eq_integral`, `padicGenocchiInterp_natCast_of_dvd`, `padicGenocchiInterp_one_q_natCast_of_dvd`, `dense_natCast_dvd_add_one`, `padicGenocchiInterp_literal_ne_three_four`, `not_summable_padicGenocchiInterpTerm_three_two` |
| §2 higher-order & $p$-adic $q$-Dedekind sums (ll. 349–405, 447–520) | [`PadicDedekindSums.lean`](Papers/arxiv_1211_2350/PadicDedekindSums.lean) | `padicFractionalShift`, `higherOrderQDedekindSum`, `higherOrderQDedekindSum_one_q`, `higherOrderQDedekindSum_one_q_nondiv_witness`, `qInt_pow_mul_higherOrderQDedekindSum_eq_sum_padicGenocchiInterp`, `padicGenocchiInterp_distribution_prime`, `padicGenocchiInterpPunctured`, `padicQDedekindSum`, `padicQDedekindSum_continuous`, `padicQDedekindSum_natCast_of_dvd`, `padicQDedekindSum_literal_ne_three_four_two`, `padicQDedekindSum_literal_ne_three_four_five` |

## Shared Mathematical Carriers

- `PaperLib.NumberTheory.Padics.TeichmullerQBracket`: clopen residue-ball Kim $q$-integral evaluations (`PadicInt.clopenBallIndicator`, `PadicInt.fermionicQIntegral_clopenBallIndicator`), quantitative $q \to 1$ continuity of $I_{-q}$ (`PadicInt.norm_fermionicQIntegral_sub_fermionicIntegral_le`), uniform $1$-Lipschitz base dependence of `PadicInt.padicQPow` and `PadicInt.padicQBracket`, the Teichmüller unit character `PadicInt.teichmullerUnit`, and ultrametric contraction bounds (`PadicInt.norm_teichmuller_inv_mul_qInt_sub_one_lt_one`, `PadicInt.norm_qInt_div_lt_one_of_dvd`).
- `PaperLib.NumberTheory.BernoulliPolynomial.Genocchi`: classical Genocchi numbers (`genocchiNumber`) and polynomials (`Polynomial.genocchi`) and Euler polynomials (`Polynomial.euler`).
- `Mathlib.RingTheory.Binomial`: generalized binomial coefficients (`Ring.choose`) for Mahler basis evaluations at negative $p$-adic integers (`s = -1`).

## Formalization Notes

The notes below record exact `arXiv:1211.2350v1` source locations, repaired statements, and $\mathbb{Q}_3$ counterexamples covering Eq. (1.6), $\widetilde{A}_q^{(\alpha)}(s, a, N : q^N)$, Eq. (2.2), the $p$-punctured integral difference, the Section 2 continuous $p$-adic $q$-Dedekind sum definition and theorem (`main.tex` lines 490–520), and notation/domain notes for Eq. (2.1).

All citations below refer strictly to the compiled source `main.tex` (`arXiv:1211.2350v1`) of Serkan Araci, Mehmet Acikgoz, and Ayhan Esi, *"A note on the $q$-Dedekind-type Daehee-Changhee sums with weight $\alpha$ arising from modified $q$-Genocchi polynomials with weight $\alpha$"*. Every discrepancy below is accompanied by the repaired Lean theorem and a compiling $\mathbb{Q}_3$ refutation in `Papers.arxiv_1211_2350` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section 1, Eq. (1.6) (`main.tex` lines 236–243)

- **Printed statement (`main.tex` line 240)**:
  $$\widetilde{G}_{n, q}^{(\alpha)}(d x) = \left(\frac{1 + q}{1 + q^d}\right) \left(\frac{1 - q^{\alpha d}}{1 - q^\alpha}\right)^{n - 1} \sum_{a = 0}^{d - 1} (-1)^a \widetilde{G}_{n, q}^{(\alpha)}\!\left(x + \frac{a}{d}\right)$$
  for odd $d \in \mathbb{N}$.
- **Discrepancy**: On the right-hand side, the modified $q$-Genocchi polynomial retains subscript base $q$ instead of the rescaled base $q^d$ (compare the $p$-adic measure $\mathrm{d}\mu_{q^m}$ in Eq. (2.2), line 423). In addition, evaluating $x + a / d$ inside $\mathbb{Z}_p$ for the polynomial form requires $p \nmid d$, whereas the underlying fermionic integral identity holds for every odd $d$ including $p \mid d$.
- **$\mathbb{Q}_3$ counterexample**: `Papers.arxiv_1211_2350.modifiedQGenocchiPoly_distribution_literal_base_ne_three_four` in [`ModifiedQGenocchiIdentities.lean`](Papers/arxiv_1211_2350/ModifiedQGenocchiIdentities.lean) takes $p = 3$, $d = 5$ (odd, $3 \nmid 5$), $q = 4 \in \mathbb{Q}_3$ ($\lvert 4 - 1 \rvert_3 = 1/3 < 1$), $\alpha = 1$, $n = 1$, and $x = 0$: the left-hand side equals $5 / 2$ while the literal base-$4$ right-hand side evaluates to $1 / 82 \ne 5 / 2$.
- **Repaired statements**: `modifiedQGenocchiPoly_distribution_odd` and `modifiedQGenocchiPoly_distribution_odd_div` (using base $q^d$ and $p \nmid d$ in [`ModifiedQGenocchiIdentities.lean`](Papers/arxiv_1211_2350/ModifiedQGenocchiIdentities.lean)), and `fermionicQIntegral_pow_bracket_distribution_odd` (for arbitrary odd $d$, including $p \mid d$, in [`WeightedDistribution.lean`](Papers/arxiv_1211_2350/WeightedDistribution.lean)).

### 2. Section 2, $p$-adic Genocchi Interpolation $\widetilde{A}_q^{(\alpha)}(s, a, N : q^N)$ (`main.tex` lines 317–347)

- **Printed statement (`main.tex` lines 320–332)**:
  $$\widetilde{A}_q^{(\alpha)}(s, a, N : q^N) = w^{-1}(a) \langle a : q^\alpha \rangle^s q^{-\alpha a} \sum_{j = 0}^{\infty} \binom{s}{j} q^{\alpha a j} \left(\frac{1 - q^{\alpha N}}{1 - q^{\alpha a}}\right)^j \widetilde{G}_{j, q^N}^{(\alpha)}.$$
- **Discrepancies**:
  1. The summand uses $\widetilde{G}_{j, q^N}^{(\alpha)}$ instead of the shifted and normalized coefficient $\widetilde{G}_{j + 1, q^N}^{(\alpha)} / (j + 1)$ (notice $\widetilde{G}_{0, q^N}^{(\alpha)} = 0$, whereas the $m = 0$ target integral is nonzero), and the prefactor includes an extraneous factor $q^{-\alpha a}$ (which cancels the $q^{\alpha a \xi}$ shift only before $\xi$-integration, not after).
  2. When $p \nmid N$, the ratio $(1 - q^{\alpha N}) / (1 - q^{\alpha a})$ has $p$-adic norm $1$ rather than $< 1$, so the series does not converge on $\mathbb{Z}_p$ (both $p \nmid a$ and $p \mid N$ are required for convergence).
- **$\mathbb{Q}_3$ counterexamples**:
  - `Papers.arxiv_1211_2350.padicGenocchiInterp_literal_ne_three_four` in [`PadicGenocchiInterp.lean`](Papers/arxiv_1211_2350/PadicGenocchiInterp.lean) proves at $p = 3$, $q = 4 \in \mathbb{Q}_3$, $\alpha = 1$, $a = 1$, $N = 3$, and $m = 1$ (so $3 - 1 \mid 1 + 1$) that `literalPadicGenocchiInterp` equals $1365 / 2$, whereas both `padicGenocchiInterp` and the target integral `scaledGenocchiIntegral` equal $-19 / 2 \ne 1365 / 2$.
  - `not_summable_padicGenocchiInterpTerm_three_two` and `not_summable_literalPadicGenocchiInterpTerm_three_two` in [`PadicGenocchiInterp.lean`](Papers/arxiv_1211_2350/PadicGenocchiInterp.lean) prove that at $p = 3, q = 4, \alpha = 1, a = 1, N = 2$ (so $3 \nmid N$) and $s = -1 \in \mathbb{Z}_3$, terms along infinite progressions have $3$-adic norm $1$, so neither series is `Summable` in $\mathbb{Q}_3$.
- **Repaired statements**: `padicGenocchiInterp`, `padicGenocchiInterp_summable`, `padicGenocchiInterp_continuous`, `padicGenocchiInterp_eq_integral`, `padicGenocchiInterp_natCast_of_dvd`, and `padicGenocchiInterp_one_q_natCast_of_dvd` in [`PadicGenocchiInterp.lean`](Papers/arxiv_1211_2350/PadicGenocchiInterp.lean).

### 3. Section 2, Eq. (2.2) (`main.tex` lines 407–424)

- **Printed statement (`main.tex` lines 408–424)**: writes the integral distribution identity with modulus $m$ without specifying that $m$ must be odd.
- **Discrepancy**: For even $m$, the fermionic distribution relation fails even on constant integrands.
- **$\mathbb{Q}_3$ counterexample**: `Papers.arxiv_1211_2350.not_fermionicQIntegral_pow_bracket_distribution_two_three_four` in [`WeightedDistribution.lean`](Papers/arxiv_1211_2350/WeightedDistribution.lean) proves at $p = 3$, $q = 4 \in \mathbb{Q}_3$, $\alpha = 1$, $m = 2$ (even), $x = 0$, and $k = 0$ that the left-hand side equals $5 / 2$ while the right-hand side evaluates to $0 \ne 5 / 2$ (see also `not_fermionicQIntegral_distribution_even` and `not_fermionicQIntegral_distribution_two_three_four`).
- **Repaired statements**: `fermionicQIntegral_pow_bracket_distribution_odd` and `fermionicQIntegral_pow_bracket_distribution_odd_eq_div` in [`WeightedDistribution.lean`](Papers/arxiv_1211_2350/WeightedDistribution.lean) (proved for all odd $d \in \mathbb{N}$).

### 4. Section 2, $p$-Punctured Integral Difference (`main.tex` lines 449–476)

- **Printed statements (`main.tex` lines 449–473)**:
  1. Lines 450–453 write $\widetilde{A}_q^{(\alpha)}(s, a, N : q^N) = \frac{1 + q^N}{1 + q^{Np}} \sum_{0 \le i \le p - 1,\, a + iN \not\equiv 0 \pmod p} (-1)^i \widetilde{A}_q^{(\alpha)}(s, (a + iN)_{pN}, p^N : q^{pN})$ with $p^N$ in place of $p N$ and $(a + iN)_{pN}$ in place of $a + i N$ (moreover, when $p \nmid N$, the left-hand side cannot be given by the convergent series $\widetilde{A}_q^{(\alpha)}$, so the right-hand side defines the continuous $p$-punctured extension $\widetilde{A}_{p,q}^{(\alpha)}(s, a, N)$).
  2. Lines 458–473 equate this punctured sum to
     $$\left(\frac{1 - q^{\alpha N}}{1 - q^\alpha}\right)^m \int_{\mathbb{Z}_p} q^{-\xi N}\left(\frac{1 - q^{\alpha N(\xi + a/N)}}{1 - q^{\alpha N}}\right)^m \mathrm{d}\mu_{q^N}(\xi) - \left(\frac{1 - q^{\alpha N p}}{1 - q^\alpha}\right)^m \int_{\mathbb{Z}_p} q^{-\xi N}\left(\frac{1 - q^{\alpha p N(\xi + \frac{a + iN}{pN})}}{1 - q^{\alpha p N}}\right)^m \mathrm{d}\mu_{q^{pN}}(\xi).$$
- **Discrepancies in lines 458–473**: When isolating the unique index $i_0 < p$ with $p \mid (a + i_0 N)$ from Eq. (2.3), the subtracted term carries the sign $(-1)^{i_0}$ and prefactor $\frac{1 + q^N}{1 + q^{Np}}$, the measure $\mathrm{d}\mu_{q^{pN}}(\xi)$ carries weight $q^{-\xi p N}$ (not $q^{-\xi N}$), and the residue shift is $a + i_0 N = p (p^{-1} a)_N$ (yielding $[p]_{q^\alpha}^m I_{q^p}((p^{-1} a)_N, N)$ in the rescaled variable).
- **$\mathbb{Q}_3$ counterexample**: `Papers.arxiv_1211_2350.scaledGenocchiIntegral_punctured_three_four_discrepancy` in [`ScaledGenocchiSplit.lean`](Papers/arxiv_1211_2350/ScaledGenocchiSplit.lean) proves at $p = 3$, $q = 4 \in \mathbb{Q}_3$, $\alpha = 1$, $m = 1$, $a = 1$, and $N = 2$ (where $i_0 = 1$ and $(3^{-1} \cdot 1)_2 = 1$) that the $3$-punctured sum equals $-1023 / 241$, whereas $I(1, 2) - I(3, 6)$ equals $660 \ne -1023 / 241$.
- **Repaired statements**: `scaledGenocchiIntegral_punctured_sum`, `scaledGenocchiIntegral_punctured_sum_qInt` (`ScaledGenocchiSplit.lean`), and `padicGenocchiInterpPunctured`, `padicGenocchiInterpPunctured_natCast_of_dvd` (`PadicDedekindSums.lean`).

### 5. Section 2, Continuous $p$-adic $q$-Dedekind Sums: Definition and Theorem (`main.tex` lines 490–520)

- **Printed statements (`main.tex` lines 498–520)**:
  $$\widetilde{Y}_{p, q}^{(\alpha)}(s : h, k : q^k) = \sum_{M = 1}^{k - 1} (-1)^{M - 1} \left(\frac{1 - q^{\alpha M}}{1 - q^\alpha}\right) \widetilde{A}_q^{(\alpha)}(m, hM, k : q^k),$$
  $$\widetilde{Y}_{p, q}^{(\alpha)}(s : h, k : q^k) = \left(\frac{1 - q^{\alpha k}}{1 - q^\alpha}\right)^{m + 1} \widetilde{Y}_{m, q}^{(\alpha)}(h, k : q^k) - \left(\frac{1 - q^{\alpha k}}{1 - q^\alpha}\right)^{m + 1}\left(\frac{1 - q^{\alpha k p}}{1 - q^{\alpha k}}\right) \widetilde{Y}_{m, q}^{(\alpha)}((p^{-1} h), k : q^{p k}).$$
- **Discrepancies**:
  1. The definition writes $\widetilde{A}_q^{(\alpha)}(m, hM, k : q^k)$ (using $m$ instead of the variable $s$, unreduced $hM$ instead of $(hM)_k$, and an unpunctured series whose defining sum does not converge when $p \nmid k$) in place of the continuous $p$-punctured function $\widetilde{A}_{p, q}^{(\alpha)}(s, (hM)_k, k)$.
  2. The theorem evaluates at $s = m$ with $(p - 1) \mid (m + 1)$ (not arbitrary $s \in \mathbb{Z}_p$), and its subtracted right-hand term (i) omits the $M$-dependent sign $(-1)^{i_0((hM)_k, k)}$ (which varies non-constantly with $M$ when $k > 2$), (ii) omits the prefactor $\frac{1 + q^k}{1 + q^{k p}}$, (iii) writes $\frac{1 - q^{\alpha k p}}{1 - q^{\alpha k}}$ in place of $[p]_{q^\alpha}^m$, and (iv) uses $q$ instead of $q^p$ inside the remaining integral.
- **$\mathbb{Q}_3$ counterexamples**:
  - `Papers.arxiv_1211_2350.padicQDedekindSum_literal_ne_three_four_two` in [`PadicDedekindSums.lean`](Papers/arxiv_1211_2350/PadicDedekindSums.lean) proves at $p = 3$, $q = 4 \in \mathbb{Q}_3$, $\alpha = 1$, $h = 1$, $k = 2$, $m = 1$ ($\gcd(1, 2) = 1$, $3 \nmid 2$, $2 \mid 1 + 1$) that `padicQDedekindSum` evaluates to $-1023 / 241$ whereas the literal theorem right-hand side (`literalPadicDedekindTheoremRHS`) evaluates to $660 \ne -1023 / 241$.
  - `Papers.arxiv_1211_2350.padicQDedekindSum_literal_ne_three_four_five` in [`PadicDedekindSums.lean`](Papers/arxiv_1211_2350/PadicDedekindSums.lean) proves at $p = 3$, $q = 4 \in \mathbb{Q}_3$, $\alpha = 1$, $h = 2$, $k = 5$, $m = 1$ ($\gcd(2, 5) = 1$, $3 \nmid 5$, $2 \mid 1 + 1$, where $i_0((2M)_5, 5)$ takes non-constant values $2, 1, 1, 0$ across $M = 1, 2, 3, 4$) that `padicQDedekindSum` evaluates to $-8044222180 / 1047553$ whereas `literalPadicDedekindTheoremRHS` evaluates to $-12174246964 \ne -8044222180 / 1047553$.
- **Repaired statements**: `padicQDedekindSum`, `padicQDedekindSum_continuous`, `padicQDedekindSum_natCast_of_dvd`, and `padicQDedekindSum_natCast_of_dvd_div` in [`PadicDedekindSums.lean`](Papers/arxiv_1211_2350/PadicDedekindSums.lean).

### Additional Notation and Domain Notes (`arXiv:1211.2350v1`)

- **Section 2, Eq. (2.1) (`main.tex` lines 351–364, 387–405)**: prose in line 351 writes $\widetilde{S}_{m, q}^{(\alpha)}$ before line 354 defines $\widetilde{Y}_{m, q}^{(\alpha)}$; in line 361, $l \{h M / k\} = \frac{l ((h M) \bmod k)}{k}$ belongs canonically to $\mathbb{Z}_p$ whenever $k \mid l$ or $p \nmid k$ (modeled by `padicFractionalShift` on $k = 0 \lor k \mid l \lor p \nmid k$); line 401 omits the modulus argument $k$ in $\widetilde{A}_q^{(\alpha)}(m, (hM)_k, k : q^k)$; lines 404–405 describe $(hM)_k$ as "$0 \le x < n$ and $x \equiv \alpha \pmod k$" rather than $0 \le x < k$ and $x \equiv h M \pmod k$; and over $\mathbb{C}_p$ when $p \mid k$ and $q^\alpha$ is a primitive $k$-th root of unity ($[k]_{q^\alpha} = 0$), Eq. (2.1) additionally requires $[k]_{q^\alpha} \ne 0$ ($q^{\alpha k} \ne 1$ in rational-quotient form). Formalized in `padicFractionalShift`, `higherOrderQDedekindSum`, `higherOrderQDedekindSum_one_q`, `higherOrderQDedekindSum_one_q_nondiv_witness`, `qInt_pow_mul_higherOrderQDedekindSum_eq_sum_padicGenocchiInterp`, `one_sub_zpow_div_pow_mul_higherOrderQDedekindSum_eq_sum_padicGenocchiInterp`, and `higherOrderQDedekindSum_eq21_padic_three_four` ([`PadicDedekindSums.lean`](Papers/arxiv_1211_2350/PadicDedekindSums.lean)).
- **Section 2, `main.tex` line 487**: prints $p \nmid hm$ where the sum runs over $M \in \{1, \dots, k - 1\}$, i.e., $p \nmid hM$ (which holds automatically when $p \nmid h, p \nmid k$ or when $p \nmid hM$ directly; our theorem requires only $p \nmid k$ because $(hM) \% k$ only enters `padicGenocchiInterpPunctured`, whose punctured sum automatically omits indices divisible by $p$).

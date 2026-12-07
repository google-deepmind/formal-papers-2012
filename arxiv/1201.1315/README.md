# A Unification of the Multiple Twisted Euler and Genocchi Numbers and Polynomials Associated with $p$-Adic $q$-Integral on $\mathbb{Z}_p$ at $q = -1$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled source `main.tex` of
`arXiv:1201.1315v1` (*Bull. Malays. Math. Sci. Soc.* **37**(2) (2014), 543–554). Every declaration
named below resides in `namespace Papers.arxiv_1201_1315`.

1. **Poles inside the stated complex convergence disks (`Definition 1` `Eq. (1.4)`, `main.tex:403–428`; `Definition 2` `Eq. (1.7)`, `main.tex:690–713`; `Section 3` `Eq. (3.1)`, `main.tex:1210–1215`)**
   - **Note**: In `Eq. (1.4)`, `Eq. (1.7)`, and `Eq. (3.1)`, the Maclaurin expansion in $t$ around $t = 0$ is stated on $\lvert t + \log(\beta / a) \rvert < 2\pi$ (omitting the exponent $b$ in `Eq. (1.4)`), $\lvert t + b \log(\beta / a) \rvert < 2\pi$, and $\lvert t + \log(w (\beta / a)^b) \rvert < 2\pi$. However, $t_0 = -\log(w (\beta / a)^b)$ is itself a zero of the denominator $w \beta^b e^t - a^b$ (so when $\lvert \log(w (\beta / a)^b) \rvert < 2\pi$ and $t_0 \ne 0$, the disk contains a pole for every $k \in \mathbb{N}$ including $k \ge 1$, and at $w \beta^b = a^b, k = 0$ the pole sits at $t = 0$); similarly, for primitive character $\chi_4$ of conductor $d = 4$ and $k = 1$ in `Eq. (1.7)`, $t = \pi i / 2$ satisfies $\beta^{bd} e^{dt} - a^{bd} = 0$ inside $\lvert t \rvert < 2\pi$ with nonvanishing numerator $-\pi \ne 0$ when $\beta = a = b = 1$.
   - **Counterexamples**: `ozdenComplex_disk_pole_center_counterexample` ($a = 1, b = 1, \beta = 2, w = 1, t = -\log 2$ for all $k \in \mathbb{N}$), `ozdenComplex_origin_pole_counterexample` ($k = 0, a = 1, b = 1, \beta = 1, w = 1, t = 0$), and `dirichletOzdenComplex_disk_pole_counterexample` ($d = 4, \chi = \chi_4$ of conductor $4$, $k = 1, a = 1, b = 1, \beta = 1, t = \pi i / 2$) in `ComplexGenerating.lean`.
   - **Amended statements**: `hasSum_ozdenComplexPoly`, `hasSum_ozdenComplexPoly_realPow`, `hasSum_multiTwistedOzdenComplexFun`, `hasSum_multiTwistedOzdenComplexFun_realPow`, `hasSum_multiTwistedOzdenNumber`, `hasSum_multiTwistedOzdenNumber_realPow`, `hasSum_dirichletOzdenComplexFun`, and `hasSum_dirichletOzdenComplexFun_realPow` (`ComplexGenerating.lean`), proved on any origin-centered disk $B(0, R)$ on which the denominator is nonzero (and on $B(0, 2\pi)$ for $k \ge 1$ when $w \beta^b = a^b$ after resolving the removable singularity at $t = 0$).

2. **$p$-adic continuity of $(-1)^{x+1} (\beta / a)^{bx}$ (`Theorem 1` `Eq. (1.5)`, `main.tex:463–501`; `Theorems 2–3`, `main.tex:503–550`; `Section 2`, `main.tex:905–1116`)**
   - **Note**: For an odd prime $p \ne 2$, the sequence $n \mapsto (-1)^n$ does not extend continuously from $\mathbb{N}$ to $\mathbb{Z}_p$ because $p^N \to 0$ in $\mathbb{Z}_p$ while $(-1)^{p^N} = -1 \ne 1 = (-1)^0$. Instead, the combined weight $n \mapsto (-1)^{n+1} (B / A)^n = -(-(B / A))^n$ extends uniquely to a continuous function on $\mathbb{Z}_p$ when $\lVert B / A + 1 \rVert < 1$ (so the base $-(B / A)$ lies in the open unit ball around $1$).
   - **Counterexample**: `not_exists_continuous_natCast_neg_one_pow` (`FermionicCore.lean`).
   - **Amended statements**: `fermionicSignedPow`, `scaled_fermionicIntegral_twistedFermionicExpCont`, and `scaled_iteratedFermionicIntegral_multiTwistedFermionicExpCont` (`FermionicCore.lean`), together with `hasSum_fermionicIntegral_twistedExpCont_ozdenNumber`, `fermionicIntegral_twistedPowCont_zero_sub_eq`, `fermionicIntegral_twistedPowCont_eq`, and `iteratedFermionicIntegral_multiTwistedPowCont_eq` (`WittBridges.lean`).

3. **Non-singularity hypotheses in `Theorem 4` (`main.tex:555–561`) and `Theorem 6` (`main.tex:628–635`)**
   - **Note**: In `Theorem 4`, starting the shifted binomial sum at $m = 0$ (corresponding to degree $m + k \ge k$) relies on $y_j(k, a, b) = 0$ for $j < k$, which holds when $\beta^b \ne a^b$ (including the fermionic regime $\lVert B / A + 1 \rVert < 1$ for odd $p$), whereas at the Bernoulli locus $\beta^b = a^b = 1, k = 1$, the constant term $y_0 = B_0 = 1 \ne 0$ contributes $x^{n+1} / (n + 1)$. In `Theorem 6`, when $k = 0 \in \mathbb{N}^*$, well-definedness of the right-hand side with denominator $\beta^{b d} e^t - a^{b d}$ requires $\beta^{b d} \ne a^{b d}$ rather than $\beta^b \ne a^b$ alone (for example at $k = 0, a = 1, b = 1, \beta = -1, d = 2$, where $\beta \ne a$ so the left-hand side is $-E_0(0) = -1$, while $\beta^2 = a^2 = 1$ so $(\beta^2 e^X - a^2) S = 2 e^{y X}$ has no formal Maclaurin solution).
   - **Counterexamples**: `ozdenPolyVal_add_div_choose_ne_sum_bernoulli` and `ozdenPolyVal_distribution_counterexample_d_two` (`OzdenIdentities.lean`).
   - **Amended statements**: `ozdenPolyVal_add_div_choose_eq_sum` and `ozdenPolyVal_distribution` (`OzdenIdentities.lean`), and $p$-adic integral proofs `ozdenPolyVal_add_div_choose_eq_sum_of_padic` and `ozdenPolyVal_distribution_of_padic` (`WittBridges.lean`).

4. **Intermediate reflection display in the proof of `Theorem 5` (`main.tex:606–613`)**
   - **Note**: The identity of `Theorem 5` (`main.tex:587–593`) holds as stated (`ozdenPolyVal_one_sub_inv`), but the intermediate display in `main.tex:606–612` rewrites $\int_{\mathbb{Z}_p} (-1)^{y+1} (\beta^{-1}/a^{-1})^{by} (1 - x + y)^n d\mu_{-1}(y)$ as $(-1)^n \int_{\mathbb{Z}_p} (-1)^{y+1} (\beta / a)^{-by} (x - 1 + y)^n d\mu_{-1}(y)$, which negates $1 - x + y$ to $-(x - 1 - y)$ with $+y$ in place of $-y$; under the $p$-adic reflection $y \mapsto -1 - y$, $(1 - x + (-1 - y))^n = (-1)^n (x + y)^n$ while the base inverts to $(\beta / a)^{b(y + 1)}$.
   - **Counterexample**: `fermionicIntegral_neg_one_sub_literal_ne_padic_three` (`WittBridges.lean`) over $\mathbb{Q}_3$ at $n = 1, x = 0, A = 1, B = 2$.
   - **Amended statements**: `ozdenPolyVal_one_sub_inv` (`OzdenIdentities.lean`) and $p$-adic reflection proof `ozdenPolyVal_one_sub_inv_add_of_padic` (`WittBridges.lean`).

5. **Dirichlet-character generating function and fermionic integral (`Definition 2` `Eq. (1.7)`, `main.tex:680–714`; `Theorem 7` `Eq. (1.8)` & `Eq. (1.9)`, `main.tex:723–786`)**
   - **Note**: In `Eq. (1.7)` (`main.tex:692–695`), the middle sum prints $(\beta / a)^j e^{j t}$ over $j = 1, \dots, d$ (omitting $b$ in $(\beta / a)^{b j}$ and $e^{x t}$), whereas `Eq. (1.8)` and the proof of `Theorem 8` (`main.tex:824–854`) include $(\beta / a)^{b j}$, $e^{(x + j)t}$, and index $j = 0, \dots, d - 1$ (agreeing with $j = 1, \dots, d$ at $x = 0$ for every $d \ge 2$ since $\chi(0) = \chi(d) = 0$, while differing at conductor $d = 1$ for every $k \in \mathbb{N}$ including $k = 1$). In `Theorem 7` (`Eq. (1.8)`, `main.tex:730–770`) and `Eq. (1.9)` (`main.tex:778–786`), factoring $(-1)^{j + d q} = (-1)^j (-1)^q$ across $0 \le x < d p^N$ requires $d$ to be odd, and canceling $a^{d b}$ from the inner integral requires outer prefactor $a^{-d b}$ rather than $a^{b(1 - d)}$ when $a \ne 1$.
   - **Counterexamples**: `dirichletOzdenGenSeries_Icc_one_ne_range_one` ($d = 1$, conductor $1$, for all $k \in \mathbb{N}$ including $k = 1$) in `OzdenIdentities.lean`, `dirichletFermionicSum_even_counterexample_padic_three` ($p = 3, d = 4$, primitive $\chi_4$ of conductor $4$, $t = 3$, for all $k \in \mathbb{N}$ including $k = 1$) and `dirichletFermionicSum_one_Icc_counterexample_padic_three` ($p = 3, d = 1$, conductor $1$, $k = 1, t = 3$) in `ProfiniteDirichlet.lean`, and `dirichletFermionicSum_one_sub_d_counterexample_padic_three` ($p = 3, d = 5$, primitive $\chi_5$ of conductor $5$, $A = 2, B = 4, k = 1, t = 9$) in `DirichletBridges.lean`.
   - **Amended statements**: `dirichletOzdenGenSeries_eq_Icc_of_two_le` and `dirichletOzdenPolyVal_distribution` (`OzdenIdentities.lean`), `tendsto_dirichletFermionicSum_odd` and `tendsto_dirichletFermionicSum_odd_Icc` (`ProfiniteDirichlet.lean`), and `tendsto_dirichletFermionicSum_eq_ultrametricEval`, `tendsto_dirichletFermionicSum_hasSum`, `hasSum_dirichletOzdenNumber_Icc`, and `dirichletOzdenPolyVal_distribution_of_padic` (`DirichletBridges.lean`).

6. **Factor order and index shift in the multinomial convolutions (`Theorem 9`, `main.tex:999–1067`; `Theorem 11`, `main.tex:1129–1197`)**
   - **Note**: In the proofs of `Theorem 9` (`main.tex:1046–1064`) and `Theorem 11` (`main.tex:1174–1194`), expanding $(x_1 + \dots + x_h)^n$ and $(x + x_1 + \dots + x_h)^n$ factors the $h$-fold integral into $h$ single integrals on $\mathbb{Z}_p$, each of which evaluates via `Eq. (2.4)` / `Theorem 3` to an order-$1$ Ozden number or polynomial with shift $k$ and denominator $k! \binom{l_i + k}{k}$. In the printed displays (`main.tex:1016–1022, 1146–1153`), the product factors instead carry superscript $(h)$, shift $k h$, and denominator $(k h)! \binom{l_i + k h}{k h}$ (with product index $j$ and summand index $l_i$).
   - **Counterexamples**: `multiTwistedOzdenNumber_literal_printed_ne` and `multiTwistedOzdenPolyVal_literal_printed_ne` (`OzdenIdentities.lean`) at $(h, n, k, w, A, B) = (2, 1, 1, 1, 1, 2)$.
   - **Amended statements**: `multiTwistedOzdenNumber_eq_sum_piAntidiag` and `multiTwistedOzdenPolyVal_eq_sum_piAntidiag` (`OzdenIdentities.lean`), and $p$-adic integral proofs `multiTwistedOzdenNumber_eq_sum_piAntidiag_of_padic` and `multiTwistedOzdenPolyVal_eq_sum_piAntidiag_of_padic` (`WittBridges.lean`).

7. **Factor $a^{-h b}$, series convergence outside the unit disk, and $n \ge 1$ in Section 3 (`Eq. (3.2)` and `Theorem 12`, `main.tex:1218–1285`)**
   - **Note**: Expanding $(w \beta^b e^t - a^b)^{-1} = -a^{-b} (1 - w (\beta / a)^b e^t)^{-1}$ in `main.tex:1221–1225` introduces a factor $a^{-b}$ in each of the $h$ factors, yielding $a^{-h b}$ in `Eq. (3.2)` (`main.tex:1237`) and in the definition of $\zeta_{\beta, w}^{(h)}(s : k, a, b)$ (`main.tex:1247`) when $a \ne 1$. Furthermore, the raw multi-index Dirichlet series (`main.tex:1248–1254`) converges for all $s \in \mathbb{C}$ when $\lVert w (\beta / a)^b \rVert < 1$ (and on $\mathrm{Re}(s) > h$ when $\lVert w (\beta / a)^b \rVert \le 1$) and diverges for $\lVert w (\beta / a)^b \rVert > 1$, so analytic continuation in $s \in \mathbb{C}$ via `polylogZeta` is needed for general $a, b \in \mathbb{R}^+, \beta \in \mathbb{C}$. Finally, excluding the zero tuple $n_1 + \dots + n_h = 0$ in `Eq. (3.2)` and `Theorem 12` requires $n \ge 1$ (consistent with the paper's convention $\mathbb{N}^* = \mathbb{N} \cup \{0\}$ in `main.tex:231`, under which $n \in \mathbb{N}$ means $n \ge 1$ and $-n$ is a strictly negative integer).
   - **Counterexamples**: `multiTwistedOzdenZeta_missing_a_pow_counterexample` ($a = 2, b = 1, \beta = 1, w = 1, h = k = n = 1$), `not_summable_multiTwistedOzdenZeta_series_of_one_lt_norm` and `multiTwistedOzdenZeta_outside_disk_counterexample` ($a = 1, b = 1, \beta = 2, w = 1, h = k = 1$), and `multiTwistedOzdenZeta_zero_nat_ne_number` ($n = 0, a = 1, b = 1, \beta = 1/2, w = 1, h = k = 1$) in `ZetaInterpolation.lean`.
   - **Amended statements**: `multiTwistedOzdenNumber_eq_tsum_of_norm_lt_one`, `multiTwistedOzdenNumber_zero_shift_eq_tsum_of_norm_lt_one`, `multiTwistedOzdenZeta_neg_nat`, `multiTwistedOzdenZetaRealPow_neg_nat`, and `multiTwistedOzdenZetaRealPow_neg_nat_torsion` (`ZetaInterpolation.lean`).

## Source & Attribution

- **Title**: *A unification of the multiple twisted Euler and Genocchi numbers and polynomials associated with $p$-adic $q$-integral on $\mathbb{Z}_p$ at $q = -1$*
- **Author(s)**: Serkan Araci, Mehmet Acikgoz, Kyoung-Ho Park, Hassan Jolany
- **Copyright**: Copyright © 2012 Serkan Araci, Mehmet Acikgoz, Kyoung-Ho Park, Hassan Jolany (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1201.1315 (`arXiv:1201.1315v1`); published in *Bull. Malays. Math. Sci. Soc.* **37**(2) (2014), 543–554.
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes `arXiv:1201.1315v1` in Lean 4 inside `namespace Papers.arxiv_1201_1315`. Every definition, remark, identity, and theorem in Sections 1–3 of the source paper is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars or unproved conjecture assumptions.

Several equations and theorem statements in `arXiv:1201.1315v1` involve subtle convergence domains, parity conditions, non-singularity requirements, or omitted algebraic factors (such as denominator poles inside shifted complex disks, ultrametric continuity of $(-1)^{x+1}(\beta / a)^{bx}$ on $\mathbb{Z}_p$, odd conductor parity and $a^{-db}$ scaling in the Dirichlet-twisted fermionic limit, order-$1$ factors in the multinomial convolutions of Theorems 9 and 11, and the $a^{-hb}$ prefactor and global analytic continuation in Section 3). Each discrepancy is documented in `## Formalization Notes` alongside both a compiling counterexample to the literal printed expression and the proved sharp statement.

## Mathematical Architecture & Section Mapping

All declarations live in `namespace Papers.arxiv_1201_1315` and connect to shared upstream carriers (`PadicInt.fermionicQIntegral`, `PadicInt.fermionicIntegral`, `DirichletCharacter`, `Polynomial.euler`, `genocchiNumber`, `bernoulli`, `riemannZeta`, `dirichletEta`, and `TauCeti.Polylog.polylog`):

| Module | Source Coverage (`arXiv:1201.1315v1`) | Mathematical Content |
|:--- |:--- |:--- |
| `FermionicCore.lean` | §1 (`Eqs. (1.1)–(1.3)`, `Theorem 1`) & §2 (`Eqs. (2.1)–(2.7)`) | $n$-step parity shift on $\mathbb{Z}_p$, $p$-power torsion roots $T_p$ and locally constant characters $\phi_w$, continuous signed weight $(-1)^{x+1}(B/A)^x$, and single/$h$-fold fermionic exponential generating integrals. |
| `ProfiniteDirichlet.lean` | §1 (`lines 353–396`, `Theorem 7`, `Eq. (1.9)`) | Profinite ring $X_d = \varprojlim_N \mathbb{Z}/dp^N\mathbb{Z}$, isomorphisms $X_1 \simeq \mathbb{Z}_p$ and $X_d \simeq (\mathbb{Z}/d\mathbb{Z}) \times \mathbb{Z}_p$ for $\gcd(d, p) = 1$, unit locus $X^*$, and odd-conductor Dirichlet fermionic Riemann sum limits. |
| `OzdenSeries.lean` | §1 (`Definition 1`, `Eq. (1.4)`) & §2–3 (`Eqs. (2.3)–(2.6)`, `Remarks 2–3`, `Eq. (3.1)`) | Field-polymorphic formal exponential generating power series, polynomials, and numbers for single, twisted, and multiple twisted Ozden families, with specializations to Euler, Genocchi, and Bernoulli numbers/polynomials. |
| `OzdenIdentities.lean` | §1 (`Theorems 4–6`, `Remark 1`, `Definition 2`, `Theorem 8`) & §2 (`Theorems 9, 11`) | Shift-binomial expansion, reflection symmetry, multiplication/distribution formulas, Dirichlet-twisted Ozden generating series, and repaired multinomial convolution identities. |
| `WittBridges.lean` | §1 (`Theorems 1–6`) & §2 (`Definition 3`, `Theorems 9–11`) | Ultrametric `IsBoundedPadic` / `ultrametricEval` bridges, single and $h$-fold Witt-type moment formulas, and $p$-adic fermionic integral proofs of Theorems 4–6, 9, and 11. |
| `DirichletBridges.lean` | §1 (`Theorems 7–8`) & §1–2 witnesses | Ultrametric Dirichlet generating-series evaluations, $p$-adic integral proof of Theorem 8, rational-exponent corollaries, and joint non-vacuity witnesses over $\mathbb{Q}_3$ and $\mathbb{C}_3$. |
| `ComplexGenerating.lean` | §1 (`Definitions 1–2`), §2 (`Eq. (2.6)`), & §3 (`Eq. (3.1)`) | Complex-analytic generating functions, convergent `HasSum` Taylor expansions, real $(a, b) \in (\mathbb{R}^+)^2$ exponent specializations, and disk-pole counterexamples. |
| `AbelPolylog.lean` | §3 (`lines 1244–1285`) | Order-$K$ forward-difference Abel regularization `abelPolylogPart` continuing $\mathrm{Li}_s(z)$ to $\mathrm{Re}(s) > 1 - K$ across the closed punctured disk $\lVert z \rVert \le 1, z \ne 1$. |
| `MellinPolylog.lean` | §3 (`lines 1244–1285`) | Contour-deformed Mellin analytic continuation `mellinPolylogPart` of $\mathrm{Li}_s(z)$ on $\mathrm{Re}(s) > -K$ for all $z \ne 1$, including $\lVert z \rVert > 1$ and the cut $(1, \infty)$. |
| `PolylogZeta.lean` | §3 (`lines 1244–1285`) | Global entire continuation `polylogZeta` of $\mathrm{Li}_s(z)$ for $z \ne 1$ (and `riemannZeta` at $z = 1$), negative-integer evaluations, and bridges to `TauCeti.Polylog.polylog` and `dirichletEta`. |
| `ZetaInterpolation.lean` | §3 (`Eqs. (3.1)–(3.2)`, `Theorem 12`) | Stars-and-bars multiplicity polynomial `multiIndexCountPoly`, multiple twisted zeta function `multiTwistedOzdenZeta` / `multiTwistedOzdenZetaRealPow`, multi-index Dirichlet series equivalences, and negative-integer interpolation (`Theorem 12`). |

## Statement Correspondence

| Source Item (`main.tex`, `arXiv:1201.1315v1`) | Lean Declaration(s) |
|:--- |:--- |
| `Definition 1` (`Eq. (1.4)`, `main.tex:398–446`) | `ozdenGenSeries`, `ozdenPolyVal`, `ozdenNumber`, `hasSum_ozdenComplexPoly`, `hasSum_ozdenComplexPoly_realPow` |
| `Theorem 1` (`Eq. (1.5)`, `main.tex:463–501`) | `fermionicIntegral_twistedExpCont_eq_ultrametricEval_ozdenGenSeries`, `hasSum_fermionicIntegral_twistedExpCont_ozdenNumber` |
| `Theorem 2` (`main.tex:503–533`) | `fermionicIntegral_twistedPowCont_zero_add_eq`, `fermionicIntegral_twistedPowCont_zero_sub_eq` |
| `Theorem 3` (`Eq. (1.6)`, `main.tex:538–550`) | `fermionicIntegral_twistedPowCont_eq` |
| `Theorem 4` (`main.tex:555–583`) | `ozdenPolyVal_add_div_choose_eq_sum`, `ozdenPolyVal_add_div_choose_eq_sum_of_padic` |
| `Theorem 5` (`main.tex:587–617`) | `ozdenPolyVal_one_sub_inv`, `ozdenPolyVal_one_sub_inv_add_of_padic` |
| `Theorem 6` (`main.tex:628–673`) | `ozdenPolyVal_distribution`, `ozdenPolyVal_distribution_of_padic` |
| `Remark 1` (`main.tex:675–678`) | `ozdenPolyVal_distribution` (distribution attribution remark) |
| `Definition 2` (`Eq. (1.7)`, `main.tex:680–714`) | `dirichletOzdenGenSeries`, `dirichletOzdenPolyVal`, `hasSum_dirichletOzdenComplexFun`, `hasSum_dirichletOzdenComplexFun_realPow` |
| `Theorem 7` (`Eq. (1.8)`, `main.tex:723–773`) | `tendsto_dirichletFermionicSum_odd`, `tendsto_dirichletFermionicSum_eq_ultrametricEval`, `tendsto_dirichletFermionicSum_hasSum` |
| `Theorem 8` (`main.tex:796–857`) | `dirichletOzdenPolyVal_distribution`, `dirichletOzdenPolyVal_distribution_of_padic` |
| `Definition 3` (`Eq. (2.5)`, `main.tex:951–987`) | `iteratedFermionicIntegral_multiTwistedPowCont_zero_eq`, `iteratedFermionicIntegral_multiTwistedExpCont_eq_ultrametricEval` |
| `Remarks 2–3` (`main.tex:989–997`) | `multiTwistedOzdenNumber_one_h`, `multiTwistedOzdenNumber_one_h_one_w` |
| `Theorem 9` (`main.tex:999–1067`) | `multiTwistedOzdenNumber_eq_sum_piAntidiag`, `multiTwistedOzdenNumber_eq_sum_piAntidiag_of_padic` |
| `Theorem 10` (`Eq. (2.7)`, `main.tex:1080–1116`) | `iteratedFermionicIntegral_multiTwistedPowCont_eq` |
| `Theorem 11` (`main.tex:1129–1197`) | `multiTwistedOzdenPolyVal_eq_sum_piAntidiag`, `multiTwistedOzdenPolyVal_eq_sum_piAntidiag_of_padic` |
| `Theorem 12` (`main.tex:1263–1285`) | `multiTwistedOzdenZeta_neg_nat`, `multiTwistedOzdenZetaRealPow_neg_nat`, `multiTwistedOzdenZetaRealPow_neg_nat_torsion` |

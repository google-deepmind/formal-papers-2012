# Formalization of arXiv:1205.2854 (*$q$-Analogue of Genocchi Numbers and Polynomials of Higher Order*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer strictly to the compiled LaTeX source
`main.tex` of `arXiv:1205.2854v1` (Serkan Araci, Mehmet Acikgoz,
and Jong Jin Seo, *A new family of $q$-analogue of Genocchi numbers and polynomials of higher
order*, 2012; published in *Kyungpook Math. J.* 54 (2014), 131–141). Every counterexample uses
genuine complex numbers, matrices, meromorphic functions, and zeta functions satisfying all
standing assumptions of the paper (in particular $q \in \mathbb{C}$ with $0 < \lvert q \rvert < 1$).

---

### 1. Convergence disk of $e_q(z)$ for complex $q$ (Section 1, Eq. (2), lines 109–119)

- **Source statement (`arXiv:1205.2854v1`, lines 109–119):** Under the standing assumption
  $q \in \mathbb{C}$ with $\lvert q \rvert < 1$, the source states that for any $z \in \mathbb{C}$
  with $\lvert z \rvert < 1$,
  $$e_q(z) = \sum_{l=0}^{\infty} \frac{z^l}{[l]_q!}.$$
- **Discrepancy:** Since $[l]_q! = (q; q)_l / (1 - q)^l$ and $(q; q)_l \to (q; q)_\infty \neq 0$,
  the exact radius of convergence of $e_q(z)$ is $\lvert 1 - q \rvert^{-1}$, which contains the
  unit disk $\lvert z \rvert < 1$ whenever $q \in (0, 1)$ (or $\operatorname{Re}(q) \ge \frac{1}{2} \lvert q \rvert^2$),
  but is strictly smaller than $1$ when $\lvert 1 - q \rvert > 1$.
- **Counterexample (`Papers.arxiv_1205_2854.not_summable_qExp_term_neg_half` in `QCalculusFoundations.lean`):**
  At $q = -1/2$ ($\lvert q \rvert = 1/2 < 1$) and $z = 3/4$ ($\lvert z \rvert = 3/4 < 1$), we have
  $\lvert (1 - q) z \rvert = 9/8 > 1$, and the series $\sum_{l=0}^\infty z^l / [l]_q!$ fails to
  converge.
- **Amended statement (`Papers.arxiv_1205_2854.hasSum_qExp`, `Papers.arxiv_1205_2854.qExp_eq_inv_qPochhammerInf` in `QCalculusFoundations.lean`):**
  For $\lVert q \rVert < 1$ and $\lVert (1 - q) z \rVert < 1$, the series converges absolutely to
  $1 / ((1 - q) z; q)_\infty$.

---

### 2. Factor ordering in the $q$-commuting addition formula (Section 2, Theorem 2.3, lines 297–323)

- **Source statement (`arXiv:1205.2854v1`, lines 297–323):** For $q$-commuting variables $x, y$
  satisfying $y x = q x y$ and any $n \in \mathbb{N}_0$,
  $$G_{n,q}^{(\alpha)}(x + y) = \sum_{j=0}^{n} \binom{n}{j}_q y^{n-j} G_{j,q}^{(\alpha)}(x).$$
- **Discrepancy:** In lines 301–304, the derivation expands $e_q(z(x + y))$ as
  $e_q(z y) e_q(z x)$, reversing the factor order of Eq. (4)
  ($e_q(x + y) = e_q(x) e_q(y)$ when $y x = q x y$). Because $x$ and $y$ do not commute, moving
  $y^{n-j}$ to the left changes the $x y$-coefficient by a factor of $q$ starting at $n = 3$ for
  $\alpha = 1$ (and at $n = 2$ for $\alpha = 0$).
- **Counterexample (`Papers.arxiv_1205_2854.erratum_thm23_qComm_order_counterexample` in `HigherOrderQGenocchi.lean`):**
  In $M_2(\mathbb{C})$ at $q = 1/2$, the matrices
  $x = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ and
  $y = \begin{pmatrix} 1/2 & 0 \\ 0 & 1 \end{pmatrix}$ satisfy $y x = \frac{1}{2} x y$, yet for
  $\alpha = 1$ and $n = 3$,
  $G_{3,1/2}^{(1)}(x + y) \neq \sum_{j=0}^{3} \binom{3}{j}_{1/2} y^{3-j} G_{j,1/2}^{(1)}(x)$.
- **Amended statements (`Papers.arxiv_1205_2854.evalHigherQGenocchiAlg_add_of_qComm` and `Papers.arxiv_1205_2854.evalHigherQGenocchiAlg_add_of_qComm_symm` in `HigherOrderQGenocchi.lean`):**
  Over any associative $K$-algebra $A$, if $y x = q x y$ then
  $$G_{n,q}^{(\alpha)}(x + y) = \sum_{j=0}^{n} \binom{n}{j}_q G_{j,q}^{(\alpha)}(x)\, y^{n-j},$$
  whereas the left-multiplied form $\sum_{j=0}^{n} \binom{n}{j}_q y^{n-j} G_{j,q}^{(\alpha)}(x)$
  holds under the opposite relation $x y = q y x$.

---

### 3. Sign of the last term in $T_q(l)$ for Rubin's operator (Section 2, Theorem 2.5, Eq. (20), lines 428–457)

- **Source statement (`arXiv:1205.2854v1`, lines 448–457):** With Rubin's $q$-differential
  operator Eq. (18),
  $$\partial_q(f)(x) = \frac{f(q^{-1}x) + f(-q^{-1}x) - f(qx) + f(-qx) - 2 f(-x)}{2(1 - q)x},$$
  Theorem 2.5 defines
  $T_q(l) = q^{-l} + (-1)^l q^{-l} - q^l + (-1)^l q^l + 2(-1)^l$ and asserts
  $$\partial_q G_{n,q}^{(\alpha)}(x) = \frac{1}{2(1 - q)} \sum_{l=0}^{n} \binom{n}{l}_q T_q(l) x^{l-1} G_{n-l,q}^{(\alpha)}.$$
- **Discrepancy:** Evaluating the term $-2 f(-x)$ of Eq. (18) on $f(x) = x^l$
  gives $-2(-x)^l = -2(-1)^l x^l$, not $+2(-1)^l x^l$. With $+2(-1)^l$, one gets $T_q(0) = 4 \neq 0$,
  so the formula gives a nonzero $x^{-1}$ contribution on constant polynomials.
- **Counterexample (`Papers.arxiv_1205_2854.erratum_thm25_rubin_sign_counterexample` in `HigherOrderQGenocchi.lean`):**
  At $q = 1/2$, $\alpha = 1$, $n = 2$, and $x = 1$, $\partial_{1/2} G_{2,1/2}^{(1)}(1) = 9/8$
  (from $\widetilde{T}_q$), whereas the stated right-hand side with $T_q$ evaluates to $-45/8 \neq 9/8$.
- **Amended statement (`Papers.arxiv_1205_2854.rubinQDeriv_higherQGenocchiEval` in `HigherOrderQGenocchi.lean`):**
  Defining $\widetilde{T}_q(l) = q^{-l} + (-1)^l q^{-l} - q^l + (-1)^l q^l - 2(-1)^l$
  (`Papers.arxiv_1205_2854.rubinCoeff`), the identity holds for all $\lVert q \rVert < 1$, $\alpha, n \in \mathbb{N}$,
  and $x \neq 0$ (as well as for $q \neq 0$ with $0 < \lVert q \rVert < 1$).

---

### 4. Even–odd decomposition of $\partial_q G_{n,q}^{(\alpha)}(x)$ and resulting sum identity (Section 2, Theorem 2.6, Eq. (21), lines 459–488, and Corollary 2.7, lines 493–503)

- **Source statements (`arXiv:1205.2854v1`, lines 472–503):** Theorem 2.6 asserts
  $$\partial_q G_{n,q}^{(\alpha)}(x) = \frac{1}{1 - q}\sum_{l=0}^{\lfloor n/2 \rfloor}\binom{n}{2l}_q (q^{-2l} + 1) G_{n-2l,q}^{(\alpha)} + \frac{1}{1 - q}\sum_{l=0}^{\lfloor (n-1)/2 \rfloor}\binom{n}{2l+1}_q (q^{2l+1} + 1) G_{n-1-2l,q}^{(\alpha)},$$
  and Corollary 2.7 equates $\sum_{l=0}^n \binom{n}{l}_q T_q(l) x^{l-1} G_{n-l,q}^{(\alpha)}$ to
  twice the right-hand side (without the factor $(1 - q)^{-1}$).
- **Discrepancies:** Three issues affect Eq. (21) and Corollary 2.7:
  1. Both inherit the $+2(-1)^l$ sign from Theorem 2.5 (producing $q^{-2l} + 1$ and $q^{2l+1} + 1$
     instead of $q^{-2l} - 1$ and $1 - q^{2l+1}$).
  2. The monomial factors $x^{2l-1}$ and $x^{2l}$ were omitted from the right-hand sides.
  3. Between the derivation (line 464, coefficient $\frac{1}{q - 1}$) and Theorem 2.6 (line 484,
     coefficient $\frac{1}{1 - q}$) / Corollary 2.7 (line 499), the sign of the odd-index sum was
     reversed.
- **Counterexamples (`Papers.arxiv_1205_2854.erratum_thm26_even_odd_counterexample` and `Papers.arxiv_1205_2854.erratum_cor27_identity_counterexample` in `HigherOrderQGenocchi.lean`):**
  At $q = 1/2$, $\alpha = 1$, and $x = 2$:
  - for $n = 1$, `erratum_thm26_even_odd_counterexample` shows that Eq. (21) fails
    ($0 \neq 3$);
  - for $n = 2$, `erratum_cor27_identity_counterexample` shows that Corollary 2.7 fails
    ($-9/2 \neq 9/8$).
- **Amended statements (`Papers.arxiv_1205_2854.rubinQDeriv_higherQGenocchiEval_even_odd`, `Papers.arxiv_1205_2854.sum_qBinom_rubinCoeff_eq_even_odd`, and `Papers.arxiv_1205_2854.sum_qBinom_rubinCoeffPaper_eq_even_odd` in `HigherOrderQGenocchi.lean`):**
  With $\widetilde{T}_q$, restored powers $x^{2l-1}$ and $x^{2l}$, and proper signs (using
  `Finset.range ((n + 1) / 2)` for the odd sum so $n = 0$ is empty),
  $$\partial_q G_{n,q}^{(\alpha)}(x) = \frac{1}{1 - q}\sum_{l=0}^{\lfloor n/2 \rfloor}\binom{n}{2l}_q (q^{-2l} - 1) x^{2l-1} G_{n-2l,q}^{(\alpha)} + \frac{1}{1 - q}\sum_{l=0}^{\lfloor (n-1)/2 \rfloor}\binom{n}{2l+1}_q (1 - q^{2l+1}) x^{2l} G_{n-1-2l,q}^{(\alpha)}.$$
  Corollary 2.8 ($\lim_{q \to 1^-} \partial_q G_{n,q}^{(\alpha)}(x) = n G_{n-1}^{(\alpha)}(x)$)
  remains true as stated (`Papers.arxiv_1205_2854.tendsto_rubinQDeriv_higherQGenocchiEval_eq_higherGenocchiPoly`).

---

### 5. Pole lattice and residue factor in the $q$-analogue of Miličić's Lemma (Section 2, Lemma 2.9, lines 531–616)

- **Source statement (`arXiv:1205.2854v1`, lines 531–565):** For $\sum_{n=0}^\infty \lvert a_{n,q} \rvert < \infty$
  and $\lambda = \{-n \mid n \in \mathbb{N}_0,\, a_{n,q} \neq 0\}$, Lemma 2.9 asserts that
  $g_q(z) = \sum_{n=0}^\infty \frac{a_{n,q}}{[z + n]_q}$ converges absolutely on
  $\mathbb{C} \setminus \lambda$ and uniformly on bounded subsets of $\mathbb{C} \setminus \lambda$,
  has simple poles at $\lambda$, and satisfies $\operatorname{Res}(g_q, -n) = a_{n,q}$ for $-n \in \lambda$.
- **Discrepancies:**
  1. For $0 < \lvert q \rvert < 1$, the denominator $[z + n]_q = (1 - q^{z+n})/(1 - q)$ is
     $\frac{2\pi i}{\log q}$-periodic, so its zero set is the vertical lattice
     $\Lambda = \{-n + \frac{2\pi i k}{\log q} \mid n \in \mathbb{N}_0,\, a_{n,q} \neq 0,\, k \in \mathbb{Z}\}$,
     not merely $\lambda$. Accordingly, $g_q$ has simple poles throughout $\Lambda$, and uniform
     convergence holds on compact subsets of $\mathbb{C} \setminus \Lambda$ (or bounded sets whose
     closure avoids $\Lambda$), rather than arbitrary bounded subsets of $\mathbb{C} \setminus \lambda$.
  2. Since $\frac{d}{dz}[z + n]_q \big|_{z = -n} = \frac{-\log q}{1 - q} = \frac{\log q}{q - 1} \neq 1$,
     the residue at every pole $-n + \frac{2\pi i k}{\log q} \in \Lambda$ is
     $\frac{q - 1}{\log q}\, a_{n,q}$, not $a_{n,q}$.
  3. (Proof note, lines 571–589): The identity $[z + n]_q = [z]_q + q^z [n]_q$ has exponent $z$
     (not $z n$), and $[n]_q \to (1 - q)^{-1}$ stays bounded rather than exceeding arbitrary $R$;
     convergence follows directly because $[z + n]_q \to (1 - q)^{-1} \neq 0$ uniformly on bounded
     sets.
- **Counterexamples (`Papers.arxiv_1205_2854.erratum_milicic_extra_pole` and `Papers.arxiv_1205_2854.erratum_milicic_residue_ne` in `MeromorphicGamma.lean`):**
  For $q = 1/2$ and $a_0 = 1$, $a_n = 0$ ($n \ge 1$), the point $z_0 = 2\pi i / \log(1/2) \notin \lambda = \{0\}$
  is a simple pole of $g_{1/2}$, and $\operatorname{Res}(g_{1/2}, 0) = \frac{1}{2 \log 2} \neq 1 = a_0$.
- **Amended statements (`Papers.arxiv_1205_2854.summable_norm_qMilicicSeries_term`, `Papers.arxiv_1205_2854.tendstoUniformlyOn_qMilicicSeries`, `Papers.arxiv_1205_2854.meromorphicOn_qMilicicSeries`, `Papers.arxiv_1205_2854.meromorphicOrderAt_qMilicicSeries_pole`, `Papers.arxiv_1205_2854.residue_qMilicicSeries_pole`, and `Papers.arxiv_1205_2854.residue_qMilicicSeries_neg_nat` in `MeromorphicGamma.lean`):**
  All convergence, meromorphicity, simple-pole, and residue statements hold on $\mathbb{C}$ with
  pole lattice $\Lambda$ and exact residue $\frac{q - 1}{\log q}\, a_n$.

---

### 6. Missing $(q - 1) / \log q$ factor in the residues of $\Gamma_q$ (Section 2, Theorem 2.10, Eq. (22), lines 660–671)

- **Source statement (`arXiv:1205.2854v1`, lines 660–671):** For $j \in \mathbb{N}_0$,
  $$\operatorname{Res}(\Gamma_q, -j) = \frac{(-1)^j q^{\binom{j+1}{2}}}{[j]_q!}.$$
- **Discrepancy:** Because the derivation invokes Lemma 2.9 without the factor $(q - 1) / \log q$,
  Eq. (22) omits $(q - 1) / \log q$.
- **Counterexample (`Papers.arxiv_1205_2854.erratum_qGamma_residue_ne` in `MeromorphicGamma.lean`):**
  At $q = 1/2$ and $j = 0$, $\operatorname{Res}(\Gamma_{1/2}, 0) = \frac{1}{2 \log 2} \neq 1$.
- **Amended statement (`Papers.arxiv_1205_2854.residue_qGamma_neg_nat` and `Papers.arxiv_1205_2854.tendsto_residue_qGamma_neg_nat` in `MeromorphicGamma.lean`):**
  For all $q \in (0, 1)$ and $j \in \mathbb{N}_0$,
  $$\operatorname{Res}(\Gamma_q, -j) = \frac{q - 1}{\log q} \cdot \frac{(-1)^j q^{\binom{j+1}{2}}}{[j]_q!}.$$
  Since $(q - 1) / \log q \to 1$ as $q \to 1^-$, the limiting claim
  $\lim_{q \to 1^-} \operatorname{Res}(\Gamma_q, -j) = (-1)^j / j!$ (lines 673–679) holds as
  stated.

---

### 7. Convergence domain, $q$-exponent, and classical-vs-$q$ polynomial value in $\Im_q(-n, x : \alpha)$ (Section 2, Definition 1 and Theorem 2.11, lines 681–724)

- **Source statements (`arXiv:1205.2854v1`, lines 698–724):** Definition 1 defines
  $$\Im_q(z, x : \alpha) = [2]_q^\alpha \sum_{l_1, \dots, l_\alpha = 0}^{\infty} \frac{(-1)^{l_1 + \dots + l_\alpha}}{\bigl(q x + q \sum_{k=1}^{\alpha} l_k\bigr)^z},$$
  and Theorem 2.11 asserts
  $$\Im_q(-n, x : \alpha) = \frac{q^{-n} G_{n+\alpha, q}^{(\alpha)}(x)}{[\alpha]_q! \binom{n+\alpha}{\alpha}_q}.$$
- **Discrepancies:**
  1. The defining multiple Dirichlet series converges absolutely for $\operatorname{Re}(z) > \alpha$
     (with $q > 0$, $x > 0$, $\alpha \ge 1$) and requires analytic continuation to evaluate at
     $z = -n$.
  2. Factoring out $q$ gives $(q x + q \sum_k l_k)^{-z} = q^{-z} (x + \sum_k l_k)^{-z}$, so at
     $z = -n$ the prefactor is $q^{-(-n)} = q^{n}$, not $q^{-n}$.
  3. More fundamentally, lines 687–690 apply the addition identity $e_q(a) e_q(b) = e_q(a + b)$ to
     commuting complex arguments, which does not hold for $q \neq 1$
     (`Papers.arxiv_1205_2854.not_qExp_add_comm_witness`). Consequently, $\Im_q(z, x : \alpha)$ is $[2]_q^\alpha q^{-z}$
     times the classical (non-$q$) multiple alternating Hurwitz zeta function
     $\zeta_E^{(\alpha)}(z, x)$, whose analytic continuation at $z = -n$ interpolates the
     *classical* higher-order Genocchi polynomials $G_{n+\alpha}^{(\alpha)}(x)$ rather than
     $G_{n+\alpha, q}^{(\alpha)}(x)$.
- **Counterexamples (`Papers.arxiv_1205_2854.erratum_thm211_neg_one_counterexample`, `Papers.arxiv_1205_2854.erratum_thm211_neg_two_counterexample`, and `Papers.arxiv_1205_2854.higherQGenocchiEval_half_one_three_one_ne_zero` in `AnalyticBridges.lean`):**
  At $q = 1/2$, $\alpha = 1$, and $x = 1$:
  - for $n = 1$, $\Im_{1/2}(-1, 1 : 1) = 3/16 \neq 3/4$;
  - for $n = 2$, $\Im_{1/2}(-2, 1 : 1) = 0$ whereas $G_{3, 1/2}^{(1)}(1) \neq 0$ (the stated
    right-hand side equals $3/8 \neq 0$), showing that the discrepancy persists independently of
    any scalar power of $q$.
- **Amended statement (`Papers.arxiv_1205_2854.qHurwitzZeta_neg_nat_all`, `Papers.arxiv_1205_2854.tendsto_qHurwitzZeta_neg_nat_nhdsLT_one`, and `Papers.arxiv_1205_2854.tendsto_qHurwitzZeta_sub_rhs_nhdsLT_one` in `AnalyticBridges.lean`):**
  For all $q \in \mathbb{R}$, $x > 0$, $\alpha \ge 1$, and $n \in \mathbb{N}$ (including $n = 0$),
  $$\Im_q(-n, x : \alpha) = \left(\frac{[2]_q}{2}\right)^\alpha q^n \frac{G_{n+\alpha}^{(\alpha)}(x)}{\alpha! \binom{n+\alpha}{\alpha}}.$$
  In the classical limit $q \to 1^-$, both $\Im_q(-n, x : \alpha)$ and the paper's right-hand side
  converge to the same value $G_{n+\alpha}^{(\alpha)}(x) / (\alpha! \binom{n+\alpha}{\alpha})$.

## Source & Attribution

- **Title**: *A new family of $q$-analogue of Genocchi numbers and polynomials of higher order*
- **Authors**: Serkan Araci, Mehmet Acikgoz, Jong Jin Seo
- **Copyright**: Copyright © 2012 Serkan Araci, Mehmet Acikgoz, Jong Jin Seo (retained by the authors under the license below)
- **Source**: [`https://arxiv.org/abs/1205.2854`](https://arxiv.org/abs/1205.2854) (`arXiv:1205.2854v1`, submitted 2012-05-13; published in *Kyungpook Math. J.* 54 (2014), 131–141; staged source in `main.tex`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0), canonical license summary at [`https://creativecommons.org/licenses/by/3.0/`](https://creativecommons.org/licenses/by/3.0/) and full legal code at [`https://creativecommons.org/licenses/by/3.0/legalcode`](https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed as-is without warranties of any kind (see Sections 5–6 of the CC BY 3.0 legal code at [`https://creativecommons.org/licenses/by/3.0/legalcode`](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1205_2854/` and `Papers/arxiv_1205_2854.lean`, together with this `README.md`, are an AI-generated Lean 4 formalization adapted from `arXiv:1205.2854v1`. Mathematical definitions, statements, and proofs have been translated and formally verified in Lean 4, with corrected statements and machine-checked counterexamples supplied where statements in the preprint require repair (see `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

- **Umbrella module**: `Papers.arxiv_1205_2854` ([`Papers/arxiv_1205_2854.lean`](Papers/arxiv_1205_2854/))
- **Axioms**: Every theorem in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only; zero external axioms, zero `sorry`s, and zero open-conjecture hypotheses are used.
- **Coverage**: All formalizable definitions, equations, lemmas, theorems, and corollaries in the compiled TeX body of `main.tex` (`arXiv:1205.2854v1`) are formalized. Where a compiled statement in `arXiv:1205.2854v1` does not hold literally (convergence disk of $e_q$ for complex $q$, noncommutative factor order in Theorem 2.3, sign and omitted powers in Theorems 2.5–2.6 and Corollary 2.7, pole lattice and $(q - 1)/\log q$ residue factor in Lemma 2.9 and Theorem 2.10, and the negative-integer evaluation of $\Im_q$ in Theorem 2.11), we formalize the sharp amended theorem together with a compiling counterexample on genuine mathematical objects satisfying all standing assumptions of the paper (detailed in `## Formalization Notes`).
- **Upstream mathematical libraries used**:
  - `Mathlib`: formal power series (`PowerSeries`), univariate polynomials (`Polynomial`), complex analytic and meromorphic functions (`AnalyticAt`, `MeromorphicOn`, `meromorphicOrderAt`), matrices (`Matrix`), and Hurwitz zeta functions (`HurwitzZeta.hurwitzZeta`).
  - `TauCeti`: finite and infinite $q$-Pochhammer symbols (`TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`) and complex contour residues (`TauCeti.Contour.residue`).
  - `PaperLib`: characteristic-free $q$-analogues (`QAnalogue.qInt`, `QAnalogue.qFactorial`, `QAnalogue.qBinom`), Jackson $q$-derivatives, $q$-integrals, $q$-Gamma, and classical $q \to 1^-$ limits (`QCalculus.qDeriv`, `QCalculus.jacksonIntegral`, `QCalculus.qGamma`, `QCalculus.qNumber`, `QCalculus.hasSum_inv_qPochhammer_mul_pow`, `QCalculus.hasSum_euler_qPochhammerInf`), classical Genocchi and Euler polynomials (`genocchiNumber`, `Polynomial.genocchi`, `Polynomial.euler`), and Lerch/Dirichlet eta functions (`lerchZeta`, `dirichletEta`).

## Module Inventory

| Module | Scope |
|:--- |:--- |
| [`Papers.arxiv_1205_2854`](Papers/arxiv_1205_2854/) | Top-level paper umbrella re-exporting all 5 submodules |
| [`QCalculusFoundations.lean`](Papers/arxiv_1205_2854/QCalculusFoundations.lean) | Jackson $q$-exponentials $e_q, E_q$, base inversion $e_{1/q} = E_q$, sharp convergence disk, noncommutative $q$-binomial & $q$-exponential addition law ($y x = q x y$), iterated $q$-derivatives and Jackson integrals of powers, improper Jackson integrals, $q$-Mellin transform, and $q$-Gamma integral representations (Eqs. (1)–(8) & (14)–(17)) |
| [`HigherOrderQGenocchi.lean`](Papers/arxiv_1205_2854/HigherOrderQGenocchi.lean) | Formal generating series $S_q(t:\alpha), S_q(x,t:\alpha)$, higher-order $q$-Genocchi numbers/polynomials, operator identity (Eq. (10)), Theorems 2.1–2.4, Rubin's $q$-differential operator $\partial_q$ and its classical limit, amended Theorems 2.5–2.6 and Corollary 2.7, $q \to 1^-$ limits, and counterexamples |
| [`MeromorphicGamma.lean`](Papers/arxiv_1205_2854/MeromorphicGamma.lean) | Repaired $q$-analogue of Miličić's Lemma (Lemma 2.9) on the vertical pole lattice $\Lambda$, meromorphic continuation and exact residues of $\Gamma_q$ at $-j$ (Theorem 2.10, Eq. (22)), classical residue limit $(-1)^j / j!$, unit Jackson integral expansion, and counterexamples |
| [`HigherOrderGenocchi.lean`](Papers/arxiv_1205_2854/HigherOrderGenocchi.lean) | Classical higher-order Euler and Genocchi polynomials $E_n^{(\alpha)}(x), G_n^{(\alpha)}(x)$, alternating and multiple alternating Hurwitz zeta functions $\zeta_E^{(\alpha)}(z, x)$, and Definition 1's $q$-Hurwitz-Zeta type function $\Im_q(z, x : \alpha)$ with negative-integer evaluations for $n \ge 1$ |
| [`AnalyticBridges.lean`](Papers/arxiv_1205_2854/AnalyticBridges.lean) | Exact $q = 1$ / $q \to 1^-$ bridges (full Corollary 2.8), analytic generating-series convergence for Eqs. (9) & (11), global meromorphic decomposition of $\Gamma_q$, extension of $\Im_q(-n, x : \alpha)$ interpolation to all $n \in \mathbb{N}$ (including $n = 0$), Theorem 2.11 counterexamples, and $q \to 1^-$ asymptotic recovery |

## Source-to-Lean Correspondence

| Source Location (`main.tex`, `arXiv:1205.2854v1`) | Paper Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 1, Eq. (1) & lines 97–106 | Jackson $q$-derivative $D_q$, $D_q x^n = [n]_q x^{n-1}$, $D_q^n x^n = [n]_q!$ | `QCalculus.qDeriv`, `QCalculus.qDeriv_pow`; `QCalculusFoundations.lean`: `Papers.arxiv_1205_2854.iterate_qDeriv_pow`, `Papers.arxiv_1205_2854.iterate_qDeriv_pow_self` |
| Section 1, Eq. (2) & Eq. (3) (lines 109–127) | Jackson $q$-exponentials $e_q, E_q$, $[l]_{1/q}! = q^{-\binom{l}{2}} [l]_q!$, $e_{1/q} = E_q$, sharp disk | `QCalculusFoundations.lean`: `Papers.arxiv_1205_2854.qExp`, `Papers.arxiv_1205_2854.qExp₂`, `Papers.arxiv_1205_2854.qFactorial_inv`, `Papers.arxiv_1205_2854.qExp_inv_eq_qExp₂`, `Papers.arxiv_1205_2854.hasSum_qExp`, `Papers.arxiv_1205_2854.hasSum_qExp₂`, `Papers.arxiv_1205_2854.not_summable_qExp_term_neg_half` |
| Section 1, Eq. (4) (lines 129–133) | Noncommutative $q$-exponential law $e_q(x + y) = e_q(x) e_q(y)$ for $y x = q x y$ | `QCalculusFoundations.lean`: `Papers.arxiv_1205_2854.add_pow_of_qComm`, `Papers.arxiv_1205_2854.qExpAlg`, `Papers.arxiv_1205_2854.qExpAlg_add_of_qComm`, `Papers.arxiv_1205_2854.exists_noncomm_matrix_qComm_qExpAlg_add` |
| Section 1, Eqs. (5)–(8) (lines 135–161) | Jackson $q$-integral, power rule, FTC $D_q \int_0^x f d_q t = f(x)$, $q$-Leibniz rule | `QCalculus.jacksonIntegral`, `QCalculus.qDeriv_jacksonIntegral`, `QCalculus.qDeriv_mul'`; `QCalculusFoundations.lean`: `Papers.arxiv_1205_2854.jacksonIntegral_pow`, `Papers.arxiv_1205_2854.jacksonIntegral_cpow` |
| Section 2, Eqs. (9)–(11) (lines 197–247) | Higher-order $q$-Genocchi generating series, operator identity (Eq. (10)), $q \to 1^-$ limit | `HigherOrderQGenocchi.lean`: `Papers.arxiv_1205_2854.qGenocchiGenSeries`, `Papers.arxiv_1205_2854.qGenocchiPolyGenSeries`, `Papers.arxiv_1205_2854.higherQGenocchiNumber`, `Papers.arxiv_1205_2854.higherQGenocchiEval`, `Papers.arxiv_1205_2854.sum_div_qFactorial_mul_iterate_qDeriv_pow`, `Papers.arxiv_1205_2854.tendsto_higherQGenocchiEval_one_nhdsLT_one`; `AnalyticBridges.lean`: `Papers.arxiv_1205_2854.exists_pos_radius_hasSum_higherQGenocchiNumber`, `Papers.arxiv_1205_2854.exists_pos_radius_hasSum_higherQGenocchiEval` |
| Section 2, Theorem 2.1 (lines 260–271) | Binomial expansion $G_{j,q}^{(\alpha)}(x) = \sum_{n=0}^j \binom{j}{n}_q x^{j-n} G_{n,q}^{(\alpha)}$ | `HigherOrderQGenocchi.lean`: `Papers.arxiv_1205_2854.higherQGenocchiEval_eq_sum`, `Papers.arxiv_1205_2854.higherQGenocchiEval_eq_sum_of_norm_lt_one`, `Papers.arxiv_1205_2854.eval_higherQGenocchiPoly` |
| Section 2, Theorem 2.2 (lines 284–295) | $q$-Appell relation $D_q G_{n,q}^{(\alpha)}(x) = [n]_q G_{n-1,q}^{(\alpha)}(x)$ | `HigherOrderQGenocchi.lean`: `Papers.arxiv_1205_2854.qDeriv_higherQGenocchiEval` |
| Section 2, Theorem 2.3 (lines 297–323) | Noncommutative $q$-addition formula (repaired factor order + counterexample) | `HigherOrderQGenocchi.lean`: `Papers.arxiv_1205_2854.evalHigherQGenocchiAlg_add_of_qComm`, `Papers.arxiv_1205_2854.evalHigherQGenocchiAlg_add_of_qComm_symm`, `Papers.arxiv_1205_2854.erratum_thm23_qComm_order_counterexample` |
| Section 2, Theorem 2.4, Eqs. (12)–(13) (lines 325–361) | Order-addition convolution $G_{l,q}^{(\alpha+\beta)}(x) = \sum_{n=0}^l \binom{l}{n}_q G_{n,q}^{(\alpha)} G_{l-n,q}^{(\beta)}(x)$ | `HigherOrderQGenocchi.lean`: `Papers.arxiv_1205_2854.higherQGenocchiEval_add_order` |
| Section 2, Eqs. (14)–(17) (lines 365–408) | Jackson $q$-Gamma, integral representations, improper $q$-integral, $q$-Mellin transform | `QCalculus.qGamma`, `QCalculus.qGamma_add_one`, `QCalculus.qGamma_one`, `QCalculus.tendsto_qGamma`; `QCalculusFoundations.lean`: `Papers.arxiv_1205_2854.jacksonIntegralInf`, `Papers.arxiv_1205_2854.qMellin`, `Papers.arxiv_1205_2854.qGamma_eq_jacksonIntegral`, `Papers.arxiv_1205_2854.qGamma_eq_jacksonIntegralInf` |
| Section 2, Eqs. (18)–(19) (lines 410–426) | Rubin's $q$-differential operator $\partial_q$ and limit $\lim_{q \to 1} \partial_q f(x) = f'(x)$ | `HigherOrderQGenocchi.lean`: `Papers.arxiv_1205_2854.rubinQDeriv`, `Papers.arxiv_1205_2854.rubinQDeriv_pow`, `Papers.arxiv_1205_2854.tendsto_rubinQDeriv_of_hasDerivAt` |
| Section 2, Theorem 2.5 (Eq. (20)), Theorem 2.6 (Eq. (21)), Corollary 2.7 (lines 428–503) | Action of $\partial_q$ on $G_{n,q}^{(\alpha)}(x)$ and even/odd split (repaired + counterexamples) | `HigherOrderQGenocchi.lean`: `Papers.arxiv_1205_2854.rubinCoeff`, `Papers.arxiv_1205_2854.rubinQDeriv_higherQGenocchiEval`, `Papers.arxiv_1205_2854.rubinQDeriv_higherQGenocchiEval_even_odd`, `Papers.arxiv_1205_2854.sum_qBinom_rubinCoeff_eq_even_odd`, `Papers.arxiv_1205_2854.erratum_thm25_rubin_sign_counterexample`, `Papers.arxiv_1205_2854.erratum_thm26_even_odd_counterexample`, `Papers.arxiv_1205_2854.erratum_cor27_identity_counterexample` |
| Section 2, Corollary 2.8 (lines 507–526) | Classical limit $\lim_{q \to 1^-} \partial_q G_{n,q}^{(\alpha)}(x) = n G_{n-1}^{(\alpha)}(x)$ | `AnalyticBridges.lean`: `Papers.arxiv_1205_2854.tendsto_rubinQDeriv_higherQGenocchiEval_eq_higherGenocchiPoly` |
| Section 2, Lemma 2.9 (lines 531–616) | $q$-analogue of Miličić's Lemma (repaired pole lattice & residue + counterexamples) | `MeromorphicGamma.lean`: `Papers.arxiv_1205_2854.qPoleLattice`, `Papers.arxiv_1205_2854.qMilicicSeries`, `Papers.arxiv_1205_2854.summable_norm_qMilicicSeries_term`, `Papers.arxiv_1205_2854.tendstoUniformlyOn_qMilicicSeries`, `Papers.arxiv_1205_2854.meromorphicOn_qMilicicSeries`, `Papers.arxiv_1205_2854.meromorphicOrderAt_qMilicicSeries_pole`, `Papers.arxiv_1205_2854.residue_qMilicicSeries_neg_nat`, `Papers.arxiv_1205_2854.erratum_milicic_extra_pole`, `Papers.arxiv_1205_2854.erratum_milicic_residue_ne` |
| Section 2, Theorem 2.10, Eq. (22) & lines 618–679 | Meromorphic continuation & residues of $\Gamma_q$ (repaired + counterexample + $q \to 1^-$ limit) | `MeromorphicGamma.lean`: `Papers.arxiv_1205_2854.meromorphicOn_qGamma`, `Papers.arxiv_1205_2854.meromorphicOrderAt_qGamma_neg_nat`, `Papers.arxiv_1205_2854.residue_qGamma_neg_nat`, `Papers.arxiv_1205_2854.erratum_qGamma_residue_ne`, `Papers.arxiv_1205_2854.tendsto_residue_qGamma_neg_nat`, `Papers.arxiv_1205_2854.jacksonIntegral_unit_qGamma_eq_qMilicicSeries`; `AnalyticBridges.lean`: `Papers.arxiv_1205_2854.qGamma_eq_jacksonIntegralFromOne_add_qMilicicSeries` |
| Section 2, Definition 1 & Theorem 2.11 (lines 681–724) | $q$-Hurwitz-Zeta type function $\Im_q(z, x : \alpha)$ and negative-integer evaluation (repaired + counterexamples + $q \to 1^-$ agreement) | `HigherOrderGenocchi.lean`: `Papers.arxiv_1205_2854.higherGenocchiPoly`, `Papers.arxiv_1205_2854.altMultipleHurwitzZeta`, `Papers.arxiv_1205_2854.qHurwitzZeta`, `Papers.arxiv_1205_2854.qHurwitzZeta_eq_tsum`, `Papers.arxiv_1205_2854.qHurwitzZeta_neg_nat`; `AnalyticBridges.lean`: `Papers.arxiv_1205_2854.qHurwitzZeta_neg_nat_all`, `Papers.arxiv_1205_2854.not_qExp_add_comm_witness`, `Papers.arxiv_1205_2854.erratum_thm211_neg_one_counterexample`, `Papers.arxiv_1205_2854.erratum_thm211_neg_two_counterexample`, `Papers.arxiv_1205_2854.tendsto_qHurwitzZeta_sub_rhs_nhdsLT_one` |

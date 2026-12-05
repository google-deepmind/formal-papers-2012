# Formalization of `arXiv:1208.0589v1` — *Dirichlet's type of twisted Eulerian polynomials in connection with twisted Eulerian-$\mathcal{L}$-function*

## Formalization Notes

Source: `main.tex` — Serkan Araci and Mehmet Acikgoz, *"Dirichlet's
type of twisted Eulerian polynomials in connection with twisted Eulerian-$\mathcal{L}$-function"*,
`arXiv:1208.0589v1` ([https://arxiv.org/abs/1208.0589v1](https://arxiv.org/abs/1208.0589v1)).

All items below concern compiled text in `arXiv:1208.0589v1` prior to `\end{document}` and are
accompanied by compiling Lean 4 counterexamples on genuine carriers satisfying the paper's standing
assumptions, together with the corresponding amended Lean theorems.

---

### 1. Exponent Sign in the Introductory Eulerian Generating Function (Section 1, Equation `(1)`)

- **Source location**: `main.tex` (`arXiv:1208.0589v1`),
  Section 1, Equation `(1)` (lines 71–75), compared with Equation `(2)` (lines 80–88) and
  Equation `(8)` (lines 307–310).
- **Note**:
  Equation `(1)` writes the exponential generating function of the classical Eulerian polynomials
  $\mathcal{A}_n(x)$ as
  $$\sum_{n=0}^{\infty} \mathcal{A}_n(x)\frac{t^n}{n!} = \frac{1 - x}{e^{t(1 - x)} - x},$$
  whereas Equation `(2)` states the umbral recurrence
  $(\mathcal{A}(t) + (t - 1))^n - t\mathcal{A}_n(t) = 0$ for $n \ne 0$ (with $1 - t$ at $n = 0$),
  and Equation `(8)` states Kim et al.'s Witt formula
  $I_{-q^{-1}}(x^n) = \frac{(-1)^n}{(1 + q)^n}\mathcal{A}_n(-q)$. Multiplying Equation `(2)` by
  $u^n / n!$ and summing over $n \ge 0$ yields the standard Foata generating kernel
  $\frac{1 - x}{e^{t(x - 1)} - x}$ rather than $\frac{1 - x}{e^{t(1 - x)} - x}$. At $x = 0$, the
  printed kernel $\frac{1}{e^t} = e^{-t}$ has $t^1$-coefficient $-1$, for which the left-hand side
  of Equation `(2)` at $n = 1, t = 0$ evaluates to $(-1 + (0 - 1)) - 0 = -2 \ne 0$.
- **Lean counterexample**: `Papers.arxiv_1208_0589.Polynomial.not_printed_foataEulerianPoly_egf`
  (`Papers/arxiv_1208_0589/EulerianWitt.lean`).
- **Amended Lean theorems**: `Papers.arxiv_1208_0589.Polynomial.foataEulerianPoly_umbral`,
  `Papers.arxiv_1208_0589.Polynomial.mk_eval_foataEulerianPoly_div_factorial_mul`,
  `Papers.arxiv_1208_0589.Polynomial.mk_eval_foataEulerianPoly_div_factorial`, and
  `Papers.arxiv_1208_0589.PadicInt.fermionicQIntegral_pow_eq_foataEulerianPoly`
  (`Papers/arxiv_1208_0589/EulerianWitt.lean`).

---

### 2. Factor of $q^2$ in the Inverted-$q$ $d$-Step Shift, Witt Formulas, and Multiplication Identity (Section 1, lines 323–326; Section 2, Equations `(10)` and `(11)`, Theorems 2.2 and 2.6)

- **Source location**: `main.tex` (`arXiv:1208.0589v1`):
  - Section 1, unnumbered untwisted Witt display (lines 323–326, paired with Equation `(9)`),
  - Section 2, Equation `(10)` (lines 338–342),
  - Section 2, Equation `(11)` (lines 366–371),
  - Section 2, Theorem 2.2 / Equation `(12)` (lines 422–435), and
  - Section 2, Theorem 2.6 / Equation `(15)` (lines 542–557).
- **Note**:
  Starting from Equation `(5)` for odd $d$,
  $$q^d I_{-q}(f_d) + I_{-q}(f) = [2]_q \sum_{l=0}^{d-1} (-1)^l q^l f(l),$$
  substituting $q \mapsto q^{-1}$ uses $[2]_{q^{-1}} = 1 + q^{-1} = q^{-1}[2]_q$. Multiplying by
  $q^d$ therefore yields the exponent $q^{d - l - 1}$:
  $$I_{-q^{-1}}(f_d) + q^d I_{-q^{-1}}(f) = [2]_q \sum_{l=0}^{d-1} (-1)^l q^{d - l - 1} f(l),$$
  whereas Equation `(10)` prints $q^{d - l + 1}$ (for $d = 1$, this also differs by
  $q^2$ from Equation `(7)` on line 293). Because Equation `(9)`
  (lines 314–319) and Definition 1 (lines 388–397) adopt $q^{d - l + 1}$ in defining
  $\mathcal{A}_{n,\chi}(-q)$ and $\mathcal{A}_{n,\chi,\zeta}(-q)$, Definition 1's own series
  identities (Theorems 2.3, 2.4, and 3.1) and the $q = 1$ specializations (Equation
  `(16)` and Corollary 2.7, where $q^2 = 1$) hold verbatim, while the $p$-adic
  integral identities relating $I_{-q^{-1}}$ on $X_d$ to $\mathcal{A}_{n,\chi}(-q)$ and
  $\mathcal{A}_{n,\chi,\zeta}(-q)$ (Section 1 lines 323–326, Equation `(11)`,
  Theorem 2.2, and Theorem 2.6) carry an exact factor of $q^2$:
  $$q^2 I_{-q^{-1}}\!\left(\zeta^x \chi(x) x^n\right) =
    \frac{(-1)^n}{(1 + q)^n}\mathcal{A}_{n,\chi,\zeta}(-q).$$
  In $\mathbb{C}_5$ at $p = 5$ (odd prime), $d = 3$ (odd, $\gcd(3, 5) = 1$), primitive character
  $\chi_3$ of conductor $3$, both for $\zeta = 1$ and for a nontrivial $5$-th root of unity
  $\zeta \in \mathcal{T}_5(\mathbb{C}_5)$ ($\zeta^5 = 1$, $\zeta \ne 1$), and $q = 6$
  ($\lVert q - 1 \rVert_5 = 1/5 < 1$), we have $\lVert \mathcal{A}_{n,\chi_3,\zeta}(-6) \rVert_5 = 1
  \ne 0$ at $n = 0$ and $n = 2$, while $q^2 = 36 \ne 1$, giving a counterexample to the unscaled equalities in
  Section 1 (lines 323–326), Theorem 2.2, and Theorem 2.6 (and on $f = 1$, Equation
  `(10)` evaluates to $217 \ne 7812$).
- **Lean counterexamples**:
  - `Papers.arxiv_1208_0589.PadicInt.not_fermionicProfQIntegral_inv_shift_printed_eq`
    (`Papers/arxiv_1208_0589/ProfiniteIntegral.lean`),
  - `Papers.arxiv_1208_0589.PadicInt.not_fermionicProfQIntegral_dirichletCharMomentMap_printed`,
    `Papers.arxiv_1208_0589.PadicInt.not_fermionicProfQIntegral_twistedCharMomentMap_printed`, and
    `Papers.arxiv_1208_0589.PadicInt.not_twistedEulerian_mul_distribution_printed`
    (`Papers/arxiv_1208_0589/EulerianWitt.lean`).
- **Amended Lean theorems**:
  - `Papers.arxiv_1208_0589.PadicInt.fermionicProfQIntegral_inv_odd_shift_add`
    (`Papers/arxiv_1208_0589/ProfiniteIntegral.lean`),
  - `Papers.arxiv_1208_0589.PadicInt.fermionicProfQIntegral_dirichletCharMomentMap`,
    `Papers.arxiv_1208_0589.PadicInt.mul_sq_fermionicProfQIntegral_twistedCharExp`,
    `Papers.arxiv_1208_0589.PadicInt.mul_sq_fermionicProfQIntegral_twistedCharMomentMap`,
    `Papers.arxiv_1208_0589.PadicInt.fermionicProfQIntegral_twistedCharMomentMap`,
    `Papers.arxiv_1208_0589.PadicInt.fermionicProfQIntegral_twistedCharMomentMap_eq_sum`, and
    `Papers.arxiv_1208_0589.PadicInt.twistedEulerian_mul_distribution`
    (`Papers/arxiv_1208_0589/EulerianWitt.lean`).

---

### 3. $p$-adic versus Archimedean Limit Normalization in Corollary 2.5 (Section 2, lines 480–493)

- **Source location**: `main.tex` (`arXiv:1208.0589v1`),
  Section 2, Corollary 2.5 (lines 480–493).
- **Note**:
  Corollary 2.5 writes (for $\zeta \in \mathcal{T}_p$ and $n \in \mathbb{N} = \{1, 2, \dots\}$,
  reusing $n$ as both the limit index and the monomial exponent)
  $$\lim_{k \to \infty} \sum_{x=0}^{p^k - 1} \frac{(-1)^x \zeta^x \chi(x) x^n}{q^x} =
    2 q^2 \sum_{m=1}^{\infty} \frac{(-1)^m \zeta^m \chi(m) m^n}{q^m}$$
  by combining Theorem 2.2 (in $\mathbb{C}_p$, where $\lvert q - 1 \rvert_p < 1$ gives
  $\lim_{k \to \infty} [dp^k]_{-q^{-1}} = \frac{2q}{1+q}$) with Theorem 2.4 (in $\mathbb{C}$,
  where $\lvert q \rvert > 1$ makes the right-hand geometric-moment series converge). The two
  topologies behave differently:
  1. In $\mathbb{C}$ with $\lvert q \rvert > 1$ and $n \ge 1$, the partial sums up to $p^k - 1$
     form a cofinal subsequence of the partial sums of the right-hand series itself and therefore
     converge to $\sum_{m=1}^\infty \frac{(-1)^m \zeta^m \chi(m) m^n}{q^m}$ with factor $1$ rather
     than $2 q^2$ (witnessed at $p = 5, d = 3, \chi = \chi_3, \zeta = e^{2\pi i/5}, q = 4, n = 1$,
     where the series sum is nonzero and $2 q^2 = 32 \ne 1$).
  2. In $\mathbb{C}_p$ with $\lvert q - 1 \rvert_p < 1$ and $n = 1 \in \mathbb{N}$, the general
     term of the right-hand series has $p$-adic norm $1$ along $m \equiv 1 \pmod{dp}$ and is not
     summable in $\mathbb{C}_p$, and truncating at $p^k - 1$ rather than $dp^k - 1$ need not
     converge on $X_d$ (for $p = 5, d = 3, \chi_3, \zeta = 1, q = 1, n = 1$, the even-exponent
     partial sums $5^{2j} - 1$ converge to $-1$ in $\mathbb{C}_5$ while the odd-exponent partial
     sums equal $1$), whereas summing over $0 \le x < dp^k$ converges in $\mathbb{C}_p$ to
     $\frac{2(-1)^n}{q(1 + q)^{n+1}}\mathcal{A}_{n,\chi,\zeta}(-q)$.
- **Lean counterexamples**:
  - `Papers.arxiv_1208_0589.DirichletCharacter.not_tendsto_sum_pow_five_two_mul_sq_tsum`,
    `Papers.arxiv_1208_0589.DirichletCharacter.not_summable_twistedEulerian_series_padicComplex`, and
    `Papers.arxiv_1208_0589.DirichletCharacter.not_exists_tendsto_sum_pow_five_quadraticCharModThree`
    (`Papers/arxiv_1208_0589/TwistedSeries.lean`).
- **Amended Lean theorems**:
  - Archimedean limit: `Papers.arxiv_1208_0589.DirichletCharacter.tendsto_sum_pow_prime_twistedEulerian_series`
    (`Papers/arxiv_1208_0589/TwistedSeries.lean`).
  - $p$-adic $X_d$ limit: `Papers.arxiv_1208_0589.PadicInt.tendsto_sum_mul_pow_prime_twistedEulerian`
    (`Papers/arxiv_1208_0589/EulerianWitt.lean`).

---

### 4. Convergence Disk of the Twisted Euler Generating Series (Section 2, Equation `(18)`)

- **Source location**: `main.tex` (`arXiv:1208.0589v1`),
  Section 2, Equation `(18)` (lines 588–592).
- **Note**:
  Equation `(18)` states that for $\zeta \in \mathcal{T}_p$,
  $$\sum_{n=0}^{\infty} E_{n,\zeta}\frac{t^n}{n!} =
    \frac{2\sum_{l=0}^{d-1} (-1)^l \zeta^l e^{lt}}{\zeta^d e^{dt} + 1}, \qquad
    \lvert t \rvert < \frac{\pi}{d}.$$
  While $\lvert t \rvert < \frac{\pi}{d}$ holds in the untwisted case $\zeta = 1$ (where the
  nearest poles of $(e^t + 1)^{-1}$ lie at $\pm \pi i$), a nontrivial root of unity
  $\zeta \in \mathcal{T}_p$ shifts the simple poles of $2 / (\zeta e^t + 1)$ to
  $((2k + 1)\pi - \arg \zeta)i$. For $p = 5$, $d = 3$, and
  $\zeta = e^{4\pi i / 5} \in C_5 \subset \mathcal{T}_5(\mathbb{C})$, the point
  $t_0 = \frac{\pi i}{5}$ satisfies
  $\lvert t_0 \rvert = \frac{\pi}{5} < \frac{\pi}{3} = \frac{\pi}{d}$ and is a simple pole of the
  right-hand side ($\zeta^3 e^{3t_0} + 1 = 0$ with numerator $6 \ne 0$), so at $t_1 = \frac{\pi}{4}$
  ($\lvert t_1 \rvert < \frac{\pi}{3}$) the Taylor series
  $\sum_{n=0}^\infty E_{n,\zeta} \frac{t_1^n}{n!}$ diverges. Note that Corollary 2.7 is unaffected
  because it depends only on the formal generating identity in $\mathbb{C}_p\llbracket t \rrbracket$
  / $K\llbracket t \rrbracket$.
- **Lean counterexample**:
  `Papers.arxiv_1208_0589.Polynomial.not_summable_twistedEulerNumber_five_three_lt_pi_div`
  (`Papers/arxiv_1208_0589/TwistedSeries.lean`).
- **Amended Lean theorems**:
  - Formal generating identity for all odd $d$ and $\zeta + 1 \ne 0, \zeta^d + 1 \ne 0$:
    `Papers.arxiv_1208_0589.Polynomial.twistedEulerNumberSeries_eq_of_odd` (`Papers/arxiv_1208_0589/Defs.lean`).
  - Analytic convergence on any pole-free open disk $\lVert z \rVert < r$ (and on
    $\lVert t \rVert < \pi / d$ at $\zeta = 1$):
    `Papers.arxiv_1208_0589.Polynomial.hasSum_twistedEulerNumber_div_factorial`,
    `Papers.arxiv_1208_0589.Polynomial.hasSum_twistedEulerNumber_eq_odd_sum`, and
    `Papers.arxiv_1208_0589.Polynomial.hasSum_twistedEulerNumber_one_of_norm_lt_pi_div`
    (`Papers/arxiv_1208_0589/TwistedSeries.lean`).

---

### 5. Divergent Monomial Integral in the Heuristic Motivation Display (Section 3, Equation `(20)`)

- **Source location**: `main.tex` (`arXiv:1208.0589v1`),
  Section 3, Equation `(20)` (lines 651–655).
- **Note**:
  Between the convergent Mellin transform derivation (Equation `(19)`, lines
  634–648) and Definition 2 (lines 659–671), lines 651–655 write an unanchored termwise formal
  substitution
  $$= \sum_{n=0}^{\infty} \frac{\mathcal{A}_{n,\chi,\zeta}(-q)}{n!}
    \left(\frac{\int_0^\infty t^{s - n + 1}\,dt}{\int_0^\infty t^{s - 1} e^{-t}\,dt}\right).$$
  Besides omitting a left-hand side and writing $t^{s - n + 1}$ in place of $t^{s + n - 1}$, no
  pure complex power $t^\alpha$ ($\alpha \in \mathbb{C}$) is Lebesgue-integrable on $(0, \infty)$
  (requiring $\mathrm{Re}(\alpha) > -1$ near $0$ and $\mathrm{Re}(\alpha) < -1$ near $+\infty$
  simultaneously). Because $\lvert q \rvert > 1$ makes the Dirichlet-type series in Definition 2
  converge absolutely on all of $\mathbb{C}$, Theorem 3.1
  ($\mathcal{L}_{E,\zeta}(-n, \chi) = (-1)^n \mathcal{A}_{n,\chi,\zeta}(-q)$) holds directly and
  rigorously from Definition 2 and Theorem 2.4 without invoking Equation `(20)`.
- **Lean disproofs of integrability**:
  `Papers.arxiv_1208_0589.DirichletCharacter.not_integrableOn_cpow_Ioi` and
  `Papers.arxiv_1208_0589.DirichletCharacter.not_integrableOn_cpow_sub_nat_add_one_Ioi`
  (`Papers/arxiv_1208_0589/LFunction.lean`).
- **Rigorous Lean theorems for Section 3**:
  `Papers.arxiv_1208_0589.DirichletCharacter.twistedEulerianL_eq_integral_div_integral_of_mem_primePowRoots`
  (Equation `(19)`) and `Papers.arxiv_1208_0589.DirichletCharacter.twistedEulerianL_neg_natCast_of_mem_primePowRoots`
  / `Papers.arxiv_1208_0589.DirichletCharacter.twistedEulerianL_neg_natCast_of_one_le` (Theorem 3.1)
  (`Papers/arxiv_1208_0589/LFunction.lean`).

## Source & Attribution

- **Title**: *Dirichlet's type of twisted Eulerian polynomials in connection with twisted Eulerian-$\mathcal{L}$-function*
- **Authors**: Serkan Araci and Mehmet Acikgoz (Department of Mathematics, Faculty of Science and Arts, University of Gaziantep)
- **Copyright**: Copyright © 2012 Serkan Araci and Mehmet Acikgoz (retained under the source paper license)
- **Source**: [https://arxiv.org/abs/1208.0589v1](https://arxiv.org/abs/1208.0589v1) (formalized version: `arXiv:1208.0589v1`, submitted 2 August 2012; published as *Maejo Int. J. Sci. Technol.* 2015, 9(02), 246–254, DOI: `10.14456/mijst.2015.18`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) (full legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Sections 5 and 6 of the [CC BY 3.0 legal code](https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1208_0589.lean` and `Papers/arxiv_1208_0589/` together with this `README.md` constitute an AI-generated formalization adapted from `arXiv:1208.0589v1`, translating its definitions, theorems, corollaries, and proofs into Lean 4 (with formalization repairs for statement discrepancies documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors is implied.

---

## Scope

- **Formalized version**: `arXiv:1208.0589v1` (`main.tex`).
- **Umbrella module**: `Papers/arxiv_1208_0589.lean` (`Papers.arxiv_1208_0589`).
- **Verification & axioms**: The umbrella module and all 5 leaf modules compile with `0` `sorry`s, `0` warnings, and `0` errors in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). No megatheorem axioms and no open-conjecture hypotheses are used.
- **Coverage**: Every formalizable definition, equation, theorem, and corollary across Sections 1, 2, and 3 of `arXiv:1208.0589v1` is formalized on canonical carriers (`ℤ_[p]`, `ℚ_[p]`, `ℂ_[p]`, the inverse-limit profinite ring $X_d = \varprojlim_n \mathbb{Z}/dp^n\mathbb{Z}$, `DirichletCharacter`, `PowerSeries`, `ℂ`, and `mellin` / `Complex.Gamma`). Where a compiled statement in `arXiv:1208.0589v1` contains an algebraic factor, improper-integral, or convergence-radius discrepancy, both a compiling counterexample satisfying all standing paper assumptions and the sharp amended theorem are proved (see `## Formalization Notes`).

---

## Mathematical Overview

1. **Prime-Power Roots $\mathcal{T}_p$, Generating Series, and Twisted Euler Polynomials (`Defs.lean`)**:
   - Defines $C_{p^n}$ (`Papers.arxiv_1208_0589.PadicInt.cyclicPrimePowRoots`) and $\mathcal{T}_p = \bigcup_{n \ge 0} C_{p^n}$ (`Papers.arxiv_1208_0589.PadicInt.primePowRoots`), proving $\lVert \zeta - 1 \rVert < 1$ over ultrametric extensions of $\mathbb{Q}_p$, local constancy of $x \mapsto \zeta^x$ (`PadicInt.padicQPow`) on $\mathbb{Z}_p$, denominator nonvanishing in both $\mathbb{C}_p$ ($\lVert q - 1 \rVert < 1$) and $\mathbb{C}$ ($\lVert q \rVert > 1$), and existence of nontrivial $p$-th roots of unity in both $\mathbb{C}$ and $\mathbb{C}_p$.
   - Formalizes Definition 1 and Corollary 2.1 via both the polymorphic formal exponential generating series `Papers.arxiv_1208_0589.DirichletCharacter.twistedEulerianGenSeries`, polynomial values $\mathcal{A}_{n,\chi,\zeta}(x)$ (`Papers.arxiv_1208_0589.DirichletCharacter.twistedEulerian`), and the complex analytic generating function $\mathcal{G}_{q,\zeta}(t \mid \chi)$ (`Papers.arxiv_1208_0589.DirichletCharacter.twistedEulerianGenFun`), establishing Taylor convergence and iterated-derivative agreement at $t = 0$ (together with the canonical primitive character `Papers.arxiv_1208_0589.DirichletCharacter.quadraticCharModThree` modulo $3$).
   - Defines twisted Euler numbers $E_{n,\zeta}$ (`Papers.arxiv_1208_0589.Polynomial.twistedEulerNumber`) and twisted Euler polynomials $E_{n,\zeta}(X)$ (`Papers.arxiv_1208_0589.Polynomial.twistedEulerPoly`), proving their Appell and difference recurrences, odd-$d$ generating factorization, and specialization at $\zeta = 1$ to `Polynomial.euler`.
2. **Profinite Ring $X_d$ and Kim's Fermionic $p$-adic $q$-Integral (`ProfiniteIntegral.lean`)**:
   - Constructs the inverse-limit topological ring $X_d = \varprojlim_n \mathbb{Z}/dp^n\mathbb{Z}$ (`Papers.arxiv_1208_0589.PadicInt.ProfiniteLevel`), clopen cylinders $a + dp^n\mathbb{Z}_p$ (`Papers.arxiv_1208_0589.PadicInt.profiniteCylinder`), canonical projection $\sigma : X_d \to \mathbb{Z}_p$ (`Papers.arxiv_1208_0589.PadicInt.profiniteSigma`), and Chinese Remainder topological ring isomorphism $X_d \simeq \mathbb{Z}/d\mathbb{Z} \times \mathbb{Z}_p$ (`Papers.arxiv_1208_0589.PadicInt.profiniteEquivProd`, `Papers.arxiv_1208_0589.PadicInt.profiniteHomeomorphProd`) for $\gcd(d, p) = 1$.
   - Constructs Kim's fermionic $p$-adic $q$-integral `Papers.arxiv_1208_0589.PadicInt.fermionicProfQIntegral` and bounded measure `Papers.arxiv_1208_0589.PadicInt.fermionicProfQMeasure` on $C(X_d, E)$ for odd prime $p$, odd $d$ coprime to $p$, and $\lVert q - 1 \rVert < 1$, proving pullback compatibility along $\sigma$, residue-slice decomposition, functional equations `(5)`–`(7)`, and the repaired odd-$d$ shift equation `(10)` (`q^{d-1-l}`) alongside a $5$-adic counterexample to the printed exponent `q^{d-l+1}`.
3. **Classical Eulerian Polynomials, $p$-adic Witt Identities, and Distribution Law (`EulerianWitt.lean`)**:
   - Formalizes the classical Foata–Eulerian polynomials $\mathcal{A}_n(X)$ (`Papers.arxiv_1208_0589.Polynomial.foataEulerianPoly`), umbral recurrence `(2)`, exponential generating series `(1)`, and Kim et al.'s Witt formula `(8)` on $\mathbb{Z}_p$.
   - Proves the $p$-adic exponential integral `(11)`, repaired twisted and untwisted Witt formulas (Theorem 2.2 and Section 1 lines 323–326), $p$-adic prime-power sum limit (Corollary 2.5), exact $p$-adic distribution identity and repaired multiplication formula (Theorem 2.6), exact $q = 1$ specialization `(16)`, Witt representation `(17)` for $E_{n,\zeta}(x)$ on $\mathbb{Z}_p$, and exact Corollary 2.7 relating $\mathcal{A}_{n,\chi,\zeta}(-1)$ to $E_{n,\zeta^d}(a/d)$ over both $\mathbb{C}_p$ and arbitrary characteristic-zero fields.
4. **Complex Series Expansions, Prime-Power Limits, and Analytic Radius (`TwistedSeries.lean`)**:
   - Proves Theorem 2.3 (`Papers.arxiv_1208_0589.DirichletCharacter.hasSum_twistedEulerianGenFun_of_mem_primePowRoots`) and Theorem 2.4 (`Papers.arxiv_1208_0589.DirichletCharacter.hasSum_twistedEulerian_series_of_mem_primePowRoots`, `Papers.arxiv_1208_0589.DirichletCharacter.twistedEulerian_div_eq_tsum_of_mem_primePowRoots`) for $\lVert q \rVert > 1$ in $\mathbb{C}$, the archimedean prime-power partial-sum limit in Corollary 2.5, and the analytic generating series `(18)` of $E_{n,\zeta}$ together with concrete complex and $5$-adic counterexamples (`n = 1`) for Corollary 2.5 and the twisted pole radius in `(18)`.
5. **Twisted Eulerian $\mathcal{L}$-Function, Mellin Transform, and Negative-Integer Interpolation (`LFunction.lean`)**:
   - Defines $\mathcal{L}_{E,\zeta}(s, \chi)$ (`Papers.arxiv_1208_0589.DirichletCharacter.twistedEulerianL`, Definition 2) and proves absolute convergence and entirety (`Papers.arxiv_1208_0589.DirichletCharacter.differentiable_twistedEulerianL`) on all of $\mathbb{C}$ when $\lVert q \rVert > 1$ and $\zeta \in \mathcal{T}_p$.
   - Proves the normalized Mellin transform identity `(19)` (`Papers.arxiv_1208_0589.DirichletCharacter.twistedEulerianL_eq_integral_div_integral_of_mem_primePowRoots`) for $q > 1$, odd $d > 1$, and $\mathrm{Re}(s) > 0$ with explicit `MellinConvergent` and nonzero `Complex.Gamma s` denominator guards, while proving non-integrability of the heuristic monomial kernel in `(20)` (`Papers.arxiv_1208_0589.DirichletCharacter.not_integrableOn_cpow_sub_nat_add_one_Ioi`).
   - Proves Theorem 3.1 (`Papers.arxiv_1208_0589.DirichletCharacter.twistedEulerianL_neg_natCast_of_mem_primePowRoots`, `Papers.arxiv_1208_0589.DirichletCharacter.twistedEulerianL_neg_natCast_of_one_le`, `Papers.arxiv_1208_0589.DirichletCharacter.twistedEulerianL_neg_natCast_of_one_lt`):
     $$\mathcal{L}_{E,\zeta}(-n, \chi) = (-1)^n \mathcal{A}_{n,\chi,\zeta}(-q),$$
     verified jointly on a non-degenerate intended-domain witness (`Papers.arxiv_1208_0589.DirichletCharacter.exists_intended_domain_twistedEulerianL_witness`).

---

## Section-to-Module Mapping

All declarations below live under namespace `Papers.arxiv_1208_0589`.

| Source Location (`main.tex`) | Module | Principal Lean Declarations |
|:--- |:--- |:--- |
| Sec. 1, Eqs. `(1)`–`(2)`, Eq. `(8)` | `EulerianWitt.lean` | `Polynomial.foataEulerianPoly`, `Polynomial.foataEulerianPoly_umbral`, `Polynomial.mk_eval_foataEulerianPoly_div_factorial`, `Polynomial.not_printed_foataEulerianPoly_egf`, `PadicInt.fermionicQIntegral_pow_eq_foataEulerianPoly` |
| Sec. 1, $X_d$, $\sigma$, Eqs. `(3)`–`(7)` | `ProfiniteIntegral.lean` | `PadicInt.ProfiniteLevel`, `PadicInt.profiniteCylinder`, `PadicInt.profiniteSigma`, `PadicInt.profiniteEquivProd`, `PadicInt.profiniteHomeomorphProd`, `PadicInt.fermionicProfQIntegral`, `PadicInt.fermionicProfQIntegral_comp_sigma`, `PadicInt.fermionicQIntegral_pow_shift_add`, `PadicInt.fermionicQIntegral_shift_qInt_two`, `PadicInt.fermionicQIntegral_inv_shift_qInt_two` |
| Sec. 1, Eq. `(9)` & untwisted Witt formula (lines 312–326) | `Defs.lean`, `EulerianWitt.lean` | `DirichletCharacter.dirichletEulerian`, `DirichletCharacter.twistedEulerianGenSeries_one`, `PadicInt.fermionicProfQIntegral_dirichletCharMomentMap`, `PadicInt.not_fermionicProfQIntegral_dirichletCharMomentMap_printed` |
| Sec. 2, Eq. `(10)` | `ProfiniteIntegral.lean` | `PadicInt.fermionicProfQIntegral_inv_odd_shift_add`, `PadicInt.not_fermionicProfQIntegral_inv_shift_printed_eq` |
| Sec. 2, $C_{p^n}$, $\mathcal{T}_p$, Def. 1, Cor. 2.1 | `Defs.lean` | `PadicInt.cyclicPrimePowRoots`, `PadicInt.primePowRoots`, `PadicInt.isLocallyConstant_padicQPow_of_mem_primePowRoots`, `DirichletCharacter.twistedEulerianGenSeries`, `DirichletCharacter.twistedEulerian`, `DirichletCharacter.twistedEulerianGenFun`, `DirichletCharacter.twistedEulerian_neg_eq_factorial_mul_coeff`, `DirichletCharacter.exists_pos_hasSum_twistedEulerianGenFun`, `DirichletCharacter.quadraticCharModThree` |
| Sec. 2, Eq. `(11)`, Thm. 2.2 / Eq. `(12)` | `EulerianWitt.lean` | `PadicInt.mul_sq_fermionicProfQIntegral_twistedCharExp`, `PadicInt.mul_sq_fermionicProfQIntegral_twistedCharMomentMap`, `PadicInt.fermionicProfQIntegral_twistedCharMomentMap`, `PadicInt.not_fermionicProfQIntegral_twistedCharMomentMap_printed` |
| Sec. 2, Thm. 2.3 / Eq. `(13)`, Thm. 2.4 / Eq. `(14)` | `TwistedSeries.lean` | `DirichletCharacter.hasSum_twistedEulerianGenFun_of_mem_primePowRoots`, `DirichletCharacter.twistedEulerianGenFun_eq_tsum_of_mem_primePowRoots`, `DirichletCharacter.hasSum_twistedEulerian_series_of_mem_primePowRoots`, `DirichletCharacter.twistedEulerian_div_eq_tsum_of_mem_primePowRoots` |
| Sec. 2, Cor. 2.5 | `TwistedSeries.lean`, `EulerianWitt.lean` | `DirichletCharacter.tendsto_sum_pow_prime_twistedEulerian_series`, `PadicInt.tendsto_sum_mul_pow_prime_twistedEulerian`, `DirichletCharacter.not_tendsto_sum_pow_five_two_mul_sq_tsum`, `DirichletCharacter.not_summable_twistedEulerian_series_padicComplex`, `DirichletCharacter.not_exists_tendsto_sum_pow_five_quadraticCharModThree` |
| Sec. 2, Thm. 2.6 / Eq. `(15)`, Eq. `(16)`, Eq. `(17)`, Cor. 2.7 | `EulerianWitt.lean` | `PadicInt.fermionicProfQIntegral_twistedCharMomentMap_eq_sum`, `PadicInt.twistedEulerian_mul_distribution`, `PadicInt.not_twistedEulerian_mul_distribution_printed`, `PadicInt.twistedEulerian_neg_one_eq_sum_fermionicIntegral`, `PadicInt.fermionicIntegral_padicQPow_mul_add_pow`, `PadicInt.twistedEulerian_neg_one_eq_sum_twistedEulerPoly_of_mem_primePowRoots`, `DirichletCharacter.twistedEulerian_neg_one_eq_sum_twistedEulerPoly` |
| Sec. 2, Eq. `(18)` | `Defs.lean`, `TwistedSeries.lean` | `Polynomial.twistedEulerNumberSeries_eq_of_odd`, `Polynomial.hasSum_twistedEulerNumber_div_factorial`, `Polynomial.hasSum_twistedEulerNumber_eq_odd_sum`, `Polynomial.hasSum_twistedEulerNumber_one_of_norm_lt_pi_div`, `Polynomial.not_summable_twistedEulerNumber_five_three_lt_pi_div` |
| Sec. 3, Eqs. `(19)`–`(20)`, Def. 2, Thm. 3.1 | `LFunction.lean` | `DirichletCharacter.twistedEulerianL`, `DirichletCharacter.differentiable_twistedEulerianL`, `DirichletCharacter.mellinConvergent_twistedEulerianGenFun`, `DirichletCharacter.twistedEulerianL_eq_integral_div_integral_of_mem_primePowRoots`, `DirichletCharacter.not_integrableOn_cpow_sub_nat_add_one_Ioi`, `DirichletCharacter.twistedEulerianL_neg_natCast_of_mem_primePowRoots`, `DirichletCharacter.exists_intended_domain_twistedEulerianL_witness` |

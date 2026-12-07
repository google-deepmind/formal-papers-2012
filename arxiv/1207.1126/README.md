# Two New Zeta Constants: Fractal String, Continued Fraction, and Hypergeometric Aspects of the Riemann Zeta Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematics preprint:

* **Stephen Crowley**, *"Two New Zeta Constants: Fractal String, Continued Fraction, and Hypergeometric Aspects of the Riemann Zeta Function"*, `arXiv:1207.1126v1` (submitted July 4, 2012).

All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without custom axioms or external `megatheorem` assumptions.

## Formalization Notes

The notes below record typographical, indexing, domain, and normalization discrepancies encountered while formalizing `arXiv:1207.1126v1` (*Two New Zeta Constants: Fractal String, Continued Fraction, and Hypergeometric Aspects of the Riemann Zeta Function* by Stephen Crowley). None of these discrepancies affect the preprint's two headline hypergeometric zeta constants $\zeta^F(0) = I_0(2) - 1$ (`Papers.arxiv_1207_1126.zetaFZero_eq`) and $\zeta^F(1) = \mathrm{Ei}(1) - \gamma$ (`Papers.arxiv_1207_1126.zetaFOne_eq`). For each item with a literal discrepancy below, we pair a compiling Lean counterexample on genuine mathematical carriers with the proved amended identity.

---

### 1. Missing Reciprocal and Shifted Exponent in the Dirichlet Eta Relation (Section 1.1, Eq (1))

* **Compiled source (`arXiv:1207.1126v1`, Section 1.1, Eq (1))**:
  $$\zeta(t) = (1 - 2^{-t})\,\eta(t) \qquad \forall\, \{t \in \mathbb{C} : \mathrm{Re}(t) > 0\}.$$
* **Observation**: Since $\eta(t) = (1 - 2^{1 - t})\,\zeta(t)$, solving for $\zeta(t)$ away from zeros of $1 - 2^{1 - t}$ gives $\zeta(t) = (1 - 2^{1 - t})^{-1}\,\eta(t)$. At $t = 2$, $\zeta(2) = \pi^2 / 6$ while $(1 - 2^{-2})\,\eta(2) = \frac{3}{4} \cdot \frac{\pi^2}{12} = \frac{\pi^2}{16} \neq \frac{\pi^2}{6}$.
* **Lean counterexample & amended theorem** (`HypergeometricFoundations.lean`):
  * Counterexample: `Papers.arxiv_1207_1126.riemannZeta_two_ne_one_sub_two_neg_pow_mul_dirichletEta`
  * Amended statement: `Papers.arxiv_1207_1126.riemannZeta_eq_inv_one_sub_two_pow_mul_dirichletEta`

---

### 2. Transposed Indices $(k, n)$ in the $r$-Restricted Stirling Recurrence and $2$-Stirling Sums (Section 1.1.4, Eqs (19)–(20))

* **Compiled source (`arXiv:1207.1126v1`, Section 1.1.4, Eqs (19)–(20))**:
  The $r$-Stirling table $\left\{{k \atop n}\right\}_r$ is indexed with $k < r$ and $k = r$ in the first two branches of Eq (19), while the third branch guard prints $n > r$ instead of $k > r$. In Eq (20), the explicit binomial sums for $\left\{{k \atop n}\right\}_2 = \left\{{k \atop n}\right\} - \left\{{k - 1 \atop n}\right\}$ interchange $k$ and $n$, writing
  $$\frac{1}{(k - 2)!} \sum_{j=0}^{k-2} (-1)^{j - k} \binom{k - 2}{j} (j + 2)^{n - 2}.$$
* **Observation**: At $(r, k, n) = (2, 3, 2)$, $\left\{{3 \atop 2}\right\}_2 = 2$, whereas the literal guard $n > r$ (`2 > 2`) evaluates the fallback branch to $0$. At $k = 4, n = 2$, $\left\{{4 \atop 2}\right\}_2 = \left\{{4 \atop 2}\right\} - \left\{{3 \atop 2}\right\} = 7 - 3 = 4$, whereas the printed sum evaluates to $\frac{1}{2!}(1 - 2 + 1) = 0$. Replacing $(k, n)$ by $(n, k)$ in the binomial sum gives the exact identity for all $k, n \ge 2$.
* **Lean counterexamples & amended theorems** (`PolylogODE.lean`):
  * Counterexamples: `Papers.arxiv_1207_1126.rStirlingSecond_recurrence_branch_ne`, `Papers.arxiv_1207_1126.rStirlingSecond_two_eq354_literal_ne`
  * Amended statements: `Papers.arxiv_1207_1126.rStirlingSecond_succ_of_le`, `Papers.arxiv_1207_1126.rStirlingSecond_two_eq_sum`, `Papers.arxiv_1207_1126.rStirlingSecond_two_eq_sum_factorial`

---

### 3. Constant Term $x$ at Order $n = 0$ in the Polylogarithm ODE Solution (Section 1.1.4, Eqs (21)–(22))

* **Compiled source (`arXiv:1207.1126v1`, Section 1.1.4, Eqs (21)–(22))**:
  At $n = 0$, the differential equation Eq (21) is first-order: $0 = f(t) + f'(t)(t^2 - t)$, while Eq (22) writes the two-parameter family $f(t) = x + y\,G_0(t)$ without restricting $n \ge 1$.
* **Observation**: For $n \ge 1$, the differential operator contains no undifferentiated $f(t)$ term, so every constant $x$ lies in the kernel and the solution space has dimension $n + 1$. At $n = 0$, applying $f \mapsto f(t) + (t^2 - t)f'(t)$ to the constant function $f \equiv 1$ gives $1 \neq 0$, so the solution space on $(0, 1)$ is the one-dimensional span $y\,G_0(t) = y\,\frac{t}{1 - t}$.
* **Lean counterexample & amended theorems** (`PolylogODE.lean`, `PolylogIndicial.lean`):
  * Counterexample: `Papers.arxiv_1207_1126.polylogDiffOp_zero_const_one_ne_zero`
  * Amended statements: `Papers.arxiv_1207_1126.polylogDiffOpReal_zero_eq_zero_iff` ($n = 0$) and `Papers.arxiv_1207_1126.polylogDiffOpReal_eq_zero_iff_exists_polylogGeneralSol` ($n \ge 1$)

---

### 4. Unit Integral of the Shift-Difference Operator $[S_h x](x)$ (Sections 2.2.1 & 2.2.2, Eqs (46) and (58))

* **Compiled source (`arXiv:1207.1126v1`, Sections 2.2.1 & 2.2.2, Eq (46), Section 2.2.2 prose, and Eq (58))**:
  $$\int_0^1 [S_h x](x)\,dx = \int_0^1 (\gamma + \Psi(x + 1))\,dx = 1 - \gamma.$$
* **Observation**: Because $\frac{d}{dx} \ln \Gamma(x + 1) = \Psi(x + 1)$ and $\Gamma(1) = \Gamma(2) = 1$, the integral of $\Psi(x + 1)$ over $[0, 1]$ vanishes:
  $$\int_0^1 (\gamma + \Psi(x + 1))\,dx = \gamma + \ln \Gamma(2) - \ln \Gamma(1) = \gamma \neq 1 - \gamma,$$
  whereas $\int_0^1 h(x)\,dx = 1 - \gamma$ holds separately (`Papers.arxiv_1207_1126.integral_gaussMap_unit`).
* **Lean counterexample & amended theorem** (`GaussMapAndSawtooth.lean`):
  * Counterexample: `Papers.arxiv_1207_1126.integral_shiftDiffOp_id_ne_one_sub_gamma`
  * Amended statement: `Papers.arxiv_1207_1126.integral_shiftDiffOp_id`

---

### 5. Leading Pole Term $\frac{1}{s - 1}$ vs $\frac{s}{s - 1}$ in the Gauss-Map Mellin Formula and Euler–Mascheroni Limit (Section 2.2.1, Eq (45); Section 2.2.3, Eq (65))

* **Compiled source (`arXiv:1207.1126v1`, Section 2.2.1, Eq (45), and Section 2.2.3, Eq (65))**:
  Eq (45) writes $\gamma = \lim_{s \to 1} \frac{1}{s - 1} - s \int_0^1 h(x) x^{s - 1}\,dx + \int_1^\infty h(x) x^{s - 1}\,dx$, and the first two lines of Eq (65) write $\zeta(s) = \frac{1}{s - 1} - s \int_0^1 h(x) x^{s - 1}\,dx$, before changing the first term to $\frac{s}{s - 1}$ in the third line of Eq (65).
* **Observation**: Since $\frac{s}{s - 1} = 1 + \frac{1}{s - 1}$ (as noted in Section 2.2.1, Eq (40), and Section 2.2.3, immediately following Eq (65)), the exact identity on $\mathrm{Re}(s) > 0, s \neq 1$ has leading term $\frac{s}{s - 1}$; at $s = 2$, $\frac{1}{2 - 1} - 2 \int_0^1 h(x) x\,dx = \zeta(2) - 1 \neq \zeta(2)$. Furthermore, in Eq (45), substituting $\zeta(s) = \frac{s}{s - 1} - s \int_0^1 h(x) x^{s - 1}\,dx$ and $\int_1^\infty h(x) x^{s - 1}\,dx = -\frac{1}{s - 1}$ (from the immediately preceding line of Eq (45) for $s < 1$) turns the printed expression into $(\zeta(s) - 1) - \frac{1}{s - 1}$, which differs from $\zeta(s) - \frac{1}{s - 1}$ by $-1 \neq 0$ (as witnessed at $s = \frac{1}{2}$).
* **Lean counterexamples & amended theorems** (`GaussMapAndSawtooth.lean`):
  * Counterexamples: `Papers.arxiv_1207_1126.gaussmap_one_div_sub_one_counterexample`, `Papers.arxiv_1207_1126.eulerMascheroni_combined_integral_typo_ne`
  * Amended statements: `Papers.arxiv_1207_1126.riemannZeta_eq_sub_mul_mellin_gaussMap`, `Papers.arxiv_1207_1126.riemannZeta_re_eq_sub_mul_mellin_gaussMap`, `Papers.arxiv_1207_1126.tendsto_riemannZeta_add_integral_Ioi_gaussMap`

---

### 6. Harmonic Sawtooth Support Guard, Piecewise Mellin Summand, and Convergence Half-Plane (Section 2.3, Eqs (69), (72), and (73))

* **Compiled source (`arXiv:1207.1126v1`, Section 2.3, Eqs (69), (72), and (73))**:
  1. Eq (69) writes $w(x) = \lfloor 1/x \rfloor (x \lfloor 1/x \rfloor + x - 1)$ and the immediately following text states $w(x) = 0$ for all $|x| > 1$.
  2. Eq (72) (and the middle line of Eq (73)) prints $-\frac{n(n+1)^{-s} + s(n+1)^{-s} - n^{1-s}}{s(s - 1)}$ (the piecewise Mellin transform of $h_n(x)$ from Section 2.2.3, Eq (64)) as the value of $M_{x \to s}^{I_n} w(x)$, before arriving at the valid final series on the last line of Eq (73).
  3. The text preceding Eq (73) states that the resulting series converges to $\zeta(s)$ for all $\mathrm{Re}(s) \notin \mathbb{N}_{0^-}$.
* **Observation**:
  1. Without restricting $w(x)$ to $(0, 1]$, at $x = -2$ ($|x| = 2 > 1$), $\lfloor -1/2 \rfloor (-2 \lfloor -1/2 \rfloor - 2 - 1) = (-1)(2 - 3) = 1 \neq 0$.
  2. Direct integration of $w_n(x) x^{s-1} = n(n+1)x^s - n x^{s-1}$ on $(1/(n+1), 1/n)$ gives
     $$M_{x \to s}^{I_n} w(x) = \frac{n(n + 1)^{-s} - n^{1 - s} + s n^{-s}}{s(s + 1)},$$
     whose product with $s\,\frac{s + 1}{s - 1}$ yields the summand $\frac{n(n + 1)^{-s} - n^{1 - s} + s n^{-s}}{s - 1}$ on the last line of Eq (73). At $n = 1, s = 2$, the true integral is $\frac{5}{24}$ while Eq (72) gives $\frac{1}{8}$.
  3. Because the $n$-th summand decays as $\frac{s(s+1)}{2(s-1)} n^{-s-1}$, the series converges to $\zeta(s)$ on $\mathrm{Re}(s) > 0, s \neq 1$, whereas for $\mathrm{Re}(s) \le 0$ it diverges even away from nonpositive integers: at $s = -1/2 \notin \mathbb{N}_{0^-}$, each summand is bounded below by $\frac{1}{24(n + 2)}$, so the series diverges.
* **Lean counterexamples & amended theorems** (`HarmonicSawtooth.lean`):
  * Counterexamples: `Papers.arxiv_1207_1126.harmonicSawtooth_unguarded_neg_two_ne_zero`, `Papers.arxiv_1207_1126.sawtooth_mellin_eq990_counterexample`, `Papers.arxiv_1207_1126.not_summable_sawtooth_zeta_neg_one`
  * Amended statements: `Papers.arxiv_1207_1126.harmonicSawtooth_eq_zero_of_one_lt_abs`, `Papers.arxiv_1207_1126.mellin_harmonicSawtooth_I_n_complex`, `Papers.arxiv_1207_1126.mellin_harmonicSawtooth_I_n`, `Papers.arxiv_1207_1126.hasSum_riemannZeta_sawtooth`, `Papers.arxiv_1207_1126.riemannZeta_eq_mul_mellin_harmonicSawtooth`

---

### 7. Strict Inequality $p < x$ vs $p \le x$ in $\pi(x)$ and Sum Inside $\ln(\cdots)$ for Chebyshev's $\theta(x)$ (Section 2.4, Eqs (74)–(75))

* **Compiled source (`arXiv:1207.1126v1`, Sections 2.4.1–2.4.2, Eqs (74)–(75))**:
  Eq (74) writes $\pi(x) = \sum_{p < x}^{p \in \mathbb{P}} 1$, and Eq (75) writes
  $$\theta(x) = \sum_{k=1}^{\pi(x)} \ln(p_k) = \ln\!\left(\sum_{k=1}^{\pi(x)} p_k\right).$$
* **Observation**: Standard convention (as used in the prose immediately preceding Eq (75), *"sum of the logarithm of all primes $\leqslant x$"*, and in Eq (76)) includes $p = x$ in $\pi(x) = \sum_{p \le x}^{p \in \mathbb{P}} 1$: at $x = 2$, $\pi(2) = 1 \neq 0 = \sum_{p < 2}^{p \in \mathbb{P}} 1$. Likewise, a sum of logarithms equals the logarithm of the product (primorial), $\theta(x) = \ln\!\left(\prod_{k=1}^{\pi(x)} p_k\right)$; at $x = 5$, $\theta(5) = \ln(2 \cdot 3 \cdot 5) = \ln 30 \neq \ln(2 + 3 + 5) = \ln 10$.
* **Lean counterexamples & amended theorems** (`PrimeFunctions.lean`):
  * Counterexamples: `Papers.arxiv_1207_1126.primeCounting_two_ne_sum_lt`, `Papers.arxiv_1207_1126.chebyshev_theta_five_ne_log_sum_primes`
  * Amended statements: `Papers.arxiv_1207_1126.primeCounting_floor_eq_sum_Icc`, `Papers.arxiv_1207_1126.chebyshev_theta_eq_log_prod_range_nth`

---

### 8. Subscript $a_{n-1}$ vs $a_{n+1}$ in the Bühring–Srivastava Recurrence (Section 3.1, Eq (82); Section 3.2, Eq (91))

* **Compiled source (`arXiv:1207.1126v1`, Section 3.1, Eq (82), and Section 3.2, Eq (91))**:
  The second Pochhammer factor in the numerator of Eq (82) is printed as $(b_{n - 1} - a_{n - 1})_m$ (and Eq (91) omits the subscript $m$ on $(b_n + b_{n - 1} - a_{n + 1})_m$ before evaluating it as $(2 + 2 - 1)_m$).
* **Observation**: In Bühring–Srivastava's identity, Gauss's summation theorem eliminates the single upper parameter $a_{n+1}$ against the two lower parameters $b_n, b_{n-1}$, so the second numerator factor is $(b_{n - 1} - a_{n + 1})_m$ (when $a = \vec{1}_{n+1}$ in Section 3.2, $a_{n-1} = a_{n+1} = 1$, so the downstream specialization is unaffected). At $n = 2$, $a = (1, 2, \tfrac{1}{2})$, $b = (2, 2)$, $t = 0$, ${}_3F_2(a; b; 0) = 1$ whereas using $(b_1 - a_1)_m = (1)_m$ yields $\frac{4}{3\pi} \neq 1$.
* **Lean counterexample & amended theorems** (`AnalyticContinuation.lean`):
  * Counterexample: `Papers.arxiv_1207_1126.buhringSrivastava_eq1142_literal_ne`
  * Amended statements: `Papers.arxiv_1207_1126.generalized_buhringSrivastava_recurrence`, `Papers.arxiv_1207_1126.generalized_buhringSrivastava_recurrence_complex`

---

### 9. Normalization Factor $2 / t$ and Branch Indexing in $\mathrm{Li}_n^{F+1}(t)$ (Section 3.2, Eq (86))

* **Compiled source (`arXiv:1207.1126v1`, Section 3.2, Eq (86))**:
  Defines $\mathrm{Li}_n^{F+1}(t) = {}_{n+1}F_n(\vec{1}_{n+1}; \vec{2}^+_n; t)$ with three branches $n = 0$ (a ${}_0F_1(; 3; t)$ Bessel expression), $n = 1$ ($\frac{e^t}{t} - \frac{1}{t} - 1$), and $n \ge 2$ (a finite polylogarithm combination).
* **Observation**: First, ${}_{n+1}F_n(\vec{1}_{n+1}; \vec{2}^+_n; t)$ requires $n \ge 1$ lower parameters; the $n = 0$ Bessel formula corresponds to ${}_0F_1(; 3; t)$, and $n = 1$ corresponds to ${}_1F_1(1; 3; t)$. Second, because $(3)_k = \frac{(k + 2)!}{2!}$ carries a factor $\frac{1}{2}$, ${}_0F_1(; 3; t) = \frac{2}{t}(I_0(2\sqrt{t}) - \frac{1}{\sqrt{t}} I_1(2\sqrt{t}))$, ${}_1F_1(1; 3; t) = \frac{2}{t^2}(e^t - 1 - t)$, and ${}_{n+1}F_n(\vec{1}_{n+1}; \vec{2}^+_n; t) = 2\bigl(\sum_{j=1}^n (-1)^{n-j} \frac{\mathrm{Li}_j(t)}{t} + (-1)^n \frac{\mathrm{Li}_1(t) - t}{t^2}\bigr)$. For instance, ${}_1F_1(1; 3; 1) = 2(e - 2) \neq e - 2$.
* **Lean counterexample & amended theorems** (`AnalyticContinuation.lean`):
  * Counterexample: `Papers.arxiv_1207_1126.liFPlusOne_eq1206_literal_ne`
  * Amended statements: `Papers.arxiv_1207_1126.generalized_zero_one_three_eq_besselI`, `Papers.arxiv_1207_1126.generalized_one_one_three_eq_exp`, `Papers.arxiv_1207_1126.generalized_shiftLast_one_eq_sum_polylog`

---

### 10. $\Gamma(z)$ vs $\Gamma(a)$ in the Upper Incomplete Gamma Identity and Factor $t$ in $\mathrm{Li}_2^F(t)$ (Sections 3.2 & 3.2.1, Eqs (96), (99), and (101))

* **Compiled source (`arXiv:1207.1126v1`, Section 3.2, Eq (96), and Section 3.2.1, Eqs (99) and (101))**:
  Eq (96) writes $\Gamma(a, z) = \Gamma(z) - \frac{z^a}{a}\,{}_1F_1(a; a + 1; -z)$ with $\Gamma(z)$ instead of $\Gamma(a)$ (note that at $z = 1$ in Eq (94), the author already used the intended $\Gamma(m + 2)$ via $(m + 2)\Gamma(m + 2) = \Gamma(m + 3)$). In Section 3.2.1 (Eqs (99) and (101)), $\mathrm{Li}_2^F(t)$ is written as ${}_3F_2(1, 1, 1; 2, 2; t) = \sum_{m=0}^\infty r_2(m, t)$ without the outer factor $t$ from Eq (13) (`polylogHG 2 t = t * ₃F₂(1, 1, 1; 2, 2; t)`).
* **Observation**: For $a = 3, z = 1$, $\Gamma(3) = 2 \neq 1 = \Gamma(1)$, so $\Gamma(3, 1) = \Gamma(3) - \frac{1}{3}\,{}_1F_1(3; 4; -1) \neq \Gamma(1) - \frac{1}{3}\,{}_1F_1(3; 4; -1)$. In Section 3.2.1, at $t = \frac{1}{2}$, $\mathrm{Li}_2^F(\frac{1}{2}) = \frac{1}{2}{}_3F_2(1, 1, 1; 2, 2; \frac{1}{2}) \neq {}_3F_2(1, 1, 1; 2, 2; \frac{1}{2})$, while $\sum_{m=0}^\infty r_2(m, t)$ converges to ${}_3F_2(1, 1, 1; 2, 2; t) = \mathrm{Li}_2(t)/t$.
* **Lean counterexamples & amended theorems** (`ZetaConstants.lean`):
  * Counterexamples: `Papers.arxiv_1207_1126.eq1351_gamma_z_typo_ne`, `Papers.arxiv_1207_1126.polylogHG_two_half_ne_generalized`
  * Amended statements: `Papers.arxiv_1207_1126.upperIncompleteGamma_eq_gamma_sub_generalized`, `Papers.arxiv_1207_1126.hasSum_r2Term`, `Papers.arxiv_1207_1126.hasSum_r2Term_digamma`

---

### 11. Homogeneous Recurrence, Partial-Sum Normalization, and Wolstenholme Shift for $q_3(m)$ and $r_3(m)$ (Section 3.2.2, Eqs (104), (109), and (110))

* **Compiled source (`arXiv:1207.1126v1`, Section 3.2.2, Eqs (104), (109), and following Eq (110))**:
  1. Eq (104) writes $q_3(m) = (m^3 + 8m^2 + 21m + 18) q_3(m + 1) + (-2m^3 - 20m^2 - 67m - 75) q_3(m + 2) + (m^3 + 12m^2 + 48m + 64) q_3(m + 3)$ with $q_3(m)$ on the left-hand side instead of $0$.
  2. Eq (109) writes $r_3(m) = \frac{\pi^2}{6} - \sum_{k=1}^{m-1} \frac{1}{k^2} = \frac{\sum_{k=1}^\infty 1 / (k + m - 1)^2}{m + 1}$.
  3. The prose immediately following Eq (110) states that by Wolstenholme's theorem, $p$ divides $\mathrm{numer}(q_3(p - 1))$ for prime $p$.
* **Observation**:
  1. Using the paper's own explicit table Eq (110) ($q_3(0) = -1, q_3(1) = -\frac{5}{8}, q_3(2) = -\frac{49}{108}, q_3(3) = -\frac{205}{576}$), the right-hand side at $m = 0$ is $18(-\frac{5}{8}) - 75(-\frac{49}{108}) + 64(-\frac{205}{576}) = 0 \neq -1 = q_3(0)$; the recurrence is homogeneous ($0 = \dots$).
  2. Since $r_3(m) = \frac{\Psi^{(1)}(m + 2)}{m + 1} = \frac{\zeta(2, m + 2)}{m + 1}$, the finite-sum and tail-sum forms are $\frac{\pi^2/6 - \sum_{k=1}^{m+1} 1/k^2}{m + 1}$ and $\frac{\sum_{k=1}^\infty 1/(k + m + 1)^2}{m + 1}$. At $m = 1$, both printed forms disagree with $r_3(1) = \frac{\pi^2}{12} - \frac{5}{8}$.
  3. Because $q_3(m) = -\frac{1}{m + 1} \sum_{k=1}^{m+1} \frac{1}{k^2}$ is $0$-indexed, the quadratic harmonic sum $\sum_{k=1}^{p-1} \frac{1}{k^2}$ appears at index $m = p - 2$ (for primes $p \ge 5$). Indeed, at $p = 5$, $q_3(3) = -\frac{205}{576}$ has numerator divisible by $5$, whereas $q_3(4) = -\frac{5269}{18000}$ is not divisible by $5$.
* **Lean counterexamples & amended theorems** (`PrimeFunctions.lean`, `HigherZetaContinuations.lean`):
  * Counterexamples: `Papers.arxiv_1207_1126.q3Rat_recurrence_literal_ne`, `Papers.arxiv_1207_1126.r3Term_eq1495_literal_ne`, `Papers.arxiv_1207_1126.r3Term_tsum_literal_ne`, `Papers.arxiv_1207_1126.not_five_dvd_num_q3Rat_four`
  * Amended statements: `Papers.arxiv_1207_1126.q3Rat_recurrence`, `Papers.arxiv_1207_1126.r3Term_eq_pi_sq_div_six_sub_sum_div`, `Papers.arxiv_1207_1126.r3Term_eq_tsum_div`, `Papers.arxiv_1207_1126.prime_dvd_num_q3Rat_sub_two`

---

### 12. Constant Summand $1 / n$ in the Harmonic Number Sum (Section 3.2.3, Eq (113))

* **Compiled source (`arXiv:1207.1126v1`, Section 3.2.3, Eq (113))**:
  $$H(n) = \sum_{i=1}^n \frac{1}{n}.$$
* **Observation**: The summand uses the upper limit $n$ rather than the summation index $i$: $H(n) = \sum_{i=1}^n \frac{1}{i}$. At $n = 2$, $H(2) = \frac{3}{2} \neq 1 = \sum_{i=1}^2 \frac{1}{2}$.
* **Lean counterexample & amended theorems** (`HypergeometricFoundations.lean`):
  * Counterexample: `Papers.arxiv_1207_1126.harmonic_two_ne_sum_const_inv`
  * Amended statements: `Papers.arxiv_1207_1126.harmonic_eq_digamma_add_eulerMascheroni`, `Papers.arxiv_1207_1126.harmonic_eq_tsum_div`, `Papers.arxiv_1207_1126.harmonic_eq_generalized`

---

### 13. Supercritical Hypergeometric Convergence Exception for Nonpositive Integer Upper Parameters (Appendix Section 4.1.1, Eq (118))

* **Compiled source (`arXiv:1207.1126v1`, Appendix Section 4.1.1, Eq (118))**:
  The fourth case of Eq (118) states that ${}_pF_q(a_1, \dots, a_p; b_1, \dots, b_q; t)$ converges for $p > q + 1$ only when $t = 0$.
* **Observation**: When $p > q + 1$ and no upper parameter $a_i$ is a nonpositive integer ($a_i \notin -\mathbb{N}$), the series indeed diverges for every $t \neq 0$. However, if some upper parameter $a_i \in -\mathbb{N}$, the Pochhammer symbols $(a_i)_k$ vanish for $k > -a_i$, so the series terminates as a polynomial and converges for every $t \in \mathbb{C}$ (e.g. ${}_3F_1(-1, 1, 1; 1; 2)$). (Similarly, the third case of Eq (118) covers unit-circle convergence $\Vert t \Vert = 1$ at $\mathrm{bal}({}_pF_q) \ge 1$, whereas convergence holds whenever $\mathrm{Re}(\mathrm{bal}({}_pF_q)) > 0$.)
* **Lean counterexample & amended theorems** (`HypergeometricConvergence.lean`):
  * Counterexample: `Papers.arxiv_1207_1126.generalizedCoeff_gt_terminating_counterexample`
  * Amended statements: `Papers.arxiv_1207_1126.not_summable_generalizedCoeff_of_gt`, `Papers.arxiv_1207_1126.summable_norm_generalizedCoeff_of_norm_eq_one`

---

### 14. Missing Factor $(t - 1)$ and Coefficient Notation in the Expanded $p = q + 1$ ODE (Appendix Section 4.1.1, Eq (120))

* **Compiled source (`arXiv:1207.1126v1`, Appendix Section 4.1.1, Eq (120))**:
  $$a_0 f(t) + t^q \frac{d^{q+1}}{dt^{q+1}} f(t) + \sum_{n=1}^q t^{n - 1} (t a_n - b_n) \frac{d^n}{dt^n} f(t) = 0.$$
* **Observation**: Expanding Eq (119) when $p = q + 1$ and $b_0 = 1$ (so the outer $\theta_t$ cancels a factor of $t$) produces $(t - 1) t^q f^{(q+1)}(t)$ at top order — reflecting the regular singular point at $t = 1$ — and elementary-symmetric/Stirling combinations $A_m, B_m$ rather than the raw hypergeometric parameters $a_n, b_n$. Without $(t - 1)$ on $t^q f^{(q+1)}(t)$, even for $q = 1$, $f(t) = {}_2F_1(1, 1; 2; t) = -\frac{\ln(1 - t)}{t}$ satisfies no differential equation of the printed form on $(0, 1)$ for any constants $a_0, a_1, b_1 \in \mathbb{C}$.
* **Lean counterexample & amended theorem** (`PolylogODE.lean`):
  * Counterexample: `Papers.arxiv_1207_1126.hypergeometricDiffOp_eq1641_literal_ne`
  * Amended statement: `Papers.arxiv_1207_1126.hypergeometricDiffOp_cons_one_eq_expanded`

---

### 15. Swapped Hurwitz Zeta Arguments in the Polygamma Identity (Appendix Section 4.2.1, Eq (122))

* **Compiled source (`arXiv:1207.1126v1`, Appendix Section 4.2.1, Eq (122))**:
  $$\Psi^{(n)}(x) = (-1)^{n + 1} n!\,\zeta(x, n + 1) \qquad (n \ge 1),$$
  under the standing convention $\zeta(t, a) = \sum_{k=0}^\infty (k + a)^{-t}$ from Eq (4).
* **Observation**: Comparing with $\Psi^{(n)}(x) = \sum_{k=0}^\infty \frac{(-1)^{n+1} n!}{(k + x)^{n+1}}$ earlier in Eq (122) shows that the exponent is $n + 1$ and the shift is $x$, i.e. $\Psi^{(n)}(x) = (-1)^{n + 1} n!\,\zeta(n + 1, x)$ (as used in Section 3.2.2, Eq (109): $\Psi^{(1)}(m + 2) = \zeta(2, m + 2)$). At $n = 1, x = 3$, $\zeta(2, 3) \ge \frac{1}{3} > \frac{7}{24} \ge \zeta(3, 2)$.
* **Lean counterexample & amended theorem** (`HypergeometricFoundations.lean`):
  * Counterexample: `Papers.arxiv_1207_1126.hurwitzZetaReal_two_three_ne_three_two`
  * Amended statement: `Papers.arxiv_1207_1126.polygamma_eq_mul_hurwitzZetaReal`

---

### 16. Integration Variable $s$ Written for $t$ in the Abel–Plana Integral for $\zeta(t)\rvert_{t=0}$ (Section 1.1.5, Eq (28))

* **Compiled source (`arXiv:1207.1126v1`, Section 1.1.5, Eq (28))**:
  $$\left.\zeta(t)\right|_{t=0} = \left.\left(\frac{1}{2} + \frac{1}{t - 1} + 2 \int_0^\infty \frac{\sin(s \arctan(s)) (1 + s^2)^{-\frac{s}{2}}}{e^{2\pi s} - 1}\,ds\right)\right|_{t=0} = \mathrm{Li}_0(-1) = -\frac{1}{2}.$$
* **Observation**: In the Abel–Plana integral representation of $\zeta(t)$ ($t \neq 1$), the integrand depends on $t$ rather than the integration variable $s$ inside the trigonometric and algebraic factors:
  $$\zeta(t) = \frac{1}{2} + \frac{1}{t - 1} + 2 \int_0^\infty \frac{\sin(t \arctan s)\,(1 + s^2)^{-t/2}}{e^{2\pi s} - 1}\,ds \qquad (t \neq 1).$$
  At $t = 0$, $\sin(0 \cdot \arctan s) = 0$ makes the integral vanish and yields $\zeta(0) = \frac{1}{2} - 1 + 0 = -\frac{1}{2}$. By contrast, with $s$ written for $t$ in Eq (28), the integral $\int_0^\infty \frac{\sin(s \arctan s)(1 + s^2)^{-s/2}}{e^{2\pi s} - 1}\,ds$ is independent of $t$ and strictly positive (with value $\approx +0.008434$), so the printed expression differs strictly from $\zeta(0) = -\frac{1}{2}$.
* **Lean counterexamples & amended theorems** (`AbelPlana.lean`):
  * Counterexamples: `Papers.arxiv_1207_1126.abelPlana_s_for_t_integral_pos`, `Papers.arxiv_1207_1126.riemannZeta_zero_ne_abelPlana_s_for_t`
  * Amended statements: `Papers.arxiv_1207_1126.riemannZeta_eq_abelPlana`, `Papers.arxiv_1207_1126.riemannZeta_zero_abelPlana`

---

### 17. Convergence Half-Plane $\mathrm{Re}(s) > 0$ in the Gauss-Map Mellin Representation (Section 2.2.3, Eqs (64)–(65))

* **Compiled source (`arXiv:1207.1126v1`, Section 2.2.3, prose before Eq (64) and Eq (65))**:
  The text immediately preceding Eqs (64)–(65) states that taking the Mellin transform of $h(x)$ over $(0, 1)$ gives an analytic continuation of $\zeta(s)$ *"which is convergent when $s$ is not equal to a negative integer, $0$, or $1$,"* remarking that the series diverges only at nonpositive integers and $s = 1$.
* **Observation**: On any individual interval $I_n = (1 / (n + 1), 1 / n)$ ($n \ge 1$), the domain is bounded away from $0$, so the piecewise Mellin formula $M_{x \to s}^{I_n} h(x) = -\frac{n(n + 1)^{-s} + s(n + 1)^{-s} - n^{1 - s}}{s(s - 1)}$ holds for all $s \in \mathbb{C} \setminus \{0, 1\}$. Globally, however, expanding $(n + 1)^{-s} = n^{-s}(1 - \frac{s}{n} + \frac{s(s + 1)}{2n^2} + O(n^{-3}))$ gives
  $$M_{x \to s}^{I_n} h(x) = \frac{1}{2}\,n^{-s - 1} + O(n^{-s - 2}),$$
  so both the unit-interval Mellin integral $\int_0^1 h(x) x^{s - 1}\,dx$ and the series $\sum_{n=1}^{\infty} M_{x \to s}^{I_n} h(x)$ converge on $\mathrm{Re}(s) > 0, s \neq 1$, and diverge for $\mathrm{Re}(s) \le 0$ even away from nonpositive integers. In particular, at $s = -\frac{1}{2}$ (which is not a negative integer, $0$, or $1$), the $n$-th summand is positive and bounded below by $\frac{1}{6(n + 2)}$, so the series diverges.
* **Lean counterexample & amended theorems** (`GaussMapAndSawtooth.lean`):
  * Counterexample: `Papers.arxiv_1207_1126.not_summable_gaussMap_zeta_neg_half`
  * Amended statements: `Papers.arxiv_1207_1126.mellin_gaussMap_I_n_complex`, `Papers.arxiv_1207_1126.mellin_gaussMap_I_n` (on $s \neq 0, 1$); `Papers.arxiv_1207_1126.riemannZeta_eq_sub_mul_mellin_gaussMap`, `Papers.arxiv_1207_1126.hasSum_mellin_gaussMap`, `Papers.arxiv_1207_1126.hasSum_riemannZeta_gaussMap`, `Papers.arxiv_1207_1126.riemannZeta_eq_sub_mul_tsum_gaussMap`, `Papers.arxiv_1207_1126.riemannZeta_eq_sub_mul_integral_gkwOp` (on $\mathrm{Re}(s) > 0, s \neq 1$)

---

### 18. Real-Domain Specialization of the Gauss ${}_2F_1$ Connection Formula and Minor Notation Clarifications (Section 1.1, Eq (2); Section 1.1.3, Eqs (13)–(14); Section 3.1, Eq (80))

* **Compiled source (`arXiv:1207.1126v1`, Section 1.1 Eq (2), Section 1.1.3 Eqs (13)–(14), and Section 3.1 Eq (80))**:
  1. Eq (80) states Gauss's ${}_2F_1(a_1, a_2; b_1; z)$ connection formula near $z = 1$ in formal algebraic form without specifying real vs. complex parameter restrictions or the cut on $1 - z$.
  2. Eq (2) writes $e^s$ instead of $e^x$ (and matches $s$ and $t$) in the exponential denominator of the Mellin integral for $\eta(t)$.
  3. The intermediate third line of Eq (13) omits the factorial denominator $k!$ relative to the surrounding lines, and Eq (14) writes $\vec{1}_{n+1}$ / $\vec{2}_n$ inside ${}_nF_{n-1}$ where the parameter vectors have lengths $n$ and $n - 1$.
* **Observation**:
  1. `ordinaryHypergeometric_connection_gamma_one_sub` formalizes Eq (80) for real parameters $a_1, a_2, b_1 \in \mathbb{R}$ and $z \in (0, 1)$ under the standard non-pole and non-integer-$(b_1 - a_1 - a_2)$ hypotheses, building directly on `Real.ordinaryHypergeometric_connection_one_sub` from `PaperLib`.
  2. `dirichletEta_eq_inv_Gamma_mul_integral_Ioi` proves the Mellin integral for $\eta(t)$ on $\mathrm{Re}(t) > 0$ over $(0, \infty)$ with the standard kernel $x^{t-1}/(e^x + 1)$.
  3. `polylogHG_eq_complexPolylog_of_le` and `hasDerivAt_polylogHG` formalize the power series and derivative identity $(d/dt)\mathrm{Li}_n(t) = \mathrm{Li}_{n-1}(t)/t$ with the standard $k!$ denominator and $(n, n - 1)$ parameter lengths.
* **Lean statements** (`HypergeometricFoundations.lean`, `AnalyticContinuation.lean`):
  * `Papers.arxiv_1207_1126.ordinaryHypergeometric_connection_gamma_one_sub`
  * `Papers.arxiv_1207_1126.dirichletEta_eq_inv_Gamma_mul_integral_Ioi`
  * `Papers.arxiv_1207_1126.polylogHG_eq_complexPolylog_of_le`, `Papers.arxiv_1207_1126.hasDerivAt_polylogHG`

## Source & Attribution

* **Title**: *Two New Zeta Constants: Fractal String, Continued Fraction, and Hypergeometric Aspects of the Riemann Zeta Function*
* **Author**: Stephen Crowley (`stephen.crowley@mavs.uta.edu`)
* **Copyright**: Copyright © 2012 Stephen Crowley, retained under Creative Commons Attribution 3.0 Unported (`CC BY 3.0`).
* **Source**: [https://arxiv.org/abs/1207.1126v1](https://arxiv.org/abs/1207.1126v1) — formalized version `arXiv:1207.1126v1` (`TwoNewZetaConstants.tex`, submitted 2012-07-04).
* **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) (full legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
* **Disclaimer of Warranties**: The original preprint is licensed without representations or warranties of any kind, and subject to the disclaimer of warranties and limitation on liability in Sections 5 and 6 of the [CC BY 3.0 legal code](https://creativecommons.org/licenses/by/3.0/legalcode).
* **Modifications / Adaptation Notice**: This package (`Papers/arxiv-1207.1126/`) and its `Papers.arxiv_1207_1126.*` Lean 4 modules constitute an AI-generated Lean 4 formalization adapted from `arXiv:1207.1126v1`. Mathematical definitions, differential equations, series continuations, operator identities, and proofs have been translated into Lean 4 (`Apache-2.0`), with typographical and indexing discrepancies documented and repaired in `## Formalization Notes`. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Overview & Scope

Crowley's preprint investigates three connected perspectives on the Riemann zeta function $\zeta(s)$ and polylogarithm $\mathrm{Li}_n(t)$:

1. **Hypergeometric polylogarithms and differential equations (Section 1 & Appendix Section 4)**: Expressing $\mathrm{Li}_n(t) = t\,{}_{n+1}F_n(\vec{1}_{n+1}; \vec{2}_n; t)$ and $\zeta(n) = {}_{n+1}F_n(\vec{1}_{n+1}; \vec{2}_n; 1)$ as generalized hypergeometric series, deriving the $(n + 1)$-th order linear differential equation whose coefficients are Stirling numbers $\left\{{n+1 \atop m}\right\}$ and $2$-restricted Stirling numbers $\left\{{n+1 \atop m}\right\}_2$, characterizing its complete $(n + 1)$-parameter family of solutions on $(0, 1)$, and computing its Frobenius indicial polynomial at $t = 1$ with double root $n - 1$ equal to the hypergeometric balance excess.
2. **Fractal strings, the Gauss map, transfer operators, and the harmonic sawtooth (Section 2)**: Partitioning $(0, 1) \setminus \{1 / (n + 1) : n \ge 1\}$ into oblong intervals $I_n = (1 / (n + 1), 1 / n)$ of length $\frac{1}{n(n+1)}$, analyzing the Gauss map $h(x) = \{1/x\}$, the Gauss–Kuzmin–Wirsing transfer operator $U_h$, the shift-difference operator $S_h$, and the harmonic sawtooth $w(x) = \lfloor 1/x \rfloor (x \lfloor 1/x \rfloor + x - 1)$, and establishing Mellin-transform representations of $\zeta(s)$ alongside classical prime-counting, Chebyshev, and von Mangoldt identities.
3. **Bühring–Srivastava continuation and the two new zeta constants (Section 3)**: Specializing the Bühring–Srivastava ${}_{n+1}F_n$ recurrence near $z = 1$ to obtain the oblong-denominator shift series
   $$\zeta^F(n) = \sum_{m=0}^{\infty} \frac{{}_nF_{n-1}(\vec{1}_n; \vec{2}_{n-2}, 3 + m; 1)}{(m + 1)(m + 2)} \qquad (n \ge 2),$$
   and extending this series formally to $n = 0$ and $n = 1$ to obtain the two headline constants
   $$\zeta^F(0) = \sum_{m=0}^{\infty} \frac{{}_0F_1(; m + 3; 1)}{(m + 1)(m + 2)} = I_0(2) - 1 \approx 1.2795853,$$
   $$\zeta^F(1) = \sum_{m=0}^{\infty} \frac{{}_1F_1(1; m + 3; 1)}{(m + 1)(m + 2)} = \mathrm{Ei}(1) - \gamma \approx 1.3179022,$$
   together with higher continuations $\zeta^F(1) \to \zeta^F(2) = \pi^2/6$, $\mathrm{Li}_1^F(t) \to \mathrm{Li}_2^F(t)$, $\zeta^F(2) \to \zeta^F(3)$ (involving the rational sequence $q_3(m)$ and Wolstenholme prime divisibility), and $\zeta^F(3) \to \zeta^F(4) = \pi^4/90$.

### Scope Notes

Every formalizable definition, equation, recurrence, differential operator identity, Mellin or Abel–Plana integral, Prime Number Theorem limit, and hypergeometric continuation in Sections 1–4 is formalized under standard Lean axioms. Three brief background remarks in the text lie outside the formalized theorem set:

* **Cantor–Bendixson and compact-complement prose remark (Section 2.1, immediately following Eq (31))**: While introducing standard fractal strings, Section 2.1 recalls in prose the Cantor–Bendixson decomposition of closed subsets and the finite-length representation $\Omega(K) = (a, b) \setminus K$ of compact subsets $K \subset \mathbb{R}$, citing Lapidus–van Frankenhuijsen and Rudin. The concrete fractal string constructed and analyzed throughout Section 2 is `gaussFractalString` (`GaussMapAndSawtooth.lean`).
* **Heuristic explicit formula recall (Section 2.4.2, Eq (76), final line)**: While recalling properties of Chebyshev's $\psi(x)$, the final line of Eq (76) writes von Mangoldt's conditionally convergent sum $\sum_\rho x^\rho / \rho$ over non-trivial zeta zeros without symmetric height truncation $\lim_{T \to \infty} \sum_{|\mathrm{Im}\,\rho| \le T}$ or jump normalization $\psi_0(x)$ at prime powers. The four unconditional identities in Eq (76) ($\psi(x)$ via prime powers, $\theta(x^{1/k})$, $\ln \mathrm{lcm}(1, \dots, \lfloor x \rfloor)$, and $\sum_{n \le x} \Lambda(n)$) together with the Prime Number Theorem limits (Eqs (77)–(79)) are proved in `PrimeFunctions.lean`.
* **Unspecified exercise polynomials in $r_4(m, t)$ (Section 3.2.3, Eq (112))**: For the $t$-dependent summand $r_4(m, t)$, the author sketches an ansatz involving unspecified polynomials $a(t, m)$ and $b(t, m)$ explicitly left as an exercise with Maple. All concrete identities in Section 3.2.3 — the $\zeta^F(4)$ hypergeometric series (`hasSum_zetaFFour`, Eq (111)), the harmonic-number representations (`harmonic_eq_digamma_add_eulerMascheroni`, `harmonic_eq_tsum_div`, `harmonic_eq_generalized`, Eq (113)), and both polygamma series for $\zeta(4) = \pi^4 / 90$ (`hasSum_zeta_four_polygamma`, `hasSum_zeta_four_polygamma_nested`, Eq (114)) — are formalized in full.

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_1207_1126` across 11 modules:

| Source Section | Module | Key Formalized Results |
|:--- |:--- |:--- |
| §1.1, §1.1.1–1.1.3, §1.1.5, §4.1, §4.2 | `HypergeometricFoundations.lean` | Parameter vectors `constVec`, `oneConsConstVec`, `shiftLastVec` (Eqs (83), (88)); odd-term, Dirichlet $\eta(t)$ (Eqs (1)–(2)), reflection (Eq (3)), Hurwitz zeta (Eqs (4)–(5)), and Lerch transcendent (Eqs (6)–(12)) identities; `polylogHG` and `zetaHG` (Eqs (13)–(17), (27)); harmonic (Eq (113)), polygamma (Eqs (121)–(123)), Bessel $I_n$ (Eq (87)), and Cauchy principal-value $\mathrm{Ei}$ (Eq (95)) hypergeometric formulas |
| §1.1.5 | `AbelPlana.lean` | Abel–Plana integrand `abelPlanaIntegrand`, uniform exponential domination (`abelPlanaIntegrand_integrableOn`), entire analytic continuation (`abel_plana_differentiable`), $\zeta(t)$ integral identity for $t \ne 1$ (`riemannZeta_eq_abelPlana`, Eq (28)), specialization at $t = 0$ (`riemannZeta_zero_abelPlana`), and strict-positivity witness for the printed $s$-for-$t$ integrand (`abelPlana_s_for_t_integral_pos`, `riemannZeta_zero_ne_abelPlana_s_for_t`) |
| §4.1 & §4.1.1 | `HypergeometricConvergence.lean` | Four-regime convergence classification of ${}_pF_q(a; b; t)$ (Eq (118): $p \le q$ entire, $p = q + 1$ for $\Vert t \Vert < 1$ and $\Vert t \Vert = 1$ with $\mathrm{Re}(\mathrm{bal}) > 0$, $p > q + 1$ non-terminating divergence off $0$) and general $(p, q)$ Euler-theta hypergeometric differential equation `genHypergeometricDiffOp` (Eq (119)) |
| §1.1.4 & §4.1.1 | `PolylogODE.lean` | Stirling and $r$-restricted Stirling combinatorics (`rStirlingSecond`, Eqs (18)–(20)), Euler operator Stirling expansion, polylogarithm differential operator (`polylogDiffOp`, Eq (21)), $p = q + 1$ expanded hypergeometric ODE (Eqs (119)–(120)), and kernel `polylogGenSolG` (Eqs (23)–(24)) |
| §1.1.4 | `PolylogIndicial.lean` | General solution soundness and completeness on $(0, 1)$ (`polylogGeneralSol`, Eq (22)), monic indicial polynomial `polylogIndicial` and Gamma-ratio `polylogIndicialGamma` (Eqs (25)–(26)), Frobenius $(1 - t)^\rho$ limit, and root multiplicities $\{0, 1, \dots, n - 1, n - 1\}$ matching balance excess |
| §2.1–2.2.3 | `GaussMapAndSawtooth.lean` | `StandardFractalString` and `gaussFractalString` (Eqs (29)–(31), (48), (55)–(56)); Gauss map real-line formulas and boundary limits (Eqs (32)–(36)); transfer operators `gkwOp`, `gkwOpComplex` (Eqs (39)–(43)) and `shiftDiffOp` (Eqs (41), (44)–(46)); piecewise integrals (Eqs (47)–(62)), Euler–Mascheroni limits (Eq (45)), complex/real Mellin-transform continuations of $\zeta(s)$ on $\mathrm{Re}(s) > 0$ (`hasSum_riemannZeta_gaussMap`, `riemannZeta_eq_sub_mul_tsum_gaussMap`, Eqs (63)–(67)), and `s = -1/2` divergence counterexample (`not_summable_gaussMap_zeta_neg_half`) |
| §2.3 | `HarmonicSawtooth.lean` | `sawtoothPiece` and `harmonicSawtooth`, Heaviside step-difference identity, piecewise integrals $\frac{1}{2n(n+1)}$ and unit integral $\frac{1}{2}$, complex and real Mellin-transform $\zeta(s)$ series on $\mathrm{Re}(s) > 0$ (Eqs (68)–(73)), and divergence counterexamples |
| §2.4 & §3.2.2 | `PrimeFunctions.lean` | Prime counting $\pi(\lfloor x \rfloor)$ (Eq (74)), Chebyshev $\theta(x)$ and $\psi(x)$ (Eqs (75)–(76)), von Mangoldt $\Lambda(n)$ via $\mathrm{lcm}$ ratios and $-\zeta'/\zeta$ (Eqs (77)–(78)), Prime Number Theorem limits (`tendsto_primeCounting_div`, `tendsto_chebyshevPsi_div`, `tendsto_chebyshevTheta_div`, Eq (79)), rational sequence `q3Rat` (Eqs (105), (110)), 3rd-order recurrence (Eq (104)), and Wolstenholme prime divisibility (`prime_dvd_num_q3Rat_sub_two`) |
| §3.1 & §3.2 | `AnalyticContinuation.lean` | Gauss ${}_2F_1$ connection formula near $z = 1$ (Eq (80)), Gauss summation (Eq (81)), divergence of $\zeta^F(1)$, real and complex Bühring–Srivastava recurrences (Eq (82)), contiguous shifts of $\mathrm{Li}_n^F(t)$ and closed forms of $\mathrm{Li}_n^{F+1}(t)$ (Eqs (83)–(88)), and oblong continuation series (`hasSum_polylogHG_continuation`, `hasSum_riemannZeta_continuation`, Eqs (89)–(93)) |
| §3.2 & §3.2.1 | `ZetaConstants.lean` | Headline constants `zetaFZero_eq` ($\zeta^F(0) = I_0(2) - 1$) and `zetaFOne_eq` ($\zeta^F(1) = \mathrm{Ei}(1) - \gamma$), Bessel $I_m(2)$ and upper incomplete $\Gamma(m + 2, 1)$ summand formulas, numerical enclosures (`zetaFZero_bounds`, `zetaFZero_inv_bounds`, `zetaFOne_bounds`, `zetaFOne_inv_bounds`, Eqs (94)–(97)), Basel sum `hasSum_zetaFTwo` (Eq (98)), and digamma-logarithm expansion of `r2Term` (Eqs (99)–(102)) |
| §3.2.2 & §3.2.3 | `HigherZetaContinuations.lean` | `r3Term` trigamma / $q_3(m)$ / Hurwitz / shifted-${}_3F_2$ identities (Eqs (106)–(109)), $\zeta^F(3)$ trigamma series (`hasSum_r3Term`, `hasSum_polygamma_one_div`, Eqs (103), (108)), $\zeta^F(4)$ series (`hasSum_zetaFFour`, Eq (111)), and tetragamma series for $\zeta(4) = \pi^4/90$ (`hasSum_zeta_four_polygamma`, `hasSum_zeta_four_polygamma_nested`, Eq (114)) |

## Verification

From the repository root:

```bash
lake build --no-ansi -q Papers
lake env .lake/build/bin/module-system --require-oleans --module Papers.arxiv_1207_1126
lake exe runLinter --no-build $(ls Papers/arxiv_1207_1126/*.lean | sed 's|/|.|g; s|\.lean$||')
```

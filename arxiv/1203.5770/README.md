# Formalization of `arXiv:1203.5770v1` — *On the Boundedness of Solutions of a Rational System with a Variable Coefficient*

Lean 4 (`v4.36.0`, `module` system) formalization of Elias Camouzis,
*On the Boundedness of Solutions of a Rational System with a Variable Coefficient*
([arXiv:1203.5770v1](https://arxiv.org/abs/1203.5770)).

## Refuted Key Results

Two statements in Section 2 of `arXiv:1203.5770v1` do not hold as stated under the paper's standing
hypotheses and are formally disproved on explicit positive solutions of System (1.1), alongside
sharp conditional repairs:

- **Theorem 2.1** (`main.tex:279`): refuted by
  `Papers.arxiv_1203_5770.Dynamics.erratum_thm2_1_disproof` (`Counterexample.lean`), which exhibits
  an explicit positive solution with $1/16 \le \gamma_n \le 1/2$ whose components $x_n$ and $y_n$
  are both unbounded above; conditional upper bounds and the exact equivalence under
  $\gamma_n \le g < 1$ are proved in `Papers.arxiv_1203_5770.Dynamics.bounded_of_y_ge_pos` and
  `Papers.arxiv_1203_5770.Dynamics.bounded_tfae` (`Boundedness.lean`).
- **Lemma 2.6(4)–(5)** (`main.tex:478`): refuted by
  `Papers.arxiv_1203_5770.Dynamics.erratum_lemma2_6_parts4_5_disproof` (`Boundedness.lean`), which
  exhibits a subsequence $k$ with $\{x_{k_i}\}$ bounded and $w_{k_i} \to M \in [1/2, 1]$ for which
  both $\liminf_{i,n\to\infty} \phi(k_i, n) = 0$ and $\liminf_{i\to\infty} x_{k_i+1} = 0$;
  conditional repairs are proved in
  `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part4_of_uniform_tail`,
  `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part4_of_y_ge_pos`,
  `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part5_of_liminf_phi_pos`, and
  `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part5_of_y_ge_pos` (`DoubleSums.lean`).

## Formalization Notes

Formalization notes for Elias Camouzis, *On the Boundedness of Solutions of a Rational System with a
Variable Coefficient* (`main.tex`, `arXiv:1203.5770v1`).

Three statements in Section 2 do not hold as literally written under the paper's standing
assumptions. Each entry below records the exact compiled source location, the mathematical
explanation, the compiling Lean counterexample on genuine positive solutions of System (1.1), and
the sharp amended theorem(s).

---

### 1. Index Shift in Equations (2.1) and (2.3)

1. **Source location**: `main.tex:304` (Section 2, Eq. (2.1), lines 304–315), `main.tex:429`
   (Lemma 2.5, Eq. (2.3)), and `main.tex:499` (Lemma 2.6(3) proof).
2. **Mathematical explanation**:
   `main.tex:296`–`297` define the expanded partial sum
   $$\phi(i, n) = x_{i+1} + \gamma_{i-1} x_{i+2} + \gamma_{i-1}\gamma_i x_{i+3} + \dots + \gamma_{i-1}\cdots \gamma_{i+n-3} x_{i+n},$$
   and `main.tex:310`–`315` set $\mu(i, 1) = 1$ and $\mu(i, k) = \prod_{j=i-1}^{k+i-3} \gamma_j$ for
   $k \ge 2$ (so $\mu(i, 2) = \gamma_{i-1}$). However, Eq. (2.1) (`main.tex:305`) and Eq. (2.3)
   (`main.tex:429`) write $\sum_{k=0}^{n-1} \mu(i, k) x_{i+k+1}$ and
   $\sum_{k=0}^\infty \mu(i, k) x_{i+k+1}$, which leaves $\mu(i, 0)$ unspecified and places the
   weight $\mu(i, 1) = 1$ rather than $\mu(i, 2) = \gamma_{i-1}$ on $x_{i+2}$. Similarly,
   `main.tex:499` prints $\mu(k_i, n)$ inside a sum over $k$. The formula consistent with
   `main.tex:296`–`297`, Lemma 2.4 (Eq. (2.2)), and Lemma 2.5 is
   $$\phi(i, n) = \sum_{k=1}^n \mu(i, k) x_{i+k} = \sum_{k=0}^{n-1} \mu(i, k+1) x_{i+k+1}.$$
   For $\gamma_n = 1/2$ and $(x_0, y_0) = (1, 1)$, the consistent sum gives $\phi(0, 2) = 4/3$,
   whereas the literal unshifted sum (with $\mu(i, 0) = 1$) gives $5/3$, breaking Lemma 2.4 at
   $(i, n) = (0, 2)$ ($3/2 \neq 5/3 + (1/4)(2/3) = 11/6$).
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_1203_5770.Dynamics.literalPhiShifted` and
     `Papers.arxiv_1203_5770.Dynamics.erratum_phidef_shift_disproof`
     (`Papers/arxiv_1203_5770/DoubleSums.lean`)
4. **Sharp amended definition and theorems**:
   - `Papers.arxiv_1203_5770.Dynamics.phi` (`∑ k ∈ Finset.Icc 1 n, mu γ i k * x (i + k)`),
     `Papers.arxiv_1203_5770.Dynamics.dualW_eq_phi_add_mu_mul_dualW` (Lemma 2.4),
     `Papers.arxiv_1203_5770.Dynamics.tendsto_phi_eq_dualW`, and
     `Papers.arxiv_1203_5770.Dynamics.hasSum_mu_mul_x_eq_dualW` (Lemma 2.5)
     (`Papers/arxiv_1203_5770/DoubleSums.lean`).

---

### 2. Lemma 2.6, Parts 4 and 5

1. **Source location**: `main.tex:445` (Section 2, Lemma 2.6, lines 445–488; Parts 4 and 5 at
   `main.tex:478`–`487`; proof at `main.tex:505`–`624`).
2. **Mathematical explanation**:
   Assuming $0 < \gamma' \le \gamma_n \le \gamma < 1$, boundedness of $\{x_{k_i}\}$, and
   $\lim_{i \to \infty} w_{k_i} = M \in (0, \infty)$, Parts 4 and 5 conclude respectively that
   $\liminf_{i,n \to \infty} \phi(k_i, n) > 0$ and $\liminf_{i \to \infty} x_{k_i + 1} > 0$.
   In the proof of Part 4 (`main.tex:505`–`575`), the argument extracts from $\liminf_{i,n\to\infty}
   \phi(k_i, n) = 0$ a decreasing double subsequence $\{\phi(k_{i_s}, n_j)\}$ with
   $\phi(k_{i_s}, n_j) < \phi(p, q)$ for all $(p, q) < (k_{i_s}, n_j)$, even though
   $n \mapsto \phi(i, n)$ is strictly increasing for every fixed $i$, and later
   (`main.tex:529`–`563`) handles only the case where some finite $N$ has
   $\liminf_{s\to\infty} \phi(k_{i_s}, N+1) > 0$, omitting the case
   $\lim_{s\to\infty} \phi(k_{i_s}, j) = 0$ for all $j \ge 1$.

   That omitted case occurs along genuine positive solutions with
   $0 < \gamma' \le \gamma_n \le \gamma < 1$. Set $x_0 = 2^{-50}$, $y_0 = 1$, and
   $$\gamma_n = \begin{cases} 1/2 & \text{if } y_n \ge 1, \\ 1/16 & \text{if } y_n < 1, \end{cases}$$
   so $1/16 \le \gamma_n \le 1/2$ for all $n \ge 0$. At the cycle entry indices $k_s$ ($k_0 = 1 <
   k_1 < \dots$) where $y_{k_s - 1} \ge 1 > y_{k_s}$, one has $y_{k_s} \in [1/2, 1)$ and
   $x_{k_s} \le 2^{-2(s+5)^2} \to 0$. Choosing a convergent subsequence $y_{k_{s_i}} \to L \in
   [1/2, 1]$ gives $\{x_{k_{s_i}}\}$ bounded (in fact tending to $0$) and
   $w_{k_{s_i}} = \frac{1/2 + x_{k_{s_i}}}{y_{k_{s_i}}} \to M := \frac{1}{2L} \in [1/2, 1]$,
   while $y_{k_{s_i} + r} \ge 16^{-r} / 2$ implies $x_{k_{s_i} + r + 1} \to 0$ as $i \to \infty$
   for every fixed $r \ge 0$. Consequently $\liminf_{i\to\infty} x_{k_{s_i}+1} = 0$,
   $\lim_{i\to\infty} \phi(k_{s_i}, N) = 0$ for every fixed $N \ge 1$, and
   $\liminf_{i,n\to\infty} \phi(k_{s_i}, n) = 0$.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_1203_5770.Dynamics.cex_subseq_exists`
     (`Papers/arxiv_1203_5770/Counterexample.lean`)
   - `Papers.arxiv_1203_5770.Dynamics.erratum_lemma2_6_parts4_5_disproof`
     (`Papers/arxiv_1203_5770/Boundedness.lean`)
4. **Sharp repaired Lean theorems** (`Papers/arxiv_1203_5770/DoubleSums.lean`):
   - `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part4_of_uniform_tail`: assumes uniform tail decay
     $\forall \varepsilon > 0, \exists N, \forall i,\; \mu(k_i, N + 1) w_{k_i + N} < \varepsilon$
     and concludes $M \le \liminf_{i,n\to\infty} \phi(k_i, n)$ and
     $0 < \liminf_{i,n\to\infty} \phi(k_i, n)$.
   - `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part4_of_y_ge_pos`: deduces the same conclusions
     under a uniform positive lower bound $\exists m > 0, \forall n,\; m \le y_n$.
   - `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part5_of_liminf_phi_pos` and
     `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part5_of_y_ge_pos`: conclude
     $0 < \liminf_{i\to\infty} x_{k_i + 1}$ under $0 < \gamma' \le \gamma_n \le g < 1$ together with
     $0 < \liminf_{i,n\to\infty} \phi(k_i, n)$ or $\exists m > 0, \forall n,\; m \le y_n$.

---

### 3. Theorem 2.1 (Boundedness for Variable Coefficients $0 < \gamma' \le \gamma_n \le \gamma < 1$)

1. **Source location**: `main.tex:109` (Section 1, lines 109–117) and `main.tex:279` (Section 2,
   Theorem 2.1, lines 279–289; proof at `main.tex:626`–`721`).
2. **Mathematical explanation**:
   Theorem 2.1 states that every positive solution of System (1.1) with
   $0 < \gamma' \le \gamma_n \le \gamma < 1$ ($\gamma', \gamma \in (0, 1)$) has both components
   bounded above by a positive constant. The first step of the proof relies on Lemma 2.6(5) to
   deduce $\inf_n y_n > 0$. On the explicit solution from Item 2 above ($x_0 = 2^{-50}$, $y_0 = 1$,
   $\gamma_n \in \{1/16, 1/2\}$), each cycle drops $y$ below $2^{-3(s+5)} \to 0$ and amplifies
   both $x$ and $y$ above $2^{3(s+5)-1} \to \infty$, yielding $\inf_n y_n = 0$, $\sup_n x_n = \infty$,
   and $\sup_n y_n = \infty$.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_1203_5770.Dynamics.cex_isSolution`,
     `Papers.arxiv_1203_5770.Dynamics.cexGamma_bounds`,
     `Papers.arxiv_1203_5770.Dynamics.not_bddAbove_cexX`,
     `Papers.arxiv_1203_5770.Dynamics.not_bddAbove_cexY`,
     `Papers.arxiv_1203_5770.Dynamics.liminf_cexY_eq_zero`, and
     `Papers.arxiv_1203_5770.Dynamics.erratum_thm2_1_disproof`
     (`Papers/arxiv_1203_5770/Counterexample.lean`).
4. **Sharp repaired Lean theorems** (`Papers/arxiv_1203_5770/Boundedness.lean`):
   - `Papers.arxiv_1203_5770.Dynamics.bounded_of_y_ge_pos` (together with
     `Papers.arxiv_1203_5770.Dynamics.x_succ_lt_inv_of_y_ge`,
     `Papers.arxiv_1203_5770.Dynamics.bddAbove_x_of_y_ge_pos`,
     `Papers.arxiv_1203_5770.Dynamics.y_succ_lt_inv_add_mul_of_y_ge`,
     `Papers.arxiv_1203_5770.Dynamics.bddAbove_y_of_y_ge_pos`, and
     `Papers.arxiv_1203_5770.Dynamics.limsup_y_le_of_y_ge_pos`): completes the second step of the
     paper's proof (`main.tex:701`–`721`), proving from $\gamma_n \le g < 1$ and $0 < m \le y_n$
     that $x_{n+1} < m^{-1}$ ($n \ge 1$), $y_n \le \max(y_2, (m(1 - g))^{-1})$ ($n \ge 2$), and
     $\limsup_{n\to\infty} y_n \le (m(1 - g))^{-1}$.
   - `Papers.arxiv_1203_5770.Dynamics.exists_pos_le_y_of_bddAbove`,
     `Papers.arxiv_1203_5770.Dynamics.bounded_of_dualW_bddAbove`, and
     `Papers.arxiv_1203_5770.Dynamics.bounded_tfae`: establishes the exact three-way equivalence
     when $\gamma_n \le g < 1$: upper boundedness of `(x, y)` $\iff$ existence of a uniform lower
     bound $m > 0$ with $m \le y_n$ for all $n$ $\iff$ upper boundedness of the conjugate sequence
     `dualW γ x y`.

---

### Minor Typographical Notes (Non-Blocking)

- `main.tex:143` prints `n = 0, 2, \ldots` in the definition of $w_n$ rather than `n = 0, 1, \ldots`
  (Section 1). The Lean definition `Papers.arxiv_1203_5770.Dynamics.dualW` applies for all
  $n \in \mathbb{N}$.
- `main.tex:332` in the proof of Lemma 2.2 writes the strict inequality $\mu(i, k) < \gamma^{k-1}$,
  which becomes $\le$ when $\gamma_j = \gamma$ identically; Lemma 2.2 itself ($\lim = 0$) is
  unaffected.

## Source & Attribution

- **Title**: *On the Boundedness of Solutions of a Rational System with a Variable Coefficient*
- **Author**: Elias Camouzis
- **Copyright**: Copyright © 2012 Elias Camouzis (retained under the Creative Commons Attribution
  3.0 Unported license)
- **Source**: [https://arxiv.org/abs/1203.5770](https://arxiv.org/abs/1203.5770) (`arXiv:1203.5770v1`,
  `main.tex`, submitted 2012-03-26)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
  [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: Per Sections 5 and 6 of CC BY 3.0, the source work and this
  adapted formalization are provided "as-is" without warranties of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md`
  constitute an AI-generated formalization adapted from the source preprint (translating and
  formalizing its definitions, lemmas, and theorems in Lean 4, together with counterexamples and
  sharp repaired statements documented in `## Formalization Notes`). No endorsement by or
  affiliation with the original author or copyright holder is implied.

## Scope

- **Lean namespace root**: `Papers.arxiv_1203_5770` (`Papers.arxiv_1203_5770.Dynamics` and
  `Papers.arxiv_1203_5770.Filter`)
- **Scope**:
  - **Section 1** (`System.lean`, `DoubleSequences.lean`) is formalized completely and
    unconditionally: System (1.1), the conjugate system Eqs. (1.2)–(1.3), Eq. (1.4), and Eq. (1.5),
    the constant-coefficient regimes $\gamma_n = g > 1$ and $\gamma_n = 1$, and the double-sequence
    Theorems 1.1–1.3.
  - **Section 2** (`DoubleSums.lean`, `Counterexample.lean`, `Boundedness.lean`): Lemmas 2.2–2.5
    and Lemma 2.6(1)–(3) are proved unconditionally under the consistent
    $\sum_{k=1}^n \mu(i, k) x_{i+k}$ indexing. Three statements in Section 2 (the Eq. (2.1) and
    Eq. (2.3) index shift, Lemma 2.6(4)–(5), and Theorem 2.1) do not hold as literally written;
    each is accompanied by a compiling Lean counterexample on genuine positive solutions and by its
    sharp amended theorem (see `## Refuted Key Results` and `## Formalization Notes`).

## Module Architecture

```
System.lean (IsSolution, ratOrbit, gammaExt, dualW, g > 1 & g = 1 regimes)
  ├── DoubleSequences.lean (Pringsheim double limits, IsDoubleSubseq, Thms 1.1–1.3)
  │     └── DoubleSums.lean (mu, phi, index-shift disproof, Lemmas 2.2–2.5, Lemma 2.6(1–3) & repaired (4–5))
  │           │
  └── Counterexample.lean (unbounded variable-γ solution, cex_cycle_step, Thm 2.1 disproof, subseq)
        └── Boundedness.lean (Lemma 2.6(4–5) disproof, repaired Thm 2.1 bounds, bounded_tfae)
```

| Module | Lines | Mathematical Scope |
|:--- | ---: |:--- |
| [`System.lean`](Papers/arxiv_1203_5770/System.lean) | 676 | System (1.1), orbit uniqueness, conjugate system Eqs. (1.2)–(1.5), divergence for $\gamma_n = g > 1$, Lyapunov invariant and convergence for $\gamma_n = 1$ |
| [`DoubleSequences.lean`](Papers/arxiv_1203_5770/DoubleSequences.lean) | 588 | Pringsheim double limits, `IsDoubleSubseq`, Theorems 1.1–1.3 (subsequences, monotone/antitone double limits, uniform row convergence), non-vacuity witnesses |
| [`DoubleSums.lean`](Papers/arxiv_1203_5770/DoubleSums.lean) | 974 | Weights `mu` and finite sums `phi`, Eq. (2.1)/(2.3) index-shift disproof, Lemmas 2.2–2.5, Lemma 2.6(1–3), amended Lemma 2.6(4–5), period-2 witness |
| [`Counterexample.lean`](Papers/arxiv_1203_5770/Counterexample.lean) | 999 | Explicit unbounded solution for $\gamma_n \in \{1/16, 1/2\}$, quantitative cycle amplification `cex_cycle_step`, `erratum_thm2_1_disproof`, convergent subsequence `cex_subseq_exists` |
| [`Boundedness.lean`](Papers/arxiv_1203_5770/Boundedness.lean) | 641 | Disproof `erratum_lemma2_6_parts4_5_disproof`, amended Theorem 2.1 bounds (`bounded_of_y_ge_pos`), three-way equivalence `bounded_tfae`, period-2 witness |

## Source Correspondence Table

| Source Item (`main.tex`) | Lean Module | Key Declarations | Status |
|:--- |:--- |:--- |:--- |
| Sec. 1, System (1.1) (lines 76–82) | `System.lean` | `Papers.arxiv_1203_5770.Dynamics.IsSolution`, `Papers.arxiv_1203_5770.Dynamics.ratOrbit`, `Papers.arxiv_1203_5770.Dynamics.isSolution_ratOrbit`, `Papers.arxiv_1203_5770.Dynamics.IsSolution.eq_ratOrbit` | Faithful |
| Sec. 1, $\gamma_n = g > 1$ (lines 84–86) | `System.lean` | `Papers.arxiv_1203_5770.Dynamics.tendsto_y_atTop_of_const_gt_one`, `Papers.arxiv_1203_5770.Dynamics.tendsto_x_zero_of_const_gt_one`, `Papers.arxiv_1203_5770.Dynamics.not_bddAbove_y_of_const_gt_one` | Faithful |
| Sec. 1, $\gamma_n = 1$ (lines 86–95) | `System.lean` | `Papers.arxiv_1203_5770.Dynamics.lyapunovInvariant`, `Papers.arxiv_1203_5770.Dynamics.lyapunovInvariant_eq_of_const_one`, `Papers.arxiv_1203_5770.Dynamics.y_strictMono_of_const_one`, `Papers.arxiv_1203_5770.Dynamics.tendsto_x_zero_of_const_one`, `Papers.arxiv_1203_5770.Dynamics.tendsto_y_of_const_one`, `Papers.arxiv_1203_5770.Dynamics.bddAbove_of_const_one` | Faithful |
| Sec. 1, Conjugate system Eqs. (1.2)–(1.5) (lines 122–153) | `System.lean` | `Papers.arxiv_1203_5770.Dynamics.gammaExt`, `Papers.arxiv_1203_5770.Dynamics.dualW`, `Papers.arxiv_1203_5770.Dynamics.IsSolution.dualW_succ_eq_inv`, `Papers.arxiv_1203_5770.Dynamics.IsSolution.x_succ_eq_dualW`, `Papers.arxiv_1203_5770.Dynamics.IsSolution.dualW_succ_eq`, `Papers.arxiv_1203_5770.Dynamics.IsSolution.dualW_const_eq` | Faithful |
| Sec. 1, Double limits & subsequences (lines 156–188) | `DoubleSequences.lean` | `Papers.arxiv_1203_5770.Filter.tendsto_prod_atTop_iff`, `Papers.arxiv_1203_5770.Filter.IsDoubleSubseq`, `Papers.arxiv_1203_5770.Filter.IsDoubleSubseq.tendsto_prod` | Faithful |
| Sec. 1, Theorem 1.1 (lines 193–225) | `DoubleSequences.lean` | `Papers.arxiv_1203_5770.Filter.doubleSeq_subseq_inner_tendsto`, `Papers.arxiv_1203_5770.Filter.doubleSeq_subseq_iterated_tendsto` | Generalizes |
| Sec. 1, Theorem 1.2 (lines 229–249) | `DoubleSequences.lean` | `Papers.arxiv_1203_5770.Filter.doubleSeq_subseq_strictAnti_limits_eq`, `Papers.arxiv_1203_5770.Filter.doubleSeq_subseq_strictMono_limits_eq`, `Papers.arxiv_1203_5770.Filter.doubleSeq_subseq_strictMono_exists_limit` | Generalizes |
| Sec. 1, Theorem 1.3 (lines 252–267) | `DoubleSequences.lean` | `Papers.arxiv_1203_5770.Filter.tendstoUniformlyOn_Ici_iff`, `Papers.arxiv_1203_5770.Filter.doubleSeq_tendsto_prod_of_tendstoUniformly`, `Papers.arxiv_1203_5770.Filter.doubleSeq_tendsto_prod_of_uniform_eps` | Faithful |
| Sec. 2, Theorem 2.1 (lines 279–289, 701–721) | `Counterexample.lean`, `Boundedness.lean` | `Papers.arxiv_1203_5770.Dynamics.erratum_thm2_1_disproof`, `Papers.arxiv_1203_5770.Dynamics.bounded_of_y_ge_pos`, `Papers.arxiv_1203_5770.Dynamics.exists_pos_le_y_of_bddAbove`, `Papers.arxiv_1203_5770.Dynamics.bounded_tfae` | Disproved & repaired (`## Formalization Notes` §3) |
| Sec. 2, $\mu$, $\phi$, Eq. (2.1) (lines 293–315) | `DoubleSums.lean` | `Papers.arxiv_1203_5770.Dynamics.mu`, `Papers.arxiv_1203_5770.Dynamics.phi`, `Papers.arxiv_1203_5770.Dynamics.literalPhiShifted`, `Papers.arxiv_1203_5770.Dynamics.erratum_phidef_shift_disproof` | Index shift repaired (`## Formalization Notes` §1) |
| Sec. 2, Lemma 2.2 (lines 317–335) | `DoubleSums.lean` | `Papers.arxiv_1203_5770.Dynamics.mu_tendsto_zero_uniform_eps`, `Papers.arxiv_1203_5770.Dynamics.mu_tendsto_prod_zero`, `Papers.arxiv_1203_5770.Dynamics.mu_iterated_tendsto_zero` | Generalizes |
| Sec. 2, Lemma 2.3 (lines 337–388) | `DoubleSums.lean` | `Papers.arxiv_1203_5770.Dynamics.y_div_mu_strictMono`, `Papers.arxiv_1203_5770.Dynamics.tendsto_y_div_mu_atTop` | Generalizes |
| Sec. 2, Lemma 2.4 / Eq. (2.2) (lines 390–424) | `DoubleSums.lean` | `Papers.arxiv_1203_5770.Dynamics.dualW_eq_phi_add_mu_mul_dualW`, `Papers.arxiv_1203_5770.Dynamics.phi_lt_dualW` | Faithful |
| Sec. 2, Lemma 2.5 / Eq. (2.3) (lines 426–441) | `DoubleSums.lean` | `Papers.arxiv_1203_5770.Dynamics.tendsto_phi_eq_dualW`, `Papers.arxiv_1203_5770.Dynamics.hasSum_mu_mul_x_eq_dualW` | Index shift repaired (`## Formalization Notes` §1) |
| Sec. 2, Lemma 2.6 (lines 445–624) | `DoubleSums.lean`, `Boundedness.lean` | `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part1`–`3`, `Papers.arxiv_1203_5770.Dynamics.erratum_lemma2_6_parts4_5_disproof`, `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part4_of_uniform_tail`, `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part4_of_y_ge_pos`, `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part5_of_liminf_phi_pos`, `Papers.arxiv_1203_5770.Dynamics.lemma2_6_part5_of_y_ge_pos` | Parts 1–3 generalize; Parts 4–5 disproved & repaired (`## Formalization Notes` §2) |

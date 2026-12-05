# A note on the modified $q$-Dedekind sums (`arXiv:1212.5837v1`)

Lean 4 formalization of Serkan Araci, Erdoğan Şen, and Mehmet Acikgoz, *"A note on the modified $q$-Dedekind sums"* (`arXiv:1212.5837v1`; published in *Notes on Number Theory and Discrete Math.*, Vol. 19, 2013, No. 4, 6 pages).

## Overview

For an odd prime $p$, a complete ultrametric field $K$ extending $\mathbb{Q}_p$, a parameter $q \in K$ with $\lVert q - 1 \rVert < 1$, and a weight $\alpha \in \mathbb{Z}_p$, the paper studies weighted $q$-Genocchi polynomials and numbers via the fermionic $p$-adic invariant $q$-integral on $\mathbb{Z}_p$, constructs a continuous $p$-adic interpolation function $\widetilde{E}_q^{(\alpha)}(s, a, N : q^N)$ of shifted $q$-bracket moments, and introduces $p$-adic $q$-Dedekind-type Daehee–Chang (DC) sums $\widetilde{S}_{p,q}^{(\alpha)}(s : h, k : q^k)$ satisfying a congruence/splitting identity relating level $k$ at parameter $q$ to level $k$ at parameter $q^p$.

All definitions and proofs are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using the canonical fermionic $p$-adic $q$-integral (`PadicInt.fermionicQIntegral`), Teichmüller character (`ZMod.teichmullerChar`), and $q$-integer (`QAnalogue.qInt`) APIs.

## Module Map

- [`Papers/arxiv_1212_5837.lean`](Papers/arxiv_1212_5837/) — root entry point re-exporting all modules in `namespace Papers.arxiv_1212_5837`.
- [`Papers/arxiv_1212_5837/QGenocchi.lean`](Papers/arxiv_1212_5837/QGenocchi.lean) — fermionic $q$-integral odd-step distribution laws, weighted $q$-Genocchi polynomials $\widetilde{G}_{n,q}^{(\alpha)}(x)$ and numbers $\widetilde{G}_{n,q}^{(\alpha)}$ (Equation (1)), explicit binomial sum formulas (Equations (2), (3), and sharp Equation (4)), Raabe-type odd multiplication theorem (sharp Equation (5)), and shifted $q$-bracket integral identities (sharp Equations (7) and (8)).
- [`Papers/arxiv_1212_5837/ExtendedDedekindSums.lean`](Papers/arxiv_1212_5837/ExtendedDedekindSums.lean) — Teichmüller-weighted $q$-brackets $\langle x : q \rangle$, continuous $p$-adic interpolation functions (`padicModifiedEulerInterpCorr` and the $p$-depleted `padicModifiedEulerInterpStep`), interpolation at $s = m \in \mathbb{N}$ with $(p - 1) \mid (m + 1)$, the $p$-step distribution identity, higher-order $q$-Dedekind-type DC sums $\widetilde{S}_{m,q}^{(\alpha)}(h, k : q^k)$ (Equation (6)), $p$-adic $q$-Dedekind-type DC sums $\widetilde{S}_{p,q}^{(\alpha)}(s : h, k : q^k)$ (Definition 2.1), the sharp congruence splitting theorem (Theorem 2.2), and a non-vanishing evaluation witness in $\mathbb{Q}_3$.
- [`Papers/arxiv_1212_5837/ErrataCounterexamples.lean`](Papers/arxiv_1212_5837/ErrataCounterexamples.lean) — compiling counterexamples in $\mathbb{Q}_3$ and $\mathbb{Q}_5$ refuting the literal misprints in Equations (4), (5), (7), (8), the unshifted interpolation series, and Theorem 2.2 of `arXiv:1212.5837v1` (documented in `## Formalization Notes`).

## Key Formalized Results

| Paper Reference (`arXiv:1212.5837v1`) | Lean Declaration (`Papers.arxiv_1212_5837`) | Description |
| --- | --- | --- |
| Equation (1) (`main.tex:167`) | `weightedQGenocchiPoly`, `weightedQGenocchiNum`, `weightedQGenocchiPoly_eq_div` | Fermionic $q$-integral definition of $\widetilde{G}_{n,q}^{(\alpha)}(x)$ and $\widetilde{G}_{n,q}^{(\alpha)}$ |
| Equation (2) (`main.tex:198`) | `weightedQGenocchiNum_succ_eq` | Alternating binomial formula for $\widetilde{G}_{n+1,q}^{(\alpha)}$ |
| Equation (3) (`main.tex:201`) | `weightedQGenocchiPoly_succ_eq` | Alternating binomial formula for $\widetilde{G}_{n+1,q}^{(\alpha)}(x)$ |
| Equation (4) (`main.tex:205`) | `weightedQGenocchiPoly_eq_sum` | Binomial expansion of $\widetilde{G}_{n,q}^{(\alpha)}(x)$ (with amended exponent $q^{\alpha(l-1)x}$) |
| Equation (5) (`main.tex:213`) | `weightedQGenocchiPoly_mul_odd` | Odd multiplication formula for $\widetilde{G}_{n,q}^{(\alpha)}(dx)$ (with repaired inner base $q^d$) |
| Section 2 (`main.tex:287`) | `teichmullerWeight`, `padicTeichmullerBracket` | Teichmüller character $w(x)$ and bracket $\langle x : q \rangle = w^{-1}(x)\frac{1-q^x}{1-q}$ |
| Section 2 (`main.tex:294–320`) | `padicModifiedEulerInterpCorr`, `padicModifiedEulerInterpCorr_natCast_eq_shiftedBracketIntegral`, `padicModifiedEulerInterpCorr_natCast_eq_genocchi` | Continuous $p$-adic interpolation of shifted $q$-bracket integrals and $\widetilde{G}_{m+1,q^N}^{(\alpha)}(a/N)/(m+1)$ |
| Equation (6) (`main.tex:364`) | `higherOrderQDedekindSum`, `higherOrderQDedekindSum_eq_sum_interp` | Relation between $\widetilde{S}_{m,q}^{(\alpha)}(h,k:q^k)$ and $\widetilde{E}_q^{(\alpha)}(m, (hM)_k : q^k)$ |
| Equation (7) (`main.tex:383`) | `fermionicQIntegral_padicQBracket_pow_distribution_odd` | Odd-$m$ distribution identity for $\int_{\mathbb{Z}_p} ([x + \xi]_{q^\alpha})^k \, d\mu_q(\xi)$ (with weight $(-q)^i$) |
| Equation (8) (`main.tex:402`) | `fermionicQIntegral_padicQBracket_pow_prime_step` | Prime-step distribution identity (with weight $(-q^N)^i$) |
| Section 2 (`main.tex:422–445`) | `padicModifiedEulerInterpStep`, `padicModifiedEulerInterpCorr_prime_step`, `padicModifiedEulerInterpStep_natCast_eq` | $p$-step distribution and $p$-depleted Euler–Genocchi interpolation evaluation |
| Definition 2.1 (`main.tex:472`) | `padicQDedekindSum` | $p$-adic $q$-Dedekind-type DC sum $\widetilde{S}_{p,q}^{(\alpha)}(s : h, k : q^k)$ |
| Theorem 2.2 (`main.tex:486`) | `padicQDedekindSum_eval_congr`, `padicQDedekindSum_eval_congr_of_forall_not_dvd` | Congruence splitting identity relating $\widetilde{S}_{p,q}^{(\alpha)}(m : h, k : q^k)$ to $\widetilde{S}_{m,q}^{(\alpha)}(h,k:q^k)$ and $\widetilde{S}_{m,q^p}^{(\alpha)}(h',k:q^{pk})$ |

## Formalization Notes

Source file: `main.tex` (`arXiv:1212.5837v1`: Serkan Araci, Erdoğan Şen, Mehmet Acikgoz, *"A note on the modified $q$-Dedekind sums"*).

Items 1–6 below document compiled formulas in `arXiv:1212.5837v1` that do not hold as stated under the paper's standing assumptions ($p$ an odd prime, $q \in \mathbb{C}_p$ with $\lvert 1 - q \rvert_p < 1$, $\alpha \in \mathbb{Z}_p$). Each of these six items has both a compiling genuine-carrier counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_1212_5837/ErrataCounterexamples.lean) and a proof of the sharp corrected statement in [`QGenocchi.lean`](Papers/arxiv_1212_5837/QGenocchi.lean) or [`ExtendedDedekindSums.lean`](Papers/arxiv_1212_5837/ExtendedDedekindSums.lean). Item 7 documents the accompanying well-definedness adjustments made in formalizing Definition 2.1.

### 1. Exponent in Equation (4) (`main.tex`, lines 205–208)

- **Compiled statement**:
  $$\widetilde{G}_{n,q}^{(\alpha)}(x) = \sum_{l=0}^{n} \binom{n}{l} q^{\alpha l x} \widetilde{G}_{l,q}^{(\alpha)} \left(\frac{1 - q^{\alpha x}}{1 - q^\alpha}\right)^{n-l}.$$
- **Note**: Expanding $(1 - q^{\alpha(x + \xi)})^{n-1} = \bigl((1 - q^{\alpha x}) + q^{\alpha x}(1 - q^{\alpha\xi})\bigr)^{n-1}$ for $l \ge 1$ yields $(q^{\alpha x})^{l-1} = q^{\alpha(l-1)x}$ (with $\widetilde{G}_{0,q}^{(\alpha)} = 0$), not $q^{\alpha l x}$.
- **Counterexample (`erratum_eq4_counterexample`)**: In $\mathbb{Q}_3$ with $p = 3$, $q = 4$, $\alpha = 1$, $n = 2$, $x = 1$, the LHS equals $2/17$ while the literal RHS equals $8/17$.
- **Adjusted formulation (`weightedQGenocchiPoly_eq_sum`)**: Replacing $q^{\alpha l x}$ by $q^{\alpha(l-1)x}$ (for $l \ge 1$, with $l = 0$ vanishing since $\widetilde{G}_{0,q}^{(\alpha)} = 0$) makes the identity hold unconditionally.

### 2. Inner Base Parameter in Equation (5) (`main.tex`, lines 213–217)

- **Compiled statement**: For odd $d \in \mathbb{N}$,
  $$\widetilde{G}_{n,q}^{(\alpha)}(dx) = \left(\frac{1+q}{1+q^d}\right)\left(\frac{1-q^{\alpha d}}{1-q^\alpha}\right)^{n-1} \sum_{a=0}^{d-1} q^a (-1)^a \widetilde{G}_{n,q}^{(\alpha)}\left(x + \frac{a}{d}\right).$$
- **Note**: Rescaling the fermionic $q$-integral on $\mathbb{Z}_p$ into $d$ residue classes modulo $d$ (with $d$ odd and $p \nmid d$ so $a/d \in \mathbb{Z}_p$) changes the measure parameter inside the summand from $q$ to $q^d$, yielding $\widetilde{G}_{n,q^d}^{(\alpha)}(x + a/d)$ rather than $\widetilde{G}_{n,q}^{(\alpha)}(x + a/d)$.
- **Counterexample (`erratum_eq5_counterexample`)**: In $\mathbb{Q}_5$ with $p = 5$, $q = 6$, $\alpha = 1$, $n = 2$, $d = 3$, $x = 0$, the LHS equals $-12/37$, whereas the literal RHS satisfies an incompatible quadratic relation over $\mathbb{Q}_5(\sqrt[3]{6})$.
- **Adjusted formulation (`weightedQGenocchiPoly_mul_odd`)**: Replacing $\widetilde{G}_{n,q}^{(\alpha)}(x + a/d)$ by $\widetilde{G}_{n,q^d}^{(\alpha)}(x + a/d)$ (under $p \nmid d$ and $d$ odd) makes the identity hold unconditionally.

### 3. Unshifted Index in the $p$-adic Interpolation Series (`main.tex`, lines 294–321)

- **Compiled statement**:
  $$\widetilde{E}_q^{(\alpha)}(s, a, N : q^N) = w^{-1}(a)\langle x : q^\alpha \rangle^s \sum_{j=0}^\infty \binom{s}{j} q^{\alpha a j}\left(\frac{1 - q^{\alpha N}}{1 - q^{\alpha a}}\right)^j \widetilde{G}_{j,q^N}^{(\alpha)},$$
  followed on lines 303–320 by the claim that at $s = m$ with $m + 1 \equiv 0 \pmod{p - 1}$ this equals $\bigl(\frac{1-q^{\alpha N}}{1-q^\alpha}\bigr)^m \int_{\mathbb{Z}_p} \bigl(\frac{1-q^{\alpha N(\xi + a/N)}}{1-q^{\alpha N}}\bigr)^m d\mu_{q^N}(\xi) = \bigl(\frac{1-q^{\alpha N}}{1-q^\alpha}\bigr)^m \frac{\widetilde{G}_{m+1,q^N}^{(\alpha)}(a/N)}{m+1}$.
- **Note**: By Equation (1), the $j$-th moment of $(1 - q^{\alpha N \xi})/(1 - q^\alpha)$ with respect to $\mu_{q^N}$ is $\frac{1}{j+1}\bigl(\frac{1-q^{\alpha N}}{1-q^\alpha}\bigr)^j \widetilde{G}_{j+1,q^N}^{(\alpha)}$, not $\widetilde{G}_{j,q^N}^{(\alpha)}$ (and the bracket base in the prefactor is $a$, matching $w^{-1}(a)$, rather than an unbound symbol $x$).
- **Counterexample (`erratum_interp_unshifted_counterexample`)**: In $\mathbb{Q}_3$ with $p = 3$, $q = 4$, $\alpha = 1$, $a = 1$, $N = 3$, $m = 1$ (where $(3 - 1) \mid (1 + 1)$), the literal unshifted series evaluates to $84$, whereas the target integral equals $1279/4097$.
- **Adjusted formulation (`padicModifiedEulerInterpCorr_natCast_eq_shiftedBracketIntegral`, `padicModifiedEulerInterpCorr_natCast_eq_genocchi`)**: Replacing $\widetilde{G}_{j,q^N}^{(\alpha)}$ by $\widetilde{G}_{j+1,q^N}^{(\alpha)} / (j + 1)$ (and $\langle x : q^\alpha \rangle^s$ by $\langle a : q^\alpha \rangle^s$) recovers both the shifted $q$-bracket integral and the divided $q$-Genocchi polynomial value at all $m \in \mathbb{N}$ with $(p - 1) \mid (m + 1)$.

### 4. Missing $q$-Factor and Oddness Condition in Equation (7) (`main.tex`, lines 382–398)

- **Compiled statement**:
  $$\int_{\mathbb{Z}_p} \left(\frac{1 - q^{\alpha(x+\xi)}}{1 - q^\alpha}\right)^k d\mu_q(\xi) = \left(\frac{1 - q^{\alpha m}}{1 - q^\alpha}\right)^k \frac{1 + q}{1 + q^m} \sum_{i=0}^{m-1} (-1)^i \int_{\mathbb{Z}_p} \left(\frac{1 - q^{\alpha m(\xi + \frac{x+i}{m})}}{1 - q^{\alpha m}}\right)^k d\mu_{q^m}(\xi).$$
- **Note**: The fermionic $q$-Haar measure satisfies $\mu_q(i + m\mathbb{Z}_p) = (-q)^i \frac{1 + q}{1 + q^m} \mu_{q^m}(\mathbb{Z}_p)$ for odd $m$, carrying $(-q)^i$ rather than $(-1)^i$; furthermore, the fermionic alternating distribution relation holds only when $m$ is odd.
- **Counterexample (`erratum_eq7_counterexample`)**: In $\mathbb{Q}_3$ with $p = 3$, $q = 4$, $\alpha = 1$, $m = 3$, $k = 1$, $x = 0$, the LHS equals $-4/17$ while the literal RHS with $(-1)^i$ equals $-446431/1431655767$.
- **Adjusted formulation (`fermionicQIntegral_padicQBracket_pow_distribution_odd`)**: Assuming `Odd m` and replacing $(-1)^i$ by $(-q)^i$ yields an exact identity.

### 5. Missing $q^{Ni}$-Factor in Equation (8) (`main.tex`, lines 401–426)

- **Compiled statement**:
  $$\left(\frac{1 - q^{\alpha N}}{1 - q^\alpha}\right)^m \int_{\mathbb{Z}_p} \left(\frac{1 - q^{\alpha N(\xi + \frac{a}{N})}}{1 - q^\alpha}\right)^m d\mu_{q^N}(\xi) = \frac{1 + q^N}{1 + q^{Np}} \sum_{i=0}^{p-1} (-1)^i \left(\frac{1 - q^{\alpha Np}}{1 - q^\alpha}\right)^m \int_{\mathbb{Z}_p} \left(\frac{1 - q^{\alpha pN(\xi + \frac{a+iN}{pN})}}{1 - q^{\alpha pN}}\right)^m d\mu_{q^{pN}}(\xi).$$
- **Note**: Applying Equation (7) with base $q^N$ and odd prime step $m = p$ introduces $(-q^N)^i$, not $(-1)^i$; the same factor $(-q^N)^i$ is required in the $p$-step distribution display for $\widetilde{E}_q^{(\alpha)}$ on lines 422–425 (which also prints modulus $p^N$ in place of $Np$).
- **Counterexample (`erratum_eq8_counterexample`)**: In $\mathbb{Q}_3$ with $p = 3$, $q = 4$, $\alpha = 1$, $m = 1$, $a = 1$, $N = 3$, the LHS equals $1279/4097$ while the literal RHS with $(-1)^i$ differs.
- **Adjusted formulation (`fermionicQIntegral_padicQBracket_pow_prime_step`, `padicModifiedEulerInterpCorr_prime_step`)**: Replacing $(-1)^i$ by $(-q^N)^i$ (and using modulus $Np$) makes both Equation (8) and the $p$-step distribution relation for $\widetilde{E}_q^{(\alpha)}$ hold unconditionally.

### 6. Omitted Multiplier $\frac{1+q^k}{1+q^{pk}}(-q^k)^{i_0(M)}$ in Theorem 2.2 (`main.tex`, lines 481–493)

- **Compiled statement**: For $m + 1 \equiv 0 \pmod{p - 1}$ and $h' = (p^{-1}h)_k$ with $0 \le h' < k$ and $p h' \equiv h \pmod k$,
  $$\widetilde{S}_{p,q}^{(\alpha)}(s : h, k : q^k) = \left(\frac{1 - q^{\alpha k}}{1 - q^\alpha}\right)^{m+1} \widetilde{S}_{m,q}^{(\alpha)}(h, k : q^k) - \left(\frac{1 - q^{\alpha k}}{1 - q^\alpha}\right)^{m+1} \left(\frac{1 - q^{\alpha kp}}{1 - q^{\alpha k}}\right) \widetilde{S}_{m,q}^{(\alpha)}(h', k : q^{pk}).$$
- **Note**: Passing from the $p$-depleted interpolation function $\widetilde{E}_{p,q}^{(\alpha)}(m, (hM)_k, k : q^k)$ to the full level-$(k, q^{pk})$ integral subtracts the single index $i_0(M) = \bigl(p((h'M) \bmod k) - ((hM) \bmod k)\bigr) / k \in \{0, \dots, p-1\}$ where $p \mid ((hM) \bmod k + i_0(M) k)$, which carries the fermionic measure weight $\frac{1+q^k}{1+q^{pk}}(-q^k)^{i_0(M)}$ (whereas lines 430–458 omit this factor when subtracting the $i = i_0(M)$ term). In addition, the identity holds at $s = m \in \mathbb{N}$ with $(p - 1) \mid (m + 1)$ (the paper writes $s$ on the LHS and $m$ on the RHS).
- **Counterexample (`erratum_theorem22_counterexample`)**: In $\mathbb{Q}_3$ with $p = 3$, $q = 4$, $\alpha = 1$, $m = 1$, $h = 1$, $h' = 1$, $k = 2$ (where $3 \cdot 1 \equiv 1 \pmod 2$ and $i_0(1) = (3 \cdot 1 - 1)/2 = 1$), `padicQDedekindSum` at $s = 1$ differs from the literal RHS of Theorem 2.2.
- **Adjusted formulation (`padicQDedekindSum_eval_congr`)**: Including $\frac{1+q^k}{1+q^{pk}}(-q^k)^{i_0(M)}$ inside each summand of the second term (and evaluating at $s = m \in \mathbb{N}$ with $(p - 1) \mid (m + 1)$) yields the exact congruence splitting identity.

### 7. Well-Definedness Adjustments in Definition 2.1 (`main.tex`, lines 463–477)

- **Compiled statement**: For positive integers $h, k$ with $(h, k) = 1$, $p \nmid k$, and $s \in \mathbb{Z}_p$,
  $$\widetilde{S}_{p,q}^{(\alpha)}(s : h, k : q^k) = \sum_{M=1}^{k-1} (-1)^{M-1} \left(\frac{1 - q^{\alpha M}}{1 - q^\alpha}\right) \widetilde{E}_q^{(\alpha)}(m, hM, k : q^k).$$
- **Notes and adjusted formulation (`padicQDedekindSum`)**:
  1. **Variable binding ($m \to s$)**: The left-hand side binds $s \in \mathbb{Z}_p$, whereas the right-hand side writes an unbound $m$; `padicQDedekindSum` evaluates at the bound parameter $s$.
  2. **Coprimality filter ($p \nmid (hM)_k$)**: The Teichmüller character lift $w^{-1}((hM)_k)$ requires $p \nmid (hM)_k$ (indicated informally on line 458 as $p \nmid hm$ for each $M$); `padicQDedekindSum` filters summands by `¬ p ∣ ((h * M) % k)`.
  3. **$p$-depleted step function for $p \nmid k$**: Because Definition 2.1 assumes $p \nmid k$, the direct Mahler series `padicModifiedEulerInterpCorr` (which requires $p \mid N$ for ultrametric convergence on $\mathbb{Z}_p$) cannot be invoked at modulus $N = k$. Accordingly, `padicQDedekindSum` uses the one-step $p$-depleted interpolation function `padicModifiedEulerInterpStep` (stepping from modulus $k$ to $kp$ and omitting the unique residue $0 \le i < p$ with $p \mid ((hM) \bmod k + ik)$), matching the $p$-depletion step on lines 422–458 of `main.tex`. The direct-series variant `padicQDedekindSumRaw` is also provided for reference.

## Source & Attribution

- **Title**: A note on the modified $q$-Dedekind sums
- **Authors / Creators**: Serkan Araci, Erdoğan Şen, Mehmet Acikgoz
- **Copyright**: Copyright © 2012 Serkan Araci, Erdoğan Şen, Mehmet Acikgoz
- **Primary Source**: `arXiv:1212.5837v1` (<https://arxiv.org/abs/1212.5837>), published in *Notes on Number Theory and Discrete Math.*, Vol. 19, 2013, No. 4, 6 pages
- **License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`, <https://creativecommons.org/licenses/by/3.0/>; legal code: <https://creativecommons.org/licenses/by/3.0/legalcode>)
- **Warranty Disclaimer**: Provided without warranties (see CC BY 3.0 Section 5, <https://creativecommons.org/licenses/by/3.0/legalcode>).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adaptation translated and formalized from the `arXiv:1212.5837v1` LaTeX source.
- **Non-Endorsement**: No endorsement by the original authors is implied.

# A Note on a Generalized Circular Summation Formula of Theta Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1202.1869v1` (*A note on a generalized circular summation formula of
theta functions* by Jun-Ming Zhu).

## Formalization Notes

The notes below record one numerical-factor discrepancy identified while formalizing **Jun-Ming
Zhu**, *"A note on a generalized circular summation formula of theta functions"* (`arXiv:1202.1869v1`,
submitted 2012-02-08, `main.tex`). The entry cites the exact compiled-source location in
`arXiv:1202.1869v1`, explains the mathematical discrepancy, points to compiling Lean
counterexamples satisfying all standing assumptions of the paper, and describes the sharp repaired
statements proved in Lean.

---

### 1. Omitted Factor of $3$ Between $G_{1,3}(y_1, y_2, -y_1 - y_2 \mid \tau)$ and $a(y_1, y_2 \mid \tau)$ in Section 3

- **Source location (`arXiv:1202.1869v1`)**:
  - Section 3, unnumbered display following Definition 3.2 (`main.tex`, lines 356–359);
  - Section 3, Proposition 3.3, both displayed identities (`main.tex`, lines 370–392).
- **Note**:
  1. In Section 1, Eq. (1.2) (`main.tex`, lines 125–128), Chan and Liu's
     generalized circular theta sum $G_{m,n}(y_1, \dots, y_n \mid \tau)$ is defined with an
     explicit leading factor $mn$:
     \[
       G_{m,n}(y_1, \dots, y_n \mid \tau)
       = mn \sum_{\substack{r_1, \dots, r_n = -\infty \\ r_1 + \cdots + r_n = 0}}^{\infty}
         q^{\frac{1}{2}(r_1^2 + \cdots + r_n^2)} e^{2i(r_1 y_1 + \cdots + r_n y_n)}.
     \]
     In Section 3, Definition 3.2 (`main.tex`, lines 326–340), the generalized cubic theta function
     $a(x, y \mid \tau)$ is defined without that leading factor:
     \[
       a(x, y \mid \tau):= \sum_{m, n = -\infty}^{\infty}
         q^{m^2 + n^2 + mn} e^{2im(2x + y) + 2in(x + 2y)}.
     \]
     Setting $(m, n) = (1, 3)$ and $y_3 = -y_1 - y_2$ in Eq. (1.2) yields $mn = 3$, so the exact
     relation is
     \[
       G_{1,3}(y_1, y_2, -y_1 - y_2 \mid \tau) = 3\,a(y_1, y_2 \mid \tau),
     \]
     whereas the unnumbered display in `main.tex`, lines 356–359 omits the factor $3$ and writes
     $G_{1,3}(y_1, y_2, -y_1 - y_2 \mid \tau) = a(y_1, y_2 \mid \tau)$.
  2. When substituting this identification into Eq. (3.2) (`main.tex`, lines 314–325), which is
     exact as written, both identities in Proposition 3.3 (`main.tex`, lines 370–392) inherit an
     extra factor of $3$ on the right-hand side, displaying $-\sqrt{3}\,i\,\tau$ instead of
     $-\frac{\sqrt{3}}{3}\,i\,\tau = -\frac{i\tau}{\sqrt{3}}$.
- **Lean counterexamples**:
  In `Papers/arxiv_1202_1869/CubicTheta.lean`, at the upper-half-plane point $\tau = i$ ($\mathrm{Im}\,\tau = 1 > 0$) and $x = y = 0$:
  - `Papers.arxiv_1202_1869.cubicA_zero_I_re_pos` and
    `Papers.arxiv_1202_1869.cubicC_zero_I_re_pos` prove $a(0, 0 \mid i) > 0$ and
    $c(0, 0 \mid i) > 0$ (hence both are nonzero);
  - `Papers.arxiv_1202_1869.chanLiuG_one_three_zero_ne_cubicA` proves
    $G_{1,3}(0, 0, 0 \mid i) \neq a(0, 0 \mid i)$;
  - `Papers.arxiv_1202_1869.cubicA_neg_inv_zero_ne_unadjusted` proves that the unadjusted
    first identity of Proposition 3.3 fails at $(\tau, x, y) = (i, 0, 0)$;
  - `Papers.arxiv_1202_1869.cubicC_neg_inv_zero_ne_unadjusted` proves that the unadjusted
    second identity of Proposition 3.3 fails at $(\tau, x, y) = (i, 0, 0)$.
- **Formalized statement**:
  - `Papers.arxiv_1202_1869.chanLiuG_one_three_eq_three_mul_cubicA` establishes the exact
    identity $G_{1,3}(y_1, y_2, -y_1 - y_2 \mid \tau) = 3\,a(y_1, y_2 \mid \tau)$.
  - `Papers.arxiv_1202_1869.cubicA_neg_inv_eq` establishes the sharp repaired first identity of
    Proposition 3.3:
    \[
      a\!\left(\frac{x}{\tau}, \frac{y}{\tau} \Big| -\frac{1}{\tau}\right)
      = -\frac{\sqrt{3}}{3}\,i\,\tau\,
        \exp\!\left(\frac{2i(x^2 + y^2 + xy)}{\pi\tau}\right)
        \bigl[a(x, y \mid \tau) + e^{2i(x+y)} c(x, y \mid \tau)
          + e^{-2i(x+y)} c(-x, -y \mid \tau)\bigr].
    \]
  - `Papers.arxiv_1202_1869.cubicC_neg_inv_eq` establishes the sharp repaired second identity
    of Proposition 3.3:
    \[
      c\!\left(\frac{x}{\tau}, \frac{y}{\tau} \Big| -\frac{1}{\tau}\right)
      = -\frac{\sqrt{3}}{3}\,i\,\tau\,
        \exp\!\left(\frac{2i(x^2 + y^2 + xy)}{\pi\tau} - \frac{2i(x+y)}{\tau}\right)
        \bigl[a(x, y \mid \tau) + \omega e^{2i(x+y)} c(x, y \mid \tau)
          + \omega^2 e^{-2i(x+y)} c(-x, -y \mid \tau)\bigr].
    \]

## Source & Attribution

- **Title**: *A note on a generalized circular summation formula of theta functions*
- **Author(s)**: Jun-Ming Zhu
- **Copyright**: Copyright © 2012 Jun-Ming Zhu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1202.1869 (`arXiv:1202.1869v1`, submitted 2012-02-08); arXiv
  math.CO (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0)
  (https://creativecommons.org/licenses/by/3.0/, legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY
  3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, theorem, proposition, corollary, unnumbered identity, and refutation
in the compiled manuscript (`main.tex`, Sections 1–3 of `arXiv:1202.1869v1`) is formalized in **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero
external megatheorem axioms, and zero unproven conjecture hypotheses:

- **Classical Jacobi theta functions & 2-dissection (Section 1)**:
  Full definitions of $\theta_1, \theta_2, \theta_3, \theta_4$ with $q = e^{2\pi i \tau}$
  ($\mathrm{Im}\,\tau > 0$), direct bridge between $\theta_3(z \mid \tau)$ and Mathlib's
  `jacobiTheta₂`, periodicity, quasi-periodicity, evenness, Jacobi's imaginary transformation, and
  the $2$-dissection identity
  $\theta_3(z \mid \tau) = \theta_3(2z \mid 4\tau) + \theta_2(2z \mid 4\tau)$.
- **Circular summation & correction of Chan–Liu Eq. (1.10) (Sections 1–2)**:
  Full proofs of Chan and Liu's generalized circular summation formula (Theorem 1.1), its dual
  form (Theorem 1.2), Zhu's rescaled dual circular summation theorem and $q$-series formula for
  $F_{m,n}(y_1, \dots, y_n \mid \tau)$ (Theorem 2.1), and the refutation of Chan and Liu's
  unproved Eq. (1.10) via $m = 2, n = 1$.
- **Generalized cubic theta functions & imaginary transformations (Section 3)**:
  Proof of Corollary 3.1 (the imaginary transformation of $G_{m,n}$), the three-term cubic
  decomposition of $G_{1,3}(y_1/\tau, y_2/\tau, (-y_1-y_2)/\tau \mid -1/\tau)$ (Eq. (3.2)),
  shift and quasi-periodic identities for $a, b, c$ (Definition 3.2), the repaired relation
  $G_{1,3}(y_1, y_2, -y_1 - y_2 \mid \tau) = 3\,a(y_1, y_2 \mid \tau)$, the repaired imaginary
  transformation formulae for $a(x, y \mid \tau)$ and $c(x, y \mid \tau)$ (Proposition 3.3), and
  compiling counterexamples at $(\tau, x, y) = (i, 0, 0)$ for the unadjusted factor of $3$.

## Section-to-Module Mapping

| Paper Section (`arXiv:1202.1869v1`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Section 1 (Jacobi theta definitions & $2$-dissection) | `Papers.arxiv_1202_1869.JacobiTheta` | `theta1`–`theta4`, `theta3_eq_tsum`, `theta3_add_pi`, `theta3_add_pi_mul_tau`, `theta3_jacobi_imaginary`, `theta3_eq_theta3_add_theta2`, `prod_theta3_eq_tsum`, `integral_zero_pi_theta3` |
| Section 1 (Theorem 1.1, Theorem 1.2, Eq. (1.4) / Chan–Liu Eq. (1.10) refutation) | `Papers.arxiv_1202_1869.CircularSummation` | `chanLiuG`, `chan_liu_circular_summation`, `chan_liu_dual_summation`, `theta3_two_mul_add_theta2_two_mul_ne`, `exists_theta3_two_mul_add_theta2_two_mul_ne` |
| Section 2 (Theorem 2.1) & Section 3 (Corollary 3.1) | `Papers.arxiv_1202_1869.CircularSummation` | `chanLiuF`, `chanLiuFSeries`, `dual_circular_summation`, `chanLiuF_eq_chanLiuFSeries`, `dual_circular_summation_series`, `chanLiuG_neg_inv_eq` |
| Section 3 (Definition 3.2, Eq. (3.2), Proposition 3.3, formalization notes witnesses) | `Papers.arxiv_1202_1869.CubicTheta` | `cubicOmega`, `cubicA`, `cubicB`, `cubicC`, `chanLiuG_one_three_neg_inv_eq`, `cubicB_eq_cubicA`, `cubicC_eq_cubicA`, `chanLiuG_one_three_eq_three_mul_cubicA`, `cubicA_neg_inv_eq`, `cubicC_neg_inv_eq`, formalization notes counterexamples, `intended_domain_joint_witness` |

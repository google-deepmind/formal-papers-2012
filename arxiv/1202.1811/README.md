# Fourier Expansions for a Logarithmic Fundamental Solution of the Polyharmonic Equation (`arXiv:1202.1811v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Howard S. Cohl, *"Fourier expansions for a logarithmic fundamental
solution of the polyharmonic equation"* (`arXiv:1202.1811v1`), working strictly under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

The notes below record six typographical statement discrepancies observed in the compiled source
`logfour_arxiv.tex` (`arXiv:1202.1811v1`, dated 2012-02-08) while
formalizing it in Lean 4. In each case the paper's intended mathematics is unambiguous from the
surrounding derivations, the main Lean statements formalize the amended forms, and explicit
counterexamples compiled under standard Lean axioms witness the exact discrepancy in the printed
formulas.

### 1. Missing Square on $R$ in the Toroidal Parameter $\chi$

- **Location**: Section 2, Eq. (5) (`logfour_arxiv.tex`, lines 362–368).
- **Printed statement**: Defines
  $$\chi_{\mathrm{printed}} := \frac{R + {R'}^2 + \sum_{i=3}^d (x_i - x'_i)^2}{2 R R'}.$$
- **Formalization**: The numerator radial term should be squared,
  $$\chi := \frac{R^2 + {R'}^2 + \sum_{i=3}^d (x_i - x'_i)^2}{2 R R'},$$
  as required for Euclidean distance invariance $\|x - x'\|^2 = 2 R R' (\chi - \cos(\phi - \phi'))$
  and the inequality $\chi > 1$ for distinct points with $R, R' > 0$.
- **Lean witness**: `toroidalChi_missing_square_counterexample` in
  `Papers/arxiv_1202_1811/Prelude.lean` verifies at $d = 2$, $R = 2$, $R' = 1$, $\phi = \phi' = 0$
  that $\chi_{\mathrm{printed}} = 3/4 < 1$ and $\|x - x'\|^2 \ne 2 R R' (\chi_{\mathrm{printed}} - \cos 0)$.

### 2. Sign Reversal in the Power-Law Exponent $q$

- **Location**: Section 2, Eq. (8) (`logfour_arxiv.tex`, lines 417–422).
- **Printed statement**: Expresses $\mathfrak{h}_k^d(x, x') = \|x - x'\|^{2k - d}$ ($1 \le k \le d/2 - 1$,
  $d$ even) as $(2 R R')^{-q} [\chi - \cos(\phi - \phi')]^{-q}$ with $q = 2k - d$.
- **Formalization**: Because $\|x - x'\|^{2k - d} = (\|x - x'\|^2)^{k - d/2} = (2 R R' (\chi - \cos(\phi - \phi')))^{-(d/2 - k)}$,
  the positive index matching Eq. (10) is $q = d/2 - k \in \mathbb{N}$
  (half of $d - 2k$).
- **Lean witness**: `powFundSol_exponent_typo_counterexample` in `Papers/arxiv_1202_1811/Prelude.lean`
  verifies at $d = 4$, $k = 1$, $R = 3$, $R' = 1$, $\phi = \phi' = 0$, $z = z' = (0, 0)$ that
  $\chi = 5/3 > 1$ and $\mathfrak{h}_1^4(x, x') = 1/4$, whereas $q_{\mathrm{printed}} = 2k - d = -2$
  evaluates $(2 R R')^{-q_{\mathrm{printed}}} (\chi - 1)^{-q_{\mathrm{printed}}}$ to $16 \ne 1/4$.

### 3. Strict Lower Bound in the Rectangular Index Region $\mathcal{B}$

- **Location**: Section 3 (`logfour_arxiv.tex`, line 667).
- **Printed statement**: Defines
  $$\mathcal{B}_{\mathrm{printed}} := \{(k, n) : -p \le k \le p,\ p + 1 < n < \infty\}.$$
- **Formalization**: Under the index shift $n + k \mapsto n$ ($-p \le k \le p$, $m \ge 1$) partitioning the
  double sum in Eq. (19), points with $n = p + 1$ (e.g., $(k, n) = (0, p + 1)$ from
  $m = p + 1$) do not lie in $\mathcal{A} = \{(k, n) : -p \le k \le p - 1,\ k + 1 \le n \le p\}$ and
  require the non-strict bound $p + 1 \le n < \infty$, matching the summation range
  $\sum_{n = p + 1}^\infty$ in Eq. (20) (line 681).
- **Lean witness**: `not_mem_strict_rectangular_region` in
  `Papers/arxiv_1202_1811/AlgebraicApproach.lean` verifies that $(0, p + 1)$ belongs to the
  repaired region `rectangularRegion p` while lying in neither `triangularRegion p` nor
  $\mathcal{B}_{\mathrm{printed}}$.

### 4. Missing Factor of $2$ on $\beta_{p, d}$ in Section 6

- **Location**: Section 6 (`logfour_arxiv.tex`, lines 1046, 1084, 1117, and 1126).
- **Printed statement**: Factors $\frac{1}{2}$ from Eq. (7) and writes
  $$\frac{1}{2}(2 R R')^p \bigl[\log(R R') + \eta - \beta_{p, d}\bigr]$$
  in the leading $(n \le p)$ sums of both the full and axisymmetric ($n = 0$) expansions.
- **Formalization**: Combining $\left[\frac{1}{2}\log(2 R R') - \beta_{p, d}\right] + \frac{1}{2}(\eta - \log 2)$
  from Eq. (7) and Eqs. (20)/(29) yields
  $$\frac{1}{2}\bigl[\log(R R') + \eta - 2\beta_{p, d}\bigr].$$
- **Lean witness**: `axisymmetricLogFundSol_missing_two_beta_counterexample` in
  `Papers/arxiv_1202_1811/PolyharmonicExpansion.lean` evaluates the planar biharmonic case $d = 2$,
  $k = 2$ ($p = 1$, $\beta_{1, 2} = 1$) at $R = 2$, $R' = 1$, $z = z' = ()$ ($\chi = 5/4$,
  $\eta = \log 2$): the exact azimuthal mean is $5\log 2 - 4$, whereas the printed $-\beta_{1, 2}$
  algebraic formula gives $5\log 2 - 3/2$; pointwise at $\phi = \phi' = 0$, $\mathfrak{l}_2^2(x, x') = -1$
  whereas omitting the factor of $2$ yields $-1/2$.

### 5. Omitted Sign Factor $(-1)^p$ in Section 6 Limit-Derivative Sums

- **Location**: Section 6 (`logfour_arxiv.tex`, lines 1057 and 1119: third double sum over
  $0 \le n \le p - 1$, $0 \le k \le p - n - 1$, and finite sum over $0 \le k \le p - 1$ in the
  limit-derivative axisymmetric formula).
- **Printed statement**: Omits the factor $(-1)^p$ that is present in Eq. (29)
  (line 895 of Section 4) and in the $n = 0$ summation identity in Section 5 (line 946).
- **Formalization**: Restoring $(-1)^p$ on both finite sums matches Section 4 and Section 5 for all
  $p \in \mathbb{N}$ (the printed expression disagrees whenever $p$ is odd).
- **Lean witness**: `axisymmetricLogFundSol_missing_sign_counterexample` in
  `Papers/arxiv_1202_1811/PolyharmonicExpansion.lean` shows at $d = 2$, $k = 2$ ($p = 1$), $R = 2$,
  $R' = 1$ that omitting $(-1)^1$ yields $5\log 2 - 1 \ne 5\log 2 - 4$ even after fixing
  $-2\beta_{1,2}$ (and $5\log 2 + 3/2$ without that fix).

### 6. Order Index Typo ($m$ vs. $n$) in Appendix A

- **Location**: Appendix A, Eq. (A3) (`logfour_arxiv.tex`, lines 1172–1174).
- **Printed statement**: States for $m \ge p + 1$ that
  $$\left.\frac{\partial}{\partial \nu} P_\nu^m(z)\right|_{\nu = p}
    = (-1)^{p + n + 1} (p + n)! (n - p - 1)! P_p^{-n}(z).$$
- **Formalization**: The right-hand index $n$ should be $m$, matching both Section 4 (lines 888–909) and
  equation (5.16) of Szmytkowski (2011) (`Szmytkowski.lean` / `LimitDerivativeApproach.lean`, theorem
  `deriv_assocLegendreFirst_degree_of_lt`).
- **Lean witness**: `deriv_assocLegendreFirst_index_mismatch_counterexample` (and
  `exists_deriv_assocLegendreFirst_index_mismatch`) in `Papers/arxiv_1202_1811/Comparison.lean`
  proves at $p = 0$, $m = 1$, $n = 2$, $z = \coth 1 > 1$ that the left-hand side is strictly positive
  while the right-hand side with $n = 2$ is strictly negative.

## Source & Attribution

- **Title**: *Fourier expansions for a logarithmic fundamental solution of the polyharmonic equation*
- **Author(s)**: Howard S. Cohl
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1202.1811 (`arXiv:1202.1811v1`); arXiv math.CA (2012)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical results of Sections 2–6 and Appendices A–B of
  `arXiv:1202.1811v1` (single submitted version dated 2012-02-08 in the source archive),
  including the distributional and pointwise fundamental-solution properties of $\mathcal{G}_k^d$,
  $\mathfrak{l}_k^d$, and $\mathfrak{h}_k^d$ on `EuclideanSpace ℝ (Fin d)`, Cohl–Dominici
  azimuthal Fourier series, algebraic and limit-derivative expansions for
  $(\cosh\eta - \cos\psi)^p \log(\cosh\eta - \cos\psi)$, the four logarithmic-polynomial summation
  identities and closed-form Legendre identification of $\Re_{n,p}(\cosh\eta)$, the Section 6
  azimuthal Fourier and axisymmetric ($n = 0$ azimuthal mean) expansions for $\mathfrak{l}_k^d$ and
  $\mathcal{G}_k^d$, and an unconditional proof of Cohl's derivative conjecture
  $\frac{d}{dx} R_p^{\pm k}(x) = p R_{p-1}^{\pm k}(x)$ in Appendix B. Purely historical remarks and
  numerical checks mentioned in the prose are not modeled separately.
- **Discrepancy Repairs**: Six minor typographical discrepancies in the source LaTeX (details and
  machine-checked counterexamples in `## Formalization Notes`) are amended in the main
  formalized statements while preserving faithful counterexamples witnessing the printed forms.

## Module Structure

### Shared Reusable Library Foundations (`PaperLib/`)

- `PaperLib/Analysis/PDE/PolyharmonicFundamental.lean`:
  harmonic-number shifts $\beta_{p, d}$, normalized Euclidean polyharmonic fundamental solutions
  $\mathcal{G}_k^d$ on `EuclideanSpace ℝ (Fin d)`, radial/scaling/Laplacian-stepping identities,
  and the distributional proof $(-\Delta)^k \mathcal{G}_k^d(\cdot, x') = \delta_{x'}$.
- `PaperLib/Analysis/SpecialFunctions/LegendreFirstKind/Basic.lean`:
  Ferrers/hypergeometric associated Legendre function $P_\nu^\mu(z)$ on $(1, \infty)$, integer
  specializations, and parity symmetries.
- `PaperLib/Analysis/SpecialFunctions/LegendreFirstKind/Recurrence.lean`:
  three-term recurrence relations and hypergeometric transformations for $P_\nu^\mu(z)$.
- `PaperLib/Analysis/SpecialFunctions/LegendreFirstKind/DegreeDerivative.lean`:
  analyticity in the degree $\nu$ and explicit degree-derivative identities.
- `PaperLib/Analysis/SpecialFunctions/LegendreFirstKind/Szmytkowski.lean`:
  Szmytkowski's degree-derivative formulas for integer degree and integer order at $\nu = p$.
- `PaperLib/Analysis/SpecialFunctions/LegendreFirstKind/AzimuthalFourier.lean`:
  Neumann factor $\varepsilon_n$, logarithmic and reciprocal azimuthal Fourier series, the
  Cohl–Dominici complex-degree azimuthal Fourier expansion with termwise $\nu$-differentiation, and
  uniqueness of absolutely summable cosine Fourier coefficients.

### Paper Modules (`Papers/arxiv_1202_1811/`, `namespace Papers.arxiv_1202_1811`)

- [`Papers/arxiv_1202_1811/Prelude.lean`](Papers/arxiv_1202_1811/Prelude.lean) — **Section 2**: fundamental solutions
  $\mathcal{G}_k^d$, $\mathfrak{l}_k^d$, $\mathfrak{h}_k^d$; rotationally-invariant coordinates
  `rotInvPoint`, toroidal parameter $\chi > 1$ (`toroidalChi`, `toroidalChiRot`); separation
  kernels `azimPow`, `azimLog`, `azimInvPow`; non-logarithmic Fourier expansion
  `powFundSol_fourier_expansion`; and counterexamples `toroidalChi_missing_square_counterexample`
  and `powFundSol_exponent_typo_counterexample`.
- [`Papers/arxiv_1202_1811/LogarithmicPolynomials.lean`](Papers/arxiv_1202_1811/LogarithmicPolynomials.lean) —
  **Appendix B**: logarithmic polynomials `logPoly` ($R_p^k$), recurrence, index evenness,
  unconditional derivative theorem `derivative_logPoly`, low-degree tables ($p \le 3$), generating
  functions `logPolyRowGen`, diagonal recurrences `logPolyDiag`, and trigonometric power bridge
  `cosh_sub_cos_pow_mul_cos_eq_sum_logPoly`.
- [`Papers/arxiv_1202_1811/AlgebraicApproach.lean`](Papers/arxiv_1202_1811/AlgebraicApproach.lean) — **Section 3**:
  low-degree expansions ($p = 0, 1, 2$, $q = 1, 2, 3$), double-sum decomposition
  `cosh_sub_cos_pow_log_double_sum`, `triangularRegion` (cardinality $p(2p+1)$), repaired
  `rectangularRegion`, coefficient carriers `frakr`, `endingFn`, `coeffD`, `coeffE`, `frakP`,
  `frakQ`, and expansions `algebraic_log_fourier_frakr`, `algebraic_log_fourier_logPoly`,
  `hasSum_frakP_cosh_sub_cos_pow_log`, and `hasSum_frakQ_cosh_sub_cos_pow_log`.
- [`Papers/arxiv_1202_1811/LimitDerivativeApproach.lean`](Papers/arxiv_1202_1811/LimitDerivativeApproach.lean) —
  **Appendix A & Section 4**: Szmytkowski and Magnus–Oberhettinger–Soni degree derivatives,
  component derivatives at $\nu = 0$, coefficient definitions `limitDerivResidualCoeff` and
  `limitDerivCoeff`, absolute summability, and `limit_derivative_log_fourier`.
- [`Papers/arxiv_1202_1811/Comparison.lean`](Papers/arxiv_1202_1811/Comparison.lean) — **Section 5**: coefficient
  identification (`frakP_cosh_eq_limitDerivResidualCoeff`, `frakQ_cosh_eq_limitDerivCoeff`), all four
  $R_p^k(\cosh\eta)$ summation identities (`logPoly_sum_mode_zero`, `logPoly_sum_mode_between`,
  `logPoly_sum_mode_self`, `logPoly_sum_mode_above`), global polynomial-extension proof of
  `endingFn_cosh_eq_assocLegendreFirst`, reciprocal series `hasSum_endingFn_inv_cosh_sub_cos_pow`,
  and Appendix A counterexample `deriv_assocLegendreFirst_index_mismatch_counterexample`.
- [`Papers/arxiv_1202_1811/PolyharmonicExpansion.lean`](Papers/arxiv_1202_1811/PolyharmonicExpansion.lean) — **Section 6**:
  full azimuthal Fourier series of $\mathfrak{l}_k^d$ and $\mathcal{G}_k^d$ via both approaches
  (`logFundSol_fourier_limitDeriv`, `logFundSol_fourier_algebraic`,
  `polyharmonicFundamental_fourier_limitDeriv`, `polyharmonicFundamental_fourier_algebraic`),
  intrinsic azimuthal mean `axisymmetricLogFundSol` and `axisymmetricPolyharmonicFundamental`,
  evaluations and counterexamples at $d = 2, k = 2$, and a $4$-dimensional non-vacuity check.

## Verification

```bash
lake build --no-ansi -q
```

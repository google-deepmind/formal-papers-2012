# Galerkin Method for Linear Integral-Algebraic Equations of Index 1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of B. Shiri, *"Galerkin method for linear Integral-Algebraic Equations of
index 1"*, `arXiv:1212.3802v1` (2012-12-16).

## Formalization Notes

The notes below record minor typographical and statement discrepancies encountered while formalizing
B. Shiri, *"Galerkin method for linear Integral-Algebraic Equations of index 1"*,
`arXiv:1212.3802v1` (`galer.tex`, submitted 2012-12-16). Every item
below refers to the compiled paper, includes a Lean 4 counterexample or verification satisfying
all standing assumptions of the paper, and points to the corresponding amended theorem.

---

### 1. Omitted Test Basis Factor in Equation (3.6) and Variable-Ratio Projection Commutation

- **Source location**: `arXiv:1212.3802v1`, Section 3 (`galer.tex`, lines 176–199,
  Eq. (3.6), and line 314 in the proof of Theorem 3.4).
- **Note**:
  1. Multiplying Eq. (3.3) by the shifted Legendre test function
     $V_{T_j}(t)$ and integrating over $[0, T]$ yields
     $-\int_0^T (f_2'(t) / k^{22}(t, t)) V_{T_j}(t)\,dt$ as the leading right-hand term, whereas
     Eq. (3.6) (line 193) prints $-\int_0^T (f_2'(t) / k^{22}(t, t))\,dt$
     without the factor $V_{T_j}(t)$.
  2. Line 314 states that applying the Galerkin method to the substituted Fredholm–Volterra system
     Eq. (3.7) leads to a linear system equivalent to Eqs. (3.4) and (3.6). Even with $V_{T_j}(t)$
     restored in (3.6), substituting
     $x_n = P_n f_1 + P_n V_{11} x_n + P_n V_{12} y_n$ from (3.4) into the multiplication term
     $-P_n\bigl((k^{21}(t, t) / k^{22}(t, t)) x_n\bigr)$ of (3.6) inserts an intermediate
     projection $P_n$ prior to multiplication by $m(t) := k^{21}(t, t) / k^{22}(t, t)$. When $m(t)$
     varies with $t$, $P_n(m \cdot P_n v)$ need not equal $P_n(m \cdot v)$.
- **Counterexamples**:
  - `Papers.arxiv_1212_3802.printed_e3c_omitted_basis_discrepancy`
    (`Papers/arxiv_1212_3802/GalerkinDiscrepancies.lean`): on $T = 1$, $n = 2$,
    $k^{11} = k^{12} = k^{21} = 0$, $k^{22} \equiv 1$, $f_1 = 0$, $f_2(t) = t$, the exact solution
    $(x, y) = (0, -1)$ lies in the trial space with shifted Legendre coefficients
    $([0, 0], [-1, 0])$ and satisfies both the repaired system (`IsRepairedIndirectGalerkinCoeffSolution`)
    and the substituted system (`IsInfGalerkinCoeffSolution`), whereas the unprojected formula
    (`IsPrintedE3cEquation`) fails at $j = 1$ ($0 \ne -1$).
  - `Papers.arxiv_1212_3802.repaired_e3ac_not_equiv_inf_galerkin_discrepancy`
    (`Papers/arxiv_1212_3802/GalerkinDiscrepancies.lean`): on $T = 1$, $n = 1$,
    $k^{11} = k^{12} = 0$, $k^{21}(t, s) = t$, $k^{22} \equiv 1$, $f_1(t) = t - 1/2$, $f_2 = 0$,
    the repaired system (3.4)–(3.6) has unique solution $(c_x, c_y) = ([0], [0])$, whereas the
    Galerkin discretization of (3.7) has unique solution $(c_x, c_y) = ([0], [-1/12])$.
- **Amended statements**:
  - `Papers.arxiv_1212_3802.isRepairedIndirect_iff_isInfGalerkin_of_const_ratio`
    (`Papers/arxiv_1212_3802/GalerkinSystems.lean`) proves that when $k^{21}(t, t) / k^{22}(t, t)$
    is constant on $[0, T]$, the repaired system (3.4)–(3.6) and the Galerkin discretization of
    (3.7) have identical solution sets for every $n$.
  - `Papers.arxiv_1212_3802.indirect_inf_galerkin_convergence_order` and
    `Papers.arxiv_1212_3802.repaired_e3ac_galerkin_convergence_order`
    (`Papers/arxiv_1212_3802/IndirectConvergence.lean`) prove that **both** discretizations are
    uniquely solvable for large $n$ and achieve the best-approximation convergence order of
    Theorem 3.4 even for arbitrary variable ratios $k^{21}(t, t) / k^{22}(t, t)$ (via a coupled
    block lower-triangular projection perturbation argument).

---

### 2. Transition-Strip Sign in the First-Row Ramp Kernel Approximations $K_n^{11}, K_n^{12}$

- **Source location**: `arXiv:1212.3802v1`, Section 3, proof of Theorem 3.4
  (`galer.tex`, lines 290–299).
- **Note**: To approximate the discontinuous causal Volterra kernels $K^{ij}(t, s)$ in
  operator norm by continuous kernels $K_n^{ij}(t, s)$ on $[0, T]^2$, lines 302 and 308 factor out
  the minus sign of $K^{2j}(t, s) = -\bigl((k^{21}(t,t)/k^{22}(t,t))k^{1j}(t,s) +
  \partial_t k^{2j}(t,s)/k^{22}(t,t)\bigr)$ so that $K_n^{21}$ and $K_n^{22}$ correctly equal
  $+n\,K^{2j}(t, t)\bigl((t + 1/n) - s\bigr)$ on $s \in [t, t + 1/n]$. By contrast, lines 292 and
  297 write $-n\,k^{1j}(t, t)\bigl((t + 1/n) - s\bigr)$ for $K_n^{11}$ and $K_n^{12}$ even though
  $K^{1j}(t, s) = +k^{1j}(t, s)$ for $s \le t$ (and line 296 prints $k_n^{12}(t, s)$ for
  $k^{12}(t, s)$). Evaluating $-n\,k^{1j}(t, t)\bigl((t + 1/n) - s\bigr)$ at $s = t$ gives
  $-k^{1j}(t, t)$ rather than $+k^{1j}(t, t)$, producing a jump of size $2 k^{1j}(t, t)$ across
  $s = t$ whenever $k^{1j}(t, t) \ne 0$.
- **Counterexamples**:
  - `Papers.arxiv_1212_3802.not_continuousAt_printedRampKernel` and
    `Papers.arxiv_1212_3802.not_continuousOn_printedRampKernel_example`
    (`Papers/arxiv_1212_3802/VolterraOperator.lean`).
- **Amended statements**:
  - `Papers.arxiv_1212_3802.repairedRampKernel`,
    `Papers.arxiv_1212_3802.continuousOn_repairedRampKernel_clamp`,
    `Papers.arxiv_1212_3802.tendsto_repairedRampCLM`,
    `Papers.arxiv_1212_3802.isCompactOperator_causalIntegralCLM`, and
    `Papers.arxiv_1212_3802.isCompactOperator_indirectVolterraCLM`
    (`Papers/arxiv_1212_3802/VolterraOperator.lean`,
    `Papers/arxiv_1212_3802/VolterraInvertibility.lean`) use the uniform positive transition ramp
    $+n\,g(t, t)\bigl((t + 1/n) - s\bigr)$ on $t \le s \le t + 1/n$ for any causal kernel $g$,
    establishing continuity on $[0, T]^2$, operator-norm convergence $K_n \to K$, and compactness
    of $K$ via Lemma 3.1.

---

### 3. Affine Change-of-Variables Jacobians and Inner Node Index in Remark 4.1

- **Source location**: `arXiv:1212.3802v1`, Section 4, Remark 4.1 (`galer.tex`,
  lines 392–400, Eqs. (4.1)–(4.2)).
- **Note**: Transforming an $n$-point Gauss–Legendre rule $\sum_{i=1}^n w_i g(x_i) \simeq
  \int_{-1}^1 g(x)\,dx$ from $[-1, 1]$ to $[0, T]$ via $t_i = T x_i / 2 + T / 2$ introduces the
  Jacobian factor $T / 2$, and iterating over the triangle $0 \le s \le t \le T$ via
  $s_{ij} = t_i x_j / 2 + t_i / 2$ introduces the product Jacobian $(T / 2)(t_i / 2)$ together
  with the inner node index $x_j$. Equations (4.1) and (4.2) omit the factors
  $T / 2$ and $(T / 2)(t_i / 2)$, and Equation (4.2) prints $x_i$ in place of $x_j$ inside the
  second argument of $f$.
- **Counterexamples**:
  - `Papers.arxiv_1212_3802.printedGaussTriangleRHS_discrepancy_const_one`
    (`Papers/arxiv_1212_3802/ShiftedLegendre.lean`): at $T = 1$, $n = 1$, $f(t, s) = 1$,
    $\int_0^1 \int_0^t 1\,ds\,dt = 1/2$, whereas the unscaled expression evaluates to $4$.
  - `Papers.arxiv_1212_3802.jacobianRestoredDiagonalGaussTriangle_discrepancy_snd`
    (`Papers/arxiv_1212_3802/ShiftedLegendre.lean`): even after restoring $(T / 2)(t_i / 2)$,
    retaining the inner index $x_i$ gives $1/4 \ne 1/6 = \int_0^1 \int_0^t s\,ds\,dt$ at $T = 1$,
    $n = 2$.
- **Amended statements**:
  - `Papers.arxiv_1212_3802.intervalIntegral_eval_eq_shiftedGaussQuadSingle` and
    `Papers.arxiv_1212_3802.iteratedIntervalIntegral_mvEval_eq_shiftedGaussQuadTriangle`
    (`Papers/arxiv_1212_3802/ShiftedLegendre.lean`) include the affine Jacobians and inner node
    $x_j$, proving polynomial exactness on $[0, T]$ for $\deg p < 2n$ and on the triangle
    $0 \le s \le t \le T$ for bivariate polynomials satisfying $\deg p + 1 < 2n$.

---

### 4. Typographical Kernel Subscript in Section 4, Example 1

- **Source location**: `arXiv:1212.3802v1`, Section 4, Example 1 (`galer.tex`, line 374).
- **Note**: For the $2 \times 2$ semi-explicit system (Eq. (2.3)), line 374 lists
  $k^{11} = s + t$, $k^{12} = s^2 + t^2$, $k^{21} = s - t^2$, and $k^{31} = s + t + 1$, where
  $k^{31}$ is a typographical subscript for the $(2, 2)$ entry $k^{22} = s + t + 1$.
- **Counterexample and repaired verification**:
  - `Papers.arxiv_1212_3802.example1_row2_discrepancy_zero_k22` and
    `Papers.arxiv_1212_3802.iaeDirectOp_example1_sin_cos`
    (`Papers/arxiv_1212_3802/NumericalExample.lean`) show that $(x(t), y(t)) = (\sin t, \cos t)$
    does not satisfy the second equation if $k^{22}$ is omitted, and satisfies both equations
    identically for all $t \in \mathbb{R}$ when $k^{22}(t, s) = s + t + 1$.

---

### 5. Minor Notational Clarifications in Theorems 3.3 and 3.4

- **Source location**: `arXiv:1212.3802v1`, Section 3, Theorem 3.3 (`galer.tex`, lines 234–240)
  and Theorem 3.4 (`galer.tex`, lines 253–254).
- **Note**:
  1. In Theorem 3.3, the conclusion states that for sufficiently large $n \ge N$,
     $(\lambda - K)^{-1}$ exists as a bounded operator and $\sup_{n \ge N} \|(\lambda - P_n K)^{-1}\|
     \le \infty$. Here $(\lambda - K)^{-1}$ is intended as $(\lambda - P_n K)^{-1}$ (since
     $\lambda - K$ is already bijective and bounded, hence boundedly invertible), and $\le \infty$
     is a typographical slip for $< \infty$. In `Papers/arxiv_1212_3802/ProjectionMethod.lean`
     (`Papers.arxiv_1212_3802.atkinson_galerkin_error_estimate`), both $\lambda - K$ and
     $\lambda - P_n K$ ($n \ge N$) are proved to have bounded inverses with a finite uniform bound
     on $\|(\lambda - P_n K)^{-1}\|$.
  2. In Theorem 3.4, condition (1) writes $f_i \in C^1(0, T)$, whereas continuous
     differentiability on the closed interval $[0, T]$ (matching $K^{ij} \in C^1(\mathbb{D})$ and
     the boundary evaluation $f_2(0) = 0$) is used in the reduction; the formalization states
     `ContDiffOn ℝ 1` on `[0, T]` (and `ContinuousOn` for $f_1$ suffices). Condition (2) writes
     $k^{22}(t, t) \ge k_0 > 0$, whereas Sections 1–2 assume $|k^{22}(t, t)| \ge k_0 > 0$;
     `Papers/arxiv_1212_3802/IndirectConvergence.lean` provides theorem variants covering both
     sign hypotheses.

## Source & Attribution

- **Title**: *Galerkin method for linear Integral-Algebraic Equations of index 1*
- **Author(s)**: B. Shiri
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and
  Certification.
- **Source**: https://arxiv.org/abs/1212.3802 (`arXiv:1212.3802v1`, submitted 2012-12-16);
  arXiv math.NA (2012)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification
  (https://creativecommons.org/licenses/publicdomain/; legal text:
  https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see
  https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

Every mathematical definition, lemma, operator construction, convergence theorem, quadrature rule,
and analytical benchmark example in Sections 1–4 of `arXiv:1212.3802v1` is formalized in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom
axioms, inside `namespace Papers.arxiv_1212_3802`:

- **Section 1 & Section 2 — Index-$1$ Integral-Algebraic Equations and Volterra Reduction**:
  general $r$-dimensional linear integral-algebraic equations (Eq. (1.1)), nonsingular
  second-kind reduction, Gear's differential index (Definition 1.1) modeled via smooth row
  reductions and differentiation of zero-leading rows, interval Leibniz differentiation over the
  compact Volterra triangle $\mathbb{D} = \{(t, s) : 0 \le s \le t \le T\}$, exact index-$1$
  certification of the semi-explicit $2 \times 2$ system (Eqs. (1.2)–(1.3), (2.3)),
  equivalence with the differentiated Volterra system (Eqs. (1.2), (2.4)) and the
  substituted second-kind Fredholm–Volterra system (Eq. (3.7)), and global unique continuous
  solvability on $[0, T]$.
- **Section 2 & Section 3 — Abstract Galerkin Projections and Perturbation Theory**:
  finite-dimensional Hilbert-basis Galerkin projections (Eqs. (2.1), (2.2)), operator-norm
  closure of compact operators (Lemma 3.1), uniform norm convergence
  $\|K - P_n K\| \to 0$ for strongly convergent projections composed with compact operators
  (Lemma 3.2), Atkinson's two-sided Galerkin error theorem on Banach spaces
  (Theorem 3.3), and a coupled $2 \times 2$ block lower-triangular Galerkin
  quasi-optimality theorem on $H \oplus_2 H$.
- **Section 3 — Shifted Legendre Spectral Discretizations and Main Convergence Theorem**:
  orthonormal shifted Legendre `HilbertBasis` constructions on $L^2([0, T])$ and
  $(L^2([0, T]))^2$, direct and indirect Galerkin coordinate linear systems
  (Eqs. (3.1)–(3.3), (3.4)–(3.6)), Hilbert–Schmidt and continuous-ramp
  kernel approximations $K_n \to K$, compactness of $K$ and bijectivity of $I - K$ via Volterra
  uniqueness and the Fredholm alternative, and best-approximation convergence order
  (`Metric.infDist` and `Asymptotics.IsTheta`, Theorem 3.4) for **both** the substituted
  Fredholm–Volterra Galerkin system and the repaired indirect system (Eqs. (3.4), (3.6)).
- **Section 4 — Trigonometric Benchmark System and Gaussian Quadrature**:
  closed-form analytical verification that $(x(t), y(t)) = (\sin t, \cos t)$ is the unique
  continuous solution of Example 1 on $[0, T]$ with differential index $1$ and non-constant
  diagonal ratio $(t - t^2)/(2t + 1)$, end-to-end instantiation of both indirect Galerkin
  convergence theorems on Example 1 with explicit midpoint factorial $L^2$ error bounds
  $\le C \sqrt{2T}(T/2)^n / n!$ (confirming the rapid decay reported in Tables 1–2), and polynomial
  exactness of shifted Gauss–Legendre single and triangular quadrature rules (Remark 4.1,
  Eqs. (4.1)–(4.2)). Empirical floating-point table values (Tables 1–3) and external
  `.eps` plot references omitted from the arXiv source archive are captured analytically via these
  proved error bounds.

Minor typographical and statement discrepancies in `arXiv:1212.3802v1` (together with Lean
counterexamples and amended statements) are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 (Eq. (1.1), Def. 1.1, Eqs. (1.2)–(1.3)) & §2 (Eqs. (2.3), (2.4)) | `Papers/arxiv_1212_3802/IndexOneIAE.lean` | `IsLinearIAESolution`, `HasIAEIndex`, `hasIAEIndex_one_semiExplicit`, `hasDerivWithinAt_volterra_triangle`, `IsSemiExplicitIAESolution`, `IsIndirectVolterraSolution`, `IsSubstitutedVolterraSolution`, `exists_unique_semiExplicitIAESolution` |
| §2 (Eqs. (2.1), (2.2)) & §3 (Lemmas 3.1–3.2, Theorem 3.3) | `Papers/arxiv_1212_3802/ProjectionMethod.lean` | `galerkinSubspace`, `galerkinProj`, `tendsto_norm_galerkinProj_sub`, `isCompactOperator_of_tendsto_opNorm`, `tendsto_opNorm_sub_comp_of_isCompactOperator`, `atkinson_galerkin_error_estimate`, `blockLowerTriangular_galerkin_quasiOptimality` |
| §3 (Shifted Legendre basis) & §4 (Remark 4.1, Eqs. (4.1)–(4.2)) | `Papers/arxiv_1212_3802/ShiftedLegendre.lean` | `L2Icc`, `L2ProdIcc`, `shiftedLegendreFun`, `shiftedLegendreBasis`, `shiftedLegendreProdBasis`, `shiftedGaussQuadSingle`, `shiftedGaussQuadTriangle`, `iteratedIntervalIntegral_mvEval_eq_shiftedGaussQuadTriangle` |
| §3 (Eq. (3.7) operator $K$ & ramp kernels $K_n$) | `Papers/arxiv_1212_3802/VolterraOperator.lean`, `Papers/arxiv_1212_3802/VolterraInvertibility.lean` | `causalIntegralCLM`, `repairedRampKernel`, `tendsto_repairedRampCLM`, `indirectVolterraCLM`, `isCompactOperator_indirectVolterraCLM`, `bijective_id_sub_indirectVolterraCLM`, `toL2Prod_eq_unique_solution` |
| §3 (Eqs. (3.1)–(3.3), (3.4)–(3.6)) | `Papers/arxiv_1212_3802/GalerkinSystems.lean`, `Papers/arxiv_1212_3802/GalerkinDiscrepancies.lean` | `IsDirectGalerkinCoeffSolution`, `IsRepairedIndirectGalerkinCoeffSolution`, `IsInfGalerkinCoeffSolution`, `isRepairedIndirect_iff_isInfGalerkin_of_const_ratio`, `printed_e3c_omitted_basis_discrepancy`, `repaired_e3ac_not_equiv_inf_galerkin_discrepancy` |
| §3 (Theorem 3.4: indirect Galerkin convergence order) | `Papers/arxiv_1212_3802/IndirectConvergence.lean` | `indirect_inf_galerkin_convergence_order`, `indirect_inf_galerkin_isTheta_bestApprox`, `repaired_e3ac_galerkin_convergence_order`, `repaired_e3ac_galerkin_isTheta_bestApprox` |
| §4 (Example 1 & spectral best-approximation decay) | `Papers/arxiv_1212_3802/NumericalExample.lean` | `iaeDirectOp_example1_sin_cos`, `isSemiExplicitIAESolution_example1`, `hasIAEIndex_one_example1`, `norm_example1ExactL2_sub_prodProj_le_half_pow`, `example1_inf_galerkin_factorial_convergence`, `example1_repaired_e3ac_galerkin_factorial_convergence` |
| Umbrella export | `Papers/arxiv_1212_3802.lean` | Re-exports all modules above |

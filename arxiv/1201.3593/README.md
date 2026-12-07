# Path Following in the Exact Penalty Method of Convex Programming

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hua Zhou and Kenneth Lange, *Path Following in the Exact Penalty Method
of Convex Programming* (`arXiv:1201.3593v1` / `arXiv:1201.3593`, sole staged version; compiled
source `path-convprog.tex`).

Every analytical definition, construction, proposition, theorem, and concrete analytical benchmark
example in the compiled source is formalized in `Papers/arxiv-1201.3593/` (together with the
reusable geometric-programming coercivity characterization in
`PaperLib/Optimization/GeometricProgramming/Coercivity.lean`) and verified with zero `sorry`s
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems or conjecture hypotheses; purely empirical Matlab timings and illustrative trajectory /
image-snapshot plots (such as the $256 \times 256$ laptop Cholesky timing and $112 \times 91$
lighthouse snapshots in Example 4.7) lie outside the theorem scope.

## Formalization Notes

The notes below record five mathematical statement discrepancies identified in the compiled LaTeX
source (`path-convprog.tex`, lines 1–752 up to `\end{document}`) of
Hua Zhou and Kenneth Lange, *Path Following in the Exact Penalty Method of Convex Programming*
(`arXiv:1201.3593v1` / `arXiv:1201.3593`, sole staged version). Each item includes the exact
location in the compiled preprint, the amended statement formalized in Lean 4, and a reference to a
machine-checked counterexample in `Papers/arxiv_1201_3593/ErrataCounterexamples.lean` (verified
under standard Lean axioms).

---

### 1. Coercivity Equivalence Across Penalty Parameters (Section 2, Proposition 2.2, lines 198–212)

- **Source statement**: Proposition 2.2 (lines 198–212) states for an
  arbitrary convex program that the exact penalty surrogate $\mathcal{E}_\rho(x)$ is coercive for
  one $\rho > 0$ if and only if it is coercive for all $\rho > 0$.
- **Note**: Because $\mathcal{E}_{\rho_1}(x) \le \mathcal{E}_{\rho_2}(x)$ whenever
  $0 \le \rho_1 \le \rho_2$, coercivity propagates upward ($\mathcal{E}_{\rho_1}$ coercive
  $\implies \mathcal{E}_{\rho_2}$ coercive), and holds for all $\rho \ge 0$ if $f$ itself is
  coercive (or bounded below when $\mathcal{E}_{\rho_0}$ is coercive for some $\rho_0 > 0$).
  However, when $f$ is unbounded below on an infeasible ray, a larger penalty $\rho_2$ can dominate
  the decay of $f$ while a smaller penalty $\rho_1 < \rho_2$ does not. In the proof on line 211,
  deducing that $f(x + t_n v)$ remains bounded above from boundedness of
  $\mathcal{E}_{\rho^*}(x + t_n v)$ implicitly assumes that $f$ is bounded below (or that the
  penalty terms cannot cancel $f \to -\infty$).
- **Counterexample (`erratum1_coercivity_counterexample`)**: On $\mathbb{R}$ with strictly convex
  objective $f(x) = e^{-x} - x$ and single inequality constraint $h_1(x) = x \le 0$ (satisfying
  Slater's condition with unique feasible minimizer $x^* = 0$),
  $\mathcal{E}_2(x) = e^{-x} - x + 2\max\{0, x\} \to +\infty$ as $\lvert x\rvert \to \infty$,
  whereas $\mathcal{E}_{1/2}(x) = e^{-x} - \tfrac{1}{2}x \to -\infty$ as $x \to +\infty$.
- **Formalization**: `Papers/arxiv_1201_3593/ExactPenalty.lean` formalizes monotonicity in $\rho$,
  upward coercivity propagation (`ConvProgram.isCoercive_exactPenalty_mono`), strict convexity
  equivalence across all $\rho > 0$ (`ConvProgram.strictConvexOn_exactPenalty_iff_of_pos`), and
  coercivity for all $\rho \ge 0$ whenever $f$ is coercive
  (`ConvProgram.isCoercive_exactPenalty_of_isCoercive_obj`) or bounded below
  (`ConvProgram.isCoercive_exactPenalty_iff_of_bddBelow_obj`,
  `ConvProgram.isCoercive_exactPenalty_iff_of_bddBelow_ray`).

---

### 2. Extraneous Factor of $\rho$ in Null-Space Reparameterized Gradient (Section 3, line 353)

- **Source statement**: In the null-space reparameterization $x = w + Yy$ for affine-constrained
  convex programs (Section 3, line 353), the gradient of the inactive penalty terms is written as
  $$Y^t u_{\bar{\mathcal{Z}}}(x) = \nabla_y \Big[ -\rho \sum_{i \in \mathcal{N}_{\text{E}}} g_i(w + Yy) + \rho \sum_{i \in \mathcal{P}_{\text{E}}} g_i(w + Yy) + \rho \sum_{j \in \mathcal{P}_{\text{I}}} h_j(w + Yy) \Big].$$
- **Note**: By definition of the inactive constraint gradient sum
  $u_{\bar{\mathcal{Z}}}(x) = -\sum_{i \in \mathcal{N}_{\text{E}}} \nabla g_i(x) + \sum_{i \in \mathcal{P}_{\text{E}}} \nabla g_i(x) + \sum_{j \in \mathcal{P}_{\text{I}}} \nabla h_j(x)$
  (which is already differentiated with respect to $\rho$ in Eq. (8)),
  the chain rule gives
  $$Y^t u_{\bar{\mathcal{Z}}}(w + Yy) = \nabla_y \Big[ -\sum_{i \in \mathcal{N}_{\text{E}}} g_i(w + Yy) + \sum_{i \in \mathcal{P}_{\text{E}}} g_i(w + Yy) + \sum_{j \in \mathcal{P}_{\text{I}}} h_j(w + Yy) \Big],$$
  without the factor of $\rho$ inside the bracket (with the $\rho$ factor, the right-hand side equals
  $\rho Y^t u_{\bar{\mathcal{Z}}}(w + Yy)$). Eqs. (11)–(12) (lines 358–363) use the unscaled $Y^t u_{\bar{\mathcal{Z}}}$ and are
  unaffected.
- **Counterexample (`erratum2_nullSpace_rho_counterexample`)**: On $\mathbb{R}^2$ with
  $w = (0, 1)^t$, $Y = (0, 1)^t$, $y = (0)$, $\rho = 2$, $g_0(x) = x_1$, and $h_0(x) = x_2$
  (so $0 \in \mathcal{P}_{\text{I}}$), $Y^t u_{\bar{\mathcal{Z}}}(w) = (1)$, whereas
  $\nabla_y [\rho h_0(w + Yy)] = (2) \ne (1)$.
- **Formalization**: `Papers/arxiv_1201_3593/PathODESpecializations.lean` proves the unscaled
  identity `gradient_inactiveSum_comp_reparamY` as well as the reduced ODE `nullSpace_ode_alt`.

---

### 3. Sign Reversal in the Unit-Circle Arc ODE (Section 4, Example 4.1, lines 416–419)

- **Source statement**: For projecting onto the half-disk $\{x \in \mathbb{R}^2 : \Vert x\Vert^2 \le 1,\, x_1 \ge 0\}$,
  on the unit-circle arc $\{x : \Vert x\Vert^2 = 1,\, x_1 < 0\}$ (lines 416–419), the source writes
  $$\frac{d}{d\rho} \begin{pmatrix} x \\ \omega_1 \end{pmatrix} = -\begin{pmatrix} 1+\omega_1 & 0 & x_1 \\ 0 & 1+\omega_1 & x_2 \\ x_1 & x_2 & 0 \end{pmatrix}^{-1} \begin{pmatrix} -1 \\ 0 \\ 0 \end{pmatrix} = \begin{pmatrix} -\frac{x_2^2}{1+\omega_1} \\ \frac{x_1 x_2}{1+\omega_1} \\ -x_1 \end{pmatrix}.$$
- **Note**: Since $x_1^2 + x_2^2 = 1$ and $1 + \omega_1 \ne 0$, direct matrix multiplication
  verifies that
  $$\begin{pmatrix} 1+\omega_1 & 0 & x_1 \\ 0 & 1+\omega_1 & x_2 \\ x_1 & x_2 & 0 \end{pmatrix} \begin{pmatrix} \frac{x_2^2}{1+\omega_1} \\ -\frac{x_1 x_2}{1+\omega_1} \\ x_1 \end{pmatrix} = \begin{pmatrix} x_2^2 + x_1^2 \\ -x_1 x_2 + x_1 x_2 \\ \frac{x_1 x_2^2 - x_1 x_2^2}{1+\omega_1} \end{pmatrix} = \begin{pmatrix} 1 \\ 0 \\ 0 \end{pmatrix} = -\begin{pmatrix} -1 \\ 0 \\ 0 \end{pmatrix}.$$
  Thus the three components on the right-hand side of line 418 have the opposite signs:
  $\bigl(\frac{x_2^2}{1+\omega_1},\; -\frac{x_1 x_2}{1+\omega_1},\; x_1\bigr)^t$. Geometrically,
  for $x_1 < 0$ and $x_2 > 0$, $\frac{dx_1}{d\rho} = \frac{x_2^2}{1+\omega_1} > 0$ and
  $\frac{dx_2}{d\rho} = -\frac{x_1 x_2}{1+\omega_1} > 0$, moving clockwise along the upper-left arc
  toward the constrained minimizer $(0, 1)^t$ (consistent with the trajectory from $b = (-1, 2)^t$
  described on line 425).
- **Counterexample (`erratum3_halfDisk_arc_sign_counterexample`)**: At $x = (-3/5, 4/5)^t$ and
  $\omega_1 = 0$, the unique solution to the linear system is $(16/25, 12/25, -3/5)^t$, whereas
  $(-16/25, -12/25, 3/5)^t$ multiplies the saddle matrix to $(-1, 0, 0)^t \ne (1, 0, 0)^t = -(-1, 0, 0)^t$.
- **Formalization**: `Papers/arxiv_1201_3593/ExamplesPart1.lean` proves the exact block inverse
  (`halfDisk_region4_explicit_matrix_inv`) and the corrected arc ODE
  (`halfDisk_region4_saddlePathRHS`).

---

### 4. Missing Violated-Regime Eigenvalue Hessian Term in Regularized SDP ODE (Section 4, Example 4.6, line 628)

- **Source statement**: For the Frobenius-regularized semidefinite program with penalty term
  $\rho \max\{0, -\nu_1(X)\}$ in lower-triangular coordinates $x = \mathrm{v}(X)$, line 628 writes
  the upper-left block of the saddle matrix as
  $$\varepsilon(\rho) D^t D - \omega_{\mathcal{Z}_{\mathcal{I}}} d^2 \nu_1(x) 1_{\{\nu_1(X) = 0\}}.$$
- **Note**: In the violated regime $\nu_1(X) < 0$ (where the inequality constraint
  $h_1(X) = -\nu_1(X) \le 0$ lies in the positive-violation set $\mathcal{P}_{\mathcal{I}}$ rather
  than the active boundary set $\mathcal{Z}_{\mathcal{I}}$), the exact penalty objective
  $\mathcal{E}_\rho(X) = \operatorname{tr}(CX) + \frac{\varepsilon(\rho)}{2}\Vert X\Vert_{\mathrm{F}}^2 + \rho\max\{0, -\nu_1(X)\}$
  contains the smooth term $-\rho\,\nu_1(X)$ when $\nu_1(X)$ is simple. Differentiating the
  stationarity equation $\partial_x k = 0$ with respect to $(x, \lambda, \omega)$ therefore produces
  the additional second-derivative contribution $-\rho\, d^2\nu_1(x) 1_{\{\nu_1(X) < 0\}}$ in the
  upper-left block (matching the general formula in Proposition 3.3 and Eq. (8), where
  the upper-left block includes $\rho \sum_{j \in \mathcal{P}_{\text{I}}} d^2 h_j(x)$).
- **Counterexample (`erratum4_sdp_line628_hessian_counterexample`)**: On $2 \times 2$ symmetric
  matrices at a non-degenerate matrix $X_0$ with simple minimum eigenvalue $\nu_1(X_0) < 0$ and
  non-vanishing second partial derivative of $-\nu_1$, with $\varepsilon_0 = 1$, $\rho_0 = 1$, and
  $\omega_0 = 0$, the repaired upper-left block $\varepsilon_0 D^t D + \rho_0 d^2(-\nu_1)(x_0)$
  differs from $\varepsilon_0 D^t D$ by $1$ in the corresponding diagonal entry.
- **Formalization**: `Papers/arxiv_1201_3593/SDPRegularized.lean` and
  `Papers/arxiv_1201_3593/ExamplesPart2.lean` formalize the repaired upper-left block
  `sdpRegHessianBlock` including both $-\omega_{\mathcal{Z}_{\mathcal{I}}} d^2\nu_1(x) 1_{\{\nu_1(X)=0\}}$
  and $-\rho\, d^2\nu_1(x) 1_{\{\nu_1(X)<0\}}$.

---

### 5. Subspace Constraint and Reduced-Hessian Invertibility in Total-Variation Reparameterization (Section 4, Example 4.7, Eqs. (23)–(24), lines 707–713)

- **Source statement**: In Section 4, Example 4.7 (lines 707–713), the anisotropic total variation
  problem $\min_u f(u) + \rho \Vert Du\Vert_1$ on an $m \times n$ image is reparameterized via
  $x = Vu$ and $u = Bx$ with $B = (V^t V)^{-1} V^t$ as minimizing $f(Bx) + \rho \Vert x_-\Vert_1$,
  with path ODE on the free coordinate set $\bar{\mathcal{Z}}$ given by
  $$\frac{d}{d\rho} x_{\bar{\mathcal{Z}}} = -\bigl(B_{\bar{\mathcal{Z}}}^t d^2 f(Bx) B_{\bar{\mathcal{Z}}}\bigr)^{-1} \operatorname{sgn}(x_{\bar{\mathcal{Z}}}).$$
- **Discrepancies**:
  1. *Subspace restriction $x \in \operatorname{im}(V)$*: Whenever $m, n \ge 2$, the augmented matrix
     $V \in \mathbb{R}^{(2mn - m - n + 1) \times mn}$ has strictly more rows than columns, so
     $\ker(B) = \ker(V^t)$ is nontrivial (spanned by signed $4$-cycles of grid edges). Without
     restricting $x$ to $\operatorname{im}(V)$ (equivalently $x_- \in \operatorname{im}(D)$), an
     unconstrained vector $x = Vu + c$ with $c \in \ker(V^t) \setminus \{0\}$ preserves $Bx = u$
     while strictly reducing $\Vert x_-\Vert_1$ below $\Vert Du\Vert_1$. Thus the equivalence
     between $\min_u f(u) + \rho \Vert Du\Vert_1$ and $\min_x f(Bx) + \rho \Vert x_-\Vert_1$ holds
     over $x \in \operatorname{im}(V)$ rather than unconditionally over all
     $x \in \mathbb{R}^{2mn - m - n + 1}$.
  2. *Invertibility of $B_{\bar{\mathcal{Z}}}^t d^2 f(Bx) B_{\bar{\mathcal{Z}}}$*: Since
     $B \in \mathbb{R}^{mn \times (2mn - m - n + 1)}$ has $mn$ rows, the submatrix
     $B_{\bar{\mathcal{Z}}}$ has rank at most $mn$; hence
     $B_{\bar{\mathcal{Z}}}^t d^2 f(Bx) B_{\bar{\mathcal{Z}}}$ is necessarily singular whenever
     $\lvert\bar{\mathcal{Z}}\rvert > mn$ (for example along segments where fewer than
     $2mn - m - n + 1 - mn = (m-1)(n-1)$ differences vanish), and the inverse formula in
     Eq. (24) requires $\lvert\bar{\mathcal{Z}}\rvert \le mn$ and linear
     independence of the columns of $B_{\bar{\mathcal{Z}}}$ (as well as keeping the unpenalized last
     coordinate in $\bar{\mathcal{Z}}$).
- **Counterexamples (`erratum5a_tv_reparam_unconstrained_counterexample` and `erratum5b_lassoReducedHessian_singular_when_Z_empty`)**:
  1. On a $2 \times 2$ grid ($m = n = 2$) with quadratic ROF loss
     $f(u) = \tfrac{1}{2}\Vert u - u_0\Vert_2^2$ for $u_0 = \bigl(\begin{smallmatrix} 0 & 1 \\ -1 & -2 \end{smallmatrix}\bigr)$
     and any $\rho > 0$, adding a $2 \times 2$ cycle vector $c \in \ker(V^t)$ to $Vu_0$ gives $x_0$
     with $Bx_0 = u_0$ and $f(Bx_0) + \rho\Vert (x_0)_-\Vert_1 = 4\rho < 6\rho = f(u_0) + \rho\Vert Du_0\Vert_1$,
     so $Vu^*$ is never an unconstrained minimizer of $f(Bx) + \rho\Vert x_-\Vert_1$.
  2. On a $2 \times 2$ grid with $\mathcal{Z} = \emptyset$, $\lvert\bar{\mathcal{Z}}\rvert = 5 > 4 = mn$,
     so $B_{\bar{\mathcal{Z}}}^t H B_{\bar{\mathcal{Z}}}$ is singular for every $4 \times 4$ Hessian $H$.
- **Formalization**: `Papers/arxiv_1201_3593/ExamplesDenoising.lean` and
  `Papers/arxiv_1201_3593/ExamplesDenoisingODE.lean` formalize the exact reparameterization
  equivalence on `Set.range (tvAugMatrix m n).mulVecLin`
  (`denoiseAnisoObj_isMinOn_iff_tvLassoObj_range`) and the segment path ODE
  (`hasDerivAt_lassoDirections_of_stationarity` and `denoiseConvProgram_hasDerivAt_ode`) under
  invertibility of `lassoReducedHessian` with the unpenalized last coordinate in `LassoFreeIdx Z`.

## Source & Attribution

- **Title**: *Path Following in the Exact Penalty Method of Convex Programming*
- **Author(s)**: Hua Zhou, Kenneth Lange
- **Copyright**: Copyright © 2012 Hua Zhou, Kenneth Lange (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1201.3593 (`arXiv:1201.3593v1` / `arXiv:1201.3593`); arXiv math.NA (2012-01-17)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Shared Mathematical Library (`PaperLib/`)

| Module | Contents |
|:--- |:--- |
| `PaperLib/Optimization/GeometricProgramming/Coercivity.lean` | Posynomial exponential transform $y \mapsto p(\exp y)$, gradient and Hessian formulas, strict convexity equivalence with exponent span $\mathbb{R}^n$, and coercivity equivalence with $0 \in \operatorname{int}(\operatorname{conv}\{\alpha_k\})$ via Gordan's theorem (Proposition 4.5). |

### Paper Formalization (`Papers/arxiv-1201.3593/`)

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| `ExactPenalty.lean` | Section 2 | Exact penalty surrogate $\mathcal{E}_\rho(x)$, Lagrangian saddle-point equivalence under Slater's condition and $\rho > \max_i \lvert\lambda_i\rvert \vee \max_j \omega_j$ (Proposition 2.1), and monotonicity, strict convexity equivalence, and coercivity propagation (Proposition 2.2). |
| `PathStationarity.lean` | Section 3 | Subdifferential first-order stationarity characterization of minimizers of $\mathcal{E}_\rho$ and uniqueness under strict convexity (Proposition 3.1). |
| `PathAlgorithm.lean` | Section 3 | Existence, uniqueness, and continuity of the solution path $x(\rho)$ on $\mathbb{R}_{\ge 0}$ / $(0, \infty)$ and local continuity of Lagrange multipliers under active gradient linear independence (Proposition 3.2). |
| `PathSystem.lean` | Section 3 | Augmented stationarity map $k(x, \lambda, \omega, \rho) = 0$, Jacobian block structure, and nonsingularity under second-order positive definiteness and active gradient linear independence. |
| `PathODESpecializations.lean` | Section 3 | Specializations of the path ODE to quadratic programs, affine-constrained convex programs, $2 \times 2$ saddle-point block inversion, and null-space reparameterization $x = w + Y y$. |
| `PathODE.lean` | Section 3 | Implicit function theorem smoothness and the path-following ODE $\frac{d}{d\rho}(x, \lambda, \omega) = -(\partial_{x,\lambda,\omega} k)^{-1} \partial_\rho k$ on open intervals with constant active sets (Proposition 3.3). |
| `ExamplesPart1.lean` | Section 4 (Example 4.1) | Saddle-point path ODE helpers and half-disk Euclidean projection across all five regions, initial point $(-1, 2)^t$ and constrained solution $(0, 1)^t$. |
| `ExamplesNNLS.lean` | Section 4 (Example 4.2) | Nonnegative matrix factorization, alternating nonnegative least squares updates, and piecewise linearity of the NNLS exact penalty path. |
| `ExamplesQCQPGP.lean` | Section 4 (Examples 4.3–4.4, Proposition 4.5) | Quadratically constrained quadratic programming and 3-disk example with $x(0) = (1, 1.5)^t$ (Example 4.3); geometric programming in exponential coordinates, specialization of Proposition 4.5, and 2-variable GP example with $x(0) = (6^{1/5}, 6^{1/5})^t$ (Example 4.4). |
| `SDPDuplication.lean` | Section 4 (Example 4.6) | Lower-triangular vectorization $\mathrm{v}(X)$ and duplication matrix $D$ identities $\mathrm{vec}(X) = D\,\mathrm{v}(X)$ and $\Vert X\Vert_{\mathrm{F}}^2 = \mathrm{v}(X)^t D^t D\,\mathrm{v}(X)$. |
| `SDPHadamard.lean` | Section 4 (Example 4.6) | Convexity of $-\nu_1(X)$ and first and second partial derivatives of a simple minimum eigenvalue $\nu_1(X)$ on real symmetric matrices. |
| `SDPRegularized.lean` | Section 4 (Example 4.6) | Frobenius-regularized SDP surrogate $\operatorname{tr}(CX) + \frac{\varepsilon(\rho)}{2}\Vert X\Vert_{\mathrm{F}}^2$, initial point $X(0) = -\varepsilon(0)^{-1} C$, and primal solution-path continuity. |
| `ExamplesPart2.lean` | Section 4 (Example 4.6) | Repaired lower-triangular regularized SDP path ODE with violated-regime Hessian term $-\rho\, d^2\nu_1(x)\, 1_{\{\nu_1(X) < 0\}}$ and verification of the $2 \times 2$ toy instance with constrained solution $\bigl(\begin{smallmatrix} 1 & -\sqrt{2} \\ -\sqrt{2} & 2 \end{smallmatrix}\bigr)$. |
| `ExamplesDenoising.lean` | Section 4 (Example 4.7) | Isotropic ROF and anisotropic $\ell_1$ total variation image denoising, finite-difference matrix $D$, augmented matrix $V$, sparsity bound $5mn - 2m - 2n$, bandwidth $\min\{m,n\}$, pseudoinverse $B = (V^t V)^{-1} V^t$, subspace-constrained Lasso equivalence on $\operatorname{im}(V)$, and initial threshold $\rho_{\max}$. |
| `ExamplesDenoisingODE.lean` | Section 4 (Example 4.7) | Free active-set index structure `LassoFreeIdx`, reduced Hessian $B_{\bar{\mathcal{Z}}}^t H B_{\bar{\mathcal{Z}}}$, active-set Lasso ODE, and local $C^1$ denoising path ODE via `solutionPath_hasDerivAt_ode`. |
| `ErrataCounterexamples.lean` | All sections | Machine-checked counterexamples on canonical carriers for the five compiled-source discrepancies documented in `## Formalization Notes`. |

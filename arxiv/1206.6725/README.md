# Formalization of *A Note on the Norm and Spectrum of a Foguel Operator* (`arXiv:1206.6725`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Mrinal Raghupathi's paper *"A Note on the Norm and Spectrum of a Foguel Operator"* (`arXiv:1206.6725`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement hypotheses and display-formula notes identified while formalizing Mrinal Raghupathi, *"A Note on the Norm and Spectrum of a Foguel Operator"* (`arXiv:1206.6725`, `main.tex`).

### 1. Unit-Supremum Hypothesis $\|p\|_\infty \le 1$ in Corollary 4 (`main.tex:268-276`)

- **Source statement**: Corollary 4 (`main.tex:268-276`) states that for every polynomial $p(z) = a_0 + a_1 z + \cdots + a_m z^m$, contraction $A$, and $R = \begin{bmatrix} A^* & T \\ 0 & A \end{bmatrix}$,
  $$\|p(R)\| \le \frac{\|\tilde{p}'\|_\infty \|T\| + \sqrt{\|\tilde{p}'\|_\infty^2 \|T\|^2 + 4}}{2},$$
  without explicitly stating $\|p\|_\infty := \sup_{z \in \mathbb{D}} |p(z)| \le 1$ in the theorem statement, although the proof immediately begins with *"First note that we can assume that $\|p\|_\infty \le 1$"* (`main.tex:279`).
- **Counterexample without $\|p\|_\infty \le 1$**: On $H = \mathbb{C}$, take $p(z) = 2$, $A = 0$, and $T = 0$. Then $\|p(R)\| = \|2 I\| = 2$, whereas $\tilde{p}' = 0$ so the right-hand side evaluates to $\frac{0 + \sqrt{0 + 4}}{2} = 1 < 2$.
- **Formalization**: `Papers.arxiv_1206_6725.opNorm_aeval_contractionFoguelOp_le` includes the hypothesis `unitDiskSup p ≤ 1`, while `opNorm_aeval_contractionFoguelOp_le_unnormalized` establishes the homogeneous bound
  $$\|p(R)\| \le \frac{\|\tilde{p}'\|_\infty \|T\| + \sqrt{\|\tilde{p}'\|_\infty^2 \|T\|^2 + 4 \|p\|_\infty^2}}{2}$$
  for arbitrary $p \in \mathbb{C}[X]$. The counterexample is formalized in `Papers.arxiv_1206_6725.exists_counterexample_corollary_without_unit_bound`.

### 2. Nontriviality $H \neq \{0\}$ in Theorem 1's Norm Identity (`main.tex:119-126`)

- **Source statement**: Theorem 1 (`\label{mainthm}`, `main.tex:119-126`) states $\|R_T\| = \frac{\|T\| + \sqrt{\|T\|^2 + 4}}{2}$ for any Hilbert space $H$ and isometry $V \in B(H)$, using $\|R_T\| \ge \|V\| = 1$ in the proof (`main.tex:206`).
- **Counterexample for $H = \{0\}$**: When $H = \{0\}$, the zero map $V = 0$ is trivially an isometry and $R_T = 0$ has $\|R_T\| = 0$, whereas $\frac{\|T\| + \sqrt{\|T\|^2 + 4}}{2} = 1 \neq 0$.
- **Formalization**: `Papers.arxiv_1206_6725.opNorm_foguelOp_eq` and `Papers.arxiv_1206_6725.opNorm_foguelOp_eq_via_schurPositivity` include the typeclass hypothesis `[Nontrivial H]`. The zero-space counterexample is formalized in `Papers.arxiv_1206_6725.exists_counterexample_foguelOp_norm_subsingleton`.

### 3. Proof-Level Display Notes (Statements Unaffected)

- **Block inverse entries in Theorem 1 (`main.tex:170, 184`)**: In `eq4` (`main.tex:170`), the scalar coefficient in front of $(T T^* - \lambda^{-1}(\lambda - 1)^2 I)^{-1}$ is written $\frac{\lambda}{\lambda - 1}$ instead of $\frac{\lambda - 1}{\lambda}$ (as follows from $(\lambda T T^* - (\lambda - 1)^2 I) A = (\lambda - 1) I$ on line 164). In `eq3` (`main.tex:184`), $B = (\lambda - 1)^{-1}(V T^* X - V V^*)$ solves the $V^*$-projected equation (8), whereas solving (4) when $V$ is a non-unitary isometry ($V V^* \neq I$) requires adding the orthogonal-complement term $-\lambda^{-1}(I - V V^*)$. Both corrections are incorporated in `Papers.arxiv_1206_6725.spectrum_foguelOp_comp_adjoint_iff`.
- **Sign in the Sz.-Nagy unitary dilation (`main.tex:256`)**: In `main.tex:256`, the $(2,2)$ entry of $V_A$ is written $A^*$ rather than $-A^*$. For $A = \frac{1}{2} I$ on $\mathbb{C}$, the matrix with $+A^*$ in the $(2,2)$ entry is not an isometry (`Papers.arxiv_1206_6725.exists_not_isometry_szNagy_plus_sign`). Using the standard Halmos–Sz.-Nagy unitary dilation $V_A = \begin{bmatrix} A & (I - A A^*)^{1/2} \\ (I - A^* A)^{1/2} & -A^* \end{bmatrix}$ and placing $T$ in the $(1,1)$ entry of $\tilde{T}$ compresses $W = \begin{bmatrix} V_A^* & \tilde{T} \\ 0 & V_A \end{bmatrix}$ onto the first and third summands to recover $R = \begin{bmatrix} A^* & T \\ 0 & A \end{bmatrix}$ (`Papers.arxiv_1206_6725.compression_foguelOp_szNagyUnitaryDilation`).

## Source & Attribution

- **Title**: *A Note on the Norm and Spectrum of a Foguel Operator*
- **Author(s)**: Mrinal Raghupathi
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1206.6725 (`arXiv:1206.6725v1`); arXiv math.FA (2012)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalized Results

All theorems, propositions, corollaries, and both independent proofs (algebraic spectral inversion in Section 2 and Schur-complement positivity in Section 3) of the source preprint are formalized in the namespace `Papers.arxiv_1206_6725`:

1. **Definitions & Preliminaries (`Papers/arxiv_1206_6725/Basic.lean`)**:
   - `foguelOp V T`: the $2 \times 2$ block operator $\begin{bmatrix} V^* & T \\ 0 & V \end{bmatrix}$ on the $L^2$ direct sum `WithLp 2 (H × H)` over any `RCLike` scalar field $\mathbb{K}$ (`ℝ` or `ℂ`).
   - `foguelNormBound t`: the closed-form function $\frac{t + \sqrt{t^2 + 4}}{2}$ and its quadratic characterization.
   - `isUnit_of_comp_eq_one_of_isSelfAdjoint`: right-invertibility implies invertibility for self-adjoint operators.
   - `opNorm_sq_mem_spectrum_self_comp_adjoint`: $\|M\|^2 \in \operatorname{spec}(M M^*)$ on any nontrivial Hilbert space.
   - `exists_nontrivial_foguelOp_nonunitary_shift`: intended-domain witness on $\ell^2(\mathbb{N}, \mathbb{C})$ using the unilateral shift $V$ and $T = I$.

2. **Spectrum, Norm, and Boundary Invertibility (`Papers/arxiv_1206_6725/SpectrumNorm.lean`)**:
   - `spectrum_foguelOp_comp_adjoint_iff` (Theorem 1, spectral part): for an isometry $V$ and $\lambda > 0$ with $\lambda \neq 1$, $\lambda \in \operatorname{spec}(R_T R_T^*)$ if and only if $\lambda^{-1}(\lambda - 1)^2 \in \operatorname{spec}(T T^*)$.
   - `opNorm_foguelOp_eq` (Theorem 1, norm part): on any nontrivial Hilbert space, $\|R_T\| = \frac{\|T\| + \sqrt{\|T\|^2 + 4}}{2}$ for every isometry $V$.
   - `isUnit_foguelOp_comp_adjoint_iff` & `isUnit_foguelOp_comp_adjoint_sub_one_iff` (Proposition 2): $R_T R_T^*$ is invertible if and only if $V$ is unitary, and $R_T R_T^* - I$ is invertible if and only if $T$ is invertible.

3. **Contractive Dilation & Polynomial Bounds (`Papers/arxiv_1206_6725/ContractivePolynomial.lean`)**:
   - `opNorm_contractionFoguelOp_le` (Proposition 3): for a contraction $\|A\| \le 1$ and $R = \begin{bmatrix} A^* & T \\ 0 & A \end{bmatrix}$, $\|R\| \le \frac{\|T\| + \sqrt{\|T\|^2 + 4}}{2}$, proved via the Halmos–Sz.-Nagy unitary dilation of $A$.
   - `opNorm_aeval_le_unitDiskSup`: one-variable von Neumann inequality $\|p(A)\| \le \sup_{z \in \mathbb{D}} |p(z)|$ for contractions on complex Hilbert spaces.
   - `opNorm_aeval_contractionFoguelOp_le_unnormalized` & `opNorm_aeval_contractionFoguelOp_le` (Corollary 4): polynomial norm estimate $\|p(R)\| \le \frac{\|\tilde{p}'\|_\infty \|T\| + \sqrt{\|\tilde{p}'\|_\infty^2 \|T\|^2 + 4}}{2}$ under $\|p\|_\infty \le 1$ (together with the unnormalized bound for arbitrary $p \in \mathbb{C}[X]$).
   - `opNorm_foguelOp_pow_le`: power norm estimate $\|R_T^n\| \le \frac{n \|T\| + \sqrt{n^2 \|T\|^2 + 4}}{2}$ for $n \ge 1$.

4. **Schur-Complement Positivity Proof (`Papers/arxiv_1206_6725/SchurPositivity.lean`)**:
   - `isPositive_blockOp_iff_opSchurComplement22`: for $Q > 0$, $\begin{bmatrix} P & X \\ X^* & Q \end{bmatrix} \ge 0$ if and only if $P - X Q^{-1} X^* \ge 0$.
   - `opNorm_eq_sInf_isStrictlyPositive_sq_sub`: $\|T\| = \inf \{M > 0 : M^2 I - T T^* > 0\}$.
   - `hasSum_neumann_isometry_proj` & `comp_adjoint_comp_ringInverse_sub_self_comp_adjoint`: Neumann-series expansion of $(M^2 I - V V^*)^{-1}$ for $M > 1$ and the identity $T V^* (M^2 I - V V^*)^{-1} V T^* = (M^2 - 1)^{-1} T T^*$.
   - `opNorm_foguelOp_eq_via_schurPositivity`: second, positivity-based proof of $\|R_T\| = \frac{\|T\| + \sqrt{\|T\|^2 + 4}}{2}$.

See `## Formalization Notes` for minor statement hypotheses and proof-formula notes relative to `main.tex`.

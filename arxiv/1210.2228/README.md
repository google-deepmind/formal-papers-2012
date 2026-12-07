# Formalization of `arXiv:1210.2228v1` (Yamaleev, 2012)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled LaTeX source
`main.tex` (`arXiv:1210.2228v1`, *"Summation formula for
solutions of Riccati-Abel equation"* by Robert M. Yamaleev) during formalization. Each entry
cites the exact source location, provides a compiling Lean 4 counterexample satisfying all
standing hypotheses of that section, and identifies the amended statement formalized in
`Papers/arxiv_1210_2228/`.

---

### 1. `(2, 2)` entry of the $2 \times 2$ companion matrix — Section 2.3, Eqs. (2.12)–(2.13)

- **Source location**: `main.tex`, lines 242–251 (`arXiv:1210.2228v1`).
- **Printed claim**: The generator matrix is printed in Eq. (2.12) as
  $E = \begin{pmatrix} 0 & -a_0 \\ 1 & a_1 / 2 \end{pmatrix}$ and claimed in Eq. (2.13) to obey
  $E^2 - a_1 E + a_0 I = 0$.
- **Note**: For $a_1 \ne 0$, the matrix with $(2, 2)$ entry $a_1 / 2$ has characteristic
  polynomial $x^2 - (a_1 / 2) x + a_0$ rather than $x^2 - a_1 x + a_0$, so it fails
  $E^2 - a_1 E + a_0 I = 0$.
- **Counterexample**: `Papers.arxiv_1210_2228.paperMatrix2_erratum_witness` in
  `Papers/arxiv_1210_2228/OrdinaryRiccati.lean` evaluates `paperMatrix2 (1 : ℝ) 2` at
  $(a_0, a_1) = (1, 2)$ over $\mathbb{R}$ and proves
  $E_{\mathrm{printed}}^2 - 2 E_{\mathrm{printed}} + I \ne 0$.
- **Formalization**: Using the Frobenius companion matrix `companion2 a₀ a₁` with $(2, 2)$ entry $a_1$
  (matching Eq. 2.16 and the $3 \times 3$ companion matrix in Eq. 4.2),
  `companion2_sq_sub_add` proves $E^2 - a_1 E + a_0 I = 0$ identically over any commutative ring.

---

### 2. Sign in the separated cubic quadrature — Section 3.1, Eq. (3.2)

- **Source location**: `main.tex`, lines 328–330 (`arXiv:1210.2228v1`).
- **Printed claim**: From $u^3 - a_2 u^2 + a_1 u - a_0 = du/d\phi$ (Eq. 3.1), Eq. (3.2) writes
  $\int_w^u \frac{dx}{x^3 - a_2 x^2 + a_1 x - a_0} = \phi(w) - \phi(u)$.
- **Note**: Substituting $x = u(\phi)$ with $u(\phi_1) = w$ and $u(\phi_2) = u$ yields
  $\phi_2 - \phi_1$ (the sign used later in Eq. 3.6, `main.tex:356`), not $\phi_1 - \phi_2$.
- **Counterexample**: `Papers.arxiv_1210_2228.erratum_3_2_counterexample` in
  `Papers/arxiv_1210_2228/PolynomialSemigroup.lean` takes $(a_0, a_1, a_2) = (0, 0, 0)$ and the
  explicit solution $u_{\mathrm{fn}}(t) = (-2t)^{-1/2}$ on $[-2, -1/2]$, showing
  $u_{\mathrm{fn}}'(t) = u_{\mathrm{fn}}(t)^3 \ne 0$ and
  $\int_{u_{\mathrm{fn}}(-2)}^{u_{\mathrm{fn}}(-1/2)} x^{-3}\,dx = 3/2 \ne (-2) - (-1/2) = -3/2$.
- **Formalization**: `riccatiAbel_integral_eq_sub` proves
  $\int_{u_{\mathrm{fn}}(\phi_1)}^{u_{\mathrm{fn}}(\phi_2)} (x^3 - a_2 x^2 + a_1 x - a_0)^{-1}\,dx = \phi_2 - \phi_1$.

---

### 3. Fourth-power reduction and summation coefficients — Section 3.3, Theorem 3.3 & Eqs. (3.17)–(3.20)

- **Source location**: `main.tex`, lines 512–557 (`arXiv:1210.2228v1`).
- **Printed claim**: On roots of $x^3 - a_2 x^2 + a_1 x - a_0 = 0$, the proof of Theorem 3.3 writes
  $x^4 = (3 a_2^2 - a_1) x^2 + (a_0 - a_1 a_2) x + a_2 a_0$ (`main.tex:539`) and consequently states
  Eq. (3.20) (`main.tex:547`) and Theorem 3.3 / Eq. (3.17) (`main.tex:521-522`) with denominator
  $A_{\mathrm{printed}} = (3 a_2^2 - a_1) + a_2 (v + t) + (s + u + t v)$ and $x$-numerator
  $B_{\mathrm{printed}} = (a_0 - 2 a_2 a_1) - a_1 (v + t) + (t u + s v)$.
- **Note**: Multiplying $x^3 = a_2 x^2 - a_1 x + a_0$ by $x$ gives
  $x^4 = (a_2^2 - a_1) x^2 + (a_0 - a_1 a_2) x + a_2 a_0$, so the correct coefficients are
  $a_2^2 - a_1$ (without the factor $3$) and $a_0 - a_1 a_2$ (without the factor $2$). The printed
  expressions disagree with the quadratic root-ratio product whenever $a_2 \ne 0$ (and $a_1 a_2 \ne 0$).
- **Counterexample**: `Papers.arxiv_1210_2228.erratum_3_3_counterexample` in
  `Papers/arxiv_1210_2228/PolynomialSemigroup.lean` takes $(a_0, a_1, a_2) = (6, 11, 6)$ over
  $\mathbb{Q}$ with distinct cubic roots $x_1 = 1, x_2 = 2, x_3 = 3$ and pairs
  $(t, s) = (v, u) = (0, 0)$ (so `riccatiAbelDenom` $= 25 \ne 0$): the cross-ratio product equals
  $1/81$, whereas `paperRiccatiAbelAdd` gives $7/531 \ne 1/81$.
- **Formalization**: `cubic_root_pow_four`, `riccatiAbelDenom`, `riccatiAbelNumR`, `riccatiAbelNumW`,
  `riccatiAbelAdd`, and `theorem_3_3_riccatiAbel_summation` replace $3 a_2^2 - a_1$ by
  $a_2^2 - a_1$ and $a_0 - 2 a_2 a_1$ by $a_0 - a_1 a_2$ (matching Eqs. 4.9–4.10 in Section 4).

---

### 4. `(3, 3)` entry of the $\partial/\partial \phi_1$ matrix — Section 4, Eq. (4.4)

- **Source location**: `main.tex`, lines 597–612 (`arXiv:1210.2228v1`).
- **Printed claim**: The matrix governing $\frac{\partial}{\partial \phi_1}(g_0, g_1, g_2)^T$ in
  Eq. (4.4) prints $(3, 3)$ entry $a_1$, yielding $\partial g_2 / \partial \phi_1 = g_1 + a_1 g_2$.
- **Note**: Differentiating $\exp(E \phi_1 + E^2 \phi_2)$ with respect to $\phi_1$ multiplies
  on the left by $E$ (Eq. 4.2, `main.tex:579-584`), whose $(3, 3)$ entry is $a_2$, so the true
  identity is $\partial g_2 / \partial \phi_1 = g_1 + a_2 g_2$ (and indeed this $a_2$ term is what
  produces $g_0 + a_2 g_1$ in Eq. 4.22, `main.tex:802`).
- **Counterexample**: `Papers.arxiv_1210_2228.erratum_4_4_counterexample` in
  `Papers/arxiv_1210_2228/CubicAlgebraDefs.lean` evaluates $(a_0, a_1, a_2) = (0, 0, 1)$ at
  $(\phi_1, \phi_2) = (1, 0)$ over $\mathbb{R}$, proving $g_1 = 1$, $g_2 = e - 2 > 0$, and
  $\partial g_2 / \partial \phi_1 |_{(1,0)} = e - 1 \ne 1 = g_1 + 0 \cdot g_2$.
- **Formalization**: `hasFDerivAt_genTrig3₂` and `hasDerivAt_genTrig3₂_fst` establish
  $\partial g_2 / \partial \phi_1 = g_1 + a_2 g_2$.

---

### 5. Sign in the Vieta relation for $g_1 / g_2$ — Section 4 (`main.tex:763`)

- **Source location**: `main.tex`, lines 748–764 (`arXiv:1210.2228v1`).
- **Printed claim**: For the quadratic $g_0 + y g_1 + y^2 g_2 = 0$ (Eq. 4.17) with roots $u, v$, the
  unnumbered display at line 763 writes $\frac{g_0}{g_2} = u v$ and $\frac{g_1}{g_2} = u + v$.
- **Note**: Expanding $g_2 (y - u)(y - v) = g_2 y^2 - g_2 (u + v) y + g_2 u v$ gives
  $g_1 / g_2 = -(u + v)$ (matching $t = -(u + v)$ in Eq. 3.15, `main.tex:497`), not $u + v$.
- **Counterexample**: `Papers.arxiv_1210_2228.erratum_vieta_sign_counterexample` in
  `Papers/arxiv_1210_2228/CubicAlgebraLocus.lean` evaluates the nilpotent case
  $(a_0, a_1, a_2) = (0, 0, 0)$ at $(\phi_1, \phi_2) = (-3/2, -5/8)$ over $\mathbb{R}$, giving
  $g_0 = 1$, $g_1 = -3/2$, $g_2 = 1/2$, roots $u = 1$ and $v = 2$, and
  $g_1 / g_2 = -3 = -(1 + 2) \ne 1 + 2$.
- **Formalization**: `genTrig3_vieta_relations` and `genTrig3_vieta_factor_of_roots` prove
  `sg3 = u * v` and `tg3 = -(u + v)`.

---

### 6. Linear term in the locus ODE — Section 4, Eq. (4.24)

- **Source location**: `main.tex`, lines 821–825 (`arXiv:1210.2228v1`).
- **Printed claim**: Setting $u(\phi_2) = -g_0(\phi_1(\phi_2), \phi_2) / g_1(\phi_1(\phi_2), \phi_2)$
  along $g_2(\phi_1(\phi_2), \phi_2) = 0$ in Eq. (4.23), Eq. (4.24) prints
  $\frac{du}{d\phi_2} = -a_0 + a_1 u^2 + u^3 - a_2 u^2$.
- **Note**: Substituting $u = -g_0 / g_1$ into Eq. (4.23) gives
  $-(a_0 + a_1 (-u) + (-u)^3 + a_2 (-u)^2) = u^3 - a_2 u^2 + a_1 u - a_0$, so the term
  $a_1 u^2$ has a spurious exponent $2$ on $u$ (contrast Eq. 3.1, `main.tex:325`).
- **Counterexample**: `Papers.arxiv_1210_2228.erratum_4_24_counterexample` in
  `Papers/arxiv_1210_2228/CubicAlgebraLocus.lean` constructs the explicit distinct-root locus
  solution for $(a_0, a_1, a_2) = (0, -1, 0)$ with $\phi_1(t) = \operatorname{arcosh}(e^{-t})$ on
  $(-\infty, 0)$, and proves at $s = -\log 2$ that $u(s) = -2 / \sqrt{3}$ satisfies
  $u'(s) = u(s)^3 - u(s) \ne -0 + (-1) u(s)^2 + u(s)^3 - 0 \cdot u(s)^2$.
- **Formalization**: `locus_riccatiAbel_ode` proves `HasDerivAt u (u φ₂ ^ 3 - a₂ * u φ₂ ^ 2 + a₁ * u φ₂ - a₀) φ₂`.

## Source & Attribution

- **Title**: *Summation formula for solutions of Riccati-Abel equation*
- **Author(s)**: Robert M. Yamaleev
- **Copyright**: Copyright © 2012 Robert M. Yamaleev (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1210.2228 (`arXiv:1210.2228v1`); arXiv math-ph (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas,
propositions, theorems, and proofs of Robert M. Yamaleev, *"Summation formula for solutions of
Riccati-Abel equation"* (`arXiv:1210.2228v1`), strictly inside `namespace Papers.arxiv_1210_2228`,
verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### Mathematical Scope Notes

- **Canonical shared carriers**: Characteristic companion matrices use `Matrix.companion`
  (`PaperLib.Algebra.HypergeometricGroupsDynamics.CompanionMatrix`), hyperbolic cotangents
  use `Real.coth` / `Complex.coth` (`PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent`),
  Vandermonde determinants connect to `Matrix.vandermonde` (`Mathlib.LinearAlgebra.Vandermonde`),
  and matrix exponentials use `NormedSpace.exp` (`Mathlib` / `TauCeti`).
- **Explicit branch, domain, and nondegeneracy hypotheses**: Real fractional-power invariants
  (Section 3.1, Eqs. 3.8–3.10) and logarithmic quadratures (Eqs. 2.5, 3.6) are formalized under
  explicit non-pole / positivity guards avoiding multi-valued real powers and negative logarithms,
  paired with unguarded `[Field K]` / `[RCLike 𝕜]` algebraic and exponential counterparts
  (`riccatiAbel_logDeriv_identity`, `exp_vandermonde_eq_genTrig3_complex`). Corollary 3.2
  explicitly carries the nonvanishing degree-`n` remainder coefficient hypothesis
  `((P_a * P_b) %ₘ F).coeff n ≠ 0` (whose necessity is shown by `cor3_2_degenerate_coeff_zero`),
  and generalizes cleanly without requiring `P_a, P_b` themselves to be monic of degree `n`.
- **Formalization notes & minor typographical notes**: Six substantive formula discrepancies in
  `arXiv:1210.2228v1` are amended in the main statements and witnessed by compiling Lean
  counterexamples in `## Formalization Notes`. Four localized typographical misprints in
  intermediate displays are also corrected silently in the formalization: `1/(2m)` for `1/m₁₂` in
  Eq. (2.9) (`main.tex:208`), `m₂₁` for `m₁₃` in Eq. (3.12) (`main.tex:458-461`), `r₀ = f₀ / r₂`
  in Eq. (4.8) (`main.tex:668`, defined accurately on `main.tex:685`), and a missing `m₂₃` factor
  in the second exponential of Eq. (4.14) (`main.tex:722`). The qualitative order-$n$ discussion in
  the paper's Concluding Remarks (`main.tex:828-847`) makes no formal theorem claim.

---

## Module Map

| File | Paper Coverage | Main Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_1210_2228.lean](Papers/arxiv_1210_2228/) | Umbrella export | Public imports of all five formalization modules |
| [Basic.lean](Papers/arxiv_1210_2228/Basic.lean) | Shared Eqs. (2.3), (2.14)–(2.15), (3.4)–(3.5), (4.1)–(4.3), (4.11) | `riccatiPoly`, `riccatiAbelPoly`, `vandermondeCubic`, `vandermondeCubic_eq_det_vandermonde`, `aeval_companion_eq_sum_col`, `exp_aeval_companion_eq_sum_col`, `sum_exp_aeval_companion_mul_root_pow`, `hasDerivAt_exp_smul_apply`, `hasFDerivAt_exp_commute_combo_apply` |
| [OrdinaryRiccati.lean](Papers/arxiv_1210_2228/OrdinaryRiccati.lean) | Section 1 (Eqs. 1.3–1.4); Section 2 (Eqs. 2.1–2.22) | `abel_ode_iff`, `abel_deriv_of_inv_sub`, `riccati_partial_fraction`, `intervalIntegral_riccati`, `intervalIntegral_riccati_of_pos`, `riccati_ode_invariant_hasDerivAt`, `riccati_ode_of_exp_ratio`, `riccati_coth_coeff`, `riccati_eq_coth_diff`, `riccati_coth_coeff_complex`, `riccati_eq_coth_diff_complex`, `riccati_cross_ratio_mul_iff`, `riccati_solution_add`, `riccati_exp_ratio_add`, `companion2`, `companion2_sq_sub_add`, `paperMatrix2_erratum_witness`, `genTrig2₀`, `genTrig2₁`, `exp_companion2_euler`, `exp_root_eq_genTrig2`, `hasDerivAt_genTrig2₁`, `hasDerivAt_genTrig2₀`, `exp_diff_eq_ratio_genTrig2`, `exp_diff_eq_ratio_genTrig2_div`, `hasDerivAt_genTrig2_ratio`, `hasDerivAt_neg_genTrig2_ratio`, `genTrig2₀_add`, `genTrig2₁_add`, `genTrig2_ratio_add`, `genTrig2_riccati_add`, `ordinaryRiccati_nonvacuity_neg_one_zero`, `ordinaryRiccati_coth_nonvacuity` |
| [PolynomialSemigroup.lean](Papers/arxiv_1210_2228/PolynomialSemigroup.lean) | Section 3 (Eqs. 3.1–3.21, Lemma 3.1, Corollary 3.2, Theorem 3.3) | `riccatiAbel_partial_fraction`, `intervalIntegral_riccatiAbel`, `riccatiAbel_integral_eq_sub`, `erratum_3_2_counterexample`, `riccatiAbel_logDeriv_identity`, `riccatiAbel_prod_rpow_eq_div_rpow`, `riccatiAbel_hasDerivAt_iff_invariant_hasDerivAt`, `riccatiAbel_real_invariant_hasDerivAt`, `riccatiAbel_invariant_eq_const_of_ode`, `riccatiAbel_ode_of_real_invariant`, `riccatiAbel_invariant_initial_zero`, `lemma_3_1_polynomial_prod_mod`, `lemma_3_1_unique`, `normalizedProdMod`, `corollary_3_2_monic_fraction_semigroup`, `cor3_2_degenerate_coeff_zero`, `vieta_ratio_eq_quad`, `cubic_root_pow_three`, `cubic_root_pow_four`, `riccatiAbelDenom`, `riccatiAbelNumR`, `riccatiAbelNumW`, `riccatiAbelAdd`, `quad_prod_mod_riccatiAbelPoly`, `theorem_3_3_riccatiAbel_summation`, `theorem_3_3_invariant_add`, `riccatiAbel_vieta_invariant`, `erratum_3_3_counterexample` |
| [CubicAlgebraDefs.lean](Papers/arxiv_1210_2228/CubicAlgebraDefs.lean) | Section 4 (Eqs. 4.1–4.10) | `companion3`, `companion3_entries`, `companion3_sq_entries`, `companion3_cubic_eq`, `commute_companion3_sq`, `genTrig3Matrix`, `genTrig3Exp`, `genTrig3₀`, `genTrig3₁`, `genTrig3₂`, `genTrig3_euler`, `genTrig3Matrix_inj`, `hasFDerivAt_genTrig3₀`, `hasFDerivAt_genTrig3₁`, `hasFDerivAt_genTrig3₂`, `hasDerivAt_genTrig3₀_fst`, `hasDerivAt_genTrig3₁_fst`, `hasDerivAt_genTrig3₂_fst`, `hasDerivAt_genTrig3₀_snd`, `hasDerivAt_genTrig3₁_snd`, `hasDerivAt_genTrig3₂_snd`, `erratum_4_4_counterexample`, `genTrig3Exp_add`, `genTrig3_add_vec`, `genTrig3_add`, `tg3`, `sg3`, `sg3_add`, `tg3_add` |
| [CubicAlgebraLocus.lean](Papers/arxiv_1210_2228/CubicAlgebraLocus.lean) | Section 4 (Eqs. 4.11–4.24) & bridge to Theorem 3.3 | `genTrig3₂_add_eq_mul_riccatiAbelDenom`, `tg3_sg3_add_eq_riccatiAbelAdd`, `exp_eigenvalue_eq_genTrig3`, `genTrig3_root_eval_ne_zero`, `exp_diff_eigenvalue_ratio`, `exp_diff_eigenvalue_ratio_tg3_sg3`, `vandermonde_exponent_elim`, `exp_vandermonde_eq_genTrig3_rpow`, `exp_vandermonde_eq_tg3_sg3_rpow`, `exp_vandermonde_eq_genTrig3_complex`, `genTrig3_vieta_relations`, `genTrig3_vieta_factor_of_roots`, `exp_diff_eq_vieta_ratio`, `exp_diff_eq_vieta_ratio_of_roots`, `vieta_invariant_eq_exp_vandermonde`, `genTrig3_nilpotent`, `erratum_vieta_sign_counterexample`, `locus_curve_hasDerivAt`, `locus_genTrig3₀_hasDerivAt`, `locus_genTrig3₁_hasDerivAt`, `locus_ratio_hasDerivAt`, `locus_riccatiAbel_ode`, `locus_nonvacuity_nilpotent`, `genTrig3_0_negOne_0`, `locus_nonvacuity_distinct_roots`, `erratum_4_24_counterexample` |

---

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_1210_2228'
lake exe axioms --module 'Papers.arxiv_1210_2228'
```

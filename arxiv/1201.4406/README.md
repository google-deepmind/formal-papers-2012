# Fundamental Solution of the Laplacian in the Hyperboloid Model of Hyperbolic Geometry

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Howard S. Cohl and Ernie G. Kalnins, *"Fundamental solution of the
Laplacian in the hyperboloid model of hyperbolic geometry"* (`arXiv:1201.4406v1`).

All declarations in `Papers.arxiv_1201_4406` and in the supporting reusable module
`PaperLib.Analysis.SpecialFunctions.AssociatedLegendre` are proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no external axiomatic
pillars. Every mathematical definition, lemma, proposition, and theorem in Sections 1–4 of
`fundhypA_arXiv.tex` (`arXiv:1201.4406v1`) is formalized in full;
six local statement notes and discrepancies discovered during verification (including the `d = 1`
parabolicity obstruction to existence in Proposition 4.1 and the Olver regularization of the
fourth radial harmonic family in Section 3.1) are accompanied by formal counterexamples or sharp
repairs documented in [Formalization Notes](#formalization-notes). The two schematic figures in Section 2
(`klein.eps.png`, `poin.eps.png`) depict stereographic projections to the Klein and Poincaré disk
models for context and introduce no separate definitions or claims.

## Source & Attribution

- **Title**: *Fundamental solution of the Laplacian in the hyperboloid model of hyperbolic geometry*
- **Author(s)**: Howard S. Cohl, Ernie G. Kalnins
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1201.4406 (`arXiv:1201.4406v1`); arXiv math-ph (2012)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| `PaperLib.Analysis.SpecialFunctions.AssociatedLegendre` | Complex associated Legendre `P_\nu^\mu`, `Q_\nu^\mu` and Gauss `₂F₁` background | `Complex.olverLegendreQ`, `Complex.associatedLegendreP`, `Complex.associatedLegendreQ`, `Complex.associatedLegendreQ_eq_ordinaryHypergeometric` |
| `Papers.arxiv_1201_4406.HyperboloidGeometry` | Section 2: Minkowski form, `H_R^d`, curvature `-1/R²`, distance, polar coordinates, Laplacian, distributional setup | `minkowskiBilinearForm`, `HyperboloidModel`, `hyperboloidDist`, `hyperboloidPolarAt`, `laplaceBeltrami_hyperboloidPolarAt`, `IsFundamentalSolutionAt`, `IsSmoothFundamentalSolution`, `paperBoostPlane_counterexample`, `repairedBoostPlane_spec`, `hyperboloidDist_unrooted_denom_counterexample` |
| `Papers.arxiv_1201_4406.RadialIntegral` | Section 3.2: radial integral `\mathcal{I}_d(\rho)`, radial ODE, antiderivatives, finite sums, asymptotics | `radialIntegral`, `radialHarmonicODE_radialIntegral`, `radialIntegral_even_eq`, `radialIntegral_odd_coth_sum_eq`, `radialIntegral_odd_sinh_sum_eq`, `radialIntegral_two`–`radialIntegral_seven`, `integrableOn_sinh_pow_mul_radialIntegral_Ioc` |
| `Papers.arxiv_1201_4406.LegendreHarmonics` | Sections 3.1–3.2: hyperspherical harmonics, degeneracy, separated harmonics, `₂F₁` and `Q_{d/2-1}^{d/2-1}` formulas, `d ∈ {2..7}` | `hypersphericalHarmonic`, `separatedHarmonic`, `radialHarmonicPPlus`, `radialHarmonicQPlus`, `radialHarmonicQMinus`, `radialHarmonicQMinus_ne_zero`, `radialIntegral_eq_gaussHypergeometric_cosh`, `radialIntegral_eq_gaussHypergeometric_euler`, `radialIntegral_eq_associatedLegendreQ`, `associatedLegendreQ_zero_zero_cosh`–`associatedLegendreQ_five_halves`, `associatedLegendreQ_two_two_paper_counterexample`, `associatedLegendreQ_five_halves_paper_counterexample` |
| `Papers.arxiv_1201_4406.FundamentalSolution` | Section 3.2: Euclidean fundamental solution (`1 ≤ d`), normalization `c₀`, Theorem 3.1 PDE/positivity/symmetry/decay (`2 ≤ d`) | `euclideanGreenAt`, `isEuclideanFundamentalSolutionAt_euclideanGreenAt`, `greenNormConst`, `tendsto_radialAnsatz_div_euclideanGreenRadial_iff`, `hyperboloidGreenKernel`, `isFundamentalSolutionAt_hyperboloidGreenKernel`, `isSmoothFundamentalSolution_hyperboloidGreenKernel` |
| `Papers.arxiv_1201_4406.CoordinateElliptic` | Section 4 (analytic setup): coordinate elliptic PDE and Schauder Dirichlet solver on `B(0,1)` | `laplaceBeltrami_eq_zero_on_of_integral_eq_zero`, `uniformlyEllipticOn_hypDivMatrix`, `exists_schauder_dirichlet_ball` |
| `Papers.arxiv_1201_4406.HarmonicExtension` | Section 4: `H¹` elliptic regularity across isolated singularities on `HypSpace m` | `exists_contMDiff_harmonic_extension_hypSpace` |
| `Papers.arxiv_1201_4406.Uniqueness` | Section 4: spherical mean value property, strong maximum/minimum principles, compact exhaustion, uniqueness (`1 ≤ d`), `d = 1` disproof | `TendstoZeroAtInfDist`, `isSmoothFundamentalSolution_add_const_ne`, `hyperboloidSphericalMean_eq_of_laplaceBeltrami_eq_zero`, `sSup_sInf_closure_eq_frontier_of_harmonic`, `eq_zero_of_laplaceBeltrami_eq_zero_of_tendstoZeroAtInfDist`, `exists_contMDiff_harmonic_extension_of_distributional`, `smoothFundamentalSolution_unique_of_tendsto_zero`, `not_exists_smoothFundamentalSolution_tendstoZeroAtInfDist_dim_one` |
| `Papers.arxiv_1201_4406.HyperboloidGreenTheorem` | Synthesis of Theorem 3.1, Proposition 4.1 (`2 ≤ d`), and joint non-vacuity | `radialIntegral_representations`, `hyperboloidGreenKernel_theorem`, `existsUnique_smoothFundamentalSolution`, `hyperboloidGreenKernel_nonvacuity_dim2_and_dim3` |

## Verification

- Package target: `lake build Papers_arxiv_1201_4406`
- Main synthesis theorems: `Papers.arxiv_1201_4406.hyperboloidGreenKernel_theorem`, `Papers.arxiv_1201_4406.existsUnique_smoothFundamentalSolution`, `Papers.arxiv_1201_4406.smoothFundamentalSolution_unique_of_tendsto_zero`, `Papers.arxiv_1201_4406.hyperboloidGreenKernel_nonvacuity_dim2_and_dim3`
- Axioms: only `propext`, `Classical.choice`, `Quot.sound` (verified under standard Lean axioms).

## Formalization Notes

Source: Howard S. Cohl and Ernie G. Kalnins, *"Fundamental solution of the Laplacian in the
hyperboloid model of hyperbolic geometry"*, `fundhypA_arXiv.tex`
(`arXiv:1201.4406v1`). All counterexample and repair theorems below are formalized under standard
Lean axioms inside `namespace Papers.arxiv_1201_4406`.

### 1. Hyperbolic Boost Sign in the `(x_0, x_1)`-Plane (Section 2)

- **Source location**: `fundhypA_arXiv.tex`, lines 339–347 (`arXiv:1201.4406v1`).
- **Discrepancy**: The unnumbered boost transformation mapping `(cosh α, sinh α, 0, …, 0)` to the
  origin `(1, 0, …, 0)` is written with `-x_1 \cosh\alpha - x_0 \sinh\alpha` for `x_1'`, which
  inverts the sign of `x_1'`. At `α = 1` on `p = (cosh 1, sinh 1, 0, …) ∈ H_1^d`, the written map
  produces `(1, -2 sinh 1 cosh 1, 0, …) ≠ (1, 0, …)`.
- **Counterexample**: `Papers.arxiv_1201_4406.paperBoostPlane_counterexample` (`HyperboloidGeometry.lean`).
- **Repair**: Using `x_1' = x_1 \cosh\alpha - x_0 \sinh\alpha` (`repairedHyperbolicBoost`) gives a
  unit-determinant Lorentz transformation preserving `[·, ·]` that maps `(cosh α, sinh α, 0, …)`
  to `(1, 0, …)` for every `α ∈ ℝ`: `Papers.arxiv_1201_4406.repairedBoostPlane_spec`.

### 2. Missing Square Roots in Distance Normalization Denominators (Section 2)

- **Source location**: `fundhypA_arXiv.tex`, eq. (2) (lines 371–375) and eq. (3) (lines 387–392)
  (`arXiv:1201.4406v1`).
- **Discrepancy**: The intermediate normalized inner-product expressions in eq. (2) and eq. (3) are
  written with unrooted denominators `(\mathbf{x}, \mathbf{x})(\mathbf{x}', \mathbf{x}')` and
  `[\mathbf{x}, \mathbf{x}][\mathbf{x}', \mathbf{x}']` rather than
  `\sqrt{(\mathbf{x}, \mathbf{x})(\mathbf{x}', \mathbf{x}')}` and
  `\sqrt{[\mathbf{x}, \mathbf{x}][\mathbf{x}', \mathbf{x}']}`. For `R ≠ 1` (for instance `R = 2`),
  the unrooted denominator evaluates to `R⁴ = 16` instead of `R² = 4`.
- **Counterexample**: `Papers.arxiv_1201_4406.hyperboloidDist_unrooted_denom_counterexample` (`HyperboloidGeometry.lean`).
- **Repair**: Inserting the square roots yields the exact identity with `(1 / R²) (\mathbf{x}, \mathbf{x}')`
  and `(1 / R²) [\mathbf{x}, \mathbf{x}']` for all `0 < R`:
  `Papers.arxiv_1201_4406.hyperboloidDist_sqrt_denom_eq`.

### 3. Sign of `2 \cosh\rho / \sinh^4\rho` in `Q_2^2(\cosh\rho)` (`d = 6`, Section 3.2)

- **Source location**: `fundhypA_arXiv.tex`, lines 1153–1154 (`arXiv:1201.4406v1`).
- **Discrepancy**: In the explicit evaluation of `\sinh^{-2}\rho\, Q_2^2(\cosh\rho)` (`d = 6`), the
  middle term is printed as `- 2 \cosh\rho / \sinh^4\rho` rather than
  `+ 2 \cosh\rho / \sinh^4\rho` (which matches the alternating series from eq. (20)
  for `k = 1, 2` multiplied by `3! / 2 = 3`).
- **Counterexample**: `Papers.arxiv_1201_4406.associatedLegendreQ_two_two_paper_counterexample` (`LegendreHarmonics.lean`, evaluated at `ρ = 1`).
- **Repair**: `Papers.arxiv_1201_4406.associatedLegendreQ_two_two` establishes
  `\sinh^{-2}\rho\, Q_2^2(\cosh\rho) = 3 \log\coth(\rho/2) + 2 \cosh\rho / \sinh^4\rho - 3 \cosh\rho / \sinh^2\rho`
  for all `0 < ρ`.

### 4. Coefficient of `\coth^5\rho` in `Q_{5/2}^{5/2}(\cosh\rho)` (`d = 7`, Section 3.2)

- **Source location**: `fundhypA_arXiv.tex`, lines 1156–1157 (`arXiv:1201.4406v1`).
- **Discrepancy**: In the explicit evaluation of `\sinh^{-5/2}\rho\, Q_{5/2}^{5/2}(\cosh\rho)` (`d = 7`),
  the leading coefficient inside the parentheses is printed as `1 / 15` instead of `1 / 5`
  (with prefactor `15 i \sqrt{\pi / 2}`, the `k = 3` term from eq. (20) has coefficient `1 / 5`
  inside the parentheses, giving `15 \cdot (1 / 5) = 3`, i.e., `3 i \sqrt{\pi / 2} = (3 / 2) i \sqrt{2 \pi}`
  before `\coth^5\rho`).
- **Counterexample**: `Papers.arxiv_1201_4406.associatedLegendreQ_five_halves_paper_counterexample` (`LegendreHarmonics.lean`, evaluated at `ρ = 1`).
- **Repair**: `Papers.arxiv_1201_4406.associatedLegendreQ_five_halves` establishes the exact
  formula with `(1 / 5) \coth^5\rho` for all `0 < ρ`.

### 5. Dimension `d = 1` Existence in Proposition 4.1 (Section 4)

- **Source location**: `fundhypA_arXiv.tex`, Proposition 4.1 (lines 1224–1240, `arXiv:1201.4406v1`).
- **Discrepancy**: Under Section 1's convention `\mathbb{N} := \{1, 2, \ldots\}` (line 191), the
  statement of Proposition 4.1 asserts existence and uniqueness of a smooth fundamental solution on
  `H_R^d` decaying to `0` at infinity without restricting `d ≥ 2` (though line 1264 immediately after
  the proof notes `for d ≥ 2`). In `d = 1`, `H_R^1` is globally isometric to `ℝ`, which is
  parabolic: every distributional fundamental solution differs from `-(R / 2) |\cdot - s_0|` by a
  1D affine function `a s + b` and therefore cannot vanish as `d(x, x') → ∞`.
- **Counterexample**: `Papers.arxiv_1201_4406.not_exists_smoothFundamentalSolution_tendstoZeroAtInfDist_dim_one`
  (derived from `Papers.arxiv_1201_4406.not_exists_fundamentalSolution_tendstoZeroAtInfDist_dim_one`,
  `Uniqueness.lean`).
- **Repair**: Uniqueness holds for all `1 ≤ d` (vacuously at `d = 1`) in
  `Papers.arxiv_1201_4406.smoothFundamentalSolution_unique_of_tendsto_zero`, and sharp
  existence-uniqueness holds for all `2 ≤ d` and `0 < R` in
  `Papers.arxiv_1201_4406.existsUnique_smoothFundamentalSolution` (`HyperboloidGreenTheorem.lean`).

### 6. Regularization of `u_{2-}^{d,l}` at Negative-Integer `ν + μ + 1` (Section 3.1)

- **Source location**: `fundhypA_arXiv.tex`, lines 616–621 (`arXiv:1201.4406v1`).
- **Note**: Section 3.1 cites Chapter 14 of Olver *et al.* (2010) and writes the fourth radial
  harmonic family as `u_{2-}^{d,l}(\cosh r) = (\sinh r)^{1 - d/2} Q_{d/2 - 1}^{-(d/2 - 1 + l)}(\cosh r)`.
  Under the unregularized definition `Q_\nu^\mu = e^{i \pi \mu} \Gamma(\nu + \mu + 1) \mathbf{Q}_\nu^\mu`
  used in Section 3.2 (line 1114), the parameter `\nu + \mu + 1 = 1 - l` is a non-positive integer
  for every `l \ge 1`, hitting a pole of `\Gamma`.
- **Formalization choice**: `Papers.arxiv_1201_4406.radialHarmonicQMinus` (`LegendreHarmonics.lean`)
  uses Olver's regularized function `Complex.olverLegendreQ` (`\mathbf{Q}_{d/2 - 1}^{-(d/2 - 1 + l)}`),
  which is smooth on `(0, \infty)` (`contDiffOn_radialHarmonicQMinus`), solves the same radial
  harmonic ODE (`satisfiesRadialHarmonicODE_radialHarmonicQMinus`), and is strictly nonzero for
  every `d \ge 1`, `l \ge 0`, and `r > 0` (`radialHarmonicQMinus_ne_zero`).

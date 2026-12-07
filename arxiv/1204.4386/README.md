# Heat Conduction: Hyperbolic Self-Similar Shock-Waves in Solids

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Imre Ferenc Barna and Robert Kersner, *"Heat conduction: hyperbolic self-similar shock-waves in solids"*, `arXiv:1204.4386v1` (2012).

## Formalization Notes

The notes below record five mathematical statement and display discrepancies identified while formalizing the compiled LaTeX source `choi.tex` of Imre Ferenc Barna and Robert Kersner, *"Heat conduction: hyperbolic self-similar shock-waves in solids"*, `arXiv:1204.4386v1` (2012-04-19; DOI: `10.4172/1736-4337.S2-010`). Each item cites the exact compiled location in `arXiv:1204.4386v1`, explains the mathematical discrepancy under the paper's standing assumptions ($\omega > -1$, $\kappa_0, \tau_0, c_0 > 0$, $r, t > 0$, $T > 0$), points to a compiling Lean counterexample on positive solutions/profiles, and states the sharp amended theorem proved in `namespace Papers.arxiv_1204_4386`.

---

### 1. Omitted Minus Sign in the Self-Similar Heat-Flux Display (`choi.tex`, line 213, Eq. (14))

- **Source location (`arXiv:1204.4386v1`)**: `choi.tex`, lines 211–214 (unlabelled display Eq. (14), cited as `eq. (14)` on line 265).
- **Note**: Substituting $\delta = \frac{2\omega + 3}{2(\omega + 1)}$ and $\beta = \frac{1}{2(\omega + 1)}$ (lines 187–188) into the self-similar ansatz $q = t^{-\delta} g(\eta)$ (Eq. (9), line 173) gives
  $$q(r, t) = t^{-\frac{2\omega + 3}{2(\omega + 1)}} g\!\left(\frac{r}{t^{\frac{1}{2(\omega + 1)}}}\right),$$
  whereas line 213 displays a positive time exponent $t^{\frac{2\omega + 3}{2(\omega + 1)}}$ while writing the negative exponent $t^{\frac{-1}{\omega + 1}}$ on $T$. Because $\omega > -1$ implies $\delta(\omega) > 0$, the positive-exponent expression grows in time rather than decaying and disagrees with `selfSimFlux` whenever $t \neq 1$ and $g(\eta) \neq 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_1204_4386.selfSimFlux_ne_posExponent` and `Papers.arxiv_1204_4386.erratum_line213_flux_witness` ([`PDEModel.lean`](Papers/arxiv_1204_4386/PDEModel.lean)).
  - `Papers.arxiv_1204_4386.erratum_line213_solution_witness` ([`RegimeClassification.lean`](Papers/arxiv_1204_4386/RegimeClassification.lean)), verified on the positive equilibrium PDE solution $f(\eta) = 2$, $g(\eta) = \eta$ solving `IsDimHyperbolicHeatSolOn 1 1 1 0 (simEps 0) (Set.Ioi 0 ×ˢ Set.Ioi 0)` at $(r, t) = (1, 2)$.
- **Formalized statement**: `Papers.arxiv_1204_4386.selfSimFlux` and `Papers.arxiv_1204_4386.isHyperbolicHeatSolOn_selfSim_iff` ([`PDEModel.lean`](Papers/arxiv_1204_4386/PDEModel.lean)) use the negative exponent $t^{-\delta(\omega)}$.

---

### 2. Prefactor and Exponent Inversion in the Self-Similar Relaxation-Time Display (`choi.tex`, line 218, Eq. (15))

- **Source location (`arXiv:1204.4386v1`)**: `choi.tex`, lines 217–219 (unlabelled display Eq. (15)).
- **Note**: Under the constitutive definition $\tau = \tau_0 T^{-\varepsilon}$ (line 128) with $\varepsilon = \omega + 1$ (line 188) and $T(r, t) = t^{-\frac{1}{\omega + 1}} f(\eta)$ (line 212), the thermal relaxation time evaluates to
  $$\tau(T(r, t)) = \tau_0 \bigl(t^{-\frac{1}{\omega + 1}} f(\eta)\bigr)^{-(\omega + 1)} = \tau_0\, t\, f(\eta)^{-(\omega + 1)}.$$
  Line 218 instead writes $\tau = \kappa_0 t^{-1} f^{\omega + 1}(\eta)$, which substitutes $\kappa_0$ for $\tau_0$ and displays the reciprocal time/profile dependence $\tau_0^{-1} \tau^{-1} = t^{-1} f^{\omega + 1}(\eta)$ (the coefficient multiplying $-q$ in $q_t = -\tau^{-1} q - \dots$).
- **Lean counterexamples**:
  - `Papers.arxiv_1204_4386.erratum_line218_relaxationTime_witness` ([`PDEModel.lean`](Papers/arxiv_1204_4386/PDEModel.lean)).
  - `Papers.arxiv_1204_4386.erratum_line218_solution_witness` ([`RegimeClassification.lean`](Papers/arxiv_1204_4386/RegimeClassification.lean)), verified on the positive equilibrium PDE solution $f(\eta) = 2$, $g(\eta) = \eta$ of `IsDimHyperbolicHeatSolOn 1 1 1 0 (simEps 0) (Set.Ioi 0 ×ˢ Set.Ioi 0)` at $(r, t) = (1, 4)$, where $\kappa_0 t^{-1} f^{\omega + 1} = 1/2$ while $\tau(T(1, 4)) = 2$.
- **Amended statements**: `Papers.arxiv_1204_4386.relaxationTime_selfSimTemp` and `Papers.arxiv_1204_4386.inv_relaxationTime_selfSimTemp` ([`PDEModel.lean`](Papers/arxiv_1204_4386/PDEModel.lean)).

---

### 3. Integration-Constant Threshold for Monotonicity at $\omega = 0$ (`choi.tex`, lines 252–256 & Fig. 1b)

- **Source location (`arXiv:1204.4386v1`)**: `choi.tex`, lines 249–256 and Figure 1 caption (lines 291–293); cf. H. E. Wilhelm and S. H. Choi, *J. Chem. Phys.* **63**, 2119 (1975).
- **Note**: For $\omega = 0$, line 250 gives the general hodograph solution on $(2, \infty)$:
  $$Y_{c_1}(x) = 8 + \sqrt{\frac{x - 2}{x}}\,\bigl(c_1 - 8 \ln(\sqrt{x} + \sqrt{x - 2})\bigr),$$
  where $c_1 \in \mathbb{R}$ is an arbitrary constant. Lines 252–254 then state without restricting $c_1$ that $Y_{c_1}(x)$ is monotonic for $x > 2$ until its zero $x_0$, so its inverse $F(y)$ exists on $[0, y_0]$ with $F(y_0) = 2$, and lines 255–256 illustrate this alongside Figure 1b's curve passing through $f(0) = 10.8 = 54/5$. Differentiating $Y_{c_1}$ on $(2, \infty)$ yields
  $$Y_{c_1}'(x) = \frac{c_1 - B(x)}{x\sqrt{x(x - 2)}}, \qquad B(x) = 8\ln(\sqrt{x} + \sqrt{x - 2}) + 4\sqrt{x(x - 2)},$$
  where $B$ increases strictly from $B(2) = 4\ln 2 \approx 2.7726$ to $+\infty$. Consequently:
  - $Y_{c_1}$ is strictly decreasing on $[2, \infty)$ (with shock-front temperature $F(8) = 2$ at $y_0 = 8$) if and only if $c_1 \le 4\ln 2$ (which holds for Figure 1a's curve through $(3, 1/2)$, where $c_1 \approx -4.95 < 4\ln 2$).
  - Whenever $c_1 > 4\ln 2$ — including Figure 1b's curve with $Y_{c_1}(54/5) = 0$, for which $c_1 = 8\ln(\sqrt{54/5} + \sqrt{44/5}) - 8\sqrt{27/22} \approx 5.80 > 4\ln 2$ — $Y_{c_1}$ first increases strictly on $[2, x_{\mathrm{turn}}]$ from $8$ to $4 x_{\mathrm{turn}} > 8$, reaches a sonic turning point $Y_{c_1}'(x_{\mathrm{turn}}) = 0$ at $x_{\mathrm{turn}} \in (2, x_0)$, and then decreases strictly on $[x_{\mathrm{turn}}, x_0]$ to $0$, so $Y_{c_1}$ is neither monotone nor antitone on $(2, x_0)$ and the monotonic branch terminates at $(4 x_{\mathrm{turn}}, x_{\mathrm{turn}})$ with $x_{\mathrm{turn}} > 2$ rather than $(8, 2)$.
- **Lean counterexamples**: `Papers.arxiv_1204_4386.exists_turningPoint_and_not_monotone_wilhelmChoiY_of_gt`, `Papers.arxiv_1204_4386.four_mul_log_two_lt_wilhelmChoiFig1bConst`, and `Papers.arxiv_1204_4386.erratum_fig1b_turningPoint` ([`ConstantConductivity.lean`](Papers/arxiv_1204_4386/ConstantConductivity.lean)).
- **Amended statements**: `Papers.arxiv_1204_4386.strictAntiOn_wilhelmChoiY_Ici_iff`, `Papers.arxiv_1204_4386.exists_shockWave_wilhelmChoi`, and `Papers.arxiv_1204_4386.strictAntiOn_wilhelmChoiY_fig1aConst_Ici` ([`ConstantConductivity.lean`](Papers/arxiv_1204_4386/ConstantConductivity.lean)).

---

### 4. Omitted Sonic Constant $1 + \dots$ in the Critical-Exponent Solution (`choi.tex`, lines 261–270, Eq. (18))

- **Source location (`arXiv:1204.4386v1`)**: `choi.tex`, lines 259–270 (Eq. (18)).
- **Note**: At $\omega = -1/2$, line 260 correctly writes the hodograph equation $\frac{dy}{dx} = \frac{2(y - 1)}{x(\sqrt{x} - 3)}$. Separating variables integrates $\frac{dy}{y - 1} = \frac{2\,dx}{x(\sqrt{x} - 3)}$, yielding
  $$y(x) = 1 + c_2\, x^{-2/3}\, \lvert \sqrt{x} - 3 \rvert^{4/3},$$
  whereas line 261 omits the additive constant $1 + \dots$ and writes $y = c_2 x^{-2/3}(x^{1/2} - 3)^{4/3}$. Propagating this unshifted expression with $c_2 = 1$ leads to $f(\eta) = 9 / [(\eta^2)^{3/4} + 1]^2$ (line 264) and the explicit fields (Eq. (18), lines 267–269)
  $$T_{\mathrm{paper}}(r, t) = \frac{9t}{(r^{3/2} + t^{3/2})^2}, \qquad q_{\mathrm{paper}}(r, t) = \frac{9r}{(r^{3/2} + t^{3/2})^2}.$$
  Although $(T_{\mathrm{paper}}, q_{\mathrm{paper}})$ satisfies radial energy conservation $\partial_t T + \partial_r q + q/r = 0$, it satisfies $\partial_t q = -T^{1/2} q$ identically on $(0, \infty)^2$ while $\partial_r T = -\frac{27 t r^{1/2}}{(r^{3/2} + t^{3/2})^3} < 0$, so it fails the flux-relaxation equation $\partial_t q = -T^{1/2} q - \partial_r T$ at every point $(r, t) \in (0, \infty)^2$. Moreover, because the shifted curve satisfies $y(9) = 1$ rather than $y(9) = 0$, the subsonic branch $x \in (0, 9]$ covers the exterior of the sonic cone $y = \eta^2 \ge 1$ ($r \ge t$), while a supersonic branch $x \in [9, x_0]$ with $c_2 = -k < -1$ covers the interior $0 \le y \le 1$ ($0 \le r \le t$).
- **Lean counterexamples**:
  - `Papers.arxiv_1204_4386.not_isHodographODESolOn_paperCritY` and `Papers.arxiv_1204_4386.not_isDirectEtaODESolOn_paperCritProfileEta` ([`CriticalExponent.lean`](Papers/arxiv_1204_4386/CriticalExponent.lean)).
  - `Papers.arxiv_1204_4386.isEnergyConservationSolOn_paperCrit`, `Papers.arxiv_1204_4386.paperCrit_flux_residual`, `Papers.arxiv_1204_4386.not_isFluxRelaxationSolOn_paperCrit`, and `Papers.arxiv_1204_4386.not_isHyperbolicHeatSolOn_paperCrit` ([`CriticalExponent.lean`](Papers/arxiv_1204_4386/CriticalExponent.lean)).
- **Amended statements**:
  - Hodograph family and uniqueness on $(0, 9)$ and $(9, \infty)$: `Papers.arxiv_1204_4386.isHodographClearedODESolOn_critHodographY`, `Papers.arxiv_1204_4386.existsUnique_critHodographY_Ioo`, and `Papers.arxiv_1204_4386.existsUnique_critHodographY_Ioi` ([`CriticalExponent.lean`](Papers/arxiv_1204_4386/CriticalExponent.lean)).
  - Repaired explicit outer PDE solution $T(r, t) = \frac{9t}{((r^2 - t^2)^{3/4} + t^{3/2})^2}$, $q(r, t) = \frac{9r}{((r^2 - t^2)^{3/4} + t^{3/2})^2}$ on $0 < t < r$: `Papers.arxiv_1204_4386.isHyperbolicHeatSolOn_repairedCrit` ([`CriticalExponent.lean`](Papers/arxiv_1204_4386/CriticalExponent.lean)).
  - Globally continuous, strictly positive, strictly antitone two-branch profile across the sonic cone $r = t$ (confirming continuity on $(0, \infty)^2$ with a $C^{3/4}$ weak wave at $r = t$, together with the $C^1$ sonic barrier showing any everywhere-differentiable positive profile on $(0, \infty)$ is constant $9$): `Papers.arxiv_1204_4386.isHyperbolicHeatSolOn_critGlobalProfileY` and `Papers.arxiv_1204_4386.eq_nine_of_isDirectYODESolOn_neg_half` ([`CriticalExponent.lean`](Papers/arxiv_1204_4386/CriticalExponent.lean)).

---

### 5. Smooth Shock-Free Critical Separatrix in the $\omega > -1/2$ Regime (`choi.tex`, lines 252, 273, 279)

- **Source location (`arXiv:1204.4386v1`)**: `choi.tex`, lines 252, 272–273, and 278–279.
- **Note**: Line 252 states at $\omega = 0$ that *"must be $x \ge 2$"*, and lines 273 and 279 summarize the supercritical regime $\omega > -1/2$ by stating unconditionally that *"for $\omega > -1/2$ the shocks always appear"* and *"the solutions are only continuous on a finite and closed $[0:\eta_0]$ interval and have a finite jump at the endpoint $\eta_0$"*. While generic integration constants at $\omega = 0$ cannot cross the sonic singularity $x = 2$, at the critical constant $c_1 = 4\ln 2$ the numerator $Y_{4\ln 2}(x) - 4x$ vanishes to first order at $x = 2$ and glues $C^1$-smoothly (with common value $8$ and derivative $-4$) to the subsonic branch
  $$Y_{\mathrm{sep}}(x) = 8 + \sqrt{\frac{2 - x}{x}}\,\bigl(4\pi - 8\arcsin\sqrt{x/2}\bigr) \qquad (0 < x < 2).$$
  The resulting function `wilhelmChoiSeparatrix` satisfies the cleared-denominator hodograph ODE with strictly negative derivative everywhere on $(0, \infty)$ and $Y_{\mathrm{sep}}(x) \to +\infty$ as $x \to 0^+$. Its inverse $F_{\mathrm{sep}} : [0, \infty) \to (0, x_{\mathrm{sep}}]$ ($x_{\mathrm{sep}} > 2$) is smooth, strictly positive, strictly decreasing to $0$ as $\eta \to +\infty$, and generates a globally continuous, everywhere differentiable, shock-free classical solution of `IsHyperbolicHeatSolOn 0 1 (Set.Ioi 0 ×ˢ Set.Ioi 0)`.
- **Lean counterexamples**: `Papers.arxiv_1204_4386.hasDerivAt_wilhelmChoiSeparatrix_two`, `Papers.arxiv_1204_4386.exists_smooth_positive_selfSim_zero` ([`ConstantConductivity.lean`](Papers/arxiv_1204_4386/ConstantConductivity.lean)), and `Papers.arxiv_1204_4386.supercritical_not_always_discontinuous` ([`RegimeClassification.lean`](Papers/arxiv_1204_4386/RegimeClassification.lean)).
- **Amended regime classification**:
  - For $-1 < \omega \le -1/2$ and every supersonic central temperature $x_0 > x_*(\omega)$, globally continuous, strictly antitone, positive self-similar solutions exist on $(0, \infty)^2$ with zero shock jumps (`Papers.arxiv_1204_4386.exists_continuous_positive_selfSim_of_le_neg_half` in [`RegimeClassification.lean`](Papers/arxiv_1204_4386/RegimeClassification.lean)).
  - For $\omega = 0 > -1/2$, shock-wave solutions with a finite jump at $\eta_0 = 2\sqrt{2}$ arise for $c_1 < 4\ln 2$ (and at $x_{\mathrm{turn}} > 2$ for $c_1 > 4\ln 2$), whereas the critical separatrix $c_1 = 4\ln 2$ yields a globally smooth positive solution on $(0, \infty)^2$ (`Papers.arxiv_1204_4386.exists_shockWave_wilhelmChoi` and `Papers.arxiv_1204_4386.exists_smooth_positive_selfSim_zero` in [`ConstantConductivity.lean`](Papers/arxiv_1204_4386/ConstantConductivity.lean)).

## Source & Attribution

- **Title**: *Heat conduction: hyperbolic self-similar shock-waves in solids*
- **Authors**: Imre Ferenc Barna and Robert Kersner
- **Copyright**: Copyright © 2012 Imre Ferenc Barna and Robert Kersner (retained under the source license below).
- **Source**: [https://arxiv.org/abs/1204.4386](https://arxiv.org/abs/1204.4386) (`arXiv:1204.4386v1`, dated 2012-04-19); published in *Journal of Generalized Lie Theory and Applications* (Special Issue: Recent Advances of Lie Theory in Differential Geometry), DOI: [10.4172/1736-4337.S2-010](https://doi.org/10.4172/1736-4337.S2-010).
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) (full legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Disclaimer of Warranties**: The original source preprint is licensed "as is", without warranties or representations of any kind, express or implied, and subject to the disclaimer of warranties and limitation of liability in Sections 5 and 6 of `CC BY 3.0` ([https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_1204_4386.lean` and `Papers/arxiv_1204_4386/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from `arXiv:1204.4386v1`. All mathematical definitions, differential equations, reductions, explicit solutions, and regime classifications have been translated into Lean 4, accompanied by formal counterexamples and repaired statements for five statement and display discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

- **Axiomatic foundation**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_1204_4386`. No custom axioms or unproven hypotheses are used.
- **PDE, shock-front, and sonic-cone formulation**: The radially symmetric generalized Fourier–Cattaneo hyperbolic heat conduction system (Eqs. (4)–(5) and Eqs. (7)–(8)) is modeled directly via classical partial derivatives on open subsets of `ℝ × ℝ` (`IsDimHyperbolicHeatSolOn`, `IsHyperbolicHeatSolOn`), while the general spatial Fourier, time-delayed Fourier, and Cattaneo constitutive laws (Eqs. (1)–(3)) are formulated on real Hilbert spaces via the Fréchet gradient (`IsSpatialFourierLawOn`, `IsDelayedSpatialFourierLawOn`, `IsSpatialCattaneoLawOn`). Following `choi.tex` (lines 238–241), discontinuous shock-wave solutions (`shockProfile`) and weak-wave sonic cusps (`critGlobalProfileY`, `subcritGlobalY`) are formalized by proving pointwise satisfaction of the classical hyperbolic PDE system on the open post-front and pre-front similarity regions together with explicit one-sided limit, jump-discontinuity, or global continuity theorems across the characteristic front.

## Module Map & Source Correspondence (`choi.tex`, `arXiv:1204.4386v1`)

| Module | Source lines & equations | Mathematical content |
|:--- |:--- |:--- |
| [`FourierCattaneo.lean`](Papers/arxiv_1204_4386/FourierCattaneo.lean) | Lines 35–118, 141–162 (Eqs. (1), (4), (5)) | Spatial and radial Fourier laws, radial parabolic heat reduction, normal/slow/fast thermal conductivity regimes ($\nu = 0$, $\nu > 0$, $-2 < \nu < 0$) and plasma/solid constitutive examples, non-local delayed Fourier law and $o(\tau)$ Taylor truncation to Cattaneo's law, $C^2$ Schwarz reduction to the radial hyperbolic telegraph PDE for constant coefficients, and complete classification proving that any self-similar solution of the autonomous constant-coefficient Cattaneo system has stationary flux ($q_t \equiv 0$) and vanishes identically in the decaying similarity regime ($\alpha > 0$ or $\delta > 0$). |
| [`PDEModel.lean`](Papers/arxiv_1204_4386/PDEModel.lean) | Lines 107–223 (Eqs. (4)–(15)) | Power-law conductivity $\kappa(T) = \kappa_0 T^\omega$ and relaxation time $\tau(T) = \tau_0 T^{-\varepsilon}$, exact rescaling equivalence between the dimensional and dimensionless PDE systems (`isDimHyperbolicHeatSolOn_iff_rescaled`), uniqueness of the similarity exponents $\alpha = (\omega + 1)^{-1}$, $\beta = (2(\omega + 1))^{-1}$, $\delta = (2\omega + 3)/(2(\omega + 1))$, $\varepsilon = \omega + 1$ (`simExponents_unique_iff`), bidirectional PDE-to-ODE reduction (`isHyperbolicHeatSolOn_selfSim_iff`), first-integral derivation of $g = \beta \eta f$ (`eq_coupledFlux_of_eqn4_tendsto_zero`), and constitutive evaluations on the self-similar ansatz. |
| [`DirectAndHodographODE.lean`](Papers/arxiv_1204_4386/DirectAndHodographODE.lean) | Lines 224–243 (Eqs. (16)–(17)) | Reduction under $g = \beta \eta f$ and $y = \eta^2$ to the direct nonlinear ODE (`IsDirectEtaODESolOn`, `IsDirectYODESolOn`), sonic equilibrium temperature $x_*(\omega) = ((\omega + 2)/(\omega + 1))^{1/(\omega + 1)}$ (`sonicTemp`), linear hodograph ODE (`IsHodographODESolOn`, `IsHodographClearedODESolOn`) and bidirectional inverse-function equivalence, sonic turning-point identity $Y(x_0) = 4(\omega + 1)^2 x_0^{2\omega + 1}$, monotone inverse existence on compact and half-open intervals, and shock-wave profile truncation (`shockProfile_jump_discontinuity`, `isHyperbolicHeatSolOn_shockProfile_ne_front`). |
| [`ConstantConductivity.lean`](Papers/arxiv_1204_4386/ConstantConductivity.lean) | Lines 245–257, 273, 279, 284–302 (Example 1, Figs. 1a, 1b, 2) | Constant-conductivity ($\omega = 0$) specialization, explicit Wilhelm–Choi hodograph family `wilhelmChoiY` and complete ODE uniqueness on $(2, \infty)$, sharp monotonicity criterion `StrictAntiOn (wilhelmChoiY c₁) (Set.Ici 2) ↔ c₁ ≤ 4 * Real.log 2`, shock-wave construction with front jump $2 \to 0$ at $\eta_0 = 2\sqrt{2}$ (`exists_shockWave_wilhelmChoi`), verification of Figure 1a ($y(3) = 1/2$, $c_1 < 4\ln 2$) and Figure 1b ($f(0) = 54/5$, $c_1 > 4\ln 2$ with interior turning point), and the $C^1$ critical separatrix `wilhelmChoiSeparatrix` at $c_1 = 4\ln 2$ yielding a globally smooth, positive, shock-free classical solution on $(0, \infty)^2$ (`exists_smooth_positive_selfSim_zero`). |
| [`CriticalExponent.lean`](Papers/arxiv_1204_4386/CriticalExponent.lean) | Lines 258–271 (Example 2, Eq. (18)) | Critical-exponent ($\omega = -1/2$) specialization, repaired hodograph family $Y(x) = 1 + c_2 x^{-2/3} \lvert \sqrt{x} - 3 \rvert^{4/3}$ (`critHodographY`) and ODE uniqueness on $(0, 9)$ and $(9, \infty)$, counterexamples to the unshifted formulas in Eq. (18), repaired explicit outer PDE solution on $0 < t < r$ (`isHyperbolicHeatSolOn_repairedCrit`), global continuous positive two-branch profile across the sonic cone $r = t$ (`critGlobalProfileY`, `isHyperbolicHeatSolOn_critGlobalProfileY`), and sonic $C^1$ regularity barrier proving that any positive solution of `IsDirectYODESolOn (-(1/2)) (Set.Ioi 0)` is identically $9$ (`eq_nine_of_isDirectYODESolOn_neg_half`). |
| [`RegimeClassification.lean`](Papers/arxiv_1204_4386/RegimeClassification.lean) | Lines 209–220, 272–280 | Sonic curve $S_\omega(x) = 4(\omega + 1)^2 x^{2\omega + 1}$ and zero-temperature limit trichotomy across $\omega = -1/2$, exact integrating factor `hodographIntegratingFactor` and sonic-gap derivative law $(M(Y - S_\omega))' = -4(\omega + 1)^2 (2\omega + 1) x^{2\omega} M$, subsonic central-value obstruction ($x_0 < x_*(\omega)$ precludes $Y \ge 0$), absence of supersonic turning points for $-1 < \omega \le -1/2$, explicit integral construction of globally continuous, strictly antitone, positive self-similar solutions for every $\omega \in (-1, -1/2]$ and $x_0 > x_*(\omega)$ (`exists_continuous_positive_selfSim_of_le_neg_half`), and PDE-solution witnesses for the display discrepancies on lines 213 and 218. |

## Summary of Formalized Statement & Display Repairs

Detailed citations, counterexample declarations, and amended statements are given in `## Formalization Notes`:

1. **Heat-flux scaling exponent sign (`choi.tex`, line 213, Eq. (14))**: Eq. (14) omits the minus sign on the time exponent of $q$; the true ansatz uses $t^{-(2\omega + 3)/(2(\omega + 1))}$ (`selfSimFlux_ne_posExponent`, `erratum_line213_solution_witness`).
2. **Relaxation-time prefactor and exponent (`choi.tex`, line 218, Eq. (15))**: Eq. (15) writes $\tau = \kappa_0 t^{-1} f^{\omega + 1}(\eta)$, whereas $\tau(T) = \tau_0 T^{-(\omega + 1)}$ evaluates to $\tau_0 t f^{-(\omega + 1)}(\eta)$ (`relaxationTime_selfSimTemp`, `erratum_line218_solution_witness`).
3. **Monotonicity range for $\omega = 0$ (`choi.tex`, lines 252–256 & Fig. 1b)**: Monotonicity of `wilhelmChoiY c₁` on $(2, x_0)$ holds if and only if $c_1 \le 4\ln 2$ (`strictAntiOn_wilhelmChoiY_Ici_iff`); for $c_1 > 4\ln 2$ (including Figure 1b's $f(0) = 10.8$), $Y$ has a sonic turning point $x_{\mathrm{turn}} \in (2, x_0)$ (`erratum_fig1b_turningPoint`).
4. **Omitted sonic shift $1 + \dots$ at $\omega = -1/2$ (`choi.tex`, lines 261–270, Eq. (18))**: Separating variables in $dy/dx = 2(y - 1)/[x(\sqrt{x} - 3)]$ integrates $y - 1$ rather than $y$; omitting $1 + \dots$ leaves a nonzero $-T_r$ residual in the flux-relaxation PDE everywhere on $(0, \infty)^2$ (`not_isFluxRelaxationSolOn_paperCrit`), which is resolved by `repairedCritTemp`/`repairedCritFlux` on $r > t > 0$ and `critGlobalProfileY` across $r = t$.
5. **Smooth critical separatrix in the $\omega > -1/2$ regime (`choi.tex`, lines 252, 273, 279)**: At $\omega = 0$ and $c_1 = 4\ln 2$, `wilhelmChoiSeparatrix` crosses the sonic point $x = 2$ with continuous derivative $-4$ and inverts to a globally smooth, strictly positive, decaying classical solution on $(0, \infty)^2$ without shock discontinuities (`exists_smooth_positive_selfSim_zero`, `supercritical_not_always_discontinuous`).

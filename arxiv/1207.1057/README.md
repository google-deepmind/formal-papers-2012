# Coarsening Rates for the Dynamics of Slipping Droplets (`arXiv:1207.1057v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Georgy Kitavtsev, *"Coarsening rates for the dynamics of slipping droplets"* (`arXiv:1207.1057v1`, source `SSM_RM.tex`, submitted 2012-07-04; published in *Eur. J. Appl. Math.* 25 (2014) 83–115).

## Formalization Notes

Every item below cites the compiled TeX source `SSM_RM.tex` (`arXiv:1207.1057v1`) and is accompanied by a proved amended theorem in [`Errata.lean`](Papers/arxiv_1207_1057/Errata.lean) or [`CollisionModel.lean`](Papers/arxiv_1207_1057/CollisionModel.lean) (with compiling Lean 4 counterexamples in [`Errata.lean`](Papers/arxiv_1207_1057/Errata.lean) for items 1–7).

---

### 1. Missing $\varepsilon$ factor in the disjoining pressure (eq. (1.3))

- **Source location**: `SSM_RM.tex`, Section 1, eq. (1.3) (line 135).
- **Note**: The source writes $\Pi_\varepsilon(h) = \varepsilon^2 / h^3 - \varepsilon^2 / h^4$ while simultaneously stating that $\Pi_\varepsilon(h)$ is the derivative of $U_\varepsilon(h) = \mathcal{U}(h/\varepsilon)$ (eq. (1.4), line 141) with global minimum at $h = \varepsilon$ and maximum $P_{\max}(\varepsilon) = 27 / (256\varepsilon)$ (eq. (2.38), line 715). Differentiating $U_\varepsilon(h) = -(1/2)(h/\varepsilon)^{-2} + (1/3)(h/\varepsilon)^{-3}$ instead yields $U_\varepsilon'(h) = \varepsilon^2 / h^3 - \varepsilon^3 / h^4$, missing a factor of $\varepsilon$ in the repulsive term of eq. (1.3).
- **Lean counterexample**: `erratum1_printedDisjoiningPressure_ne_deriv_scaledPotential` and `erratum1_printedDisjoiningPressure_max_ne_maxPressure` in [`Errata.lean`](Papers/arxiv_1207_1057/Errata.lean) show that at $\varepsilon = 1/10$ and $h = 1/10$ (the global minimum of $U_{1/10}$), `printedDisjoiningPressure (1/10) (1/10) = -90 ≠ 0 = deriv (scaledPotential (1/10)) (1/10)`, and its maximum on $(0, \infty)$ occurs at $h = 4/3$ with value differing from `maxPressure (1/10)`.
- **Formalized statement**: `disjoiningPressure` in [`Models.lean`](Papers/arxiv_1207_1057/Models.lean) and `erratum1_repaired_disjoiningPressure` in [`Errata.lean`](Papers/arxiv_1207_1057/Errata.lean) prove `deriv (scaledPotential ε) h = disjoiningPressure ε h` for all $h \neq 0$, `deriv (scaledPotential ε) ε = 0`, and global maximum `maxPressure ε = 27 / (256 * ε)` at $h = (4/3)\varepsilon$ for every $\varepsilon > 0$.

---

### 2. Reciprocal value of the contact-line integral $I$ (eq. (2.16) and Appendix A)

- **Source location**: `SSM_RM.tex`, Section 2, eq. (2.16) (line 483), and Appendix A (unnumbered display, line 1275).
- **Note**: Both displays evaluate $I = \int_0^1 \frac{5t^3 - t^2 - t}{\sqrt{6t + 3}}\,dt$ as $\frac{1}{35(3 + \sqrt{3})} \approx 0.00604$. Exact integration via the antiderivative $\frac{25t^3 - 22t^2 + 3t - 3}{105}\sqrt{6t+3}$ yields $\frac{3 + \sqrt{3}}{35} \approx 0.1352$.
- **Lean counterexample**: `erratum2_contactLineIntegral_bounds` and `erratum2_contactLineIntegral_ne_printed` in [`Errata.lean`](Papers/arxiv_1207_1057/Errata.lean) establish $1/10 < \text{contactLineIntegral}$ while $1 / (35(3 + \sqrt{3})) < 1/100$, hence `contactLineIntegral ≠ 1 / (35 * (3 + Real.sqrt 3))`.
- **Formalized statement**: `contactLineIntegral_eq`, `integral_Ioi_contactLineHIntegrand`, and `integral_univ_contactLineProfile` in [`Models.lean`](Papers/arxiv_1207_1057/Models.lean) prove $I = (3 + \sqrt{3})/35$ and the general $\sigma > 0$ contact-line $z$-integral $(3 + \sqrt{3}) / (35\sqrt{\sigma})$.

---

### 3. Zero denominator at the final collision in the first family (eq. (3.9)–(3.10))

- **Source location**: `SSM_RM.tex`, Section 3, eq. (3.9) (line 817) and eq. (3.10) (line 830).
- **Note**: With $k$ distance families of counts $i_1 + \dots + i_k = N$ (1-based indexing), eq. (3.9) and eq. (3.10) sum $r$ from $1$ to $i_m$ (with a minor index typo $i_p$ in the upper bound of eq. (3.9)) and allow $m = 1$. At $m = 1$, $N - \sum_{p=2}^k i_p = i_1$, so the $r = i_1$ term in $\sum_{r=1}^{i_1} 1 / (N - \sum_{p=2}^k i_p - r)$ has denominator zero. Physically, $N$ initial inter-droplet gaps among $N + 1$ droplets undergo $N - 1$ collisions before only a single gap remains, so the $m = 1$ sum stops at $r = i_1 - 1$.
- **Lean counterexample**: `erratum3_zero_denom_at_first_family` proves the vanishing of the denominator at $r = i_1$ in the first family for every $k \ge 1$ and arbitrary positive family counts; `erratum3_witness_two_families` exhibits the concrete two-family configuration $d = [5, 5, 2]$ ($B = 1$) where two collisions reach the single-gap list $[12]$ at time $15$ and a third step is vacuous.
- **Formalized statement**: `iterAbsorb_time_eq_discreteCoarseningTime` in [`CollisionModel.lean`](Papers/arxiv_1207_1057/CollisionModel.lean) proves the exact correspondence for all $m \ge 2$ (0-based `1 ≤ m.1`), and `repairedFirstFamilyTime` / `erratum3_iterAbsorb_total_eq` in [`Errata.lean`](Papers/arxiv_1207_1057/Errata.lean) prove the exact total time over all $N - 1$ collisions by truncating the first family's sum at $i_1 - 1$.

---

### 4. Normalization, sign reversal, and prefactors in Sections 4(a)–(b) (eq. (4.1), line 933, eq. (4.5)–(4.6))

- **Source location**: `SSM_RM.tex`, Section 4(a), eq. (4.1) (line 911), unlabelled $T(n)$ display (line 933), eq. (4.5) for $\alpha > 1$ (line 941); and Section 4(b), eq. (4.6) (line 953).
- **Statement discrepancies**:
  1. Eq. (4.1) evaluates $\frac{1}{x^{1+\alpha}} / \int_A^\infty \frac{dx}{x^{1+\alpha}}$ as $A^\alpha / x^{1+\alpha}$, omitting the factor $\alpha$ required for unit total mass ($\int_A^\infty \alpha A^\alpha / x^{1+\alpha}\,dx = 1$).
  2. In line 933 for $\alpha \neq 1$, substituting $n = (A/d)^\alpha$ into eq. (4.3) reverses both signs inside the outer parentheses, writing $\frac{\alpha A}{B(\alpha - 1)}\left(\frac{1}{1-\alpha}[n^{(\alpha-1)/\alpha}-1] + \ln n\right)$, which is strictly negative for $n \in (0, 1)$ when $\alpha > 1$.
  3. For $\alpha > 1$ in eq. (4.5) and for the exponential distribution in eq. (4.6), the large-time asymptotics omit the constant multiplicative prefactors $\exp(-1/(\alpha - 1))$ and $\exp(-1)$, respectively.
- **Lean counterexamples**: `erratum4_printed_powerLawDensity_integral` (showing $\int_1^\infty 1^2 / x^3\,dx = 1/2 \neq 1$), `erratum4_printed_powerLaw_time_neg` (showing the printed $T(n)$ is negative at $\alpha = 2, A = 1, B = 1, n = 1/2$ while `coarseningTimeCRL` is positive), `erratum4_not_isEquivalent_powerLaw_gt_one`, and `erratum4_not_isEquivalent_exp` in [`Errata.lean`](Papers/arxiv_1207_1057/Errata.lean).
- **Amended statements**: `powerLawDensity`, `integral_Ioi_powerLawDensity`, `coarseningTimeCRL_powerLawSurvival_as_n`, `isEquivalent_coarseningRate_powerLaw_gt_one`, and `isEquivalent_coarseningRate_exp` in [`ExamplesBasic.lean`](Papers/arxiv_1207_1057/ExamplesBasic.lean).

---

### 5. Large-time decay rate for the non-monotone exponential distribution (Section 4(d))

- **Source location**: `SSM_RM.tex`, Section 4(d), eq. (4.8) (lines 985–988) and unlabelled asymptotic display (line 1001).
- **Note**: Combining $T(d) = 3d/B + o(d)$ with $n(d) = (1 + d^2)\exp(-d)$, the source concludes $n(t) \sim (1 + 9t^2/B^2)\exp(-Bt)$ as $t \to \infty$. However, from eq. (4.8) one has the sharper expansion $B T(d) = -3\ln n(d) + C_d - 7 + o(1)$, where $C_d = \int_0^\infty (1+x^2)e^{-x}\ln(1+x^2)\,dx$; eliminating $d$ via $n(t) = n(d(t))$ yields decay rate $B/3$ with constant prefactor $\exp((C_d - 7)/3)$ and no $t^2$ factor.
- **Lean counterexample**: `erratum5_nonMonotoneExp_ratio_tendsto_atTop` and `erratum5_not_isEquivalent_nonMonotoneExp` in [`Errata.lean`](Papers/arxiv_1207_1057/Errata.lean) prove for every $B > 0$ that the ratio of `coarseningRate B nonMonotoneExpSurvival 0 t` to $(1 + 9 t^2 / B^2)\exp(-Bt)$ diverges to $+\infty$.
- **Formalized statement**: `tendsto_coarseningTimeCRL_nonMonotoneExp_sub` and `isEquivalent_coarseningRate_nonMonotoneExp` in [`ExamplesNonMonotone.lean`](Papers/arxiv_1207_1057/ExamplesNonMonotone.lean) prove $n(t) \sim \exp((C_d - 7)/3)\exp(-Bt/3)$ as $t \to \infty$.

---

### 6. Large-time decay rate for the non-monotone mixture when $\alpha > 1$ (Section 4(e))

- **Source location**: `SSM_RM.tex`, Section 4(d)–(e), lines 981–983, eq. (4.9)–(4.10), and lines 1037–1050.
- **Note**: Introducing Examples 4(d)–(e) (lines 981–983), the source states that large-time coarsening rates depend only on how fast $f(x)$ decays as $x \to +\infty$ "and not its behavior for moderate $x$". For $f(x) = \frac{\alpha}{\alpha + 1}[(1-x)^2 e^{-x} + (1+x)^{-1-\alpha}]$ (eq. (4.9)) with $\alpha > 1$, lines 1037–1040 state that the asymptotics of $T(d)$ coincide up to multiplicative constants with eq. (4.3) and conclude that $n(t)$ decays exponentially, and lines 1049–1050 write that the moderate-$x$ term $O(1) + \alpha \ln(d+1) \times O(1)$ "produces no change in the asymptotics of $T(d)$ and, consequently, the coarsening law coincides up to multiplicative constants with" eq. (4.3). While $T(d)$ itself indeed scales proportionally to eq. (4.3) and $n(t)$ decays exponentially, the moderate-$x$ exponential core alters the survival mean $M = \int_0^\infty n(x)\,dx = \frac{1}{1+\alpha}(\frac{1}{\alpha - 1} + 3\alpha)$ and therefore changes the logarithmic coefficient in $T(d) \sim (\alpha M / B) \ln d$ and the exponential decay constant $B/M$ in $n(t) \sim \exp(E/M)\exp(-Bt/M)$—even relative to a pure power-law distribution `powerLawDensity α A` with the matched large-$x$ tail $A = (1 + \alpha)^{-1/\alpha}$ (as well as $A = 1$). At $\alpha = 2, B = 1$, $M = 7/3$ gives decay rate $3/7$, differing strictly from both `A = 1` (rate $1/2$) and the tail-matched cutoff $A = 3^{-1/2}$ (rate $\sqrt{3}/2$), while `nonMonotoneMixtureSurvival 2` matches `powerLawSurvival 2 (7/6)` up to a constant factor.
- **Lean counterexample**: `erratum6_nonMonotoneMixture_gt_one_rate_ne` and `erratum6_nonMonotoneMixture_gt_one_log_coeff` in [`Errata.lean`](Papers/arxiv_1207_1057/Errata.lean) prove at $\alpha = 2, A = 1, B = 1$ that the mixture coarsening rate is not asymptotically equivalent to $c \cdot \text{powRate}$ for any constant $c \in \mathbb{R}$, and that the $\ln d$ slopes of $T(d)$ are $14/3$ versus $4$.
- **Formalized statement**: `tendsto_coarseningTimeCRL_nonMonotoneMixture_gt_one`, `isEquivalent_coarseningTimeCRL_nonMonotoneMixture_gt_one`, and `isEquivalent_coarseningRate_nonMonotoneMixture_gt_one` in [`ExamplesNonMonotone.lean`](Papers/arxiv_1207_1057/ExamplesNonMonotone.lean).

---

### 7. Appendix B discrete-to-continuum limit formula (eq. (B.1))

- **Source location**: `SSM_RM.tex`, Appendix B, eq. (B.1) (lines 1298–1299) and preceding line 1294.
- **Note**: In eq. (B.1), $T(d_m) = \sum_{p=m}^k \frac{1}{B}(N d_p + \sum_{p'=p}^k (d_{p'} - d_p) i_{p'}')\ln\left[\frac{1 - \sum_{p=m+1}^k i_m'}{1 - \sum_{p=m}^k i_m'}\right]$, the $N d_p$ term retains an undivided factor $N$ despite the $1/N$ rescaling described in line 1301, causing $T(d_m)$ to diverge as $N \to \infty$; additionally, the logarithm evaluates the tail sums at the fixed outer index $m$ (with index $i_m'$) instead of the running summation index $p$.
- **Lean counterexample**: `erratum7_printedAppendixBTime_diverges` in [`Errata.lean`](Papers/arxiv_1207_1057/Errata.lean) proves on the three-family step distribution $d = [10, 5, 2]$, $p = [1/2, 1/4, 1/4]$ ($m = 1, B = 1$) that `printedAppendixBTime 1 N dVals pVals 1 → +∞` as $N \to \infty$ and that even after removing $N$ the fixed-$m$ logarithm expression differs strictly from `coarseningTimeCRL 1 (stepSurvival dVals pVals) (dVals 1)`.
- **Formalized statement**: `coarseningTimeCRL_stepSurvival` and `tendsto_discreteCoarseningTime_div_atTop` in [`ContinuumLaw.lean`](Papers/arxiv_1207_1057/ContinuumLaw.lean), instantiated concretely in `erratum7_repaired_appendixB_witness` in [`Errata.lean`](Papers/arxiv_1207_1057/Errata.lean).

---

### 8. Monotonicity guard for the rightmost shrinking gap in Section 3 (line 787)

- **Source location**: `SSM_RM.tex`, Section 3, line 787 (following eq. (3.5)).
- **Note**: Line 787 claims unconditionally that for solutions (3.4), if $d_l(0) > d_m(0)$ for some $l, m \in \{1, \dots, N\}$, then $d_l(t) > d_m(t)$ for all $t > 0$. By eq. (3.4), $d_i(t) = d_i(0) + (B/N)t$ increases for $i = 1, \dots, N - 1$ while the rightmost gap $d_N(t) = d_N(0) - \frac{B(N-1)}{N}t$ shrinks, so an initially largest rightmost gap $d_N(0) > d_m(0)$ reverses order for $t > (d_N(0) - d_m(0))/B$. Order preservation holds whenever the larger initial gap is not the rightmost gap ($l \ne N$, i.e. `¬ (i : ℕ) + 1 = N` in 0-based `Fin N` indexing).
- **Formalized statement**: `dropletDists_linearMigrationProfile_lt_of_lt` in [`CollisionModel.lean`](Papers/arxiv_1207_1057/CollisionModel.lean) includes the explicit guard `hlast : ¬ (i : ℕ) + 1 = N` (and `redistributeDists_lt_iff` / `redistributeDists_antitone` preserve order among the surviving post-collision distances $1, \dots, N - 1$).

## Source & Attribution

- **Title**: *Coarsening rates for the dynamics of slipping droplets*
- **Author(s)**: Georgy Kitavtsev
- **Copyright**: Copyright © 2012 Georgy Kitavtsev (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1207.1057v1 (`arXiv:1207.1057v1`, source file `SSM_RM.tex`, dated July 4, 2012); DOI: https://doi.org/10.1017/S0956792513000314; Eur. J. Appl. Math 25 (2014) 83-115
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: Sections 1–4 and Appendices A–B of `SSM_RM.tex` are formalized across nine Lean modules under `Papers.arxiv_1207_1057`, covering the five lubrication PDE models and mass conservation, leading-order matched-asymptotic droplet profiles and flux/velocity closures, the reduced ODE hierarchy (strong-slip, $\beta \to \infty$ free-film, and $\beta \to 0$ intermediate-slip systems) together with the $\beta \to \infty$ free-film velocity limit, the exact migration ODE and discrete collision/absorption model, the discrete and continuum coarsening laws and their large-$N$ connection, general inversion of the continuum law, all five initial distance distributions in Sections 4(a)–(e), and eight documented formalization notes with counterexamples and amended theorems.
- **Outside scope**:
  1. **Section 5 numerical experiments**: finite-difference PDE simulations, adaptive fourth-order Runge–Kutta ODE integrations, and $N \approx 10^7$ Monte Carlo sampling comparisons plotted in Figures 4–8 (Section 5).
  2. **Rigorous $\varepsilon \to 0$ error bounds for formal asymptotic expansions**: proving uniform $O(\varepsilon)$ convergence of full PDE solutions to the reduced ODEs (eq. (2.32)) or of eq. (2.34) to the migration subsystem eq. (3.1) is left informal in the paper and not formalized here; instead, Section 2 closures (`FluxClosures.lean`) derive the leading-order jump, flux, and velocity laws from explicit leading-order matching equations.

## Conventions

- **Spatial domain in eq. (1.10)**: `SSM_RM.tex` writes boundary conditions at $x = \pm L$ in eq. (1.10) immediately before integrating over $[0, L]$ in the mass-conservation law; `Models.lean` and `FluxClosures.lean` standardize all five PDE predicates on $(0, L)$ with boundary conditions at $0$ and $L$, matching eq. (1.9) and the $[0, L]$ mass integral.
- **Zero-based droplet indexing (eq. (2.31), (2.33), (3.1))**: Eq. (2.31) sets boundary conditions at $X_0, X_N$, whereas eq. (2.33), (2.35), (2.37) mix 1-based (`1, N`) and 0-based labels (with eq. (2.33) printing $\dot{X}_2 / (\widetilde{d}_{N-1} + 2)$ in the $\dot{P}_N$ equation) and eq. (3.1) writes $i = 2, \dots, N - 1$ before giving $X_i(t)$ for $i = 1, \dots, N - 1$. The Lean ODE predicates index all $N + 1$ droplets uniformly over `Fin (N + 1)` (`0` through `N`), with interior equations over $1 \le j < N$ (`1 ≤ i`, `i + 1 ≤ N` in `IsMigrationODESolution`).
- **Surface tension scaling in eq. (2.15)–(2.16)**: `contactLinePressureJump_eq` retains the explicit $1 / \sqrt{\sigma}$ factor from `integral_univ_contactLineProfile` (Appendix A evaluates $I$ at $\sigma = 1$).
- **Intermediate integration-by-parts display in Section 4(c)**: `SSM_RM.tex` omits the leading minus sign on $-(1/B)\int_0^d [\int_0^x n(y)\,dy](n'(x)/n(x))\,dx$ and prints $-2x\exp(-x^2)$ in the split integrand; `coarseningTimeCRL_erfc_eq` proves the sign-consistent identity leading directly to the paper's $-C - \ln n(d)$ expansion and eq. (4.7).

## Section-to-Module Map

| Source Section / Equations | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2, App. A: eq. (1.1)–(1.10), (2.5), (2.8)–(2.9), (2.16), (2.38) | [`Models.lean`](Papers/arxiv_1207_1057/Models.lean) | `intermolecularPotential`, `disjoiningPressure`, `IsStrongSlipSolution`, `IsFreeFilmSolution`, `integral_const_of_isStrongSlipSolution`, `dropletCoreProfile`, `contactLineIntegral_eq`, `integral_univ_contactLineProfile` |
| Sec. 2: eq. (2.26), (2.28)–(2.37), (2.40) | [`ReducedODEs.lean`](Papers/arxiv_1207_1057/ReducedODEs.lean) | `fluxClosure_iff`, `collisionVolume_conservation`, `collisionPressure_recalibration`, `IsReducedODESolution`, `IsFreeFilmReducedODESolution`, `IsIntermediateSlipReducedODESolution`, `tendsto_reducedODEXRHS_atTop`, `freeFilmLinearRelation_iff` |
| Sec. 1–2: eq. (1.10), (2.5b), (2.11), (2.15), (2.18), (2.25)–(2.28), (2.30) | [`FluxClosures.lean`](Papers/arxiv_1207_1057/FluxClosures.lean) | `integral_const_of_isWeakSlipSolution`, `integral_const_of_isNoSlipSolution`, `integral_const_of_isIntermediateSlipSolution`, `contactLinePressureJump_eq`, `plFlux_eq_closure_of_pressureJumps`, `interiorDropletVelocity_eq_fluxSum`, `interiorDropletVelocity_eq_reducedODEXRHS_of_matching` |
| Sec. 3: eq. (3.1)–(3.5), (3.7)–(3.10) | [`CollisionModel.lean`](Papers/arxiv_1207_1057/CollisionModel.lean) | `IsMigrationODESolution`, `exists_unique_isMigrationODESolution`, `dropletDists_linearMigrationProfile`, `dropletDists_at_collisionTime`, `redistributeDists_antitone`, `iterAbsorb_time_eq_discreteCoarseningTime` |
| Sec. 3, App. B: eq. (3.12)–(3.15), (B.1) | [`ContinuumLaw.lean`](Papers/arxiv_1207_1057/ContinuumLaw.lean) | `survivalFraction`, `coarseningTimeMs7`, `coarseningTimeCRL`, `coarseningTimeMs7_eq_coarseningTimeCRL`, `coarseningTimeMs7_eq_coarseningTimeCRL_survivalFraction`, `coarseningTimeCRL_stepSurvival`, `tendsto_discreteCoarseningTime_div_atTop` |
| Sec. 4(a)–(b): eq. (3.13)–(3.14), (4.1)–(4.6) | [`ExamplesBasic.lean`](Papers/arxiv_1207_1057/ExamplesBasic.lean) | `coarseningInverseDist`, `coarseningRate`, `powerLawDensity`, `coarseningTimeCRL_powerLawSurvival_one`, `coarseningTimeCRL_powerLawSurvival_ne_one`, `coarseningRate_powerLawSurvival_one`, `isEquivalent_coarseningRate_powerLaw_lt_one`, `isEquivalent_coarseningRate_powerLaw_gt_one`, `expDensity`, `isEquivalent_coarseningRate_exp` |
| Sec. 4(c): eq. (4.7) | [`ExamplesGaussian.lean`](Papers/arxiv_1207_1057/ExamplesGaussian.lean) | `gaussDensity`, `survivalFraction_gaussDensity`, `gaussianConstant`, `gaussianConstant_bounds`, `coarseningTimeCRL_erfc_eq`, `isBigO_coarseningTimeCRL_erfc`, `isEquivalent_coarseningRate_gauss` |
| Sec. 4(d)–(e): eq. (4.8)–(4.10) | [`ExamplesNonMonotone.lean`](Papers/arxiv_1207_1057/ExamplesNonMonotone.lean) | `nonMonotoneExpDensity`, `isLocalMax_nonMonotoneExpDensity_three`, `isLittleO_coarseningTimeCRL_nonMonotoneExp`, `isEquivalent_coarseningRate_nonMonotoneExp`, `nonMonotoneMixtureDensity`, `exists_localMax_nonMonotoneMixtureDensity`, `isEquivalent_coarseningRate_nonMonotoneMixture_lt_one`, `isEquivalent_coarseningRate_nonMonotoneMixture_gt_one` |
| Sec. 1–4, App. A–B: formalization notes witnesses & repairs | [`Errata.lean`](Papers/arxiv_1207_1057/Errata.lean) | Compiling counterexamples and amended theorems for Formalization Notes 1–7 (`printedDisjoiningPressure`, `erratum2_contactLineIntegral_ne_printed`, `erratum3_witness_two_families`, `erratum4_*`, `erratum5_*`, `erratum6_*`, `erratum7_*`) |

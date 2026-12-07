# Orbitron. Part I. Stable Orbital Motion of Magnetic Dipole in the Field of Permanent Magnets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Stanislav S. Zub, *"Orbitron. Part I. Stable orbital motion of magnetic dipole in the field of permanent magnets"* (`arXiv:1205.4203v1`, 2012), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Two localized algebraic/typographical discrepancies in `arXiv:1205.4203v1` (Stanislav S. Zub, https://arxiv.org/abs/1205.4203) are documented below together with counterexamples, non-vacuity witnesses, and sharp repairs proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_1205_4203/RelativeEquilibrium.lean`. Neither affects any main theorem or stability inequality of the paper.

### 1. Nonvanishing of $\partial_{c'''} U$ along the Planar Circular Trajectory (`main.tex:443`, `arXiv:1205.4203v1`)

- **Compiled source location**: Subsection 4.1 (*Relative equilibrium*, `main.tex:414`), `main.tex:441-445` (`arXiv:1205.4203v1`).
- **Source statement**: In verifying that a circular trajectory in the symmetry plane $z = 0$ ($c' = 0$) with $\vec{\nu}$ and $\vec{n}$ parallel to $\vec{e}_z$ ($c'' = 0$, $c''' = \pm 1$) satisfies system `(7)`, the text writes that along this trajectory $\partial_{c'} U = \partial_{c''} U = \partial_{c'''} U = 0$.
- **Discrepancy**: While $\partial_{c'} U = 0$ and $\partial_{c''} U = 0$ hold at $(r_0, 0, 0, -1)$, equations `(11)` and `(17)` (`main.tex:371-402`) give
  $$\left.\frac{\partial U}{\partial c'''}\right|_{z_e} = \frac{\lambda_0 h}{2\pi (r_0^2 + h^2)^{3/2}} = K,$$
  which is nonzero whenever $h \ne 0$ and $\lambda_0 \ne 0$. Consistent with this calculation, equation `(22)` (`main.tex:486`) states only $\partial_{c'} U|_{z_e} = \partial_{c''} U|_{z_e} = 0$ (omitting $\partial_{c'''} U$), while equations `(29)` (`main.tex:542`) and `(33)` (`main.tex:568`) record the nonzero value $\partial_{c'''} U|_{z_e} = K$.
- **Lean counterexample & non-vacuity witness**:
  - `Papers.arxiv_1205_4203.erratum_partialDeriv_cTriplePrime_ne_zero`
  - `Papers.arxiv_1205_4203.exists_erratum_partialDeriv_cTriplePrime_witness`
- **Resolution**: In the fourth vector equation of `(7)` (`main.tex:246-248`), $\partial_{c'''} U$ enters only through the cross product $-(\partial_{c'''} U)\,(\vec{\nu} \times \vec{e}_z)$, which vanishes identically whenever $\vec{\nu} \parallel \vec{e}_z$ regardless of the scalar value of $\partial_{c'''} U$. This repaired derivation of `(19)–(20)` is proved in `Papers.arxiv_1205_4203.planarAligned_orbitronVec12`, and all downstream results remain valid.

### 2. Duplicate Multiplier Scaling between Equations `(26)` and `(28)` (`main.tex:518-535`, `arXiv:1205.4203v1`)

- **Compiled source location**: Subsection 4.3 (*Necessary condition of stability and Lagrangian coefficients*, `main.tex:511`), equations `(26)` and `(28)`, `main.tex:518-535` (`arXiv:1205.4203v1`).
- **Source statement**: Equation `(26)` defines $C_1 = \frac{\lambda_1}{2}\vec{\nu}^2$ and $C_2 = \lambda_2(\vec{\nu}, \vec{n})$ with the Lagrange multipliers $\lambda_1, \lambda_2$ already included (consistent with the differentials $dC_1|_{z_e} = -\lambda_1\,\delta\nu_3$ and $dC_2|_{z_e} = \lambda_2(n_0\,\delta\nu_3 - \delta n_3)$ in `(27)`). Equation `(28)` then writes the efficiency function as $\tilde{H} = T + U - \omega j_3 + \lambda_1 C_1 + \lambda_2 C_2$.
- **Discrepancy**: Substituting `(26)` literally into `(28)` multiplies $C_1$ and $C_2$ by $\lambda_1$ and $\lambda_2$ a second time, producing $\frac{\lambda_1^2}{2}\vec{\nu}^2 + \lambda_2^2(\vec{\nu}, \vec{n})$. At the Lagrange multipliers $\lambda_2 = \alpha n_0 - \omega$ and $\lambda_1 = K + n_0(\alpha n_0 - \omega)$ of `(32)` (`main.tex:559-566`), the literal differential $d\tilde{H}_{\mathrm{lit}}|_{z_e}$ has $\delta n_3$-coefficient $\alpha n_0 - \omega - \lambda_2^2 = \lambda_2(1 - \lambda_2)$, which is nonzero whenever $\alpha n_0 - \omega \notin \{0, 1\}$ (in particular throughout the positive-definiteness regime of Subsections 4.6–4.7 and Section 5).
- **Lean counterexample & non-vacuity witness**:
  - `Papers.arxiv_1205_4203.erratum_literalEffHamiltonian_fderiv_ne_zero`
  - `Papers.arxiv_1205_4203.exists_erratum_literalEffHamiltonian_witness`
- **Resolution**: Defining the normalized Casimir invariants $C_1 = \frac{1}{2}|\vec{\nu}|^2$ (`casimirOne`) and $C_2 = \vec{\nu} \cdot \vec{n}$ (`casimirTwo`) in `(28)`,
  $$\tilde{H} = T + U - \omega j_3 + \lambda_1 C_1 + \lambda_2 C_2 = T + U - \omega j_3 + C_1^{\mathrm{scaled}} + C_2^{\mathrm{scaled}},$$
  formalized as `Papers.arxiv_1205_4203.effHamiltonian` (with equivalence `Papers.arxiv_1205_4203.effHamiltonian_eq_add_scaledCasimirs`), makes equations `(29)–(34)` and `(40)–(60)` hold identically as written in the paper.

## Source & Attribution

- **Title**: *Orbitron. Part I. Stable orbital motion of magnetic dipole in the field of permanent magnets*
- **Author(s)**: Stanislav S. Zub
- **Copyright**: Copyright © 2012 Stanislav S. Zub (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1205.4203 (`arXiv:1205.4203v1`); arXiv math-ph (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope and Architecture

The paper studies an axisymmetric rigid magnetic dipole (mass $M$, inverse transverse moment of inertia $\alpha = I_1^{-1}$, magnetic moment $\vec{\mu} = \mu \vec{\nu}$ aligned with its symmetry axis $\vec{\nu}$, intrinsic spin vector $\vec{n}$) moving in the magnetostatic field of two opposite magnetic poles located at $\pm h \vec{e}_z$ on the $z$-axis. Using the Energy–Casimir–Momentum method for noncanonical Poisson systems with $SO(2)$ rotational symmetry, the paper derives explicit geometric and gyroscopic inequalities under which circular planar orbits around the $z$-axis are nonlinearly orbitally stable.

All mathematical definitions, equations of motion, conserved quantities, relative-equilibrium conditions, Hessian quadratic forms, Sylvester determinant criteria, physical spin bounds, and nonlinear orbital stability theorems in Sections 1–5 (`(1)–(60)`) are formalized under standard Lean axioms across six modules in `Papers/arxiv_1205_4203/`:

| Module | Contents & Source Correspondence (`arXiv:1205.4203v1`) |
| :--- | :--- |
| `PhaseSpace.lean` | 12D Euclidean phase space `PhaseSpace` `(1)`, block projections `(xVec, pVec, nuVec, nVec)`, axisymmetric spherical invariants `(6)` (`rRadius`, `radialUnit`, `invCPrime`, `invCDoublePrime`, `invCTriplePrime`), perpendicular projection `projPerp` `(7)`, isometric `Circle` ($SO(2)$) action `rotZPhase`, symmetry orbit `rotOrbit`, and generator `infGenEz` `(18)`. |
| `PoissonStructure.lean` | $12 \times 12$ noncanonical Poisson matrix `orbitronPoissonMatrix` `(2)`, skew-symmetry, Jacobi identity, `isPoissonOperatorField_orbitron`, coordinate/spin Lie–Poisson brackets, Casimir invariants `casimirOne` ($\frac{1}{2}\lvert\vec{\nu}\rvert^2$), `isCasimirInvariant_nuNormSq` ($\lvert\vec{\nu}\rvert^2$), `casimirTwo` ($\vec{\nu}\cdot\vec{n}$), and vertical angular momentum generator `angularMomZ` `(26)` satisfying $\{\cdot, j_3\} = \xi_{e_z}$. |
| `MagneticModel.lean` | Kinetic energy `kineticEnergy`, two-pole field `twoPoleField` (Section 3, eq. `(10)`) and axisymmetric decomposition `(5)` (`twoPoleField_eq_axisymmetric`), pole distances `poleDistInv` `(13)`, potentials `polePotentialInv` `(12)` and `potentialInv` / `potentialCart` `(11)`, partial derivatives `(14)–(17)` (`partialDeriv_polePotentialInv`), Hamiltonian `orbitronHamiltonian` `(3)`, Hamiltonian vector field `orbitronVec` / `orbitronVec12`, conservation of $(H, C_1, C_2, j_3)$ (`hasDerivAt_invariants_along_orbitron`), axisymmetric ODE system `(7)`–`(8)`, and general external-field dipole equations `(7a)`, `(8a)`, `(9)`, and Section 2 torque eq. `(10)` (`generalDipoleHamiltonianVec_blocks`). |
| `RelativeEquilibrium.lean` | Supporting point `suppPoint` / `suppPoint12` `(21)`, pole distance `suppPoleDist` `(24)`, coupling constant `dipoleCouplingK` `(33)`, equilibrium derivatives `(22)–(25)`, circular motion `(18)–(20)` (`secondDeriv_circularOrbitPos_eq_zero`, `hasDerivAt_relEqOrbit_orbitronVec_iff`), conserved-integral differentials `(27)`, repaired efficiency function `effHamiltonian` `(28)`, differentials `(29)–(31)`, Lagrange-multiplier equivalence `fderiv_effHamiltonian_eq_zero_iff` `(32)` and `(34)`, plus counterexamples and repairs for the two localized source discrepancies. |
| `QuadraticForm.lean` | Integral-annihilating variations `IsIntegralKernelVar` `(35)–(36)`, symmetry tangent `infGenEz12_suppPoint12` `(37)` and Hessian kernel `fderiv_snd_effHamiltonian_infGenEz12_eq_zero`, transverse allowable variations `IsAllowableVar` / `allowableVarMap` `(38)–(39)` and direct-sum decomposition `integralKernelVar_decomp`, $8 \times 8$ matrix `basicQuadMatrix` `(40)–(47)` (including both equations numbered `(42)` for $Q_{22}$ and $Q_{44}$) and `(41a)–(42a)`, Hessian theorem `fderiv_snd_effHamiltonian_allowableVarMap`, geometric window `geom_window_iff_diag_pos` `(48)–(49)`, minor determinants `det_basicSubMatrices_eq` `(50)–(57)`, `posDef_basicQuadMatrix_iff` `(58)`, `spin_bound_iff` `(59)–(60)`, `spinGeomFactor` evaluations, and Section 5 Nd-Fe-B realization `exists_ndfeb_orbitron_parameters`. |
| `Stability.lean` | Energy–Casimir–Momentum Lyapunov functional `orbitronLyapunov`, `Circle` slice minimizer `exists_rotZPhase_slice_minimizer`, Finsler slice coercivity and Taylor bounds `exists_orbitronLyapunov_tubular_bounds`, integral-curve stability `orbitron_integralCurve_orbital_stability`, smooth cutoff flow `exists_orbitron_orbitally_stable_flow` (`Flow.IsTwoSidedSetOrbitallyStable`, `Flow.IsSetOrbitallyStable`), global unmodified ODE solutions `exists_orbitron_global_stable_solution`, spin-bound corollary `orbitron_orbital_stability_of_spin_bound`, and Nd-Fe-B existence witness `exists_stable_magnetic_orbital_motion`. |

## Modeling and Notation Notes

1. **Symmetry group notation (`SO(1)` vs. $SO(2) \cong S^1$)**: In `main.tex:184` and `main.tex:422`, the paper refers to the one-parameter group of rotations around the $z$-axis as "$SO(1)$" (indexing by the single angle parameter). Mathematically, planar rotations around a fixed axis in $\mathbb{R}^3$ form $SO(2) \cong S^1$, which is modeled via Mathlib's unit circle group `Circle`.
2. **Sign convention in `(60)`**: Subsection 4.7 derives `(60)` from `(58)` by dividing by $\omega$, using the positive-frequency convention $\omega > 0$ stated in Subsection 4.2 (`main.tex:483`); `spin_bound_iff` records `(hω : 0 < ω)` explicitly.
3. **Duplicate compiled equation numbers in `main.tex`**: The manuscript uses `\leqno(10)` twice—once for the Section 2 torque equation $\dot{\vec{n}} = \vec{\mu} \times \vec{B}$ (`main.tex:284-286`) and once for the Section 3 two-pole magnetic field $\vec{B}(\vec{r})$ (`main.tex:362-367`)—and uses `\leqno(42)` twice in Subsection 4.5, once for $Q_{22}$ (`main.tex:674-675`) and once for $Q_{44} = 1/M$ (`main.tex:676-677`). Both pairs are formalized faithfully and disambiguated by section/entry above.
4. **Section 5 numerical discussion**: Section 5 (`main.tex:863-902`) specifies concrete Nd-Fe-B permanent-magnet parameters (`exists_ndfeb_orbitron_parameters`) and describes numerical Runge–Kutta / Monte-Carlo trajectory explorations in prose. Rather than relying on external orbital-stability axioms or numerical heuristics, `Stability.lean` proves full nonlinear orbital stability analytically under standard Lean axioms (`orbitron_integralCurve_orbital_stability`, `exists_orbitron_global_stable_solution`, `exists_stable_magnetic_orbital_motion`).

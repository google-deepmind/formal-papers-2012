# Existence of Optical Vortices (`arXiv:1209.1449v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yisong Yang and Ruifeng Zhang, *Existence of Optical Vortices*, `arXiv:1209.1449v2`.

## Source & Attribution

- **Title**: *Existence of Optical Vortices*
- **Author(s)**: Yisong Yang, Ruifeng Zhang
- **Copyright**: Copyright © 2012 Yisong Yang, Ruifeng Zhang (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1209.1449 (`arXiv:1209.1449v2`); arXiv math-ph (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean declarations reside inside `namespace Papers.arxiv_1209_1449`, exported by [Papers/arxiv_1209_1449.lean](Papers/arxiv_1209_1449/), and correspond to the compiled text of `main.tex` (up to `\end{document}`; uncompiled post-`\end{document}` draft text is outside compiled scope).

- **Results formalized**:
  - Reduction of the two-dimensional cubic nonlinear Schrödinger equation `(1.1)` under the $n$-vortex ansatz `(1.2)` to the planar elliptic PDE `(4.8)` and radial two-point boundary value problem `(1.3)` on the punctured disk $0 < \|w\| < R$, together with the angular momentum formula $L_z = n P(u)$ `(4.7)`.
  - Construction of the radial vortex Hilbert space $H$ (`VortexSpace R`) on $[0, R]$, compact embeddings into $C([\varepsilon, R])$ and weighted $L^p$ spaces, weak sequential lower semicontinuity, symmetrization (`I(|u|) ≤ I(u)`), and $C^\infty_c(0, R)$ density.
  - **Theorem 2.1 `(i)`–`(iv)`** (`theorem1_part_i`, `theorem1_part_ii`, `theorem1_part_iii`, `theorem1_part_iv`): existence of positive focusing (`s = 1`) solutions $(u, \beta)$ via constrained minimization for $0 < P_0 < 4\pi |n|$, lower estimate `(2.9)`/`(2.42)` on $\beta$, negative-$\beta$ criterion `(2.10)`, and small-power nonexistence `(2.46)`–`(2.47)` for $P(u) \le 1/2$.
  - **Lemmas 3.1–3.3 and Theorem 3.4** (`isPalaisSmale_saddleAction`, `saddleAction_sphere_barrier`, `exists_saddleAction_neg_outside`, `theorem2`): Palais–Smale compactness, mountain-pass geometry, and existence of nontrivial saddle-point solutions for any prescribed propagation constant $\beta \ge V_0^+$.
  - **Section 4 (`s = -1` defocusing case and specializing corollaries, equations `(4.1)`–`(4.10)`)**: unconditional constrained minimization existence and strict positivity (`exists_vortexSolution_defocusing`), defocusing virial identity `(4.3)`, vanishing for $\beta \ge V_0^+$ (`eq_zero_of_defocusing_ge_potPosMax`), sharp Bessel $J_0$ Poincaré upper bound `(4.6)` and divergence $\beta \to -\infty$ as $|n| \to \infty$, Bessel optical lattice potential $V(r) = p J_1(br)^2$, non-positive potential results `(4.9)`–`(4.10)`, and concrete joint-satisfiability non-vacuity witnesses (`nonvacuity_theorem1_focusing`, `nonvacuity_theorem1_part_iv`, `nonvacuity_theorem2_mountainPass`, `nonvacuity_defocusing_besselLattice`).
- **Expository background commentary**: The brief remark in Section 4 noting removable-singularity analyticity at $w = 0$ for real-analytic potentials $V(x,y)$ (citing Yang 2001, Jaffe–Taubes, Plohr) is expository background commentary and is not formalized as a separate analyticity theorem.

## Module Map

| Module | Summary |
| :--- | :--- |
| [Papers/arxiv_1209_1449.lean](Papers/arxiv_1209_1449/) | Top-level umbrella importing all 13 submodules |
| [Defs.lean](Papers/arxiv_1209_1449/Defs.lean) | Potential decompositions `V⁺, V⁻`, `beamPower`, `vortexEnergy`, `IsAdmissible`, `actionFunctional`, `saddleAction`, `IsVortexSolution`, `IsConstrainedMinimizer` |
| [VortexSpace.lean](Papers/arxiv_1209_1449/VortexSpace.lean) | Hilbert space `VortexSpace R`, inner product, `(2.12)`/`(2.21)`–`(2.22)` pointwise bounds, `u(0) = u(R) = 0`, `ofLocalAC`, `ofAdmissible` |
| [RadialCompactness.lean](Papers/arxiv_1209_1449/RadialCompactness.lean) | Evaluation CLMs, weak-to-pointwise and weighted-$L^p$ convergence, weak lsc of `I`, `VortexSpace.abs`, $C^\infty_c(0, R)$ density |
| [Inequalities.lean](Papers/arxiv_1209_1449/Inequalities.lean) | Quartic interpolation `(2.13)`, coercivity `(2.14)`/`(2.17)`, `(2.20)`, `(2.40)`, sphere bounds `(3.12)`/`(3.13)`, virial bound `(2.43)` |
| [TentProfile.lean](Papers/arxiv_1209_1449/TentProfile.lean) | Piecewise linear tent `tentProfile` `(2.34)`, smoothings `tentSmooth` `(3.15)`–`(3.18)`, integrals `(2.35)`–`(2.38)`, action upper bounds `(2.39)`/`(3.21)` |
| [RadialGN.lean](Papers/arxiv_1209_1449/RadialGN.lean) | 2D Ladyzhenskaya inequality and radial Gagliardo--Nirenberg inequality `(2.45)` |
| [BesselPoincare.lean](Papers/arxiv_1209_1449/BesselPoincare.lean) | Positivity of $J_0$ on $[0, r_0)$ and Bessel Poincaré inequality `(4.4)`/`(4.5)` |
| [VariationalDeriv.lean](Papers/arxiv_1209_1449/VariationalDeriv.lean) | $C^\infty$ Fréchet differentiability of `P`, `I`, `I_β`, Lagrange multipliers, Du Bois--Reymond weak-to-classical ODE regularity |
| [Regularity.lean](Papers/arxiv_1209_1449/Regularity.lean) | Boundary decay `(2.27)`, `IsVortexSolution → IsAdmissible`, Pohozaev/virial identity `(2.31)`, interior positivity on `(0, R)` via ODE uniqueness |
| [ConstrainedMin.lean](Papers/arxiv_1209_1449/ConstrainedMin.lean) | Theorem 2.1 `(i)`–`(iv)` and focusing non-positive potential corollaries `(4.9)`–`(4.10)` |
| [MountainPass.lean](Papers/arxiv_1209_1449/MountainPass.lean) | Lemmas 3.1–3.3, Ambrosetti--Rabinowitz mountain-pass setup, Theorem 3.4, and Section 4 non-positive potential specialization |
| [Defocusing.lean](Papers/arxiv_1209_1449/Defocusing.lean) | Defocusing (`s = -1`) existence, `(4.3)`, vanishing for $\beta \ge V_0^+$, Bessel bound `(4.6)` and $\beta \to -\infty$, Bessel lattice and non-positive potential corollaries |
| [VortexPDE.lean](Papers/arxiv_1209_1449/VortexPDE.lean) | `vortexProfile`, `vortexWave` `(1.2)`, equivalence `(1.3) ↔ (4.8) ↔ (1.1)` on `0 < ‖w‖ < R`, angular momentum `(4.7)`, non-vacuity theorems |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_1209_1449
lake exe axioms --module Papers.arxiv_1209_1449
```

## Formalization Notes

Source formalized: Yisong Yang and Ruifeng Zhang, *Existence of Optical Vortices*, `arXiv:1209.1449v2` (`main.tex`, compiled portion lines 1–939 ending at `\end{document}`).

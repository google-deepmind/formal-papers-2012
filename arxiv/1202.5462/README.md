# Propagation of Vortex Electron Wave Functions in a Magnetic Field (`arXiv:1202.5462v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gregg M. Gallatin and Ben McMorran, *Propagation of Vortex Electron Wave Functions in a Magnetic Field*, strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

## Source & Attribution

- **Title**: *Propagation of Vortex Electron Wave Functions in a Magnetic Field*
- **Author(s)**: Gregg M. Gallatin, Ben McMorran
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1202.5462 (`arXiv:1202.5462v1`); DOI: https://doi.org/10.1103/PhysRevA.86.012701; arXiv quant-ph (2012)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all compiled mathematical sections of `ElectronOAM-arXiv.tex` (`arXiv:1202.5462v1`), including Sections 1–5, Equations `(1.1)`–`(1.7)`, `(2.1)`–`(2.10)`, `(3.1)`–`(3.16)`, the nodal-line and wavepacket profiles illustrated in Figures 1–3, and the Section 5 Aharonov–Bohm solenoid potential and `m`-vortex core suppression argument.

In addition to local sign, factor, normalization, branch-cut, and nodal-locus repairs documented in [Formalization Notes](#formalization-notes), `Papers.arxiv_1202_5462.oam_direction_at_cyclotronPeriod_always_parallel` proves under standard Lean axioms that at integer cyclotron periods `t = n τ` the normalized 3D OAM expectation vector remains strictly parallel to the cyclotron velocity (`⟨L_y⟩ / ‖ψ₁‖₂² = +ħ`), refuting the parallel/antiparallel alternation remark at `ElectronOAM-arXiv.tex:511–514` (`arXiv:1202.5462v1`; see [Formalization Notes](#formalization-notes) §7), with no downstream equations affected. Note also factually that in the source figure `OAMFig3.png`, the panel plot labels print `|ψ₀|²` and `Re[ψ₀]` although the plotted two-lobed vortex density, spiral/forked phase fringes, and figure caption depict `ψ₁`.

## Canonical Carriers Reused

- **3D Euclidean space and calculus**: `EuclideanSpace ℝ (Fin 3)` (`Euclid3`), `InnerProductSpace.laplacian` (`Δ`), `PiLp.volume_preserving_toLp`, `MeasurableEquiv.toLp`, `TauCeti.laplacian_eq_sum_fderiv_fderiv_apply`, and `TauCeti.laplacian_eq_traceL`.
- **Relativistic spinors and Pauli algebra**: `TauCeti.realCliffordWeight 1 3`, `TauCeti.diracGamma`, and `TauCeti.pauli`.
- **Free Schrödinger kernel**: `TauCeti.schrodingerKernel` (matched directly to `freePropagator` at `ω = 0`).

## Module Map

| Module | Mathematical Content | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_1202_5462.lean` | Umbrella export | Public re-export of all 11 leaf modules |
| `Papers/arxiv_1202_5462/DiracToSchrodinger.lean` | Sec. 2 `(1.1)`–`(1.7)`: Dirac squaring, symmetric gauge, `g_L = 1`, `g_S = 2` | `diracOp`, `diracSqOp`, `gamma_covDeriv_sq`, `squared_dirac_symmGauge4`, `weakFieldDiracSq4_elim_zero`, `gL_def`, `gS_def` |
| `Papers/arxiv_1202_5462/NonrelativisticLimit.lean` | Sec. 3 `(2.1)`–`(2.2)`: nonrelativistic phase reduction and `(2.2)` repair | `weakFieldScalarSq4_liftToSpacetime`, `weakFieldScalar17_nrPhase_mul`, `nonrelativistic_schrodinger_eq_2_2_repaired`, `schrodinger_eq_2_2_literal_counterexample`, `schrodinger_eq_2_2_literal_false` |
| `Papers/arxiv_1202_5462/MagneticPropagator.lean` | Sec. 3 `(2.5)`–`(2.10)`: rotating-frame Lagrangian, Legendre transform, exact propagator, free limit | `curl3_symmGauge3`, `magneticLagrangian_rotFrame`, `legendre_magneticLagrangian`, `magneticPropagator_solves_schrodinger`, `freePropagator_eq_schrodingerKernel`, `tendsto_magneticPropagator_zero` |
| `Papers/arxiv_1202_5462/GaussianOAMDefs.lean` | Sec. 4 `(3.1)`–`(3.4)`, `(3.6)`, `(3.13)`, `(3.15)`: Gaussian states, OAM ladder operator, coefficients | `commutator_angMomY_div_hbar_ladderOp`, `angMomY_psi0Init`, `angMomY_psi1Init`, `integral_normSq_psi0Init`, `integral_normSq_psi1Init`, `betaZ_3_6_missing_inv_counterexample`, `sqrt_prod_branch_cut_example` |
| `Papers/arxiv_1202_5462/GaussianEvolution.lean` | Sec. 4 `(3.5)`, `(3.7)`–`(3.8)`, `(3.14)`, `(3.16)`: propagator integrals and `[L_z, H] = 0` | `psi0_propagator_integral`, `psi1_feynman_parametric_deriv`, `psi1_propagator_integral`, `psi0Parallel_propagator_integral`, `angMomZ_psi0ParallelEvolved`, `commutator_angMomZ_magneticHamiltonian` |
| `Papers/arxiv_1202_5462/HeisenbergVortex.lean` | Sec. 4 `(3.9)`–`(3.11)`: algebraic vortex factor and Heisenberg raising operator | `vortexFactorRaw_eq_vortexFactor`, `deriv_heisenbergX`, `deriv_heisenbergZ`, `deriv_heisenbergLadderOp`, `heisenbergLadderOp_psi0Evolved`, `heisenbergLadderOp_depends_on_momentum_counterexample` |
| `Papers/arxiv_1202_5462/NodalLineAndOAM.lean` | Sec. 4 `(3.12)`, Fig. 1: rotating coordinates, nodal-line locus, period invariance | `uPerp_cyclotronCenter`, `vortexFactor_eq_zero_iff`, `vortexFactor_eq_zero_iff_first_quarter`, `nodalLine_parallel_velocity_iff`, `vortexFactor_mul_cyclotronPeriod`, `oamfig1_snapshots` |
| `Papers/arxiv_1202_5462/WavepacketModulus.lean` | Sec. 4, Figs. 2–3: breathing widths and exact 3D squared moduli | `sigmaXSq_mul_cyclotronPeriod`, `sigmaYSq_half_cyclotronPeriod`, `normSq_psi0Evolved_eq`, `normSq_psi0Evolved_le_center`, `normSq_psi1Evolved_eq` |
| `Papers/arxiv_1202_5462/WavepacketLimits.lean` | Sec. 4: right-hand limits `t → 0+` and `t → (n τ)+` across cotangent poles | `tendsto_psi0Evolved_zero_right`, `tendsto_psi1Evolved_zero_right`, `psi0PeriodState`, `psi1PeriodState`, `tendsto_psi0Evolved_mul_cyclotronPeriod_right`, `tendsto_psi1Evolved_mul_cyclotronPeriod_right` |
| `Papers/arxiv_1202_5462/ParallelVortexAndSolenoid.lean` | Sec. 2 & Sec. 5: spin vs. OAM helicity and Aharonov–Bohm solenoid states | `spinHelicity_const`, `oamHelicity_nonconst`, `curl3_solenoidExtGauge`, `circle_lineIntegral_solenoidExtGauge`, `angMomZ_psiMParallelInit`, `normSq_psiMParallelInit_core_suppression` |
| `Papers/arxiv_1202_5462/CyclotronPeriodOAM.lean` | Sec. 4: exact 3D OAM expectation vector at `t = n τ` and joint non-vacuity | `integral_normSq_psi0PeriodState`, `integral_normSq_psi1PeriodState`, `expectation_angMomX_psi1PeriodState`, `expectation_angMomY_psi1PeriodState`, `expectation_angMomZ_psi1PeriodState`, `oam_direction_at_cyclotronPeriod_always_parallel`, `nodalLineAndOAM_nonvacuous_witness` |

## Verification

All declarations live in `namespace Papers.arxiv_1202_5462` and build with zero `sorry`s and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_1202_5462'
```

## Formalization Notes

The following discrepancies in `ElectronOAM-arXiv.tex` (`arXiv:1202.5462v1`, *Propagation of Vortex Electron Wave Functions in a Magnetic Field*, by Gregg M. Gallatin and Ben McMorran) are documented with explicit Lean 4 counterexamples and repaired formulations inside `namespace Papers.arxiv_1202_5462` strictly under standard Lean axioms.

### 1. Factor of `1/(2m)` in the Nonrelativistic Schrödinger Equation `(2.2)`

- **Source location**: Equation `(2.2)`, `ElectronOAM-arXiv.tex:220` (`arXiv:1202.5462v1`).
- **Discrepancy**: Substituting the rest-mass oscillatory ansatz `φ(r, t) = exp(-i m c² t / ħ) ψ(r, t)` (`(2.1)`) into the weak-field spinless Klein–Gordon–OAM equation `(1.7)` (`(ħ² (c⁻² ∂_t² - ∂_i²) - e B · L + m² c²) φ = 0`) and dropping `∂_t² ψ` yields `(i ħ ∂_t + ħ²/(2m) ∂² + (e / (2m)) B · L) ψ = 0`, whereas `(2.2)` omits the `1/(2m)` divisor on `e B · L`.
- **Lean verification** (`Papers/arxiv_1202_5462/NonrelativisticLimit.lean`):
  - Counterexample and refutation: `Papers.arxiv_1202_5462.schrodinger_eq_2_2_literal_counterexample`, `Papers.arxiv_1202_5462.schrodinger_eq_2_2_literal_false`.
  - Repaired reduction: `Papers.arxiv_1202_5462.nonrelativistic_schrodinger_eq_2_2_repaired`.

### 2. Sign Conventions and Canonical Momentum in `(2.5)`–`(2.8)`

- **Source locations**: Equations `(1.1)`, `(1.6)`–`(1.7)`, `(2.5)`–`(2.8)` and prose at `ElectronOAM-arXiv.tex:122–123, 180–191, 251, 260, 267, 275–281, 297, 495–497, 755–759` (`arXiv:1202.5462v1`).
- **Discrepancy**:
  1. **Minimal-coupling sign split (`s = +1` vs. `s = -1`)**: With `A = (-B y / 2, B x / 2, 0)` (`symmGauge3 B`, `B = (0, 0, B)`), the source splits across two opposite minimal-coupling sign conventions (`magneticLagrangian s` and `magneticHamiltonian s` for `s ∈ {+1, -1}`):
     - **`s = +1`** (`L_+ = ½ m v² + e A · v = ½ m v² + (e B / 2) ε_{ij} x_i v_j`, `H_+ = (P - e A)² / (2m) = -(ħ²/(2m)) Δ - (ω/2) L_z + (1/8) m ω² (x² + y²)`): governs `(1.1)` (`D_μ = ħ ∂_μ - i e A_μ`), `(1.4)`–`(1.7)`, repaired `(2.2)`, `(2.6)`, `(2.7)` (`rotFrame` with angle `+(e B / (2m)) t`), and the Hamiltonian prose `(P - e A)² / (2m)` at lines 266–267, 495–497, and 755–759.
     - **`s = -1`** (`L_- = ½ m v² - e A · v = ½ m v² - (e B / 2) ε_{ij} x_i v_j`, `H_- = (P + e A)² / (2m) = -(ħ²/(2m)) Δ + (ω/2) L_z + (1/8) m ω² (x² + y²)`): governs `(2.5)` (`½ m v² - e A · v`), `(2.8)` (`+m ω (x y' - y x')`, verified in `magneticPropagator_solves_schrodinger` to solve the `+(ω/2) L_z` Schrödinger equation of `magneticHamiltonian (-1)` / `hamiltonianPlus`), and all of Section 4 (`(3.5)`–`(3.15)` and the counterclockwise orbit centered at `(-R, 0)` in Figure 1).
  2. **Canonical vs. kinetic momentum at line 267**: Line 267 states `H = (p - e A)² / (2m)` with `p = m ∂_t x`, conflating kinetic momentum `m v` with canonical momentum `p = ∂L/∂v = m v + s e A`; only the canonical momentum satisfies the Legendre identity `p · v - L = ‖p - s e A‖² / (2m)`.
  3. **Opposite cross-phase propagator sign**: Reversing the cross-term sign `+m ω (x y' - y x')` in `(2.8)` to `-m ω (x y' - y x')` (`magneticPropagatorOppositeCross`) corresponds to the `s = +1` (`-(ω/2) L_z`) Schrödinger operator of `(1.1)`–`(1.7)`, `(2.2)`, `(2.6)`, `(2.7)`, and `(3.16)`, and therefore does not solve the `+(ω/2) L_z` Schrödinger equation solved by `(2.8)`.
- **Lean verification** (`Papers/arxiv_1202_5462/MagneticPropagator.lean`, `Papers/arxiv_1202_5462/GaussianEvolution.lean`, `Papers/arxiv_1202_5462/HeisenbergVortex.lean`):
  - Counterexamples: `Papers.arxiv_1202_5462.lagrangian_sign_mismatch_counterexample`, `Papers.arxiv_1202_5462.canonical_momentum_slip_counterexample`, `Papers.arxiv_1202_5462.canonical_momentum_hamiltonian_slip_counterexample`, `Papers.arxiv_1202_5462.magneticPropagator_opposite_cross_counterexample`.
  - Parameterized and verified statements: `Papers.arxiv_1202_5462.hasFDerivAt_magneticLagrangian_vel`, `Papers.arxiv_1202_5462.legendre_magneticLagrangian`, `Papers.arxiv_1202_5462.magneticLagrangian_rotFrame`, `Papers.arxiv_1202_5462.magneticPropagator_solves_schrodinger`, `Papers.arxiv_1202_5462.magneticHamiltonian_neg_one_eq_schrodinger`.

### 3. Missing Reciprocal `⁻¹` on `β_z` in `(3.6)` and `(3.15)`

- **Source locations**: Equations `(3.6)` and `(3.15)`, `ElectronOAM-arXiv.tex:426, 744` (`arXiv:1202.5462v1`).
- **Discrepancy**: Both `(3.6)` and `(3.15)` omit the exponent `⁻¹` on `β_z = (1/σ² - i m / (ħ t))⁻¹` (and `β_z = (1/L² - i m / (ħ t))⁻¹`), whereas `β_x`, `β_y`, and `β_ρ` carry `⁻¹` and all Gaussian completion formulas require the reciprocal.
- **Lean verification**:
  - Counterexample (`Papers/arxiv_1202_5462/GaussianOAMDefs.lean`): `Papers.arxiv_1202_5462.betaZ_3_6_missing_inv_counterexample`.
  - Repaired definitions and propagator integrals: `Papers.arxiv_1202_5462.betaZ`, `Papers.arxiv_1202_5462.betaZParallel`, `Papers.arxiv_1202_5462.psi0_propagator_integral`, `Papers.arxiv_1202_5462.psi0Parallel_propagator_integral`.

### 4. Principal Square-Root Branch Cut in `(3.5)`, `(3.8)`, and `(3.14)`

- **Source locations**: Equations `(3.5)`, `(3.8)`, and `(3.14)`, `ElectronOAM-arXiv.tex:408, 452, 728` (`arXiv:1202.5462v1`).
- **Discrepancy**: Writing the product of the three 1D Gaussian normalization integrals as a single combined square root `√((2π)³ β_x β_y β_z)` flips sign by `-1` under the principal complex square-root branch whenever `arg β_x + arg β_y + arg β_z > π` (all three `β` factors lie in the first quadrant).
- **Lean verification**:
  - Counterexample (`Papers/arxiv_1202_5462/GaussianOAMDefs.lean`): `Papers.arxiv_1202_5462.sqrt_prod_branch_cut_example`.
  - Factorized 1D prefactors (`Papers/arxiv_1202_5462/GaussianEvolution.lean`): `Papers.arxiv_1202_5462.psi0_propagator_integral`, `Papers.arxiv_1202_5462.psi1_propagator_integral`, `Papers.arxiv_1202_5462.psi0Parallel_propagator_integral`.

### 5. Stray Normalization Factor `N` in `(3.7)`

- **Source location**: Equation `(3.7)`, `ElectronOAM-arXiv.tex:433, 436, 439` (`arXiv:1202.5462v1`).
- **Discrepancy**: `(3.7)` prints an extra factor `N` in front of `∫ d³r' K(r, t, r', 0) (∂_{x'} - i ∂_{z'}) ψ₀(r', 0)`, even though `K` already includes the propagator normalization and `ψ₀(r', 0)` already includes `(π σ² √(π L²))⁻¹/²` (their product is `N` as factored in `(3.5)`).
- **Lean verification** (`Papers/arxiv_1202_5462/GaussianEvolution.lean`):
  - Counterexample: `Papers.arxiv_1202_5462.psi1_eq_3_7_stray_N_counterexample`.
  - Repaired identities: `Papers.arxiv_1202_5462.psi1_feynman_parametric_deriv`, `Papers.arxiv_1202_5462.psi1_propagator_integral`.

### 6. Hamiltonian Sign Convention and State Scope in `(3.11)`

- **Source location**: Equation `(3.11)` and lines 495–497, `ElectronOAM-arXiv.tex:486–497` (`arXiv:1202.5462v1`).
- **Discrepancy and scope note**:
  1. **Hamiltonian sign convention at lines 495–497**: Lines 495–497 write `H = (P - e A(R))² / (2m)` ("corresponding to the Lagrangian `(2.6)`"), which is the `s = +1` Hamiltonian (`-(ω/2) L_z`), whereas `(2.8)` and the Section 4 time evolution `(3.5)`–`(3.11)` are generated by the `s = -1` Hamiltonian `hamiltonianPlus = (P + e A(R))² / (2m) = magneticHamiltonian (-1)` (`+(ω/2) L_z`, verified in `magneticHamiltonian_neg_one_eq_schrodinger`, `magneticPropagator_solves_schrodinger`, and `deriv_heisenbergLadderOp`).
  2. **State scope of `(3.11)`**: Equation `(3.11)` applies `e^{-i H t / ħ} (-X + i Z) e^{i H t / ħ}` specifically to `e^{-i H t / ħ} |ψ₀⟩` (and `f(r, t)` explicitly depends on the initial width `σ` of `|ψ₀⟩`). Because `heisenbergLadderOp` involves momentum derivatives, `heisenbergLadderOp φ = f · φ` holds specifically on `psi0Evolved` (independent of `L` and `R`) and does not act as coordinate multiplication by `f` on arbitrary smooth states such as plane waves.
- **Lean verification** (`Papers/arxiv_1202_5462/HeisenbergVortex.lean`, `Papers/arxiv_1202_5462/GaussianEvolution.lean`):
  - Hamiltonian match and Heisenberg ODEs: `Papers.arxiv_1202_5462.magneticHamiltonian_neg_one_eq_schrodinger`, `Papers.arxiv_1202_5462.deriv_heisenbergX`, `Papers.arxiv_1202_5462.deriv_heisenbergZ`, `Papers.arxiv_1202_5462.deriv_heisenbergLadderOp`.
  - State-specific `(3.11)` identity and plane-wave scope clarification: `Papers.arxiv_1202_5462.heisenbergLadderOp_psi0Evolved`, `Papers.arxiv_1202_5462.heisenbergLadderOp_depends_on_momentum_counterexample`.

### 7. Nodal-Line Plane Characterization `(3.12)` and Period-`τ` OAM Orientation (`ElectronOAM-arXiv.tex:500–514`)

- **Source locations**: Equation `(3.12)` and accompanying text, `ElectronOAM-arXiv.tex:500–514` (`arXiv:1202.5462v1`).
- **Discrepancy**:
  1. **Off-plane nodes on the collinearity-determinant locus**: The nodal equation `f(r, t) = 0` forces `z = 0` and `cos(ω t / 2) x + sin(ω t / 2) y = 0` provided `ω = 0` or the 2×2 real/imaginary determinant `cos(ω t / 2) + (2 ħ² t / (m² ω σ⁴)) sin(ω t / 2)` is nonzero. When that determinant vanishes (e.g., at `t = 0.75 τ` when `3 π ħ² = m² ω² σ⁴`), `f` and `ψ₁` also vanish along an oblique line off `z = 0`.
  2. **Lack of parallel/antiparallel alternation at `t = n τ`**: Lines 511–514 state that at `t = n τ` (`n = 0, 1, 2, ...`) the OAM direction switches between parallel and antiparallel to the direction of propagation. In fact, because the denominator `sin(ω t / 2) (2ħ / (i m ω σ²)) - cos(ω t / 2)` in `(3.9)` changes sign alongside the numerator over each period `τ = 2π / ω`, in the `xy`-plane `f(r, n τ) = -x` for every `n : ℕ` (never `(-1)^n`), and exact 3D integration shows that the normalized OAM expectation vector `(⟨L_x⟩, ⟨L_y⟩, ⟨L_z⟩) / ‖ψ₁(·, n τ)‖₂² = (0, ħ, 0)` remains strictly parallel to the cyclotron velocity `(0, ω R, 0)` for every `n : ℕ`.
- **Lean verification** (`Papers/arxiv_1202_5462/NodalLineAndOAM.lean`, `Papers/arxiv_1202_5462/CyclotronPeriodOAM.lean`):
  - Counterexamples and refutations: `Papers.arxiv_1202_5462.vortexFactor_eq_zero_of_det_eq_zero`, `Papers.arxiv_1202_5462.vortexFactor_eq_zero_plane_counterexample`, `Papers.arxiv_1202_5462.vortexFactor_add_cyclotronPeriod_xy_neg_counterexample`, `Papers.arxiv_1202_5462.oam_direction_at_cyclotronPeriod_always_parallel`.
  - Repaired statements: `Papers.arxiv_1202_5462.vortexFactor_eq_zero_iff`, `Papers.arxiv_1202_5462.oamfig1_snapshots`, `Papers.arxiv_1202_5462.vortexFactor_mul_cyclotronPeriod`, `Papers.arxiv_1202_5462.expectation_angMomY_psi1PeriodState`.

### 8. Missing `1/2` Factor in `(3.14)`

- **Source location**: Equation `(3.14)`, `ElectronOAM-arXiv.tex:735` (`arXiv:1202.5462v1`).
- **Discrepancy**: In the parallel-propagation Gaussian exponent, `-β_z (m/(ħ t))² (z - p t / m)²` omits the `1/2` factor from completing the square `- (1/2) β_z α_z²`.
- **Lean verification** (`Papers/arxiv_1202_5462/GaussianEvolution.lean`):
  - Counterexample: `Papers.arxiv_1202_5462.psi0Parallel_eq_3_14_missing_half_counterexample`.
  - Repaired integral: `Papers.arxiv_1202_5462.psi0Parallel_propagator_integral`.

### 9. Scalar-Potential Coefficient in Expanded Hamiltonian at Line 759

- **Source location**: `ElectronOAM-arXiv.tex:759` (`arXiv:1202.5462v1`).
- **Discrepancy**: With `A_i = -(B/2) ε_{ij} X_j` (`symmGauge3 B`), expanding `H = (P - e A)² / (2m)` yields `(e² B² / (8m)) (X² + Y²)` (`(½ B)² / (2m) = B² / (8m)`), whereas line 759 prints `(e² B² / (2m)) (X² + Y²)`. Both expressions still commute with `L_z`.
- **Lean verification** (`Papers/arxiv_1202_5462/GaussianEvolution.lean`):
  - Counterexample: `Papers.arxiv_1202_5462.hamiltonian_line759_coeff_counterexample`.
  - Repaired expansion and commutator: `Papers.arxiv_1202_5462.magneticHamiltonian_eq_covariantMomentumSq`, `Papers.arxiv_1202_5462.commutator_angMomZ_magneticHamiltonian`.

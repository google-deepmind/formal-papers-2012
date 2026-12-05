# Formalization of `arXiv:1209.5572v1`

Lean 4 formalization of:

> **Ahmedou Yahya ould Mohameden and Mohamed Vall Ould Moustapha**,
> *An intertwining operator for the harmonic oscillator and the Dirac operator with application to the heat and wave kernels*,
> `arXiv:1209.5572v1` (`main.tex`).

## Formalization Notes

This document records the compiled statement discrepancies encountered during the Lean 4 formalization of:

> Ahmedou Yahya ould Mohameden and Mohamed Vall Ould Moustapha,
> *An intertwining operator for the harmonic oscillator and the Dirac operator with application to the heat and wave kernels*,
> `arXiv:1209.5572v1` (`main.tex`, lines `1-291`, ending at `\end{document}`).

Every counterexample and disproof theorem below lives in `namespace Papers.arxiv_1209_5572` and is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Proposition 3.2 — Sign Flip on `X < X'` for the Dirac Wave Kernel (`main.tex:145-162`)

* **Compiled source**: `main.tex:145-162` (`arXiv:1209.5572v1`), equations `(3.2)`, `(3.2)'`, `(3.3)`, `(3.4)`.
* **Note**: Proposition 3.2 defines
  `W(t, X, X') = (t / √(4π |X - X'|)) exp(-t² / (4|X - X'|)) U(1, 3/2, t² / (4|X - X'|))` (`(3.2)`)
  and `(2 / √π) Erfc(t / √(4|X - X'|))` (`(3.2)'`), and claims that `W` satisfies `∂_t² W = ∂_X W` across the off-diagonal locus `t > 0, X ≠ X'`. While `(3.2)` and `(3.2)'` are identically equal (`Papers.arxiv_1209_5572.proposition_3_2_eq_erfc`) and solve `∂_t² W = ∂_X W` on the right half-space `X > X'` (`Papers.arxiv_1209_5572.proposition_3_2_pde_right`), the absolute value `|X - X'|` causes `∂_X W` to change sign when `X < X'`, yielding the opposite-sign equation `∂_t² W = -∂_X W` (`Papers.arxiv_1209_5572.proposition_3_2_pde_left_neg`). In the proof (`main.tex:153`), the substitution `z = -t² / (4(X - X'))` drops the absolute value in `(3.2)`.
* **Formal disproof & non-vacuity**:
  - `Papers.arxiv_1209_5572.proposition_3_2_disproof` (`DiracKernels.lean`): refutes `∀ t X X', 0 < t → X ≠ X' → ∂_t² W(t, X, X') = ∂_X W(t, X, X')` at `(t, X, X') = (1, 0, 1)`.
  - `Papers.arxiv_1209_5572.proposition_3_2_standingHypotheses_nonvacuous` (`DiracKernels.lean`): witnesses non-vacuity of the standing hypotheses `0 < t ∧ X ≠ X'`.
* **Downstream results not formalized**: Theorem 4.1 `(4.2)` (general `(WD)` wave propagator formula, `main.tex:194`), Theorem 4.4 (`(4.9)`, `main.tex:223-226`), and Corollary 4.5 wave kernel `\widetilde{w}_a` (`main.tex:239`).

---

### 2. Theorem 3.3 — Dirac Wave Cauchy Integral `(3.5)` Fails `(WD)` (`main.tex:164-180`)

* **Compiled source**: `main.tex:164-180` (`arXiv:1209.5572v1`), equations `(3.5)`–`(3.9)`.
* **Note**: Theorem 3.3 states that `V(t, X) = ∫_{|X - X'| < t/2} W(t, X, X') V₀(X') dX'` (`(3.5)`) is the unique solution of `(WD)` (`∂_t² V = ∂_X V`, `V(t, X) → 0`, `∂_t V(t, X) → V₀(X)` as `t → 0⁺`) for `V₀ ∈ C₀^∞(ℝ)`. The initial limit `V(t, X) → 0` holds (`Papers.arxiv_1209_5572.theorem_3_3_tendsto_zero`), and the right derivative at `t = 0` satisfies `V(t, X) / t → V₀(X)` as `t → 0⁺` (`Papers.arxiv_1209_5572.theorem_3_3_tendsto_div_t`, rather than `∂_t V(t, X) → V₀(X)`); moreover, for `V₀ ≡ 1` on `[-1, 1]` the integral evaluates in closed form on `0 < t < 1, |X| < 1/2` independently of `X` (`Papers.arxiv_1209_5572.diracWaveIntegral_eq_of_eq_one_on_Icc`). Consequently `∂_X V(1/8, 0) = 0`, whereas `∂_t² V(1/8, 0) = (4 / √π)(Erfc(1/4) - (3/2) exp(-1/16)) < 0`, so `V` does not solve `∂_t² V = ∂_X V` in `(WD)`.
* **Formal disproof & non-vacuity**:
  - `Papers.arxiv_1209_5572.theorem_3_3_disproof` (`DiracKernels.lean`): refutes `∀ V₀, ContDiff ℝ ∞ V₀ → HasCompactSupport V₀ → IsWaveDiracSol V₀ (diracWaveIntegral V₀)` via a smooth compactly supported `ContDiffBump` function equal to `1` on `[-1, 1]`.
  - `Papers.arxiv_1209_5572.theorem_3_3_standingHypotheses_nonvacuous` (`DiracKernels.lean`): constructs the explicit `C₀^∞(ℝ)` witness satisfying all standing hypotheses with `V₀ 0 ≠ 0`.
* **Downstream results not formalized**: Theorem 4.1 `(4.2)` (general `(WD)` wave propagator formula, `main.tex:194`), Theorem 4.4 (`(4.9)`, `main.tex:223-226`), and Corollary 4.5 wave kernel `\widetilde{w}_a` (`main.tex:239`).

---

### 3. Theorem 4.2 — Typographical Prefactor and Sign Discrepancy in `(4.4)` (`main.tex:203-221`)

* **Compiled source**: `main.tex:203-221` (`arXiv:1209.5572v1`), Theorem 4.2 `(4.3)`–`(4.8)` and Remark 4.3.
* **Note**: The displayed kernel `H_a(t, x, x')` in `(4.4)` (`main.tex:207`) prints the prefactor `a √(2/π)` (instead of `√(a/π)`) and omits the `-a` factor in the exponent numerator, writing `(e^{at} x - e^{-at} x')² / (e^{2at} - e^{-2at}) + (a/2)(x² - x'²)` instead of `-a (e^{at} x - e^{-at} x')² / (e^{2at} - e^{-2at}) + (a/2)(x² - x'²)`. The missing minus sign produces positive quadratic growth in `x, x'` and fails `(HLᵃ)`.
* **Formal counterexample**:
  - `Papers.arxiv_1209_5572.theorem_4_2_literal_disproof` (`OscillatorHeatDisproof.lean`): disproves that `literalHeatKernel44` solves `(HLᵃ)` even for `a = 1` and a smooth compactly supported nonnegative `ContDiffBump` initial datum.
* **Formalization**: Following the derivation `(4.5)`–`(4.8)` and Remark 4.3 (`main.tex:219-221`), the corrected `(4.4)` kernel coincides algebraically with Mehler's heat kernel `K_a` in `(1.3)` (`Papers.arxiv_1209_5572.mehlerHeatKernel_eq_repaired_44` in `MehlerKernel.lean`). Using `mehlerHeatKernel` (`mehlerHeatSol`), Theorem 4.2 is formally established for existence (`Papers.arxiv_1209_5572.theorem_4_2_repaired_exists` in `OscillatorHeat.lean`) and `L²`-energy uniqueness (`Papers.arxiv_1209_5572.theorem_4_2_repaired_unique` and `Papers.arxiv_1209_5572.mehlerHeatSol_hasHeatOscEnergyDecay` in `OscillatorHeatUnique.lean`).

---

### 4. Corollary 4.5 — Grushin Heat Kernel Integral Convergence (`main.tex:235-238`)

* **Compiled source**: `main.tex:235-238` (`arXiv:1209.5572v1`), Corollary 4.5 `\widetilde{H}`.
* **Note**: Corollary 4.5 defines the Grushin heat kernel by Fourier inversion `\widetilde{H}(t, x, y, x', y') = (2π)⁻¹ ∫_ℝ e^{i(y - y')a} H_a(t, x, x') da` using the kernel from `(4.4)`. With the literal misprinted `literalHeatKernel44`, the integrand is not integrable over `a ∈ ℝ` (`Papers.arxiv_1209_5572.grushinHeatKernel_literal_44_not_integrable` in `GrushinHeat.lean`). Moreover, to integrate over both positive and negative frequencies `a ∈ ℝ` and obtain a real symmetric kernel, `K_a` must be evaluated at `|a|` (`mehlerHeatKernel |a| t x x'`).
* **Formalization**: Defining `grushinHeatKernel` and `grushinHeatKernelReal` with `mehlerHeatKernel |a| t x x'` yields a convergent, real-valued, symmetric kernel solving the Grushin heat PDE (`Papers.arxiv_1209_5572.grushinHeatKernelReal_pde`, `Papers.arxiv_1209_5572.grushinHeatKernelReal_pde_tauCeti` in `GrushinHeat.lean`) and the Grushin heat Cauchy problem (`Papers.arxiv_1209_5572.corollary_4_5_heat_sol`, `Papers.arxiv_1209_5572.corollary_4_5_heat_sol_tauCeti`, `Papers.arxiv_1209_5572.corollary_4_5_heat_nonvacuous` in `GrushinHeatCauchy.lean`).

## Source & Attribution

- **Title**: *An intertwining operator for the harmonic oscillator and the Dirac operator with application to the heat and wave kernels*
- **Author(s)**: Ahmedou Yahya ould Mohameden, Mohamed Vall Ould Moustapha
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1209.5572 (`arXiv:1209.5572v1`); arXiv math-ph (2012)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All Lean declarations reside in `namespace Papers.arxiv_1209_5572` and verify strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical carriers from `Mathlib` (`Real.fourierIntegral`, `SchwartzMap`, `ContDiffBump`), `TauCeti` (`TauCeti.Real.erfc`, `SchwartzMap.gaussian`), and `PaperLib` (`Complex.tricomiU`, `Real.mehlerKernel`, `TauCeti.Real.integral_Ioi_exp_neg_sq`, `TauCeti.PDE.grushinLaplacian`).

The compiled source scope is `main.tex:1-291` (stopping at `\end{document}` on line 291; trailing post-`\end{document}` text on lines 292–480 is uncompiled). Within the compiled text:

- **Sound sections and heat-kernel theory**: Sections 1–2 (`(1.1)`–`(1.10)`, `𝒮_a(ℝ)`, Definition 2.1, Lemma 2.2, Proposition 2.3, left inverse `T⁻¹ T = id`), Proposition 3.1 (`(HD)`), Theorem 4.1 `(4.1)`, and Remark 4.3 (`(1.3)`) are formalized faithfully.
- **Repaired discrepancies**: Theorem 4.2 formula `(4.4)` and Corollary 4.5 heat kernel `\widetilde{H}_a` contain typographical sign/prefactor discrepancies in the literal display `(4.4)` (`main.tex:207`). Both literal formulas are shown not to hold as stated by formal counterexamples, and the repaired Mehler-based formulas (`mehlerHeatKernel` `(1.3)` and `grushinHeatKernelReal` with `K_{|a|}`) are proved to solve `(HLᵃ)` (with `L²`-energy uniqueness) and the Grushin heat Cauchy problem (`IsHeatGrushinSol`), respectively.
- **Refuted Dirac wave results and omitted dependent wave results**: Proposition 3.2 (wave PDE for `W(t, X, X')` across `X ≠ X'`) and Theorem 3.3 (wave Cauchy solution `V(t, X)` for `(WD)`) are refuted under their stated hypotheses, and the three downstream wave results depending directly on `(WD)` / `(3.2)`–`(3.5)` are omitted.

## Refuted Key Results

* **Proposition 3.2** (`main.tex:145-162`, `arXiv:1209.5572v1`): while `(3.2)` equals `(3.2)'` (`Papers.arxiv_1209_5572.proposition_3_2_eq_erfc`) and solves `∂_t² W = ∂_X W` on `X > X'` (`Papers.arxiv_1209_5572.proposition_3_2_pde_right`), on `X < X'` the absolute value `|X - X'|` flips the spatial derivative sign (`Papers.arxiv_1209_5572.proposition_3_2_pde_left_neg`), refuting the global `X ≠ X'` PDE claim in `Papers.arxiv_1209_5572.proposition_3_2_disproof` (with standing-hypothesis non-vacuity `Papers.arxiv_1209_5572.proposition_3_2_standingHypotheses_nonvacuous`). See [Formalization Notes](#formalization-notes).
* **Theorem 3.3** (`main.tex:164-180`, `arXiv:1209.5572v1`): the integral `V(t, X)` in `(3.5)` satisfies `V(t, X) → 0` (`Papers.arxiv_1209_5572.theorem_3_3_tendsto_zero`) and `V(t, X) / t → V₀(X)` (`Papers.arxiv_1209_5572.theorem_3_3_tendsto_div_t`) as `t → 0⁺`, yet fails `∂_t² V = ∂_X V` even for `V₀ ∈ C₀^∞(ℝ)` in `Papers.arxiv_1209_5572.theorem_3_3_disproof` (with `C₀^∞(ℝ)` witness `Papers.arxiv_1209_5572.theorem_3_3_standingHypotheses_nonvacuous`). See [Formalization Notes](#formalization-notes).

Downstream results not formalized (depend on refuted Proposition 3.2 and Theorem 3.3): Theorem 4.1 `(4.2)` general `(WD)` wave propagator formula (`main.tex:194`; only the ground-state Hermite wave mode check `Papers.arxiv_1209_5572.intertwiningT_wave_groundState` is formalized), Theorem 4.4 (`(4.9)`, `main.tex:223-226`), and Corollary 4.5 wave kernel `\widetilde{w}_a` (`main.tex:239`).

## Repaired Key Results

* **Theorem 4.2, literal `(4.4)` (`main.tex:203-217`)**: `Papers.arxiv_1209_5572.theorem_4_2_literal_disproof` shows `literalHeatKernel44` fails `(HLᵃ)` even for `a = 1` and `u₀ ∈ C₀^∞(ℝ)`. Using the repaired `(4.4)` kernel (`mehlerHeatKernel` `(1.3)`, matched algebraically in `Papers.arxiv_1209_5572.mehlerHeatKernel_eq_repaired_44`), existence and `L²`-energy uniqueness are proved in `Papers.arxiv_1209_5572.theorem_4_2_repaired_exists`, `Papers.arxiv_1209_5572.theorem_4_2_repaired_unique`, and `Papers.arxiv_1209_5572.mehlerHeatSol_hasHeatOscEnergyDecay`. See [Formalization Notes](#formalization-notes).
* **Corollary 4.5, Grushin heat kernel `\widetilde{H}_a` (`main.tex:235-238`)**: `Papers.arxiv_1209_5572.grushinHeatKernel_literal_44_not_integrable` shows that substituting literal `literalHeatKernel44` yields a non-integrable Fourier integral. Repairing with `mehlerHeatKernel |a|` gives `grushinHeatKernelReal`, which solves the Grushin heat PDE (`Papers.arxiv_1209_5572.grushinHeatKernelReal_pde`, `Papers.arxiv_1209_5572.grushinHeatKernelReal_pde_tauCeti`) and the Grushin heat Cauchy problem (`Papers.arxiv_1209_5572.corollary_4_5_heat_sol`, `Papers.arxiv_1209_5572.corollary_4_5_heat_sol_tauCeti`, `Papers.arxiv_1209_5572.corollary_4_5_heat_nonvacuous`). See [Formalization Notes](#formalization-notes).

## Compiled Source Coverage (`main.tex:1-291`)

| Source Item (`main.tex`) | Status | Lean Declaration(s) |
|:--- |:--- |:--- |
| `(1.1)`–`(1.2)` (`59-60`) | Formalized | `harmonicOscOp`, `harmonicOscOpReal`, `diracOp`, `diracOpReal` |
| `(HD)`, `(WD)`, `(HLᵃ)` (`64-78`) | Formalized | `IsHeatDiracSol`, `IsWaveDiracSol`, `IsHeatOscSol` |
| `𝒮_a(ℝ)` (`83`) | Formalized | `IsSchwartzSa`, `isSchwartzSa_nonempty`, `IsSchwartzSa.toSchwartzWeight`, `IsSchwartzSa.harmonicOscOp` |
| `(1.3)` (`85`) | Formalized | `mehlerHeatKernel`, `mehlerHeatKernel_eq_paperLib_mehlerKernel`, `mehlerHeatKernel_pde` |
| `(1.5)`–`(1.10)` (`95-103`) | Formalized | `fourierPaper`, `fourierInvPaper`, `erfcPaper`, `fourierPaper_comp_mul`, `fourierInvPaper_gaussian`, `erfcPaper_eq_tricomiU_one_three_halves`, `erfcPaper_eq_tricomiU_half_half` |
| Definition 2.1 (`107-108`) | Formalized | `IsIntertwiningOperator` |
| Lemma 2.2 `(2.2)`–`(2.8)` (`110-130`) | Formalized | `harmonicOscOp_exp_mul`, `fourierPaper_conjugated_osc`, `fourier_euler_conjugation`, `lemma_2_2` |
| Proposition 2.3 `(2.9)`–`(2.10)` (`131-135`) | Formalized | `intertwiningT`, `intertwiningTInv`, `proposition_2_3_sa`, `proposition_2_3_schwartz`, `intertwiningTInv_intertwiningT_sa`, `intertwiningTInv_intertwiningT_schwartz` |
| Proposition 3.1 `(3.1)` (`139-143`) | Formalized | `proposition_3_1_exists`, `proposition_3_1_unique`, `proposition_3_1`, `proposition_3_1_compact_nonvacuous` |
| Proposition 3.2 `(3.2)`–`(3.4)` (`145-162`) | Refuted | `proposition_3_2_eq_erfc`, `proposition_3_2_pde_right`, `proposition_3_2_pde_left_neg`, `proposition_3_2_disproof` |
| Theorem 3.3 `(3.5)`–`(3.9)` (`164-180`) | Refuted | `theorem_3_3_tendsto_zero`, `theorem_3_3_tendsto_div_t`, `diracWaveIntegral_eq_of_eq_one_on_Icc`, `theorem_3_3_disproof` |
| Theorem 4.1 `(4.1)` (`193`) | Formalized | `theorem_4_1_heat`, `theorem_4_1_heat_solves` |
| Theorem 4.1 `(4.2)` (`194`) | Ground-state check formalized; general `(WD)` formula depends on refuted Prop 3.2 / Thm 3.3 | `intertwiningT_wave_groundState` (standing-mode check) |
| Theorem 4.2 `(4.3)`–`(4.8)` & Remark 4.3 (`203-221`) | Repaired | `theorem_4_2_literal_disproof`, `mehlerHeatKernel_eq_repaired_44`, `theorem_4_2_repaired_exists`, `theorem_4_2_repaired_unique`, `mehlerHeatSol_hasHeatOscEnergyDecay` |
| Theorem 4.4 `(4.9)` (`223-230`) | Downstream of refuted Prop 3.2 / Thm 3.3 (not formalized; see above) | — |
| Corollary 4.5 `\widetilde{H}_a` (`235-238`) | Repaired | `grushinHeatKernel_literal_44_not_integrable`, `grushinOp_eq_tauCeti_grushinLaplacian`, `grushinHeatKernelReal_pde`, `corollary_4_5_heat_sol`, `corollary_4_5_heat_sol_tauCeti`, `corollary_4_5_heat_nonvacuous` |
| Corollary 4.5 `\widetilde{w}_a` (`239`) | Downstream of refuted Prop 3.2 / Thm 3.3 (not formalized; see above) | — |
| Section 5 (`241-265`) | Open research directions (prose only) | — |

## Module Inventory

* [Papers/arxiv_1209_5572.lean](Papers/arxiv_1209_5572/): root export module.
* [Defs.lean](Papers/arxiv_1209_5572/Defs.lean): operators, `𝒮_a(ℝ)`, intertwining operators, Cauchy-problem predicates, and integral kernels.
* [Intertwining.lean](Papers/arxiv_1209_5572/Intertwining.lean): Fourier/Erfc identities `(1.7)`–`(1.10)`, structure of `𝒮_a(ℝ)`, Lemma 2.2, Proposition 2.3, and left inversion.
* [DiracKernels.lean](Papers/arxiv_1209_5572/DiracKernels.lean): Proposition 3.1, Proposition 3.2 equivalence/half-space PDEs/disproof, and Theorem 3.3 initial limits/plateau/disproof.
* [MehlerKernel.lean](Papers/arxiv_1209_5572/MehlerKernel.lean): properties of Mehler's kernel `(1.3)`, Remark 4.3 algebraic repair identity, `Real.mehlerKernel` bridge, and derivatives.
* [OscillatorHeat.lean](Papers/arxiv_1209_5572/OscillatorHeat.lean): Theorem 4.1 `(4.1)` and amended Theorem 4.2 existence for `(HLᵃ)`.
* [OscillatorHeatDisproof.lean](Papers/arxiv_1209_5572/OscillatorHeatDisproof.lean): ground-state `(4.2)` verification and disproof of literal `(4.4)`.
* [OscillatorHeatUnique.lean](Papers/arxiv_1209_5572/OscillatorHeatUnique.lean): `HasHeatOscEnergyDecay` class, `L²`-energy uniqueness, and non-vacuity for `mehlerHeatSol`.
* [GrushinHeat.lean](Papers/arxiv_1209_5572/GrushinHeat.lean): `TauCeti.PDE.grushinLaplacian` bridge, repaired Grushin heat kernel `\widetilde{H}`, PDE, and non-integrability of literal `H_a`.
* [GrushinHeatCauchy.lean](Papers/arxiv_1209_5572/GrushinHeatCauchy.lean): Corollary 4.5 Grushin heat Cauchy problem solution and `ContDiffBump` non-vacuity.

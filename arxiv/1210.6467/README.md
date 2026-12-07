# Desynchronizing Networks Using Phase Resetting (`arXiv:1210.6467v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jon Borresen and David Broomhead, *"Desynchronizing Networks Using Phase
Resetting"* (`arXiv:1210.6467v2`, `PLASub.tex`).

## Scope & Verification

All mathematical claims proved in prose across Sections 2–5 of `PLASub.tex` (together with the
mathematical content of Figures 1–5) are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Numerical simulations reported in Section 5 (`fig:Sims`) and
qualitative remarks in Sections 1 and 6 carry no formal theorem claims beyond the order-parameter
identities formalized in `TimeDelaysOrderParam.lean`; two typographical discrepancies in the source
preprint (`PLASub.tex:401` and `PLASub.tex:449`) are formally witnessed and repaired as documented
in `## Formalization Notes`.

## Module Map

| Module | Source correspondence | Key declarations |
|---|---|---|
| [`Papers/arxiv_1210_6467.lean`](Papers/arxiv_1210_6467/) | Root export | Re-exports all submodules in `namespace Papers.arxiv_1210_6467` |
| [`Defs.lean`](Papers/arxiv_1210_6467/Defs.lean) | `PLASub.tex:202–518` (Eqs. 1–4, Figs. 1–5) | `interactionFn`, `twoOscFirstReturn`, `twoOscDiffMap`, `diffMatrix`, `resetDiffMap`, `permDiffMatrix`, `cyclicShiftPerm`, `cyclicDiffMatrix`, `rotatingStep`, `kStepDiffMap`, `orderedSimplex`, `sectorA`/`sectorB`/`sectorC`, `overtakingStrip`, `altReturnMap`, `literalPaperAltMap`, `delayCubicLift`, `delayInteractionFn`, `delayCircleMap`, `coherenceOrderParam` |
| [`TwoOscillator.lean`](Papers/arxiv_1210_6467/TwoOscillator.lean) | `sec:basic` (`PLASub.tex:202–270`, Eqs. 1–2, Figs. 1–2) | `hasDerivAt_interactionFn`, `strictMonoOn_interactionFn`, `one_lt_deriv_interactionFn_zero`, `deriv_interactionFn_half`, `deriv_interactionFn_zero_eq_one`, `interactionFn_fixed_iff`, `tendsto_iterate_interactionFn`, `twoOscFirstReturn_diff_eq`, `twoOscDiffMap_fixed_iff`, `twoOscDiffMap_zero_unstable`, `tendsto_twoOscDiffMap_even_of_pos`, `tendsto_twoOscDiffMap_even_of_neg`, `tendsto_twoOscDiffMap_odd_of_pos`, `tendsto_twoOscDiffMap_odd_of_neg` |
| [`NetworkDynamics.lean`](Papers/arxiv_1210_6467/NetworkDynamics.lean) | `sec:basic` (`PLASub.tex:271–368`, Fig. 3) | `diffMatrix_mulVec_eq_zero_iff`, `permDiffMatrix_mul_diffMatrix`, `permDiffMatrix_unique`, `permDiffHom`, `permDiffGLHom`, `permDiffMatrix_injective`, `orderOf_cyclicShiftPerm`, `orderOf_cyclicDiffMatrix`, `cyclicPermEquivCyclicDiff`, `rotatingStep_mapsTo_orderedSimplex`, `kStepDiffMap_card`, `resetDiffMap_sectorA_subset_sectorB`, `secondStep_sectorA_subset_sectorC`, `thirdStep_sectorA_subset_sectorA`, `existsUnique_fixedPt_rotatingStep_three`, `cyclicShiftPerm_index_eq_factorial`, `card_quotient_cyclicShiftPerm_eq_factorial` |
| [`NonIdenticalFreq.lean`](Papers/arxiv_1210_6467/NonIdenticalFreq.lean) | `sec:NIF` (`PLASub.tex:370–420`, Fig. 4) | `left_edge_non_overtaking_iff`, `left_edge_mem_overtakingStrip_iff`, `left_edge_not_mem_overtakingStrip_iff`, `bottom_edge_not_mem_overtakingStrip`, `bottom_edge_hits_right_first`, `altReturnMap_of_nonOvertaking`, `altReturnMap_mono_rho`, `exists_nonOvertaking_fixedPt_of_le_111`, `exists_nonOvertaking_fixedPt_111`, `no_nonOvertaking_fixedPt_112`, `literalPaperAltMap_fixedPt_at_112` |
| [`TimeDelaysOrderParam.lean`](Papers/arxiv_1210_6467/TimeDelaysOrderParam.lean) | `sec:TD` & `sec:sims` (`PLASub.tex:422–523`, Eqs. 3–4, Fig. 5) | `delay_single_pulse_advance`, `delay_two_pulse_multiplier_lt_one_at_one_fifth`, `delayCubicLift_midpoint`, `hasDerivAt_delayCubicLift_midpoint`, `continuous_delayCircleMap`, `tendsto_delayInteractionFn_left_one_sub_tau`, `delayInteractionFn_zero_ne_zero`, `delayInteractionFn_one_ne_one`, `delayA_coeffs`, `delayB_coeffs`, `deriv_delayCubicLift_delayA_pos`, `deriv_delayCubicLift_delayB_pos`, `delayA_constant_term_ne_neg_tau`, `literal_delay_cubic_eval_zero_gt_half`, `coherenceOrderParam_eq_one_iff`, `coherenceOrderParam_lt_one_iff`, `coherenceOrderParam_splayed_eq_zero` |

## Upstream Carriers Reused

- `UnitAddCircle` (`AddCircle (1 : ℝ)`), `Int.fract`, `AddCircle.liftIco` (`Mathlib.Topology.Instances.AddCircle.Real`)
- `Equiv.Perm`, `Equiv.Perm.permMatrix`, `Matrix.GeneralLinearGroup` (`Mathlib.LinearAlgebra.Matrix.Permutation`, `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs`)
- `finRotate`, `TauCeti.orderOf_finRotate` (`Mathlib.Logic.Equiv.Fin.Rotate`, `TauCeti.GroupTheory.Perm.OrbitCount.FinRotate`)
- `Subgroup.zpowers`, `Subgroup.index` (`Mathlib.GroupTheory.Index`)
- `Dynamics.IsSynchronized` (`PaperLib.Dynamics.CoupledOscillator.PhaseConfig`)
- `Dynamics.kuramotoOrderParam`, `Dynamics.kuramotoMeanField` (`PaperLib.Dynamics.PhaseReduction.PeriodicAverage`)

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
`PLASub.tex` (`arXiv:1210.6467v2`, Jon Borresen and David Broomhead,
*"Desynchronizing Networks Using Phase Resetting"*), together with the corresponding counterexamples
and repairs formalized in `Papers/arxiv_1210_6467/`.

### 1. Missing Reciprocal Frequency Ratio in the Alternating Return Map (`PLASub.tex:401`, Section 3)

- **Compiled statement** (`PLASub.tex:400-405`, `arXiv:1210.6467v2`):
  The paper states that for two oscillators with frequencies $\omega_1, \omega_2$ and ratio
  $\rho = \omega_1 / \omega_2$, the non-overtaking limit cycle satisfies
  $x_i = f(\rho(1 - f(\rho(1 - x_i))))$ for all $x_i$, and that for $f$ from Eq. (1) this limit
  cycle lies inside the non-overtaking region for $\rho \le 1.11$.
- **Note**:
  When oscillator 1 (frequency $\omega_1$) starts at phase $x_1$ on the bottom edge $(x_1, 0)$ and
  reaches $1$ in time $t_1 = (1 - x_1)/\omega_1$, oscillator 2 advances to
  $x_{2,1} = \omega_2 t_1 = \rho^{-1}(1 - x_1)$ and is reset to $y = f(\rho^{-1}(1 - x_1))$. Then
  oscillator 2 reaches $1$ in time $t_2 = (1 - y)/\omega_2$, advancing oscillator 1 to
  $x_{1,2} = \omega_1 t_2 = \rho(1 - y)$, which resets to
  $f(\rho(1 - f(\rho^{-1}(1 - x_1))))$ (and symmetrically with $\rho$ and $\rho^{-1}$ swapped for
  $x_2$). Using $\rho$ in both positions gives `literalPaperAltMap ρ x = f(ρ(1 - f(ρ(1 - x))))`,
  which does not match the actual return map when $\rho \ne 1$. In particular, at $\rho = 1.12$,
  `literalPaperAltMap` still has a fixed point in $(1 - 1/\rho, 1)$, whereas the true alternating
  return map has no non-overtaking fixed point (since $\rho_c \approx 1.1128 < 1.12$).
- **Formalized counterexample and repair**:
  - Exact derivation of the alternating return map:
    `Papers.arxiv_1210_6467.altReturnMap_of_nonOvertaking`
  - Counterexample to the literal printed formula at $\rho = 1.12$:
    `Papers.arxiv_1210_6467.literalPaperAltMap_fixedPt_at_112`
  - Verified bounds $1.11 < \rho_c < 1.12$ for the repaired map `altReturnMap`:
    `Papers.arxiv_1210_6467.exists_nonOvertaking_fixedPt_of_le_111` (all $\rho \in [1, 1.11]$),
    `Papers.arxiv_1210_6467.exists_nonOvertaking_fixedPt_111`, and
    `Papers.arxiv_1210_6467.no_nonOvertaking_fixedPt_112`.

### 2. Constant Term of the Time-Delayed Shifted-Cubic Map (`PLASub.tex:449`, Section 4, Eq. (3))

- **Compiled statement** (`PLASub.tex:444-455`, `fig:Delay`, `arXiv:1210.6467v2`):
  The paper writes Eq. (3) as
  $f(x) = a(\tau, \beta) x^3 + b(\tau, \beta) x^2 + c(\tau, \beta) x - \tau \pmod 1$,
  accompanied by Figure 5 (`DelayA.eps` for $\tau = 0.1, \beta = 0.5$ and `DelayB.eps` for
  $\tau = 0.05, \beta = 0.25$) showing a continuous circle map with a fixed point at $x = 0.5$ of
  slope $\beta$, a jump from $1$ to $0$ at $x = 1 - \tau$, and $0 < f(0) < 0.5$.
- **Note**:
  For any real coefficients $a, b, c$ and any $\tau \in (0, 1/2)$, evaluating
  $a x^3 + b x^2 + c x - \tau \pmod 1$ at $x = 0$ produces $\mathrm{fract}(-\tau) = 1 - \tau > 1/2$
  (e.g., $9/10$ at $\tau = 0.1$), which contradicts Figure 5 (`DelayA.eps` has $f(0) \approx 0.172$,
  `DelayB.eps` has $f(0) \approx 0.114$). The curves plotted in Figure 5 are obtained by shifting the
  *argument* by $+\tau$ modulo $1$: $f_{\tau,\beta}(x) = g_{\tau,\beta}(\mathrm{fract}(x + \tau))$,
  where $g_{\tau,\beta}(u) = A(\tau, \beta) u^3 + B(\tau, \beta) u^2 + C(\tau, \beta) u$ is the
  unique cubic satisfying $g(0) = 0$, $g(1) = 1$, $g(1/2 + \tau) = 1/2$, and $g'(1/2 + \tau) = \beta$.
  At $x = 0$ this gives $f_{\tau,\beta}(0) = g_{\tau,\beta}(\tau)$ (specifically $11/64 \approx
  0.1719$ for $\tau = 0.1, \beta = 0.5$ and $8963/78408 \approx 0.1143$ for $\tau = 0.05, \beta =
  0.25$, matching the plotted curves).
- **Formalized counterexamples and repair**:
  - Discrepancy proofs for the literal $-\tau \pmod 1$ constant term:
    `Papers.arxiv_1210_6467.delayA_constant_term_ne_neg_tau` and
    `Papers.arxiv_1210_6467.literal_delay_cubic_eval_zero_gt_half`
  - Repaired shifted-cubic Hermite lift `delayCubicLift`, interval map `delayInteractionFn`, and
    continuous circle map `delayCircleMap` on `UnitAddCircle`, with verified interpolation, slope,
    continuity, jump at $1 - \tau$, exact benchmark coefficients, and strict monotonicity:
    `Papers.arxiv_1210_6467.delayCubicLift_midpoint`,
    `Papers.arxiv_1210_6467.hasDerivAt_delayCubicLift_midpoint`,
    `Papers.arxiv_1210_6467.continuous_delayCircleMap`,
    `Papers.arxiv_1210_6467.tendsto_delayInteractionFn_left_one_sub_tau`,
    `Papers.arxiv_1210_6467.delayA_coeffs`, `Papers.arxiv_1210_6467.delayB_coeffs`,
    `Papers.arxiv_1210_6467.deriv_delayCubicLift_delayA_pos`, and
    `Papers.arxiv_1210_6467.deriv_delayCubicLift_delayB_pos`.

## Source & Attribution

- **Title**: *Desynchronizing Networks Using Phase Resetting*
- **Author(s)**: J. Borresen, D. Broomhead
- **Copyright**: Copyright © 2012 J. Borresen, D. Broomhead (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1210.6467 (`arXiv:1210.6467v2`); arXiv math-ph (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

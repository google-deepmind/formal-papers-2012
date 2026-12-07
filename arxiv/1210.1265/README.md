# `arxiv-1210.1265`: Average Lifetime of the Bound State in 2D

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thorsten Prüstel and Martin Meier-Schellersheim, *"Note on an integral
expression for the average lifetime of the bound state in 2D"*, `arXiv:1210.1265v1`
(`Integral_Pruestel.tex`).

## Source & Attribution

- **Title**: *Note on an integral expression for the average lifetime of the bound state in 2D*
- **Author(s)**: Thorsten Prustel, Martin Meier-Schellersheim
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1210.1265 (`arXiv:1210.1265v1`); arXiv math-ph (2012)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **all** mathematical definitions, constructions, equations, and
derivations in the compiled preprint (`Integral_Pruestel.tex`, Eqs.
`(1.1)`–`(1.8)` and `(2.1)`–`(2.7)`), proved completely with zero `sorry` under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) — no additional external axioms,
megatheorems, or open-conjecture hypotheses are used. All declarations live strictly inside
`namespace Papers.arxiv_1210_1265` on canonical `Mathlib`, `TauCeti`, and `PaperLib` special
function and integral-transform carriers (`Real.besselJ`, `Real.besselY`, `Real.besselK`,
`Complex.besselK`, `Real.eulerMascheroniConstant`, `TauCeti.RepresentsLaplaceOnIoi`, and
`TauCeti.RepresentsStieltjes`).

See [Formalization Notes](#formalization-notes) below.

## Module Map & Paper Correspondence

| Module | Compiled source equations | Main Lean declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_1210_1265.lean`](Papers/arxiv_1210_1265/) | Root export (`arXiv:1210.1265v1`) | Publicly re-exports all paper modules |
| [`Defs.lean`](Papers/arxiv_1210_1265/Defs.lean) | Eqs. `(1.1)`–`(1.8)`, `(2.5)`–`(2.6)`, `f(0)` limit | `tildeH`, `tildeKappaD`, `offRateInv`, `tildeAlpha`, `tildeBeta`, `radialKernelP`, `boundStateIntegrandF`, `boundStateZeroLimit`, `regularizedOffRateIntegral`, `masterStieltjesLHS`, `masterStieltjesRHS`, `masterStieltjesSubstRHS`, `tildeAlpha_sq_add_tildeBeta_sq_pos`, `tendsto_boundStateIntegrandF_nhdsGT_zero` |
| [`Integrability.lean`](Papers/arxiv_1210_1265/Integrability.lean) | Eq. `(1.2)` convergence; Eq. `(2.4)` divergence | `exists_abs_boundStateIntegrandF_sub_div_le_on_Ioc`, `integrableOn_boundStateIntegrandF_sub_div_Ioo_zero_one`, `exists_tildeAlpha_sq_add_tildeBeta_sq_ge_rpow`, `exists_boundStateIntegrandF_le_div`, `integrableOn_boundStateIntegrandF_div_Ioi_one`, `not_integrableOn_boundStateIntegrandF_div_Ioi_zero` |
| [`LaplaceIsmail.lean`](Papers/arxiv_1210_1265/LaplaceIsmail.lean) | Eqs. `(2.1)`–`(2.3)` | `integrableOn_exp_neg_mul_of_integrableOn_div_add`, `integral_exp_neg_mul_integral_exp_neg_mul`, `integrableOn_ismail_stieltjes_kernel`, `besselK_div_sqrt_mul_besselK_add_one_eq_paper_stieltjes`, `ismail_laplace_inverse_identity` |
| [`StieltjesMaster.lean`](Papers/arxiv_1210_1265/StieltjesMaster.lean) | Eqs. `(2.5)`–`(2.6)` | `masterStieltjesLHS_eq_pos_div`, `integrableOn_masterStieltjesRHS_integrand`, `masterStieltjesLHS_eq_RHS`, `integrableOn_masterStieltjesSubstRHS_integrand`, `masterStieltjesRHS_eq_subst` |
| [`Asymptotics.lean`](Papers/arxiv_1210_1265/Asymptotics.lean) | Eqs. `(2.6)` divergence, `(2.7)`, `(1.1)` | `tendsto_masterStieltjesLHS_nhdsGT_zero_atTop`, `tendsto_masterStieltjesSubstRHS_nhdsGT_zero_atTop`, `masterStieltjesBracket`, `tendsto_masterStieltjesBracket_expansion_nhdsGT_zero`, `tendsto_masterStieltjesLHS_add_log_nhdsGT_zero`, `tendsto_masterStieltjesSubstRHS_add_log_nhdsGT_zero`, `regularizedOffRateIntegral_eq`, `offRateInv_eq_mul_regularizedOffRateIntegral`, `physical_offRate_witness` |

## Formalization Notes

No substantive mathematical discrepancies or errata were found in the source paper. All
equations `(1.1)`–`(1.8)` and `(2.1)`–`(2.7)` in `Integral_Pruestel.tex` are formalized under
the natural positivity and integrability hypotheses (`κ_a, κ_d, D, a > 0`, Fubini
integrability for Eq. `(2.1)`, and the removable-singularity right-hand limit
`f(0) = h̃^2 / κ̃_D^2` in Eq. `(1.2)`). In the compiled paper, the final three-line `eqnarray`
of Section 2 carries `\nonumber` on its first two lines, so the resulting asymptotic identity
is numbered Eq. `(2.7)`.

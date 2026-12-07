# Formalization of `arXiv:1211.6403`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alessandro Soranzo and Emanuela Epure, *"Practical Explicitly Invertible
Approximation to 4 Decimals of Normal Cumulative Distribution Function Modifying Winitzki's
Approximation of erf"* (`arXiv:1211.6403`, November 2012), proved completely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Practical Explicitly Invertible Approximation to 4 Decimals of Normal Cumulative Distribution Function Modifying Winitzki's Approximation of erf*
- **Author(s)**: Alessandro Soranzo, Emanuela Epure
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1211.6403 (`arXiv:1211.6403v1`, `WiniArxSecondSent.tex`); arXiv math.ST (2012)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

Every formalizable equation, error bound, explicit biquadratic inverse, comparative error-reduction
claim, and tail remark in the compiled source `WiniArxSecondSent.tex`
is formalized and proved rigorously on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
under standard Lean axioms:

- **Canonical carriers**: `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.cdf`,
  `TauCeti.Real.erf`, `ProbabilityTheory.gaussianQ`, `Real.expNegTaylorPoly`,
  `Real.gaussianTailTaylorPoly`, and `ScaledInterval`.
- **Uniform error bounds on `[0, ∞)`** (discharged via kernel-checked adaptive interval arithmetic,
  near-zero Taylor cancellation, Hermite degree-5 quadrature, second-derivative Rolle chord trees,
  and Chernoff tail bounds):
  - `phiSimple` (Eq. (5)): $|\varepsilon(x)| < 4.00 \cdot 10^{-5}$ and
    $|\varepsilon_r(x)| < 4.53 \cdot 10^{-5}$ for all $x \ge 0$, extended symmetrically via
    `phiSimpleSym` across all $x \in \mathbb{R}$ with $|\varepsilon(x)| < 4.00 \cdot 10^{-5}$
    (while relative error fails on the negative tail, e.g., at $x = -50$).
  - `phi127` (Eq. (2)): $|\varepsilon(x)| < 1.14 \cdot 10^{-5}$ and
    $|\varepsilon_r(x)| < 1.78 \cdot 10^{-5}$ for all $x \ge 0$.
  - `phi735` (Eq. (3)): $|\varepsilon(x)| < 6.21 \cdot 10^{-5}$ and
    $|\varepsilon_r(x)| < 6.30 \cdot 10^{-5}$ for all $x \ge 0$.
  - `erf147` (Eq. (4)): $|\varepsilon(x)| < 1.25 \cdot 10^{-4}$ for all $x \ge 0$ and
    $|\varepsilon_r(x)| < 1.28 \cdot 10^{-4}$ for all $x > 0$ (extending continuously to $0$ at
    $x \to 0^+$).
  - `erfSimple` (derived `erf` formula): $|\varepsilon(x)| < 8.00 \cdot 10^{-5}$ for all $x \ge 0$
    and $|\varepsilon_r(x)| < 1.79 \cdot 10^{-4}$ for all $x > 0$, with supremum absolute error in
    $(7.992 \cdot 10^{-5}, 8.00 \cdot 10^{-5}]$ (3-decimal precision only) and relative error
    strictly exceeding `1.70e-4 > 1.28e-4` at $0.07 / \sqrt{2}$.
  - Trivial `1` tail for $x \ge 7$: both errors $< 10^{-8} \ll 4.00 \cdot 10^{-5}, 4.53 \cdot 10^{-5}$.
- **Explicit biquadratic invertibility**: general `OrderIso` bijections (`biquadCdfApproxOrderIso`,
  `biquadCdfSymOrderIso`, `phiSimpleSymOrderIso`), explicit quadratic-root inverse formulas
  (`phiSimpleInv_eq`, `phi127Inv_eq`, `phi735Inv_eq`, `erf147Inv_eq`, `erfSimpleInv_eq`), and exact
  distinction between $b_2 = 0$ (`biquadCdfUpper = 1`) and $b_2 > 0$ (`biquadCdfUpper coeffsPhi127 < 1`).
- **Quantitative comparisons**: supremum absolute-error reduction in `(0.355, 0.365)` (~36%) and
  supremum relative-error reduction in `(0.279, 0.283)` (~28%) relative to `phi735`/`erf147`,
  overcoming the 4-decimal threshold $5 \cdot 10^{-5}$.

Note: the six Mathematica plots referenced in Figures 1–6 (`Wini26x694xGraph.pdf`, etc.) are not
included in the TeX source archive (`WiniArxSecondSent.tex`); every mathematical claim illustrated
by those plots is formally verified across $[0, \infty)$.

## File Layout

- `Papers/arxiv_1211_6403.lean` — root re-export module.
- `Papers/arxiv_1211_6403/Defs.lean` — CDF/erf identities (Eq. (1)), `BiquadCoeffs`, `IsAdmissibleBiquad`,
  forward/inverse families, derivatives, and concrete parameterizations.
- `Papers/arxiv_1211_6403/Invertibility.lean` — monotonicity, continuity, asymptotes, exact ranges,
  inverse round-trips, and `OrderIso` bijections.
- `Papers/arxiv_1211_6403/IntervalPrimitives.lean` — fixed-point interval arithmetic, `expNegIv`,
  degree-5 Hermite quadrature `quadStep5`, and `stdCdfTaylorIv`.
- `Papers/arxiv_1211_6403/ChordCertificates.lean` — adaptive binary-subdivision second-derivative
  chord verifier.
- `Papers/arxiv_1211_6403/BoundaryCertificates.lean` — near-zero Taylor cancellation, Chernoff tail,
  and pointwise separation checkers.
- `Papers/arxiv_1211_6403/ErrorCertificates.lean` — kernel-checked uniform and pointwise interval
  certificates.
- `Papers/arxiv_1211_6403/MainResults.lean` — consolidated main paper theorems and comparisons.

## Formalization Notes

No mathematical discrepancies were found in the source preprint; for `erf(x)` relative-error bounds (Eq. (4) and `erfSimple`), the removable `0/0` point at `x = 0` is handled explicitly on `(0, ∞)` together with the right-hand limit `0` as `x → 0+`.

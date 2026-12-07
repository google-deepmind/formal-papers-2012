# Involving copula functions in Conditional Tail Expectation (`arXiv:1205.4345v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Brahim Brahimi, *Involving copula functions in Conditional Tail Expectation* (`arXiv:1205.4345v4`, `CCTE-rev2014.tex`, revised April 2, 2014; originally submitted May 19, 2012), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero axiomatized megatheorems.

## Source & Attribution

- **Title**: *Involving copula functions in Conditional Tail Expectation*
- **Author(s)**: Brahim Brahimi
- **Copyright**: Copyright © 2012–2014 Brahim Brahimi (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1205.4345v4 (`arXiv:1205.4345v4`, `CCTE-rev2014.tex`, revised April 2, 2014); arXiv math.ST (originally submitted May 19, 2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and formalization notes are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Source Coverage | Summary |
| --- | --- | --- |
| [`Papers.arxiv_1205_4345.Defs`](Papers/arxiv_1205_4345/Defs.lean) | Sec. 1–3, Sec. 4.1 (Eqs. (1.1)–(1.2), (2.1), (4.2)–(4.4)) | `rvCte`, `copulaCondTailExp`, `copulaCondTailExpFun`, `rvCte_eq_rvExpectedShortfall`, `tildeLambdaU`, `tildeLambdaL`, Pareto Type I (`paretoMeasure 1 α`) and Lomax (`lomaxMeasure α`) CDF/survival/quantile/ES identities. |
| [`Papers.arxiv_1205_4345.MainFormula`](Papers/arxiv_1205_4345/MainFormula.lean) | Sec. 1–3, Sec. 4.2, Appendix (Eqs. (2.1), (2.3)–(2.4), Proposition 2.1, Remark 3.1, Eqs. (4.7)–(4.8), Proposition 4.1, Appendix Eq. (7.1)) | Quantile/interval-integral CTE, independence collapse, Sklar quantile-pushforward representation, kernel/derivative CCTE formulas, conditional tail CDF formula, PQD upper bound, RTI/concavity (`CTE ≤ CCTE`) and convexity (`CCTE ≤ CTE`) ordering, negated-loss survival duality, tail-quotient bounds, general strict Archimedean CCTE, Genest–MacKay Kendall's tau inverse-generator formula, and Joe's tail-dependence limits. |
| [`Papers.arxiv_1205_4345.FgmExamples`](Papers/arxiv_1205_4345/FgmExamples.lean) | Sec. 4.1 (Eqs. (4.1), (4.3), (4.5)–(4.6)) | FGM copula formulas, PQD/NQD, swap and survival invariance, zero tail dependence, Spearman's rho (`θ / 3`), Kendall's tau (`2θ / 9` via `fgmMeasure`), slice concavity/convexity, exact Pareto I and Lomax CCTE formulas, and `CTE` comparisons. |
| [`Papers.arxiv_1205_4345.ArchimedeanExamples`](Papers/arxiv_1205_4345/ArchimedeanExamples.lean) | Sec. 4.2, 4.2.1, 4.2.2, 5 (Eqs. (4.9)–(4.13), Section 5 Table 5.2) | Non-PQD of finite Archimedean copulas; Gumbel–Hougaard CCTE for Pareto I and Lomax and `CTE ≤ CCTE`; non-strict (`θ ∈ [-1, 0)`) and strict (`θ > 0`) Clayton families with `θ → 0⁺` / `θ → +∞` limits, slice concavity, CCTE formulas, and `CTE ≤ CCTE`; exact Gumbel Kendall's tau parameter inversion `θ = 1 / (1 - τ)`. |
| [`Papers.arxiv_1205_4345.Errata`](Papers/arxiv_1205_4345/Errata.lean) | Lines `168–169`, Eq. (2.5) (`301–311`), `359–361`, `438–469`, Table 3 (`775`), `1142–1144`, `1189–1195` | Explicit counterexamples and sharp repairs for the five mathematical discrepancies documented in [Formalization Notes](#formalization-notes). |

Reusable paper-independent background for the Gumbel–Hougaard generator and parametric copula family was contributed to `PaperLib.Probability.Copula.Archimedean.GumbelHougaard`.

## Scope

All mathematical definitions, lemmas, propositions, examples, and analytical formulas in `CCTE-rev2014.tex` (`arXiv:1205.4345v4`, revised April 2, 2014) are formalized inside `namespace Papers.arxiv_1205_4345` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems.

- Numerical lookup tables in Sections 4 and 5, empirical R dataset estimates (Section 5, `1991–1993` European stock indices), and the four omitted `.eps` plot/scatterplot figures (`fgm2013.eps`, `gumbel2013.eps`, `clayton2013.eps`, `Donnereal.eps`, not present in the source distribution) are empirical/numerical displays rather than proofs; their underlying analytical CCTE formulas, parameter bounds, and Kendall parameter inversion map are formalized symbolically, while the discrepant Table 3 numerical entry (`13.765` at Gumbel `θ = 10`, `s = t = 0.9`) is refuted in `Errata.lean`.
- Five mathematical claims in `CCTE-rev2014.tex` do not hold as stated under the paper's standing assumptions and are documented with counterexamples and sharp repairs in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_1205_4345/Errata.lean); three additional explicit regularity/positivity hypotheses added during formalization are also documented below.

## Formalization Notes

Mathematical discrepancies and explicit regularity adjustments identified in Brahim Brahimi, *Involving copula functions in Conditional Tail Expectation* (`arXiv:1205.4345v4`, `CCTE-rev2014.tex`, revised April 2, 2014), with verified counterexamples and sharp repairs in [`Errata.lean`](Papers/arxiv_1205_4345/Errata.lean).

### 1. Coherence and Monotonicity of CCTE (Section 1, lines `168–169`)

- **Source claim**: *"Again, CCTE satisfies all the desirable properties of a coherent risk measure (Artzner et al., 1999)."*
- **Mathematical discrepancy**: Even when `(X₁, X₂)` and `(Y₁, X₂)` share the same associated risk `X₂` and are both bounded, nonnegative a.e., atom-free, and positively quadrant dependent (PQD), pointwise dominance `X₁ ≤ Y₁` does not imply `CCTE_{X₁}(s; t) ≤ CCTE_{Y₁}(s; t)`. Raising `X₁` only on an event where `X₁` sits slightly below `VaR_{X₁}(s)` while `X₂ > VaR_{X₂}(t)` can push moderate realizations into the exceedance region `{Y₁ > VaR_{Y₁}(s), X₂ > VaR_{X₂}(t)}` and dilute the conditional tail mean. Hence `X ↦ CCTE_X(s; t)` is not monotone and fails the coherence axioms of Artzner et al. (1999).
- **Verified counterexample**: On `(ℝ × ℝ, unitUniformMeasure.prod unitUniformMeasure)` with `X₂(u, v) = v`, define `monotonicityCounterexampleLow` and `monotonicityCounterexampleHigh` (differing by `+2` on `[0, 1/2] × (1/2, 1]`). Both satisfy `X₁ ≤ Y₁`, integrability, nonnegativity, `NullSingletonClass` marginals, and `IsPosQuadrantDepFun · Prod.snd` (`monotonicityCounterexampleLow_le_high`, `monotonicityCounterexample_pqd_and_regular`), yet at `s = t = 1/2`, `CCTE(Y₁) = 7 < 43/4 = CCTE(X₁)` (`monotonicityCounterexample_ccte_lt`), refuting monotonicity and `IsCoherentRiskMeasure` (`not_monotone_and_not_isCoherentRiskMeasure_ccte`).
- **Sharp repair**: Monotonicity holds when both bivariate pairs share a fixed copula `C` with positive tail survival `C̄(1 - s, 1 - t) > 0` and satisfy target quantile dominance `(P₁.map X₁).quantile u ≤ (P₂.map Y₁).quantile u` on `(s, 1)` (`copulaCondTailExpFun_mono_of_fixed_copula`).

### 2. Unrestricted PQD and NQD `CCTE` vs. `CTE` Inequalities (Section 2, Eq. (2.5), lines `301–311`)

- **Source claim**: For PQD risks and `s ≤ t` in `(0, 1)`, `CCTE_{X₁}(s; t) ≥ CTE_{X₁}(s)`; for NQD risks, `CCTE_{X₁}(s; t) ≤ CTE_{X₁}(s)`.
- **Mathematical discrepancy**: Quadrant dependence (`C ≥ C^⊥` or `C ≤ C^⊥`) controls the bivariate level at a single point `(u, v)` and does not enforce right-tail increasingness (RTI, monotonicity of `u ↦ C̄(1 - u, 1 - t) / (1 - u)` on `[s, 1)`) or slice concavity/convexity of `u ↦ C(u, t)` on `[s, 1]`. Both inequalities fail for explicit `3 × 3` uniform-grid checkerboard copulas with `unitUniformMeasure` marginals.
- **Verified counterexamples**:
  - **PQD (`s < t`)**: `pqdCounterexampleCopula` (checkerboard matrix `(1/9) * [[1, 2, 0], [1, 0, 2], [1, 1, 1]]`) is PQD everywhere (`isPosQuadrantDep_pqdCounterexample`), yet at `s = 1/3 < 2/3 = t`, `CCTE = 11/18 < 2/3 = CTE` (`pqdCounterexample_ccte_lt_cte`), violating both slice concavity and RTI (`not_concaveOn_and_not_rti_pqdCounterexample`).
  - **NQD (`s < t` and `s = t`)**: `nqdCounterexampleCopula` (checkerboard matrix `(1/9) * [[0, 1, 2], [2, 1, 0], [1, 1, 1]]`) is NQD everywhere (`isNegQuadrantDep_nqdCounterexample`), yet `CCTE = 5/6 > 2/3 = CTE` at `(1/3, 2/3)` (`cte_lt_nqdCounterexample_ccte_lt`) and `CCTE = 13/18 > 2/3 = CTE` along the diagonal `(1/3, 1/3)` (`cte_lt_nqdCounterexample_ccte_diag`), violating slice convexity and antitone survival ratios (`not_convexOn_and_not_antitone_nqdCounterexample`).
- **Sharp repair**: Assuming `0 < C̄(1 - s, 1 - t)` and atom-free integrable marginals, `CTE ≤ CCTE` holds whenever `u ↦ C̄(1 - u, 1 - t) / (1 - u)` is monotone on `[s, 1)` (RTI) or `u ↦ C(u, t)` is concave on `[s, 1]`, and `CCTE ≤ CTE` holds whenever `u ↦ C̄(1 - u, 1 - t) / (1 - u)` is antitone on `[s, 1)` or `u ↦ C(u, t)` is convex on `[s, 1]` (`ccte_cte_sharp_repairs`, `rvCte_le_copulaCondTailExpFun_of_rti`, `rvCte_le_copulaCondTailExpFun_of_concaveOn`, `copulaCondTailExpFun_le_rvCte_of_antitone`, `copulaCondTailExpFun_le_rvCte_of_convexOn`).

### 3. Unrestricted Bivariate Tail Limits (Section 3, lines `359–361`)

- **Source claim**: `lim_{u, v → 1⁻} λ̃_U(u, v) = λ_U` and `lim_{u, v → 0⁺} λ̃_L(u, v) = λ_L`.
- **Mathematical discrepancy**: Even for `Copula.frechetUpper` (where `λ_U = λ_L = 1`), the unrestricted two-variable quotients `(1 - u - v + min(u, v)) / (1 - v)` and `min(u, v) / v` depend on the approach slope `(1 - u)/(1 - v)` or `u/v` and have no bivariate limit at `(1, 1)` or `(0, 0)`.
- **Verified counterexample**: For `C = Copula.frechetUpper`, taking sequences `(1 - 1/(n+2), 1 - 1/(n+2))` vs. `(1 - 1/(2(n+2)), 1 - 1/(n+2))` gives limits `1` vs. `1/2`, refuting existence of the unrestricted limit in `𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (1, 1)` (`not_exists_tendsto_tildeLambdaU_frechetUpper`), and analogously at `(0, 0)` (`not_exists_tendsto_tildeLambdaL_frechetUpper`).
- **Sharp repair**: Restricting `(u, v)` to the diagonal `u = v` recovers the exact equivalences with `HasUpperTailDep` and `HasLowerTailDep` (`tendsto_diag_tildeLambdaU_iff_hasUpperTailDep`, `tendsto_diag_tildeLambdaL_iff_hasLowerTailDep`).

### 4. Lomax vs. Pareto Type I Shift, Table 3, and Non-Monotonicity in `θ` (Section 4.1 lines `438–469`, Table 3 line `775`, Section 6 lines `1142–1144`)

- **Source claims**:
  1. Eq. (4.2) (lines `438–449`) sets marginal survival `(1 + x)^{-α}` for `x ≥ 0` (Lomax / Pareto Type II), while Eqs. (4.3)–(4.4) (`463–468`), Eq. (4.6), Eq. (4.9), Eq. (4.13), and Tables 1–3 evaluate `VaR(s) = (1 - s)^{-1/α}` and `CTE(s) = α(1 - s)^{-1/α}/(α - 1)` (Pareto Type I `x^{-α}` on `x ≥ 1`).
  2. Table 3 (line `775`) lists `CCTE = 13.765` for Gumbel `θ = 10` on Pareto `(1.5)` at `s = t = 0.9000`, below `CTE(0.9) = 13.924...`.
  3. Section 6 (lines `1142–1144`) states: *"Table 3 shows that the copula conditional tail expectation measure becomes smaller as the dependency increases."*
- **Verified counterexamples**:
  - **Lomax vs. Pareto I shift**: `valueAtRisk (lomaxMeasure α) s = valueAtRisk (paretoMeasure 1 α) s - 1` and `expectedShortfall (lomaxMeasure α) s = expectedShortfall (paretoMeasure 1 α) s - 1` (`valueAtRisk_lomaxMeasure_eq_sub_one`, `expectedShortfall_lomaxMeasure_eq_sub_one`), explicitly violated at `α = 3/2, s = 9/10` (`valueAtRisk_lomaxMeasure_ne_paretoFormula`, `expectedShortfall_lomaxMeasure_ne_paretoFormula`). Both Pareto I and Lomax closed-form CCTE formulas are formalized side-by-side in `FgmExamples.lean` and `ArchimedeanExamples.lean`.
  - **Table 3 Gumbel `θ = 10` entry (`line 775`)**: Because Gumbel–Hougaard slices are concave (`CTE ≤ CCTE`) and `4.64^3 < 100`, `13.765 < 3 * 10^(2/3) = CTE(0.9) ≤ CCTE` for any Gumbel `(θ = 10)` Pareto `(3/2)` pair (`gumbel_ten_ccte_gt_table3_entry`, `exists_gumbel_ten_pareto_ccte_gt_table3`), contradicting the reported value `13.765`.
  - **Non-monotonicity in `θ` (`lines 1142–1144`)**: Increasing the FGM parameter from `θ₁ = 0` (`indep`) to `θ₂ = 1` on `paretoMeasure 1 (3/2)` at `s = t = 9/10` strictly *increases* `CCTE` from `3 * 10^(2/3)` to `(1113/362) * 10^(2/3)` (`fgm_pareto_ccte_strictMono_theta`, `exists_fgm_pareto_ccte_strictMono_theta`).

### 5. Appendix Conditional Tail CDF Formula (Appendix, lines `1189–1195`)

- **Source claim**:
  $$\mathbb{P}(X_1 \le x \mid X_1 > VaR_{X_1}(s), X_2 > VaR_{X_2}(t)) = 1 + \frac{VaR_{X_1}(x) - C(VaR_{X_1}(x), t)}{\overline{C}(1 - s, 1 - t)},$$
  where the derivation also writes `VaR_{X₁}(x)` for `F₁(x)` and `{F₁⁻¹(x) < F₁(X₁) ≤ s}` (lines `1165–1168`, `1180–1187`).
- **Mathematical discrepancy**: Even upon replacing `VaR_{X₁}(x)` by `F₁(x)`, the right-hand side is `1 + (F₁(x) - C(F₁(x), t)) / C̄(1 - s, 1 - t) > 1` whenever `C(F₁(x), t) < F₁(x)` and `C̄(1 - s, 1 - t) > 0`, which cannot be a probability. At `x = VaR_{X₁}(s)` the left-hand side is `0`, while the right-hand side is at least `1` (and equals `2` for independent `Unif(0, 1)` risks at `s = t = 1/2`).
- **Verified counterexamples**: `condTailCdf_claimed_gt_one` (strictly `> 1` for any continuous-copula point with `C(F₁(x), t) < F₁(x)`) and `condTailCdf_claimed_counterexample_indep` (independent `Unif(0, 1)` at `s = t = 1/2`: `0 ≠ 2` at `x = 1/2`, and `1/2 ≠ 5/2` at `x = 3/4`).
- **Sharp repair**: For atom-free marginals with `0 < C̄(1 - s, 1 - t)`, the conditional tail CDF vanishes for `x ≤ VaR_{X₁}(s)` and equals `((F₁(x) - C(F₁(x), t)) - (s - C(s, t))) / C̄(1 - s, 1 - t)` for `VaR_{X₁}(s) < x` (`condTailCdf_eq_piecewise`, `condTailCdf_eq_sub_div_survival`).

### 6. Tail-Survival Positivity Guard (Proposition 2.1 / Eq. (2.4), Section 3 lines `364–368`, Proposition 4.1 / Eq. (4.8))

- **Adjustment**: The integral formulas for `CCTE` (`copulaCondTailExp_eq_integral_condCdf`, `copulaCondTailExpFun_eq_integral_condCdf`, `copulaCondTailExpFun_eq_integral_deriv`, `copulaCondTailExpFun_eq_integral_deriv_of_forall`, `copulaCondTailExpFun_ofStrictLaplace`, and `copulaCondTailExpFun_ofStrictLaplace_of_forall`) include the explicit non-degeneracy hypothesis `0 < C.survival.cdf (1 - s) (1 - t)`, and the Section 3 tail-quotient rewrite (`copulaCondTailExpFun_eq_div_tildeLambdaU`) includes the equivalent hypothesis `0 < (1 - t) * tildeLambdaU C s t`.
- **Rationale**: The conditioning event `{X₁ > VaR_{X₁}(s), X₂ > VaR_{X₂}(t)}` has probability `C̄(1 - s, 1 - t)`, which can vanish for interior levels `(s, t) ∈ (0, 1)²` (for example, `Copula.frechetLower` at `s = t = 1/2` gives `C̄(1/2, 1/2) = 0`). Positivity of `C̄(1 - s, 1 - t)` is automatically satisfied by all parametric families analyzed in Section 4 (`FGM`, Gumbel–Hougaard, and strict Clayton) and is proved directly for each family.

### 7. Nonnegativity Guard for PQD Upper Bound and `|CCTE|` Magnitude Bounds (Section 2 line `297`, Section 3 lines `376–380`)

- **Adjustment**: The Section 2 PQD upper bound `copulaCondTailExpFun_le_cte_div_one_sub` (`CCTE_{X₁}(s; t) ≤ CTE_{X₁}(s) / (1 - t)`) and the Section 3 magnitude bounds `abs_copulaCondTailExpFun_le_abs_integral_quantile_le_abs_mean` include the explicit nonnegativity hypothesis `0 ≤ᵐ[P] X₁`.
- **Rationale**: In actuarial loss modeling the source text implicitly works with nonnegative losses, and both inequalities fail for signed random variables. For example, for independent `U ~ Unif(0, 1)` at `s = t = 1/2`: `X₁ = U - 2` gives `CCTE = CTE = -5/4 > -5/2 = CTE / (1 - t)`, and `X₁ = U - 1/2` has `E[X₁] = 0` while `|CCTE| = 1/4 > 0`.

### 8. Strict Laplace Generator Regularity and Clayton Parameter Domain (Section 4.2, Eq. (4.7), Proposition 4.1 / Eq. (4.8), Section 4.2.2 line `838`)

- **Adjustment**:
  - Proposition 4.1 (`copulaCondTailExpFun_ofStrictLaplace`, Eq. (4.8)) is stated for strict Laplace-type Archimedean generators (`IsStrictLaplaceGenerator ψ`) whose inverse `φ = strictLaplaceInv ψ` is differentiable a.e. on `(0, 1)` with `φ'(C(u, t)) ≠ 0` a.e.
  - The Genest–MacKay Kendall's tau formula (`kendallTau_of_strictLaplaceInv`, Eq. (4.7)) assumes a strict `C²` Laplace generator (`ψ'` and continuous `ψ''` on `(0, ∞)`), matching the regularity needed for the change-of-variables derivation and covering all strict Archimedean families in Section 4.2 (Gumbel–Hougaard and Clayton).
  - In Section 4.2.2 (line `838`), the strict Clayton lower tail-dependence formula `λ_L = 2^{-1/θ}` (`hasLowerTailDep_clayton`) uses the strict domain `θ > 0` rather than `θ ≥ 0`, since `2^{-1/θ}` is undefined at `θ = 0` (where the limit copula is `Copula.indep` with `λ_L = 0`).

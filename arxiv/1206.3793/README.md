# Formalization of *A distributed classification/estimation algorithm for sensor networks* (`arXiv:1206.3793v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, lemmas, theorems, and
corollaries in Sections 2–4 and Appendices A–B of Fabio Fagnani, Sophie M. Fosson, and Chiara
Ravazzi, *A distributed classification/estimation algorithm for sensor networks*
(`arXiv:1206.3793v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Out-of-scope items disclosed upfront: Section 3.3's external EM convergence
remark, the unproved/deferred properties of $\int_{\mathbb{R}} \mathcal{J}(s,\theta) f(s)\,ds$
noted after Eq. (15) in Section 4.3, and Section 5 (Simulations).

## Formalization Notes

Discrepancies and refinements identified between `IDCAforARXIV.tex` (`arXiv:1206.3793v1`) and the
verified Lean 4 formalization in `Papers/arxiv_1206_3793/`:

### 1. Log-Likelihood Sign, Profile Indicator, and Optimization Sense (Eqs. (6), (14), and (15))

- **Sign inversion on the prior/scale ratio (Eq. (6) in Section 3.2 and Eq. (15) in Section 4.3)**:
  Eq. (6) and Eq. (15) write $+\log\left(\frac{1-p}{p}\frac{\beta}{\alpha}\right)$ inside the
  negated sum, reversing the sign of that term. In `Model.lean` (`scaledLogLikelihood_eq`) and
  `UniformLLN.lean` (`profileIntegrand`), the exact expansion of
  $L_N(\theta, \omega) = N^{-1} \log f(y, \omega \mid \theta)$ has
  `- Real.log ((1 - p) / p * (β / α))` inside the negated sum (matching the threshold
  $\delta^2(\alpha^{-2} - \beta^{-2})/2 = \log(((1-p)/p)(\beta/\alpha))$ in Eq. (8)). For
  $N = 1, \alpha = 1, \beta = 2, p = 1/3, y_1 = 0, \omega_1 = \alpha, \theta = 0$, the literal
  formula in Eq. (6) differs from $L_1(0, \alpha)$ by $2\log 4 \ne 0$
  (`erratum_scaledLogLikelihood_sign_ne` in `ErrataExamples.lean`).
- **Unresolved $\omega_j = \alpha$ indicator and minimization wording (Eq. (15) and following paragraph in Section 4.3)**:
  Eq. (15) leaves $\mathbf{1}_{\{\omega_j = \alpha\}}$ inside $\mathcal{J}(s,\theta)$ rather than
  substituting $|s - \theta| < \delta$ (from $\widehat{\omega}(\theta)$ in Eq. (8)), and the
  paragraph immediately following Eq. (15) writes "global minimum" / "local minima" instead of
  maxima of the log-likelihood $L_N$ (consistent with Figures `L1.eps` and `L2.eps`,
  `thetaHat_isMaxOn`, `omegaHat_isMaxOn`, and `exists_mlOptimal`).

### 2. Omitted Parameter, Step-Size, $N \ge 2$, and Eigenvalue Hypotheses (Eq. (8), Theorem 4.1, and Lemma A.11)

- **Threshold positivity regime (definition of $\delta$ after Eq. (8) in Section 3.2)**: The
  definition of $\delta$ omits the positivity and regime hypotheses `0 < α < β`, `0 < p < 1`, and
  `1 < (1 - p) / p * (β / α)`. For `α = 1, β = 2, p = 4/5`, `((1-p)/p)(β/α) = 1/2 < 1` so
  `thresholdDelta 1 2 (4 / 5) = 0` (`erratum_thresholdDelta_zero_of_ratio_le_one` in
  `ErrataExamples.lean`).
- **Admissible step sizes (Theorem 4.1, Section 4.2 remark, and Appendix A standing assumptions)**:
  Theorem 4.1(a) omits $\gamma^{(t)} \in (0, 1)$ (stated later in Appendix A's standing
  assumptions), and both Theorem 4.1(a) and the Section 4.2 remark state $\gamma^{(t)} \ge 1/t$
  from $t = 0$ (moreover $t^{-1}(\ln t)^4$ exceeds `1` at `t = 21`, witnessed in
  `erratum_stepSize_inv_not_mem_Ioo` in `ErrataExamples.lean`). In `Consensus.lean`,
  `IsAdmissibleStepSize` collects `γ t ∈ Set.Ioo 0 1`, `γ → 0`, eventually `t⁻¹ ≤ γ t`, and
  `γ (t + 1) / γ t → 1` (verified for $\gamma^{(t)} = (t+2)^{-\zeta}$, $0 < \zeta < 1$, in
  `isAdmissibleStepSize_rpow_neg`).
- **Singleton network $N = 1$ and nonnegative eigenvalues (Theorem 4.1, Appendix A standing assumptions, and Lemma A.11)**:
  Spectral expressions involving $\mu_2$ and $\sum_{j \ge 2}$ require $N \ge 2$
  (`2 ≤ Fintype.card V`); the singleton network $N = 1$ converges trivially in 1 step
  (`card_eq_one_ia_converges` in `SwitchingConvergence.lean`). Furthermore, Theorem 4.1(b) and
  Appendix A assume strictly positive eigenvalues $\lambda_j > 0$, whereas `0 ≤ eigenvalues j`
  suffices throughout (`lazyMatrix_isPrimitive_pos_eigs`, `quellodellenote`, `teo_convergenza_ae`).

### 3. Kink Stationary Points vs. Local Maxima (Eq. (11) and Eq. (39))

- Points $\theta$ satisfying the fixed-point equation
  $\theta = \widehat{\theta}(\widehat{\omega}(\theta))$ (`stationaryThetaSet`, Eq. (11) in
  Section 3.2 and Eq. (39) in Appendix B) with $|y_i - \theta| = \delta$ for some sensor $i$ are
  kinks of the profile log-likelihood $\theta \mapsto L_N(\theta, \widehat{\omega}(\theta))$ where
  the right derivative strictly exceeds the left derivative, so they are **not** local maxima
  (`mlLocalMaxSet`).
- **Counterexample**: For $N = 2$, $\alpha = 1$, $\beta = 2$, $p = 1/3$,
  $\delta = \mathrm{thresholdDelta}\; 1\; 2\; (1/3)$, and $y = ![0, 5\delta/4]$, $\theta = \delta/4$
  satisfies `δ / 4 ∈ stationaryThetaSet y α β δ` ($\widehat{\omega}(\delta/4) = ![\alpha, \beta]$
  and $\widehat{\theta}(![1, 2]) = \delta/4$) while `δ / 4 ∉ mlLocalMaxSet y α β p`
  (`erratum_stationary_kink_not_localMax` in `ErrataExamples.lean`).
- `ProfileLikelihood.lean` proves the exact inclusion `mlLocalMaxSet_subset_stationaryThetaSet` and
  converse away from boundary points `mem_mlLocalMaxSet_of_stationary_nonboundary`;
  `Concentration.lean` proves almost-sure coincidence (`maxLocalMaxError_ae_eq_maxStationaryError`).

### 4. Denominator Bound and Consensus Proof Slips (Proposition A.2, Lemma A.3, and Corollary A.5)

- **Reversed and false finite-$t$ bound on $\overline{\nu}^{(t)}$ (proof of Lemma A.3)**: The
  proof of Lemma A.3 (Eq. (23)) claims $\overline{\nu}^{(t)} \ge \alpha^{-2}$ for all $t > 0$. In
  fact $\nu_i^{(t)} \le \alpha^{-2}$ for all $t$ (`nuSeq_le_inv_sq`), and at $t = 1$ with
  $\alpha = 1, \beta = 2$, admissible step size $\gamma^{(t)} = (t+2)^{-1/2}$, $N = 2$, primitive
  symmetric stochastic matrix $P_2 = \frac{3}{4} I + \frac{1}{4} K_2$ (`lazyCompleteMatrix2` in
  `ErrataExamples.lean`), and $y = 0$, we have
  `sampleMean (nuSeq lazyCompleteMatrix2 γ 0 1 2 δ 1) = 2^(-1/2) < 1 = α^(-2)`
  (`erratum_sampleMean_nuSeq_lt_inv_sq` in `ErrataExamples.lean`). The true bounds used in
  `Consensus.lean` are uniform positivity
  `min (γ 0 * α⁻¹ ^ 2) (β⁻¹ ^ 2) ≤ sampleMean (nuSeq ... (t + 1))`
  (`sampleMean_nuSeq_ge_min_pos`) and eventual lower bound
  `∀ᶠ t in atTop, β⁻¹ ^ 2 / 2 ≤ sampleMean (nuSeq ... t)`
  (`eventually_half_inv_sq_le_sampleMean_nuSeq`).
- **Additional consensus slips**: The proof of Proposition A.2 writes
  $\overline{x}^{(s)} - \overline{u}$ for $\overline{x}^{(t_0)} - \overline{u}$; the proof of
  Lemma A.3 factors $\overline{\mu}^{(t)} / \overline{\nu}^{(t)}$ out of
  $\frac{\mu_i^{(t)}}{\nu_i^{(t)}\overline{\nu}^{(t)}}(\Omega\nu^{(t)})_i$ as $1 + O(\gamma^{(t)})$
  even when $\overline{\mu}^{(t)} = 0$ (`thetaHatSeq_sub_ratio_isLittleO` handles this ratio
  directly without dividing by $\overline{\mu}^{(t)}$); and Corollary A.5 omits $\mathbbm{1}$ on
  $\widehat{\theta}(\widehat{\omega}^{IA})$.

### 5. Closure Adjacency, Finite-$t$ $c^{(t)}$ Bound, and Proposition A.10 Factoring (Definition A.6, Lemma A.7, and Proposition A.10)

- **Non-adjacent cells admitted by Definition A.6**: Requiring only nonemptiness of
  `diagSet y δ ω` and `diagSet y δ ω'`, `_root_.hammingDist ω ω' = 1`, and
  `∀ a ∈ diagSet y δ ω, ∀ b ∈ diagSet y δ ω', a < b` fails to enforce adjacency along $\Lambda$.
  For $N = 2$, `y = ![0, 5]`, `δ = 1`, `ω = ![.betaMinus, .betaMinus]` and
  `ω' = ![.betaPlus, .betaMinus]` satisfy all listed conditions yet are separated by the
  `(.alpha, .betaMinus)` cell (`closure (diagSet y δ ω) ∩ closure (diagSet y δ ω') = ∅`, so
  `¬ IsFutureFollower y δ ω ω'`; witnessed by `erratum_nonadjacent_cells_without_closure` in
  `ErrataExamples.lean`). Including closure adjacency
  `(closure (diagSet y δ ω) ∩ closure (diagSet y δ ω')).Nonempty` in `IsFutureFollower`
  characterizes adjacent future-followers (`isFutureFollower_coord_cases`,
  `isFutureFollower_unique_right`).
- **False finite-$t$ upper bound on $c^{(t)}$ (Lemma A.7, Eq. (25))**: Lemma A.7 and its proof
  assert $c^{(t)} \in [\alpha^2/\beta^2, \beta^2/\alpha^2]$ for all $t$, which fails for small $t$
  because $\overline{\nu}^{(t+1)}$ starts at $\gamma^{(0)}\alpha^{-2}$ rather than in
  $[\beta^{-2}, \alpha^{-2}]$. For $\alpha = 1, \beta = 21/20, p = 1/3$,
  $\gamma^{(t)} = (t+2)^{-1/2}$, $N = 2$, primitive $P_2 = \frac{3}{4} I + \frac{1}{4} K_2$
  (`lazyCompleteMatrix2`), and $y = 0$, at $t = 1$ we have
  `(21 / 20)^2 < parallelStepCoeff lazyCompleteMatrix2 γ 0 1 (21/20) δ 1`
  (`erratum_parallelStepCoeff_gt_sq_ratio` in `ErrataExamples.lean`). In `SwitchingRegions.lean`
  (`parallel_mean_step`), `α^2 / β^2 ≤ parallelStepCoeff ... t` holds for all $t \ge 1$, and
  `parallelStepCoeff ... t ≤ 2 * (β^2 / α^2)` holds for all `t ≥ T_c`.
- **F2/F3 factoring of Proposition A.10**: In `SwitchingRegions.lean`, Proposition A.10 (property
  F2) is factored into two steps to avoid an unaddressed opposite transition layer
  $\mathcal{L}_{\omega^-,\omega}^\epsilon \cap \Theta_\omega^\epsilon$ in the source proof:
  unconditional transitivity (`eventually_notMem_MRegion`, proved without nonnegative eigenvalues)
  establishes eventual exit from $M_\omega^\epsilon$ (and the forward transition layer
  $\mathcal{L}_{\omega,\omega^+}^\epsilon$), while full eventual exit from $\Theta_\omega^\epsilon$
  (`eventually_notMem_thetaTubeRegion_of_notMem_LRegion`) requires ruling out oscillation in all
  transition layers via Proposition A.12 (`limbo1`, under Appendix A's standing
  nonnegative-eigenvalue hypothesis).
- **Minor notation/index typos**: The proof of Lemma A.7 prints $\overline{\mu}^{(t)}$ instead of
  $\overline{\nu}^{(t)}$ in its first displayed denominator, alongside minor index/notation slips in
  the surrounding Appendix A switching-region derivations (Eq. (24), Proposition A.8, and
  Proposition A.10).

### 6. Alternating-Input Remainder Bound and Proof Index Slips (Lemma A.11, Proposition A.12, and Eq. (37))

- **One-sided vs. two-sided remainder bound (Lemma A.11)**: Lemma A.11 states a one-sided upper
  bound $b_\delta^{(t)} \le \delta\gamma^{(t)}$ (and alternates between $A_\delta^{(t)}$ and
  $a_\delta^{(t)}$), whereas Proposition A.12 requires the two-sided bound $|b^{(t)}| \le \eta\gamma^{(t)}$
  proved in `quellodellenote` (`AlternatingLemma.lean`).
- **Index and remainder slips in proofs (Lemma A.11 and Proposition A.12)**: In the proof of
  Lemma A.11 (Eqs. (29)–(33) and surrounding displays), there is a stray $v$ before Eq. (29),
  Eqs. (29)–(30) write $P^t$ / $F^{(t-1)}$ for $P^{t - t_0}$ / $F^{(t)}$, and the final spectral
  display writes $\lambda_j^{t - \tau_{2k} - 1}$ for $\lambda_j^{t - \tau_{2k}}$ while omitting the
  restriction $j \ge 2$ ($\lambda_j \ne 1$). In the proof of Proposition A.12, the mean display
  before Eq. (37) writes $\overline{\widehat{\theta}}$ for $\overline{\mu}$, and Eq. (37) prints a
  stray $+ a_\delta^{(t)}$ in place of the $o(\gamma^{(t)})$ remainder
  $(b_\mu^{(t)} - r^{(t)} b_\nu^{(t)}) / \overline{\nu}^{(t)}$.

### 7. Concentration Events, Finite-$N$ Proof of Proposition 4.4, and $\beta / \alpha \to 1^+$ Limit (Theorem 4.2, Proposition 4.4, and Section 4.3)

- **Events $\mathcal{B}_2$ and $\mathcal{B}_3$ (Appendix B proof of Theorem 4.2)**: The definition
  of $\mathcal{B}_2 = \{\exists i, j,\, |y_i - y_j| < N^{-4}\}$ omits $i \ne j$, under which
  choosing $i = j$ gives $\mathbb{P}(\mathcal{B}_2) = 1$ for every $N \ge 1$
  (`erratum_badEvent2_without_ne_prob_one` in `ErrataExamples.lean`; `Concentration.lean` uses
  $i \ne j$ in `badEvent2` and `badEvent3`). The definition of $\mathcal{B}_3$ likewise omits
  $i \ne j$ and writes the mismatched delimiter $(2\delta, 2\delta + N^{-4}\}$ instead of the
  symmetric band $||y_i - y_j| - 2\delta| \le N^{-4}$.
- **Mesh/deviation inequality sign and union (Appendix B proofs of Lemma B.1, Lemma B.3, and Theorem 4.2)**:
  In the proof of Theorem 4.2, the mesh deviation events reverse $> \epsilon/2$ to $\le \epsilon/2$
  and omit $\bigcup_{\zeta \in \mathcal{Z}}$, alongside minor indexing/notation slips in the
  proofs of Lemma B.1, Lemma B.3, and Theorem 4.2.
- **Finite-$N$ equality and swapped probabilities in Proposition 4.4 (Appendix B proof)**: The
  proof of Proposition 4.4 swaps $p$ and $1 - p$ and writes a finite-$N$ equality by treating
  $\widehat{\theta}_N$ as independent of $y_i$, while the final display omits $\lim_{N \to +\infty}$.
  For $N = 1, \alpha = 1, \beta = 2, p = 1/3$, $\widehat{\theta}_1^{\mathrm{ML}}(y) = y_1$ so
  $\widehat{\omega}_1^{\mathrm{ML}} \equiv \alpha$ and the exact expected Hamming error at $N = 1$
  is $p = 1/3$, strictly larger than $q(1/3, 1, 2)$ (`erratum_finite_concentration4_ne_limit` in
  `ErrataExamples.lean`). In `Concentration.lean` (`tendsto_expected_hammingDist_mlOmegaN`) and
  `SwitchingConvergence.lean` (`tendsto_expected_hammingDist_iaLimitOmega`), the limit
  $N^{-1}\mathbb{E}[d_H(\widehat{\omega}_N, \omega^\star)] \to q(p, \alpha, \beta)$ (Eq. (18)) is
  proved as $N \to \infty$.
- **Limit $\lim_{\beta/\alpha \to 1} q(p, \alpha, \beta)$ (Section 4.3, displayed equation after Proposition 4.4)**:
  The unnumbered display following Proposition 4.4 in Section 4.3 asserts
  $\lim_{\beta/\alpha \to 1} q(p, \alpha, \beta) = 1$, whereas for $0 < p \le 1/2$ (where
  $1 < ((1-p)/p)(\beta/\alpha)$ holds for all $\beta / \alpha > 1$), as $r = \beta/\alpha \to 1^+$,
  `classificationErrorLimit p α (r * α) → p` (not `1`), proved in
  `tendsto_classificationErrorLimit_ratio_one` (`erratum_classificationErrorLimit_ratio_one_ne_one`
  in `ErrataExamples.lean`). For $p < 1/2$, $\delta \to +\infty$ so both
  $\mathrm{erfc}(\delta/(\alpha\sqrt{2}))$ and $\mathrm{erfc}(\delta/(\beta\sqrt{2}))$ tend to
  $0$; for $p = 1/2$, $\delta \to \alpha$ (so $\delta/\alpha \to 1$ and $\delta/\beta \to 1$,
  whence the two $\mathrm{erfc}$ terms cancel to $1/2$).

## Source & Attribution

- **Title**: *A distributed classification/estimation algorithm for sensor networks*
- **Author(s)**: Fabio Fagnani, Sophie M. Fosson, Chiara Ravazzi
- **Copyright**: Copyright © 2012 Fabio Fagnani, Sophie M. Fosson, Chiara Ravazzi (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1206.3793 (`arXiv:1206.3793v1`); arXiv cs.MA (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_1206_3793`.
- **Canonical Upstream Carriers**: Built on Mathlib's `_root_.hammingDist`, `SimpleGraph`, `Matrix.rowStochastic`, `Matrix.IsSymm`, `Matrix.IsPrimitive`, `Matrix.IsHermitian` spectral decompositions, `EuclideanSpace ℝ V`, `MeasureTheory.Measure.infinitePi`, `ProbabilityTheory.gaussianReal`, `HasSubgaussianMGF`, `strong_law_ae`, TauCeti's `TauCeti.Real.erfc`, `TauCeti.Probability.gaussianMixturePDFReal`/`gaussianMixtureMeasure`, and `TauCeti.Probability.strong_law_ae_infinitePi`, plus PaperLib's `ProbabilityTheory.sampleMean`/`centerVec`, `Matrix.consensusProjMatrix`, `Matrix.secondEigenvalueAbs`, `ProbabilityTheory.gaussianScaleMixture`/`IsGaussianMixture`, and Gaussian Mills ratio tail bounds.
- **Coverage**: Formalizes Sections 2–4 and Appendices A–B of `IDCAforARXIV.tex` (`arXiv:1206.3793v1`), including the lazy-matrix remark of Section 4.2, the $O(\gamma^{(t)})$ convergence-rate remark, the uniform law of large numbers in Eq. (14), and all three parameter limits of $q(p, \alpha, \beta)$. Three source items lie outside theorem scope: (i) Section 3.3's external EM convergence remark, (ii) Section 4.3's explicitly unproved/deferred differentiability and unique-extremum properties of $\int_{\mathbb{R}} \mathcal{J}(s,\theta) f(s)\,ds$ noted after Eq. (15), and (iii) Section 5 (Simulations, empirical Monte Carlo plots `BER_*.eps`). Figure `fig3b.eps` (`MRegion` and `LRegion` geometry) and Figures `L1.eps`/`L2.eps` (profile-likelihood maxima) are faithfully reflected in the formalization.

## Module Map & Paper Correspondence

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 2, Sec. 3.1–3.2 (Eqs. (1)–(8)), Sec. 4.2 lazy remark | `Model.lean` | `_root_.hammingDist` (Mathlib), `ProbabilityTheory.sampleMean` (PaperLib), `IsAdaptedTo`, `isPrimitive_of_connected_of_diag_pos`, `lazyMatrix_isPrimitive_pos_eigs`, `thresholdDelta`, `gaussianMixturePDF` (`TauCeti.Probability.gaussianMixturePDFReal`), `scaledLogLikelihood_eq`, `thetaHat_isMaxOn`, `omegaHat_isMaxOn` |
| Sec. 3.3, Sec. 4.1 (Eqs. (12)–(13)), App. A (Eq. (19)) | `Algorithm.lean` | `imlStep`, `emPosteriori`, `emStep`, `scaledLogLikelihood_imlStep_mono`, `linearConsensusSeq`, `iaState`, `muSeq`, `nuSeq`, `thetaHatSeq`, `omegaHatSeq`, `nuSeq_ge_min_pos` |
| Sec. 3.2 (Eqs. (9)–(11)), App. B (Eqs. (39), (46)) | `ProfileLikelihood.lean` | `profileLogLikelihood`, `exists_mlOptimal`, `hasDerivAt_profileLogLikelihood`, `stationaryThetaSet`, `mlLocalMaxSet`, `abs_sub_sampleMean_le_of_mem_stationaryThetaSet` |
| App. A (Eqs. (20)–(23), Lemma A.1, Prop. A.2, Lemma A.3, Cors. A.4–A.5) | `Consensus.lean` | `Matrix.consensusProjMatrix` (PaperLib), `consensusProjMatrix_mulVec_eq_centerVec`, `IsAdmissibleStepSize`, `isAdmissibleStepSize_rpow_neg`, `prod_one_sub_isBigO`, `consensusProjMatrix_linearConsensusSeq_isBigO`, `sampleMean_nuSeq_ge_min_pos`, `thetaHatSeq_sub_ratio_isLittleO`, `sampleMean_thetaHatSeq_isLittleO`, `tendsto_thetaHatSeq_of_eventually_const` |
| Sec. 3.1, App. B (Eqs. (41)–(45), Lemmas B.1–B.3) | `GaussianMixtureProb.lean` | `gaussianMixtureMeasure` (`TauCeti.Probability.gaussianMixtureMeasure`), `iidMixtureMeasure`, `gammaN`, `gammaInfty`, `lemma1_prob_bound`, `lemma1bis`, `prob_gammaN_mem_thetaRegion_le` |
| Sec. 4.3 & App. B (Theorem 4.2, Corollary 4.3 ML, Proposition 4.4 ML, $q(p, \alpha, \beta)$ limits) | `Concentration.lean` | `mlThetaN`, `mlOmegaN`, `concentration2`, `tendsto_selector_ae_and_L2`, `tendsto_mlThetaN_ae_and_L2`, `classificationErrorLimit`, `tendsto_expected_hammingDist_mlOmegaN`, `tendsto_classificationErrorLimit_*` |
| Sec. 4.3 (Eqs. (14)–(15)) | `UniformLLN.lean` | `profileIntegrand`, `profileLogLikelihood_eq_sampleMean_profileIntegrand`, `profileIntegrand_eq_max`, `continuous_expectedProfileIntegrand`, `uniform_lln_profileLogLikelihood` |
| App. A ((C1)/(C2), Def. A.6, Eq. (24)–(28), Lemma A.7, Prop. A.8, Lemma A.9, Prop. A.10 F2/F3 factoring) | `SwitchingRegions.lean` | `AugLabel`, `thetaRegion`, `IsGenericData`, `IsFutureFollower`, `MRegion`, `LRegion`, `LRegion_threshold_bounds`, `consensusTube_eq_iUnion_MRegion_union_LRegion`, `parallel_mean_step`, `eventually_invariant_MRegion`, `thetaHat_gt_diagSet_of_isFutureFollower`, `eventually_notMem_MRegion`, `eventually_notMem_thetaTubeRegion_of_notMem_LRegion` |
| App. A (Lemma A.11, Eqs. (29)–(33)) | `AlternatingLemma.lean` | `scaleRatio`, `tendsto_scaleRatio_succ_div`, `alternatingWeight`, `alternatingWeight_bounds`, `quellodellenote_of_cutoff`, `quellodellenote` |
| Sec. 4.2 (Theorem 4.1, $N=1$, rate remark), App. A (Proposition A.12, Eqs. (36)–(37)), Sec. 4.3 (Corollary 4.3 & Proposition 4.4 IA), joint witness | `SwitchingConvergence.lean` | `card_eq_one_ia_converges`, `limbo1`, `converges_ia_of_isGenericData`, `ae_isGenericData_pi`, `iaLimitTheta`, `iaLimitOmega`, `teo_convergenza_ae`, `tendsto_iaLimitTheta_ae_and_L2`, `tendsto_expected_hammingDist_iaLimitOmega`, `joint_ia_nonvacuity_example` |
| Counterexamples for `## Formalization Notes` §§1–5, 7 | `ErrataExamples.lean` | `lazyCompleteMatrix2`, `erratum_scaledLogLikelihood_sign_ne`, `erratum_thresholdDelta_zero_of_ratio_le_one`, `erratum_stepSize_inv_not_mem_Ioo`, `erratum_stationary_kink_not_localMax`, `erratum_sampleMean_nuSeq_lt_inv_sq`, `erratum_nonadjacent_cells_without_closure`, `erratum_parallelStepCoeff_gt_sq_ratio`, `erratum_badEvent2_without_ne_prob_one`, `erratum_finite_concentration4_ne_limit`, `erratum_classificationErrorLimit_ratio_one_ne_one` |

# Causal Rate Distortion Function on Abstract Alphabets (`arXiv:1202.0895v1`)

This directory contains a complete, `sorry`-free Lean 4 formalization of every compiled definition,
assumption, measure construction, lemma, and theorem in `arXiv:1202.0895v1`, authored entirely
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_1202_0895`.

## Formalization Notes

This note documents five unguarded claims in the compiled preprint
`causal_RD_final.tex` (`arXiv:1202.0895v1`, *Causal Rate Distortion
Function on Abstract Alphabets: Optimal Reconstruction and Properties*, by Photios A. Stavrou,
Charalambos D. Charalambous, and Christos K. Kourtellaris) that admit counterexamples under the
paper's standing hypotheses, together with the formalized counterexamples and positive repairs under
standard Lean axioms.

---

### 1. Lemma 2.3 (Section 2.1, lines 289–302): Missing Finiteness Condition for `(3) → (1)`

- **Compiled statement**: Lemma 2.3 states that for every $n \in \mathbb{N}$, (1) $q_{0,n}(dy^n; x^n) =
  \overrightarrow{q}_{0,n}(dy^n; x^n)$ a.s., (2) $Y_i \leftrightarrow (X^i, Y^{i-1})
  \leftrightarrow (X_{i+1}, \ldots, X_n)$ for $0 \le i \le n - 1$, (3) $I(X^n; Y^n) =
  I(X^n \to Y^n)$, and (4) $Y^i \leftrightarrow X^i \leftrightarrow X_{i+1}$ for $0 \le i \le n - 1$
  are unconditionally equivalent.
- **Note**: In the chain rule decomposition
  $I(X^n; Y^n) = I(X^n \to Y^n) + \sum_{i=0}^{n-1} I(Y_i; X_{i+1}^n \mid X^i, Y^{i-1})$
  (`mutualInfo_eq_directedInfo_add_sum_condMutualInfoRV` in `ChainRuleAndMarkov.lean`), equality
  $I(X^n; Y^n) = I(X^n \to Y^n)$ holds automatically whenever $I(X^n \to Y^n) = \infty$, even if
  $\sum_{i=0}^{n-1} I(Y_i; X_{i+1}^n \mid X^i, Y^{i-1}) > 0$ and $q_{0,n}$ is non-causal.
- **Formalized counterexample**: `exists_causalMutualInfo_eq_directedInfo_nonCausal` and
  `causalMarkov_uncond_false` in `RepairsAndExamples.lean` construct an explicit horizon-$1$
  Polish-alphabet example on $\mathcal{X}_t = \mathcal{Y}_t = \mathbb{R}$ with i.i.d. uniform
  $[0, 1]$ source $X = (X_0, X_1)$ and deterministic anti-causal swap channel $(Y_0, Y_1) = (X_1, X_0)$,
  yielding $I(X^1; Y^1) = I(X^1 \to Y^1) = \infty$ while $q_{0,1}$ disagrees with every causal
  convolution kernel.
- **Formalization**: `causalChannel_equiv_uncond` establishes `(1) ↔ (2) ↔ (4)` and `(2) → (3)`
  unconditionally, while `causalMarkov_tfae_of_directedInfo_ne_top` and
  `causalMarkov_tfae_measure_of_directedInfo_ne_top` (`CausalMarkov.lean`) recover the full
  four-way equivalence under $I(X^n \to Y^n) \ne \infty$.

---

### 2. Lemma 2.10(2) (lines 379–383) and Theorem 2.11 (`Source Coding Theorem`, Section 2.2, lines 386–389)

- **Compiled statement**: Lemma 2.10(2) writes
  $\overrightarrow{P}_{Y^n \mid X^n}(dy^n \mid x^n) / P_{X^n}(dx^n) \le
  2^{n(\mathbb{I}_{X^n \to Y^n} + 3\epsilon)}$, and Theorem 2.11 asserts that for every stable
  source (`IsStableSource`, Definition 2.9) with uniformly bounded distortion, every rate
  $R > R^c(D)$ is achievable using `(n, 2^{nR}, D)` **causal** codes (`CausalCode`, Definition 2.5)
  constructed by random codebook generation in the sense of Ihara (1993).
- **Discrepancies**:
  1. *Causal vs. non-causal block codes*: Random block codebook lookup maps an entire source block
     $x^n$ to a codeword $y^n$, so the induced decoder at time $i$ generally depends on future source
     coordinates $X_{i+1}^n$ and is not causal in the sense of Definition 1.1 (`IsCausalCoder`). By
     the causal tree-counting converse of Neuhoff and Gilbert (1982, Theorem 1), causal coding of an
     i.i.d. uniform binary source under Hamming distortion strictly exceeds the Shannon/causal rate
     distortion bound $R^c(D)$ at $D = 1/4$: any causal code of rate $R$ has expected distortion at
     least $(1 - R / \log 2) / 2$ (nats), whereas $R^c(1/4) \le \log 2 - H_2(1/4) < \frac{1}{2}\log 2$.
  2. *Normalization and marginal ratio in Lemma 2.10(2)*: In Definition 2.8 (lines 351–352),
     typicality is defined with respect to the marginal $P_{Y^n}$ (not $P_{X^n}$) normalized by
     $\frac{1}{n+1}$ in natural logarithms (matching Eq. (3)), and Theorem 2.11 (line 387) repeats
     an extra $\frac{1}{n+1}$ factor inside $E\{\frac{1}{n+1} d_{0,n}(x^n, y^n)\}$.
- **Formalized counterexample**: `neuhoff_gilbert_causal_code_distortion_lower_bound`,
  `uniformBool_hamming_isStableSource`, and `sourceCodingTheorem_false` in `CodingTheorem.lean`
  prove that the i.i.d. uniform binary source with Hamming distortion satisfies `IsStableSource` yet
  no causal code family at rate $R \in (R^c(1/4), \frac{1}{2}\log 2)$ achieves distortion
  $1/4 + \delta$ for small $\delta > 0$.
- **Formalization**: `helpful_lemma_part2` (`CodingTheorem.lean`) proves the sharp natural-log
  Radon–Nikodym bound $(dP_{0,n}/d\pi_{0,n}) \le \exp(\mathbb{I} + (n+1)\epsilon)$ (and
  $\exp(n(\mathbb{I} + 3\epsilon))$ for $n \ge 1$). Replacing `CausalCode` with general block codes
  `NonCausalCode` in `RepairsAndExamples.lean`, `nonCausalSourceCodingTheorem_of_isStableSource`
  proves full achievability for every rate $R > R^c(D)$ on stable sources with uniformly bounded
  measurable distortion.

---

### 3. Theorem 4.2 (Section 4.1, lines 423–436): Missing Regularity for Gâteaux Differentiability

- **Compiled statement**: Theorem 4.2 states that if $\mathbb{I}_{\mu_{0,n}}(\overrightarrow{q}_{0,n})$
  is finite on $\overrightarrow{Q}_{0,n}(D)$ (under Assumption 4.1, `IsStationaryCausalSeq`), then
  $\overrightarrow{q}_{0,n} \mapsto \mathbb{I}_{\mu_{0,n}}(\overrightarrow{q}_{0,n})$ is
  Gâteaux differentiable at every point $\overrightarrow{q}_{0,n}^0 \in \overrightarrow{Q}_{0,n}(D)$
  with directional derivative
  $\int \log(\overrightarrow{q}_{0,n}^0 / \nu_{0,n}^0)\,
  d((\overrightarrow{q}_{0,n} - \overrightarrow{q}_{0,n}^0) \otimes \mu_{0,n})$.
- **Note**: On boundary kernels where $\overrightarrow{q}_{0,n}$ puts mass outside the
  support of $\overrightarrow{q}_{0,n}^0$ (so $P_1 \not\ll P_0$ or $\log(dP_0/d\pi_0) \notin L^1(P_1)$),
  the directional derivative need not exist finitely even when mutual information is finite on all
  Markov kernels and Assumption 4.1 holds along the entire convex segment.
- **Formalized counterexample**: `th5_counterexample_witness` and `th5_gateaux_false` in
  `OptimalKernel.lean` instantiate $n = 0$ on `Bool` with a uniform source, Hamming distortion,
  $D = 1$, noiseless identity kernel $q_0$, and bit-flip kernel $q_1$: both endpoints and all convex
  combinations satisfy `IsStationaryCausalSeq` and finite mutual information, yet the right
  directional quotient $((I(P_t) - I(P_0)) / t)$ diverges to $-\infty$ as $t \to 0^+$.
- **Formalization**: `causalMutualInfo_rightDeriv` (`OptimalKernel.lean`) proves existence and
  exact evaluation of the right directional derivative under $\mathbb{D}(P_0 \parallel \mu \times \nu_0)
  < \infty$, $P_1 \ll P_0$, $\mathbb{D}(P_1 \parallel \mu \times \nu_0) < \infty$, and
  $\mathrm{llr}(P_0 \parallel \mu \times \nu_0) \in L^1(P_1)$, and
  `causalMutualInfo_gateaux_of_boundedRatio` automatically discharges all regularity conditions when
  $P_1 \le C \cdot P_0$ for $C \ge 0$.

---

### 4. Theorem 4.3 (Equations (12)–(13), Section 4.1, lines 444–464): Missing Backward Bellman Value-Function Coupling

- **Compiled statement**: Under Assumption 4.1 and additive single-step distortion (note also line 445
  writes $\sum_{i=0}^n \rho_i$ without $\frac{1}{n+1}$ whereas Eq. (13) carries $\frac{1}{n+1}$),
  Theorem 4.3 claims that the Eq. (11) Lagrangian infimum is attained by an uncoupled myopic Gibbs
  product kernel Eq. (12),
  $$q^*_i(dy_i; y^{i-1}, x^i) = \frac{e^{s \rho_i(x^i, y^i)} \nu^*_i(dy_i; y^{i-1})}
  {\int_{\mathcal{Y}_i} e^{s \rho_i(x^i, y^i)} \nu^*_i(dy_i; y^{i-1})},$$
  yielding the rate-distortion formula Eq. (13).
- **Note**: In sequential causal coding on sources with temporal correlation (non-memoryless
  sources), choosing $Y_i$ shifts the future reference kernels $\nu^*_j(\cdot \mid y^{j-1})$ ($j > i$)
  and hence the future expected normalization terms. Stationarity of an optimal causal channel does
  not decouple this backward dependence: the true KKT/Bellman optimum tilts each step by
  $s \rho_i(x^i, y^i) - W_i(y^i, x^i)$, where $W_i$ is the backward continuation value function.
- **Formalized counterexample**: `optimalKernel_th6_false` in `OptimalGibbsCounterexample.lean`
  constructs a horizon-$1$ stationary homogeneous binary constant source $X_0 = X_1 \sim
  \mathrm{Bern}(1/2)$ with single-letter Hamming distortion and $D = 1/5$. Here
  $R_{0,1}^c(1/5) = \frac{13}{10}\log 2 - \frac{1}{2}\log 5 > 0$, the true optimal channel
  (`BSC(1/5)` followed by copying $y_0$) satisfies Assumption 4.1 (`IsStationaryCausalSeq`), and the
  unique dual multiplier is $s^* = -\log 2$, yet **every** Markov reference kernel family $\nu$ of
  the uncoupled Eq. (12) Gibbs form has causal Lagrangian strictly above $R_{0,1}^c(1/5)$.
- **Formalized repair and special-case recovery**:
  - `BellmanRecursion.lean` introduces `bellmanFutureValue` ($W_i$), `bellmanPartitionFn` ($Z_i$),
    `bellmanValue` ($V_i = -\log Z_i$), `bellmanStepKernel` ($q^*_i$), and the sequential causal
    prefix KL chain rule (`klDiv_jointMeasure_causalConvolve`).
  - `BellmanOptimal.lean` proves the telescoping KL identity (`bellman_kl_identity`), fixed-point
    Lagrangian optimality (`bellman_lagrangian_le_of_fixedPoint`,
    `bellman_lagrangian_le_of_fixedPoint_of_pos`), and direct rate-distortion attainment
    (`bellman_attains_rateDistortion_of_fixedPoint`, `bellman_attains_rateDistortion_of_fixedPoint_of_pos`).
  - `BellmanGibbsBridge.lean` proves exact recovery of Eqs. (12)–(13) whenever continuation values
    $W_i$ are constant (`bellmanCausalKernelSeq_isGibbs_of_futureConst`), at horizon $0$
    (`bellmanStepKernel_horizon_zero`), and for countable positive-mass product sources with
    memoryless reference and single-coordinate distortion (`bellmanCausalKernelSeq_isGibbs_of_product`),
    together with a concrete non-vacuity fixed-point witness (`exists_bellman_fixedPoint_witness`).

---

### 5. Theorem 4.4(3) (Section 4.2, lines 475–480): Missing Boundedness or Compactness-Continuity Condition for $D < D_{\max}$

- **Compiled statement**: Theorem 4.4(3) states unconditionally under the paper's Polish-alphabet
  framework that $R_{0,n}^c(D) > 0$ for all $D < D_{\max}$ whenever
  $D_{\max} = \min_{y^n \in \mathcal{Y}_{0,n}} \frac{1}{n+1}\sum_{i=0}^n \int_{\mathcal{X}_{0,i}}
  \rho_i(x^i, y^i)\,\mu_{0,i}(dx^i)$ exists, without imposing boundedness of $\rho_i$ or the
  Section 3 compactness and continuity hypotheses.
- **Note**: On unbounded Polish alphabets with unbounded distortion $\rho_i$, every
  deterministic reproduction $y^n$ can be $\mu$-integrable with uniform minimum distortion $D_{\max} > 0$,
  while a sequence of low-rate stochastic or rare-event channels achieves arbitrarily small distortion
  and vanishing mutual information, yielding $R_{0,n}^c(D) = 0$ for all $D > 0$.
- **Formalized counterexample**: `exists_unbounded_distortion_zero_rate_witness` and
  `causalInfoRateDistortion_pos_of_lt_min_unbounded_false` in `PropertiesRepairs.lean` construct a
  horizon-$0$ Polish-alphabet example on $\mathcal{X}_t = \mathcal{Y}_t = \mathbb{N}$ with geometric
  source $\mu(\{x\}) = 2^{-(x+1)}$ and nonnegative measurable distortion $\rho_0(x, y) = 1$ ($y = 0$),
  $2^{x+1}$ ($y = x + 1$), $0$ (otherwise): every $y \in \mathbb{N}$ is $\mu$-integrable with
  $\mathbb{E}_\mu[\rho_0(X, y)] = 1$ (attaining $D_{\max} = 1$ everywhere), yet deterministic maps
  $f_m(x) = \text{if } x = m \text{ then } 0 \text{ else } m + 1$ give $R_{0,0}^c(D) = 0$ for every
  $D > 0$.
- **Formalized repairs**:
  - *Bounded distortion* (`Properties.lean`): `causalInfoRateDistortion_pos_of_lt_min` proves
    $R_{0,n}^c(D) > 0$ for all $D < D_{\max}$ under uniform boundedness $0 \le \rho_i \le K$ ($K > 0$)
    via Pinsker's inequality (`fedotovPinsker_tvDist_le_toReal_klDiv`) and total variation.
  - *Section 3 compact-continuous setting* (`PropertiesRepairs.lean`):
    `causalInfoRateDistortion_pos_of_compact_continuous` (and
    `causalInfoRateDistortion_pos_of_compact_continuous_of_forall`) proves $R_{0,n}^c(D) > 0$ for all
    $D < D_{\max}$ **without** any upper bound $\rho_i \le K$ under Section 3's hypotheses (Polish
    $\mathcal{X}_t$, compact Polish $\mathcal{Y}_t$, continuous $d_{0,n}(x^n, \cdot)$) via
    `exists_optimal_causalKernel`, `causalMutualInfo_eq_zero_iff`, and Fubini's theorem.

## Source & Attribution

- **Title**: *Causal Rate Distortion Function on Abstract Alphabets: Optimal Reconstruction and Properties*
- **Author(s)**: Photios A. Stavrou, Charalambos D. Charalambous, Christos K. Kourtellaris
- **Copyright**: Copyright © 2012 Photios A. Stavrou, Charalambos D. Charalambous, Christos K. Kourtellaris (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1202.0895 (`arXiv:1202.0895v1`); arXiv cs.IT (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Disclosed Statement Repairs

- **Axioms**: Every declaration in `Papers.arxiv_1202_0895` builds unconditionally under
  **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms
  and zero `sorry`s.
- **Compiled source coverage**: All 19 compiled formalizable items in
  `causal_RD_final.tex` (up to `\end{document}`) are formalized on
  canonical Mathlib, TauCeti, and PaperLib measure-theoretic probability kernels, Kullback–Leibler
  divergences, Prokhorov compactness, and Gâteaux calculus. (Section 2.2's unnumbered prose summary
  citing Tatikonda 2000/2004 on finite-alphabet sequential coding is historical context rather than a
  numbered claim of the preprint.)
- **Refuted unguarded statements and proved repairs (`## Formalization Notes`)**: Five unguarded statements in
  `arXiv:1202.0895v1` admit explicit counterexamples under the paper's standing assumptions; each is
  paired with a compiling disproof on genuine canonical carriers and a proved positive theorem under
  sharpened hypotheses:
  1. **Lemma 2.3 `(3) → (1)` (`lem1`)**: Does not hold as written when $I(X^n \to Y^n) = \infty$
     (`causalMarkov_uncond_false`); repaired unconditionally for `(1) ↔ (2) ↔ (4)` and `(2) → (3)`
     (`causalChannel_equiv_uncond`) and four-way equivalence under $I(X^n \to Y^n) \ne \infty$
     (`causalMarkov_tfae_of_directedInfo_ne_top`).
  2. **Lemma 2.10(2) (`helpful_lemma`) & Theorem 2.11 (`Source Coding Theorem`)**: The universal
     causal source coding statement for `CausalCode` at rates $R > R^c(D)$ admits a counterexample via the
     Neuhoff–Gilbert causal lower bound on an i.i.d. uniform binary source at $D = 1/4$
     (`sourceCodingTheorem_false`), and Lemma 2.10(2)'s exponent/base normalization is recorded as
     $(n+1)\epsilon$ in nats relative to $P_{Y^n}$ (`helpful_lemma_part2`). Dropping the causality
     constraint yields the proved non-causal block coding theorem (`NonCausalCode`,
     `nonCausalSourceCodingTheorem_of_isStableSource`).
  3. **Theorem 4.2 (`th5`)**: Unguarded Gâteaux differentiability of $\mathbb{I}_{\mu_{0,n}}$ at
     every feasible causal kernel admits a counterexample at a boundary kernel under Assumption 4.1
     (`th5_gateaux_false`); repaired under KL finiteness, absolute continuity, and log-likelihood
     integrability (`causalMutualInfo_rightDeriv`, `causalMutualInfo_gateaux_of_boundedRatio`).
  4. **Theorem 4.3 (`th6`, Eqs. (12)–(13))**: The uncoupled myopic Gibbs product formula Eq. (12)
     admits a counterexample on a stationary binary source whose true optimal channel satisfies Assumption 4.1
     (`optimalKernel_th6_false`); repaired via backward Bellman dynamic programming
     (`bellman_kl_identity`, `bellman_lagrangian_le_of_fixedPoint`,
     `bellman_attains_rateDistortion_of_fixedPoint`) and recovered in horizon-$0$ and product cases
     (`bellmanStepKernel_horizon_zero`, `bellmanCausalKernelSeq_isGibbs_of_product`), with a
     concrete non-vacuity fixed-point witness (`exists_bellman_fixedPoint_witness`).
  5. **Theorem 4.4(3) (`prop1`)**: Strict positivity $R_{0,n}^c(D) > 0$ for all $D < D_{\max}$
     fails on unbounded Polish alphabets with integrable unbounded distortion
     (`exists_unbounded_distortion_zero_rate_witness`,
     `causalInfoRateDistortion_pos_of_lt_min_unbounded_false`); repaired both under uniform distortion
     boundedness $0 \le \rho_i \le K$ (`causalInfoRateDistortion_pos_of_lt_min`) and under Section 3's
     compact-output continuity hypotheses without any upper bound $\rho_i \le K$
     (`causalInfoRateDistortion_pos_of_compact_continuous`).

## Module Map

| Module | Role | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_1202_0895.lean`](Papers/arxiv_1202_0895/) | Root import bundle | Re-exports all 13 sub-modules |
| [`Defs.lean`](Papers/arxiv_1202_0895/Defs.lean) | Core alphabets, channels, RD & stability defs | `IsCausalCoder`, `CausalKernelSeq`, `causalConvolve`, `jointMeasure`, `marginalMeasure`, `productMeasure`, `causalMutualInfo`, `directedInfo`, `feasibleCausalKernels`, `causalInfoRateDistortion`, `CausalCode`, `IsStableSource`, `IsStationaryCausalSeq` |
| [`ChainRuleAndMarkov.lean`](Papers/arxiv_1202_0895/ChainRuleAndMarkov.lean) | Prefix maps & directed-info chain rule | `isCausalCoder_iff_exists_prefixMap`, `causalMutualInfo_eq_lintegral_klDiv`, `mutualInfo_eq_directedInfo_add_sum_condMutualInfoRV`, `directedInfo_le_mutualInfo` |
| [`CausalMarkov.lean`](Papers/arxiv_1202_0895/CausalMarkov.lean) | Causal Markov characterization (Lemma 2.3) | `causalChannel_equiv_uncond`, `causalMarkov_tfae_of_directedInfo_ne_top`, `causalMarkov_tfae_measure_of_directedInfo_ne_top` |
| [`CodingTheorem.lean`](Papers/arxiv_1202_0895/CodingTheorem.lean) | Lemma 2.10, Neuhoff–Gilbert & disproof of Thm 2.11 | `helpful_lemma_part1`, `helpful_lemma_part2`, `neuhoff_gilbert_causal_code_distortion_lower_bound`, `uniformBool_hamming_isStableSource`, `sourceCodingTheorem_false` |
| [`Properties.lean`](Papers/arxiv_1202_0895/Properties.lean) | Properties of $R_{0,n}^c(D)$ (Theorem 4.4) | `causalInfoRateDistortion_antitone`, `convexOn_toReal_causalInfoRateDistortion`, `causalInfoRateDistortion_eq_zero_of_ge_prodExpectedDistortion`, `causalInfoRateDistortion_eq_zero_of_ge_min`, `causalInfoRateDistortion_pos_of_lt_min`, `exists_nondegenerate_causal_rd_witness` |
| [`PropertiesRepairs.lean`](Papers/arxiv_1202_0895/PropertiesRepairs.lean) | General-marginal Thm 4.4(2), Sec. 3 Thm 4.4(3) & counterexample | `marginalProdExpectedDistortion`, `causalPastExpectedDistortion`, `causalInfoRateDistortion_eq_zero_of_ge_marginalProdExpectedDistortion`, `causalInfoRateDistortion_pos_of_compact_continuous`, `exists_unbounded_distortion_zero_rate_witness`, `causalInfoRateDistortion_pos_of_lt_min_unbounded_false` |
| [`RepairsAndExamples.lean`](Papers/arxiv_1202_0895/RepairsAndExamples.lean) | Lem 2.3 disproof & repaired non-causal Thm 2.11 | `exists_causalMutualInfo_eq_directedInfo_nonCausal`, `causalMarkov_uncond_false`, `NonCausalCode`, `nonCausalSourceCodingTheorem_of_isStableSource` |
| [`Existence.lean`](Papers/arxiv_1202_0895/Existence.lean) | Weak compactness & existence (Lem 3.1, Thm 3.2) | `causalJointMeasures`, `feasibleJointMeasures`, `isCompact_causalJointMeasures`, `isCompact_feasibleJointMeasures`, `exists_causalKernelSeq_causalConvolve_eq`, `exists_optimal_causalKernel`, `exists_optimal_causalKernelSeq` |
| [`OptimalKernel.lean`](Papers/arxiv_1202_0895/OptimalKernel.lean) | Gâteaux derivative & Eq. (11) duality (Thm 4.2) | `th5_counterexample_witness`, `th5_gateaux_false`, `causalMutualInfo_rightDeriv`, `causalMutualInfo_gateaux_of_boundedRatio`, `causalLagrangian`, `causalInfoRateDistortion_eq_iSup_dual`, `dual_neg_and_distortion_eq_of_pos` |
| [`OptimalGibbsCounterexample.lean`](Papers/arxiv_1202_0895/OptimalGibbsCounterexample.lean) | Eq. (12)–(13) formulation & disproof of Thm 4.3 | `gibbsPartitionFn`, `gibbsStepKernel`, `IsGibbsCausalKernelSeq`, `gibbsRateDistortionRHS`, `optimalKernel_th6_false` |
| [`BellmanRecursion.lean`](Papers/arxiv_1202_0895/BellmanRecursion.lean) | Backward Bellman DP & prefix KL chain rule | `prefixStepKernel`, `causalPastMeasure`, `bellmanFutureValue`, `bellmanValue`, `bellmanStepKernel`, `bellmanCausalKernelSeq`, `klDiv_jointMeasure_causalConvolve` |
| [`BellmanOptimal.lean`](Papers/arxiv_1202_0895/BellmanOptimal.lean) | Repaired Bellman optimality (Theorem 4.3) | `bellmanExpectation`, `bellman_kl_identity`, `bellman_lagrangian_le_of_fixedPoint`, `bellman_attains_rateDistortion_of_fixedPoint`, `bellman_attains_rateDistortion_of_fixedPoint_of_pos` |
| [`BellmanGibbsBridge.lean`](Papers/arxiv_1202_0895/BellmanGibbsBridge.lean) | Specialization to Eqs. (12)–(13) & witness | `bellmanStepKernel_eq_gibbsStepKernel_of_futureIndepLast`, `bellmanCausalKernelSeq_isGibbs_of_futureConst`, `bellmanStepKernel_horizon_zero`, `bellmanCausalKernelSeq_isGibbs_of_product`, `exists_bellman_fixedPoint_witness` |

## Source-to-Lean Correspondence

| Source Item (`causal_RD_final.tex`, `arXiv:1202.0895v1`) | Lean Declaration(s) |
|:--- |:--- |
| Definition 1.1 (`causal_coder`, L207) | `IsCausalCoder`, `isCausalCoder_iff_exists_prefixMap` |
| Definition 2.1 (`stochastic kernel`, L240) | `StochasticKernel`, `ProbabilityTheory.Kernel` |
| Definition 2.2 (`comprchan`, L248) | `CausalKernelSeq`, `causalConvolve`, `CausalChannelSet` |
| Measures **P1–P3** & Eqs. (3)–(5) (L260–287) | `jointMeasure`, `marginalMeasure`, `productMeasure`, `causalMutualInfo`, `directedInfo` |
| Lemma 2.3 (`lem1`, L289) | `causalChannel_equiv_uncond`, `causalMarkov_tfae_of_directedInfo_ne_top`, `causalMarkov_uncond_false` |
| Definition 2.4 (`def1`, L306) | `DistortionSeq`, `avgDistortion`, `expectedDistortion`, `feasibleCausalKernels`, `causalInfoRateDistortion`, `asymptoticCausalInfoRDF` |
| Definitions 2.5–2.9 (`causal_code`–`source_stable`, L327–370) | `CausalCode`, `IsAchievableRateDistortion`, `operationalCausalRDF`, `dirInfoTypicalSet`, `distortionTypicalSet`, `IsInfoDistortionStable`, `IsStableSource` |
| Lemma 2.10 (`helpful_lemma`, L374) | `helpful_lemma_part1`, `helpful_lemma_part2` |
| Theorem 2.11 (`Source Coding Theorem`, L386) | `sourceCodingTheorem_false`, `nonCausalSourceCodingTheorem_of_isStableSource` |
| Lemma 3.1 (`weak_compactness`, L399) | `isClosed_causalJointMeasures`, `isCompact_causalJointMeasures`, `isClosed_feasibleJointMeasures`, `isCompact_feasibleJointMeasures` |
| Theorem 3.2 (`existence_rd`, L410) | `exists_optimal_causalKernel`, `exists_optimal_causalKernelSeq` |
| Assumption 4.1 (`stationarity`, L419) | `IsProjectiveSource`, `IsStationarySource`, `IsSingleLetterDistortion`, `IsStationaryCausalSeq` |
| Theorem 4.2 (`th5`, L423) | `th5_gateaux_false`, `causalMutualInfo_rightDeriv`, `causalMutualInfo_gateaux_of_boundedRatio` |
| Equation (11) (`ex13`, L438) | `causalLagrangian`, `causalInfoRateDistortion_eq_iSup_dual`, `dual_neg_and_distortion_eq_of_pos` |
| Theorem 4.3 (`th6`, Eqs. (12)–(13), L444) | `optimalKernel_th6_false`, `bellman_kl_identity`, `bellman_lagrangian_le_of_fixedPoint`, `bellman_attains_rateDistortion_of_fixedPoint`, `bellmanCausalKernelSeq_isGibbs_of_product` |
| Theorem 4.4 (`prop1`, L468) | `causalInfoRateDistortion_antitone`, `convexOn_toReal_causalInfoRateDistortion`, `causalInfoRateDistortion_eq_zero_of_ge_prodExpectedDistortion`, `causalInfoRateDistortion_eq_zero_of_ge_marginalProdExpectedDistortion`, `causalInfoRateDistortion_eq_zero_of_ge_causalPastExpectedDistortion`, `causalInfoRateDistortion_eq_zero_of_ge_min`, `causalInfoRateDistortion_pos_of_lt_min`, `causalInfoRateDistortion_pos_of_compact_continuous`, `causalInfoRateDistortion_pos_of_lt_min_unbounded_false` |

## Verification

Built and checked against the frozen commit using scoped `lake build`,
`lake exe runLinter --no-build`, `lake exe module-system Papers.arxiv_1202_0895`,
and `lake exe axioms --module Papers.arxiv_1202_0895` (confirming only standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`).

# Convergence of Multiple Fourier Series for Bounded Partial Generalized Variation (`arXiv:1210.4440v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the convergence of multiple Fourier series of functions of bounded partial generalized variation*
- **Author(s)**: Ushangi Goginava, Artur Sahakian
- **Copyright**: Copyright © 2012 Ushangi Goginava, Artur Sahakian (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1210.4440v1 (`arXiv:1210.4440v1`); arXiv math.AP (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes U. Goginava and A. Sahakian's paper *On the convergence of multiple Fourier series of functions of bounded partial generalized variation* (`arXiv:1210.4440v1`) inside `namespace Papers.arxiv_1210_4440` on canonical shared carriers from `PaperLib`:

- [`PaperLib/Analysis/BoundedVariation/LambdaVariation/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/BoundedVariation/LambdaVariation/Basic.lean) (`namespace LambdaVariation`) — multidimensional generalized variation ($BV_\Lambda$, $CV_\Lambda$, $PBV_\Lambda$, $BV_H$, $CV_H$, $PBV_H$) and the partial modulus of variation $v_i(n, f)$.
- [`PaperLib/Analysis/Fourier/MultipleFourier/LambdaConvergence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/MultipleFourier/LambdaConvergence.lean) (`namespace MultipleFourier`) — Dirichlet kernels, rectangular Fourier partial sums, regular points, convergence classes on $T^d$, and the cited classical theorems of Dragoshanskiĭ, Bakhvalov, and Waterman.

## Formalization Notes

- **Theorem 3(b) and Corollary 3 (`main.tex:541–552`, `main.tex:633`, `main.tex:690–694`, `arXiv:1210.4440v1`)**: At `main.tex:633`, the proof estimates $\sum_{i=1}^{m_j} \frac{1}{i} \cdot \frac{i}{\lambda_i} \le C \frac{m_j}{\lambda_{m_j}} \log m_j$, which requires quasi-monotonicity of $n \mapsto \lambda_n / n$. Without such a hypothesis, the literal statements of Theorem 3(b) and Corollary 3 (`main.tex:690–694`) fail in dimension $d = 2$ for the explicit proper weight sequence `Papers.arxiv_1210_4440.counterexampleLambda`: `Papers.arxiv_1210_4440.not_theorem_3_b_literal`, `Papers.arxiv_1210_4440.not_theorem_3_b_literal_unbounded`, and `Papers.arxiv_1210_4440.not_corollary_3_literal` establish counterexamples under standard Lean axioms (`PBVLambda 2 counterexampleLambda ⊆ BVLambda 2 gammaLog20` and `PBVLambda 2 counterexampleLambda ⊆ CVH 2`, and every continuous $f \in BV_\Gamma(T^2)$ with $\gamma_n = n / \log^2(n + 20)$ converges at $(0, 0)$). Adding the sharp hypothesis `IsQuasiAntitoneDivId Λ` (or `AntitoneOn (fun n ↦ Λ n / n) (Set.Ici 1)`) repairs both claims cleanly (`theorem_3_b_repaired`, `theorem_3_b_of_antitone`, `corollary_3_repaired`, `corollary_3_of_antitone`).
- **Theorem 3(a) (`main.tex:535–539`, `main.tex:555`, `arXiv:1210.4440v1`)**: The proof at `main.tex:555` cites Corollary 1 (which assumes $\lambda_n / n \downarrow 0$). In Lean, `Papers.arxiv_1210_4440.theorem_3_a` is proved unconditionally without assuming monotonicity of $\lambda_n / n$ via `mu_summable_of_lambda_summable` and `pbvLambda_subset_cvH_of_mu_summable`.
- **Corollary 2(a)–(b) (`main.tex:673–686`, `arXiv:1210.4440v1`)**: Because $\log 1 = 0$ makes $n / \log^p n$ undefined at $n = 1$ (and non-monotone for small $n$), Corollary 2(a)–(b) (`corollary_2_a`, `corollary_2_b`, `corollary_2_b_rpow`) are formalized for proper weight sequences `IsProperLambdaSeq Λ` eventually equal to $n / \log^p n$ (`∃ N₀, ∀ n ≥ N₀, ...`), with non-vacuity existence proved in `exists_properLambdaSeq_log_pow_eps` and `exists_properLambdaSeq_log_pow`. Corollary 2(b) is formalized under Theorem 3's standing dimension hypothesis $d \ge 2$ (`corollary_2_b`, `corollary_2_b_rpow`). At $d = 1$, $n / \log^{d-1} n$ simplifies to $n = \mathrm{harmonicSeq}(n)$, giving $PBV_\Lambda(T^1) = BV_H(T^1)$, which is a class of convergence on $T^1$ by Waterman–Sahakian (`isClassOfConvergence_pbvLambda_one_log_pow_zero`). Note also that `main.tex:554` ("Proof of Theorem 2") and `main.tex:688` ("Theorem 2") refer to Theorem 3.
- **Measurability convention (`main.tex:83–84`, `main.tex:490`, `arXiv:1210.4440v1`)**: Following Mathlib's standard torus-integrability convention, `IsTorusFunction` requires Borel measurability (`Measurable f`) alongside coordinatewise $2\pi$-periodicity.

## Module Structure & Paper-to-Lean Mapping

| Paper Item (`main.tex`) | Lean Module | Declaration(s) in `Papers.arxiv_1210_4440` |
| --- | --- | --- |
| Definition 1 (L138–147) | `Defs`, `VariationInclusions` | `totalVariation`, `BVMulti`, `BVLambda`, `BVH`, `BVHardy`, `bvLambda_eq_bvHardy_of_bounds` |
| Definition 2 (L149–160) | `Defs` | `shiftSeq`, `shiftedIndexSetVariation`, `CVMulti`, `CVLambda`, `CVH` |
| Definition 3 (L162–170) | `Defs`, `VariationInclusions` | `coordVariation`, `partialVariation`, `PBVMulti`, `PBVLambda`, `PBVH`, `PBVHardy`, `pbvLambda_eq_pbvHardy_of_bounds` |
| Remark 1 (L199–210) | `HarmonicVariationBridge` | `remark_1_totalVariation_count`, `remark_1_partialVariation_count` |
| Theorem A(1) (L214–216) | `HarmonicVariationBridge` | `theorem_A_1` |
| Theorem A(2) (L217–220) | `VariationInclusions`, `HarmonicVariationBridge` | `IsLittleOHarmonic`, `iUnion_bvLambda_isLittleOHarmonic_subset_cvH`, `cvH_subset_iUnion_bvLambda_isLittleOHarmonic`, `theorem_A_2` |
| Theorem A(3) (L222–227) | `HarmonicVariationBridge` | `theorem_A_3` |
| Theorem 1 (L236–247) | `HarmonicVariationBridge` | `theorem_1` |
| Corollary 1 (L312–315) | `HarmonicVariationBridge` | `corollary_1` |
| Definition 4 (L317–325) | `Defs` | `partialModulusOfVariation` |
| Theorem 2 (L330–341) | `ModulusVariation` | `theorem_2` |
| Definition 5 (L489–498) | `FourierDivergence` | `IsClassOfConvergence`, `not_isClassOfConvergence_of_unbounded_at_zero` |
| Theorem WS (L512–515) | `LambdaConvergenceResults` | `theorem_WS` |
| Theorem B (L520–523) | `LambdaConvergenceResults` | `theorem_B` |
| Theorem 3(a) (L532–539) | `MuVariationRearrangement`, `MuVariationMajorants`, `MuVariationBridge`, `LambdaConvergenceResults` | `meanHarmonicWeight`, `pbvLambda_subset_cvH_of_mu_summable`, `mu_summable_of_lambda_summable`, `theorem_3_a` |
| Theorem 3(b) — literal counterexample (L541–552, L633) | `CounterexampleKernel`, `CounterexampleSequence`, `CounterexampleFolding`, `CounterexampleSubset`, `CounterexampleConvergence`, `CounterexampleDisproof` | `counterexampleLambda`, `pbvLambda_counterexampleLambda_subset_bvLambda_gammaLog20`, `tendsto_rectFourierPartialSum_zero_of_mem_bvGamma_two`, `nonvacuity_theorem_3_b_literal`, `not_theorem_3_b_literal`, `not_theorem_3_b_literal_unbounded` |
| Theorem 3(b) — repaired (L541–670) | `DivergenceSpace`, `DivergenceTestFunction`, `DivergenceNormBound`, `DivergenceProof` | `PBVContSpace`, `partialSumAtZeroCLM`, `pbvNorm_periodicTestFunction_le`, `IsQuasiAntitoneDivId`, `ineq3_rectFourierPartialSum_lower_bound`, `theorem_3_b_repaired`, `theorem_3_b_of_antitone`, `theorem_3_b_not_isClassOfConvergence_repaired`, `nonvacuity_theorem_3_b_repaired` |
| Corollary 2(a) (L673–679) | `LambdaConvergenceResults` | `corollary_2_a`, `exists_properLambdaSeq_log_pow_eps` |
| Corollary 2(b) (L681–686, $d \ge 2$) | `DivergenceProof` | `corollary_2_b`, `corollary_2_b_rpow`, `exists_properLambdaSeq_log_pow`, `isClassOfConvergence_pbvLambda_one_log_pow_zero` |
| Corollary 3 — literal counterexample & repaired (L690–694) | `CounterexampleDisproof`, `DivergenceProof` | `not_corollary_3_literal`, `corollary_3_repaired`, `corollary_3_of_antitone` |
| Theorem 4 (L698–705) | `ModulusVariation` | `ModulusConvergenceClass`, `theorem_4` |
| Corollary 4 (L707–714) | `ModulusVariation` | `ModulusBigOClass`, `corollary_4` |

## Verification

- `lake build`
- `lake exe axioms --module 'Papers.arxiv_1210_4440'`
- `lake exe module-system --require-oleans 'Papers.arxiv_1210_4440'`

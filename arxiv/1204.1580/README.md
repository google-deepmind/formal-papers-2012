# Certifying the Restricted Isometry Property is Hard (`arXiv:1204.1580v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Certifying the restricted isometry property is hard*
- **Author(s)**: Afonso S. Bandeira, Edgar Dobriban, Dustin G. Mixon, William F. Sawin
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1204.1580 (`arXiv:1204.1580v2`); DOI: https://doi.org/10.1109/TIT.2013.2248414; arXiv math.FA (2012)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, decision problems, and theorems of Bandeira, Dobriban, Mixon, and Sawin, *Certifying the Restricted Isometry Property is Hard* (`arXiv:1204.1580v2`, `rip_np_hard.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Restricted Isometry Property & Decision Problems (`Definition 1`, `Problem 2`, `Problem 3`)**:
   - Formalizes the $(K, \delta)$-restricted isometry property (`HasPaperRIP`) and proves its exact equivalence (`hasPaperRIP_iff_isRestrictedIsometry`) with `Matrix.IsRestrictedIsometry`.
   - Formalizes the rational RIP certification language `ripLanguage` (`Problem 2`), the integer matrix spark decision language `sparkLanguage` (`Problem 3`), its exact equivalence `mem_sparkLanguage_iff_spark_le` with `Matrix.spark`, and the polynomial bit-length bounded spark language `boundedSparkLanguage p`.
   - Defines prefix-free binary encodings `encodeSparkInstance` and `encodeRIPInstance` built on `Computability.encodeBinaryNatList` and proves their injectivity.

2. **Dyadic Scaling & Spectral Eigenvalue Separation (`Theorem 4`)**:
   - Given an integer matrix $\Psi \in \mathbb{Z}^{M \times N}$ with maximum entry magnitude $P = \|\Psi\|_{\max}$, constructs the dyadic scale $C = 2^c$ with `dyadicScaleExp M N P = (Nat.clog 2 (max 1 (M * N * P ^ 2)) + 1) / 2` (equivalently $c = \lceil\log_2(\sqrt{M N}\,P)\rceil$ for $M, N, P \ge 1$, and $c = 0$ when $M N P = 0$) and distortion $\delta = 1 - 2^{-d}$ where $d = 5 M N \max(1, p(M+N))$.
   - Uses the integral positive-definite Gram determinant bound $1 \le \det(\Psi_S^{\mathsf{T}} \Psi_S) = \prod_{k=1}^K \lambda_k \le \lambda_{\min} \cdot \lambda_{\max}^{K-1}$ together with the entrywise Hermitian eigenvalue bound $\lambda_{\max}(\Psi_S^{\mathsf{T}} \Psi_S) \le K M P^2$ (`Matrix.IsHermitian.abs_eigenvalues₀_le_of_entry_le`) to derive $\lambda_{\min}(\Psi_S^{\mathsf{T}} \Psi_S) \ge (K M P^2)^{-(K-1)}$ (`gram_min_eigenvalue_ge_of_linearIndependent`) and prove that $\Phi = C^{-1}\Psi$ satisfies $(K, \delta)$-RIP if and only if $\mathrm{spark}(\Psi) > K$ (`sparkToRIP_mem_iff`).

3. **Deterministic Polynomial-Time `FinTM2` Reduction (`Theorem 4`)**:
   - Proves that `sparkToRIP p` is computable in deterministic polynomial time (`ComputableInPolyTime`) on `FinTM2` (`computableInPolyTime_sparkToRIP`), yielding the Karp reduction `polyTimeManyOneReducible_boundedSpark_rip_compl` from `boundedSparkLanguage p` to `(ripLanguage)ᶜ`.

4. **Unconditional $\mathrm{NP}$-Hardness of Bounded-Entry Integer Matrix Spark (`Problem 3`) & Co-RIP (`Theorem 4`)**:
   - Formalizes both the Alexeev–Cahill–Mixon (2012) $1$-in-$3$ SAT gadget reduction (`oneInThreeToSpark_mem_iff`) and Khachiyan's (1995) Vandermonde matrix reduction from positive integer partition (`partitionToSpark_mem_boundedSparkLanguage_iff`, `computableInPolyTime_partitionToSpark`), proving unconditional $\mathrm{NP}$-hardness of `boundedSparkLanguage Polynomial.X` (`boundedSparkLanguage_isNPHard`), `sparkLanguage` (`sparkLanguage_isNPHard`), and `(ripLanguage)ᶜ` (`ripLanguage_compl_isNPHard`).

## Formalization Notes

- **Reduction convention (`Theorem 4`)**: Section 2 of the preprint defines polynomial-time reductions as Cook (oracle) reductions, and the proof of `Theorem 4` decides `Problem 3` via a single complementing query to an RIP oracle ($\Phi$ is $(K, \delta)$-RIP if and only if $\mathrm{spark}(\Psi) > K$). The formalization proves the strictly stronger Karp many-one $\mathrm{NP}$-hardness of the complement language `(ripLanguage)ᶜ` (`polyTimeManyOneReducible_boundedSpark_rip_compl`, `ripLanguage_compl_isNPHard`), which implies that any polynomial-time decider for `ripLanguage` yields $\mathrm{P} = \mathrm{NP}$.
- **Totalization and boundary guards (`Theorem 4`)**: To keep the dyadic scale $C = 2^c$ and distortion exponent $d = 5 M N B$ total on all natural-number inputs without $\log_2 0$ or division by zero, `dyadicScaleExp M N P` uses `max 1 (M * N * P ^ 2)` (giving $C = 1$ when $M N P = 0$) and `sparkToRIP p` sets $B = \max(1, p(M + N))$ so that $\delta = 1 - 2^{-5 M N B} \in (0, 1)$ whenever $M, N \ge 1$.
- **Finite input domains (`Problem 2`, `Problem 3`)**: `RIPInstance` takes rational matrices $\Phi \in \mathbb{Q}^{M \times N}$ and $\delta \in \mathbb{Q}$ with `1 ≤ K` and `0 < δ < 1` (matching the dyadic rational output of Section 3), while `SparkInstance` takes integer matrices $\Psi \in \mathbb{Z}^{M \times N}$ with column linear independence over $\mathbb{Q}$ (equivalent to $\mathbb{R}$ and $\mathbb{C}$), both equipped with injective prefix-free binary encodings (`encodeRIPInstance`, `encodeSparkInstance`).

## Module Map

| Source Item (`rip_np_hard.tex`) | Lean Module(s) | Main Declarations |
|:--- |:--- |:--- |
| `Definition 1` | `Papers/arxiv_1204_1580/Defs.lean` | `HasPaperRIP`, `hasPaperRIP_iff_isRestrictedIsometry` |
| `Problem 2` | `Papers/arxiv_1204_1580/Defs.lean` | `RIPInstance`, `ripLanguage`, `encodeRIPInstance` |
| `Problem 3` | `Papers/arxiv_1204_1580/Defs.lean`, `OneInThreeSATSpark.lean`, `VandermondeSpark.lean`, `SparkHardness.lean` | `SparkInstance`, `sparkLanguage`, `mem_sparkLanguage_iff_spark_le`, `boundedSparkLanguage`, `oneInThreeToSpark_mem_iff`, `partitionToSpark_mem_boundedSparkLanguage_iff`, `boundedSparkLanguage_isNPHard`, `sparkLanguage_isNPHard` |
| `Theorem 4` | `Papers/arxiv_1204_1580/SpectralBound.lean`, `BinaryArithPolyTime.lean`, `BinaryListPolyTime.lean`, `BinaryGcdPolyTime.lean`, `DyadicRationalPolyTime.lean`, `PolyTimeReduction.lean`, `SparkHardness.lean`, `Main.lean` | `sparkToRIP`, `sparkToRIP_mem_iff`, `computableInPolyTime_sparkToRIP`, `polyTimeManyOneReducible_boundedSpark_rip_compl`, `ripLanguage_compl_isNPHard`, `boundedSpark_rip_witness_separation`, `main_theorem` |

# Perturbation of the Group Inverse under Stable Perturbation in a Unital Ring

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All section and statement references below follow Fapeng Du and Yifeng Xue, *"The perturbation of the group inverse under the stable perturbation in a unital ring"*, [arXiv:1210.1627v1](https://arxiv.org/abs/1210.1627v1) (2012-10-05).

### 1. Missing $k^{-1}$ factor in the $(1,2)$ entry of Proposition 4.1 ($d c^\pi = 0$ case)

- **Source location**: Section 4, Proposition 4.1 (displayed statement vs. its proof).
- **Note**: In the $d c^\pi = 0$ branch of Proposition 4.1, the displayed formula writes the $(1,2)$ block entry as
  $$(1 + k^{-1} b^\pi d k^{-1} c^\# k^{-1} b^\# d) k^{-1} c^\# k^{-1},$$
  omitting a factor of $k^{-1}$ between $b^\#$ and $d$. Carrying out the block matrix product $(1_2 + C(a)) D(a)$ in the proof of Proposition 4.1 yields
  $$(1 + k^{-1} b^\pi d k^{-1} c^\# k^{-1} b^\# k^{-1} d) k^{-1} c^\# k^{-1},$$
  which carries the $k^{-1}$ factor between $b^\#$ and $d$ and agrees with the specialized formula in Corollary 4.2(2) (where $b^\# k^{-1} = b^\#$).
- **Compiling counterexample (`Papers/arxiv_1210_1627/AntiTriangularMatrix.lean`)**: `Papers.arxiv_1210_1627.Matrix.not_isDrazinInverseOf_antiTriangular_unrepaired` constructs an explicit counterexample over the ring $R = M_2(\mathbb{Z})$ using
  $$b = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}, \quad c = \begin{bmatrix} -1 & 1 \\ -2 & 2 \end{bmatrix}, \quad d = \begin{bmatrix} 0 & 0 \\ -1 & 1 \end{bmatrix}.$$
  Here $b^2 = b$ and $c^2 = c$ are group invertible ($b^\# = b$, $c^\# = c$), $k = b^\# b + c^\# c - 1 = \begin{bmatrix} -1 & 1 \\ -2 & 1 \end{bmatrix}$ is invertible in $M_2(\mathbb{Z})$ with $k^{-1} = \begin{bmatrix} 1 & -1 \\ 2 & -1 \end{bmatrix}$, and $d c^\pi = d (1 - c) = 0$. Yet the printed candidate matrix $X_{\mathrm{printed}}$ fails $M X_{\mathrm{printed}} = X_{\mathrm{printed}} M$: the $(0,0)$ entry of the top-left $2 \times 2$ block of $M X_{\mathrm{printed}}$ equals $1$ whereas that of $X_{\mathrm{printed}} M$ equals $2$, so `¬ IsDrazinInverseOf (twoByTwo d b c 0) xPrinted 1`.
- **Formalized formula (`Papers/arxiv_1210_1627/AntiTriangularMatrix.lean`)**: `Papers.arxiv_1210_1627.Matrix.drazinInverse_antiTriangular_of_mul_spectral_eq_zero` proves the exact repaired block formula with `(1 + kInv * drazinSpectralIdempotent b * d * kInv * drazinInverse c * kInv * drazinInverse b * kInv * d) * kInv * drazinInverse c * kInv` in the $(1,2)$ block entry.

## Source & Attribution

- **Title**: *The perturbation of the group inverse under the stable perturbation in a unital ring*
- **Authors**: Fapeng Du and Yifeng Xue
- **Copyright**: Copyright © 2012 Fapeng Du and Yifeng Xue (retained by the authors under the Creative Commons Attribution 3.0 Unported license).
- **Source**: [arXiv:1210.1627v1](https://arxiv.org/abs/1210.1627v1) (2012-10-05).
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`, <https://creativecommons.org/licenses/by/3.0/>; legal code at <https://creativecommons.org/licenses/by/3.0/legalcode>).
- **Disclaimer of Warranties**: The source preprint is provided without warranties of any kind (Sections 5–6 of the CC BY 3.0 legal code, <https://creativecommons.org/licenses/by/3.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1210_1627.lean`, `Papers/arxiv_1210_1627/*.lean`, and `Papers/arxiv_1210_1627/README.md`) is an AI-generated derivative work adapted from the source preprint, translating and formalizing its mathematical definitions, theorems, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries across Sections 2–4 of Du and Xue (`arXiv:1210.1627v1`, 2012-10-05) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no external pillar axioms, and no unproved hypotheses. All declarations reside inside `namespace Papers.arxiv_1210_1627`.

- **Generalizations**: Unused non-degeneracy side assumptions that are unnecessary in the underlying ring-theoretic proofs are omitted cleanly in four statements:
  - `a ≠ 0` in Lemma 2.3 (`Papers.arxiv_1210_1627.Ring.isDrazinInverseOf_one_of_isSemigroupInverse`, `Papers.arxiv_1210_1627.Ring.isGroupInvertible_of_isSemigroupInverse_of_isUnit`, `Papers.arxiv_1210_1627.Ring.drazinInverse_eq_of_isSemigroupInverse_of_isUnit`).
  - `p ≠ 0, 1` in Lemma 2.5 (`Papers.arxiv_1210_1627.Ring.isGroupInvertible_peirceUpper_of_isGroupInvertible`, `Papers.arxiv_1210_1627.Ring.drazinInverse_peirceUpper`, `Papers.arxiv_1210_1627.Ring.isGroupInvertible_peirceCorner_of_isGroupInvertible_peirceUpper`).
  - `a ≠ 0, b ≠ 0` in Corollary 3.5 (`Papers.arxiv_1210_1627.Ring.drazinInverse_perturbation_of_drazinIndex_le`, `Papers.arxiv_1210_1627.Ring.drazinInverse_perturbation`, where $i(x) = \max(\mathrm{ind}(x), 1)$ captures the positive index constraint cleanly).
  - `p ≠ 0` in Corollary 4.3 (`Papers.arxiv_1210_1627.Matrix.isGroupInvertible_antiTriangular_mul_star`, `Papers.arxiv_1210_1627.Matrix.drazinInverse_antiTriangular_mul_star`, `Papers.arxiv_1210_1627.Matrix.isGroupInvertible_antiTriangular_star_mul`, `Papers.arxiv_1210_1627.Matrix.drazinInverse_antiTriangular_star_mul`).
- **Repaired display typo**: Proposition 4.1 ($d c^\pi = 0$ branch) is formalized with the missing factor $k^{-1}$ restored between $b^\#$ and $d$ in the $(1,2)$ block entry, accompanied by a compiling $M_2(\mathbb{Z})$ counterexample to the printed entry in `## Formalization Notes`.
- **Concrete witnesses**: Non-degenerate, non-commuting witnesses verify joint satisfiability of the main hypotheses on $M_2(\mathbb{Q})$, $M_3(\mathbb{Q})$, and $M_2(\mathbb{Z})$ (including transpose `*`-ring idempotents).

## Module Map

All paper declarations live inside `namespace Papers.arxiv_1210_1627`.

| Source section & statement | Lean module | Main Lean declarations |
|:--- |:--- |:--- |
| Umbrella re-export | `Papers/arxiv_1210_1627.lean` | Re-exports all four submodules below |
| §2 Lemma 2.1 (Jacobson's lemma) | `Papers/arxiv_1210_1627/Lemmas.lean` | `Papers.arxiv_1210_1627.Ring.isUnit_one_add_mul_comm_iff`, `Papers.arxiv_1210_1627.Ring.ringInverse_one_add_mul`, `Papers.arxiv_1210_1627.Ring.ringInverse_one_add_mul_left`, `Papers.arxiv_1210_1627.Ring.mul_ringInverse_one_add_mul`, `Papers.arxiv_1210_1627.Ring.ringInverse_one_add_mul_eq` |
| §2 Lemma 2.2 (left-invertibility) | `Papers/arxiv_1210_1627/Lemmas.lean` | `Papers.arxiv_1210_1627.Ring.exists_mul_one_add_mul_eq_one`, `Papers.arxiv_1210_1627.Ring.isLeftUnit_one_add_mul_of_isLeftUnit` |
| §2 Lemma 2.3 ($\{1,2\}$-inverse $\to$ group inverse) | `Papers/arxiv_1210_1627/Lemmas.lean` | `Papers.arxiv_1210_1627.Ring.isDrazinInverseOf_one_of_isSemigroupInverse`, `Papers.arxiv_1210_1627.Ring.isGroupInvertible_of_isSemigroupInverse_of_isUnit`, `Papers.arxiv_1210_1627.Ring.drazinInverse_eq_of_isSemigroupInverse_of_isUnit` |
| §2 Corollary 2.4 (anti-diagonal $2 \times 2$ blocks) | `Papers/arxiv_1210_1627/Lemmas.lean` | `Papers.arxiv_1210_1627.Matrix.twoByTwo`, `Papers.arxiv_1210_1627.Matrix.isGroupInvertible_antiDiag`, `Papers.arxiv_1210_1627.Matrix.drazinInverse_antiDiag`, `Papers.arxiv_1210_1627.Matrix.isGroupInvertible_antiDiag_of_idem_comm`, `Papers.arxiv_1210_1627.Matrix.drazinInverse_antiDiag_of_idem_comm` |
| §2 Lemma 2.5 (+ lower Peirce duals) | `Papers/arxiv_1210_1627/Lemmas.lean` | `Papers.arxiv_1210_1627.Ring.isGroupInvertible_peirceUpper_of_isGroupInvertible`, `Papers.arxiv_1210_1627.Ring.drazinInverse_peirceUpper`, `Papers.arxiv_1210_1627.Ring.isGroupInvertible_peirceCorner_of_isGroupInvertible_peirceUpper`, `Papers.arxiv_1210_1627.Ring.isGroupInvertible_peirceCorner_of_isGroupInvertible_peirceLower`, `Papers.arxiv_1210_1627.Ring.drazinInverse_peirceLower` |
| §2 Definition 2.6 & Proposition 2.7 (stable perturbation) | `Papers/arxiv_1210_1627/Lemmas.lean` | `Papers.arxiv_1210_1627.Ring.IsStablePerturbation`, `Papers.arxiv_1210_1627.Ring.stablePerturbation_tfae`, `Papers.arxiv_1210_1627.IsGroupInvertible.mul_drazinInverse_mul`, `Papers.arxiv_1210_1627.Matrix.ratWitnessGroupInv`, `Papers.arxiv_1210_1627.Matrix.ratWitnessPertStable` |
| §3 Auxiliary operators & Lemma 3.1 | `Papers/arxiv_1210_1627/GroupPerturbation.lean` | `Papers.arxiv_1210_1627.Ring.pertPhi`, `Papers.arxiv_1210_1627.Ring.pertB`, `Papers.arxiv_1210_1627.Ring.pertC`, `Papers.arxiv_1210_1627.Ring.pertD`, `Papers.arxiv_1210_1627.Ring.pertK`, `Papers.arxiv_1210_1627.Ring.isDrazinInverseOf_pertB_mul`, `Papers.arxiv_1210_1627.Ring.isGroupInvertible_pertB_mul`, `Papers.arxiv_1210_1627.Ring.drazinInverse_pertB_mul` |
| §3 Theorem 3.2 (forward perturbation) | `Papers/arxiv_1210_1627/GroupPerturbation.lean` | `Papers.arxiv_1210_1627.Ring.isDrazinInverseOf_perturbation`, `Papers.arxiv_1210_1627.Ring.isGroupInvertible_of_isStablePerturbation`, `Papers.arxiv_1210_1627.Ring.drazinInverse_of_isStablePerturbation` |
| §3 Proposition 3.3 ($K(a, \bar{a})$ equivalence) | `Papers/arxiv_1210_1627/GroupPerturbation.lean` | `Papers.arxiv_1210_1627.Ring.perturbation_tfae`, `Papers.arxiv_1210_1627.Ring.isUnit_pertK_iff_isStablePerturbation_and_isUnit`, `Papers.arxiv_1210_1627.Matrix.ratWitnessGroupPerturbation` |
| §3 Theorem 3.4 (converse $\Phi(a)$ invertibility) | `Papers/arxiv_1210_1627/DrazinPerturbation.lean` | `Papers.arxiv_1210_1627.Ring.isUnit_one_add_drazinInverse_mul_and_pertPhi_of_isUnit_pertK`, `Papers.arxiv_1210_1627.Ring.isUnit_pertPhi_of_isUnit_pertK` |
| §3 Corollary 3.5 (Drazin perturbation) | `Papers/arxiv_1210_1627/DrazinPerturbation.lean` | `Papers.arxiv_1210_1627.Ring.drazinInverse_perturbation_of_drazinIndex_le`, `Papers.arxiv_1210_1627.Ring.drazinInverse_perturbation`, `Papers.arxiv_1210_1627.Matrix.threeByThree`, `Papers.arxiv_1210_1627.Matrix.ratWitnessDrazinPerturbation` |
| §4 Proposition 4.1 (repaired $d c^\pi = 0$ case) | `Papers/arxiv_1210_1627/AntiTriangularMatrix.lean` | `Papers.arxiv_1210_1627.Matrix.isGroupInvertible_antiTriangular`, `Papers.arxiv_1210_1627.Matrix.drazinInverse_antiTriangular_of_spectral_mul_eq_zero`, `Papers.arxiv_1210_1627.Matrix.drazinInverse_antiTriangular_of_mul_spectral_eq_zero`, `Papers.arxiv_1210_1627.Matrix.not_isDrazinInverseOf_antiTriangular_unrepaired` |
| §4 Corollary 4.2 (idempotent absorption) | `Papers/arxiv_1210_1627/AntiTriangularMatrix.lean` | `Papers.arxiv_1210_1627.Matrix.isGroupInvertible_antiTriangular_of_idem_comm`, `Papers.arxiv_1210_1627.Matrix.drazinInverse_antiTriangular_of_idem_comm_of_spectral_mul_eq_zero`, `Papers.arxiv_1210_1627.Matrix.drazinInverse_antiTriangular_of_idem_comm_of_mul_spectral_eq_zero`, `Papers.arxiv_1210_1627.Matrix.intWitnessAntiTriangular` |
| §4 Corollary 4.3 ($*$-ring idempotents) | `Papers/arxiv_1210_1627/AntiTriangularMatrix.lean` | `Papers.arxiv_1210_1627.Matrix.isGroupInvertible_antiTriangular_mul_star`, `Papers.arxiv_1210_1627.Matrix.drazinInverse_antiTriangular_mul_star`, `Papers.arxiv_1210_1627.Matrix.isGroupInvertible_antiTriangular_star_mul`, `Papers.arxiv_1210_1627.Matrix.drazinInverse_antiTriangular_star_mul`, `Papers.arxiv_1210_1627.Matrix.intWitnessAntiTriangularStar` |

## Verification

- Module root `Papers.arxiv_1210_1627` (`Papers/arxiv_1210_1627.lean`, `Papers.arxiv_1210_1627.Lemmas`, `Papers.arxiv_1210_1627.GroupPerturbation`, `Papers.arxiv_1210_1627.DrazinPerturbation`, `Papers.arxiv_1210_1627.AntiTriangularMatrix`), checked with `lake build`, `lake exe runLinter --no-build Papers.arxiv_1210_1627.Lemmas Papers.arxiv_1210_1627.GroupPerturbation Papers.arxiv_1210_1627.DrazinPerturbation Papers.arxiv_1210_1627.AntiTriangularMatrix`, `lake exe axioms --module Papers.arxiv_1210_1627`, and `lake exe module-system PaperLib`.
- All declarations are proved without `sorry` and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

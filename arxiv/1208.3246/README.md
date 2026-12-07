# Hardy-Littlewood Inequalities for Norms of Positive Operators on Sequence Spaces (`arXiv:1208.3246`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Miguel Lacruz, *Hardy-Littlewood inequalities for norms of positive operators on sequence spaces* (`arXiv:1208.3246`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

The formalization covers every mathematical result proved in `main.tex` as well as a self-contained proof of the cited Maurey factorization theorem:

- **Sequence spaces and duality** (`Defs.lean`, `Duality.lean`): complex sequence spaces $\ell_p(\mathbb{N}, \mathbb{C})$ (`lp (fun _ : ℕ ↦ ℂ) p`) and $c_0(\mathbb{N}, \mathbb{C})$ (`ZeroAtInftyContinuousMap ℕ ℂ`), matrix representations, positive matrix operators (`IsPositiveOperator`), dual isometries $c_0^* \cong \ell_1$ and $\ell_p^* \cong \ell_{p^*}$, the $\ell_1$-operator norm identity $\|T\|_{1,t} = \sup_j \|T e_j\|_t$, the positive transpose operator $A^* \in \mathcal{B}(\ell_{q^*}, \ell_{p^*})$ with $\|A^*\|_{q^*,p^*} = \|A\|_{p,q}$, and the row-norm duality chain $\sup_j (\sum_k b_{j,k}^t)^{1/t} = \|B^*\|_{1,t} = \|B\|_{t^*,\infty} \le \|B\|_{p,p}$.
- **Theorem 3 (`\label{maurey1}`, Maurey's factorization theorem)** (`Maurey.lean`): proved from first principles under standard Lean axioms via Sion's minimax theorem (`Sion.exists_isSaddlePointOn`) and a diagonal compactness argument across the full range $0 < q \le p \le \infty$, $p \ge 1$ (including the quasi-Banach regime $0 < q < 1$), together with the Banach specialization ($1 \le q \le p \le \infty$).
- **Theorem 1 for positive operators** (`HardyLittlewood.lean`): both mixed $\ell_r(\ell_2)$ inequalities for $1 \le q \le 2 \le p \le \infty$, $1/r = 1/q - 1/p$ with sharp constant $M = 1$, proved from Maurey factorization and positive duality, plus the boundary case $p = q = 2$ ($r = \infty$).
- **Theorem 2 for positive operators** (`HardyLittlewood.lean`): the unified $\ell_r$-norm bound with sharp constant $M = 1$ valid for all $1 \le q < p \le \infty$ (both $r \ge 2$ and $r \le 2$), the improved estimate $\|a\|_s \le \|a\|_r \le \|A\|_{p,q}$ for $r \le 2$ (where $1/s = 1/(2r) + 1/4$ and $r \le s \le 2$), and the boundary case $p = q$ ($r = \infty$).
- **Sharpness and non-vacuity** (`HardyLittlewood.lean`): sharpness of the constant $M = 1$ on `rankOneUnitOp` and a non-degenerate infinite-dimensional strictly positive operator witness `strictPosRankOneOp` ($a_{j,k} = 2^{-j} 2^{-k} > 0$).

Note: In `main.tex`, Theorems 1 and 2 are first quoted in full generality (for arbitrary bounded linear operators, after Hardy and Littlewood 1934) as background before the paper proves them for positive matrix operators with improved constant $M = 1$ and improved exponent when $r \le 2$. This formalization proves all positive-operator results proved in the paper together with Maurey's factorization theorem (Theorem 3).

## Module Map

| File | Key Declarations (`Papers.arxiv_1208_3246.*`) |
|:--- |:--- |
| `Papers/arxiv_1208_3246.lean` | Public umbrella exporting all four modules |
| `Papers/arxiv_1208_3246/Defs.lean` | `SeqLp`, `SeqC0`, `basisVec`, `matrixEntry`, `HasNonnegEntries`, `IsMatrixRepresented`, `IsPositiveOperator`, `IsDiffExponent`, `littlewoodExponent`, `le_littlewoodExponent_and_le_two`, `diagSeq`, `diagOp`, `MaureyFactorization` |
| `Papers/arxiv_1208_3246/Duality.lean` | `seqInclusion`, `restrictOp`, `seqC0DualEquiv`, `seqLpDualEquiv`, `opNorm_from_one_eq_iSup`, `transposeOp`, `norm_transposeOp`, `transposeOp_eq_dualMap`, `rowTransposeOp`, `row_rpow_tsum_le`, `iSup_row_rpow_tsum_le` |
| `Papers/arxiv_1208_3246/Maurey.lean` | `BoundedPositiveOp`, `MaureyFactorizationGeneral`, `exists_maureyFactorizationGeneral_le`, `maurey_factorization_general_inf`, `exists_maureyFactorization_le`, `maurey_factorization_nonempty`, `maurey_factorization_inf` |
| `Papers/arxiv_1208_3246/HardyLittlewood.lean` | `hardy_positive_first`, `hardy_positive_second`, `hardy_positive_eq_two`, `hardy_positive`, `littlewood_positive_all_r`, `littlewood_positive_eq`, `littlewood_positive_le_two_improved`, `littlewood_positive`, `hardy_positive_sharp_one`, `littlewood_positive_sharp_one`, `nonvacuity_strictPos_operator` |

## Source & Attribution

- **Title**: *Hardy-Littlewood inequalities for norms of positive operators on sequence spaces*
- **Author(s)**: Miguel Lacruz
- **Copyright**: Copyright © 2012 Miguel Lacruz (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1208.3246 (`arXiv:1208.3246v1`); arXiv math.FA (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

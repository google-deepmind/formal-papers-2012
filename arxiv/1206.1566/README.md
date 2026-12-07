# Non-Pauli Observables for CWS Codes (`arXiv:1206.1566v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Non-Pauli Observables for CWS Codes* by Douglas F. G. Santiago, Renato
Portugal, and Nolmar Melo (`arXiv:1206.1566v1`).

## Formalization Notes

Source: Douglas F. G. Santiago, Renato Portugal, and Nolmar Melo, *"Non-Pauli Observables for CWS
Codes"*, `arXiv:1206.1566v1` (`cws-arxiv.tex`).

All definitions, propositions, lemmas, theorems, and corollaries in Sections 2 and 3 hold as stated
in `arXiv:1206.1566v1`. In the worked Section 4 example on the $((10, 20, 3))$ double-ring CWS code,
two typographical discrepancies appear in the printed lookup tables; both are documented below with
formal counterexamples to the verbatim printed entries and verified repairs in
`Papers/arxiv_1206_1566/TenQubitDecoding.lean`.

---

### 1. Section 4, Table 2 (`\label{table20}`, `cws-arxiv.tex` line 435): $V_2$ Entry for $A_3$

- **Compiled source statement**: Row $A_3$ of Table 2 (`\label{table20}`, line 435) lists
  $$V = 0000010001, \qquad V_1 = 0000000011, \qquad V_2 = 0000010010$$
  for the type-4 observable $A_3 = \mathcal{S}^V \mathcal{S}^{(V_1, V_2)}$ used in Figure 1
  (`\label{table30}`, lines 488–496) to decode the Pauli syndrome fibers $-++-$ ($\{X_3, Y_7\}$)
  and $--+-$ ($\{Y_9, Y_3\}$).
- **Note**: For the double-ring graph (`cws-arxiv.tex` lines 397–403, 1-indexed qubits
  $1, \dots, 10$ corresponding to `0..9 : Fin 10`), the classical images of $Y_7$ and $Y_9$ are
  $$\mathrm{Cl}_S(Y_7) = 0100011100, \qquad \mathrm{Cl}_S(Y_9) = 0001000111.$$
  Taking the binary inner product with the printed $V_2^{\mathrm{printed}} = 0000010010$ gives
  $\langle \mathrm{Cl}_S(Y_7), V_2^{\mathrm{printed}} \rangle = 1$ and
  $\langle \mathrm{Cl}_S(Y_9), V_2^{\mathrm{printed}} \rangle = 1$, so
  $\mathcal{S}^{V_2^{\mathrm{printed}}} \notin N_S(\{X_3, Y_7\})$ and Corollary 1 does not apply.
  Moreover, under Theorem 2, since $Y_7$ and $Y_9$ commute with
  $\mathcal{S}^{V_1}$ and anticommute with $\mathcal{S}^{V_2^{\mathrm{printed}}}$, the commutation
  shift is $F(Y_7) = F(Y_9) = V_1 = 0000000011$, and $V' = V + F(E) = 0000010010$ fails the
  linear system $C V' = p$ at the fifth codeword $C_5 = 0000101001$ (`tenQubitCodeword 4`):
  $\langle C_5, V' \rangle = 0$ whereas
  $\langle C_5, V_1 \rangle \vee \langle C_5, V_2^{\mathrm{printed}} \rangle = 1 \vee 0 = 1$.
  Consequently, $A_3^{\mathrm{printed}}$ is not a decoding observable on either $\{X_3, Y_7\}$ or
  $\{Y_9, Y_3\}$. (At $E = I$, columns $7$ and $9$ have identical bitwise OR with $V_1$ across all
  $20$ codewords, explaining how a single-bit transposition in $V_2$ preserved $C V = p$.)
- **Lean counterexamples**:
  - `Papers.arxiv_1206_1566.printedTable2A3V2_not_mem_stabCentralizer_x3_y7`
  - `Papers.arxiv_1206_1566.not_isDecodingObservable_printedTable2A3Op_x3_y7`
  - `Papers.arxiv_1206_1566.not_isDecodingObservable_printedTable2A3Op_y9_y3`
- **Verified repair**: Replacing $V_2$ by $0000011000$ (`![0, 0, 0, 0, 0, 1, 1, 0, 0, 0]`,
  `table2V2 2`) places $\mathcal{S}^{V_1}$ and $\mathcal{S}^{V_2}$ in both
  $N_S(\{X_3, Y_7\})$ and $N_S(\{Y_9, Y_3\})$, satisfies $C V = p$ (`isSlrSolution_table2 2`), and
  reproduces the exact Figure 1 eigenvalues $(+1, -1)$ on $(X_3, Y_7)$ and $(-1, +1)$ on
  $(Y_9, Y_3)$ (`repairedTable2A3_decodes_x3_y7_and_y9_y3`).

---

### 2. Section 4, Figure 1 (`\label{table30}`, `cws-arxiv.tex` lines 469–473): Eigenvalue Signs on Subtable $----$

- **Compiled source statement**: In Figure 1 (`\label{table30}`, lines 469–473), the subtable for
  Pauli measurement outcome $----$ lists errors $X_7, Y_5$ (`siteXPauli 6`, `siteYPauli 4`) and
  prints eigenvalue signs $+, -$ for $A_1 = \mathcal{S}^V \mathcal{S}^{(V_1, V_2)}$ with
  $V = 0000111001$, $V_1 = 0000100001$, $V_2 = 0001000011$.
- **Note**: On `doubleRingGraph`, the classical images of $X_7$ and $Y_5$ are
  $$\mathrm{Cl}_S(X_7) = r_7 = 0100010100, \qquad \mathrm{Cl}_S(Y_5) = e_5 + r_5 = 1001100001.$$
  Both commute with $\mathcal{S}^{V_1}$ and $\mathcal{S}^{V_2}$, so by Corollary 1 the eigenvalue
  of $A_1$ on $E \lvert\varphi\rangle$ ($\lvert\varphi\rangle \in \mathcal{C}$) is
  $(-1)^{\langle \mathrm{Cl}_S(E), V \rangle}$. Evaluating the binary inner products with
  $V = 0000111001$ yields
  $$\langle \mathrm{Cl}_S(X_7), V \rangle = 1 \implies (-1)^1 = -1, \qquad
    \langle \mathrm{Cl}_S(Y_5), V \rangle = 0 \implies (-1)^0 = +1,$$
  so the eigenvalue signs of $(X_7, Y_5)$ under $A_1$ are $-, +$ rather than $+, -$.
- **Lean counterexample**:
  - `Papers.arxiv_1206_1566.table2A1_disproves_printed_mmmm_signs`
- **Verified repair**: `Papers.arxiv_1206_1566.pauliSyndromeFiber_mmmm` and
  `Papers.arxiv_1206_1566.table2A1_eigenvalues_on_mmmm` establish that the $----$ fiber is
  $\{X_7, Y_5\}$ and that $A_1$ acts with opposite eigenvalues $-1$ on $X_7 \lvert\varphi\rangle$
  and $+1$ on $Y_5 \lvert\varphi\rangle$ across the entire codespace $\mathcal{C}$, distinguishing
  the two errors as required in Step 3 of Procedure 1.

## Source & Attribution

- **Title**: *Non-Pauli Observables for CWS Codes*
- **Author(s)**: Douglas F. G. Santiago, Renato Portugal, Nolmar Melo
- **Copyright**: Copyright © 2012 Douglas F. G. Santiago, Renato Portugal, Nolmar Melo (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1206.1566 (`arXiv:1206.1566v1`); arXiv quant-ph (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, the
hybrid Pauli/non-Pauli decoding protocol (Procedure 1), and the worked Section 4 example on the
$((10, 20, 3))$ double-ring codeword stabilized (CWS) quantum code in `arXiv:1206.1566v1` are
formalized inside `namespace Papers.arxiv_1206_1566` and verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional or
conjecture hypotheses.

- **Shared mathematical carriers**: multi-qubit Hilbert spaces `QuantumInformation.QubitSpace n`,
  single-site and multi-qubit Pauli operators (`pauliXOp`, `pauliYOp`, `pauliZOp`, `pauliXProd`,
  `pauliZProd`), the $n$-qubit Pauli group `QuantumInformation.pauliQubitGroup n`, and graphs
  `SimpleGraph (Fin n)` with binary adjacency matrices `SimpleGraph.adjMatrix (ZMod 2)`.
- **Non-theorem discussion**: Section 5 (*Conclusions*, `cws-arxiv.tex` lines 540–547) discusses
  qualitative outlook and open questions (such as type-$i$ observables for $i > 4$ on the
  $((10, 18, 3))$ code) and states no mathematical theorems.
- **Section 4 table notes**: two typographical discrepancies in Section 4 (`Table 2`, row $A_3$,
  line 435; and `Figure 1`, subtable $----$, line 472) are accompanied by formal counterexamples
  to the verbatim printed entries together with verified repairs in `TenQubitDecoding.lean`; see
  `## Formalization Notes` for details.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1206_1566/Defs.lean` | Sign/disjunction helpers (`zmodSign`, `zmodOr`), linear representation `pauliOp` of `pauliQubitGroup n` on `QubitSpace n`, graph stabilizer generators $s_i = X_i Z^{r_i}$, ordered stabilizer words $\mathcal{S}^V$, canonical normalized graph state $\lvert\psi_G\rangle$, and centralizer $N_S(X)$. |
| `Papers/arxiv_1206_1566/CodewordStabilized.lean` | Standard-form $((n, K))$ CWS codes (`StandardCWSCode`), classical error-reduction map $\mathrm{Cl}_S(Z^V X^U) = V + M U$, codeword states and codespace $\mathcal{C}$, real stabilizer algebra $\mathbb{R}[S]$, type-$i$ observables (`IsTypeObservable`), four-term operator $\mathcal{S}^{(V_1, V_2)}$ (`pairStabOp`), commutation-shift map $F$ (`pauliCommShift`), linear system $C V = p$ (`IsSlrSolution`), `StabilizesCode`, and `IsDecodingObservable`. |
| `Papers/arxiv_1206_1566/GraphStabilizer.lean` | Symplectic commutation in $\mathcal{G}_n$, elementary abelian $2$-group laws for $S = \{\mathcal{S}^V \mid V \in \mathbb{F}_2^n\}$, Hermiticity of $\mathcal{S}^V$, and commutation laws $E \mathcal{S}^O = (-1)^{\langle \mathrm{Cl}_S(E), O \rangle} \mathcal{S}^O E$. |
| `Papers/arxiv_1206_1566/GraphState.lean` | Graph-state stabilization $s_i \lvert\psi_G\rangle = \lvert\psi_G\rangle$, normalization $\lVert\psi_G\rVert = 1$, orthonormal graph-state basis $\{Z^c \lvert\psi_G\rangle\}_{c \in \mathbb{F}_2^n}$, joint $+1$ eigenspace uniqueness of $\lvert\psi_G\rangle$, Pauli action $E \lvert\psi_G\rangle = \xi Z^{\mathrm{Cl}_S(E)} \lvert\psi_G\rangle$, and classical characterization of `IsDetectableErrorSet`. |
| `Papers/arxiv_1206_1566/TypeFourObservable.lean` | Linear independence of $\{\mathcal{S}^V\}_{V \in \mathbb{F}_2^n}$, **Proposition 1** (`stabLinComb_sq_eq_one_iff`), type-1 characterization (`isTypeObservable_one_iff`), non-existence of type-2 and type-3 observables (`not_isTypeObservable_two`, `not_isTypeObservable_three`), and **Theorem 1** (`isTypeObservable_four_iff`, `isTypeObservable_four_iff_eqAtype4`). |
| `Papers/arxiv_1206_1566/DecodingObservables.lean` | Centralizer characterizations $N_S(W) \simeq \ker(C)$ and $N_S(\mathcal{E}') \simeq \ker(\mathrm{errorClassicalMatrix})$, **Lemma 1** (`pairStabOp_mul_pauliOp_of_not_commute`, `pairStabOp_mul_pauliOp_chain`), **Proposition 2** (`stabilizesCode_mul_pairStabOp_iff`, `not_stabilizesCode_neg_mul_pairStabOp`, `isTypeObservable_four_and_stabilizesCode_iff`), **Theorem 2** (`isDecodingObservable_mul_pairStabOp_iff`), and **Corollary 1** (`isDecodingObservable_of_mem_stabCentralizer`). |
| `Papers/arxiv_1206_1566/DecodingProcedure.lean` | **Procedure 1**: Step 1 centralizer basis (`IsCodeCentralizerBasis`, `equivCodeCentralizerOfBasis`), Step 2 Pauli syndromes and fibers (`pauliSyndrome`, `pauliSyndromeFiber`), Step 3 recursive type-4 decision trees (`DecodingTree`, finite termination `exists_decodingTree_of_step3b`), and `Procedure1Scheme.distinguishes_errors_on_codespace`. |
| `Papers/arxiv_1206_1566/TenQubitCode.lean` | Section 4 double-ring graph (`doubleRingGraph`), verification of $s_1, \dots, s_{10}$ (`doubleRingNeighborVec_table`), $((10, 20, 3))$ CWS code (`tenQubitCode`), 20-dimensional codespace (`finrank_codespace_tenQubitCode`), 31 single-qubit Pauli errors, and **Table 1** basis of $\ker(C)$ (`isCodeCentralizerBasis_table1Basis`, `natCard_stabCentralizer_tenQubitCode`). |
| `Papers/arxiv_1206_1566/TenQubitDecoding.lean` | Section 4 **Table 2** observables (`table2Observable`, `isTypeObservable_four_table2Observable`), **Figure 1** syndrome fiber decomposition, counterexamples and repairs for row $A_3$ and subtable $----$, distance-3 error correctability (`isDetectableErrorSet_singleQubitPairProductSet`), and complete 31-error decoding (`tenQubitProcedure1Scheme`, `tenQubitCode_decodes_singleQubitErrors`). |
| `Papers/arxiv_1206_1566.lean` | Top-level umbrella module re-exporting all nine modules above. |

## Source-to-Lean Correspondence

| Paper Reference (`cws-arxiv.tex`) | Lean Declaration(s) (`Papers.arxiv_1206_1566`) |
|:--- |:--- |
| Section 2, standard-form CWS code & $\mathrm{Cl}_S$ (lines 118–135) | `StandardCWSCode`, `classicalMap`, `codewordState`, `codespace`, `isDetectableErrorSet_iff_classical`, `isDecodingObservable_pauliOp_of_mem_stabCentralizer` |
| Section 2, real stabilizer span & type-$i$ observables (lines 136–144) | `stabLinComb`, `realStabSpan`, `IsTypeObservable`, `isTypeObservable_unique_type` |
| Section 3, **Proposition 1**, Eq. (1) (`\label{eqgeral}`, lines 155–169) | `stabLinComb_sq_eq_one_iff` |
| Section 3, type-1, type-2, and type-3 analysis (lines 171–201) | `isTypeObservable_one_iff`, `not_isTypeObservable_two`, `not_isTypeObservable_three` |
| Section 3, **Theorem 1** & Eq. (2) (`\label{teor:type4}`, lines 203–223) | `isTypeObservable_four_iff`, `isTypeObservable_four_iff_eqAtype4`, `pairStabOp` |
| Section 3, Eq. (4) & **Lemma 1** (`\label{commut}`, lines 227–243) | `pauliCommShift`, `commute_pauliOp_stabElem_pauliCommShift`, `pairStabOp_mul_pauliOp_of_not_commute`, `pairStabOp_mul_pauliOp_chain` |
| Section 3, **Proposition 2** & Eqs. (5)–(6) (`\label{auxPrincipal}`, lines 249–299) | `codewordMatrix`, `parityTarget`, `IsSlrSolution`, `stabilizesCode_mul_pairStabOp_iff`, `not_stabilizesCode_neg_mul_pairStabOp`, `isTypeObservable_four_and_stabilizesCode_iff` |
| Section 3, **Theorem 2** (`\label{Principal}`, lines 306–355) | `decodingSign`, `stabElem_mul_pairStabOp_mul_pauliOp`, `isDecodingObservable_mul_pairStabOp_iff`, `stabElem_mul_pairStabOp_pauliOp_codewordState` |
| Section 3, **Corollary 1** (`\label{corollary1}`, lines 359–366) | `isDecodingObservable_of_mem_stabCentralizer`, `stabElem_mul_pairStabOp_eigenvalue_of_mem_stabCentralizer` |
| Section 3, **Procedure 1** (`\label{procedure1}`, lines 370–391) | `IsCodeCentralizerBasis`, `stabCentralizer_eq_closure_of_isCodeCentralizerBasis`, `equivStabCentralizerKer`, `pauliSyndromeFiber`, `DecodingTree`, `exists_decodingTree_of_step3b`, `Procedure1Scheme`, `Procedure1Scheme.distinguishes_errors_on_codespace` |
| Section 4, $((10, 20, 3))$ example, **Table 1**, **Table 2**, **Figure 1** (lines 394–537) | `doubleRingGraph`, `tenQubitCode`, `finrank_codespace_tenQubitCode`, `isDetectableErrorSet_singleQubitPairProductSet`, `table1Basis`, `isCodeCentralizerBasis_table1Basis`, `table2Observable`, `isTypeObservable_four_table2Observable`, `tenQubitProcedure1Scheme`, `tenQubitCode_decodes_singleQubitErrors` |

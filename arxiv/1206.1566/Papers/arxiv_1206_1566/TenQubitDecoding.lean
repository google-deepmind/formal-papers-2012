module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas F. G. Santiago, Renato Portugal,
   Nolmar Melo, "Non-Pauli Observables for CWS Codes", arXiv:1206.1566 (v1),
   https://arxiv.org/abs/1206.1566v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1206_1566.TenQubitCode

/-!
# Section 4 Example (Part 2): Table 2, Figure 1, Errata Counterexamples, and Decoding

This module formalizes the second half of the Section 4 worked example (lines 424–537) of Douglas
F. G. Santiago, Renato Portugal, and Nolmar Melo, *"Non-Pauli Observables for CWS Codes"*
(`arXiv:1206.1566v1`):

1. **Table 2 (`table2Observable`, Erratum 1 disproof & repair)**:
   verification of the seven type-4 observables $A_1, \dots, A_7 = \mathcal{S}^V
   \mathcal{S}^{(V_1, V_2)}$, together with a formal disproof of the printed $V_2 = 0000010010$
   entry for $A_3$ on both $\{X_3, Y_7\}$ and $\{Y_9, Y_3\}$ and verification of the single-bit
   transposition repair $V_2 = 0000011000$.
2. **Figure 1 (`tenQubitProcedure1Scheme`, Erratum 2 disproof & repair)**:
   complete decomposition of all 16 Step-2 Pauli syndrome fibers, disproof of the swapped $+ -$
   sign row printed for subtable $----$ ($\{X_7, Y_5\}$ under $A_1$) and proof of the true $- +$
   eigenvalues, algebraic proof of quantum Hamming coset disjointness and distance-$3$
   Knill–Laflamme single-error correctability, and end-to-end instantiation of `Procedure1Scheme`.

## Main declarations

- `Papers.arxiv_1206_1566.printedTable2A3Op`,
  `Papers.arxiv_1206_1566.not_isDecodingObservable_printedTable2A3Op_x3_y7`,
  `Papers.arxiv_1206_1566.not_isDecodingObservable_printedTable2A3Op_y9_y3`: Erratum 1 disproofs
  of printed row $A_3$ in Table 2.
- `Papers.arxiv_1206_1566.table2Observable`, `Papers.arxiv_1206_1566.isSlrSolution_table2`,
  `Papers.arxiv_1206_1566.isTypeObservable_four_table2Observable`,
  `Papers.arxiv_1206_1566.repairedTable2A3_decodes_x3_y7_and_y9_y3`: repaired Table 2 type-4
  decoding observables.
- `Papers.arxiv_1206_1566.pauliSyndromeFiber_zero_tenQubitCode`,
  `Papers.arxiv_1206_1566.pauliSyndromeFiber_nonzero_tenQubitCode`,
  `Papers.arxiv_1206_1566.pauliSyndromeFiber_mmmm`,
  `Papers.arxiv_1206_1566.table2A1_eigenvalues_on_mmmm`,
  `Papers.arxiv_1206_1566.table2A1_disproves_printed_mmmm_signs`: Figure 1 syndrome fibers and
  Erratum 2 disproof & repair.
- `Papers.arxiv_1206_1566.doubleRingCoset_injective`,
  `Papers.arxiv_1206_1566.isDetectableErrorSet_singleQubitPairProductSet`,
  `Papers.arxiv_1206_1566.tenQubitProcedure1Scheme`,
  `Papers.arxiv_1206_1566.tenQubitCode_decodes_singleQubitErrors`: distance-$3$ correctability
  and end-to-end Procedure 1 decoding of all 31 single-qubit Pauli errors.

## Source correspondence

- `cws-arxiv.tex` (`arXiv:1206.1566v1`):
  - Section 4, Table 2 (`\label{table20}`, lines 424–441): `printedTable2A3Op`, `table2V`,
    `table2V1`, `table2V2`, `table2Observable`.
  - Section 4, Figure 1 (`\label{table30}`, lines 444–537):
    `pauliSyndromeFiber_zero_tenQubitCode`, `pauliSyndromeFiber_nonzero_tenQubitCode`,
    `tenQubitProcedure1Scheme`, `tenQubitCode_decodes_singleQubitErrors`.

## Formalization Notes

Two typographical discrepancies in Section 4 tables of `arXiv:1206.1566v1` are formally disproved
and repaired (see `README.md#formalization-notes`):
1. Table 2 (`\label{table20}`, line 435), row $A_3$: printed $V_2 = 0000010010$ fails Theorem 2 on
   both $\{X_3, Y_7\}$ and $\{Y_9, Y_3\}$; repaired $V_2 = 0000011000$ satisfies Corollary 1.
2. Figure 1 (`\label{table30}`, line 472), subtable $----$ ($\{X_7, Y_5\}$ under $A_1$): printed
   signs $+ -$ are swapped; $A_1$ acts with eigenvalue $-1$ on $X_7 |\varphi\rangle$ and $+1$ on
   $Y_5 |\varphi\rangle$.
-/

public section

namespace Papers.arxiv_1206_1566

open Matrix Finset QuantumInformation
open scoped InnerProductSpace

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

private lemma zmod2_vec_add_self {m : ℕ} (v : Fin m → ZMod 2) : v + v = 0 := by
  ext i
  exact zmod2_add_self (v i)

/-! ### 1. Table 2: Erratum 1 Disproof (`A_3`) and Repaired Type-4 Family -/

/-- Vector $V = 0000010001$ of row $A_3$ in Table 2 (`\label{table20}`, line 435). -/
def table2A3V : Fin 10 → ZMod 2 := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 1]

/-- Vector $V_1 = 0000000011$ of row $A_3$ in Table 2 (`\label{table20}`, line 435). -/
def table2A3V1 : Fin 10 → ZMod 2 := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1]

/-- Verbatim printed vector $V_2 = 0000010010$ in row $A_3$ of Table 2 (`\label{table20}`,
line 435). -/
def printedTable2A3V2 : Fin 10 → ZMod 2 := ![0, 0, 0, 0, 0, 1, 0, 0, 1, 0]

/-- Verbatim printed operator $A_3^{\mathrm{printed}} = \mathcal{S}^V \mathcal{S}^{(V_1, V_2)}$
from row $A_3$ of Table 2 (`\label{table20}`, line 435). -/
noncomputable def printedTable2A3Op : QubitSpace 10 →ₗ[ℂ] QubitSpace 10 :=
  stabElem doubleRingGraph table2A3V * pairStabOp doubleRingGraph table2A3V1 printedTable2A3V2

/-- `printedTable2A3V2` fails Corollary 1 on $\{X_3, Y_7\}$ (`siteXPauli 2`, `siteYPauli 6`)
because $\mathcal{S}^{V_2}$ anticommutes with $Y_7$. -/
theorem printedTable2A3V2_not_mem_stabCentralizer_x3_y7 :
    stabElemPauli doubleRingGraph printedTable2A3V2 ∉
      stabCentralizer doubleRingGraph {siteXPauli 2, siteYPauli 6} := by
  intro hmem
  have hcomm := ((mem_stabCentralizer_iff doubleRingGraph _ _).mp hmem).2 (siteYPauli 6) (by simp)
  have hdot := (commute_stabElemPauli_iff doubleRingGraph printedTable2A3V2 (siteYPauli 6)).mp hcomm
  rw [classicalMap_siteYPauli, graphNeighborVec_doubleRingGraph] at hdot
  revert hdot
  decide

/-- **Erratum 1 Counterexample (Part 1)**: The verbatim printed operator `printedTable2A3Op` from
Table 2 (`\label{table20}`, line 435) is **not** a decoding observable for `tenQubitCode` on the
syndrome-`-++-` error fiber $\{X_3, Y_7\}$ (`{siteXPauli 2, siteYPauli 6}`). -/
theorem not_isDecodingObservable_printedTable2A3Op_x3_y7 :
    ¬ IsDecodingObservable tenQubitCode {siteXPauli 2, siteYPauli 6} printedTable2A3Op := by
  rw [printedTable2A3Op, ← tenQubitCode_graph, isDecodingObservable_mul_pairStabOp_iff,
    tenQubitCode_graph]
  intro hall
  obtain ⟨V', hslr, hV⟩ := hall (siteYPauli 6) (by simp)
  have hc₁ : Commute (pauliOp (siteYPauli 6)) (stabElem doubleRingGraph table2A3V1) := by
    rw [commute_pauliOp_stabElem_iff, classicalMap_siteYPauli, graphNeighborVec_doubleRingGraph]
    decide
  have hnc₂ : ¬ Commute (pauliOp (siteYPauli 6)) (stabElem doubleRingGraph printedTable2A3V2) := by
    rw [commute_pauliOp_stabElem_iff, classicalMap_siteYPauli, graphNeighborVec_doubleRingGraph]
    decide
  have hshift : pauliCommShift doubleRingGraph table2A3V1 printedTable2A3V2 (siteYPauli 6) =
      table2A3V1 := by
    rw [pauliCommShift_of_commute_left _ _ _ hc₁ hnc₂]
  have hV' : V' = table2A3V + table2A3V1 := by
    calc V' = V' + (table2A3V1 + table2A3V1) := by rw [zmod2_vec_add_self, add_zero]
      _ = (V' + pauliCommShift doubleRingGraph table2A3V1 printedTable2A3V2 (siteYPauli 6)) +
            table2A3V1 := by rw [hshift, add_assoc]
      _ = table2A3V + table2A3V1 := by rw [← hV]
  have hj4 := (isSlrSolution_iff _ _ _ _).mp hslr 4
  rw [hV', tenQubitCode_codeword, zmodOr_def] at hj4
  revert hj4
  decide

/-- **Erratum 1 Counterexample (Part 2)**: `printedTable2A3Op` is also **not** a decoding observable
for `tenQubitCode` on the syndrome-`--+-` error fiber $\{Y_9, Y_3\}$
(`{siteYPauli 8, siteYPauli 2}`). -/
theorem not_isDecodingObservable_printedTable2A3Op_y9_y3 :
    ¬ IsDecodingObservable tenQubitCode {siteYPauli 8, siteYPauli 2} printedTable2A3Op := by
  rw [printedTable2A3Op, ← tenQubitCode_graph, isDecodingObservable_mul_pairStabOp_iff,
    tenQubitCode_graph]
  intro hall
  obtain ⟨V', hslr, hV⟩ := hall (siteYPauli 8) (by simp)
  have hc₁ : Commute (pauliOp (siteYPauli 8)) (stabElem doubleRingGraph table2A3V1) := by
    rw [commute_pauliOp_stabElem_iff, classicalMap_siteYPauli, graphNeighborVec_doubleRingGraph]
    decide
  have hnc₂ : ¬ Commute (pauliOp (siteYPauli 8)) (stabElem doubleRingGraph printedTable2A3V2) := by
    rw [commute_pauliOp_stabElem_iff, classicalMap_siteYPauli, graphNeighborVec_doubleRingGraph]
    decide
  have hshift : pauliCommShift doubleRingGraph table2A3V1 printedTable2A3V2 (siteYPauli 8) =
      table2A3V1 := by
    rw [pauliCommShift_of_commute_left _ _ _ hc₁ hnc₂]
  have hV' : V' = table2A3V + table2A3V1 := by
    calc V' = V' + (table2A3V1 + table2A3V1) := by rw [zmod2_vec_add_self, add_zero]
      _ = (V' + pauliCommShift doubleRingGraph table2A3V1 printedTable2A3V2 (siteYPauli 8)) +
            table2A3V1 := by rw [hshift, add_assoc]
      _ = table2A3V + table2A3V1 := by rw [← hV]
  have hj4 := (isSlrSolution_iff _ _ _ _).mp hslr 4
  rw [hV', tenQubitCode_codeword, zmodOr_def] at hj4
  revert hj4
  decide

/-- Vector $V \in \mathbb{F}_2^{10}$ for the seven type-4 observables $A_1, \dots, A_7$ in Table 2
(`\label{table20}`, lines 433–439; 0-indexed `0..6` = `A_1..A_7`). -/
def table2V (k : Fin 7) : Fin 10 → ZMod 2 :=
  match k.val with
  | 0 => ![0, 0, 0, 0, 1, 1, 1, 0, 0, 1]
  | 1 => ![0, 0, 0, 0, 1, 1, 1, 0, 0, 1]
  | 2 => ![0, 0, 0, 0, 0, 1, 0, 0, 0, 1]
  | 3 => ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0]
  | 4 => ![0, 0, 0, 0, 1, 1, 1, 0, 0, 1]
  | 5 => ![0, 0, 0, 0, 1, 1, 1, 0, 0, 1]
  | 6 => ![0, 0, 0, 0, 1, 1, 1, 0, 0, 1]
  | _ => 0

/-- Vector $V_1 \in \mathbb{F}_2^{10}$ for $A_1, \dots, A_7$ in Table 2. -/
def table2V1 (k : Fin 7) : Fin 10 → ZMod 2 :=
  match k.val with
  | 0 => ![0, 0, 0, 0, 1, 0, 0, 0, 0, 1]
  | 1 => ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0]
  | 2 => ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1]
  | 3 => ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0]
  | 4 => ![0, 0, 0, 0, 0, 1, 1, 0, 1, 1]
  | 5 => ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0]
  | 6 => ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0]
  | _ => 0

/-- Repaired vector $V_2 \in \mathbb{F}_2^{10}$ for $A_1, \dots, A_7$ in Table 2, incorporating
$V_2 = 0000011000$ at index `2` ($A_3$). -/
def table2V2 (k : Fin 7) : Fin 10 → ZMod 2 :=
  match k.val with
  | 0 => ![0, 0, 0, 1, 0, 0, 0, 0, 1, 1]
  | 1 => ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
  | 2 => ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0]
  | 3 => ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0]
  | 4 => ![0, 0, 0, 0, 1, 0, 1, 0, 1, 1]
  | 5 => ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
  | 6 => ![0, 0, 1, 0, 0, 0, 0, 0, 1, 0]
  | _ => 0

/-- The seven type-4 CWS decoding observables $A_1, \dots, A_7 = \mathcal{S}^V
\mathcal{S}^{(V_1, V_2)}$ for `tenQubitCode` (`\label{table20}`, lines 426–441, with repaired
$A_3$). -/
noncomputable def table2Observable (k : Fin 7) : QubitSpace 10 →ₗ[ℂ] QubitSpace 10 :=
  stabElem doubleRingGraph (table2V k) *
    pairStabOp doubleRingGraph (table2V1 k) (table2V2 k)

private lemma table2V1_ne_zero (k : Fin 7) : table2V1 k ≠ 0 := by
  revert k; decide

private lemma table2V2_ne_zero (k : Fin 7) : table2V2 k ≠ 0 := by
  revert k; decide

private lemma table2V1_ne_table2V2 (k : Fin 7) : table2V1 k ≠ table2V2 k := by
  revert k; decide

/-- Every Table-2 triple $(V, V_1, V_2)$ satisfies the linear system $C V = p$. -/
theorem isSlrSolution_table2 (k : Fin 7) :
    IsSlrSolution tenQubitCode (table2V1 k) (table2V2 k) (table2V k) := by
  rw [isSlrSolution_iff, tenQubitCode_codeword]
  intro j
  rw [zmodOr_def]
  revert k j
  decide

/-- Every operator $A_1, \dots, A_7$ in `table2Observable` is a genuine type-4 observable on
`doubleRingGraph` stabilizing `tenQubitCode`. -/
theorem isTypeObservable_four_table2Observable (k : Fin 7) :
    IsTypeObservable doubleRingGraph 4 (table2Observable k) ∧
      StabilizesCode tenQubitCode (table2Observable k) :=
  ⟨isTypeObservable_four_mul_pairStabOp doubleRingGraph (table2V k)
      (table2V1_ne_zero k) (table2V2_ne_zero k) (table2V1_ne_table2V2 k),
    (stabilizesCode_mul_pairStabOp_iff tenQubitCode (table2V1 k) (table2V2 k) (table2V k)).mpr
      (isSlrSolution_table2 k)⟩

/-! ### 2. Figure 1, Erratum 2 (`----`), Coset Disjointness, and Decoding -/

private def computableSyndrome (idx : Fin 31) : Fin 4 → ZMod 2 :=
  fun k ↦ doubleRingClassicalError idx ⬝ᵥ table1Basis k

private lemma pauliSyndrome_singleQubitError (idx : Fin 31) :
    pauliSyndrome doubleRingGraph table1Basis (singleQubitError idx) = computableSyndrome idx := by
  ext k
  rw [pauliSyndrome_def, classicalMap_singleQubitError]
  rfl

/-- Binary 4-bit encoding `0..15` (`Fin 16`) of a Step-2 Pauli syndrome vector
$s \in \mathbb{F}_2^4$. -/
def syndromeCode (s : Fin 4 → ZMod 2) : Fin 16 :=
  ⟨8 * (s 0).val + 4 * (s 1).val + 2 * (s 2).val + (s 3).val, by
    have h0 := (s 0).val_lt
    have h1 := (s 1).val_lt
    have h2 := (s 2).val_lt
    have h3 := (s 3).val_lt
    omega⟩

private def decodeSyndrome (c : Fin 16) : Fin 4 → ZMod 2
  | 0 => if (c.val / 8) % 2 = 1 then 1 else 0
  | 1 => if (c.val / 4) % 2 = 1 then 1 else 0
  | 2 => if (c.val / 2) % 2 = 1 then 1 else 0
  | 3 => if c.val % 2 = 1 then 1 else 0

private lemma decodeSyndrome_syndromeCode :
    ∀ s : Fin 4 → ZMod 2, decodeSyndrome (syndromeCode s) = s := by
  decide

private lemma syndromeCode_eq_zero_iff (s : Fin 4 → ZMod 2) :
    syndromeCode s = 0 ↔ s = 0 := by
  constructor
  · intro h
    rw [← decodeSyndrome_syndromeCode s, h]
    ext k; revert k; decide
  · rintro rfl
    decide

/-- Assignment of Table-2 observables `0..6` ($A_1, \dots, A_7$) to the 15 nonzero Pauli syndromes
in Figure 1 (`\label{table30}`, lines 454–535). -/
def fig1ObsIdx : Fin 16 → Fin 7 :=
  ![0, 0, 0, 0, 1, 3, 6, 6, 4, 2, 5, 4, 3, 2, 1, 0]

/-- Single-qubit error index (`Fin 31`) in each nonzero syndrome fiber with $+1$ eigenvalue under
the assigned Table-2 observable. -/
def fig1PosErrIdx : Fin 16 → Fin 31 :=
  ![0, 21, 22, 28, 23, 5, 1, 11, 24, 3, 29, 6, 30, 13, 10, 15]

/-- Single-qubit error index (`Fin 31`) in each nonzero syndrome fiber with $-1$ eigenvalue under
the assigned Table-2 observable. -/
def fig1NegErrIdx : Fin 16 → Fin 31 :=
  ![0, 12, 20, 2, 4, 16, 27, 9, 8, 17, 25, 18, 14, 19, 26, 7]

private lemma fig1_syndrome_pos :
    ∀ c : Fin 16, c ≠ 0 → computableSyndrome (fig1PosErrIdx c) = decodeSyndrome c := by
  decide

private lemma fig1_syndrome_neg :
    ∀ c : Fin 16, c ≠ 0 → computableSyndrome (fig1NegErrIdx c) = decodeSyndrome c := by
  decide

private lemma fig1_fiber_cover :
    ∀ idx : Fin 31,
      (idx = 0 ∧ computableSyndrome idx = 0) ∨
        (computableSyndrome idx ≠ 0 ∧
          (idx = fig1PosErrIdx (syndromeCode (computableSyndrome idx)) ∨
            idx = fig1NegErrIdx (syndromeCode (computableSyndrome idx)))) := by
  decide

private lemma fig1_obs_checks :
    ∀ c : Fin 16, c ≠ 0 →
      doubleRingClassicalError (fig1PosErrIdx c) ⬝ᵥ table2V1 (fig1ObsIdx c) = 0 ∧
      doubleRingClassicalError (fig1NegErrIdx c) ⬝ᵥ table2V1 (fig1ObsIdx c) = 0 ∧
      doubleRingClassicalError (fig1PosErrIdx c) ⬝ᵥ table2V2 (fig1ObsIdx c) = 0 ∧
      doubleRingClassicalError (fig1NegErrIdx c) ⬝ᵥ table2V2 (fig1ObsIdx c) = 0 ∧
      doubleRingClassicalError (fig1PosErrIdx c) ⬝ᵥ table2V (fig1ObsIdx c) = 0 ∧
      doubleRingClassicalError (fig1NegErrIdx c) ⬝ᵥ table2V (fig1ObsIdx c) = 1 := by
  decide

private lemma not_coset_eq_pos_neg {c : Fin 16} (hc : c ≠ 0) (i j : Fin 20) :
    doubleRingClassicalError (fig1PosErrIdx c) + tenQubitCodeword i ≠
      doubleRingClassicalError (fig1NegErrIdx c) + tenQubitCodeword j := by
  intro heq
  obtain ⟨hp₁, hn₁, hp₂, hn₂, hpV, hnV⟩ := fig1_obs_checks c hc
  have hd₁ :
      tenQubitCodeword i ⬝ᵥ table2V1 (fig1ObsIdx c) =
        tenQubitCodeword j ⬝ᵥ table2V1 (fig1ObsIdx c) := by
    have h := congr_arg (fun v ↦ v ⬝ᵥ table2V1 (fig1ObsIdx c)) heq
    rwa [add_dotProduct, add_dotProduct, hp₁, hn₁, zero_add, zero_add] at h
  have hd₂ :
      tenQubitCodeword i ⬝ᵥ table2V2 (fig1ObsIdx c) =
        tenQubitCodeword j ⬝ᵥ table2V2 (fig1ObsIdx c) := by
    have h := congr_arg (fun v ↦ v ⬝ᵥ table2V2 (fig1ObsIdx c)) heq
    rwa [add_dotProduct, add_dotProduct, hp₂, hn₂, zero_add, zero_add] at h
  have hslr_i := (isSlrSolution_iff _ _ _ _).mp (isSlrSolution_table2 (fig1ObsIdx c)) i
  have hslr_j := (isSlrSolution_iff _ _ _ _).mp (isSlrSolution_table2 (fig1ObsIdx c)) j
  rw [tenQubitCode_codeword] at hslr_i hslr_j
  have hdV :
      tenQubitCodeword i ⬝ᵥ table2V (fig1ObsIdx c) =
        tenQubitCodeword j ⬝ᵥ table2V (fig1ObsIdx c) := by
    rw [hslr_i, hslr_j, hd₁, hd₂]
  have h := congr_arg (fun v ↦ v ⬝ᵥ table2V (fig1ObsIdx c)) heq
  rw [add_dotProduct, add_dotProduct, hpV, hnV, zero_add, hdV] at h
  have h01 : (0 : ZMod 2) = 1 := by
    calc (0 : ZMod 2)
        = tenQubitCodeword j ⬝ᵥ table2V (fig1ObsIdx c) +
            tenQubitCodeword j ⬝ᵥ table2V (fig1ObsIdx c) :=
          (zmod2_add_self _).symm
      _ = (1 + tenQubitCodeword j ⬝ᵥ table2V (fig1ObsIdx c)) +
            tenQubitCodeword j ⬝ᵥ table2V (fig1ObsIdx c) := by
          conv_lhs => arg 1; rw [h]
      _ = 1 + (tenQubitCodeword j ⬝ᵥ table2V (fig1ObsIdx c) +
            tenQubitCodeword j ⬝ᵥ table2V (fig1ObsIdx c)) :=
          add_assoc _ _ _
      _ = 1 := by rw [zmod2_add_self, add_zero]
  revert h01
  decide

/-- Non-degenerate quantum Hamming / coset disjointness property of the $((10, 20, 3))$ code: all
$31 \times 20 = 620$ classical coset vectors $\mathrm{Cl}_S(E_a) + C_i \in \mathbb{F}_2^{10}$ are
pairwise distinct, proved algebraically from the Table-1 and Table-2 observables. -/
theorem doubleRingCoset_injective :
    Function.Injective
      (fun p : Fin 31 × Fin 20 ↦ doubleRingClassicalError p.1 + tenQubitCodeword p.2) := by
  intro ⟨a, i⟩ ⟨b, j⟩ h
  dsimp only at h
  have hsyn : computableSyndrome a = computableSyndrome b := by
    ext k
    have hk := congr_arg (fun v ↦ v ⬝ᵥ table1Basis k) h
    have hci : tenQubitCodeword i ⬝ᵥ table1Basis k = 0 := by
      have hm := congr_fun (codewordMatrix_mulVec_table1Basis k) i
      rwa [codewordMatrix_mulVec_apply, tenQubitCode_codeword, Pi.zero_apply] at hm
    have hcj : tenQubitCodeword j ⬝ᵥ table1Basis k = 0 := by
      have hm := congr_fun (codewordMatrix_mulVec_table1Basis k) j
      rwa [codewordMatrix_mulVec_apply, tenQubitCode_codeword, Pi.zero_apply] at hm
    rw [add_dotProduct, add_dotProduct, hci, hcj, add_zero, add_zero] at hk
    exact hk
  have hab : a = b := by
    rcases fig1_fiber_cover a with ⟨ha0, hsa0⟩ | ⟨hsa_ne, ha_mem⟩
    · rcases fig1_fiber_cover b with ⟨hb0, _⟩ | ⟨hsb_ne, _⟩
      · exact ha0.trans hb0.symm
      · exact False.elim (hsb_ne (hsyn.symm.trans hsa0))
    · rcases fig1_fiber_cover b with ⟨_, hsb0⟩ | ⟨_, hb_mem⟩
      · exact False.elim (hsa_ne (hsyn.trans hsb0))
      · rw [← hsyn] at hb_mem
        have hc0 : syndromeCode (computableSyndrome a) ≠ 0 :=
          mt (syndromeCode_eq_zero_iff _).mp hsa_ne
        rcases ha_mem with ha | ha <;> rcases hb_mem with hb | hb
        · exact ha.trans hb.symm
        · rw [ha, hb] at h
          exact False.elim (not_coset_eq_pos_neg hc0 i j h)
        · rw [ha, hb] at h
          exact False.elim (not_coset_eq_pos_neg hc0 j i h.symm)
        · exact ha.trans hb.symm
  subst hab
  have hcw : tenQubitCodeword i = tenQubitCodeword j := by
    calc tenQubitCodeword i
        = (doubleRingClassicalError a + doubleRingClassicalError a) + tenQubitCodeword i := by
          rw [zmod2_vec_add_self, zero_add]
      _ = doubleRingClassicalError a + (doubleRingClassicalError a + tenQubitCodeword i) :=
          add_assoc _ _ _
      _ = doubleRingClassicalError a + (doubleRingClassicalError a + tenQubitCodeword j) := by
          rw [h]
      _ = (doubleRingClassicalError a + doubleRingClassicalError a) + tenQubitCodeword j :=
          (add_assoc _ _ _).symm
      _ = tenQubitCodeword j := by rw [zmod2_vec_add_self, zero_add]
  exact Prod.ext rfl (tenQubitCodeword_injective hcw)

/-- All 31 single-qubit classical syndromes $\mathrm{Cl}_S(E_a)$ are pairwise distinct. -/
theorem doubleRingClassicalError_injective : Function.Injective doubleRingClassicalError := by
  intro a b h
  have heq : doubleRingClassicalError a + tenQubitCodeword 0 =
      doubleRingClassicalError b + tenQubitCodeword 0 := by rw [h]
  exact (Prod.mk.inj (doubleRingCoset_injective heq)).1

/-- All 31 single-qubit Pauli operators in `singleQubitError` are pairwise distinct. -/
theorem singleQubitError_injective : Function.Injective singleQubitError := by
  intro a b h
  apply doubleRingClassicalError_injective
  rw [← classicalMap_singleQubitError, ← classicalMap_singleQubitError, h]

/-- `singleQubitErrorSet` has cardinality 31. -/
theorem natCard_singleQubitErrorSet : Nat.card singleQubitErrorSet = 31 := by
  rw [singleQubitErrorSet_def, Nat.card_range_of_injective singleQubitError_injective, Nat.card_fin]

/-- Set $\{E_1^{-1} E_2 \mid E_1, E_2 \in \mathcal{E}_1\}$ of weight-$\le 2$ products of
single-qubit Pauli errors, governing single-error correctability (distance $d = 3$). -/
noncomputable def singleQubitPairProductSet : Set (pauliQubitGroup 10) :=
  {g | ∃ a b : Fin 31, g = (singleQubitError a)⁻¹ * singleQubitError b}

/-- Distance-$3$ error-detection/correction theorem for `tenQubitCode`: every product
$E_1^{-1} E_2$ of single-qubit Pauli errors satisfies the quantum Knill–Laflamme condition
`IsDetectableErrorSet`, confirming that the $((10, 20, 3))$ code corrects all single-qubit Pauli
errors. -/
theorem isDetectableErrorSet_singleQubitPairProductSet :
    IsDetectableErrorSet tenQubitCode singleQubitPairProductSet := by
  rw [isDetectableErrorSet_iff_classical tenQubitCode tenQubitCodeword_injective]
  rintro g ⟨a, b, rfl⟩
  by_cases hab : a = b
  · subst hab
    rw [inv_mul_cancel]
    refine ⟨fun i j hij hcol ↦ ?_, fun _ _ ↦ ?_⟩
    · rw [classicalMap_one, add_zero, tenQubitCode_codeword] at hcol
      exact hij (tenQubitCodeword_injective hcol)
    · rw [pauliOp_one]
      exact Commute.one_right _
  · have hcl : classicalMap doubleRingGraph ((singleQubitError a)⁻¹ * singleQubitError b) =
        doubleRingClassicalError a + doubleRingClassicalError b := by
      rw [classicalMap_mul, classicalMap_inv, classicalMap_singleQubitError,
        classicalMap_singleQubitError]
    refine ⟨fun i j _ hcol ↦ ?_, fun hzero ↦ False.elim ?_⟩
    · rw [tenQubitCode_codeword, tenQubitCode_graph, hcl] at hcol
      have hcoset : doubleRingClassicalError a + tenQubitCodeword i =
          doubleRingClassicalError b + tenQubitCodeword j := by
        calc doubleRingClassicalError a + tenQubitCodeword i
            = doubleRingClassicalError a +
                (tenQubitCodeword j +
                  (doubleRingClassicalError a + doubleRingClassicalError b)) := by rw [hcol]
          _ = (doubleRingClassicalError a + doubleRingClassicalError a) +
                (doubleRingClassicalError b + tenQubitCodeword j) := by abel
          _ = doubleRingClassicalError b + tenQubitCodeword j := by
                rw [zmod2_vec_add_self, zero_add]
      exact hab (Prod.mk.inj (doubleRingCoset_injective hcoset)).1
    · rw [tenQubitCode_graph, hcl] at hzero
      have hsame : doubleRingClassicalError a = doubleRingClassicalError b := by
        calc doubleRingClassicalError a
            = doubleRingClassicalError a +
                (doubleRingClassicalError b + doubleRingClassicalError b) := by
              rw [zmod2_vec_add_self, add_zero]
          _ = (doubleRingClassicalError a + doubleRingClassicalError b) +
                doubleRingClassicalError b := (add_assoc _ _ _).symm
          _ = doubleRingClassicalError b := by rw [hzero, zero_add]
      exact hab (doubleRingClassicalError_injective hsame)

/-- Trivial `++++` (`0000`) syndrome fiber (Section 4, line 444): only the identity error $I$ has
Pauli syndrome `++++`. -/
theorem pauliSyndromeFiber_zero_tenQubitCode :
    pauliSyndromeFiber doubleRingGraph table1Basis singleQubitErrorSet 0 = {1} := by
  ext e
  simp only [mem_pauliSyndromeFiber_iff, singleQubitErrorSet_def, Set.mem_range,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨idx, rfl⟩, hsyn⟩
    rw [pauliSyndrome_singleQubitError] at hsyn
    rcases fig1_fiber_cover idx with ⟨rfl, _⟩ | ⟨hne, _⟩
    · exact singleQubitError_zero
    · exact False.elim (hne hsyn)
  · rintro rfl
    exact ⟨⟨0, singleQubitError_zero⟩, pauliSyndrome_one _ _⟩

/-- Exact two-element decomposition of all 15 nonzero Pauli syndrome fibers in Figure 1
(`\label{table30}`, lines 454–535). -/
theorem pauliSyndromeFiber_nonzero_tenQubitCode {s : Fin 4 → ZMod 2} (hs : s ≠ 0) :
    pauliSyndromeFiber doubleRingGraph table1Basis singleQubitErrorSet s =
      {singleQubitError (fig1PosErrIdx (syndromeCode s)),
        singleQubitError (fig1NegErrIdx (syndromeCode s))} := by
  have hc0 : syndromeCode s ≠ 0 := mt (syndromeCode_eq_zero_iff s).mp hs
  ext e
  simp only [mem_pauliSyndromeFiber_iff, singleQubitErrorSet_def, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨idx, rfl⟩, hsyn⟩
    rw [pauliSyndrome_singleQubitError] at hsyn
    rcases fig1_fiber_cover idx with ⟨_, h0⟩ | ⟨_, hmem⟩
    · exact False.elim (hs (hsyn.symm.trans h0))
    · rw [hsyn] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨⟨_, rfl⟩, ?_⟩
      rw [pauliSyndrome_singleQubitError, fig1_syndrome_pos _ hc0, decodeSyndrome_syndromeCode]
    · refine ⟨⟨_, rfl⟩, ?_⟩
      rw [pauliSyndrome_singleQubitError, fig1_syndrome_neg _ hc0, decodeSyndrome_syndromeCode]

/-- Repaired $A_3$ (`table2Observable 2`) satisfies Corollary 1 on both Figure-1 fibers
`-++-` (`{X_3, Y_7}`) and `--+-` (`{Y_9, Y_3}`) with the exact Figure-1 eigenvalues
$(+1, -1)$ on $(X_3, Y_7)$ and $(-1, +1)$ on $(Y_9, Y_3)$. -/
theorem repairedTable2A3_decodes_x3_y7_and_y9_y3 :
    IsDecodingObservable tenQubitCode {siteXPauli 2, siteYPauli 6} (table2Observable 2) ∧
    IsDecodingObservable tenQubitCode {siteYPauli 8, siteYPauli 2} (table2Observable 2) ∧
    (∀ φ ∈ codespace tenQubitCode,
      table2Observable 2 (pauliOp (siteXPauli 2) φ) = pauliOp (siteXPauli 2) φ ∧
      table2Observable 2 (pauliOp (siteYPauli 6) φ) = -pauliOp (siteYPauli 6) φ ∧
      table2Observable 2 (pauliOp (siteYPauli 8) φ) = -pauliOp (siteYPauli 8) φ ∧
      table2Observable 2 (pauliOp (siteYPauli 2) φ) = pauliOp (siteYPauli 2) φ) := by
  have hc₁_a : stabElemPauli doubleRingGraph (table2V1 2) ∈
      stabCentralizer doubleRingGraph {siteXPauli 2, siteYPauli 6} := by
    simp only [mem_stabCentralizer_iff, stabElemPauli_mem_stabSubgroup, true_and]
    rintro e (rfl | rfl) <;>
      rw [commute_stabElemPauli_iff] <;>
      simp only [classicalMap_siteXPauli, classicalMap_siteYPauli,
        graphNeighborVec_doubleRingGraph] <;>
      decide
  have hc₂_a : stabElemPauli doubleRingGraph (table2V2 2) ∈
      stabCentralizer doubleRingGraph {siteXPauli 2, siteYPauli 6} := by
    simp only [mem_stabCentralizer_iff, stabElemPauli_mem_stabSubgroup, true_and]
    rintro e (rfl | rfl) <;>
      rw [commute_stabElemPauli_iff] <;>
      simp only [classicalMap_siteXPauli, classicalMap_siteYPauli,
        graphNeighborVec_doubleRingGraph] <;>
      decide
  have hc₁_b : stabElemPauli doubleRingGraph (table2V1 2) ∈
      stabCentralizer doubleRingGraph {siteYPauli 8, siteYPauli 2} := by
    simp only [mem_stabCentralizer_iff, stabElemPauli_mem_stabSubgroup, true_and]
    rintro e (rfl | rfl) <;>
      rw [commute_stabElemPauli_iff, classicalMap_siteYPauli, graphNeighborVec_doubleRingGraph] <;>
      decide
  have hc₂_b : stabElemPauli doubleRingGraph (table2V2 2) ∈
      stabCentralizer doubleRingGraph {siteYPauli 8, siteYPauli 2} := by
    simp only [mem_stabCentralizer_iff, stabElemPauli_mem_stabSubgroup, true_and]
    rintro e (rfl | rfl) <;>
      rw [commute_stabElemPauli_iff, classicalMap_siteYPauli, graphNeighborVec_doubleRingGraph] <;>
      decide
  have hslr := isSlrSolution_table2 2
  refine ⟨isDecodingObservable_of_mem_stabCentralizer tenQubitCode _ hc₁_a hc₂_a hslr,
    isDecodingObservable_of_mem_stabCentralizer tenQubitCode _ hc₁_b hc₂_b hslr,
    fun φ hφ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · have h := stabElem_mul_pairStabOp_pauliOp_of_mem_codespace tenQubitCode hc₁_a hc₂_a hslr
      (Set.mem_insert (siteXPauli 2) _) hφ
    have hd : classicalMap doubleRingGraph (siteXPauli 2) ⬝ᵥ table2V 2 = 0 := by
      rw [classicalMap_siteXPauli, graphNeighborVec_doubleRingGraph]; decide
    rw [tenQubitCode_graph, hd] at h
    simpa [table2Observable] using h
  · have h := stabElem_mul_pairStabOp_pauliOp_of_mem_codespace tenQubitCode hc₁_a hc₂_a hslr
      (Set.mem_insert_of_mem _ (Set.mem_singleton (siteYPauli 6))) hφ
    have hd : classicalMap doubleRingGraph (siteYPauli 6) ⬝ᵥ table2V 2 = 1 := by
      rw [classicalMap_siteYPauli, graphNeighborVec_doubleRingGraph]; decide
    rw [tenQubitCode_graph, hd] at h
    simpa [table2Observable] using h
  · have h := stabElem_mul_pairStabOp_pauliOp_of_mem_codespace tenQubitCode hc₁_b hc₂_b hslr
      (Set.mem_insert (siteYPauli 8) _) hφ
    have hd : classicalMap doubleRingGraph (siteYPauli 8) ⬝ᵥ table2V 2 = 1 := by
      rw [classicalMap_siteYPauli, graphNeighborVec_doubleRingGraph]; decide
    rw [tenQubitCode_graph, hd] at h
    simpa [table2Observable] using h
  · have h := stabElem_mul_pairStabOp_pauliOp_of_mem_codespace tenQubitCode hc₁_b hc₂_b hslr
      (Set.mem_insert_of_mem _ (Set.mem_singleton (siteYPauli 2))) hφ
    have hd : classicalMap doubleRingGraph (siteYPauli 2) ⬝ᵥ table2V 2 = 0 := by
      rw [classicalMap_siteYPauli, graphNeighborVec_doubleRingGraph]; decide
    rw [tenQubitCode_graph, hd] at h
    simpa [table2Observable] using h

/-- Syndrome fiber `----` (`![1, 1, 1, 1]`, Figure 1 line 470) equals $\{X_7, Y_5\}$
(`{siteXPauli 6, siteYPauli 4}`). -/
theorem pauliSyndromeFiber_mmmm :
    pauliSyndromeFiber doubleRingGraph table1Basis singleQubitErrorSet ![1, 1, 1, 1] =
      {siteXPauli 6, siteYPauli 4} := by
  have hs : (![1, 1, 1, 1] : Fin 4 → ZMod 2) ≠ 0 := by decide
  rw [pauliSyndromeFiber_nonzero_tenQubitCode hs]
  have hcode : syndromeCode ![1, 1, 1, 1] = 15 := by decide
  rw [hcode]
  have hp : singleQubitError (fig1PosErrIdx 15) = siteYPauli 4 := by
    simpa [fig1PosErrIdx] using singleQubitError_siteY 4
  have hn : singleQubitError (fig1NegErrIdx 15) = siteXPauli 6 := by
    simpa [fig1NegErrIdx] using singleQubitError_siteX 6
  rw [hp, hn, Set.pair_comm]

/-- **Erratum 2 Repair (Figure 1, subtable `----`, line 472)**: On the syndrome-`----` fiber
$\{X_7, Y_5\}$ (`siteXPauli 6`, `siteYPauli 4`), observable $A_1$ (`table2Observable 0`) acts with
eigenvalue $-1$ on $X_7 |\varphi\rangle$ and $+1$ on $Y_5 |\varphi\rangle$ for every
$|\varphi\rangle \in \mathcal{C}$ (opposite to the printed $+ -$ signs). -/
theorem table2A1_eigenvalues_on_mmmm {φ : QubitSpace 10} (hφ : φ ∈ codespace tenQubitCode) :
    table2Observable 0 (pauliOp (siteXPauli 6) φ) = -pauliOp (siteXPauli 6) φ ∧
      table2Observable 0 (pauliOp (siteYPauli 4) φ) = pauliOp (siteYPauli 4) φ := by
  have hc₁ : stabElemPauli doubleRingGraph (table2V1 0) ∈
      stabCentralizer doubleRingGraph {siteXPauli 6, siteYPauli 4} := by
    simp only [mem_stabCentralizer_iff, stabElemPauli_mem_stabSubgroup, true_and]
    rintro e (rfl | rfl) <;>
      rw [commute_stabElemPauli_iff] <;>
      simp only [classicalMap_siteXPauli, classicalMap_siteYPauli,
        graphNeighborVec_doubleRingGraph] <;>
      decide
  have hc₂ : stabElemPauli doubleRingGraph (table2V2 0) ∈
      stabCentralizer doubleRingGraph {siteXPauli 6, siteYPauli 4} := by
    simp only [mem_stabCentralizer_iff, stabElemPauli_mem_stabSubgroup, true_and]
    rintro e (rfl | rfl) <;>
      rw [commute_stabElemPauli_iff] <;>
      simp only [classicalMap_siteXPauli, classicalMap_siteYPauli,
        graphNeighborVec_doubleRingGraph] <;>
      decide
  have hslr := isSlrSolution_table2 0
  constructor
  · have h := stabElem_mul_pairStabOp_pauliOp_of_mem_codespace tenQubitCode hc₁ hc₂ hslr
      (Set.mem_insert (siteXPauli 6) _) hφ
    have hd : classicalMap doubleRingGraph (siteXPauli 6) ⬝ᵥ table2V 0 = 1 := by
      rw [classicalMap_siteXPauli, graphNeighborVec_doubleRingGraph]; decide
    rw [tenQubitCode_graph, hd] at h
    simpa [table2Observable] using h
  · have h := stabElem_mul_pairStabOp_pauliOp_of_mem_codespace tenQubitCode hc₁ hc₂ hslr
      (Set.mem_insert_of_mem _ (Set.mem_singleton (siteYPauli 4))) hφ
    have hd : classicalMap doubleRingGraph (siteYPauli 4) ⬝ᵥ table2V 0 = 0 := by
      rw [classicalMap_siteYPauli, graphNeighborVec_doubleRingGraph]; decide
    rw [tenQubitCode_graph, hd] at h
    simpa [table2Observable] using h

/-- **Erratum 2 Counterexample (Figure 1, subtable `----`, line 472)**: Evaluated on the canonical
encoded graph state $|\psi\rangle = W_1 |\psi\rangle \in \mathcal{C}$, $A_1$ does **not** have
eigenvalue $+1$ on $X_7 |\psi\rangle$ and does **not** have eigenvalue $-1$ on $Y_5 |\psi\rangle$,
refuting the printed $+ -$ signs in Figure 1. -/
theorem table2A1_disproves_printed_mmmm_signs :
    table2Observable 0 (pauliOp (siteXPauli 6) (graphState doubleRingGraph)) ≠
        pauliOp (siteXPauli 6) (graphState doubleRingGraph) ∧
      table2Observable 0 (pauliOp (siteYPauli 4) (graphState doubleRingGraph)) ≠
        -pauliOp (siteYPauli 4) (graphState doubleRingGraph) := by
  have hmem : graphState doubleRingGraph ∈ codespace tenQubitCode :=
    graphState_mem_codespace tenQubitCode
  obtain ⟨hx7, hy5⟩ := table2A1_eigenvalues_on_mmmm hmem
  rw [hx7, hy5]
  have hne_zero : ∀ g : pauliQubitGroup 10, pauliOp g (graphState doubleRingGraph) ≠ 0 := by
    intro g h0
    have hinv := congr_arg (pauliOp g⁻¹) h0
    simp only [← mul_apply_eq_comp, ← pauliOp_mul, inv_mul_cancel, pauliOp_one,
      one_apply_eq_self, map_zero] at hinv
    exact graphState_ne_zero doubleRingGraph hinv
  constructor
  · intro heq
    have h2 : (2 : ℂ) • pauliOp (siteXPauli 6) (graphState doubleRingGraph) = 0 := by
      rw [two_smul]
      conv_lhs => arg 1; rw [← heq]
      exact neg_add_cancel _
    exact hne_zero _ ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  · intro heq
    have h2 : (2 : ℂ) • pauliOp (siteYPauli 4) (graphState doubleRingGraph) = 0 := by
      rw [two_smul]
      conv_lhs => arg 2; rw [heq]
      exact add_neg_cancel _
    exact hne_zero _ ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

private noncomputable def tenQubitFiberTree (s : Fin 4 → ZMod 2) :
    DecodingTree tenQubitCode
      (pauliSyndromeFiber doubleRingGraph table1Basis singleQubitErrorSet s) :=
  if hs : s = 0 then
    DecodingTree.leaf (by
      rw [hs, pauliSyndromeFiber_zero_tenQubitCode]
      exact Set.subsingleton_singleton)
  else by
    let c := syndromeCode s
    have hc0 : c ≠ 0 := mt (syndromeCode_eq_zero_iff s).mp hs
    have hchk := fig1_obs_checks c hc0
    let k := fig1ObsIdx c
    let ePos := singleQubitError (fig1PosErrIdx c)
    let eNeg := singleQubitError (fig1NegErrIdx c)
    have hfiber :
        pauliSyndromeFiber doubleRingGraph table1Basis singleQubitErrorSet s = {ePos, eNeg} :=
      pauliSyndromeFiber_nonzero_tenQubitCode hs
    have hc₁ : stabElemPauli doubleRingGraph (table2V1 k) ∈
        stabCentralizer doubleRingGraph
          (pauliSyndromeFiber doubleRingGraph table1Basis singleQubitErrorSet s) := by
      rw [hfiber]
      simp only [mem_stabCentralizer_iff, stabElemPauli_mem_stabSubgroup, true_and,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro e (rfl | rfl)
      · rw [commute_stabElemPauli_iff, classicalMap_singleQubitError]
        exact hchk.1
      · rw [commute_stabElemPauli_iff, classicalMap_singleQubitError]
        exact hchk.2.1
    have hc₂ : stabElemPauli doubleRingGraph (table2V2 k) ∈
        stabCentralizer doubleRingGraph
          (pauliSyndromeFiber doubleRingGraph table1Basis singleQubitErrorSet s) := by
      rw [hfiber]
      simp only [mem_stabCentralizer_iff, stabElemPauli_mem_stabSubgroup, true_and,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro e (rfl | rfl)
      · rw [commute_stabElemPauli_iff, classicalMap_singleQubitError]
        exact hchk.2.2.1
      · rw [commute_stabElemPauli_iff, classicalMap_singleQubitError]
        exact hchk.2.2.2.1
    exact DecodingTree.ofPair tenQubitCode hfiber (table2V k) (table2V1 k) (table2V2 k)
      (table2V1_ne_zero k) (table2V2_ne_zero k) (table2V1_ne_table2V2 k) hc₁ hc₂
      (isSlrSolution_table2 k)
      (by rw [tenQubitCode_graph, classicalMap_singleQubitError]; exact hchk.2.2.2.2.1)
      (by rw [tenQubitCode_graph, classicalMap_singleQubitError]; exact hchk.2.2.2.2.2)

/-- Complete instantiation of **Procedure 1** (`Procedure1Scheme`) for the $((10, 20, 3))$ CWS code
on all 31 single-qubit Pauli errors, combining Table 1 (`table1Basis`), repaired Table 2
(`table2Observable`), and all 16 syndrome fibers of Figure 1. -/
noncomputable def tenQubitProcedure1Scheme :
    Procedure1Scheme tenQubitCode singleQubitErrorSet where
  numPauli := 4
  pauliBasis := table1Basis
  isBasis := isCodeCentralizerBasis_table1Basis
  fiberTree := tenQubitFiberTree

/-- Headline Section-4 theorem: **Procedure 1** (`tenQubitProcedure1Scheme`) distinguishes every
pair of distinct single-qubit Pauli errors $e_1 \neq e_2$ in `singleQubitErrorSet` on every nonzero
logical state $|\varphi\rangle \in \mathcal{C}$ of the 20-dimensional $((10, 20, 3))$ CWS code by
exact opposite $\pm 1$ eigenvalues of a type-1 or type-4 decoding observable, and recovers
$|\varphi\rangle$ via $e_1^{-1}$. -/
theorem tenQubitCode_decodes_singleQubitErrors
    {e₁ e₂ : pauliQubitGroup 10} (he₁ : e₁ ∈ singleQubitErrorSet) (he₂ : e₂ ∈ singleQubitErrorSet)
    (hne : e₁ ≠ e₂) {φ : QubitSpace 10} (hφ : φ ∈ codespace tenQubitCode) (hφ_ne : φ ≠ 0) :
    (∃ A : QubitSpace 10 →ₗ[ℂ] QubitSpace 10,
      (IsTypeObservable doubleRingGraph 1 A ∨ IsTypeObservable doubleRingGraph 4 A) ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        A (pauliOp e₁ φ) = (s : ℂ) • pauliOp e₁ φ ∧
        A (pauliOp e₂ φ) = (-s : ℂ) • pauliOp e₂ φ ∧
        (s : ℂ) • pauliOp e₁ φ ≠ (-s : ℂ) • pauliOp e₁ φ) ∧
    pauliOp e₁⁻¹ (pauliOp e₁ φ) = φ :=
  tenQubitProcedure1Scheme.distinguishes_errors_on_codespace he₁ he₂ hne hφ hφ_ne

end Papers.arxiv_1206_1566

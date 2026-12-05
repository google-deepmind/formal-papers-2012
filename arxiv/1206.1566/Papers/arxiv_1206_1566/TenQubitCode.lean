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

public import Papers.arxiv_1206_1566.DecodingProcedure

/-!
# Section 4 Example (Part 1): Double-Ring Graph, $((10, 20, 3))$ CWS Code, and Table 1

This module formalizes the first half of the Section 4 worked example (lines 394–422) of Douglas
F. G. Santiago, Renato Portugal, and Nolmar Melo, *"Non-Pauli Observables for CWS Codes"*
(`arXiv:1206.1566v1`):

1. **Single-qubit Pauli classical-map formulas**: closed-form expressions for $\mathrm{Cl}_S(X_i)$,
   $\mathrm{Cl}_S(Y_i)$, $\mathrm{Cl}_S(Z_i)$, and $\mathrm{Cl}_S(g^{-1})$ on any $n$-vertex simple
   graph.
2. **Double-ring graph & $((10, 20, 3))$ CWS code (`doubleRingGraph`, `tenQubitCode`)**:
   the 10-vertex pentagonal-prism / double-ring graph with generators $s_1, \dots, s_{10}$, the 20
   distinct binary codewords spanning a 20-dimensional quantum codespace in `QubitSpace 10`, and the
   31-element single-qubit Pauli error family `singleQubitError`.
3. **Step 1 / Table 1 (`table1Basis`, `isCodeCentralizerBasis_table1Basis`)**:
   proof that $O_1, O_2, O_3, O_4$ form an $\mathbb{F}_2$-basis of $\ker(C)$ generating the
   16-element Pauli centralizer $N_S(W)$.

## Main declarations

- `Papers.arxiv_1206_1566.classicalMap_siteXPauli`,
  `Papers.arxiv_1206_1566.classicalMap_siteYPauli`,
  `Papers.arxiv_1206_1566.classicalMap_siteZPauli`: single-qubit Pauli images under
  $\mathrm{Cl}_S$.
- `Papers.arxiv_1206_1566.doubleRingGraph`,
  `Papers.arxiv_1206_1566.doubleRingNeighborVec_table`,
  `Papers.arxiv_1206_1566.tenQubitCode`,
  `Papers.arxiv_1206_1566.finrank_codespace_tenQubitCode`: the double-ring graph, its 10
  stabilizer generators, and the 20-dimensional CWS codespace.
- `Papers.arxiv_1206_1566.singleQubitError`, `Papers.arxiv_1206_1566.singleQubitErrorSet`,
  `Papers.arxiv_1206_1566.classicalMap_singleQubitError`: the 31 single-qubit Pauli errors on 10
  qubits and their computable classical images.
- `Papers.arxiv_1206_1566.table1Basis`,
  `Papers.arxiv_1206_1566.isCodeCentralizerBasis_table1Basis`,
  `Papers.arxiv_1206_1566.natCard_stabCentralizer_tenQubitCode`: Table 1 basis of $\ker(C)$ and
  $|N_S(W)| = 16$.

## Source correspondence

- `cws-arxiv.tex` (`arXiv:1206.1566v1`):
  - Section 4, lines 396–411: `doubleRingGraph`, `doubleRingNeighborVec_table`, `tenQubitCodeword`,
    `tenQubitCode`.
  - Section 4, Table 1 (`\label{table10}`, lines 413–422): `table1Basis`,
    `isCodeCentralizerBasis_table1Basis`, `natCard_stabCentralizer_tenQubitCode`.

## Formalization Notes

None in lines 396–422 or Table 1.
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

/-! ### 1. Single-Qubit Pauli `classicalMap` Formulas and the Double-Ring Graph -/

@[simp]
lemma pauliXVec_siteYPauli {n : ℕ} (i : Fin n) :
    pauliXVec (siteYPauli i) = Pi.single i 1 := by
  have hs : siteYPauli i =
      ⟨pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
        (Function.update (fun _ ↦ false) i true),
        pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ := by
    rw [siteYPauli_def]
    exact Subtype.ext (pauliSiteY_def i)
  ext j
  rw [hs, pauliXVec_mk]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

@[simp]
lemma pauliZVec_siteYPauli {n : ℕ} (i : Fin n) :
    pauliZVec (siteYPauli i) = Pi.single i 1 := by
  have hs : siteYPauli i =
      ⟨pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
        (Function.update (fun _ ↦ false) i true),
        pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ := by
    rw [siteYPauli_def]
    exact Subtype.ext (pauliSiteY_def i)
  ext j
  rw [hs, pauliZVec_mk]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

@[simp]
lemma pauliXVec_siteZPauli {n : ℕ} (i : Fin n) :
    pauliXVec (siteZPauli i) = 0 := by
  have hs : siteZPauli i =
      ⟨pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true),
        pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ := by
    rw [siteZPauli_def]
    exact Subtype.ext (pauliSiteZ_def i)
  ext j
  rw [hs, pauliXVec_mk, boolToZMod2_false, Pi.zero_apply]

@[simp]
lemma pauliZVec_siteZPauli {n : ℕ} (i : Fin n) :
    pauliZVec (siteZPauli i) = Pi.single i 1 := by
  have hs : siteZPauli i =
      ⟨pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true),
        pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ := by
    rw [siteZPauli_def]
    exact Subtype.ext (pauliSiteZ_def i)
  ext j
  rw [hs, pauliZVec_mk]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

@[simp]
lemma pauliXVec_inv {n : ℕ} (g : pauliQubitGroup n) :
    pauliXVec g⁻¹ = pauliXVec g := by
  have h : pauliXVec g⁻¹ + pauliXVec g = 0 := by
    rw [← pauliXVec_mul, inv_mul_cancel, pauliXVec_one]
  calc pauliXVec g⁻¹
      = pauliXVec g⁻¹ + (pauliXVec g + pauliXVec g) := by rw [zmod2_vec_add_self, add_zero]
    _ = (pauliXVec g⁻¹ + pauliXVec g) + pauliXVec g := (add_assoc _ _ _).symm
    _ = pauliXVec g := by rw [h, zero_add]

@[simp]
lemma pauliZVec_inv {n : ℕ} (g : pauliQubitGroup n) :
    pauliZVec g⁻¹ = pauliZVec g := by
  have h : pauliZVec g⁻¹ + pauliZVec g = 0 := by
    rw [← pauliZVec_mul, inv_mul_cancel, pauliZVec_one]
  calc pauliZVec g⁻¹
      = pauliZVec g⁻¹ + (pauliZVec g + pauliZVec g) := by rw [zmod2_vec_add_self, add_zero]
    _ = (pauliZVec g⁻¹ + pauliZVec g) + pauliZVec g := (add_assoc _ _ _).symm
    _ = pauliZVec g := by rw [h, zero_add]

@[simp]
lemma classicalMap_inv {n : ℕ} (G : SimpleGraph (Fin n)) (g : pauliQubitGroup n) :
    classicalMap G g⁻¹ = classicalMap G g := by
  simp [classicalMap_def]

/-- For any graph $G$, $\mathrm{Cl}_S(X_i) = r_i$ (the $i$-th neighbor row of $M$). -/
@[simp]
theorem classicalMap_siteXPauli {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    classicalMap G (siteXPauli i) = graphNeighborVec G i := by
  ext j
  rw [classicalMap_def, pauliZVec_siteXPauli, pauliXVec_siteXPauli, zero_add, Matrix.mulVec_single]
  simp only [MulOpposite.op_one, one_smul, Matrix.col_apply, graphAdjMatrix_symm,
    graphNeighborVec_apply]

/-- For any graph $G$, $\mathrm{Cl}_S(Z_i) = e_i$ (the $i$-th standard basis vector). -/
@[simp]
theorem classicalMap_siteZPauli {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    classicalMap G (siteZPauli i) = Pi.single i 1 := by
  simp [classicalMap_def]

/-- For any graph $G$, $\mathrm{Cl}_S(Y_i) = e_i + r_i$. -/
@[simp]
theorem classicalMap_siteYPauli {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    classicalMap G (siteYPauli i) = Pi.single i 1 + graphNeighborVec G i := by
  ext j
  rw [classicalMap_def, pauliZVec_siteYPauli, pauliXVec_siteYPauli, Pi.add_apply, Pi.add_apply,
    Matrix.mulVec_single]
  simp only [MulOpposite.op_one, one_smul, Matrix.col_apply, graphAdjMatrix_symm,
    graphNeighborVec_apply]

/-- Computable Boolean adjacency relation of the 10-vertex double-ring (pentagonal prism) graph
from Section 4 (`cws-arxiv.tex`, lines 397–403; 0-indexed vertices `0..9` correspond to qubits
`1..10`). -/
@[expose]
def doubleRingAdj (i j : Fin 10) : Bool :=
  match i.val, j.val with
  | 0, 1 | 0, 4 | 0, 5 => true
  | 1, 0 | 1, 2 | 1, 6 => true
  | 2, 1 | 2, 3 | 2, 7 => true
  | 3, 2 | 3, 4 | 3, 8 => true
  | 4, 0 | 4, 3 | 4, 9 => true
  | 5, 0 | 5, 6 | 5, 9 => true
  | 6, 1 | 6, 5 | 6, 7 => true
  | 7, 2 | 7, 6 | 7, 8 => true
  | 8, 3 | 8, 7 | 8, 9 => true
  | 9, 4 | 9, 5 | 9, 8 => true
  | _, _ => false

private lemma doubleRingAdj_symm : ∀ i j : Fin 10, doubleRingAdj i j = doubleRingAdj j i := by
  decide

private lemma doubleRingAdj_irrefl : ∀ i : Fin 10, doubleRingAdj i i = false := by
  decide

/-- The 10-vertex double-ring graph underlying the $((10, 20, 3))$ CWS code (`cws-arxiv.tex`,
lines 396–403). -/
def doubleRingGraph : SimpleGraph (Fin 10) where
  Adj i j := doubleRingAdj i j = true
  symm := ⟨fun i j h ↦ by rw [doubleRingAdj_symm]; exact h⟩
  loopless := ⟨fun i h ↦ by rw [doubleRingAdj_irrefl] at h; exact Bool.false_ne_true h⟩

/-- Computable decidability of adjacency in `doubleRingGraph`. -/
local instance instDecidableRelDoubleRingGraphAdj : DecidableRel doubleRingGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (doubleRingAdj i j = true))

/-- Computable binary neighbor vector $r_i \in \mathbb{F}_2^{10}$ of vertex $i$ in
`doubleRingGraph`. -/
@[expose]
def doubleRingNeighborVec (i : Fin 10) : Fin 10 → ZMod 2 :=
  fun j ↦ if doubleRingAdj i j then 1 else 0

lemma graphNeighborVec_doubleRingGraph (i : Fin 10) :
    graphNeighborVec doubleRingGraph i = doubleRingNeighborVec i := by
  ext j
  rw [graphNeighborVec_apply, graphAdjMatrix_apply]
  rfl

/-- Verification that the 10 stabilizer generators $s_1, \dots, s_{10}$ of `doubleRingGraph` have
the exact $Z$-exponent patterns printed in Section 4 (`XZIIZZIIII`, ..., `IIIIZZIIZX`,
lines 397–403). -/
theorem doubleRingNeighborVec_table :
    doubleRingNeighborVec 0 = ![0, 1, 0, 0, 1, 1, 0, 0, 0, 0] ∧
    doubleRingNeighborVec 1 = ![1, 0, 1, 0, 0, 0, 1, 0, 0, 0] ∧
    doubleRingNeighborVec 2 = ![0, 1, 0, 1, 0, 0, 0, 1, 0, 0] ∧
    doubleRingNeighborVec 3 = ![0, 0, 1, 0, 1, 0, 0, 0, 1, 0] ∧
    doubleRingNeighborVec 4 = ![1, 0, 0, 1, 0, 0, 0, 0, 0, 1] ∧
    doubleRingNeighborVec 5 = ![1, 0, 0, 0, 0, 0, 1, 0, 0, 1] ∧
    doubleRingNeighborVec 6 = ![0, 1, 0, 0, 0, 1, 0, 1, 0, 0] ∧
    doubleRingNeighborVec 7 = ![0, 0, 1, 0, 0, 0, 1, 0, 1, 0] ∧
    doubleRingNeighborVec 8 = ![0, 0, 0, 1, 0, 0, 0, 1, 0, 1] ∧
    doubleRingNeighborVec 9 = ![0, 0, 0, 0, 1, 1, 0, 0, 1, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext j <;> revert j <;> decide

/-! ### 2. The $((10, 20, 3))$ CWS Code and Single-Qubit Pauli Errors -/

/-- The 20 classical binary codewords $C_1, \dots, C_{20} \in \mathbb{F}_2^{10}$ of the Cross et al.
$((10, 20, 3))$ code (`cws-arxiv.tex`, lines 405–411). -/
@[expose]
def tenQubitCodeword (j : Fin 20) : Fin 10 → ZMod 2 :=
  match j.val with
  | 0 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![1, 0, 0, 1, 1, 0, 0, 1, 0, 0]
  | 2 => ![1, 0, 0, 1, 1, 0, 1, 1, 1, 1]
  | 3 => ![0, 1, 0, 1, 1, 0, 0, 0, 0, 0]
  | 4 => ![0, 0, 0, 0, 1, 0, 1, 0, 0, 1]
  | 5 => ![1, 1, 0, 0, 1, 0, 1, 1, 0, 1]
  | 6 => ![0, 1, 1, 1, 0, 1, 1, 0, 1, 1]
  | 7 => ![0, 1, 1, 1, 0, 1, 0, 0, 0, 0]
  | 8 => ![1, 0, 1, 1, 0, 1, 1, 1, 1, 1]
  | 9 => ![1, 1, 1, 0, 0, 1, 0, 1, 1, 0]
  | 10 => ![1, 1, 0, 0, 0, 0, 0, 1, 0, 0]
  | 11 => ![1, 1, 0, 1, 1, 1, 1, 1, 1, 0]
  | 12 => ![1, 1, 1, 1, 0, 0, 0, 1, 0, 1]
  | 13 => ![0, 1, 0, 1, 1, 0, 1, 0, 1, 1]
  | 14 => ![0, 0, 0, 1, 1, 1, 1, 0, 1, 0]
  | 15 => ![0, 0, 1, 0, 0, 1, 0, 0, 1, 0]
  | 16 => ![0, 0, 1, 0, 1, 1, 1, 0, 1, 1]
  | 17 => ![1, 0, 1, 1, 0, 1, 0, 1, 0, 0]
  | 18 => ![0, 0, 1, 1, 0, 0, 0, 0, 0, 1]
  | 19 => ![1, 1, 1, 0, 1, 1, 1, 1, 1, 1]
  | _ => 0

/-- The standard-form $((10, 20, 3))$ CWS quantum code on `doubleRingGraph` (`cws-arxiv.tex`,
Section 4, lines 396–411). -/
@[expose]
def tenQubitCode : StandardCWSCode 10 20 where
  graph := doubleRingGraph
  codeword := tenQubitCodeword
  first_codeword_zero := ⟨by decide, by ext i; revert i; decide⟩

lemma tenQubitCode_graph : tenQubitCode.graph = doubleRingGraph := by
  rfl

lemma tenQubitCode_codeword : tenQubitCode.codeword = tenQubitCodeword := by
  rfl

private def encode10 (v : Fin 10 → ZMod 2) : ℕ :=
  (v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val + 16 * (v 4).val +
    32 * (v 5).val + 64 * (v 6).val + 128 * (v 7).val + 256 * (v 8).val + 512 * (v 9).val

private def decodeCodewordIdx : ℕ → Fin 20
  | 0 => 0 | 153 => 1 | 985 => 2 | 26 => 3 | 592 => 4
  | 723 => 5 | 878 => 6 | 46 => 7 | 1005 => 8 | 423 => 9
  | 131 => 10 | 507 => 11 | 655 => 12 | 858 => 13 | 376 => 14
  | 292 => 15 | 884 => 16 | 173 => 17 | 524 => 18 | 1015 => 19
  | _ => 0

private lemma decodeCodewordIdx_encode10 :
    ∀ j : Fin 20, decodeCodewordIdx (encode10 (tenQubitCodeword j)) = j := by
  decide

/-- All 20 classical codewords of `tenQubitCode` are pairwise distinct. -/
theorem tenQubitCodeword_injective : Function.Injective tenQubitCodeword := by
  intro i j h
  have hcode := congr_arg (fun v ↦ decodeCodewordIdx (encode10 v)) h
  rwa [decodeCodewordIdx_encode10, decodeCodewordIdx_encode10] at hcode

/-- The quantum codespace $\mathcal{C}$ of `tenQubitCode` has complex dimension $K = 20$. -/
theorem finrank_codespace_tenQubitCode :
    Module.finrank ℂ (codespace tenQubitCode) = 20 := by
  have hcs : codewordState tenQubitCode =
      (fun C ↦ pauliZProd C (graphState doubleRingGraph)) ∘ tenQubitCodeword := by
    ext j x
    rw [Function.comp_apply, codewordState_def, codewordOp_def, tenQubitCode_codeword,
      tenQubitCode_graph]
  have horth : Orthonormal ℂ (codewordState tenQubitCode) := by
    rw [hcs]
    exact (orthonormal_pauliZProd_graphState doubleRingGraph).comp tenQubitCodeword
      tenQubitCodeword_injective
  rw [codespace_def, finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]

/-- Enumeration of the 31 weight-$\le 1$ Pauli errors on 10 qubits:
`0 ↦ I`, `1..10 ↦ X_1..X_{10}`, `11..20 ↦ Y_1..Y_{10}`, `21..30 ↦ Z_1..Z_{10}`. -/
noncomputable def singleQubitError (idx : Fin 31) : pauliQubitGroup 10 :=
  if idx.val = 0 then 1
  else if h1 : idx.val ≤ 10 then siteXPauli ⟨idx.val - 1, by omega⟩
  else if h2 : idx.val ≤ 20 then siteYPauli ⟨idx.val - 11, by omega⟩
  else siteZPauli ⟨idx.val - 21, by omega⟩

@[simp]
lemma singleQubitError_zero : singleQubitError 0 = 1 := by
  simp [singleQubitError]

lemma singleQubitError_siteX (i : Fin 10) :
    singleQubitError ⟨i.val + 1, by omega⟩ = siteXPauli i := by
  have h1 : i.val + 1 ≤ 10 := by omega
  simp [singleQubitError, h1]

lemma singleQubitError_siteY (i : Fin 10) :
    singleQubitError ⟨i.val + 11, by omega⟩ = siteYPauli i := by
  have h1 : ¬ i.val + 11 ≤ 10 := by omega
  have h2 : i.val + 11 ≤ 20 := by omega
  simp [singleQubitError, h1, h2]

/-- The 31-element set $\mathcal{E}_1 = \{I\} \cup \{X_i, Y_i, Z_i\}_{i=1}^{10}$ of single-qubit
Pauli errors on 10 qubits. -/
noncomputable def singleQubitErrorSet : Set (pauliQubitGroup 10) :=
  Set.range singleQubitError

lemma singleQubitErrorSet_def : singleQubitErrorSet = Set.range singleQubitError := by
  rfl

/-- Characterization of `singleQubitErrorSet` as $\{1\} \cup \{X_i\} \cup \{Y_i\} \cup \{Z_i\}$. -/
theorem mem_singleQubitErrorSet_iff (e : pauliQubitGroup 10) :
    e ∈ singleQubitErrorSet ↔
      e = 1 ∨ (∃ i : Fin 10, e = siteXPauli i) ∨
        (∃ i : Fin 10, e = siteYPauli i) ∨ (∃ i : Fin 10, e = siteZPauli i) := by
  constructor
  · rintro ⟨idx, rfl⟩
    by_cases h0 : idx.val = 0
    · left; simp [singleQubitError, h0]
    · by_cases h1 : idx.val ≤ 10
      · right; left; exact ⟨⟨idx.val - 1, by omega⟩, by simp [singleQubitError, h0, h1]⟩
      · by_cases h2 : idx.val ≤ 20
        · right; right; left
          exact ⟨⟨idx.val - 11, by omega⟩, by simp [singleQubitError, h0, h1, h2]⟩
        · right; right; right
          exact ⟨⟨idx.val - 21, by omega⟩, by simp [singleQubitError, h0, h1, h2]⟩
  · rintro (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨0, singleQubitError_zero⟩
    · exact ⟨⟨i.val + 1, by omega⟩, singleQubitError_siteX i⟩
    · exact ⟨⟨i.val + 11, by omega⟩, singleQubitError_siteY i⟩
    · refine ⟨⟨i.val + 21, by omega⟩, ?_⟩
      have h1 : ¬ i.val + 21 ≤ 10 := by omega
      have h2 : ¬ i.val + 21 ≤ 20 := by omega
      simp [singleQubitError, h1, h2]

/-- Computable classical image $\mathrm{Cl}_S(\text{singleQubitError } \mathrm{idx}) \in
\mathbb{F}_2^{10}$ on `doubleRingGraph`. -/
@[expose]
def doubleRingClassicalError (idx : Fin 31) : Fin 10 → ZMod 2 :=
  if idx.val = 0 then 0
  else if h1 : idx.val ≤ 10 then doubleRingNeighborVec ⟨idx.val - 1, by omega⟩
  else if h2 : idx.val ≤ 20 then
    Pi.single ⟨idx.val - 11, by omega⟩ 1 + doubleRingNeighborVec ⟨idx.val - 11, by omega⟩
  else Pi.single ⟨idx.val - 21, by omega⟩ 1

/-- Bridge identity reducing `classicalMap doubleRingGraph (singleQubitError idx)` to the purely
computable vector `doubleRingClassicalError idx`. -/
theorem classicalMap_singleQubitError (idx : Fin 31) :
    classicalMap doubleRingGraph (singleQubitError idx) = doubleRingClassicalError idx := by
  unfold singleQubitError doubleRingClassicalError
  split_ifs with h0 h1 h2
  · simp
  · rw [classicalMap_siteXPauli, graphNeighborVec_doubleRingGraph]
  · rw [classicalMap_siteYPauli, graphNeighborVec_doubleRingGraph]
  · rw [classicalMap_siteZPauli]

/-! ### 3. Step 1 / Table 1: Basis of $\ker(C)$ and $N_S(W)$ -/

/-- The 4 basis vectors $O_1, O_2, O_3, O_4 \in \mathbb{F}_2^{10}$ of $\ker(C)$ from Table 1
(`\label{table10}`, `cws-arxiv.tex`, lines 415–422). -/
@[expose]
def table1Basis (k : Fin 4) : Fin 10 → ZMod 2 :=
  match k.val with
  | 0 => ![0, 0, 0, 1, 1, 1, 0, 0, 1, 1]
  | 1 => ![0, 0, 1, 0, 0, 1, 1, 0, 0, 1]
  | 2 => ![0, 1, 0, 0, 1, 1, 1, 1, 1, 0]
  | 3 => ![1, 0, 0, 0, 0, 0, 0, 1, 0, 0]
  | _ => 0

lemma codewordMatrix_mulVec_table1Basis (k : Fin 4) :
    codewordMatrix tenQubitCode *ᵥ table1Basis k = 0 := by
  ext j
  rw [codewordMatrix_mulVec_apply, tenQubitCode_codeword, Pi.zero_apply]
  revert k j
  decide

private def pivotRows6 : Fin 6 → Fin 20 := ![1, 2, 3, 4, 6, 11]

private def pivotSubmatrix6 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of fun r c ↦ tenQubitCodeword (pivotRows6 r) (Fin.natAdd 4 c)

private def pivotInv6Row (r : Fin 6) : Fin 6 → ZMod 2 :=
  match r.val with
  | 0 => ![0, 0, 1, 0, 0, 0]
  | 1 => ![1, 1, 0, 0, 1, 0]
  | 2 => ![1, 0, 1, 1, 1, 1]
  | 3 => ![1, 0, 1, 0, 0, 0]
  | 4 => ![1, 1, 1, 1, 0, 0]
  | 5 => ![1, 0, 0, 0, 1, 1]
  | _ => 0

private def pivotInv6 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of pivotInv6Row

private lemma pivotInv6_mul_pivotSubmatrix6_apply :
    ∀ r c : Fin 6, (pivotInv6 * pivotSubmatrix6) r c = if r = c then 1 else 0 := by
  decide

private lemma pivotInv6_mul_pivotSubmatrix6 : pivotInv6 * pivotSubmatrix6 = 1 := by
  ext r c
  rw [pivotInv6_mul_pivotSubmatrix6_apply, Matrix.one_apply]

/-- Verification of Step 1 / Table 1 (`\label{table10}`, lines 413–422): `table1Basis` is an
$\mathbb{F}_2$-basis of $\ker(C)$ for the $((10, 20, 3))$ CWS code. -/
theorem isCodeCentralizerBasis_table1Basis :
    IsCodeCentralizerBasis tenQubitCode table1Basis := by
  rw [isCodeCentralizerBasis_iff]
  refine ⟨Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_, fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩⟩
  · fin_cases k
    · simpa [Fin.sum_univ_four, table1Basis] using congr_fun hc 3
    · simpa [Fin.sum_univ_four, table1Basis] using congr_fun hc 2
    · simpa [Fin.sum_univ_four, table1Basis] using congr_fun hc 1
    · simpa [Fin.sum_univ_four, table1Basis] using congr_fun hc 0
  · let w : Fin 10 → ZMod 2 :=
      v - (v 3 • table1Basis 0 + v 2 • table1Basis 1 + v 1 • table1Basis 2 + v 0 • table1Basis 3)
    have hw_ker : codewordMatrix tenQubitCode *ᵥ w = 0 := by
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, hv,
        codewordMatrix_mulVec_table1Basis, smul_zero, add_zero, sub_zero]
    have hw0 : w 0 = 0 := by
      change v 0 - (v 3 * 0 + v 2 * 0 + v 1 * 0 + v 0 * 1) = 0
      ring
    have hw1 : w 1 = 0 := by
      change v 1 - (v 3 * 0 + v 2 * 0 + v 1 * 1 + v 0 * 0) = 0
      ring
    have hw2 : w 2 = 0 := by
      change v 2 - (v 3 * 0 + v 2 * 1 + v 1 * 0 + v 0 * 0) = 0
      ring
    have hw3 : w 3 = 0 := by
      change v 3 - (v 3 * 1 + v 2 * 0 + v 1 * 0 + v 0 * 0) = 0
      ring
    let u : Fin 6 → ZMod 2 := fun c ↦ w (Fin.natAdd 4 c)
    have hmul_u : pivotSubmatrix6 *ᵥ u = 0 := by
      ext r
      have hr := congr_fun hw_ker (pivotRows6 r)
      rw [codewordMatrix_mulVec_apply, tenQubitCode_codeword, Pi.zero_apply] at hr
      rw [Pi.zero_apply, ← hr]
      simp only [Matrix.mulVec, dotProduct, pivotSubmatrix6, Matrix.of_apply, u]
      change ∑ c : Fin 6, tenQubitCodeword (pivotRows6 r) (Fin.natAdd 4 c) * w (Fin.natAdd 4 c) =
        ∑ i : Fin (4 + 6), tenQubitCodeword (pivotRows6 r) i * w i
      rw [Fin.sum_univ_add, Fin.sum_univ_four]
      have hfirst :
          tenQubitCodeword (pivotRows6 r) (Fin.castAdd 6 0) * w (Fin.castAdd 6 0) +
          tenQubitCodeword (pivotRows6 r) (Fin.castAdd 6 1) * w (Fin.castAdd 6 1) +
          tenQubitCodeword (pivotRows6 r) (Fin.castAdd 6 2) * w (Fin.castAdd 6 2) +
          tenQubitCodeword (pivotRows6 r) (Fin.castAdd 6 3) * w (Fin.castAdd 6 3) = 0 := by
        change tenQubitCodeword (pivotRows6 r) 0 * w 0 +
          tenQubitCodeword (pivotRows6 r) 1 * w 1 +
          tenQubitCodeword (pivotRows6 r) 2 * w 2 +
          tenQubitCodeword (pivotRows6 r) 3 * w 3 = 0
        simp [hw0, hw1, hw2, hw3]
      rw [hfirst, zero_add]
    have hu0 : u = 0 := by
      calc u = (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) *ᵥ u := (Matrix.one_mulVec u).symm
        _ = (pivotInv6 * pivotSubmatrix6) *ᵥ u := by rw [pivotInv6_mul_pivotSubmatrix6]
        _ = pivotInv6 *ᵥ (pivotSubmatrix6 *ᵥ u) := (Matrix.mulVec_mulVec u _ _).symm
        _ = 0 := by rw [hmul_u, Matrix.mulVec_zero]
    have hw_zero : w = 0 := by
      ext i
      fin_cases i
      · exact hw0
      · exact hw1
      · exact hw2
      · exact hw3
      · exact congr_fun hu0 0
      · exact congr_fun hu0 1
      · exact congr_fun hu0 2
      · exact congr_fun hu0 3
      · exact congr_fun hu0 4
      · exact congr_fun hu0 5
    have hv_eq : v =
        v 3 • table1Basis 0 + v 2 • table1Basis 1 + v 1 • table1Basis 2 + v 0 • table1Basis 3 :=
      sub_eq_zero.mp hw_zero
    rw [hv_eq]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩)
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨k, rfl⟩
      exact codewordMatrix_mulVec_table1Basis k
    · exact Matrix.mulVec_zero _
    · intro x y _ _ hx hy
      rw [Matrix.mulVec_add, hx, hy, add_zero]
    · intro a x _ hx
      rw [Matrix.mulVec_smul, hx, smul_zero]

/-- The centralizer $N_S(W)$ of `tenQubitCode` has cardinality $2^4 = 16$, generated by
$\mathcal{S}^{O_1}, \mathcal{S}^{O_2}, \mathcal{S}^{O_3}, \mathcal{S}^{O_4}$. -/
theorem natCard_stabCentralizer_tenQubitCode :
    Nat.card (stabCentralizer doubleRingGraph (codewordPauliSet tenQubitCode)) = 16 := by
  rw [← tenQubitCode_graph,
    Nat.card_congr (equivCodeCentralizerOfBasis isCodeCentralizerBasis_table1Basis).symm]
  simp

end Papers.arxiv_1206_1566

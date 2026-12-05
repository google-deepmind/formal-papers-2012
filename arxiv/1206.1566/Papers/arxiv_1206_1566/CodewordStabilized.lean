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

public import Papers.arxiv_1206_1566.Defs

/-!
# Standard-Form CWS Codes, Type-$i$ Observables, and Decoding Criteria

This module defines standard-form $((n, K))$ codeword stabilized (CWS) quantum codes, the classical
error-reduction map $\mathrm{Cl}_S(Z^V X^U) = V + M U$, the real stabilizer algebra
$\mathbb{R}[S]$, type-$i$ observables, the four-term operator $\mathcal{S}^{(V_1, V_2)}$, the
commutation-shift map $F : \mathcal{G}_n \to \mathbb{F}_2^n$, the codeword linear system
$C V = p$, code stabilization, and CWS decoding observables from Sections 2 and 3 of Douglas F. G.
Santiago, Renato Portugal, and Nolmar Melo, *"Non-Pauli Observables for CWS Codes"*
(`arXiv:1206.1566v1`).

## Main declarations

- `Papers.arxiv_1206_1566.StandardCWSCode`, `Papers.arxiv_1206_1566.classicalMap`,
  `Papers.arxiv_1206_1566.codewordPauli`, `Papers.arxiv_1206_1566.codewordOp`,
  `Papers.arxiv_1206_1566.codewordState`, `Papers.arxiv_1206_1566.codespace`: standard-form
  CWS code structure, codeword operators/states, quantum codespace, and classical map
  $\mathrm{Cl}_S$.
- `Papers.arxiv_1206_1566.stabLinComb`, `Papers.arxiv_1206_1566.realStabSpan`,
  `Papers.arxiv_1206_1566.IsTypeObservable`: real stabilizer linear combinations, $\mathbb{R}[S]$,
  and type-$i$ observables.
- `Papers.arxiv_1206_1566.pairStabOp`, `Papers.arxiv_1206_1566.pauliCommShift`,
  `Papers.arxiv_1206_1566.codewordMatrix`, `Papers.arxiv_1206_1566.parityTarget`,
  `Papers.arxiv_1206_1566.IsSlrSolution`, `Papers.arxiv_1206_1566.StabilizesCode`,
  `Papers.arxiv_1206_1566.IsDecodingObservable`: type-4 observable building blocks, parity
  linear system, code stabilization, and decoding eigenspace condition.

## Source correspondence

- `cws-arxiv.tex` (`arXiv:1206.1566v1`):
  - Section 2, lines 123–144: `StandardCWSCode`, `classicalMap`, `codewordPauli`, `codewordOp`,
    `codewordState`, `codespace`, `stabLinComb`, `realStabSpan`, `IsTypeObservable`.
  - Section 3, Eq. (3) (line 224): `pairStabOp`.
  - Section 3, Eq. (4) (`\label{commut}`, lines 227–232): `pauliCommShift`.
  - Section 3, Eqs. (5)–(6) (`\label{slr}`, lines 277–296): `codewordMatrix`,
    `parityTarget`, `IsSlrSolution`.
  - Section 3, lines 245–247 & 301–308: `StabilizesCode`, `IsDecodingObservable`.

## Formalization Notes

None in Sections 2–3 definitions.
-/

public section

namespace Papers.arxiv_1206_1566

open Matrix Finset QuantumInformation
open scoped InnerProductSpace

/-! ### 1. Standard-Form $((n, K))$ CWS Codes and Classical Error Map $\mathrm{Cl}_S$ -/

/-- A binary $((n, K))$ codeword stabilized (CWS) quantum code in Cross et al. standard form:
characterized by an $n$-vertex simple graph `graph`, $K$ classical binary codewords `codeword`
in $\mathbb{F}_2^n$, and the standard-form normalization $C_1 = (0, \dots, 0)$ ($W_1 = I$). -/
@[ext]
structure StandardCWSCode (n K : ℕ) where
  /-- Underlying $n$-vertex simple graph determining $s_i = X_i Z^{r_i}$ and $|\psi\rangle$. -/
  graph : SimpleGraph (Fin n)
  /-- Family of $K$ classical binary codewords $C_1, \dots, C_K \in \mathbb{F}_2^n$. -/
  codeword : Fin K → Fin n → ZMod 2
  /-- Non-emptiness ($K > 0$) and standard-form normalization $C_1 = 0$ ($W_1 = I$). -/
  first_codeword_zero : ∃ h : 0 < K, codeword ⟨0, h⟩ = 0

/-- Positive number of codewords $0 < K$ of a `StandardCWSCode n K`. -/
lemma StandardCWSCode.pos_K {n K : ℕ} (code : StandardCWSCode n K) : 0 < K :=
  code.first_codeword_zero.1

/-- Canonical index $0 \in \mathrm{Fin}\,K$ corresponding to $C_1 = 0$ ($W_1 = I$). -/
def StandardCWSCode.zeroIdx {n K : ℕ} (code : StandardCWSCode n K) : Fin K :=
  ⟨0, code.pos_K⟩

@[simp]
lemma StandardCWSCode.codeword_zeroIdx {n K : ℕ} (code : StandardCWSCode n K) :
    code.codeword code.zeroIdx = 0 :=
  code.first_codeword_zero.2

/-- Classical error-reduction map $\mathrm{Cl}_S(E) = V + M U \in \mathbb{F}_2^n$ for a Pauli
operator $E \propto Z^V X^U \in \mathcal{G}_n$ with respect to the graph $G$. -/
noncomputable def classicalMap {n : ℕ} (G : SimpleGraph (Fin n)) (g : pauliQubitGroup n) :
    Fin n → ZMod 2 :=
  pauliZVec g + graphAdjMatrix G *ᵥ pauliXVec g

lemma classicalMap_def {n : ℕ} (G : SimpleGraph (Fin n)) (g : pauliQubitGroup n) :
    classicalMap G g = pauliZVec g + graphAdjMatrix G *ᵥ pauliXVec g := by
  rfl

@[simp]
lemma classicalMap_one {n : ℕ} (G : SimpleGraph (Fin n)) :
    classicalMap G 1 = 0 := by
  simp [classicalMap_def]

@[simp]
lemma classicalMap_mul {n : ℕ} (G : SimpleGraph (Fin n)) (g₁ g₂ : pauliQubitGroup n) :
    classicalMap G (g₁ * g₂) = classicalMap G g₁ + classicalMap G g₂ := by
  simp only [classicalMap_def, pauliZVec_mul, pauliXVec_mul, Matrix.mulVec_add]
  abel

@[simp]
lemma classicalMap_pauliZProdPauli {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n → ZMod 2) :
    classicalMap G (pauliZProdPauli v) = v := by
  simp [classicalMap_def]

@[simp]
lemma classicalMap_pauliXProdPauli {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → ZMod 2) :
    classicalMap G (pauliXProdPauli u) = graphAdjMatrix G *ᵥ u := by
  simp [classicalMap_def]

/-- The $j$-th codeword Pauli operator $W_j = Z^{C_j} \in \mathcal{G}_n$ of a standard-form CWS
code. -/
noncomputable def codewordPauli {n K : ℕ} (code : StandardCWSCode n K) (j : Fin K) :
    pauliQubitGroup n :=
  pauliZProdPauli (code.codeword j)

lemma codewordPauli_def {n K : ℕ} (code : StandardCWSCode n K) (j : Fin K) :
    codewordPauli code j = pauliZProdPauli (code.codeword j) := by
  rfl

/-- Set $W = \{W_1, \dots, W_K\} \subseteq \mathcal{G}_n$ of codeword Pauli operators. -/
noncomputable def codewordPauliSet {n K : ℕ} (code : StandardCWSCode n K) :
    Set (pauliQubitGroup n) :=
  Set.range (codewordPauli code)

lemma codewordPauliSet_def {n K : ℕ} (code : StandardCWSCode n K) :
    codewordPauliSet code = Set.range (codewordPauli code) := by
  rfl

/-- Linear codeword operator $W_j = Z^{C_j}$ acting on `QubitSpace n`. -/
noncomputable def codewordOp {n K : ℕ} (code : StandardCWSCode n K) (j : Fin K) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  pauliZProd (code.codeword j)

lemma codewordOp_def {n K : ℕ} (code : StandardCWSCode n K) (j : Fin K) :
    codewordOp code j = pauliZProd (code.codeword j) := by
  rfl

@[simp]
lemma codewordOp_zeroIdx {n K : ℕ} (code : StandardCWSCode n K) :
    codewordOp code code.zeroIdx = 1 := by
  rw [codewordOp_def, code.codeword_zeroIdx, pauliZProd_zero]
  rfl

/-- The $j$-th CWS codeword quantum state $W_j |\psi\rangle = Z^{C_j} |\psi_G\rangle$ in
`QubitSpace n`. -/
noncomputable def codewordState {n K : ℕ} (code : StandardCWSCode n K) (j : Fin K) :
    QubitSpace n :=
  codewordOp code j (graphState code.graph)

lemma codewordState_def {n K : ℕ} (code : StandardCWSCode n K) (j : Fin K) :
    codewordState code j = codewordOp code j (graphState code.graph) := by
  rfl

@[simp]
lemma codewordState_zeroIdx {n K : ℕ} (code : StandardCWSCode n K) :
    codewordState code code.zeroIdx = graphState code.graph := by
  rw [codewordState_def, codewordOp_zeroIdx, one_apply_eq_self]

/-- Quantum codespace $\mathcal{C} = \mathrm{span}_{\mathbb{C}}\{W_j |\psi\rangle\}_{j=1}^K \le
\mathrm{QubitSpace}(n)$ of a standard-form CWS code. -/
noncomputable def codespace {n K : ℕ} (code : StandardCWSCode n K) :
    Submodule ℂ (QubitSpace n) :=
  Submodule.span ℂ (Set.range (codewordState code))

lemma codespace_def {n K : ℕ} (code : StandardCWSCode n K) :
    codespace code = Submodule.span ℂ (Set.range (codewordState code)) := by
  rfl

lemma codewordState_mem_codespace {n K : ℕ} (code : StandardCWSCode n K) (j : Fin K) :
    codewordState code j ∈ codespace code :=
  Submodule.subset_span ⟨j, rfl⟩

lemma graphState_mem_codespace {n K : ℕ} (code : StandardCWSCode n K) :
    graphState code.graph ∈ codespace code := by
  rw [← codewordState_zeroIdx code]
  exact codewordState_mem_codespace code code.zeroIdx

/-! ### 2. Real Stabilizer Algebra $\mathbb{R}[S]$, Type-$i$ Observables, and Decoding Criteria -/

/-- Real linear combination $\sum_{V \in \mathbb{F}_2^n} \alpha_V \mathcal{S}^V$ of stabilizer
operators on `QubitSpace n`. -/
noncomputable def stabLinComb {n : ℕ} (G : SimpleGraph (Fin n))
    (α : (Fin n → ZMod 2) → ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ∑ V : Fin n → ZMod 2, α V • stabElem G V

lemma stabLinComb_def {n : ℕ} (G : SimpleGraph (Fin n)) (α : (Fin n → ZMod 2) → ℝ) :
    stabLinComb G α = ∑ V : Fin n → ZMod 2, α V • stabElem G V := by
  rfl

@[simp]
lemma stabLinComb_zero {n : ℕ} (G : SimpleGraph (Fin n)) :
    stabLinComb G 0 = 0 := by
  simp [stabLinComb_def]

@[simp]
lemma stabLinComb_add {n : ℕ} (G : SimpleGraph (Fin n)) (α β : (Fin n → ZMod 2) → ℝ) :
    stabLinComb G (α + β) = stabLinComb G α + stabLinComb G β := by
  simp [stabLinComb_def, add_smul, Finset.sum_add_distrib]

@[simp]
lemma stabLinComb_smul {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℝ) (α : (Fin n → ZMod 2) → ℝ) :
    stabLinComb G (c • α) = c • stabLinComb G α := by
  simp [stabLinComb_def, mul_smul, Finset.smul_sum]

/-- Real group-algebra image $\mathbb{R}[S]$ in $\mathrm{End}_{\mathbb{C}}(\mathrm{QubitSpace}(n))$
generated over $\mathbb{R}$ by the stabilizer group $S$. -/
noncomputable def realStabSpan {n : ℕ} (G : SimpleGraph (Fin n)) :
    Subalgebra ℝ (QubitSpace n →ₗ[ℂ] QubitSpace n) :=
  Algebra.adjoin ℝ (pauliOp '' (stabSubgroup G : Set (pauliQubitGroup n)))

lemma realStabSpan_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    realStabSpan G =
      Algebra.adjoin ℝ (pauliOp '' (stabSubgroup G : Set (pauliQubitGroup n))) := by
  rfl

/-- Definition (Section 2, lines 142–144): A **type-$i$ observable** is an operator
$A \in \mathbb{R}[S]$ satisfying $A^2 = I$ that is a real linear combination of exactly $i$
distinct elements of $S$ with nonzero coefficients. -/
def IsTypeObservable {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ)
    (A : QubitSpace n →ₗ[ℂ] QubitSpace n) : Prop :=
  A ∈ realStabSpan G ∧ A ^ 2 = 1 ∧
    ∃ T : Finset (pauliQubitGroup n),
      (↑T : Set (pauliQubitGroup n)) ⊆ (stabSubgroup G : Set (pauliQubitGroup n)) ∧
      T.card = i ∧
      ∃ c : pauliQubitGroup n → ℝ, (∀ g ∈ T, c g ≠ 0) ∧ A = ∑ g ∈ T, c g • pauliOp g

lemma isTypeObservable_def {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ)
    (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    IsTypeObservable G i A ↔
      A ∈ realStabSpan G ∧ A ^ 2 = 1 ∧
        ∃ T : Finset (pauliQubitGroup n),
          (↑T : Set (pauliQubitGroup n)) ⊆ (stabSubgroup G : Set (pauliQubitGroup n)) ∧
          T.card = i ∧
          ∃ c : pauliQubitGroup n → ℝ, (∀ g ∈ T, c g ≠ 0) ∧ A = ∑ g ∈ T, c g • pauliOp g := by
  rfl

/-- Four-term stabilizer combination
$\mathcal{S}^{(V_1, V_2)} = \frac{1}{2}(-I + \mathcal{S}^{V_1} + \mathcal{S}^{V_2} +
\mathcal{S}^{V_1 + V_2})$ (Eq. (3), line 224). -/
noncomputable def pairStabOp {n : ℕ} (G : SimpleGraph (Fin n))
    (V₁ V₂ : Fin n → ZMod 2) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (2⁻¹ : ℝ) • (-1 + stabElem G V₁ + stabElem G V₂ + stabElem G (V₁ + V₂))

lemma pairStabOp_def {n : ℕ} (G : SimpleGraph (Fin n)) (V₁ V₂ : Fin n → ZMod 2) :
    pairStabOp G V₁ V₂ =
      (2⁻¹ : ℝ) • (-1 + stabElem G V₁ + stabElem G V₂ + stabElem G (V₁ + V₂)) := by
  rfl

/-- Commutation-shift function $F : \mathcal{G}_n \to \mathbb{F}_2^n$ with respect to
$(V_1, V_2)$ (Eq. (4), lines 227–232):
returns $V_1 + V_2$ if $g$ commutes with neither $\mathcal{S}^{V_1}$ nor $\mathcal{S}^{V_2}$,
$V_1$ if $g$ commutes with $\mathcal{S}^{V_1}$ but not $\mathcal{S}^{V_2}$,
$V_2$ if $g$ commutes with $\mathcal{S}^{V_2}$ but not $\mathcal{S}^{V_1}$,
and $0$ if $g$ commutes with both. -/
noncomputable def pauliCommShift {n : ℕ} (G : SimpleGraph (Fin n))
    (V₁ V₂ : Fin n → ZMod 2) (g : pauliQubitGroup n) : Fin n → ZMod 2 := by
  classical
  exact
    if ¬ Commute (pauliOp g) (stabElem G V₁) ∧ ¬ Commute (pauliOp g) (stabElem G V₂) then
      V₁ + V₂
    else if Commute (pauliOp g) (stabElem G V₁) ∧ ¬ Commute (pauliOp g) (stabElem G V₂) then
      V₁
    else if ¬ Commute (pauliOp g) (stabElem G V₁) ∧ Commute (pauliOp g) (stabElem G V₂) then
      V₂
    else
      0

lemma pauliCommShift_of_commute_both {n : ℕ} (G : SimpleGraph (Fin n))
    (V₁ V₂ : Fin n → ZMod 2) {g : pauliQubitGroup n}
    (h₁ : Commute (pauliOp g) (stabElem G V₁)) (h₂ : Commute (pauliOp g) (stabElem G V₂)) :
    pauliCommShift G V₁ V₂ g = 0 := by
  classical
  simp [pauliCommShift, h₁, h₂]

lemma pauliCommShift_of_not_commute_both {n : ℕ} (G : SimpleGraph (Fin n))
    (V₁ V₂ : Fin n → ZMod 2) {g : pauliQubitGroup n}
    (h₁ : ¬ Commute (pauliOp g) (stabElem G V₁)) (h₂ : ¬ Commute (pauliOp g) (stabElem G V₂)) :
    pauliCommShift G V₁ V₂ g = V₁ + V₂ := by
  classical
  simp [pauliCommShift, h₁, h₂]

lemma pauliCommShift_of_commute_left {n : ℕ} (G : SimpleGraph (Fin n))
    (V₁ V₂ : Fin n → ZMod 2) {g : pauliQubitGroup n}
    (h₁ : Commute (pauliOp g) (stabElem G V₁)) (h₂ : ¬ Commute (pauliOp g) (stabElem G V₂)) :
    pauliCommShift G V₁ V₂ g = V₁ := by
  classical
  simp [pauliCommShift, h₁, h₂]

lemma pauliCommShift_of_commute_right {n : ℕ} (G : SimpleGraph (Fin n))
    (V₁ V₂ : Fin n → ZMod 2) {g : pauliQubitGroup n}
    (h₁ : ¬ Commute (pauliOp g) (stabElem G V₁)) (h₂ : Commute (pauliOp g) (stabElem G V₂)) :
    pauliCommShift G V₁ V₂ g = V₂ := by
  classical
  simp [pauliCommShift, h₁, h₂]

/-- Matrix $C \in \mathrm{Mat}_{K \times n}(\mathbb{F}_2)$ whose rows are the classical codewords
$C_1, \dots, C_K$ (Eq. (6), lines 291–296). -/
def codewordMatrix {n K : ℕ} (code : StandardCWSCode n K) : Matrix (Fin K) (Fin n) (ZMod 2) :=
  Matrix.of fun j r ↦ code.codeword j r

@[simp, grind =]
lemma codewordMatrix_apply {n K : ℕ} (code : StandardCWSCode n K) (j : Fin K) (r : Fin n) :
    codewordMatrix code j r = code.codeword j r := by
  rfl

@[simp]
lemma codewordMatrix_mulVec_apply {n K : ℕ} (code : StandardCWSCode n K)
    (V : Fin n → ZMod 2) (j : Fin K) :
    (codewordMatrix code *ᵥ V) j = code.codeword j ⬝ᵥ V := by
  rfl

/-- Right-hand side parity vector $p \in \mathbb{F}_2^K$ with entries
$p_j = \langle C_j, V_1 \rangle \vee \langle C_j, V_2 \rangle$ in Eq. (5). -/
def parityTarget {n K : ℕ} (code : StandardCWSCode n K)
    (V₁ V₂ : Fin n → ZMod 2) : Fin K → ZMod 2 :=
  fun j ↦ zmodOr (code.codeword j ⬝ᵥ V₁) (code.codeword j ⬝ᵥ V₂)

@[simp, grind =]
lemma parityTarget_apply {n K : ℕ} (code : StandardCWSCode n K)
    (V₁ V₂ : Fin n → ZMod 2) (j : Fin K) :
    parityTarget code V₁ V₂ j = zmodOr (code.codeword j ⬝ᵥ V₁) (code.codeword j ⬝ᵥ V₂) := by
  rfl

/-- Solution predicate for the linear system $C V = p$ of Eq. (5) (`\label{slr}`, lines 277–289). -/
def IsSlrSolution {n K : ℕ} (code : StandardCWSCode n K)
    (V₁ V₂ V : Fin n → ZMod 2) : Prop :=
  codewordMatrix code *ᵥ V = parityTarget code V₁ V₂

@[simp, grind =]
lemma isSlrSolution_iff {n K : ℕ} (code : StandardCWSCode n K)
    (V₁ V₂ V : Fin n → ZMod 2) :
    IsSlrSolution code V₁ V₂ V ↔
      ∀ j : Fin K, code.codeword j ⬝ᵥ V = zmodOr (code.codeword j ⬝ᵥ V₁) (code.codeword j ⬝ᵥ V₂) :=
  funext_iff

lemma isSlrSolution_def {n K : ℕ} (code : StandardCWSCode n K)
    (V₁ V₂ V : Fin n → ZMod 2) :
    IsSlrSolution code V₁ V₂ V ↔ codewordMatrix code *ᵥ V = parityTarget code V₁ V₂ := by
  rfl

/-- An operator $A$ **stabilizes the CWS code** if every vector $\varphi$ in the quantum codespace
$\mathcal{C} = \mathrm{span}_{\mathbb{C}}\{W_j |\psi\rangle\}$ satisfies $A \varphi = \varphi$. -/
def StabilizesCode {n K : ℕ} (code : StandardCWSCode n K)
    (A : QubitSpace n →ₗ[ℂ] QubitSpace n) : Prop :=
  ∀ φ ∈ codespace code, A φ = φ

lemma stabilizesCode_def {n K : ℕ} (code : StandardCWSCode n K)
    (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    StabilizesCode code A ↔ ∀ φ ∈ codespace code, A φ = φ := by
  rfl

@[simp]
lemma stabilizesCode_iff_forall_codewordState {n K : ℕ} (code : StandardCWSCode n K)
    (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    StabilizesCode code A ↔ ∀ j : Fin K, A (codewordState code j) = codewordState code j := by
  constructor
  · intro h j
    exact h _ (codewordState_mem_codespace code j)
  · intro h φ hφ
    rw [codespace_def] at hφ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨j, rfl⟩
      exact h j
    · simp
    · intro x y _ _ hx hy
      rw [map_add, hx, hy]
    · intro c x _ hx
      rw [map_smul, hx]

/-- Section 3 (lines 301–304): An operator $A$ is a **decoding observable** for a CWS code with
respect to a Pauli error set $\mathcal{E} \subseteq \mathcal{G}_n$ if for every $E \in \mathcal{E}$,
either $\forall j,\, A (E W_j |\psi\rangle) = E W_j |\psi\rangle$ or
$\forall j,\, A (E W_j |\psi\rangle) = - E W_j |\psi\rangle$ (so each corrupted codespace
$E \mathcal{C}$ lies entirely inside either the $+1$ or the $-1$ eigenspace of $A$, causing no
encoded information loss upon measuring $A$). -/
def IsDecodingObservable {n K : ℕ} (code : StandardCWSCode n K)
    (E : Set (pauliQubitGroup n)) (A : QubitSpace n →ₗ[ℂ] QubitSpace n) : Prop :=
  ∀ e ∈ E,
    (∀ j : Fin K, A (pauliOp e (codewordState code j)) = pauliOp e (codewordState code j)) ∨
    (∀ j : Fin K, A (pauliOp e (codewordState code j)) = -pauliOp e (codewordState code j))

@[simp, grind =]
lemma isDecodingObservable_iff {n K : ℕ} (code : StandardCWSCode n K)
    (E : Set (pauliQubitGroup n)) (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    IsDecodingObservable code E A ↔
      ∀ e ∈ E,
        (∀ j : Fin K,
          A (pauliOp e (codewordState code j)) = pauliOp e (codewordState code j)) ∨
        (∀ j : Fin K,
          A (pauliOp e (codewordState code j)) = -pauliOp e (codewordState code j)) := by
  rfl

end Papers.arxiv_1206_1566

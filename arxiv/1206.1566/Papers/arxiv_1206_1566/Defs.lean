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

public import PaperLib.InformationTheory.Coding.CSSCode.Codespace
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Multi-Qubit Pauli Action, Graph Stabilizers, and Canonical Graph States

This module formalizes the binary sign/disjunction helpers, the linear-operator representation of
the $n$-qubit Pauli group $\mathcal{G}_n$ on `QuantumInformation.QubitSpace n`, and the graph-state
stabilizer group $S = \langle s_1, \dots, s_n \rangle$ and canonical normalized graph state
$|\psi_G\rangle$ underlying Section 2 of Douglas F. G. Santiago, Renato Portugal, and Nolmar Melo,
*"Non-Pauli Observables for CWS Codes"* (`arXiv:1206.1566v1`).

## Main declarations

- `Papers.arxiv_1206_1566.zmodSign`, `Papers.arxiv_1206_1566.zmodOr`,
  `Papers.arxiv_1206_1566.boolToZMod2`: binary sign encoding $(-1)^a$, disjunction $\vee$ on
  $\mathbb{F}_2$, and `Bool → ZMod 2` conversion.
- `Papers.arxiv_1206_1566.pauliOp`, `Papers.arxiv_1206_1566.pauliXVec`,
  `Papers.arxiv_1206_1566.pauliZVec`, `Papers.arxiv_1206_1566.pauliXProdPauli`,
  `Papers.arxiv_1206_1566.pauliZProdPauli`: linear action of `pauliQubitGroup n` on
  `QubitSpace n`, binary $(U, V)$ exponent maps, and $X^U, Z^V$ embeddings in $\mathcal{G}_n$.
- `Papers.arxiv_1206_1566.graphAdjMatrix`, `Papers.arxiv_1206_1566.stabGenPauli`,
  `Papers.arxiv_1206_1566.stabGen`, `Papers.arxiv_1206_1566.stabSubgroup`,
  `Papers.arxiv_1206_1566.stabElemPauli`, `Papers.arxiv_1206_1566.stabElem`,
  `Papers.arxiv_1206_1566.graphState`, `Papers.arxiv_1206_1566.stabCentralizer`: standard-form
  graph stabilizer generators $s_i = X_i Z^{r_i}$, stabilizer words $\mathcal{S}^V$, stabilizer
  group $S$, canonical graph state $|\psi_G\rangle$, and centralizer $N_S(X)$ in $S$.

## Source correspondence

- `cws-arxiv.tex` (`arXiv:1206.1566v1`):
  - Section 2, lines 117–140: `pauliOp`, `stabGenPauli`, `stabGen`, `stabSubgroup`,
    `stabElemPauli`, `stabElem`, `graphState`, `stabCentralizer`.

## Formalization Notes

None in Section 2 definitions.
-/

public section

namespace Papers.arxiv_1206_1566

open Matrix Finset QuantumInformation
open scoped InnerProductSpace

/-! ### 1. Sign Encoding, Binary Disjunction, and Pauli Group Action on `QubitSpace n` -/

/-- Sign map $(-1)^a \in \mathbb{R}$ sending $0 \mapsto 1$ and $1 \mapsto -1$ on `ZMod 2`. -/
def zmodSign (a : ZMod 2) : ℝ :=
  if a = 0 then 1 else -1

lemma zmodSign_def (a : ZMod 2) : zmodSign a = if a = 0 then 1 else -1 := by
  rfl

@[simp, grind =]
lemma zmodSign_zero : zmodSign 0 = 1 := by
  rfl

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by
  decide

@[simp, grind =]
lemma zmodSign_one : zmodSign 1 = -1 := by
  rw [zmodSign_def]
  simp

lemma zmodSign_add (a b : ZMod 2) : zmodSign (a + b) = zmodSign a * zmodSign b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [zmod2_one_add_one]

@[simp]
lemma zmodSign_mul_self (a : ZMod 2) : zmodSign a * zmodSign a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num

lemma zmodSign_ne_zero (a : ZMod 2) : zmodSign a ≠ 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num

/-- Boolean disjunction $\vee$ on `ZMod 2` ($0 \vee 0 = 0$ and $a \vee b = 1$ otherwise),
realized algebraically as $a + b + a b$. -/
def zmodOr (a b : ZMod 2) : ZMod 2 :=
  a + b + a * b

lemma zmodOr_def (a b : ZMod 2) : zmodOr a b = a + b + a * b := by
  rfl

@[simp, grind =]
lemma zmodOr_zero_left (b : ZMod 2) : zmodOr 0 b = b := by
  simp [zmodOr_def]

@[simp, grind =]
lemma zmodOr_zero_right (a : ZMod 2) : zmodOr a 0 = a := by
  simp [zmodOr_def]

@[simp, grind =]
lemma zmodOr_one_left (b : ZMod 2) : zmodOr 1 b = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [zmodOr_def, zmod2_one_add_one]

@[simp, grind =]
lemma zmodOr_one_right (a : ZMod 2) : zmodOr a 1 = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [zmodOr_def, zmod2_one_add_one]

@[simp]
lemma zmodOr_eq_zero_iff (a b : ZMod 2) : zmodOr a b = 0 ↔ a = 0 ∧ b = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

@[simp]
lemma zmodOr_eq_one_iff (a b : ZMod 2) : zmodOr a b = 1 ↔ a = 1 ∨ b = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

lemma zmodOr_comm (a b : ZMod 2) : zmodOr a b = zmodOr b a := by
  rw [zmodOr_def, zmodOr_def, add_comm a b, mul_comm a b]

/-- Conversion of a Boolean bit into `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

lemma boolToZMod2_def (b : Bool) : boolToZMod2 b = if b then 1 else 0 := by
  rfl

@[simp, grind =]
lemma boolToZMod2_false : boolToZMod2 false = 0 := by
  rfl

@[simp, grind =]
lemma boolToZMod2_true : boolToZMod2 true = 1 := by
  rfl

@[simp]
lemma boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> simp [zmod2_one_add_one]

@[simp]
lemma decide_boolToZMod2_eq_zero (b : Bool) : decide (boolToZMod2 b = 0) = !b := by
  cases b <;> simp

lemma decide_boolToZMod2_ne_zero (b : Bool) : decide (boolToZMod2 b ≠ 0) = b := by
  cases b <;> simp

@[simp]
lemma boolToZMod2_not_decide_eq_zero (a : ZMod 2) : boolToZMod2 (!decide (a = 0)) = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

lemma boolToZMod2_decide_ne_zero (a : ZMod 2) : boolToZMod2 (decide (a ≠ 0)) = a := by
  simp

/-- The $\mathbb{C}$-linear operator on `QubitSpace n` induced by an element of the canonical
$n$-qubit Pauli group `pauliQubitGroup n`. -/
noncomputable def pauliOp {n : ℕ} (g : pauliQubitGroup n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  Matrix.toEuclideanLin
    ((g : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)

lemma pauliOp_def {n : ℕ} (g : pauliQubitGroup n) :
    pauliOp g = Matrix.toEuclideanLin
      ((g : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rfl

@[simp]
lemma pauliOp_one {n : ℕ} : pauliOp (1 : pauliQubitGroup n) = 1 := by
  change Matrix.toEuclideanLin (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = LinearMap.id
  ext ψ x
  simp [Matrix.toEuclideanLin]

@[simp]
lemma pauliOp_mul {n : ℕ} (g₁ g₂ : pauliQubitGroup n) :
    pauliOp (g₁ * g₂) = pauliOp g₁ * pauliOp g₂ := by
  ext ψ x
  change (((g₁.1.1 * g₂.1.1) *ᵥ ψ.ofLp) x) = ((g₁.1.1 *ᵥ (g₂.1.1 *ᵥ ψ.ofLp)) x)
  rw [Matrix.mulVec_mulVec]

@[simp]
lemma pauliOp_pow {n : ℕ} (g : pauliQubitGroup n) (k : ℕ) :
    pauliOp (g ^ k) = pauliOp g ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pauliOp_mul, ih, pow_succ]

lemma pauliOp_injective {n : ℕ} : Function.Injective (pauliOp (n := n)) := by
  intro g₁ g₂ h
  apply Subtype.ext
  apply Subtype.ext
  exact Matrix.toEuclideanLin.injective h

@[simp]
lemma pauliOp_inj {n : ℕ} {g₁ g₂ : pauliQubitGroup n} :
    pauliOp g₁ = pauliOp g₂ ↔ g₁ = g₂ :=
  pauliOp_injective.eq_iff

@[simp]
lemma commute_pauliOp_iff {n : ℕ} {g₁ g₂ : pauliQubitGroup n} :
    Commute (pauliOp g₁) (pauliOp g₂) ↔ Commute g₁ g₂ := by
  simp only [Commute, SemiconjBy, ← pauliOp_mul, pauliOp_inj]

/-- Phase index $k \in \mathbb{Z}_4$ in the canonical decomposition
$g = i^k \bigotimes_r P_{x_r, z_r}$ of $g \in \mathcal{G}_n$. -/
noncomputable def pauliPhaseIdx {n : ℕ} (g : pauliQubitGroup n) : ZMod 4 :=
  ((equivPauliQubitGroup n).symm g).1

/-- Bitwise $X$-support vector in `Fin n → Bool` of $g \in \mathcal{G}_n$. -/
noncomputable def pauliXBits {n : ℕ} (g : pauliQubitGroup n) : Fin n → Bool :=
  ((equivPauliQubitGroup n).symm g).2.1

/-- Bitwise $Z$-support vector in `Fin n → Bool` of $g \in \mathcal{G}_n$. -/
noncomputable def pauliZBits {n : ℕ} (g : pauliQubitGroup n) : Fin n → Bool :=
  ((equivPauliQubitGroup n).symm g).2.2

/-- Binary $X$-exponent vector $U \in \mathbb{F}_2^n$ of a Pauli operator $E \propto Z^V X^U$. -/
noncomputable def pauliXVec {n : ℕ} (g : pauliQubitGroup n) : Fin n → ZMod 2 :=
  fun i ↦ boolToZMod2 (pauliXBits g i)

/-- Binary $Z$-exponent vector $V \in \mathbb{F}_2^n$ of a Pauli operator $E \propto Z^V X^U$. -/
noncomputable def pauliZVec {n : ℕ} (g : pauliQubitGroup n) : Fin n → ZMod 2 :=
  fun i ↦ boolToZMod2 (pauliZBits g i)

lemma pauliXVec_def {n : ℕ} (g : pauliQubitGroup n) (i : Fin n) :
    pauliXVec g i = boolToZMod2 (pauliXBits g i) := by
  rfl

lemma pauliZVec_def {n : ℕ} (g : pauliQubitGroup n) (i : Fin n) :
    pauliZVec g i = boolToZMod2 (pauliZBits g i) := by
  rfl

@[simp]
lemma pauliPhaseIdx_mk {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliPhaseIdx ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ = k := by
  simp [pauliPhaseIdx]

@[simp]
lemma pauliXBits_mk {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliXBits ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ = x := by
  simp [pauliXBits]

@[simp]
lemma pauliZBits_mk {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliZBits ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ = z := by
  simp [pauliZBits]

@[simp]
lemma pauliXVec_mk {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) (i : Fin n) :
    pauliXVec ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ i =
      boolToZMod2 (x i) := by
  simp [pauliXVec]

@[simp]
lemma pauliZVec_mk {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) (i : Fin n) :
    pauliZVec ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ i =
      boolToZMod2 (z i) := by
  simp [pauliZVec]

@[simp]
lemma pauliXVec_one {n : ℕ} : pauliXVec (1 : pauliQubitGroup n) = 0 := by
  ext i
  have h1 : (1 : pauliQubitGroup n) =
      ⟨pauliNUnitary 0 (fun _ ↦ false) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ :=
    Subtype.ext pauliNUnitary_zero_false_false.symm
  rw [h1, pauliXVec_mk, boolToZMod2_false, Pi.zero_apply]

@[simp]
lemma pauliZVec_one {n : ℕ} : pauliZVec (1 : pauliQubitGroup n) = 0 := by
  ext i
  have h1 : (1 : pauliQubitGroup n) =
      ⟨pauliNUnitary 0 (fun _ ↦ false) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ :=
    Subtype.ext pauliNUnitary_zero_false_false.symm
  rw [h1, pauliZVec_mk, boolToZMod2_false, Pi.zero_apply]

@[simp]
lemma pauliXVec_mul {n : ℕ} (g₁ g₂ : pauliQubitGroup n) :
    pauliXVec (g₁ * g₂) = pauliXVec g₁ + pauliXVec g₂ := by
  obtain ⟨k₁, x₁, z₁, hg₁⟩ := mem_pauliQubitGroup_iff.mp g₁.2
  obtain ⟨k₂, x₂, z₂, hg₂⟩ := mem_pauliQubitGroup_iff.mp g₂.2
  have h₁ : g₁ = ⟨pauliNUnitary k₁ x₁ z₁, pauliNUnitary_mem_pauliQubitGroup k₁ x₁ z₁⟩ :=
    Subtype.ext hg₁
  have h₂ : g₂ = ⟨pauliNUnitary k₂ x₂ z₂, pauliNUnitary_mem_pauliQubitGroup k₂ x₂ z₂⟩ :=
    Subtype.ext hg₂
  subst h₁ h₂
  ext i
  have hmul :
      (⟨pauliNUnitary k₁ x₁ z₁, pauliNUnitary_mem_pauliQubitGroup k₁ x₁ z₁⟩ :
        pauliQubitGroup n) *
      ⟨pauliNUnitary k₂ x₂ z₂, pauliNUnitary_mem_pauliQubitGroup k₂ x₂ z₂⟩ =
      ⟨pauliNUnitary (k₁ + k₂ + ∑ j : Fin n, pauliMulPhase (x₁ j) (z₁ j) (x₂ j) (z₂ j))
        (fun j ↦ xor (x₁ j) (x₂ j)) (fun j ↦ xor (z₁ j) (z₂ j)),
        pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ :=
    Subtype.ext (pauliNUnitary_mul k₁ k₂ x₁ z₁ x₂ z₂)
  rw [hmul, pauliXVec_mk, boolToZMod2_xor, Pi.add_apply, pauliXVec_mk, pauliXVec_mk]

@[simp]
lemma pauliZVec_mul {n : ℕ} (g₁ g₂ : pauliQubitGroup n) :
    pauliZVec (g₁ * g₂) = pauliZVec g₁ + pauliZVec g₂ := by
  obtain ⟨k₁, x₁, z₁, hg₁⟩ := mem_pauliQubitGroup_iff.mp g₁.2
  obtain ⟨k₂, x₂, z₂, hg₂⟩ := mem_pauliQubitGroup_iff.mp g₂.2
  have h₁ : g₁ = ⟨pauliNUnitary k₁ x₁ z₁, pauliNUnitary_mem_pauliQubitGroup k₁ x₁ z₁⟩ :=
    Subtype.ext hg₁
  have h₂ : g₂ = ⟨pauliNUnitary k₂ x₂ z₂, pauliNUnitary_mem_pauliQubitGroup k₂ x₂ z₂⟩ :=
    Subtype.ext hg₂
  subst h₁ h₂
  ext i
  have hmul :
      (⟨pauliNUnitary k₁ x₁ z₁, pauliNUnitary_mem_pauliQubitGroup k₁ x₁ z₁⟩ :
        pauliQubitGroup n) *
      ⟨pauliNUnitary k₂ x₂ z₂, pauliNUnitary_mem_pauliQubitGroup k₂ x₂ z₂⟩ =
      ⟨pauliNUnitary (k₁ + k₂ + ∑ j : Fin n, pauliMulPhase (x₁ j) (z₁ j) (x₂ j) (z₂ j))
        (fun j ↦ xor (x₁ j) (x₂ j)) (fun j ↦ xor (z₁ j) (z₂ j)),
        pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ :=
    Subtype.ext (pauliNUnitary_mul k₁ k₂ x₁ z₁ x₂ z₂)
  rw [hmul, pauliZVec_mk, boolToZMod2_xor, Pi.add_apply, pauliZVec_mk, pauliZVec_mk]

/-- Multi-qubit $X^U$ operator bundled as an element of `pauliQubitGroup n`. -/
noncomputable def pauliXProdPauli {n : ℕ} (u : Fin n → ZMod 2) : pauliQubitGroup n :=
  ⟨pauliNUnitary 0 (fun i ↦ decide (u i ≠ 0)) (fun _ ↦ false),
    pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩

/-- Multi-qubit $Z^V$ operator bundled as an element of `pauliQubitGroup n`. -/
noncomputable def pauliZProdPauli {n : ℕ} (v : Fin n → ZMod 2) : pauliQubitGroup n :=
  ⟨pauliNUnitary 0 (fun _ ↦ false) (fun i ↦ decide (v i ≠ 0)),
    pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩

lemma pauliXProdPauli_def {n : ℕ} (u : Fin n → ZMod 2) :
    pauliXProdPauli u = ⟨pauliNUnitary 0 (fun i ↦ decide (u i ≠ 0)) (fun _ ↦ false),
      pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ := by
  rfl

lemma pauliZProdPauli_def {n : ℕ} (v : Fin n → ZMod 2) :
    pauliZProdPauli v = ⟨pauliNUnitary 0 (fun _ ↦ false) (fun i ↦ decide (v i ≠ 0)),
      pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ := by
  rfl

@[simp]
lemma pauliXVec_pauliXProdPauli {n : ℕ} (u : Fin n → ZMod 2) :
    pauliXVec (pauliXProdPauli u) = u := by
  ext i
  simp [pauliXProdPauli_def]

@[simp]
lemma pauliZVec_pauliXProdPauli {n : ℕ} (u : Fin n → ZMod 2) :
    pauliZVec (pauliXProdPauli u) = 0 := by
  ext i
  simp [pauliXProdPauli_def]

@[simp]
lemma pauliXVec_pauliZProdPauli {n : ℕ} (v : Fin n → ZMod 2) :
    pauliXVec (pauliZProdPauli v) = 0 := by
  ext i
  simp [pauliZProdPauli_def]

@[simp]
lemma pauliZVec_pauliZProdPauli {n : ℕ} (v : Fin n → ZMod 2) :
    pauliZVec (pauliZProdPauli v) = v := by
  ext i
  simp [pauliZProdPauli_def]

/-- Site-$i$ Pauli-$X_i$ element inside `pauliQubitGroup n`. -/
noncomputable def siteXPauli {n : ℕ} (i : Fin n) : pauliQubitGroup n :=
  ⟨pauliSiteX i, pauliSiteX_mem_pauliQubitGroup i⟩

/-- Site-$i$ Pauli-$Y_i$ element inside `pauliQubitGroup n`. -/
noncomputable def siteYPauli {n : ℕ} (i : Fin n) : pauliQubitGroup n :=
  ⟨pauliSiteY i, pauliSiteY_mem_pauliQubitGroup i⟩

/-- Site-$i$ Pauli-$Z_i$ element inside `pauliQubitGroup n`. -/
noncomputable def siteZPauli {n : ℕ} (i : Fin n) : pauliQubitGroup n :=
  ⟨pauliSiteZ i, pauliSiteZ_mem_pauliQubitGroup i⟩

lemma siteXPauli_def {n : ℕ} (i : Fin n) :
    siteXPauli i = ⟨pauliSiteX i, pauliSiteX_mem_pauliQubitGroup i⟩ := by
  rfl

lemma siteYPauli_def {n : ℕ} (i : Fin n) :
    siteYPauli i = ⟨pauliSiteY i, pauliSiteY_mem_pauliQubitGroup i⟩ := by
  rfl

lemma siteZPauli_def {n : ℕ} (i : Fin n) :
    siteZPauli i = ⟨pauliSiteZ i, pauliSiteZ_mem_pauliQubitGroup i⟩ := by
  rfl

@[simp]
lemma pauliOp_siteXPauli {n : ℕ} (i : Fin n) : pauliOp (siteXPauli i) = pauliXOp i :=
  toEuclideanLin_pauliSiteX i

@[simp]
lemma pauliOp_siteYPauli {n : ℕ} (i : Fin n) : pauliOp (siteYPauli i) = pauliYOp i :=
  toEuclideanLin_pauliSiteY i

@[simp]
lemma pauliOp_siteZPauli {n : ℕ} (i : Fin n) : pauliOp (siteZPauli i) = pauliZOp i :=
  toEuclideanLin_pauliSiteZ i

/-! ### 2. Graph Adjacency Matrix, Stabilizer Group $S$, and Graph State $|\psi\rangle$ -/

/-- Binary adjacency matrix $M \in \mathrm{Mat}_{n \times n}(\mathbb{F}_2)$ of a simple graph $G$
on $n$ vertices. -/
noncomputable def graphAdjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) (ZMod 2) := by
  classical
  exact G.adjMatrix (ZMod 2)

lemma graphAdjMatrix_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    graphAdjMatrix G i j = if G.Adj i j then 1 else 0 := by
  classical
  simp only [graphAdjMatrix, SimpleGraph.adjMatrix_apply]
  split_ifs <;> rfl

lemma graphAdjMatrix_eq_one_iff {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    graphAdjMatrix G i j = 1 ↔ G.Adj i j := by
  classical
  simp [graphAdjMatrix]

lemma graphAdjMatrix_eq_zero_iff {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    graphAdjMatrix G i j = 0 ↔ ¬ G.Adj i j := by
  classical
  simp [graphAdjMatrix]

@[simp]
lemma graphAdjMatrix_diag {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    graphAdjMatrix G i i = 0 := by
  rw [graphAdjMatrix_eq_zero_iff]
  exact G.loopless.irrefl i

@[simp]
lemma graphAdjMatrix_transpose {n : ℕ} (G : SimpleGraph (Fin n)) :
    (graphAdjMatrix G)ᵀ = graphAdjMatrix G := by
  classical
  simp [graphAdjMatrix]

lemma graphAdjMatrix_symm {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    graphAdjMatrix G i j = graphAdjMatrix G j i :=
  congr_arg (fun M : Matrix (Fin n) (Fin n) (ZMod 2) ↦ M j i) (graphAdjMatrix_transpose G)

/-- The $i$-th row $r_i \in \mathbb{F}_2^n$ of the adjacency matrix $M$ of $G$. -/
noncomputable def graphNeighborVec {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    Fin n → ZMod 2 :=
  (graphAdjMatrix G).row i

@[simp, grind =]
lemma graphNeighborVec_apply {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    graphNeighborVec G i j = graphAdjMatrix G i j := by
  rfl

lemma graphNeighborVec_self {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    graphNeighborVec G i i = 0 :=
  graphAdjMatrix_diag G i

/-- The $i$-th standard-form graph stabilizer generator $s_i = X_i Z^{r_i} \in \mathcal{G}_n$. -/
noncomputable def stabGenPauli {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    pauliQubitGroup n :=
  siteXPauli i * pauliZProdPauli (graphNeighborVec G i)

lemma stabGenPauli_def {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    stabGenPauli G i = siteXPauli i * pauliZProdPauli (graphNeighborVec G i) := by
  rfl

/-- Linear operator $s_i = X_i Z^{r_i}$ on `QubitSpace n` induced by `stabGenPauli G i`. -/
noncomputable def stabGen {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  pauliOp (stabGenPauli G i)

lemma stabGen_def {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    stabGen G i = pauliOp (stabGenPauli G i) := by
  rfl

/-- Stabilizer subgroup $S = \langle s_1, \dots, s_n \rangle \le \mathcal{G}_n$ of a graph $G$. -/
noncomputable def stabSubgroup {n : ℕ} (G : SimpleGraph (Fin n)) :
    Subgroup (pauliQubitGroup n) :=
  Subgroup.closure (Set.range (stabGenPauli G))

lemma stabSubgroup_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    stabSubgroup G = Subgroup.closure (Set.range (stabGenPauli G)) := by
  rfl

lemma stabGenPauli_mem_stabSubgroup {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    stabGenPauli G i ∈ stabSubgroup G :=
  Subgroup.subset_closure ⟨i, rfl⟩

/-- Ordered stabilizer word $\mathcal{S}^V = s_1^{v_1} \cdots s_n^{v_n} \in \mathcal{G}_n$
indexed by $V \in \mathbb{F}_2^n$. -/
noncomputable def stabElemPauli {n : ℕ} (G : SimpleGraph (Fin n)) (V : Fin n → ZMod 2) :
    pauliQubitGroup n :=
  ((List.finRange n).map fun i ↦ stabGenPauli G i ^ (V i).val).prod

lemma stabElemPauli_def {n : ℕ} (G : SimpleGraph (Fin n)) (V : Fin n → ZMod 2) :
    stabElemPauli G V = ((List.finRange n).map fun i ↦ stabGenPauli G i ^ (V i).val).prod := by
  rfl

lemma stabElemPauli_mem_stabSubgroup {n : ℕ} (G : SimpleGraph (Fin n)) (V : Fin n → ZMod 2) :
    stabElemPauli G V ∈ stabSubgroup G := by
  rw [stabElemPauli_def]
  refine Subgroup.list_prod_mem _ ?_
  intro g hg
  rw [List.mem_map] at hg
  obtain ⟨i, _, rfl⟩ := hg
  exact pow_mem (stabGenPauli_mem_stabSubgroup G i) _

/-- Linear operator $\mathcal{S}^V = s_1^{v_1} \cdots s_n^{v_n}$ on `QubitSpace n`. -/
noncomputable def stabElem {n : ℕ} (G : SimpleGraph (Fin n)) (V : Fin n → ZMod 2) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  pauliOp (stabElemPauli G V)

lemma stabElem_def {n : ℕ} (G : SimpleGraph (Fin n)) (V : Fin n → ZMod 2) :
    stabElem G V = pauliOp (stabElemPauli G V) := by
  rfl

@[simp]
lemma stabElemPauli_zero {n : ℕ} (G : SimpleGraph (Fin n)) :
    stabElemPauli G 0 = 1 := by
  rw [stabElemPauli_def]
  refine List.prod_eq_one ?_
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  simp

@[simp]
lemma stabElem_zero {n : ℕ} (G : SimpleGraph (Fin n)) :
    stabElem G 0 = 1 := by
  rw [stabElem_def, stabElemPauli_zero, pauliOp_one]

/-- Induced-edge parity $\sum_{i < j,\, x_i = x_j = 1} M_{ij} \in \mathbb{F}_2$ of a computational
basis bitstring $x : \mathrm{Fin}\,n \to \mathrm{Bool}$ in the graph $G$. -/
noncomputable def graphEdgeParity {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Bool) : ZMod 2 :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j ∧ x i = true ∧ x j = true then graphAdjMatrix G i j else 0

lemma graphEdgeParity_def {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Bool) :
    graphEdgeParity G x =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ x i = true ∧ x j = true then graphAdjMatrix G i j else 0 := by
  rfl

/-- Canonical normalized $n$-qubit graph state
$|\psi_G\rangle = 2^{-n/2} \sum_{x \in \{0,1\}^n} (-1)^{q_G(x)} |x\rangle$ in `QubitSpace n`
stabilized by $S = \langle s_1, \dots, s_n \rangle$. -/
noncomputable def graphState {n : ℕ} (G : SimpleGraph (Fin n)) : QubitSpace n :=
  WithLp.toLp 2 fun x ↦
    ((((Real.sqrt 2)⁻¹ ^ n * zmodSign (graphEdgeParity G x) : ℝ) : ℂ))

lemma graphState_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphState G = WithLp.toLp 2 fun x ↦
      ((((Real.sqrt 2)⁻¹ ^ n * zmodSign (graphEdgeParity G x) : ℝ) : ℂ)) := by
  rfl

@[simp, grind =]
lemma graphState_apply {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Bool) :
    (graphState G).ofLp x =
      ((((Real.sqrt 2)⁻¹ ^ n * zmodSign (graphEdgeParity G x) : ℝ) : ℂ)) := by
  rfl

/-- Centralizer subgroup $N_S(X) = \{g \in S \mid \forall x \in X,\, g x = x g\} \le \mathcal{G}_n$
of a subset $X \subseteq \mathcal{G}_n$ inside the stabilizer subgroup $S$ (denoted $N_S(X)$ and
referred to in the quantum error-correction literature as the normalizer of $X$ in $S$). -/
noncomputable def stabCentralizer {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Set (pauliQubitGroup n)) : Subgroup (pauliQubitGroup n) where
  carrier := {g | g ∈ stabSubgroup G ∧ ∀ x ∈ X, Commute g x}
  mul_mem' hg₁ hg₂ := ⟨mul_mem hg₁.1 hg₂.1, fun x hx ↦ Commute.mul_left (hg₁.2 x hx) (hg₂.2 x hx)⟩
  one_mem' := ⟨one_mem _, fun _ _ ↦ Commute.one_left _⟩
  inv_mem' hg := ⟨inv_mem hg.1, fun x hx ↦ (hg.2 x hx).inv_left⟩

@[simp, grind =]
lemma mem_stabCentralizer_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Set (pauliQubitGroup n)) (g : pauliQubitGroup n) :
    g ∈ stabCentralizer G X ↔ g ∈ stabSubgroup G ∧ ∀ x ∈ X, Commute g x := by
  rfl

end Papers.arxiv_1206_1566

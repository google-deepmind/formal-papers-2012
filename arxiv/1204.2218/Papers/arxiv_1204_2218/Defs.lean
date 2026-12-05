module

public import Papers.arxiv_1204_2218.PauliOperators

/-!
# Core Definitions for Nonbinary CWS Codes, Union Codes, Projectors, and Error Detection

This module defines the fundamental mathematical structures and operators for nonbinary
codeword-stabilized (CWS) quantum codes and quantum union codes over $\mathrm{ZMod}\,d$:
1. The symplectic Clifford map $\mathrm{Cl}_S(\alpha Z^v X^u) = \sum_{l=1}^n (v_l r_l - u_l t_l)$
   (`cliffordMap`, `deco5Eng.tex` Eq. (1)) and the CWS code structure (`CWSCode`) with its
   stabilizer generators $g_k$, word operators $w_l$, orthonormal basis $\{w_l |S\rangle\}$,
   classical code $C = \{c_l\}$, and code subspace $Q \le \mathcal{H}_{d,n}$.
2. Knill–Laflamme error-detection, error-correction, degeneracy, nondegeneracy, and degeneracy-class
   predicates (`DetectsError`, `CorrectsPair`, `CorrectsErrors`, `IsNondegenerateError`,
   `IsDegenerateError`, `SameDegeneracyClass`).
3. General quantum union codes (`UnionCode`), stabilizer subspaces (`stabilizedSubspace`), USt
   subspaces (`ustSubspace`), error-orbit subspaces (`errorOrbitSubspace`), nondegenerate
   complements $\mathcal{E}_{\overline{D}}$ (`nondegenerateComplement`), and finite commutative
   Pauli error subgroups (`AbelianPauliSubgroup`).
4. Orthogonal subspace projectors $P_Q$ (`projectorOfSubspace`), binary measurement operators
   $M_Q = 2P_Q - I$ (`measurementOp`), conjunction measurement operators $M_1 \wedge M_2$
   (`conjMeasurementOp`, `measConj`), subspace symmetric differences $A \triangle B$
   (`symmDiffSubspace`), and symmetric-difference measurement operators $M_1 \boxplus M_2$
   (`symmDiffMeasurementOp`).

## Main declarations

- `Papers.arxiv_1204_2218.cliffordMap`: symplectic map $\mathrm{Cl}_S(E)$ from Pauli exponent
  pairs to classical vectors in $\mathrm{Fin}\,m \to \mathrm{ZMod}\,d$.
- `Papers.arxiv_1204_2218.CWSCode`: $((n, K))_d$ nonbinary CWS quantum code structure.
- `Papers.arxiv_1204_2218.DetectsError`, `Papers.arxiv_1204_2218.CorrectsErrors`:
  Knill–Laflamme quantum error detection and correction conditions.
- `Papers.arxiv_1204_2218.UnionCode`: orthogonal direct-sum quantum union code structure.
- `Papers.arxiv_1204_2218.AbelianPauliSubgroup`: finite commutative subgroup of $G_d^n$.
- `Papers.arxiv_1204_2218.stabilizedSubspace`, `Papers.arxiv_1204_2218.ustSubspace`,
  `Papers.arxiv_1204_2218.errorOrbitSubspace`,
  `Papers.arxiv_1204_2218.nondegenerateComplement`: code subspaces and nondegenerate error
  complement $\mathcal{E}_{\overline{D}}$.
- `Papers.arxiv_1204_2218.IsStabilizerCode`,
  `Papers.arxiv_1204_2218.IsUStDecomposition`, `Papers.arxiv_1204_2218.IsUStCode`:
  stabilizer-code and Union-Stabilizer (USt) code predicates (`deco5Eng.tex` Section III).
- `Papers.arxiv_1204_2218.projectorOfSubspace`, `Papers.arxiv_1204_2218.measurementOp`,
  `Papers.arxiv_1204_2218.conjMeasurementOp`, `Papers.arxiv_1204_2218.symmDiffSubspace`,
  `Papers.arxiv_1204_2218.symmDiffMeasurementOp`: union code projectors and measurement
  operators.

## Source correspondence

- `deco5Eng.tex` (`arXiv:1204.2218v1`), Sections 2–5.

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_1204_2218


section CliffordAndCWS

/-- The symplectic map $\mathrm{Cl}_S$ mapping a Pauli operator's exponent pair $(v, u)$ with
respect to an $m \times 2n$ stabilizer generator matrix $[r \mid t]$ to the classical vector
$\sum_{l=1}^n (v_l r_l - u_l t_l) \in (\mathrm{ZMod}\,d)^m$ (`deco5Eng.tex` Eq. (1)). -/
def cliffordMap {d n m : ℕ} (r t : Fin m → Fin n → ZMod d)
    (v u : Fin n → ZMod d) : Fin m → ZMod d :=
  fun k ↦ ∑ l : Fin n, (v l * r k l - u l * t k l)

/-- Unfolding identity for `cliffordMap`. -/
lemma cliffordMap_def {d n m : ℕ} (r t : Fin m → Fin n → ZMod d)
    (v u : Fin n → ZMod d) :
    cliffordMap r t v u = fun k ↦ ∑ l : Fin n, (v l * r k l - u l * t k l) :=
  rfl

/-- Coordinate evaluation of `cliffordMap`. -/
@[simp, grind =]
lemma cliffordMap_apply {d n m : ℕ} (r t : Fin m → Fin n → ZMod d)
    (v u : Fin n → ZMod d) (k : Fin m) :
    cliffordMap r t v u k = ∑ l : Fin n, (v l * r k l - u l * t k l) :=
  rfl

/-- Vanishing of `cliffordMap` at zero exponents. -/
@[simp, grind =]
lemma cliffordMap_zero {d n m : ℕ} (r t : Fin m → Fin n → ZMod d) :
    cliffordMap r t 0 0 = 0 := by
  ext k
  simp [cliffordMap_apply]

/-- Additivity of `cliffordMap` in exponent pairs $(v, u)$. -/
lemma cliffordMap_add {d n m : ℕ} (r t : Fin m → Fin n → ZMod d)
    (v₁ u₁ v₂ u₂ : Fin n → ZMod d) :
    cliffordMap r t (v₁ + v₂) (u₁ + u₂) =
      cliffordMap r t v₁ u₁ + cliffordMap r t v₂ u₂ := by
  ext k
  simp only [cliffordMap_apply, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Negation law for `cliffordMap`. -/
lemma cliffordMap_neg {d n m : ℕ} (r t : Fin m → Fin n → ZMod d)
    (v u : Fin n → ZMod d) :
    cliffordMap r t (-v) (-u) = -cliffordMap r t v u := by
  ext k
  simp only [cliffordMap_apply, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Subtraction law for `cliffordMap`. -/
lemma cliffordMap_sub {d n m : ℕ} (r t : Fin m → Fin n → ZMod d)
    (v₁ u₁ v₂ u₂ : Fin n → ZMod d) :
    cliffordMap r t (v₁ - v₂) (u₁ - u₂) =
      cliffordMap r t v₁ u₁ - cliffordMap r t v₂ u₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, cliffordMap_add, cliffordMap_neg]

/-- Nonbinary $((n, K))_d$ codeword-stabilized (CWS) quantum code specified by an $m \times 2n$
stabilizer generator matrix $[r \mid t]$, a normalized stabilizer state $|S\rangle$ with
$g_k |S\rangle = |S\rangle$ for $g_k = X^{r_k} Z^{t_k}$, and $K$ word operators
$w_l \in G_d^n$ such that $\{w_l |S\rangle\}_{l \in \mathrm{Fin}\,K}$ is orthonormal. -/
@[ext]
structure CWSCode (d n m K : ℕ) [NeZero d] where
  /-- $X$-exponent rows $r_0, \dots, r_{m-1} \in (\mathrm{ZMod}\,d)^n$ of the stabilizer
  generators. -/
  r : Fin m → Fin n → ZMod d
  /-- $Z$-exponent rows $t_0, \dots, t_{m-1} \in (\mathrm{ZMod}\,d)^n$ of the stabilizer
  generators. -/
  t : Fin m → Fin n → ZMod d
  /-- Normalized stabilizer state $|S\rangle \in \mathcal{H}_{d,n}$. -/
  seed : QuditSpace d n
  /-- Unit-norm condition $\||S\rangle\| = 1$. -/
  norm_seed : ‖seed‖ = 1
  /-- Stabilizer condition $g_k |S\rangle = |S\rangle$ where $g_k = X^{r_k} Z^{t_k}$. -/
  seed_stabilized : ∀ k : Fin m, (pauliXVec (r k) * pauliZVec (t k)) seed = seed
  /-- Scalar root-of-unity exponents $j_l \in \mathrm{ZMod}\,d$ of the word operators $w_l$. -/
  wordPhase : Fin K → ZMod d
  /-- $Z$-exponent vectors $v_l \in (\mathrm{ZMod}\,d)^n$ of the word operators $w_l$. -/
  wordZ : Fin K → Fin n → ZMod d
  /-- $X$-exponent vectors $u_l \in (\mathrm{ZMod}\,d)^n$ of the word operators $w_l$. -/
  wordX : Fin K → Fin n → ZMod d
  /-- Orthonormality of the code basis $\{w_l |S\rangle\}_{l \in \mathrm{Fin}\,K}$. -/
  orthonormal_codeword :
    Orthonormal ℂ (fun l : Fin K ↦
      pauliOp (stdPrimitiveRoot d ^ (wordPhase l).val) (wordZ l) (wordX l) seed)

namespace CWSCode

/-- The $k$-th stabilizer generator $g_k = X^{r_k} Z^{t_k}$ of a CWS code. -/
noncomputable def stabilizerGen {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K)
    (k : Fin m) : QuditSpace d n →ₗ[ℂ] QuditSpace d n :=
  pauliXVec (Q.r k) * pauliZVec (Q.t k)

/-- Unfolding identity for `CWSCode.stabilizerGen`. -/
lemma stabilizerGen_def {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) (k : Fin m) :
    Q.stabilizerGen k = pauliXVec (Q.r k) * pauliZVec (Q.t k) :=
  rfl

/-- Each stabilizer generator fixes the seed state: $g_k |S\rangle = |S\rangle$. -/
@[simp, grind =]
lemma stabilizerGen_seed {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) (k : Fin m) :
    Q.stabilizerGen k Q.seed = Q.seed :=
  Q.seed_stabilized k

/-- Every stabilizer generator belongs to the $n$-qudit Pauli group $G_d^n$. -/
lemma isPauliOp_stabilizerGen {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) (k : Fin m) :
    IsPauliOp (Q.stabilizerGen k) := by
  have h1 : IsPauliOp (pauliXVec (Q.r k)) := isPauliOp_pauliXVec (Q.r k)
  have h2 : IsPauliOp (pauliZVec (Q.t k)) := isPauliOp_pauliZVec (Q.t k)
  exact h1.mul h2

/-- Every stabilizer generator is unitary. -/
lemma stabilizerGen_mem_unitary {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) (k : Fin m) :
    Q.stabilizerGen k ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n) :=
  (Q.isPauliOp_stabilizerGen k).mem_unitary

/-- The $l$-th word operator $w_l \in G_d^n$ of a CWS code. -/
noncomputable def wordOp {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) (l : Fin K) :
    QuditSpace d n →ₗ[ℂ] QuditSpace d n :=
  pauliOp (stdPrimitiveRoot d ^ (Q.wordPhase l).val) (Q.wordZ l) (Q.wordX l)

/-- Unfolding identity for `CWSCode.wordOp`. -/
lemma wordOp_def {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) (l : Fin K) :
    Q.wordOp l =
      pauliOp (stdPrimitiveRoot d ^ (Q.wordPhase l).val) (Q.wordZ l) (Q.wordX l) :=
  rfl

/-- Every word operator belongs to the $n$-qudit Pauli group $G_d^n$. -/
lemma isPauliOp_wordOp {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) (l : Fin K) :
    IsPauliOp (Q.wordOp l) :=
  isPauliOp_pauliOp (Q.wordPhase l) (Q.wordZ l) (Q.wordX l)

/-- Every word operator is unitary. -/
lemma wordOp_mem_unitary {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) (l : Fin K) :
    Q.wordOp l ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n) :=
  (Q.isPauliOp_wordOp l).mem_unitary

/-- The $l$-th orthonormal basis codeword $|w_l\rangle = w_l |S\rangle$. -/
noncomputable def codeword {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) (l : Fin K) :
    QuditSpace d n :=
  Q.wordOp l Q.seed

/-- Unfolding identity for `CWSCode.codeword`. -/
lemma codeword_def {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) (l : Fin K) :
    Q.codeword l = Q.wordOp l Q.seed :=
  rfl

/-- Orthonormality of the basis codewords $\{w_l |S\rangle\}$. -/
lemma orthonormal_codewords {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) :
    Orthonormal ℂ Q.codeword :=
  Q.orthonormal_codeword

/-- Inner product between two basis codewords: $\langle w_i | w_j \rangle = \delta_{ij}$. -/
@[simp, grind =]
lemma inner_codeword_eq_ite {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) (i j : Fin K) :
    ⟪Q.codeword i, Q.codeword j⟫_ℂ = if i = j then 1 else 0 :=
  (orthonormal_iff_ite.mp Q.orthonormal_codewords) i j

/-- Classical codeword vector $c_l = \mathrm{Cl}_S(w_l) \in (\mathrm{ZMod}\,d)^m$ associated to
word operator $w_l$. -/
def classicalWord {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) (l : Fin K) :
    Fin m → ZMod d :=
  cliffordMap Q.r Q.t (Q.wordZ l) (Q.wordX l)

/-- Unfolding identity for `CWSCode.classicalWord`. -/
lemma classicalWord_def {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) (l : Fin K) :
    Q.classicalWord l = cliffordMap Q.r Q.t (Q.wordZ l) (Q.wordX l) :=
  rfl

/-- Classical code $C = \{c_l \mid l \in \mathrm{Fin}\,K\} \subseteq (\mathrm{ZMod}\,d)^m$
associated to a CWS quantum code. -/
noncomputable def classicalCode {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) :
    Finset (Fin m → ZMod d) :=
  Finset.univ.image Q.classicalWord

/-- Unfolding identity for `CWSCode.classicalCode`. -/
lemma classicalCode_def {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) :
    Q.classicalCode = Finset.univ.image Q.classicalWord :=
  rfl

/-- Quantum code subspace $Q = \mathrm{span}_{\mathbb{C}}\{w_l |S\rangle\}$ of a CWS code. -/
noncomputable def subspace {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) :
    Submodule ℂ (QuditSpace d n) :=
  Submodule.span ℂ (Set.range Q.codeword)

/-- Unfolding identity for `CWSCode.subspace`. -/
lemma subspace_def {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) :
    Q.subspace = Submodule.span ℂ (Set.range Q.codeword) :=
  rfl

/-- Every basis codeword $w_l |S\rangle$ belongs to the code subspace $Q$. -/
@[simp]
lemma codeword_mem_subspace {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) (l : Fin K) :
    Q.codeword l ∈ Q.subspace :=
  Submodule.subset_span (Set.mem_range_self l)

/-- The normalized seed state $|S\rangle$ of a CWS code is nonzero. -/
lemma seed_ne_zero {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) :
    Q.seed ≠ 0 := by
  intro h0
  have hnorm := Q.norm_seed
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

end CWSCode

end CliffordAndCWS

section ErrorDetectionAndCorrection

/-- Knill–Laflamme error-detection condition on an indexed orthonormal basis $\{|\psi_i\rangle\}$:
$\langle \psi_i | E | \psi_j \rangle = C_E \delta_{ij}$ for a constant $C_E \in \mathbb{C}$. -/
def DetectsErrorOnBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [DecidableEq ι] (ψ : ι → H) (E : H →ₗ[ℂ] H) : Prop :=
  ∃ c : ℂ, ∀ i j : ι, ⟪ψ i, E (ψ j)⟫_ℂ = if i = j then c else 0

/-- Unfolding characterization of `DetectsErrorOnBasis`. -/
@[simp, grind =]
lemma detectsErrorOnBasis_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [DecidableEq ι] (ψ : ι → H) (E : H →ₗ[ℂ] H) :
    DetectsErrorOnBasis ψ E ↔ ∃ c : ℂ, ∀ i j : ι, ⟪ψ i, E (ψ j)⟫_ℂ = if i = j then c else 0 :=
  Iff.rfl

/-- Subspace Knill–Laflamme error-detection condition: there exists $C_E \in \mathbb{C}$ such that
$\langle \psi | E | \phi \rangle = C_E \langle \psi | \phi \rangle$ for all
$|\psi\rangle, |\phi\rangle \in V$. -/
def DetectsError {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : Submodule ℂ H) (E : H →ₗ[ℂ] H) : Prop :=
  ∃ c : ℂ, ∀ ψ φ : V, ⟪(ψ : H), E φ⟫_ℂ = c * ⟪(ψ : H), (φ : H)⟫_ℂ

/-- Unfolding characterization of `DetectsError`. -/
@[simp, grind =]
lemma detectsError_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : Submodule ℂ H) (E : H →ₗ[ℂ] H) :
    DetectsError V E ↔
      ∃ c : ℂ, ∀ ψ φ : V, ⟪(ψ : H), E φ⟫_ℂ = c * ⟪(ψ : H), (φ : H)⟫_ℂ :=
  Iff.rfl

/-- Error-detection condition for a set of errors $\mathcal{E}$ on a subspace $V$. -/
def DetectsErrors {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : Submodule ℂ H) (Eset : Set (H →ₗ[ℂ] H)) : Prop :=
  ∀ E ∈ Eset, DetectsError V E

/-- Unfolding characterization of `DetectsErrors`. -/
@[simp, grind =]
lemma detectsErrors_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : Submodule ℂ H) (Eset : Set (H →ₗ[ℂ] H)) :
    DetectsErrors V Eset ↔ ∀ E ∈ Eset, DetectsError V E :=
  Iff.rfl

/-- Knill–Laflamme pair-correctability condition: $E_1, E_2$ are jointly correctable on $V$ iff
$E_1^\dagger E_2$ is detected on $V$. -/
def CorrectsPair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (V : Submodule ℂ H) (E₁ E₂ : H →ₗ[ℂ] H) : Prop :=
  DetectsError V (LinearMap.adjoint E₁ * E₂)

/-- Unfolding characterization of `CorrectsPair`. -/
@[simp, grind =]
lemma correctsPair_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (V : Submodule ℂ H) (E₁ E₂ : H →ₗ[ℂ] H) :
    CorrectsPair V E₁ E₂ ↔ DetectsError V (LinearMap.adjoint E₁ * E₂) :=
  Iff.rfl

/-- Knill–Laflamme error-correction condition for an error set $\mathcal{E}$ on a subspace $V$. -/
def CorrectsErrors {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (V : Submodule ℂ H) (Eset : Set (H →ₗ[ℂ] H)) : Prop :=
  ∀ E₁ ∈ Eset, ∀ E₂ ∈ Eset, CorrectsPair V E₁ E₂

/-- Unfolding characterization of `CorrectsErrors`. -/
@[simp, grind =]
lemma correctsErrors_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (V : Submodule ℂ H) (Eset : Set (H →ₗ[ℂ] H)) :
    CorrectsErrors V Eset ↔ ∀ E₁ ∈ Eset, ∀ E₂ ∈ Eset, CorrectsPair V E₁ E₂ :=
  Iff.rfl

/-- Predicate asserting that error $E$ is nondegenerate on $V$ (detected with constant
$C_E = 0$). -/
def IsNondegenerateError {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : Submodule ℂ H) (E : H →ₗ[ℂ] H) : Prop :=
  ∀ ψ φ : V, ⟪(ψ : H), E φ⟫_ℂ = 0

/-- Unfolding characterization of `IsNondegenerateError`. -/
@[simp, grind =]
lemma isNondegenerateError_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : Submodule ℂ H) (E : H →ₗ[ℂ] H) :
    IsNondegenerateError V E ↔ ∀ ψ φ : V, ⟪(ψ : H), E φ⟫_ℂ = 0 :=
  Iff.rfl

/-- Every nondegenerate error is automatically detected (with $C_E = 0$). -/
lemma IsNondegenerateError.detectsError {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {V : Submodule ℂ H} {E : H →ₗ[ℂ] H}
    (h : IsNondegenerateError V E) :
    DetectsError V E :=
  ⟨0, fun ψ φ ↦ by simp [h ψ φ]⟩

/-- Predicate asserting that error $E$ is degenerate on $V$ ($C_E \ne 0$). -/
def IsDegenerateError {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : Submodule ℂ H) (E : H →ₗ[ℂ] H) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ ψ φ : V, ⟪(ψ : H), E φ⟫_ℂ = c * ⟪(ψ : H), (φ : H)⟫_ℂ

/-- Unfolding characterization of `IsDegenerateError`. -/
@[simp, grind =]
lemma isDegenerateError_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : Submodule ℂ H) (E : H →ₗ[ℂ] H) :
    IsDegenerateError V E ↔
      ∃ c : ℂ, c ≠ 0 ∧ ∀ ψ φ : V, ⟪(ψ : H), E φ⟫_ℂ = c * ⟪(ψ : H), (φ : H)⟫_ℂ :=
  Iff.rfl

/-- Every degenerate error is detected. -/
lemma IsDegenerateError.detectsError {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {V : Submodule ℂ H} {E : H →ₗ[ℂ] H}
    (h : IsDegenerateError V E) :
    DetectsError V E :=
  ⟨h.choose, h.choose_spec.2⟩

/-- Predicate asserting that two errors $E_1, E_2$ belong to the same degeneracy class on $V$
($C_{E_1 E_2} \ne 0$). -/
def SameDegeneracyClass {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (V : Submodule ℂ H) (E₁ E₂ : H →ₗ[ℂ] H) : Prop :=
  IsDegenerateError V (LinearMap.adjoint E₁ * E₂)

/-- Unfolding characterization of `SameDegeneracyClass`. -/
@[simp, grind =]
lemma sameDegeneracyClass_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (V : Submodule ℂ H) (E₁ E₂ : H →ₗ[ℂ] H) :
    SameDegeneracyClass V E₁ E₂ ↔ IsDegenerateError V (LinearMap.adjoint E₁ * E₂) :=
  Iff.rfl

/-- Nondegenerate complement $\mathcal{E}_{\overline{D}} =
\{E \in \mathcal{E} \mid C_{EF} = 0\;\forall F \in D\}$ of a subset $D \subseteq \mathcal{E}$. -/
def nondegenerateComplement (d n : ℕ) [NeZero d] (V : Submodule ℂ (QuditSpace d n))
    (Eset D : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n)) :
    Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n) :=
  { E ∈ Eset | ∀ F ∈ D, IsNondegenerateError V (LinearMap.adjoint E * F) }

/-- Membership characterization for `nondegenerateComplement`. -/
@[simp, grind =]
lemma mem_nondegenerateComplement_iff (d n : ℕ) [NeZero d]
    (V : Submodule ℂ (QuditSpace d n))
    (Eset D : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (E : QuditSpace d n →ₗ[ℂ] QuditSpace d n) :
    E ∈ nondegenerateComplement d n V Eset D ↔
      E ∈ Eset ∧ ∀ F ∈ D, IsNondegenerateError V (LinearMap.adjoint E * F) :=
  Iff.rfl

end ErrorDetectionAndCorrection

section UnionAndSubspaces

/-- General quantum union code given by an orthogonal family of component code subspaces
$\{C_i\}_{i \in \iota}$ in $\mathcal{H}_{d,n}$. -/
@[ext]
structure UnionCode (d n : ℕ) (ι : Type*) [NeZero d] where
  /-- Component subspaces $C_i \le \mathcal{H}_{d,n}$. -/
  component : ι → Submodule ℂ (QuditSpace d n)
  /-- Pairwise orthogonality $C_i \perp C_j$ for distinct indices $i \ne j$. -/
  pairwise_orthogonal : Pairwise fun i j ↦ component i ⟂ component j

namespace UnionCode

/-- Total code subspace $\mathcal{Q} = \bigoplus_{i \in \iota} C_i$ of a union code. -/
def subspace {d n : ℕ} {ι : Type*} [NeZero d] (Q : UnionCode d n ι) :
    Submodule ℂ (QuditSpace d n) :=
  ⨆ i : ι, Q.component i

/-- Unfolding identity for `UnionCode.subspace`. -/
lemma subspace_def {d n : ℕ} {ι : Type*} [NeZero d] (Q : UnionCode d n ι) :
    Q.subspace = ⨆ i : ι, Q.component i :=
  rfl

/-- Each component subspace $C_i$ is contained in `Q.subspace`. -/
lemma component_le_subspace {d n : ℕ} {ι : Type*} [NeZero d] (Q : UnionCode d n ι) (i : ι) :
    Q.component i ≤ Q.subspace :=
  le_iSup Q.component i

end UnionCode

/-- Subspace stabilized by a set $S$ of operators:
$P(S) = \{\psi \in \mathcal{H}_{d,n} \mid \forall g \in S, g \psi = \psi\}$. -/
def stabilizedSubspace (d n : ℕ)
    (S : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n)) :
    Submodule ℂ (QuditSpace d n) where
  carrier := { ψ | ∀ g ∈ S, g ψ = ψ }
  add_mem' hψ hφ g hg := by rw [map_add, hψ g hg, hφ g hg]
  zero_mem' g _ := map_zero g
  smul_mem' c ψ hψ g hg := by rw [map_smul, hψ g hg]

/-- Membership characterization for `stabilizedSubspace`. -/
@[simp, grind =]
lemma mem_stabilizedSubspace_iff (d n : ℕ)
    (S : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n)) (ψ : QuditSpace d n) :
    ψ ∈ stabilizedSubspace d n S ↔ ∀ g ∈ S, g ψ = ψ :=
  Iff.rfl

/-- Union-stabilizer (USt) subspace $\bigoplus_{t \in T} t Q_0$ associated to a set $T$ of
coset representatives and base subspace $Q_0 \le \mathcal{H}_{d,n}$. -/
def ustSubspace (d n : ℕ)
    (T : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (Q₀ : Submodule ℂ (QuditSpace d n)) : Submodule ℂ (QuditSpace d n) :=
  ⨆ t ∈ T, Q₀.map t

/-- Unfolding identity for `ustSubspace`. -/
lemma ustSubspace_def (d n : ℕ)
    (T : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (Q₀ : Submodule ℂ (QuditSpace d n)) :
    ustSubspace d n T Q₀ = ⨆ t ∈ T, Q₀.map t :=
  rfl

/-- Image subspace $D(Q) = \mathrm{span}_{\mathbb{C}}\{h |\psi\rangle \mid h \in D, |\psi\rangle
\in Q\}$ generated by applying an operator set $D$ to a code subspace $Q$. -/
def errorOrbitSubspace (d n : ℕ)
    (D : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (Q : Submodule ℂ (QuditSpace d n)) : Submodule ℂ (QuditSpace d n) :=
  Submodule.span ℂ { χ | ∃ h ∈ D, ∃ ψ ∈ Q, χ = h ψ }

/-- Unfolding identity for `errorOrbitSubspace`. -/
lemma errorOrbitSubspace_def (d n : ℕ)
    (D : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (Q : Submodule ℂ (QuditSpace d n)) :
    errorOrbitSubspace d n D Q = Submodule.span ℂ { χ | ∃ h ∈ D, ∃ ψ ∈ Q, χ = h ψ } :=
  rfl

/-- Every vector $h |\psi\rangle$ ($h \in D$, $|\psi\rangle \in Q$) belongs to $D(Q)$. -/
lemma apply_mem_errorOrbitSubspace {d n : ℕ}
    {D : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n)}
    {Q : Submodule ℂ (QuditSpace d n)} {h : QuditSpace d n →ₗ[ℂ] QuditSpace d n}
    (hh : h ∈ D) {ψ : QuditSpace d n} (hψ : ψ ∈ Q) :
    h ψ ∈ errorOrbitSubspace d n D Q :=
  Submodule.subset_span ⟨h, hh, ψ, hψ, rfl⟩

/-- Finite commutative subgroup $D$ of $n$-qudit Pauli operators $G_d^n$. -/
@[ext]
structure AbelianPauliSubgroup (d n : ℕ) [NeZero d] where
  /-- Underlying finite set of operators in $D$. -/
  ops : Finset (QuditSpace d n →ₗ[ℂ] QuditSpace d n)
  /-- Closure under identity $I \in D$. -/
  one_mem : (1 : QuditSpace d n →ₗ[ℂ] QuditSpace d n) ∈ ops
  /-- Closure under multiplication $a b \in D$. -/
  mul_mem : ∀ {a b}, a ∈ ops → b ∈ ops → a * b ∈ ops
  /-- Closure under Hilbert-space adjoint $a^\dagger \in D$. -/
  adjoint_mem : ∀ {a}, a ∈ ops → LinearMap.adjoint a ∈ ops
  /-- Membership of all elements in the $n$-qudit Pauli group $G_d^n$. -/
  isPauliOp_mem : ∀ {a}, a ∈ ops → IsPauliOp a
  /-- Pairwise commutativity $a b = b a$ on $D$. -/
  commute_mem : ∀ {a b}, a ∈ ops → b ∈ ops → a * b = b * a

namespace AbelianPauliSubgroup

/-- Membership relation `a ∈ D` for `AbelianPauliSubgroup`. -/
instance instMembershipAbelianPauliSubgroup (d n : ℕ) [NeZero d] :
    Membership (QuditSpace d n →ₗ[ℂ] QuditSpace d n) (AbelianPauliSubgroup d n) where
  mem D a := a ∈ D.ops

/-- Carrier set of an `AbelianPauliSubgroup`. -/
def carrier {d n : ℕ} [NeZero d] (D : AbelianPauliSubgroup d n) :
    Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n) :=
  (D.ops : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))

/-- Unfolding identity for `AbelianPauliSubgroup.carrier`. -/
lemma carrier_def {d n : ℕ} [NeZero d] (D : AbelianPauliSubgroup d n) :
    D.carrier = (D.ops : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n)) :=
  rfl

/-- Membership characterization for `AbelianPauliSubgroup`. -/
@[simp, grind =]
lemma mem_iff {d n : ℕ} [NeZero d] (D : AbelianPauliSubgroup d n)
    (a : QuditSpace d n →ₗ[ℂ] QuditSpace d n) :
    a ∈ D ↔ a ∈ D.ops :=
  Iff.rfl

/-- Membership characterization in `AbelianPauliSubgroup.carrier`. -/
@[simp, grind =]
lemma mem_carrier_iff {d n : ℕ} [NeZero d] (D : AbelianPauliSubgroup d n)
    (a : QuditSpace d n →ₗ[ℂ] QuditSpace d n) :
    a ∈ D.carrier ↔ a ∈ D :=
  Iff.rfl

/-- Every element of $D$ is a Pauli operator in $G_d^n$. -/
lemma isPauliOp {d n : ℕ} [NeZero d] (D : AbelianPauliSubgroup d n)
    {a : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (ha : a ∈ D) :
    IsPauliOp a :=
  D.isPauliOp_mem ha

/-- Every element of $D$ is unitary. -/
lemma mem_unitary {d n : ℕ} [NeZero d] (D : AbelianPauliSubgroup d n)
    {a : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (ha : a ∈ D) :
    a ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n) :=
  (D.isPauliOp ha).mem_unitary

end AbelianPauliSubgroup

/-- Predicate asserting that a subspace $C \le \mathcal{H}_{d,n}$ is a nonbinary stabilizer code,
i.e., a nontrivial subspace equal to the simultaneous $+1$-eigenspace
`stabilizedSubspace d n S.carrier` of a finite abelian Pauli subgroup $S \le G_d^n$
(`deco5Eng.tex` Section II line 98 & Section III line 124). -/
def IsStabilizerCode {d n : ℕ} [NeZero d] (C : Submodule ℂ (QuditSpace d n)) : Prop :=
  C ≠ ⊥ ∧ ∃ S : AbelianPauliSubgroup d n, C = stabilizedSubspace d n S.carrier

/-- Unfolding characterization of `IsStabilizerCode`. -/
@[simp, grind =]
lemma isStabilizerCode_iff {d n : ℕ} [NeZero d] (C : Submodule ℂ (QuditSpace d n)) :
    IsStabilizerCode C ↔
      C ≠ ⊥ ∧ ∃ S : AbelianPauliSubgroup d n, C = stabilizedSubspace d n S.carrier :=
  Iff.rfl

/-- Explicit Union-Stabilizer (USt) decomposition of a code subspace
$\mathcal{Q} \le \mathcal{H}_{d,n}$ with respect to a base stabilizer group $S \le G_d^n$ and
indexed Pauli coset representatives $T : \iota \to (\mathcal{H}_{d,n} \to_{\mathbb{C}}
\mathcal{H}_{d,n})$ (`deco5Eng.tex` Section III, lines 124–130, Eq. (2)): $C = P(S)$ is a
nontrivial stabilizer code, each $T_i \in G_d^n$ is a Pauli operator, distinct coset
representatives satisfy $T_i^\dagger T_j \notin \mathcal{C}_S$, the coset subspaces $T_i C$ are
pairwise orthogonal, and $\mathcal{Q} = \bigoplus_{i \in \iota} T_i C$. -/
def IsUStDecomposition {d n : ℕ} {ι : Type*} [NeZero d]
    (S : AbelianPauliSubgroup d n)
    (T : ι → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (Q : Submodule ℂ (QuditSpace d n)) : Prop :=
  stabilizedSubspace d n S.carrier ≠ ⊥ ∧
    (∀ i : ι, IsPauliOp (T i)) ∧
    (Pairwise fun i j : ι ↦
      ∃ s ∈ S, s * (LinearMap.adjoint (T i) * T j) ≠ (LinearMap.adjoint (T i) * T j) * s) ∧
    (Pairwise fun i j : ι ↦
      (stabilizedSubspace d n S.carrier).map (T i) ⟂
        (stabilizedSubspace d n S.carrier).map (T j)) ∧
    Q = ⨆ i : ι, (stabilizedSubspace d n S.carrier).map (T i)

/-- Unfolding characterization of `IsUStDecomposition`. -/
@[simp, grind =]
lemma isUStDecomposition_iff {d n : ℕ} {ι : Type*} [NeZero d]
    (S : AbelianPauliSubgroup d n)
    (T : ι → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (Q : Submodule ℂ (QuditSpace d n)) :
    IsUStDecomposition S T Q ↔
      stabilizedSubspace d n S.carrier ≠ ⊥ ∧
        (∀ i : ι, IsPauliOp (T i)) ∧
        (Pairwise fun i j : ι ↦
          ∃ s ∈ S, s * (LinearMap.adjoint (T i) * T j) ≠ (LinearMap.adjoint (T i) * T j) * s) ∧
        (Pairwise fun i j : ι ↦
          (stabilizedSubspace d n S.carrier).map (T i) ⟂
            (stabilizedSubspace d n S.carrier).map (T j)) ∧
        Q = ⨆ i : ι, (stabilizedSubspace d n S.carrier).map (T i) :=
  Iff.rfl

/-- Predicate asserting that a subspace $\mathcal{Q} \le \mathcal{H}_{d,n}$ is a Union-Stabilizer
(USt) code (`deco5Eng.tex` Section III, lines 124–130, Eq. (2)), i.e., admits a finite USt
decomposition $\bigoplus_{i \in \mathrm{Fin}\,K} T_i P(S)$ over a stabilizer code $C = P(S)$ and a
Pauli transversal subset $\{T_i\}_{i \in \mathrm{Fin}\,K}$ modulo the centralizer of $S$. -/
def IsUStCode {d n : ℕ} [NeZero d] (Q : Submodule ℂ (QuditSpace d n)) : Prop :=
  ∃ (K : ℕ) (S : AbelianPauliSubgroup d n)
    (T : Fin K → QuditSpace d n →ₗ[ℂ] QuditSpace d n),
    IsUStDecomposition S T Q

/-- Unfolding characterization of `IsUStCode`. -/
@[simp, grind =]
lemma isUStCode_iff {d n : ℕ} [NeZero d] (Q : Submodule ℂ (QuditSpace d n)) :
    IsUStCode Q ↔
      ∃ (K : ℕ) (S : AbelianPauliSubgroup d n)
        (T : Fin K → QuditSpace d n →ₗ[ℂ] QuditSpace d n),
        IsUStDecomposition S T Q :=
  Iff.rfl

end UnionAndSubspaces

section ProjectorsAndMeasurements

/-- Orthogonal projector $P_V : \mathcal{H}_{d,n} \to \mathcal{H}_{d,n}$ onto a subspace
$V \le \mathcal{H}_{d,n}$. -/
noncomputable def projectorOfSubspace {d n : ℕ} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n)) :
    QuditSpace d n →L[ℂ] QuditSpace d n :=
  V.starProjection

/-- Unfolding identity for `projectorOfSubspace`. -/
lemma projectorOfSubspace_def {d n : ℕ} [NeZero d] (V : Submodule ℂ (QuditSpace d n)) :
    projectorOfSubspace V = V.starProjection :=
  rfl

/-- Binary measurement operator $M_V = 2P_V - I$ associated to a code subspace
$V \le \mathcal{H}_{d,n}$. -/
noncomputable def measurementOp {d n : ℕ} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n)) :
    QuditSpace d n →L[ℂ] QuditSpace d n :=
  (2 : ℂ) • projectorOfSubspace V - 1

/-- Unfolding identity for `measurementOp`. -/
lemma measurementOp_def {d n : ℕ} [NeZero d] (V : Submodule ℂ (QuditSpace d n)) :
    measurementOp V = (2 : ℂ) • projectorOfSubspace V - 1 :=
  rfl

/-- Conjunction measurement operator $M_1 \wedge M_2 = 2 P_1 P_2 - I$ for two commuting
projectors $P_1, P_2$. -/
def conjMeasurementOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P₁ P₂ : H →L[ℂ] H) : H →L[ℂ] H :=
  (2 : ℂ) • (P₁ * P₂) - 1

/-- Unfolding identity for `conjMeasurementOp`. -/
lemma conjMeasurementOp_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P₁ P₂ : H →L[ℂ] H) :
    conjMeasurementOp P₁ P₂ = (2 : ℂ) • (P₁ * P₂) - 1 :=
  rfl

/-- Conjunction operation $M_1 \wedge M_2 = 2 \left(\frac{M_1 + I}{2}\right)
\left(\frac{M_2 + I}{2}\right) - I$ directly on binary measurement operators $M_1, M_2$. -/
noncomputable def measConj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M₁ M₂ : H →L[ℂ] H) : H →L[ℂ] H :=
  (2 : ℂ) • (((1 / 2 : ℂ) • (M₁ + 1)) * ((1 / 2 : ℂ) • (M₂ + 1))) - 1

/-- Unfolding identity for `measConj`. -/
lemma measConj_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M₁ M₂ : H →L[ℂ] H) :
    measConj M₁ M₂ = (2 : ℂ) • (((1 / 2 : ℂ) • (M₁ + 1)) * ((1 / 2 : ℂ) • (M₂ + 1))) - 1 :=
  rfl

/-- Symmetric difference of two subspaces $A \triangle B = (A \cap B^\perp) \oplus
(A^\perp \cap B)$. -/
noncomputable def symmDiffSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A B : Submodule ℂ H) : Submodule ℂ H :=
  (A ⊓ Bᗮ) ⊔ (Aᗮ ⊓ B)

/-- Unfolding identity for `symmDiffSubspace`. -/
lemma symmDiffSubspace_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : Submodule ℂ H) :
    symmDiffSubspace A B = (A ⊓ Bᗮ) ⊔ (Aᗮ ⊓ B) :=
  rfl

/-- Symmetric-difference operation $M_1 \boxplus M_2 = -M_1 M_2$ on commuting measurement
operators $M_1, M_2$. -/
noncomputable def symmDiffMeasurementOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M₁ M₂ : H →L[ℂ] H) : H →L[ℂ] H :=
  -(M₁ * M₂)

/-- Unfolding identity for `symmDiffMeasurementOp`. -/
lemma symmDiffMeasurementOp_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M₁ M₂ : H →L[ℂ] H) :
    symmDiffMeasurementOp M₁ M₂ = -(M₁ * M₂) :=
  rfl

end ProjectorsAndMeasurements

end Papers.arxiv_1204_2218

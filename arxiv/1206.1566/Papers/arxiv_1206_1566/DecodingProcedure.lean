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

public import Papers.arxiv_1206_1566.DecodingObservables

import Mathlib.Data.Set.Card

/-!
# Procedure 1: Hybrid Pauli and Type-4 Decoding Protocol for CWS Codes

This module formalizes **Procedure 1** (`\label{procedure1}`, Section 3, lines 370–391) of Douglas
F. G. Santiago, Renato Portugal, and Nolmar Melo, *"Non-Pauli Observables for CWS Codes"*
(`arXiv:1206.1566v1`):

1. **Step 1 (`IsCodeCentralizerBasis`)**: Independent generators $\mathcal{S}^{O_1}, \dots,
   \mathcal{S}^{O_r}$ of $N_S(W)$ obtained from an $\mathbb{F}_2$-basis $O_1, \dots, O_r$ of
   $\ker(C)$, generating $N_S(W)$ with $|N_S(W)| = 2^r$.
2. **Step 2 (`pauliSyndrome`, `pauliSyndromeSign`, `pauliSyndromeFiber`)**: Measuring the
   commuting Pauli generators $\mathcal{S}^{O_k}$ on any corrupted logical state $E |\varphi\rangle$
   ($|\varphi\rangle \in \mathcal{C}$) yields simultaneous $\pm 1$ eigenvalues
   $(-1)^{\langle \mathrm{Cl}_S(E), O_k \rangle}$ without distorting $|\varphi\rangle$, partitioning
   $\mathcal{E}$ into undetected/unseparated syndrome fibers $\mathcal{E}'$.
3. **Step 3 (`DecodingTree`, `Procedure1Scheme`)**: Recursive splitting of each fiber
   $\mathcal{E}'$ via Corollary-1 type-4 observables $\mathcal{S}^V \mathcal{S}^{(V_1, V_2)}$ with
   $\mathcal{S}^{V_1}, \mathcal{S}^{V_2} \in N_S(\mathcal{E}')$ and $C V = p$, including finite
   termination (`exists_decodingTree_of_step3b`), two-element fiber splitting (`DecodingTree.ofPair`
   supporting observable reuse across fibers, line 391), pairwise quantum distinguishability on
   every nonzero logical state $|\varphi\rangle \in \mathcal{C}$, and exact recovery via $E^{-1}$.

## Main declarations

- `Papers.arxiv_1206_1566.IsCodeCentralizerBasis`,
  `Papers.arxiv_1206_1566.stabCentralizer_eq_closure_of_isCodeCentralizerBasis`,
  `Papers.arxiv_1206_1566.equivCodeCentralizerOfBasis`: Step 1 of Procedure 1.
- `Papers.arxiv_1206_1566.pauliSyndrome`, `Papers.arxiv_1206_1566.pauliSyndromeSign`,
  `Papers.arxiv_1206_1566.pauliSyndromeFiber`,
  `Papers.arxiv_1206_1566.stabElem_pauliOp_of_mem_codespace`: Step 2 of Procedure 1.
- `Papers.arxiv_1206_1566.posEigenSplit`, `Papers.arxiv_1206_1566.negEigenSplit`,
  `Papers.arxiv_1206_1566.DecodingTree`, `Papers.arxiv_1206_1566.exists_decodingTree_of_step3b`,
  `Papers.arxiv_1206_1566.Procedure1Scheme`,
  `Papers.arxiv_1206_1566.Procedure1Scheme.distinguishes_errors_on_codespace`: Step 3 of
  Procedure 1 and end-to-end quantum decoding soundness.

## Source correspondence

- `cws-arxiv.tex` (`arXiv:1206.1566v1`):
  - Section 3, Procedure 1 (`\label{procedure1}`, lines 370–382) and lines 384–391.

## Formalization Notes

None in Section 3 (Procedure 1).
-/

public section

namespace Papers.arxiv_1206_1566

open Matrix Finset QuantumInformation
open scoped InnerProductSpace

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-! ### 1. Step 1 of Procedure 1: Basis of $\ker(C)$ and Independent Generators of $N_S(W)$ -/

/-- Step 1 of Procedure 1 (lines 373, 384–388): $O_1, \dots, O_r \in \mathbb{F}_2^n$ form an
$\mathbb{F}_2$-basis of $\ker(C) = \{v \in \mathbb{F}_2^n \mid C v = 0\}$. -/
def IsCodeCentralizerBasis {n K r : ℕ} (code : StandardCWSCode n K)
    (O : Fin r → Fin n → ZMod 2) : Prop :=
  LinearIndependent (ZMod 2) O ∧
    ∀ v : Fin n → ZMod 2,
      codewordMatrix code *ᵥ v = 0 ↔ v ∈ Submodule.span (ZMod 2) (Set.range O)

lemma isCodeCentralizerBasis_iff {n K r : ℕ} (code : StandardCWSCode n K)
    (O : Fin r → Fin n → ZMod 2) :
    IsCodeCentralizerBasis code O ↔
      LinearIndependent (ZMod 2) O ∧
        ∀ v : Fin n → ZMod 2,
          codewordMatrix code *ᵥ v = 0 ↔ v ∈ Submodule.span (ZMod 2) (Set.range O) := by
  rfl

lemma codewordMatrix_mulVec_of_isCodeCentralizerBasis {n K r : ℕ}
    {code : StandardCWSCode n K} {O : Fin r → Fin n → ZMod 2}
    (hO : IsCodeCentralizerBasis code O) (k : Fin r) :
    codewordMatrix code *ᵥ O k = 0 :=
  (hO.2 (O k)).mpr (Submodule.subset_span ⟨k, rfl⟩)

lemma stabElemPauli_mem_stabCentralizer_of_isCodeCentralizerBasis {n K r : ℕ}
    {code : StandardCWSCode n K} {O : Fin r → Fin n → ZMod 2}
    (hO : IsCodeCentralizerBasis code O) (k : Fin r) :
    stabElemPauli code.graph (O k) ∈ stabCentralizer code.graph (codewordPauliSet code) :=
  (stabElemPauli_mem_stabCentralizer_codewordPauliSet_iff code (O k)).mpr
    (codewordMatrix_mulVec_of_isCodeCentralizerBasis hO k)

/-- Step 1 of Procedure 1 (line 388): If $O_1, \dots, O_r$ is a basis of $\ker(C)$, then
$\{\mathcal{S}^{O_1}, \dots, \mathcal{S}^{O_r}\}$ generates the centralizer $N_S(W)$. -/
theorem stabCentralizer_eq_closure_of_isCodeCentralizerBasis {n K r : ℕ}
    {code : StandardCWSCode n K} {O : Fin r → Fin n → ZMod 2}
    (hO : IsCodeCentralizerBasis code O) :
    stabCentralizer code.graph (codewordPauliSet code) =
      Subgroup.closure (Set.range fun k : Fin r ↦ stabElemPauli code.graph (O k)) := by
  apply le_antisymm
  · intro g hg
    obtain ⟨v, hv, rfl⟩ := (mem_stabCentralizer_codewordPauliSet_iff code g).mp hg
    have hspan : v ∈ Submodule.span (ZMod 2) (Set.range O) := (hO.2 v).mp hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨k, rfl⟩
      exact Subgroup.subset_closure ⟨k, rfl⟩
    · rw [stabElemPauli_zero]
      exact one_mem _
    · intro x y _ _ hx hy
      rw [stabElemPauli_add]
      exact mul_mem hx hy
    · intro a x _ hx
      rcases zmod2_cases a with rfl | rfl
      · simp [one_mem]
      · simpa using hx
  · rw [Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    exact stabElemPauli_mem_stabCentralizer_of_isCodeCentralizerBasis hO k

/-- Step 1 of Procedure 1: Explicit bijection $\mathbb{F}_2^r \simeq N_S(W)$ induced by an
$\mathbb{F}_2$-basis $O_1, \dots, O_r$ of $\ker(C)$, witnessing independence of the generators
$\mathcal{S}^{O_1}, \dots, \mathcal{S}^{O_r}$. -/
noncomputable def equivCodeCentralizerOfBasis {n K r : ℕ}
    {code : StandardCWSCode n K} {O : Fin r → Fin n → ZMod 2}
    (hO : IsCodeCentralizerBasis code O) :
    (Fin r → ZMod 2) ≃ stabCentralizer code.graph (codewordPauliSet code) :=
  (Equiv.ofBijective
    (fun c : Fin r → ZMod 2 ↦
      (⟨∑ k : Fin r, c k • O k,
        (hO.2 _).mpr (Submodule.mem_span_range_iff_exists_fun (ZMod 2) |>.mpr ⟨c, rfl⟩)⟩ :
        {v : Fin n → ZMod 2 // codewordMatrix code *ᵥ v = 0}))
    ⟨fun c₁ c₂ h ↦ by
      have hsub : ∑ k : Fin r, (c₁ k - c₂ k) • O k = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr (Subtype.ext_iff.mp h)
      ext k
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hO.1 _ hsub k),
     fun ⟨v, hv⟩ ↦ by
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp ((hO.2 v).mp hv)
      exact ⟨c, rfl⟩⟩).trans
    { toFun := fun v ↦ ⟨stabElemPauli code.graph v.1,
        (stabElemPauli_mem_stabCentralizer_codewordPauliSet_iff code v.1).mpr v.2⟩
      invFun := fun g ↦ ⟨pauliXVec g.1, by
        have hgS := ((mem_stabCentralizer_iff code.graph _ g.1).mp g.2).1
        obtain ⟨v, hv⟩ := (mem_stabSubgroup_iff code.graph g.1).mp hgS
        have hx : pauliXVec g.1 = v := by rw [hv, pauliXVec_stabElemPauli]
        rw [hx, ← stabElemPauli_mem_stabCentralizer_codewordPauliSet_iff, ← hv]
        exact g.2⟩
      left_inv := fun v ↦ Subtype.ext (pauliXVec_stabElemPauli code.graph v.1)
      right_inv := fun g ↦ by
        apply Subtype.ext
        dsimp only
        have hgS := ((mem_stabCentralizer_iff code.graph _ g.1).mp g.2).1
        obtain ⟨v, hv⟩ := (mem_stabSubgroup_iff code.graph g.1).mp hgS
        rw [hv, pauliXVec_stabElemPauli] }

/-! ### 2. Step 2: Pauli Syndromes, Encoded-State Action, and Fibers $\mathcal{E}'$ -/

/-- Binary syndrome vector $(\langle \mathrm{Cl}_S(E), O_1 \rangle, \dots,
\langle \mathrm{Cl}_S(E), O_r \rangle) \in \mathbb{F}_2^r$ of a Pauli error $E$ with respect to
Pauli generators $\mathcal{S}^{O_1}, \dots, \mathcal{S}^{O_r}$. -/
noncomputable def pauliSyndrome {n r : ℕ} (G : SimpleGraph (Fin n))
    (O : Fin r → Fin n → ZMod 2) (e : pauliQubitGroup n) : Fin r → ZMod 2 :=
  fun k ↦ classicalMap G e ⬝ᵥ O k

lemma pauliSyndrome_def {n r : ℕ} (G : SimpleGraph (Fin n))
    (O : Fin r → Fin n → ZMod 2) (e : pauliQubitGroup n) (k : Fin r) :
    pauliSyndrome G O e k = classicalMap G e ⬝ᵥ O k := by
  rfl

/-- Sequence of $\pm 1$ measurement eigenvalues
$((-1)^{\langle \mathrm{Cl}_S(E), O_1 \rangle}, \dots,
(-1)^{\langle \mathrm{Cl}_S(E), O_r \rangle}) \in \{\pm 1\}^r$ obtained in Step 2 of Procedure 1. -/
noncomputable def pauliSyndromeSign {n r : ℕ} (G : SimpleGraph (Fin n))
    (O : Fin r → Fin n → ZMod 2) (e : pauliQubitGroup n) : Fin r → ℝ :=
  fun k ↦ zmodSign (pauliSyndrome G O e k)

@[simp]
lemma pauliSyndrome_one {n r : ℕ} (G : SimpleGraph (Fin n)) (O : Fin r → Fin n → ZMod 2) :
    pauliSyndrome G O 1 = 0 := by
  ext k
  simp [pauliSyndrome]

theorem pauliSyndromeSign_eq_iff {n r : ℕ} (G : SimpleGraph (Fin n))
    (O : Fin r → Fin n → ZMod 2) (e₁ e₂ : pauliQubitGroup n) :
    pauliSyndromeSign G O e₁ = pauliSyndromeSign G O e₂ ↔
      pauliSyndrome G O e₁ = pauliSyndrome G O e₂ := by
  simp only [funext_iff, pauliSyndromeSign]
  refine forall_congr' fun k ↦ ?_
  rcases zmod2_cases (pauliSyndrome G O e₁ k) with h1 | h1 <;>
    rcases zmod2_cases (pauliSyndrome G O e₂ k) with h2 | h2 <;>
    simp [h1, h2] <;> norm_num

/-- Step 2 of Procedure 1: Any Pauli generator $\mathcal{S}^O$ with $C O = 0$ acts on an arbitrary
corrupted logical state $E |\varphi\rangle$ ($|\varphi\rangle \in \mathcal{C}$) with eigenvalue
$(-1)^{\langle \mathrm{Cl}_S(E), O \rangle}$, preserving encoded superpositions without leakage. -/
theorem stabElem_pauliOp_of_mem_codespace {n K : ℕ} (code : StandardCWSCode n K)
    {O : Fin n → ZMod 2} (hO : codewordMatrix code *ᵥ O = 0)
    (e : pauliQubitGroup n) {φ : QubitSpace n} (hφ : φ ∈ codespace code) :
    stabElem code.graph O (pauliOp e φ) =
      (zmodSign (classicalMap code.graph e ⬝ᵥ O) : ℂ) • pauliOp e φ := by
  rw [codespace_def] at hφ
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨j, rfl⟩
    exact stabElem_pauliOp_codewordState code hO e j
  · simp
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy, smul_add]
  · intro c x _ hx
    rw [map_smul, map_smul, hx, smul_comm]

/-- Step 2 syndrome fiber $\mathcal{E}' = \{E \in \mathcal{E} \mid \mathrm{syndrome}(E) = s\}$
associated to a sequence of Pauli measurement outcomes $s \in \mathbb{F}_2^r$ (Procedure 1,
line 374). -/
noncomputable def pauliSyndromeFiber {n r : ℕ} (G : SimpleGraph (Fin n))
    (O : Fin r → Fin n → ZMod 2) (E : Set (pauliQubitGroup n))
    (s : Fin r → ZMod 2) : Set (pauliQubitGroup n) :=
  {e ∈ E | pauliSyndrome G O e = s}

@[simp]
lemma mem_pauliSyndromeFiber_iff {n r : ℕ} (G : SimpleGraph (Fin n))
    (O : Fin r → Fin n → ZMod 2) (E : Set (pauliQubitGroup n))
    (s : Fin r → ZMod 2) (e : pauliQubitGroup n) :
    e ∈ pauliSyndromeFiber G O E s ↔ e ∈ E ∧ pauliSyndrome G O e = s := by
  rfl

theorem iUnion_pauliSyndromeFiber {n r : ℕ} (G : SimpleGraph (Fin n))
    (O : Fin r → Fin n → ZMod 2) (E : Set (pauliQubitGroup n)) :
    (⋃ s : Fin r → ZMod 2, pauliSyndromeFiber G O E s) = E := by
  ext e
  simp

theorem disjoint_pauliSyndromeFiber {n r : ℕ} (G : SimpleGraph (Fin n))
    (O : Fin r → Fin n → ZMod 2) (E : Set (pauliQubitGroup n))
    {s₁ s₂ : Fin r → ZMod 2} (hne : s₁ ≠ s₂) :
    Disjoint (pauliSyndromeFiber G O E s₁) (pauliSyndromeFiber G O E s₂) := by
  rw [Set.disjoint_left]
  intro e h1 h2
  exact hne (h1.2.symm.trans h2.2)

theorem one_mem_pauliSyndromeFiber_zero {n r : ℕ} (G : SimpleGraph (Fin n))
    (O : Fin r → Fin n → ZMod 2) {E : Set (pauliQubitGroup n)} (h1 : (1 : pauliQubitGroup n) ∈ E) :
    (1 : pauliQubitGroup n) ∈ pauliSyndromeFiber G O E 0 :=
  ⟨h1, pauliSyndrome_one G O⟩

/-! ### 3. Step 3 of Procedure 1: Recursive Type-4 Refinement Tree and Complete Decoding -/

/-- Corollary-1 eigenvalue action extended by $\mathbb{C}$-linearity to any encoded superposition
$|\varphi\rangle \in \mathcal{C}$. -/
theorem stabElem_mul_pairStabOp_pauliOp_of_mem_codespace {n K : ℕ}
    (code : StandardCWSCode n K) {E : Set (pauliQubitGroup n)}
    {V V₁ V₂ : Fin n → ZMod 2}
    (hV₁ : stabElemPauli code.graph V₁ ∈ stabCentralizer code.graph E)
    (hV₂ : stabElemPauli code.graph V₂ ∈ stabCentralizer code.graph E)
    (hV : IsSlrSolution code V₁ V₂ V)
    {e : pauliQubitGroup n} (he : e ∈ E)
    {φ : QubitSpace n} (hφ : φ ∈ codespace code) :
    (stabElem code.graph V * pairStabOp code.graph V₁ V₂) (pauliOp e φ) =
      (zmodSign (classicalMap code.graph e ⬝ᵥ V) : ℂ) • pauliOp e φ := by
  rw [codespace_def] at hφ
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨j, rfl⟩
    exact stabElem_mul_pairStabOp_eigenvalue_of_mem_stabCentralizer code hV₁ hV₂ hV he j
  · simp
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy, smul_add]
  · intro c x _ hx
    rw [map_smul, map_smul, hx, smul_comm]

/-- $+1$-eigenvalue branch $\{e \in \mathcal{E}' \mid \langle \mathrm{Cl}_S(e), V \rangle = 0\}$
when splitting $\mathcal{E}'$ in Step 3(b) of Procedure 1. -/
noncomputable def posEigenSplit {n : ℕ} (G : SimpleGraph (Fin n))
    (E' : Set (pauliQubitGroup n)) (V : Fin n → ZMod 2) : Set (pauliQubitGroup n) :=
  {e ∈ E' | classicalMap G e ⬝ᵥ V = 0}

/-- $-1$-eigenvalue branch $\{e \in \mathcal{E}' \mid \langle \mathrm{Cl}_S(e), V \rangle = 1\}$
when splitting $\mathcal{E}'$ in Step 3(b) of Procedure 1. -/
noncomputable def negEigenSplit {n : ℕ} (G : SimpleGraph (Fin n))
    (E' : Set (pauliQubitGroup n)) (V : Fin n → ZMod 2) : Set (pauliQubitGroup n) :=
  {e ∈ E' | classicalMap G e ⬝ᵥ V = 1}

theorem posEigenSplit_union_negEigenSplit {n : ℕ} (G : SimpleGraph (Fin n))
    (E' : Set (pauliQubitGroup n)) (V : Fin n → ZMod 2) :
    posEigenSplit G E' V ∪ negEigenSplit G E' V = E' := by
  ext e
  simp only [Set.mem_union, posEigenSplit, negEigenSplit, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  · intro he
    rcases zmod2_cases (classicalMap G e ⬝ᵥ V) with h0 | h1
    · exact Or.inl ⟨he, h0⟩
    · exact Or.inr ⟨he, h1⟩

theorem disjoint_posEigenSplit_negEigenSplit {n : ℕ} (G : SimpleGraph (Fin n))
    (E' : Set (pauliQubitGroup n)) (V : Fin n → ZMod 2) :
    Disjoint (posEigenSplit G E' V) (negEigenSplit G E' V) := by
  rw [Set.disjoint_left]
  intro e h0 h1
  have h01 : (0 : ZMod 2) = 1 := h0.2.symm.trans h1.2
  revert h01
  decide

/-- Inductive Step-3 decision tree (`\label{procedure1}`, Steps 3(a)–3(c), lines 375–380):
either `E'` already contains at most one Pauli error (`leaf`), or a Corollary-1 type-4 observable
$A = \mathcal{S}^V \mathcal{S}^{(V_1, V_2)}$ with $\mathcal{S}^{V_1}, \mathcal{S}^{V_2} \in
N_S(\mathcal{E}')$ and $C V = p$ genuinely splits $\mathcal{E}'$ into non-empty $+1$ and $-1$
subsets that are recursively resolved. -/
inductive DecodingTree {n K : ℕ} (code : StandardCWSCode n K) :
    Set (pauliQubitGroup n) → Type
  | leaf {E' : Set (pauliQubitGroup n)} (hsub : E'.Subsingleton) :
      DecodingTree code E'
  | split {E' : Set (pauliQubitGroup n)} (V V₁ V₂ : Fin n → ZMod 2)
      (hV₁ : V₁ ≠ 0) (hV₂ : V₂ ≠ 0) (hV₁₂ : V₁ ≠ V₂)
      (hc₁ : stabElemPauli code.graph V₁ ∈ stabCentralizer code.graph E')
      (hc₂ : stabElemPauli code.graph V₂ ∈ stabCentralizer code.graph E')
      (hslr : IsSlrSolution code V₁ V₂ V)
      (hpos : (posEigenSplit code.graph E' V).Nonempty)
      (hneg : (negEigenSplit code.graph E' V).Nonempty)
      (posTree : DecodingTree code (posEigenSplit code.graph E' V))
      (negTree : DecodingTree code (negEigenSplit code.graph E' V)) :
      DecodingTree code E'

/-- Every splitting triple $(V, V_1, V_2)$ in a `DecodingTree` yields a genuine type-4 CWS
decoding observable on $\mathcal{E}'$ via Theorem 1 and Corollary 1. -/
theorem isTypeFourDecodingObservable_of_split {n K : ℕ} (code : StandardCWSCode n K)
    {E' : Set (pauliQubitGroup n)} {V V₁ V₂ : Fin n → ZMod 2}
    (hV₁ : V₁ ≠ 0) (hV₂ : V₂ ≠ 0) (hV₁₂ : V₁ ≠ V₂)
    (hc₁ : stabElemPauli code.graph V₁ ∈ stabCentralizer code.graph E')
    (hc₂ : stabElemPauli code.graph V₂ ∈ stabCentralizer code.graph E')
    (hslr : IsSlrSolution code V₁ V₂ V) :
    IsTypeObservable code.graph 4 (stabElem code.graph V * pairStabOp code.graph V₁ V₂) ∧
      IsDecodingObservable code E' (stabElem code.graph V * pairStabOp code.graph V₁ V₂) :=
  ⟨isTypeObservable_four_mul_pairStabOp code.graph V hV₁ hV₂ hV₁₂,
    isDecodingObservable_of_mem_stabCentralizer code E' hc₁ hc₂ hslr⟩

/-- Depth-1 `DecodingTree` constructor for any two-element fiber $\mathcal{E}' = \{e_1, e_2\}$
separated by a single Corollary-1 type-4 observable (supporting observable reuse across multiple
Step-2 syndrome fibers, line 391). -/
noncomputable def DecodingTree.ofPair {n K : ℕ} (code : StandardCWSCode n K)
    {E' : Set (pauliQubitGroup n)} {e₁ e₂ : pauliQubitGroup n}
    (hE' : E' = {e₁, e₂})
    (V V₁ V₂ : Fin n → ZMod 2)
    (hV₁ : V₁ ≠ 0) (hV₂ : V₂ ≠ 0) (hV₁₂ : V₁ ≠ V₂)
    (hc₁ : stabElemPauli code.graph V₁ ∈ stabCentralizer code.graph E')
    (hc₂ : stabElemPauli code.graph V₂ ∈ stabCentralizer code.graph E')
    (hslr : IsSlrSolution code V₁ V₂ V)
    (hd₁ : classicalMap code.graph e₁ ⬝ᵥ V = 0)
    (hd₂ : classicalMap code.graph e₂ ⬝ᵥ V = 1) :
    DecodingTree code E' :=
  DecodingTree.split V V₁ V₂ hV₁ hV₂ hV₁₂ hc₁ hc₂ hslr
    ⟨e₁, by rw [hE']; exact ⟨Set.mem_insert e₁ _, hd₁⟩⟩
    ⟨e₂, by rw [hE']; exact ⟨Set.mem_insert_of_mem e₁ (Set.mem_singleton e₂), hd₂⟩⟩
    (DecodingTree.leaf fun x hx y hy ↦ by
      have hx' : x = e₁ ∨ x = e₂ := by simpa [hE'] using hx.1
      have hy' : y = e₁ ∨ y = e₂ := by simpa [hE'] using hy.1
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · rfl
      · exact False.elim (by have := hy.2.symm.trans hd₂; revert this; decide)
      · exact False.elim (by have := hx.2.symm.trans hd₂; revert this; decide)
      · rfl)
    (DecodingTree.leaf fun x hx y hy ↦ by
      have hx' : x = e₁ ∨ x = e₂ := by simpa [hE'] using hx.1
      have hy' : y = e₁ ∨ y = e₂ := by simpa [hE'] using hy.1
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · rfl
      · exact False.elim (by have := hx.2.symm.trans hd₁; revert this; decide)
      · exact False.elim (by have := hy.2.symm.trans hd₁; revert this; decide)
      · rfl)

/-- Step 3(c) finite termination theorem: if $\mathcal{E}'$ is finite and every subset
$F \subseteq \mathcal{E}'$ with at least two distinct errors admits a Corollary-1 type-4 observable
in $N_S(F)$ separating at least two elements of $F$, then Step 3 terminates in a valid
`DecodingTree code E'`. -/
theorem exists_decodingTree_of_step3b {n K : ℕ} (code : StandardCWSCode n K)
    (E' : Set (pauliQubitGroup n)) (hfin : E'.Finite)
    (hstep : ∀ F ⊆ E', ¬ F.Subsingleton →
      ∃ V V₁ V₂ : Fin n → ZMod 2,
        V₁ ≠ 0 ∧ V₂ ≠ 0 ∧ V₁ ≠ V₂ ∧
        stabElemPauli code.graph V₁ ∈ stabCentralizer code.graph F ∧
        stabElemPauli code.graph V₂ ∈ stabCentralizer code.graph F ∧
        IsSlrSolution code V₁ V₂ V ∧
        (posEigenSplit code.graph F V).Nonempty ∧
        (negEigenSplit code.graph F V).Nonempty) :
    Nonempty (DecodingTree code E') := by
  suffices ∀ m : ℕ, ∀ F ⊆ E', F.Finite → F.ncard ≤ m → Nonempty (DecodingTree code F) by
    exact this E'.ncard E' (Set.Subset.refl E') hfin le_rfl
  intro m
  induction m with
  | zero =>
    intro F _ hF_fin hcard
    have hempty : F = ∅ :=
      (Set.ncard_eq_zero (s := F) hF_fin).mp (Nat.eq_zero_of_le_zero hcard)
    exact ⟨DecodingTree.leaf (hempty ▸ Set.subsingleton_empty)⟩
  | succ m ih =>
    intro F hFE' hF_fin hcard
    by_cases hsub : F.Subsingleton
    · exact ⟨DecodingTree.leaf hsub⟩
    · obtain ⟨V, V₁, V₂, hV₁, hV₂, hV₁₂, hc₁, hc₂, hslr, hpos, hneg⟩ := hstep F hFE' hsub
      have hpos_sub : posEigenSplit code.graph F V ⊆ F := fun _ hx ↦ hx.1
      have hneg_sub : negEigenSplit code.graph F V ⊆ F := fun _ hx ↦ hx.1
      have hpos_fin : (posEigenSplit code.graph F V).Finite := hF_fin.subset hpos_sub
      have hneg_fin : (negEigenSplit code.graph F V).Finite := hF_fin.subset hneg_sub
      have hunion := posEigenSplit_union_negEigenSplit code.graph F V
      have hdisj := disjoint_posEigenSplit_negEigenSplit code.graph F V
      have hsum_card :
          (posEigenSplit code.graph F V).ncard + (negEigenSplit code.graph F V).ncard =
            F.ncard := by
        rw [← Set.ncard_union_eq hdisj hpos_fin hneg_fin, hunion]
      have hpos_pos : 0 < (posEigenSplit code.graph F V).ncard :=
        (Set.ncard_pos hpos_fin).mpr hpos
      have hneg_pos : 0 < (negEigenSplit code.graph F V).ncard :=
        (Set.ncard_pos hneg_fin).mpr hneg
      obtain ⟨tPos⟩ := ih (posEigenSplit code.graph F V) (hpos_sub.trans hFE') hpos_fin (by omega)
      obtain ⟨tNeg⟩ := ih (negEigenSplit code.graph F V) (hneg_sub.trans hFE') hneg_fin (by omega)
      exact ⟨DecodingTree.split V V₁ V₂ hV₁ hV₂ hV₁₂ hc₁ hc₂ hslr hpos hneg tPos tNeg⟩

/-- Every `DecodingTree code E'` separates any two distinct errors $e_1 \neq e_2$ in $\mathcal{E}'$
by a genuine type-4 observable $A$ acting with opposite $\pm 1$ eigenvalues on $e_1 |\varphi\rangle$
and $e_2 |\varphi\rangle$ for every $|\varphi\rangle \in \mathcal{C}$. -/
theorem DecodingTree.exists_separating_typeFour {n K : ℕ} {code : StandardCWSCode n K}
    {E' : Set (pauliQubitGroup n)} (T : DecodingTree code E')
    {e₁ e₂ : pauliQubitGroup n} (he₁ : e₁ ∈ E') (he₂ : e₂ ∈ E') (hne : e₁ ≠ e₂) :
    ∃ A : QubitSpace n →ₗ[ℂ] QubitSpace n,
      IsTypeObservable code.graph 4 A ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ φ ∈ codespace code,
          A (pauliOp e₁ φ) = (s : ℂ) • pauliOp e₁ φ ∧
          A (pauliOp e₂ φ) = (-s : ℂ) • pauliOp e₂ φ := by
  induction T with
  | leaf hsub =>
    exact False.elim (hne (hsub he₁ he₂))
  | @split F V V₁ V₂ hV₁ hV₂ hV₁₂ hc₁ hc₂ hslr _ _ _ _ ihPos ihNeg =>
    rcases zmod2_cases (classicalMap code.graph e₁ ⬝ᵥ V) with hd₁ | hd₁ <;>
      rcases zmod2_cases (classicalMap code.graph e₂ ⬝ᵥ V) with hd₂ | hd₂
    · exact ihPos ⟨he₁, hd₁⟩ ⟨he₂, hd₂⟩
    · refine ⟨stabElem code.graph V * pairStabOp code.graph V₁ V₂,
        isTypeObservable_four_mul_pairStabOp code.graph V hV₁ hV₂ hV₁₂, 1, Or.inl rfl,
        fun φ hφ ↦ ⟨?_, ?_⟩⟩
      · simpa [hd₁] using
          stabElem_mul_pairStabOp_pauliOp_of_mem_codespace code hc₁ hc₂ hslr he₁ hφ
      · simpa [hd₂] using
          stabElem_mul_pairStabOp_pauliOp_of_mem_codespace code hc₁ hc₂ hslr he₂ hφ
    · refine ⟨stabElem code.graph V * pairStabOp code.graph V₁ V₂,
        isTypeObservable_four_mul_pairStabOp code.graph V hV₁ hV₂ hV₁₂, -1, Or.inr rfl,
        fun φ hφ ↦ ⟨?_, ?_⟩⟩
      · simpa [hd₁] using
          stabElem_mul_pairStabOp_pauliOp_of_mem_codespace code hc₁ hc₂ hslr he₁ hφ
      · simpa [hd₂] using
          stabElem_mul_pairStabOp_pauliOp_of_mem_codespace code hc₁ hc₂ hslr he₂ hφ
    · exact ihNeg ⟨he₁, hd₁⟩ ⟨he₂, hd₂⟩

/-- Complete **Procedure 1** decoding scheme (`\label{procedure1}`, lines 370–382) for a CWS code
`code` on an error set $\mathcal{E} \subseteq \mathcal{G}_n$:
- Step 1: an $\mathbb{F}_2$-basis `pauliBasis` of $\ker(C)$ giving independent generators of
  $N_S(W)$;
- Steps 2 & 3: for every Pauli measurement outcome $s \in \mathbb{F}_2^r$, a `DecodingTree`
  resolving the corresponding syndrome fiber $\mathcal{E}'_s$. -/
structure Procedure1Scheme {n K : ℕ} (code : StandardCWSCode n K)
    (E : Set (pauliQubitGroup n)) where
  /-- Number $r = \dim_{\mathbb{F}_2} \ker(C)$ of independent Pauli generators of $N_S(W)$. -/
  numPauli : ℕ
  /-- Basis vectors $O_1, \dots, O_r \in \mathbb{F}_2^n$ of $\ker(C)$ (Step 1). -/
  pauliBasis : Fin numPauli → Fin n → ZMod 2
  /-- Proof that `pauliBasis` is an $\mathbb{F}_2$-basis of $\ker(C)$. -/
  isBasis : IsCodeCentralizerBasis code pauliBasis
  /-- Adaptive Step-3 type-4 decoding tree for each Step-2 Pauli syndrome fiber $\mathcal{E}'_s$. -/
  fiberTree : ∀ s : Fin numPauli → ZMod 2,
    DecodingTree code (pauliSyndromeFiber code.graph pauliBasis E s)

/-- End-to-end quantum distinguishability of **Procedure 1**: for any two distinct errors
$e_1 \neq e_2$ in $\mathcal{E}$ and any nonzero encoded logical state $|\varphi\rangle \in
\mathcal{C}$ ($\varphi \neq 0$), Procedure 1 produces an observable $A$ (either a type-1 Pauli
generator $\mathcal{S}^{O_k}$ in Step 2 or a type-4 non-Pauli observable in Step 3) such that
$e_1 |\varphi\rangle$ and $e_2 |\varphi\rangle$ are exact $\pm 1$ eigenstates of $A$ with
**distinct** eigenvalues ($A(e_1 |\varphi\rangle) \neq \pm$ same sign as $A(e_2 |\varphi\rangle)$),
while $e^{-1} (e |\varphi\rangle) = |\varphi\rangle$ restores $|\varphi\rangle$ after recovery. -/
theorem Procedure1Scheme.distinguishes_errors_on_codespace {n K : ℕ}
    {code : StandardCWSCode n K} {E : Set (pauliQubitGroup n)}
    (scheme : Procedure1Scheme code E)
    {e₁ e₂ : pauliQubitGroup n} (he₁ : e₁ ∈ E) (he₂ : e₂ ∈ E) (hne : e₁ ≠ e₂)
    {φ : QubitSpace n} (hφ : φ ∈ codespace code) (hφ_ne : φ ≠ 0) :
    (∃ A : QubitSpace n →ₗ[ℂ] QubitSpace n,
      (IsTypeObservable code.graph 1 A ∨ IsTypeObservable code.graph 4 A) ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        A (pauliOp e₁ φ) = (s : ℂ) • pauliOp e₁ φ ∧
        A (pauliOp e₂ φ) = (-s : ℂ) • pauliOp e₂ φ ∧
        (s : ℂ) • pauliOp e₁ φ ≠ (-s : ℂ) • pauliOp e₁ φ) ∧
    pauliOp e₁⁻¹ (pauliOp e₁ φ) = φ := by
  have he₁_ne : pauliOp e₁ φ ≠ 0 := by
    intro h0
    have hinv := congr_arg (pauliOp e₁⁻¹) h0
    simp only [← mul_apply_eq_comp, ← pauliOp_mul, inv_mul_cancel, pauliOp_one,
      one_apply_eq_self, map_zero] at hinv
    exact hφ_ne hinv
  have hrec : pauliOp e₁⁻¹ (pauliOp e₁ φ) = φ := by
    simp only [← mul_apply_eq_comp, ← pauliOp_mul, inv_mul_cancel, pauliOp_one, one_apply_eq_self]
  refine ⟨?_, hrec⟩
  by_cases hsyn : pauliSyndrome code.graph scheme.pauliBasis e₁ =
      pauliSyndrome code.graph scheme.pauliBasis e₂
  · let s₀ := pauliSyndrome code.graph scheme.pauliBasis e₁
    obtain ⟨A, hA4, s, hs, hact⟩ :=
      (scheme.fiberTree s₀).exists_separating_typeFour ⟨he₁, rfl⟩ ⟨he₂, hsyn.symm⟩ hne
    obtain ⟨ha₁, ha₂⟩ := hact φ hφ
    have hdiff : (s : ℂ) • pauliOp e₁ φ ≠ (-s : ℂ) • pauliOp e₁ φ := by
      intro heq
      have h2s : ((2 * s : ℝ) : ℂ) • pauliOp e₁ φ = 0 := by
        have hsub := sub_eq_zero.mpr heq
        rw [← sub_smul] at hsub
        convert hsub using 2
        push_cast; ring
      have hs0 : (2 * s : ℝ) = 0 :=
        Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp h2s).resolve_right he₁_ne)
      rcases hs with rfl | rfl <;> norm_num at hs0
    exact ⟨A, Or.inr hA4, s, hs, ha₁, ha₂, hdiff⟩
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hsyn
    have hOk := codewordMatrix_mulVec_of_isCodeCentralizerBasis scheme.isBasis k
    let A := stabElem code.graph (scheme.pauliBasis k)
    have hA1 : IsTypeObservable code.graph 1 A :=
      (isTypeObservable_one_iff code.graph A).mpr ⟨scheme.pauliBasis k, Or.inl rfl⟩
    let s := zmodSign (classicalMap code.graph e₁ ⬝ᵥ scheme.pauliBasis k)
    have hs_cases : s = 1 ∨ s = -1 := by
      rcases zmod2_cases (classicalMap code.graph e₁ ⬝ᵥ scheme.pauliBasis k) with h0 | h1
      · left; simp [s, h0]
      · right; simp [s, h1]
    have hs₂ : zmodSign (classicalMap code.graph e₂ ⬝ᵥ scheme.pauliBasis k) = -s := by
      change pauliSyndrome code.graph scheme.pauliBasis e₁ k ≠
        pauliSyndrome code.graph scheme.pauliBasis e₂ k at hk
      rcases zmod2_cases (classicalMap code.graph e₁ ⬝ᵥ scheme.pauliBasis k) with h1 | h1 <;>
        rcases zmod2_cases (classicalMap code.graph e₂ ⬝ᵥ scheme.pauliBasis k) with h2 | h2
      · exact absurd (h1.trans h2.symm) hk
      · simp [s, h1, h2]
      · simp [s, h1, h2]
      · exact absurd (h1.trans h2.symm) hk
    have ha₁ := stabElem_pauliOp_of_mem_codespace code hOk e₁ hφ
    have ha₂ := stabElem_pauliOp_of_mem_codespace code hOk e₂ hφ
    rw [hs₂, Complex.ofReal_neg] at ha₂
    have hdiff : (s : ℂ) • pauliOp e₁ φ ≠ (-s : ℂ) • pauliOp e₁ φ := by
      intro heq
      have h2s : ((2 * s : ℝ) : ℂ) • pauliOp e₁ φ = 0 := by
        have hsub := sub_eq_zero.mpr heq
        rw [← sub_smul] at hsub
        convert hsub using 2
        push_cast; ring
      have hs0 : (2 * s : ℝ) = 0 :=
        Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp h2s).resolve_right he₁_ne)
      rcases hs_cases with hs1 | hsm1
      · rw [hs1] at hs0; norm_num at hs0
      · rw [hsm1] at hs0; norm_num at hs0
    exact ⟨A, Or.inl hA1, s, hs_cases, ha₁, ha₂, hdiff⟩

end Papers.arxiv_1206_1566

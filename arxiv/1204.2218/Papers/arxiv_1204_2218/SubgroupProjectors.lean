module

public import Papers.arxiv_1204_2218.UnionDetection

/-!
# Projective Detection Criteria, Generated Subgroups, and Punctured Pauli Subgroups

This module provides the projective-measurement criteria and abelian Pauli subgroup machinery
underlying Section VI of *Decoder for Nonbinary CWS Quantum Codes* (`arXiv:1204.2218v1`, lines
296–308):
1. **Projective detection criteria**
   (`projectorOfSubspace_errorOrbitSubspace_mem_eq_self`,
   `projectorOfSubspace_errorOrbitSubspace_eq_zero_of_nondegenerate`,
   `projectorOfSubspace_ust_eq_zero_of_nondegenerateComplement`,
   `projectorOfSubspace_errorOrbitSubspace_ne_zero_of_unitary`): when $E \in A$, $P_{A(V)}$
   fixes $E|\psi\rangle$ for all $|\psi\rangle \in V$; when
   $\forall a \in A,\; \mathrm{IsNondegenerateError}\,V\,(a^\dagger E)$ (in particular when
   $E \in \mathcal{E}_{\overline{D}}$), $E|\psi\rangle \in A(V)^\perp$ and
   $P_{A(V)}(E|\psi\rangle) = 0$.
2. **Pairwise nondegenerate complements**
   (`nondegenerateComplement_of_pairwise_nondegenerate`,
   `nondegenerateComplement_of_pairwise_disjoint_subgroups`,
   `CWSCode.nondegenerateComplement_of_cliffordMap_disjoint`): criteria showing that pairwise
   nondegenerate, degeneracy-disjoint, or syndrome-disjoint abelian Pauli subgroups satisfy
   $D_{j'} \setminus \{1\} \subseteq \mathcal{E}_{\overline{D_j}}$ ($j \ne j'$).
3. **Generated and punctured abelian Pauli subgroups** (`generatedAbelianPauliSubgroup`,
   `restrictedGen`, `puncturedSubgroup`): for a finite commuting generator family
   $d_0, \dots, d_{m-1} \in D$, constructs $\langle d_0, \dots, d_{m-1} \rangle \le D$ and the
   punctured subgroup $D_j^l = \langle d_0, \dots, \widehat{d_l}, \dots, d_{m-1} \rangle \le D_j$
   omitting generator $d_l$ (`deco5Eng.tex` line 300).

## Main declarations

- `Papers.arxiv_1204_2218.projectorOfSubspace_errorOrbitSubspace_mem_eq_self`,
  `Papers.arxiv_1204_2218.projectorOfSubspace_errorOrbitSubspace_eq_zero_of_nondegenerate`,
  `Papers.arxiv_1204_2218.projectorOfSubspace_ust_eq_zero_of_nondegenerateComplement`:
  projective detection criteria on error-orbit and USt subspaces.
- `Papers.arxiv_1204_2218.nondegenerateComplement_of_pairwise_nondegenerate`,
  `Papers.arxiv_1204_2218.nondegenerateComplement_of_pairwise_disjoint_subgroups`,
  `Papers.arxiv_1204_2218.CWSCode.nondegenerateComplement_of_cliffordMap_disjoint`:
  pairwise nondegenerate complement membership for decomposed error sets $\bigcup_j D_j$.
- `Papers.arxiv_1204_2218.generatedAbelianPauliSubgroup`,
  `Papers.arxiv_1204_2218.restrictedGen`, `Papers.arxiv_1204_2218.puncturedSubgroup`:
  generated and single-generator punctured abelian Pauli subgroups $D_j^l$.

## Source correspondence

- `deco5Eng.tex` (`arXiv:1204.2218v1`), Section VI (lines 296–308).

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_1204_2218


section ProjectiveDetectionCriteria

/-- When an error $E$ belongs to $A$, the orthogonal projector $P_{A(V)}$ onto the error-orbit
code $A(V)$ fixes $E|\psi\rangle$ for every $|\psi\rangle \in V$. -/
lemma projectorOfSubspace_errorOrbitSubspace_mem_eq_self {d n : ℕ} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n))
    (A : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    {E : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (hE : E ∈ A)
    {ψ : QuditSpace d n} (hψ : ψ ∈ V) :
    projectorOfSubspace (errorOrbitSubspace d n A V) (E ψ) = E ψ := by
  rw [projectorOfSubspace_def, Submodule.starProjection_eq_self_iff]
  exact apply_mem_errorOrbitSubspace hE hψ

/-- When $E \in A$ and $|\psi\rangle \in V$, the binary measurement operator
$M_{A(V)} = 2P_{A(V)} - I$ fixes $E|\psi\rangle$. -/
lemma measurementOp_errorOrbitSubspace_mem_eq_self {d n : ℕ} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n))
    (A : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    {E : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (hE : E ∈ A)
    {ψ : QuditSpace d n} (hψ : ψ ∈ V) :
    measurementOp (errorOrbitSubspace d n A V) (E ψ) = E ψ := by
  rw [measurementOp_def, sub_apply, smul_apply, one_apply_eq_self,
    projectorOfSubspace_errorOrbitSubspace_mem_eq_self V A hE hψ, two_smul, add_sub_cancel_right]

/-- If $a^\dagger E$ is nondegenerate on $V$ for every $a \in A$, then
$E|\psi\rangle \in A(V)^\perp$ for every $|\psi\rangle \in V$. -/
lemma apply_mem_orthogonal_errorOrbitSubspace_of_nondegenerate {d n : ℕ} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n))
    (A : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    {E : QuditSpace d n →ₗ[ℂ] QuditSpace d n}
    (hnondeg : ∀ a ∈ A, IsNondegenerateError V (LinearMap.adjoint a * E))
    {ψ : QuditSpace d n} (hψ : ψ ∈ V) :
    E ψ ∈ (errorOrbitSubspace d n A V)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [errorOrbitSubspace_def] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, φ, hφ, rfl⟩
    have h0 : ⟪φ, (LinearMap.adjoint a * E) ψ⟫_ℂ = 0 := hnondeg a ha ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    calc
      ⟪a φ, E ψ⟫_ℂ
        = ⟪φ, LinearMap.adjoint a (E ψ)⟫_ℂ :=
            (LinearMap.adjoint_inner_right a φ (E ψ)).symm
      _ = ⟪φ, (LinearMap.adjoint a * E) ψ⟫_ℂ := rfl
      _ = 0 := h0
  | zero => simp
  | add x y _ _ hx hy =>
    rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx =>
    rw [inner_smul_left, hx, mul_zero]

/-- If $a^\dagger E$ is nondegenerate on $V$ for every $a \in A$, then the orthogonal projector
$P_{A(V)}$ annihilates $E|\psi\rangle$ for every $|\psi\rangle \in V$. -/
lemma projectorOfSubspace_errorOrbitSubspace_eq_zero_of_nondegenerate {d n : ℕ} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n))
    (A : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    {E : QuditSpace d n →ₗ[ℂ] QuditSpace d n}
    (hnondeg : ∀ a ∈ A, IsNondegenerateError V (LinearMap.adjoint a * E))
    {ψ : QuditSpace d n} (hψ : ψ ∈ V) :
    projectorOfSubspace (errorOrbitSubspace d n A V) (E ψ) = 0 := by
  rw [projectorOfSubspace_def, Submodule.starProjection_apply_eq_zero_iff]
  exact apply_mem_orthogonal_errorOrbitSubspace_of_nondegenerate V A hnondeg hψ

/-- For any abelian Pauli subgroup $D$ and any error $E \in \mathcal{E}_{\overline{D}}$ in its
nondegenerate complement (which is detected by $D(V)$ via Theorem V.2 `detecta_ust_detects` when
$E$ is a scaled Pauli operator), the orthogonal projector $P_{D(V)}$ annihilates $E|\psi\rangle$
for every $|\psi\rangle \in V$. -/
lemma projectorOfSubspace_ust_eq_zero_of_nondegenerateComplement {d n : ℕ} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n))
    (D : AbelianPauliSubgroup d n)
    (Eset : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    {E : QuditSpace d n →ₗ[ℂ] QuditSpace d n}
    (hE : E ∈ nondegenerateComplement d n V Eset D.carrier)
    {ψ : QuditSpace d n} (hψ : ψ ∈ V) :
    projectorOfSubspace (errorOrbitSubspace d n D.carrier V) (E ψ) = 0 := by
  refine projectorOfSubspace_errorOrbitSubspace_eq_zero_of_nondegenerate V D.carrier ?_ hψ
  intro a ha ⟨φ, hφ⟩ ⟨χ, hχ⟩
  have hEF : ⟪χ, (LinearMap.adjoint E * a) φ⟫_ℂ = 0 :=
    (mem_nondegenerateComplement_iff d n V Eset D.carrier E).mp hE |>.2 a ha
      ⟨χ, hχ⟩ ⟨φ, hφ⟩
  calc
    ⟪φ, (LinearMap.adjoint a * E) χ⟫_ℂ
      = ⟪φ, LinearMap.adjoint a (E χ)⟫_ℂ := rfl
    _ = ⟪a φ, E χ⟫_ℂ := LinearMap.adjoint_inner_right a φ (E χ)
    _ = starRingEnd ℂ ⟪E χ, a φ⟫_ℂ := (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ ⟪χ, LinearMap.adjoint E (a φ)⟫_ℂ := by
          rw [LinearMap.adjoint_inner_right E χ (a φ)]
    _ = starRingEnd ℂ ⟪χ, (LinearMap.adjoint E * a) φ⟫_ℂ := rfl
    _ = 0 := by rw [hEF, map_zero]

/-- When $E \in A$ is unitary and $|\psi\rangle \in V$ is nonzero,
$P_{A(V)}(E|\psi\rangle) \ne 0$. -/
lemma projectorOfSubspace_errorOrbitSubspace_ne_zero_of_unitary {d n : ℕ} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n))
    (A : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    {E : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (hE : E ∈ A)
    (hunit : E ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    {ψ : QuditSpace d n} (hψ : ψ ∈ V) (hψ0 : ψ ≠ 0) :
    projectorOfSubspace (errorOrbitSubspace d n A V) (E ψ) ≠ 0 := by
  rw [projectorOfSubspace_errorOrbitSubspace_mem_eq_self V A hE hψ]
  intro hzero
  have hnorm : ‖E ψ‖ = ‖ψ‖ := norm_map_of_mem_unitary hunit ψ
  rw [hzero, norm_zero] at hnorm
  exact hψ0 (norm_eq_zero.mp hnorm.symm)

/-- If a family $\{D_j\}_{j \in \iota}$ of abelian Pauli subgroups inside $\mathcal{E}$ satisfies
pairwise cross-subgroup nondegeneracy ($F^\dagger G$ is nondegenerate on $V$ whenever $j \ne j'$,
$F \in D_{j'} \setminus \{1\}$, and $G \in D_j$), then
$D_{j'} \setminus \{1\} \subseteq \mathcal{E}_{\overline{D_j}}$ for all $j \ne j'$. -/
theorem nondegenerateComplement_of_pairwise_nondegenerate {d n : ℕ} {ι : Type*} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n))
    (D : ι → AbelianPauliSubgroup d n)
    (Eset : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (hsub : ∀ j : ι, (D j).carrier ⊆ Eset)
    (hnondeg : ∀ j j' : ι, j ≠ j' → ∀ F ∈ D j', F ≠ 1 → ∀ G ∈ D j,
      IsNondegenerateError V (LinearMap.adjoint F * G)) :
    ∀ j j' : ι, j ≠ j' → ∀ F ∈ D j', F ≠ 1 →
      F ∈ nondegenerateComplement d n V Eset (D j).carrier := by
  intro j j' hne F hF hF1
  rw [mem_nondegenerateComplement_iff]
  exact ⟨hsub j' hF, fun G hG ↦ hnondeg j j' hne F hF hF1 G hG⟩

/-- If $\mathcal{E}$ is a correctable error set containing each subgroup $D_j$ and distinct
subgroups lie in distinct degeneracy classes modulo $1$
($\neg\,\mathrm{SameDegeneracyClass}\,V\,F\,G$ for $F \in D_{j'} \setminus \{1\}$ and
$G \in D_j$, $j \ne j'$), then
$D_{j'} \setminus \{1\} \subseteq \mathcal{E}_{\overline{D_j}}$ for all $j \ne j'$. -/
theorem nondegenerateComplement_of_pairwise_disjoint_subgroups {d n : ℕ} {ι : Type*} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n))
    (D : ι → AbelianPauliSubgroup d n)
    (Eset : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (hsub : ∀ j : ι, (D j).carrier ⊆ Eset)
    (hcorr : CorrectsErrors V Eset)
    (hdisj : ∀ j j' : ι, j ≠ j' → ∀ F ∈ D j', F ≠ 1 → ∀ G ∈ D j,
      ¬ SameDegeneracyClass V F G) :
    ∀ j j' : ι, j ≠ j' → ∀ F ∈ D j', F ≠ 1 →
      F ∈ nondegenerateComplement d n V Eset (D j).carrier := by
  refine nondegenerateComplement_of_pairwise_nondegenerate V D Eset hsub ?_
  intro j j' hne F hF hF1 G hG
  rcases hcorr F (hsub j' hF) G (hsub j hG) with ⟨c, hc⟩
  by_cases hc0 : c = 0
  · intro ψ φ
    rw [hc ψ φ, hc0, zero_mul]
  · exfalso
    exact hdisj j j' hne F hF hF1 G hG ⟨c, hc0, hc⟩

/-- CWS-syndrome criterion for pairwise nondegenerate complements (`deco5Eng.tex` Section VI &
Section VII): if $\mathcal{E}$ is correctable on a CWS code $Q$, contains each subgroup $D_j$,
every $F \in D_j \setminus \{1\}$ has $\mathrm{Cl}_S(F) \ne 0$, and the images of distinct
$D_j, D_{j'}$ under $\mathrm{Cl}_S$ intersect only at $0$, then
$D_{j'} \setminus \{1\} \subseteq \mathcal{E}_{\overline{D_j}}$ for all $j \ne j'$. -/
theorem CWSCode.nondegenerateComplement_of_cliffordMap_disjoint {d n m K : ℕ} {ι : Type*}
    [NeZero d]
    (Q : CWSCode d n m K)
    (D : ι → AbelianPauliSubgroup d n)
    (Eset : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (hsub : ∀ j : ι, (D j).carrier ⊆ Eset)
    (hcorr : CorrectsErrors Q.subspace Eset)
    (hnonzero : ∀ j : ι, ∀ (α : ℂ) (v u : Fin n → ZMod d),
      α ≠ 0 → pauliOp α v u ∈ D j → pauliOp α v u ≠ 1 → cliffordMap Q.r Q.t v u ≠ 0)
    (hdisj : ∀ j j' : ι, j ≠ j' →
      ∀ (α₁ α₂ : ℂ) (v₁ u₁ v₂ u₂ : Fin n → ZMod d),
        α₁ ≠ 0 → α₂ ≠ 0 → pauliOp α₁ v₁ u₁ ∈ D j' → pauliOp α₂ v₂ u₂ ∈ D j →
        cliffordMap Q.r Q.t v₁ u₁ = cliffordMap Q.r Q.t v₂ u₂ →
        cliffordMap Q.r Q.t v₁ u₁ = 0) :
    ∀ j j' : ι, j ≠ j' → ∀ F ∈ D j', F ≠ 1 →
      F ∈ nondegenerateComplement d n Q.subspace Eset (D j).carrier := by
  refine nondegenerateComplement_of_pairwise_nondegenerate Q.subspace D Eset hsub ?_
  intro j j' hne F hF hF1 G hG
  rcases (D j').isPauliOp hF with ⟨c₁, v₁, u₁, rfl⟩
  rcases (D j).isPauliOp hG with ⟨c₂, v₂, u₂, rfl⟩
  have hω0 : stdPrimitiveRoot d ≠ 0 := (isPrimitiveRoot_stdPrimitiveRoot d).ne_zero (NeZero.ne d)
  have hα₁ : stdPrimitiveRoot d ^ c₁.val ≠ 0 := pow_ne_zero _ hω0
  have hα₂ : stdPrimitiveRoot d ^ c₂.val ≠ 0 := pow_ne_zero _ hω0
  have hcl₁ : cliffordMap Q.r Q.t v₁ u₁ ≠ 0 := hnonzero j' _ v₁ u₁ hα₁ hF hF1
  have hcl_ne : cliffordMap Q.r Q.t v₁ u₁ ≠ cliffordMap Q.r Q.t v₂ u₂ := fun heq ↦
    hcl₁ (hdisj j j' hne _ _ v₁ u₁ v₂ u₂ hα₁ hα₂ hF hG heq)
  have hcl_sub : cliffordMap Q.r Q.t (v₂ - v₁) (u₂ - u₁) ≠ 0 := by
    rw [cliffordMap_sub, sub_ne_zero]
    exact hcl_ne.symm
  set β : ℂ :=
    star (stdPrimitiveRoot d ^ c₁.val) *
      stdPrimitiveRoot d ^ (∑ l : Fin n, -(u₁ l * v₁ l)).val *
      (stdPrimitiveRoot d ^ c₂.val) *
      stdPrimitiveRoot d ^ (∑ l : Fin n, -((-u₁) l * v₂ l)).val
  have hprod : LinearMap.adjoint (pauliOp (stdPrimitiveRoot d ^ c₁.val) v₁ u₁) *
      pauliOp (stdPrimitiveRoot d ^ c₂.val) v₂ u₂ = pauliOp β (v₂ - v₁) (u₂ - u₁) := by
    rw [pauliOp_adjoint, pauliOp_mul, sub_eq_neg_add v₂ v₁, sub_eq_neg_add u₂ u₁]
  cases K with
  | zero =>
    intro ⟨ψ, hψ⟩ ⟨φ, _⟩
    have hbot : Q.subspace = ⊥ := by
      rw [CWSCode.subspace_def, Set.range_eq_empty, Submodule.span_empty]
    rw [hbot, Submodule.mem_bot] at hψ
    simp [hψ]
  | succ k =>
    rcases hcorr _ (hsub j' hF) _ (hsub j hG) with ⟨c, hc⟩
    have hcoord : ∃ s : Fin m, cliffordMap Q.r Q.t (v₂ - v₁) (u₂ - u₁) s ≠ 0 :=
      Function.ne_iff.mp hcl_sub
    rcases hcoord with ⟨s, hs⟩
    have hinner0 : ⟪Q.codeword 0,
        (LinearMap.adjoint (pauliOp (stdPrimitiveRoot d ^ c₁.val) v₁ u₁) *
          pauliOp (stdPrimitiveRoot d ^ c₂.val) v₂ u₂) (Q.codeword 0)⟫_ℂ = 0 := by
      rw [hprod]
      refine Q.inner_codeword_pauliOp_eq_zero β (v₂ - v₁) (u₂ - u₁) 0 0 ⟨s, ?_⟩
      simpa [sub_self] using hs.symm
    have h0 := hc ⟨Q.codeword 0, Q.codeword_mem_subspace 0⟩
      ⟨Q.codeword 0, Q.codeword_mem_subspace 0⟩
    dsimp only at h0
    rw [hinner0, Q.inner_codeword_eq_ite 0 0] at h0
    simp only [↓reduceIte, mul_one] at h0
    intro ψ φ
    rw [hc ψ φ, ← h0, zero_mul]

end ProjectiveDetectionCriteria

section GeneratedAndPuncturedSubgroups

/-- Ordered product of the constant-$1$ family equals $1$. -/
@[simp]
lemma orderedProd_const_one {H : Type*} [Monoid H] :
    ∀ {t : ℕ}, orderedProd (fun _ : Fin t ↦ (1 : H)) = 1
  | 0 => rfl
  | _ + 1 => by simp [orderedProd_succ, orderedProd_const_one]

/-- Exponent reduction modulo `orderOf g`. -/
lemma pow_mod_orderOf_eq_pow {H : Type*} [Monoid H] (g : H) (k : ℕ) :
    g ^ (k % orderOf g) = g ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k (orderOf g)]
  rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]

/-- Product of two `orderedProd` power expressions in an abelian Pauli subgroup `D`, reduced
modulo generator orders. -/
lemma orderedProd_commute_of_mem {d n m : ℕ} [NeZero d]
    (D : AbelianPauliSubgroup d n)
    (dGen : Fin m → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hdMem : ∀ i : Fin m, dGen i ∈ D)
    (a b : Fin m → ℕ) :
    (orderedProd fun i : Fin m ↦ dGen i ^ a i) *
        (orderedProd fun i : Fin m ↦ dGen i ^ b i) =
      orderedProd fun i : Fin m ↦ dGen i ^ ((a i + b i) % orderOf (dGen i)) := by
  have hcomm : ∀ i j : Fin m, Commute (dGen i ^ a i) (dGen j ^ b j) := by
    intro i j
    have hij : Commute (dGen i) (dGen j) := D.commute_mem (hdMem i) (hdMem j)
    exact (hij.pow_left (a i)).pow_right (b j)
  have hprod := orderedProd_mul_of_commute
    (fun i : Fin m ↦ dGen i ^ a i) (fun i : Fin m ↦ dGen i ^ b i) hcomm
  rw [hprod]
  refine orderedProd_congr fun i ↦ ?_
  rw [← pow_add, pow_mod_orderOf_eq_pow (dGen i)]

/-- Adjoint of an `orderedProd` of powers in an abelian Pauli subgroup `D`, reduced modulo
generator orders. -/
lemma orderedProd_adjoint_eq_pow_mod {d n m : ℕ} [NeZero d]
    (D : AbelianPauliSubgroup d n)
    (dGen : Fin m → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hdMem : ∀ i : Fin m, dGen i ∈ D)
    (hdPos : ∀ i : Fin m, 0 < orderOf (dGen i))
    (a : Fin m → ℕ) :
    LinearMap.adjoint (orderedProd fun i : Fin m ↦ dGen i ^ a i) =
      orderedProd fun i : Fin m ↦
        dGen i ^ (((orderOf (dGen i) - 1) * a i) % orderOf (dGen i)) := by
  have hcomm : ∀ i j : Fin m, Commute (dGen i ^ a i) (dGen j ^ a j) := by
    intro i j
    have hij : Commute (dGen i) (dGen j) := D.commute_mem (hdMem i) (hdMem j)
    exact (hij.pow_left (a i)).pow_right (a j)
  rw [orderedProd_adjoint_of_commute _ hcomm]
  refine orderedProd_congr fun i ↦ ?_
  rw [adjoint_pow_orderOf_sub_one_mul (D.mem_unitary (hdMem i)) (hdPos i),
    pow_mod_orderOf_eq_pow (dGen i)]

/-- Every `orderedProd` of powers of elements of `D` belongs to `D`. -/
lemma orderedProd_pow_mem_subgroup {d n m : ℕ} [NeZero d]
    (D : AbelianPauliSubgroup d n)
    (dGen : Fin m → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hdMem : ∀ i : Fin m, dGen i ∈ D)
    (a : Fin m → ℕ) :
    (orderedProd fun i : Fin m ↦ dGen i ^ a i) ∈ D :=
  orderedProd_mem_abelianPauliSubgroup D _ fun i ↦
    pow_mem_abelianPauliSubgroup D (hdMem i) (a i)

/-- Abelian Pauli subgroup generated by a finite family $d_0, \dots, d_{m-1} \in D$ of commuting
unitary Pauli operators of positive orders. -/
noncomputable def generatedAbelianPauliSubgroup {d n m : ℕ} [NeZero d]
    (D : AbelianPauliSubgroup d n)
    (dGen : Fin m → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hdMem : ∀ i : Fin m, dGen i ∈ D)
    (hdPos : ∀ i : Fin m, 0 < orderOf (dGen i)) :
    AbelianPauliSubgroup d n := by
  classical
  exact
    { ops := (Fintype.piFinset fun i : Fin m ↦ Finset.range (orderOf (dGen i))).image
        fun k ↦ orderedProd fun i : Fin m ↦ dGen i ^ k i
      one_mem := by
        refine Finset.mem_image.mpr ⟨fun _ ↦ 0, Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
        · exact Finset.mem_range.mpr (hdPos i)
        · exact (orderedProd_congr fun i ↦ pow_zero (dGen i)).trans orderedProd_const_one
      mul_mem := by
        rintro x y hx hy
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
        refine Finset.mem_image.mpr
          ⟨fun i ↦ (a i + b i) % orderOf (dGen i), Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
        · exact Finset.mem_range.mpr (Nat.mod_lt _ (hdPos i))
        · exact (orderedProd_commute_of_mem D dGen hdMem a b).symm
      adjoint_mem := by
        rintro x hx
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        refine Finset.mem_image.mpr
          ⟨fun i ↦ ((orderOf (dGen i) - 1) * a i) % orderOf (dGen i),
            Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
        · exact Finset.mem_range.mpr (Nat.mod_lt _ (hdPos i))
        · exact (orderedProd_adjoint_eq_pow_mod D dGen hdMem hdPos a).symm
      isPauliOp_mem := by
        rintro x hx
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        exact D.isPauliOp (orderedProd_pow_mem_subgroup D dGen hdMem a)
      commute_mem := by
        rintro x y hx hy
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
        exact D.commute_mem (orderedProd_pow_mem_subgroup D dGen hdMem a)
          (orderedProd_pow_mem_subgroup D dGen hdMem b) }

/-- Membership characterization for `generatedAbelianPauliSubgroup`. -/
lemma mem_generatedAbelianPauliSubgroup_iff {d n m : ℕ} [NeZero d]
    (D : AbelianPauliSubgroup d n)
    (dGen : Fin m → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hdMem : ∀ i : Fin m, dGen i ∈ D)
    (hdPos : ∀ i : Fin m, 0 < orderOf (dGen i))
    (x : QuditSpace d n →ₗ[ℂ] QuditSpace d n) :
    x ∈ generatedAbelianPauliSubgroup D dGen hdMem hdPos ↔
      ∃ k : Fin m → ℕ, (∀ i : Fin m, k i < orderOf (dGen i)) ∧
        x = orderedProd fun i : Fin m ↦ dGen i ^ k i := by
  classical
  change x ∈ (generatedAbelianPauliSubgroup D dGen hdMem hdPos).ops ↔ _
  simp only [generatedAbelianPauliSubgroup, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range]
  refine ⟨fun ⟨k, hk, heq⟩ ↦ ⟨k, hk, heq.symm⟩, fun ⟨k, hk, heq⟩ ↦ ⟨k, hk, heq.symm⟩⟩

/-- Every element of `generatedAbelianPauliSubgroup D dGen hdMem hdPos` lies in `D`. -/
lemma generatedAbelianPauliSubgroup_subset {d n m : ℕ} [NeZero d]
    (D : AbelianPauliSubgroup d n)
    (dGen : Fin m → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hdMem : ∀ i : Fin m, dGen i ∈ D)
    (hdPos : ∀ i : Fin m, 0 < orderOf (dGen i))
    {x : QuditSpace d n →ₗ[ℂ] QuditSpace d n}
    (hx : x ∈ generatedAbelianPauliSubgroup D dGen hdMem hdPos) :
    x ∈ D := by
  rcases (mem_generatedAbelianPauliSubgroup_iff D dGen hdMem hdPos x).mp hx with ⟨k, _, rfl⟩
  exact orderedProd_pow_mem_subgroup D dGen hdMem k

/-- Generator family obtained by keeping $d_i$ when $P\,i$ holds and replacing it by $1$
otherwise. -/
def restrictedGen {H : Type*} [One H] {m : ℕ}
    (dGen : Fin m → H) (P : Fin m → Prop) [DecidablePred P] (i : Fin m) : H :=
  if P i then dGen i else 1

/-- Unfolding identity for `restrictedGen`. -/
lemma restrictedGen_def {H : Type*} [One H] {m : ℕ}
    (dGen : Fin m → H) (P : Fin m → Prop) [DecidablePred P] (i : Fin m) :
    restrictedGen dGen P i = if P i then dGen i else 1 :=
  rfl

/-- Every factor in `restrictedGen dGen P` belongs to `D` whenever `dGen` takes values in `D`. -/
lemma restrictedGen_mem {d n m : ℕ} [NeZero d]
    (D : AbelianPauliSubgroup d n)
    (dGen : Fin m → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hdMem : ∀ i : Fin m, dGen i ∈ D)
    (P : Fin m → Prop) [DecidablePred P] (i : Fin m) :
    restrictedGen dGen P i ∈ D := by
  rw [restrictedGen_def]
  split_ifs
  · exact hdMem i
  · exact D.one_mem

/-- Every factor in `restrictedGen dGen P` has positive order whenever `dGen` has positive
orders. -/
lemma restrictedGen_orderOf_pos {H : Type*} [Monoid H] {m : ℕ}
    (dGen : Fin m → H) (hdPos : ∀ i : Fin m, 0 < orderOf (dGen i))
    (P : Fin m → Prop) [DecidablePred P] (i : Fin m) :
    0 < orderOf (restrictedGen dGen P i) := by
  rw [restrictedGen_def]
  split_ifs
  · exact hdPos i
  · simp

/-- Punctured subgroup $D_j^l = \langle d_0, \dots, \widehat{d_l}, \dots, d_{m-1} \rangle \le D_j$
obtained by omitting generator $l$ (`deco5Eng.tex` line 300). -/
noncomputable def puncturedSubgroup {d n m : ℕ} [NeZero d]
    (D : AbelianPauliSubgroup d n)
    (dGen : Fin m → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hdMem : ∀ i : Fin m, dGen i ∈ D)
    (hdPos : ∀ i : Fin m, 0 < orderOf (dGen i))
    (l : Fin m) : AbelianPauliSubgroup d n :=
  generatedAbelianPauliSubgroup D (restrictedGen dGen (· ≠ l))
    (restrictedGen_mem D dGen hdMem (· ≠ l))
    (restrictedGen_orderOf_pos dGen hdPos (· ≠ l))

/-- Unfolding identity for `puncturedSubgroup`. -/
lemma puncturedSubgroup_def {d n m : ℕ} [NeZero d]
    (D : AbelianPauliSubgroup d n)
    (dGen : Fin m → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hdMem : ∀ i : Fin m, dGen i ∈ D)
    (hdPos : ∀ i : Fin m, 0 < orderOf (dGen i))
    (l : Fin m) :
    puncturedSubgroup D dGen hdMem hdPos l =
      generatedAbelianPauliSubgroup D (restrictedGen dGen (· ≠ l))
        (restrictedGen_mem D dGen hdMem (· ≠ l))
        (restrictedGen_orderOf_pos dGen hdPos (· ≠ l)) :=
  rfl

/-- Membership characterization for `puncturedSubgroup`: every element is a product of powers of
$d_i$ ($i \ne l$). -/
lemma mem_puncturedSubgroup_iff {d n m : ℕ} [NeZero d]
    (D : AbelianPauliSubgroup d n)
    (dGen : Fin m → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hdMem : ∀ i : Fin m, dGen i ∈ D)
    (hdPos : ∀ i : Fin m, 0 < orderOf (dGen i))
    (l : Fin m) (x : QuditSpace d n →ₗ[ℂ] QuditSpace d n) :
    x ∈ puncturedSubgroup D dGen hdMem hdPos l ↔
      ∃ k : Fin m → ℕ, k l = 0 ∧ (∀ i : Fin m, k i < orderOf (dGen i)) ∧
        x = orderedProd fun i : Fin m ↦ dGen i ^ k i := by
  rw [puncturedSubgroup_def, mem_generatedAbelianPauliSubgroup_iff]
  constructor
  · rintro ⟨k, hkBnd, rfl⟩
    refine ⟨fun i ↦ if i ≠ l then k i else 0, by simp, fun i ↦ ?_, ?_⟩
    · by_cases hil : i = l
      · subst hil
        simp [hdPos i]
      · have hki := hkBnd i
        rw [restrictedGen_def] at hki
        dsimp only
        split_ifs at hki ⊢ with hne
        · exact hki
        · exact absurd hil hne
    · refine orderedProd_congr fun i ↦ ?_
      by_cases hil : i = l
      · subst hil
        simp [restrictedGen_def]
      · simp [restrictedGen_def, hil]
  · rintro ⟨k, hkl, hkBnd, rfl⟩
    refine ⟨k, fun i ↦ ?_, ?_⟩
    · by_cases hil : i = l
      · subst hil
        rw [hkl, restrictedGen_def]
        simp
      · rw [restrictedGen_def]
        split_ifs with hne
        · exact hkBnd i
        · exact absurd hil hne
    · refine orderedProd_congr fun i ↦ ?_
      by_cases hil : i = l
      · subst hil
        simp [hkl, restrictedGen_def]
      · simp [restrictedGen_def, hil]

end GeneratedAndPuncturedSubgroups

end Papers.arxiv_1204_2218

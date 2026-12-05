module

public import Papers.arxiv_1204_2218.CWSCode

/-!
# Section III: Quantum Union Codes and Union-Stabilizer (USt) Codes

This module formalizes Section III of *Decoder for Nonbinary CWS Quantum Codes*
(`arXiv:1204.2218v1`, lines 122–133, Eq. (2)):
1. **Coset orthogonality** (`coset_orthogonal_of_noncommute`,
   `coset_orthogonal_of_not_mem_centralizer`): when distinct transversal operators $t_1, t_2$ fail
   to commute with some stabilizer element $s \in S$ (equivalently $t_1^\dagger t_2 \notin
   \mathcal{C}_S$, giving $s (t_1^\dagger t_2) = \alpha (t_1^\dagger t_2) s$ with $\alpha \ne 1$),
   the coset subspaces $t_1 C$ and $t_2 C$ are mutually orthogonal.
2. **Union-stabilizer (USt) codes** (`ustUnionCode`, `orthonormal_ust_basis`,
   `subspace_ustUnionCode_eq_span`, `finrank_ustUnionCode`): for an $[[n, k]]_d$ stabilizer code
   $C$ with orthonormal basis $B$ and a transversal subset $\mathcal{T}$ of cardinality $K$, the
   USt code $\mathcal{Q} = \bigoplus_{t \in \mathcal{T}} t C$ (`deco5Eng.tex` Eq. (2)) has
   orthonormal basis $\bigcup_{t \in \mathcal{T}} t B$ and dimension $|\mathcal{T}| \cdot
   \dim_{\mathbb{C}} C$.
3. **General quantum union codes** (`binaryUnionCode`, `orthonormal_binaryUnion_basis`,
   `finrank_binaryUnionCode`): for orthogonal quantum codes $C_1 \perp C_2$ with orthonormal bases
   $B_1, B_2$, the union code $C = C_1 \oplus C_2$ has orthonormal basis $B_1 \cup B_2$ and
   dimension $\dim_{\mathbb{C}} C_1 + \dim_{\mathbb{C}} C_2$.

## Main declarations

- `Papers.arxiv_1204_2218.coset_orthogonal_of_noncommute`,
  `Papers.arxiv_1204_2218.coset_orthogonal_of_not_mem_centralizer`: orthogonality
  $t_1 C \perp t_2 C$ whenever $t_1^\dagger t_2 \notin \mathcal{C}_S$.
- `Papers.arxiv_1204_2218.ustUnionCode`, `Papers.arxiv_1204_2218.ustCodeOfTransversal`,
  `Papers.arxiv_1204_2218.isUStDecomposition_ustCodeOfTransversal`,
  `Papers.arxiv_1204_2218.orthonormal_ust_basis`,
  `Papers.arxiv_1204_2218.finrank_ustUnionCode`: coset and USt union codes
  $\mathcal{Q} = \bigoplus_{t \in T} T_t C$ (`deco5Eng.tex` Eq. (2)), combined orthonormal basis
  $\bigcup_{t \in T} T_t B$, and exact dimension formula.
- `Papers.arxiv_1204_2218.binaryUnionCode`,
  `Papers.arxiv_1204_2218.orthonormal_binaryUnion_basis`,
  `Papers.arxiv_1204_2218.finrank_binaryUnionCode`: orthogonal union code $C_1 \oplus C_2$,
  combined basis $B_1 \cup B_2$, and dimension additivity.

## Source correspondence

- `deco5Eng.tex` (`arXiv:1204.2218v1`), Section III (lines 122–133,
  Eq. (2)).

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_1204_2218


section CosetOrthogonalityAndUSt

/-- Coset orthogonality (`deco5Eng.tex` line 130): if $C \le \mathcal{H}_{d,n}$ is stabilized by a
unitary operator $s$, $t_1, t_2$ are linear operators, and $s (t_1^\dagger t_2) =
\alpha (t_1^\dagger t_2) s$ for a scalar $\alpha \ne 1$, then $t_1 C \perp t_2 C$. -/
theorem coset_orthogonal_of_noncommute {d n : ℕ} [NeZero d]
    (C : Submodule ℂ (QuditSpace d n))
    (t₁ t₂ s : QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hs_unit : s ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (hs_fix : ∀ ψ ∈ C, s ψ = ψ)
    (α : ℂ) (hα : α ≠ 1)
    (hcomm : s * (LinearMap.adjoint t₁ * t₂) = α • ((LinearMap.adjoint t₁ * t₂) * s)) :
    C.map t₁ ⟂ C.map t₂ := by
  intro u hu v hv
  rcases Submodule.mem_map.mp hu with ⟨i, hi, rfl⟩
  rcases Submodule.mem_map.mp hv with ⟨j, hj, rfl⟩
  have hadj : LinearMap.adjoint s * s = 1 := (Unitary.mem_iff.mp hs_unit).1
  have hadj_fix : LinearMap.adjoint s i = i := by
    calc
      LinearMap.adjoint s i = LinearMap.adjoint s (s i) := by rw [hs_fix i hi]
      _ = (LinearMap.adjoint s * s) i := rfl
      _ = i := by
        rw [hadj]
        rfl
  have hinner : ⟪t₁ i, t₂ j⟫_ℂ = α * ⟪t₁ i, t₂ j⟫_ℂ := by
    calc
      ⟪t₁ i, t₂ j⟫_ℂ
        = ⟪i, LinearMap.adjoint t₁ (t₂ j)⟫_ℂ :=
            (LinearMap.adjoint_inner_right t₁ i (t₂ j)).symm
      _ = ⟪i, (LinearMap.adjoint t₁ * t₂) j⟫_ℂ := rfl
      _ = ⟪LinearMap.adjoint s i, (LinearMap.adjoint t₁ * t₂) j⟫_ℂ := by
            rw [hadj_fix]
      _ = (starRingEnd ℂ) ⟪(LinearMap.adjoint t₁ * t₂) j, LinearMap.adjoint s i⟫_ℂ := by
            rw [inner_conj_symm]
      _ = (starRingEnd ℂ) ⟪s ((LinearMap.adjoint t₁ * t₂) j), i⟫_ℂ := by
            rw [LinearMap.adjoint_inner_right]
      _ = ⟪i, s ((LinearMap.adjoint t₁ * t₂) j)⟫_ℂ :=
            inner_conj_symm _ _
      _ = ⟪i, (s * (LinearMap.adjoint t₁ * t₂)) j⟫_ℂ := rfl
      _ = ⟪i, (α • ((LinearMap.adjoint t₁ * t₂) * s)) j⟫_ℂ := by
            rw [hcomm]
      _ = α * ⟪i, (LinearMap.adjoint t₁ * t₂) (s j)⟫_ℂ := by
            rw [LinearMap.smul_apply, inner_smul_right]
            rfl
      _ = α * ⟪i, LinearMap.adjoint t₁ (t₂ j)⟫_ℂ := by
            rw [hs_fix j hj]
            rfl
      _ = α * ⟪t₁ i, t₂ j⟫_ℂ := by
            rw [← LinearMap.adjoint_inner_right t₁ i (t₂ j)]
  have hdiff : (1 - α) * ⟪t₁ i, t₂ j⟫_ℂ = 0 := by
    linear_combination hinner
  rcases mul_eq_zero.mp hdiff with h1 | h0
  · exact absurd (sub_eq_zero.mp h1).symm hα
  · rw [← inner_conj_symm (t₂ j) (t₁ i), h0, map_zero]

/-- Centralizer criterion for coset orthogonality (`deco5Eng.tex` line 130): if $S$ is a set of
Pauli operators stabilizing $C$ and $t_1^\dagger t_2 \notin \mathcal{C}_S$ (there exists $s \in S$
not commuting with $t_1^\dagger t_2$) for Pauli operators $t_1, t_2 \in G_d^n$, then
$t_1 C \perp t_2 C$. -/
theorem coset_orthogonal_of_not_mem_centralizer {d n : ℕ} [NeZero d]
    (C : Submodule ℂ (QuditSpace d n))
    (S : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (hSPauli : ∀ s ∈ S, IsPauliOp s)
    (hSFix : ∀ s ∈ S, ∀ ψ ∈ C, s ψ = ψ)
    {t₁ t₂ : QuditSpace d n →ₗ[ℂ] QuditSpace d n}
    (ht₁ : IsPauliOp t₁) (ht₂ : IsPauliOp t₂)
    (hnotCent : ∃ s ∈ S, s * (LinearMap.adjoint t₁ * t₂) ≠ (LinearMap.adjoint t₁ * t₂) * s) :
    C.map t₁ ⟂ C.map t₂ := by
  rcases hnotCent with ⟨s, hs, hne⟩
  have hprodPauli : IsPauliOp (LinearMap.adjoint t₁ * t₂) := ht₁.adjoint.mul ht₂
  rcases exists_commute_phase_of_isScaledPauliOp
    (hSPauli s hs).isScaledPauliOp hprodPauli.isScaledPauliOp with ⟨k, hk⟩
  have hα : stdPrimitiveRoot d ^ k.val ≠ 1 := by
    intro h1
    apply hne
    rw [hk, h1, one_smul]
  exact coset_orthogonal_of_noncommute C t₁ t₂ s (hSPauli s hs).mem_unitary
    (hSFix s hs) (stdPrimitiveRoot d ^ k.val) hα hk

/-- Coset union code `UnionCode` formed by a family of coset operators
$T : \iota \to (H \to_{\mathbb{C}} H)$ whose shifted subspaces $T_i C$ are pairwise orthogonal
(`deco5Eng.tex` Eq. (2) & Eq. (3)); when $C = P(S)$ is a stabilizer code and $\{T_i\}$ is a
Pauli transversal subset modulo $\mathcal{C}_S$, see `ustCodeOfTransversal` and
`IsUStDecomposition`. -/
def ustUnionCode {d n : ℕ} {ι : Type*} [NeZero d]
    (T : ι → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (C : Submodule ℂ (QuditSpace d n))
    (horth : Pairwise fun i j ↦ C.map (T i) ⟂ C.map (T j)) :
    UnionCode d n ι where
  component i := C.map (T i)
  pairwise_orthogonal := horth

/-- Component evaluation of `ustUnionCode`. -/
@[simp, grind =]
lemma ustUnionCode_component {d n : ℕ} {ι : Type*} [NeZero d]
    (T : ι → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (C : Submodule ℂ (QuditSpace d n))
    (horth : Pairwise fun i j ↦ C.map (T i) ⟂ C.map (T j)) (i : ι) :
    (ustUnionCode T C horth).component i = C.map (T i) :=
  rfl

/-- Union-Stabilizer (USt) code $\mathcal{Q} = \bigoplus_{t \in \iota} T_t P(S)$ constructed
directly from an abelian Pauli stabilizer group $S$ and Pauli coset representatives
$\{T_t\}_{t \in \iota}$ in pairwise distinct cosets of the centralizer $\mathcal{C}_S$
(`deco5Eng.tex` Section III, lines 124–130, Eq. (2)). -/
def ustCodeOfTransversal {d n : ℕ} {ι : Type*} [NeZero d]
    (S : AbelianPauliSubgroup d n)
    (T : ι → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hTPauli : ∀ t : ι, IsPauliOp (T t))
    (hTrans : Pairwise fun t₁ t₂ : ι ↦
      ∃ s ∈ S, s * (LinearMap.adjoint (T t₁) * T t₂) ≠ (LinearMap.adjoint (T t₁) * T t₂) * s) :
    UnionCode d n ι :=
  ustUnionCode T (stabilizedSubspace d n S.carrier) fun t₁ t₂ hne ↦
    coset_orthogonal_of_not_mem_centralizer
      (stabilizedSubspace d n S.carrier) S.carrier
      (fun _ hs ↦ S.isPauliOp hs)
      (fun s hs ψ hψ ↦ (mem_stabilizedSubspace_iff d n S.carrier ψ).mp hψ s hs)
      (hTPauli t₁) (hTPauli t₂) (hTrans hne)

/-- Every `IsUStDecomposition S T Q` has a nontrivial stabilizer base code
$C = P(S)$ (`deco5Eng.tex` line 124). -/
lemma IsUStDecomposition.isStabilizerCode_base {d n : ℕ} {ι : Type*} [NeZero d]
    {S : AbelianPauliSubgroup d n}
    {T : ι → QuditSpace d n →ₗ[ℂ] QuditSpace d n}
    {Q : Submodule ℂ (QuditSpace d n)}
    (h : IsUStDecomposition S T Q) :
    IsStabilizerCode (stabilizedSubspace d n S.carrier) :=
  (isStabilizerCode_iff _).mpr ⟨((isUStDecomposition_iff S T Q).mp h).1, S, rfl⟩

/-- Every finite `IsUStDecomposition S T Q` witnesses `IsUStCode Q`. -/
lemma IsUStDecomposition.isUStCode {d n : ℕ} {ι : Type*} [NeZero d] [Finite ι]
    {S : AbelianPauliSubgroup d n}
    {T : ι → QuditSpace d n →ₗ[ℂ] QuditSpace d n}
    {Q : Submodule ℂ (QuditSpace d n)}
    (h : IsUStDecomposition S T Q) :
    IsUStCode Q := by
  rcases nonempty_fintype ι with ⟨_⟩
  rcases (isUStDecomposition_iff S T Q).mp h with ⟨hC, hTP, hTr, hOrth, rfl⟩
  let e := Fintype.equivFin ι
  rw [isUStCode_iff]
  refine ⟨Fintype.card ι, S, fun k ↦ T (e.symm k), ?_⟩
  rw [isUStDecomposition_iff]
  refine ⟨hC, fun k ↦ hTP (e.symm k), ?_, ?_, ?_⟩
  · intro k₁ k₂ hne
    exact hTr (e.symm.injective.ne hne)
  · intro k₁ k₂ hne
    exact hOrth (e.symm.injective.ne hne)
  · refine le_antisymm ?_ ?_
    · refine iSup_le fun i ↦ ?_
      have heq : T i = T (e.symm (e i)) := congr_arg T (e.symm_apply_apply i).symm
      rw [heq]
      exact le_iSup
        (fun k : Fin (Fintype.card ι) ↦ (stabilizedSubspace d n S.carrier).map (T (e.symm k)))
        (e i)
    · exact iSup_le fun k ↦
        le_iSup (fun i : ι ↦ (stabilizedSubspace d n S.carrier).map (T i)) (e.symm k)

/-- For any nontrivial stabilizer group $S$ ($P(S) \ne \bot$) and Pauli transversal subset
$\{T_t\}_{t \in \iota}$ modulo $\mathcal{C}_S$, `ustCodeOfTransversal` yields a genuine USt
decomposition (`deco5Eng.tex` Section III, lines 124–130, Eq. (2)). -/
theorem isUStDecomposition_ustCodeOfTransversal {d n : ℕ} {ι : Type*} [NeZero d]
    (S : AbelianPauliSubgroup d n)
    (hC : stabilizedSubspace d n S.carrier ≠ ⊥)
    (T : ι → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hTPauli : ∀ t : ι, IsPauliOp (T t))
    (hTrans : Pairwise fun t₁ t₂ : ι ↦
      ∃ s ∈ S, s * (LinearMap.adjoint (T t₁) * T t₂) ≠ (LinearMap.adjoint (T t₁) * T t₂) * s) :
    IsUStDecomposition S T (ustCodeOfTransversal S T hTPauli hTrans).subspace := by
  rw [isUStDecomposition_iff]
  exact ⟨hC, hTPauli, hTrans, (ustCodeOfTransversal S T hTPauli hTrans).pairwise_orthogonal, rfl⟩

/-- Orthonormality of the combined basis $\bigcup_{t \in \iota} T_t B$ for a USt code when
$B = \{|w_a\rangle\}_{a \in \kappa}$ is an orthonormal basis of $C$ and each $T_t$ is unitary
(`deco5Eng.tex` line 130). -/
theorem orthonormal_ust_basis {d n : ℕ} {ι κ : Type*} [NeZero d]
    (T : ι → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hT : ∀ t : ι, T t ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (C : Submodule ℂ (QuditSpace d n))
    (horth : Pairwise fun t₁ t₂ ↦ C.map (T t₁) ⟂ C.map (T t₂))
    {w : κ → QuditSpace d n} (hw : Orthonormal ℂ w) (hwC : ∀ a : κ, w a ∈ C) :
    Orthonormal ℂ (fun p : ι × κ ↦ T p.1 (w p.2)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨t₁, a₁⟩ ⟨t₂, a₂⟩
  by_cases ht : t₁ = t₂
  · subst ht
    have hadj : LinearMap.adjoint (T t₁) * T t₁ = 1 := (Unitary.mem_iff.mp (hT t₁)).1
    have hinner : ⟪T t₁ (w a₁), T t₁ (w a₂)⟫_ℂ = ⟪w a₁, w a₂⟫_ℂ :=
      calc
        ⟪T t₁ (w a₁), T t₁ (w a₂)⟫_ℂ
          = ⟪w a₁, LinearMap.adjoint (T t₁) (T t₁ (w a₂))⟫_ℂ :=
              (LinearMap.adjoint_inner_right (T t₁) (w a₁) (T t₁ (w a₂))).symm
        _ = ⟪w a₁, (LinearMap.adjoint (T t₁) * T t₁) (w a₂)⟫_ℂ := rfl
        _ = ⟪w a₁, w a₂⟫_ℂ := by
              rw [hadj]
              rfl
    rw [hinner, (orthonormal_iff_ite.mp hw) a₁ a₂]
    by_cases ha : a₁ = a₂
    all_goals simp [ha]
  · have hzero : ⟪T t₁ (w a₁), T t₂ (w a₂)⟫_ℂ = 0 :=
      (horth ht).inner_eq (Submodule.mem_map_of_mem (hwC a₁)) (Submodule.mem_map_of_mem (hwC a₂))
    simp [ht, hzero]

/-- Spanning characterization of a USt union code $\mathcal{Q} = \bigoplus_{t \in \iota} T_t C$
when $C = \mathrm{span}_{\mathbb{C}}\{|w_a\rangle\}_{a \in \kappa}$. -/
lemma subspace_ustUnionCode_eq_span {d n : ℕ} {ι κ : Type*} [NeZero d]
    (T : ι → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (C : Submodule ℂ (QuditSpace d n))
    (horth : Pairwise fun t₁ t₂ ↦ C.map (T t₁) ⟂ C.map (T t₂))
    {w : κ → QuditSpace d n} (hspan : C = Submodule.span ℂ (Set.range w)) :
    (ustUnionCode T C horth).subspace =
      Submodule.span ℂ (Set.range fun p : ι × κ ↦ T p.1 (w p.2)) := by
  have hwC : ∀ a : κ, w a ∈ C := fun a ↦ by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self a)
  rw [UnionCode.subspace_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun t ↦ ?_
    rintro y hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    clear hy
    rw [hspan] at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨a, rfl⟩
      exact Submodule.subset_span ⟨(t, a), rfl⟩
    | zero => simp
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      rw [map_add]
      exact Submodule.add_mem _ hx₁ hx₂
    | smul a x₁ _ hx₁ =>
      rw [map_smul]
      exact Submodule.smul_mem _ a hx₁
  · refine Submodule.span_le.mpr ?_
    rintro y ⟨⟨t, a⟩, rfl⟩
    exact le_iSup (fun t : ι ↦ C.map (T t)) t (Submodule.mem_map_of_mem (hwC a))

/-- Dimension formula $\dim_{\mathbb{C}} \mathcal{Q} = |\iota| \cdot \dim_{\mathbb{C}} C$ for a
USt code $\mathcal{Q} = \bigoplus_{t \in \iota} T_t C$ with orthonormal basis
$\{|w_a\rangle\}_{a \in \kappa}$ of $C$ (`deco5Eng.tex` line 128). -/
theorem finrank_ustUnionCode {d n : ℕ} {ι κ : Type*} [NeZero d] [Fintype ι] [Finite κ]
    (T : ι → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hT : ∀ t : ι, T t ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (C : Submodule ℂ (QuditSpace d n))
    (horth : Pairwise fun t₁ t₂ ↦ C.map (T t₁) ⟂ C.map (T t₂))
    {w : κ → QuditSpace d n} (hw : Orthonormal ℂ w)
    (hspan : C = Submodule.span ℂ (Set.range w)) :
    Module.finrank ℂ (ustUnionCode T C horth).subspace =
      Fintype.card ι * Module.finrank ℂ C := by
  rcases nonempty_fintype κ with ⟨hκ⟩
  have hwC : ∀ a : κ, w a ∈ C := fun a ↦ by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self a)
  have hbasis : Orthonormal ℂ (fun p : ι × κ ↦ T p.1 (w p.2)) :=
    orthonormal_ust_basis T hT C horth hw hwC
  rw [subspace_ustUnionCode_eq_span T C horth hspan, hspan,
    finrank_span_eq_card hbasis.linearIndependent,
    finrank_span_eq_card hw.linearIndependent, Fintype.card_prod]

end CosetOrthogonalityAndUSt

section GeneralUnionCode

/-- Binary quantum union code `UnionCode d n Bool` formed from two orthogonal quantum codes
$C_1 \perp C_2$ (`deco5Eng.tex` line 132). -/
def binaryUnionCode {d n : ℕ} [NeZero d]
    (C₁ C₂ : Submodule ℂ (QuditSpace d n)) (horth : C₁ ⟂ C₂) :
    UnionCode d n Bool where
  component b := cond b C₁ C₂
  pairwise_orthogonal := by
    intro b₁ b₂ hne
    cases b₁
    all_goals cases b₂
    · exact absurd rfl hne
    · exact horth.symm
    · exact horth
    · exact absurd rfl hne

/-- The subspace of `binaryUnionCode C₁ C₂ horth` equals $C_1 \sqcup C_2$ (`deco5Eng.tex`
line 132). -/
lemma subspace_binaryUnionCode {d n : ℕ} [NeZero d]
    (C₁ C₂ : Submodule ℂ (QuditSpace d n)) (horth : C₁ ⟂ C₂) :
    (binaryUnionCode C₁ C₂ horth).subspace = C₁ ⊔ C₂ := by
  rw [UnionCode.subspace_def, iSup_bool_eq]
  rfl

/-- Orthonormality of the disjoint union basis $B_1 \cup B_2$ for a union code $C_1 \oplus C_2$
when $C_1 \perp C_2$ (`deco5Eng.tex` line 132). -/
theorem orthonormal_binaryUnion_basis {d n : ℕ} {κ₁ κ₂ : Type*} [NeZero d]
    (C₁ C₂ : Submodule ℂ (QuditSpace d n)) (horth : C₁ ⟂ C₂)
    {w₁ : κ₁ → QuditSpace d n} (hw₁ : Orthonormal ℂ w₁) (hw₁C : ∀ a : κ₁, w₁ a ∈ C₁)
    {w₂ : κ₂ → QuditSpace d n} (hw₂ : Orthonormal ℂ w₂) (hw₂C : ∀ b : κ₂, w₂ b ∈ C₂) :
    Orthonormal ℂ (Sum.elim w₁ w₂) := by
  classical
  rw [orthonormal_iff_ite]
  rintro (a₁ | b₁) (a₂ | b₂)
  · simp [(orthonormal_iff_ite.mp hw₁) a₁ a₂]
  · simp [horth.inner_eq (hw₁C a₁) (hw₂C b₂)]
  · simp [horth.symm.inner_eq (hw₂C b₁) (hw₁C a₂)]
  · simp [(orthonormal_iff_ite.mp hw₂) b₁ b₂]

/-- Spanning property of $B_1 \cup B_2$ for $C_1 \oplus C_2$ (`deco5Eng.tex` line 132). -/
lemma sup_eq_span_sumElim {d n : ℕ} {κ₁ κ₂ : Type*}
    (C₁ C₂ : Submodule ℂ (QuditSpace d n))
    {w₁ : κ₁ → QuditSpace d n} (hspan₁ : C₁ = Submodule.span ℂ (Set.range w₁))
    {w₂ : κ₂ → QuditSpace d n} (hspan₂ : C₂ = Submodule.span ℂ (Set.range w₂)) :
    C₁ ⊔ C₂ = Submodule.span ℂ (Set.range (Sum.elim w₁ w₂)) := by
  have hrange : Set.range w₁ ∪ Set.range w₂ = Set.range (Sum.elim w₁ w₂) := by
    ext x
    simp
  rw [hspan₁, hspan₂, ← Submodule.span_union, hrange]

/-- Dimension additivity $\dim_{\mathbb{C}}(C_1 \oplus C_2) = \dim_{\mathbb{C}} C_1 +
\dim_{\mathbb{C}} C_2$ for orthogonal union codes $C_1 \perp C_2$ (`deco5Eng.tex`
line 132). -/
theorem finrank_binaryUnionCode {d n : ℕ} {κ₁ κ₂ : Type*} [NeZero d]
    [Finite κ₁] [Finite κ₂]
    (C₁ C₂ : Submodule ℂ (QuditSpace d n)) (horth : C₁ ⟂ C₂)
    {w₁ : κ₁ → QuditSpace d n} (hw₁ : Orthonormal ℂ w₁)
    (hspan₁ : C₁ = Submodule.span ℂ (Set.range w₁))
    {w₂ : κ₂ → QuditSpace d n} (hw₂ : Orthonormal ℂ w₂)
    (hspan₂ : C₂ = Submodule.span ℂ (Set.range w₂)) :
    Module.finrank ℂ (binaryUnionCode C₁ C₂ horth).subspace =
      Module.finrank ℂ C₁ + Module.finrank ℂ C₂ := by
  rcases nonempty_fintype κ₁ with ⟨hκ₁⟩
  rcases nonempty_fintype κ₂ with ⟨hκ₂⟩
  have hw₁C : ∀ a : κ₁, w₁ a ∈ C₁ := fun a ↦ by
    rw [hspan₁]
    exact Submodule.subset_span (Set.mem_range_self a)
  have hw₂C : ∀ b : κ₂, w₂ b ∈ C₂ := fun b ↦ by
    rw [hspan₂]
    exact Submodule.subset_span (Set.mem_range_self b)
  have hbasis := orthonormal_binaryUnion_basis C₁ C₂ horth hw₁ hw₁C hw₂ hw₂C
  rw [subspace_binaryUnionCode, sup_eq_span_sumElim C₁ C₂ hspan₁ hspan₂, hspan₁, hspan₂,
    finrank_span_eq_card hbasis.linearIndependent,
    finrank_span_eq_card hw₁.linearIndependent,
    finrank_span_eq_card hw₂.linearIndependent, Fintype.card_sum]

end GeneralUnionCode

end Papers.arxiv_1204_2218

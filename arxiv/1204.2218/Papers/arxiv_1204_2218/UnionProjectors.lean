module

public import Papers.arxiv_1204_2218.UnionCodes
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Section IV: Projectors and Measurement Operators on Union and USt Codes

This module formalizes Section IV of *Decoder for Nonbinary CWS Quantum Codes*
(`arXiv:1204.2218v1`, lines 139–208, Eqs. (3)–(9)):
1. **Stabilized spaces & measurement operators** (`measurementOp_apply_eq_self_iff`,
   `measurementOp_sq_eq_one`, `measurementOp_injective`): for $M_Q = 2 P_Q - I$, the $+1$-eigenspace
   $P(M_Q) = \{\psi \mid M_Q \psi = \psi\}$ equals $Q$ and $M_Q^2 = I$.
2. **Rank-one projectors & product formula** (`ketBra`, `projectorOfSubspace_eq_sum_ketBra`,
   `measurementOp_eq_neg_prod`): for any orthonormal basis $\{|w_i\rangle\}_{i \in \iota}$ of $Q$,
   $P_Q = \sum_{i \in \iota} |w_i\rangle\langle w_i|$ and
   $M_Q = 2 \sum_{i \in \iota} |w_i\rangle\langle w_i| - I =
   -\prod_{i \in \iota} (I - 2 |w_i\rangle\langle w_i|)$.
3. **Conjunction & symmetric difference of subspaces and measurements**
   (`projectorOfSubspace_sup_of_orthogonal`, `measurementOp_sup_of_orthogonal`,
   `measurementOp_inf_of_commute`, `symmDiffSubspace_assoc`,
   `projectorOfSubspace_symmDiffSubspace`, `measurementOp_symmDiffSubspace_eq`, Eqs. (3)–(6)):
   for commuting projectors $P_A, P_B$, $A \triangle B = (A \cap B^\perp) \oplus (A^\perp \cap B)$
   is associative, $P_{A \triangle B} = P_A(I - P_B) + P_B(I - P_A)$, and
   $M_A \boxplus M_B = -M_A M_B = 2 P_{A \triangle B} - I$.
4. **Iterated symmetric-difference decomposition & projectors of USt and union codes**
   (`iterConjMeas`, `iterSymmDiffSubspace`, `iterSymmDiffMeas`,
   `ustUnionCode_eq_iterSymmDiffSubspace`, `measurementOp_ustUnionCode_eq_iterSymmDiff`,
   `projectorOfSubspace_ustUnionCode`, Eqs. (7)–(9)):
   $\mathcal{Q} = \bigoplus_{t \in T} \bigcap_{i=1}^k P(M_{it}) =
   \bigtriangleup_{t \in T} \bigcap_{i=1}^k P(M_{it})$,
   $M_{\mathcal{Q}} = \boxplus_{t \in T} \bigwedge_{i=1}^k M_{it}$, and
   $P_{\mathcal{Q}} = \sum_{t \in T} \sum_{i \in \kappa} |T_t w_i\rangle\langle T_t w_i|$.

## Main declarations

- `Papers.arxiv_1204_2218.measurementOp_apply_eq_self_iff`: stabilized space characterization
  $P(M_Q) = Q$ for $M_Q = 2 P_Q - I$.
- `Papers.arxiv_1204_2218.ketBra`, `Papers.arxiv_1204_2218.projectorOfSubspace_eq_sum_ketBra`,
  `Papers.arxiv_1204_2218.measurementOp_eq_neg_prod`: rank-one outer product
  $|u\rangle\langle v|$ and product formula for $M_Q$.
- `Papers.arxiv_1204_2218.symmDiffSubspace_assoc`,
  `Papers.arxiv_1204_2218.projectorOfSubspace_symmDiffSubspace`,
  `Papers.arxiv_1204_2218.measurementOp_symmDiffSubspace_eq`: associativity, projector, and
  measurement identities for $A \triangle B$ and $M_1 \boxplus M_2 = -M_1 M_2$ (Eqs. (3)–(6)).
- `Papers.arxiv_1204_2218.ustUnionCode_eq_iterSymmDiffSubspace`,
  `Papers.arxiv_1204_2218.measurementOp_ustUnionCode_eq_iterSymmDiff`,
  `Papers.arxiv_1204_2218.projectorOfSubspace_ustUnionCode`: iterated symmetric-difference,
  conjunction, and orthonormal-basis formulas for union and USt codes (Eqs. (7)–(9)).
- `Papers.arxiv_1204_2218.commute_projectorOfSubspace_stabilizedSubspace_singleton`,
  `Papers.arxiv_1204_2218.map_stabilizedSubspace_singleton_unitary`: projector commutativity and
  unitary conjugation on singleton Pauli `+1`-eigenspaces (`deco5Eng.tex` lines 195–202).

## Source correspondence

- `deco5Eng.tex` (`arXiv:1204.2218v1`), Section IV (lines 139–208,
  Eqs. (3)–(9)).

## Formalization notes

- Section IV (`deco5Eng.tex` lines 176–179) introduces $A \triangle B = (A \cap B^\perp) \oplus
  (A^\perp \cap B)$ for arbitrary subspaces $A, B \le \mathbb{C}^m$ as an *"associative operation"*
  before assuming projector commutativity on line 180; associativity fails when the orthogonal
  projectors do not commute (`exists_counterexample_symmDiffSubspace_assoc` in
  `UnionDetectionCounterexample.lean`), and `symmDiffSubspace_assoc` states the sharp commuting
  form. See `Papers/arxiv-1204.2218/README.md`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_1204_2218


section RankOneAndMeasurementAlgebra

private lemma quditClm_ext {d n : ℕ}
    {A B : QuditSpace d n →L[ℂ] QuditSpace d n}
    (h : ∀ ψ : QuditSpace d n, A ψ = B ψ) : A = B := by
  refine ContinuousLinearMap.ext fun ψ ↦ PiLp.ext (p := 2) fun x ↦ ?_
  exact congr_arg (fun z : QuditSpace d n ↦ z.ofLp x) (h ψ)

/-- Stabilized subspace characterization (`deco5Eng.tex` line 141): for $M_V = 2 P_V - I$,
$M_V \psi = \psi$ if and only if $\psi \in V$. -/
@[simp]
lemma measurementOp_apply_eq_self_iff {d n : ℕ} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n)) (ψ : QuditSpace d n) :
    measurementOp V ψ = ψ ↔ ψ ∈ V := by
  rw [measurementOp_def, projectorOfSubspace_def, sub_apply, smul_apply, one_apply_eq_self,
    sub_eq_iff_eq_add, ← two_smul ℂ ψ, smul_right_inj (by norm_num : (2 : ℂ) ≠ 0),
    V.starProjection_eq_self_iff]

/-- Injectivity of `measurementOp`: two subspaces of `QuditSpace d n` with equal binary
measurement operators coincide. -/
lemma measurementOp_injective {d n : ℕ} [NeZero d] :
    Function.Injective (measurementOp (d := d) (n := n)) := by
  intro V₁ V₂ hEq
  ext ψ
  rw [← measurementOp_apply_eq_self_iff V₁ ψ, ← measurementOp_apply_eq_self_iff V₂ ψ, hEq]

/-- Involution identity $M_V^2 = I$ for the binary measurement operator $M_V = 2 P_V - I$. -/
@[simp]
lemma measurementOp_sq_eq_one {d n : ℕ} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n)) :
    measurementOp V * measurementOp V = 1 := by
  have hPψ : ∀ ψ : QuditSpace d n, projectorOfSubspace V (projectorOfSubspace V ψ) =
      projectorOfSubspace V ψ := fun ψ ↦ by
    rw [projectorOfSubspace_def]
    exact V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem ψ)
  rw [measurementOp_def]
  set P := projectorOfSubspace V
  refine quditClm_ext fun ψ ↦ ?_
  simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul,
    hPψ ψ]
  module

/-- Rank-one linear operator $|u\rangle\langle v| : \psi \mapsto \langle v, \psi \rangle u$. -/
noncomputable def ketBra {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) : H →L[ℂ] H :=
  (innerSL ℂ v).smulRight u

/-- Unfolding identity for `ketBra`. -/
lemma ketBra_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u v : H) :
    ketBra u v = (innerSL ℂ v).smulRight u :=
  rfl

/-- Pointwise action of `ketBra u v`: $|u\rangle\langle v| \psi = \langle v, \psi \rangle u$. -/
@[simp]
lemma ketBra_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v ψ : H) :
    ketBra u v ψ = ⟪v, ψ⟫_ℂ • u :=
  rfl

/-- Composition law for rank-one operators:
$|u\rangle\langle v| \circ |w\rangle\langle z| = \langle v, w \rangle |u\rangle\langle z|$. -/
@[simp]
lemma ketBra_mul_ketBra {d n : ℕ} [NeZero d] (u v w z : QuditSpace d n) :
    ketBra u v * ketBra w z = ⟪v, w⟫_ℂ • ketBra u z := by
  refine quditClm_ext fun ψ ↦ ?_
  simp only [mul_apply_eq_comp, ketBra_apply, smul_apply, inner_smul_right, smul_smul, mul_comm]

/-- Conjugation identity $T |u\rangle\langle v| T^\dagger = |Tu\rangle\langle Tv|$ (`deco5Eng.tex`
Eq. (9)). -/
lemma ketBra_conj {d n : ℕ} [NeZero d]
    (T : QuditSpace d n →L[ℂ] QuditSpace d n) (u v : QuditSpace d n) :
    T * ketBra u v * ContinuousLinearMap.adjoint T = ketBra (T u) (T v) := by
  refine quditClm_ext fun ψ ↦ ?_
  simp only [mul_apply_eq_comp, ketBra_apply, map_smul]
  rw [ContinuousLinearMap.adjoint_inner_right]

/-- Pointwise orthogonal projection onto an orthogonal supremum $C_1 \sqcup C_2$. -/
private lemma starProjection_sup_of_isOrtho_apply {d n : ℕ} [NeZero d]
    {C₁ C₂ : Submodule ℂ (QuditSpace d n)} (h : C₁ ⟂ C₂) (u : QuditSpace d n) :
    (C₁ ⊔ C₂).starProjection u = C₁.starProjection u + C₂.starProjection u := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.add_mem _ (Submodule.mem_sup_left (C₁.starProjection_apply_mem u))
      (Submodule.mem_sup_right (C₂.starProjection_apply_mem u))) ?_
  intro w hw
  rcases Submodule.mem_sup.mp hw with ⟨a, ha, b, hb, rfl⟩
  have ha1 : ⟪u - C₁.starProjection u, a⟫_ℂ = 0 := C₁.starProjection_inner_eq_zero u a ha
  have hb2 : ⟪u - C₂.starProjection u, b⟫_ℂ = 0 := C₂.starProjection_inner_eq_zero u b hb
  have ha2 : ⟪C₂.starProjection u, a⟫_ℂ = 0 :=
    h.symm.inner_eq (C₂.starProjection_apply_mem u) ha
  have hb1 : ⟪C₁.starProjection u, b⟫_ℂ = 0 :=
    h.inner_eq (C₁.starProjection_apply_mem u) hb
  have hsplit₁ : u - (C₁.starProjection u + C₂.starProjection u) =
      (u - C₁.starProjection u) - C₂.starProjection u := by
    abel
  have hsplit₂ : u - (C₁.starProjection u + C₂.starProjection u) =
      (u - C₂.starProjection u) - C₁.starProjection u := by
    abel
  have hL1 : ⟪u - (C₁.starProjection u + C₂.starProjection u), a⟫_ℂ = 0 := by
    rw [hsplit₁, inner_sub_left, ha1, ha2, sub_zero]
  have hL2 : ⟪u - (C₁.starProjection u + C₂.starProjection u), b⟫_ℂ = 0 := by
    rw [hsplit₂, inner_sub_left, hb2, hb1, sub_zero]
  rw [inner_add_right, hL1, hL2, add_zero]

/-- Orthogonal projection onto an orthogonal supremum $C_1 \sqcup C_2$ equals the sum of the
orthogonal projections: $(C_1 \sqcup C_2).\mathrm{starProjection} =
C_1.\mathrm{starProjection} + C_2.\mathrm{starProjection}$. -/
lemma starProjection_sup_of_isOrtho {d n : ℕ} [NeZero d]
    {C₁ C₂ : Submodule ℂ (QuditSpace d n)} (h : C₁ ⟂ C₂) :
    (C₁ ⊔ C₂).starProjection = C₁.starProjection + C₂.starProjection := by
  refine quditClm_ext fun u ↦ ?_
  rw [add_apply]
  exact starProjection_sup_of_isOrtho_apply h u

/-- Pointwise orthogonal projection onto an infimum $V_1 \sqcap V_2$ of commuting orthogonal
projections. -/
private lemma starProjection_inf_of_commute_apply {d n : ℕ} [NeZero d]
    {V₁ V₂ : Submodule ℂ (QuditSpace d n)}
    (hcomm : Commute V₁.starProjection V₂.starProjection) (u : QuditSpace d n) :
    (V₁ ⊓ V₂).starProjection u = V₁.starProjection (V₂.starProjection u) := by
  have hmem1 : V₁.starProjection (V₂.starProjection u) ∈ V₁ := V₁.starProjection_apply_mem _
  have hcomm_apply : V₁.starProjection (V₂.starProjection u) =
      V₂.starProjection (V₁.starProjection u) :=
    DFunLike.congr_fun hcomm.eq u
  have hmem2 : V₁.starProjection (V₂.starProjection u) ∈ V₂ := by
    rw [hcomm_apply]
    exact V₂.starProjection_apply_mem _
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.mem_inf.mpr ⟨hmem1, hmem2⟩) ?_
  intro w hw
  rcases Submodule.mem_inf.mp hw with ⟨hw1, hw2⟩
  have hsplit : u - V₁.starProjection (V₂.starProjection u) =
      (u - V₂.starProjection u) +
        (V₂.starProjection u - V₁.starProjection (V₂.starProjection u)) := by
    abel
  rw [hsplit, inner_add_left, V₂.starProjection_inner_eq_zero u w hw2,
    V₁.starProjection_inner_eq_zero (V₂.starProjection u) w hw1, zero_add]

/-- Orthogonal projection onto an infimum $V_1 \sqcap V_2$ of commuting orthogonal projections
equals their operator product $V_1.\mathrm{starProjection} * V_2.\mathrm{starProjection}$. -/
lemma starProjection_inf_of_commute {d n : ℕ} [NeZero d]
    {V₁ V₂ : Submodule ℂ (QuditSpace d n)}
    (hcomm : Commute V₁.starProjection V₂.starProjection) :
    (V₁ ⊓ V₂).starProjection = V₁.starProjection * V₂.starProjection := by
  refine quditClm_ext fun u ↦ ?_
  rw [mul_apply_eq_comp]
  exact starProjection_inf_of_commute_apply hcomm u

/-- Orthogonal projector $P_Q = \sum_{i \in \iota} |w_i\rangle\langle w_i|$ in terms of any
finite orthonormal basis $\{|w_i\rangle\}_{i \in \iota}$ of a subspace $Q$ (`deco5Eng.tex`
line 145). -/
theorem projectorOfSubspace_eq_sum_ketBra {d n : ℕ} [NeZero d]
    (Q : Submodule ℂ (QuditSpace d n)) {ι : Type*} [Fintype ι]
    {w : ι → QuditSpace d n} (hw : Orthonormal ℂ w)
    (hspan : Q = Submodule.span ℂ (Set.range w)) :
    projectorOfSubspace Q = ∑ i : ι, ketBra (w i) (w i) := by
  classical
  have horth := orthonormal_iff_ite.mp hw
  have hleft : ∀ x ∈ Q, projectorOfSubspace Q x = (∑ i : ι, ketBra (w i) (w i)) x := by
    intro x hx
    rw [projectorOfSubspace_def, Q.starProjection_eq_self_iff.mpr hx]
    rw [hspan] at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨j, rfl⟩
      simp only [sum_apply, ketBra_apply, horth]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij]
      · simp
    | zero => simp
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      rw [map_add, ← hx₁, ← hx₂]
    | smul a x₁ _ hx₁ =>
      rw [map_smul, ← hx₁]
  have hright : ∀ y ∈ Qᗮ, projectorOfSubspace Q y = (∑ i : ι, ketBra (w i) (w i)) y := by
    intro y hy
    rw [projectorOfSubspace_def, Q.starProjection_apply_eq_zero_iff.mpr hy]
    simp only [sum_apply, ketBra_apply]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    have hiQ : w i ∈ Q := by
      rw [hspan]
      exact Submodule.subset_span (Set.mem_range_self i)
    rw [Submodule.inner_right_of_mem_orthogonal hiQ hy, zero_smul]
  refine quditClm_ext fun ψ ↦ ?_
  have hdecomp : ψ = projectorOfSubspace Q ψ + (ψ - projectorOfSubspace Q ψ) :=
    (add_sub_cancel (projectorOfSubspace Q ψ) ψ).symm
  have hmemQ : projectorOfSubspace Q ψ ∈ Q := Q.starProjection_apply_mem ψ
  have hmemOrth : ψ - projectorOfSubspace Q ψ ∈ Qᗮ :=
    Q.sub_starProjection_mem_orthogonal ψ
  calc
    projectorOfSubspace Q ψ
      = projectorOfSubspace Q (projectorOfSubspace Q ψ) +
          projectorOfSubspace Q (ψ - projectorOfSubspace Q ψ) := by
            conv_lhs => rw [hdecomp, map_add]
    _ = (∑ i : ι, ketBra (w i) (w i)) (projectorOfSubspace Q ψ) +
          (∑ i : ι, ketBra (w i) (w i)) (ψ - projectorOfSubspace Q ψ) := by
            rw [hleft _ hmemQ, hright _ hmemOrth]
    _ = (∑ i : ι, ketBra (w i) (w i)) ψ := by
            rw [← map_add, ← hdecomp]

/-- Measurement operator product formula (`deco5Eng.tex` lines 150–152):
$M_Q = 2 \sum_{i \in \iota} |w_i\rangle\langle w_i| - I =
-\prod_{i \in \iota} (I - 2 |w_i\rangle\langle w_i|)$ for any orthonormal basis
$\{|w_i\rangle\}_{i \in \iota}$ of $Q$. -/
theorem measurementOp_eq_neg_prod {d n : ℕ} [NeZero d]
    (Q : Submodule ℂ (QuditSpace d n)) {ι : Type*} [Fintype ι]
    {w : ι → QuditSpace d n} (hw : Orthonormal ℂ w)
    (hspan : Q = Submodule.span ℂ (Set.range w)) :
    measurementOp Q = -Finset.univ.noncommProd
      (fun i : ι ↦ (1 : QuditSpace d n →L[ℂ] QuditSpace d n) - (2 : ℂ) • ketBra (w i) (w i))
      (fun i _ j _ hij ↦ by
        have hij0 : ⟪w i, w j⟫_ℂ = 0 := hw.inner_eq_zero hij
        have hji0 : ⟪w j, w i⟫_ℂ = 0 := hw.inner_eq_zero (Ne.symm hij)
        change ((1 : QuditSpace d n →L[ℂ] QuditSpace d n) - (2 : ℂ) • ketBra (w i) (w i)) *
            ((1 : QuditSpace d n →L[ℂ] QuditSpace d n) - (2 : ℂ) • ketBra (w j) (w j)) =
          ((1 : QuditSpace d n →L[ℂ] QuditSpace d n) - (2 : ℂ) • ketBra (w j) (w j)) *
            ((1 : QuditSpace d n →L[ℂ] QuditSpace d n) - (2 : ℂ) • ketBra (w i) (w i))
        refine quditClm_ext fun ψ ↦ ?_
        simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, smul_apply, ketBra_apply,
          map_sub, map_smul, hij0, hji0, zero_smul]
        module) := by
  classical
  have horth := orthonormal_iff_ite.mp hw
  let f : ι → (QuditSpace d n →L[ℂ] QuditSpace d n) :=
    fun i ↦ 1 - (2 : ℂ) • ketBra (w i) (w i)
  have hf_comm : ∀ i j : ι, Commute (f i) (f j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact Commute.refl _
    · have hij0 : ⟪w i, w j⟫_ℂ = 0 := hw.inner_eq_zero hij
      have hji0 : ⟪w j, w i⟫_ℂ = 0 := hw.inner_eq_zero (Ne.symm hij)
      change f i * f j = f j * f i
      refine quditClm_ext fun ψ ↦ ?_
      simp only [f, mul_apply_eq_comp, sub_apply, one_apply_eq_self, smul_apply, ketBra_apply,
        map_sub, map_smul, hij0, hji0, zero_smul]
      module
  have hcomm_set : ((Finset.univ : Finset ι) : Set ι).Pairwise (Function.onFun Commute f) :=
    fun i _ j _ _ ↦ hf_comm i j
  have hprod : ∀ s : Finset ι,
      s.noncommProd f (hcomm_set.mono (Finset.subset_univ s)) =
        1 - (2 : ℂ) • ∑ i ∈ s, ketBra (w i) (w i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.noncommProd_empty, Finset.sum_empty, smul_zero, sub_zero]
    | @insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a f _ ha, ih, Finset.sum_insert ha]
      have hcross : ketBra (w a) (w a) * ∑ i ∈ s, ketBra (w i) (w i) = 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
        simp [horth a i, hai]
      refine quditClm_ext fun ψ ↦ ?_
      have hcrossψ : ketBra (w a) (w a) ((∑ i ∈ s, ketBra (w i) (w i)) ψ) = 0 :=
        DFunLike.congr_fun hcross ψ
      simp only [f, mul_apply_eq_comp, sub_apply, one_apply_eq_self, smul_apply, add_apply,
        map_sub, map_smul, hcrossψ, smul_zero]
      module
  rw [measurementOp_def, projectorOfSubspace_eq_sum_ketBra Q hw hspan]
  have hmain := hprod Finset.univ
  refine quditClm_ext fun ψ ↦ ?_
  have hψ : ((Finset.univ : Finset ι).noncommProd f hcomm_set) ψ =
      (1 - (2 : ℂ) • ∑ i : ι, ketBra (w i) (w i)) ψ :=
    DFunLike.congr_fun hmain ψ
  simp only [sub_apply, smul_apply, one_apply_eq_self, neg_apply]
  rw [hψ]
  simp only [sub_apply, smul_apply, one_apply_eq_self]
  module

/-- Projector onto a direct sum of orthogonal subspaces $C_1 \perp C_2$:
$P_{C_1 \oplus C_2} = P_{C_1} + P_{C_2}$ (`deco5Eng.tex` line 154). -/
lemma projectorOfSubspace_sup_of_orthogonal {d n : ℕ} [NeZero d]
    {C₁ C₂ : Submodule ℂ (QuditSpace d n)} (h : C₁ ⟂ C₂) :
    projectorOfSubspace (C₁ ⊔ C₂) = projectorOfSubspace C₁ + projectorOfSubspace C₂ := by
  simp only [projectorOfSubspace_def]
  exact starProjection_sup_of_isOrtho h

/-- Measurement operator of a direct sum of orthogonal subspaces $C_1 \perp C_2$:
$M_{C_1 \oplus C_2} = 2(P_{C_1} + P_{C_2}) - I = M_{C_1} \boxplus M_{C_2}$
(`deco5Eng.tex` line 155). -/
lemma measurementOp_sup_of_orthogonal {d n : ℕ} [NeZero d]
    {C₁ C₂ : Submodule ℂ (QuditSpace d n)} (h : C₁ ⟂ C₂) :
    measurementOp (C₁ ⊔ C₂) = symmDiffMeasurementOp (measurementOp C₁) (measurementOp C₂) := by
  have hmul : projectorOfSubspace C₁ * projectorOfSubspace C₂ = 0 := by
    simp only [projectorOfSubspace_def]
    exact h.starProjection_comp_starProjection
  rw [measurementOp_def, projectorOfSubspace_sup_of_orthogonal h, symmDiffMeasurementOp_def,
    measurementOp_def, measurementOp_def]
  set P₁ := projectorOfSubspace C₁
  set P₂ := projectorOfSubspace C₂
  refine quditClm_ext fun ψ ↦ ?_
  have hmulψ : P₁ (P₂ ψ) = 0 := DFunLike.congr_fun hmul ψ
  simp only [sub_apply, smul_apply, add_apply, one_apply_eq_self, neg_apply, mul_apply_eq_comp,
    map_sub, map_smul, hmulψ, smul_zero]
  module

/-- Conjunction projector formula (`deco5Eng.tex` line 167): when $P_{V_1}$ and $P_{V_2}$ commute,
$P_{V_1 \cap V_2} = P_{V_1} P_{V_2}$ and $M_{V_1 \cap V_2} = M_{V_1} \wedge M_2$. -/
theorem measurementOp_inf_of_commute {d n : ℕ} [NeZero d]
    {V₁ V₂ : Submodule ℂ (QuditSpace d n)}
    (hcomm : Commute (projectorOfSubspace V₁) (projectorOfSubspace V₂)) :
    projectorOfSubspace (V₁ ⊓ V₂) = projectorOfSubspace V₁ * projectorOfSubspace V₂ ∧
      measurementOp (V₁ ⊓ V₂) =
        conjMeasurementOp (projectorOfSubspace V₁) (projectorOfSubspace V₂) := by
  have hinf : projectorOfSubspace (V₁ ⊓ V₂) = projectorOfSubspace V₁ * projectorOfSubspace V₂ := by
    simp only [projectorOfSubspace_def]
    exact starProjection_inf_of_commute hcomm
  refine ⟨hinf, ?_⟩
  rw [measurementOp_def, conjMeasurementOp_def, hinf]

/-- Agreement of `measConj` with `conjMeasurementOp` on binary measurement operators
$M_{V_1}, M_{V_2}$ (`deco5Eng.tex` line 167). -/
lemma measConj_measurementOp_eq {d n : ℕ} [NeZero d]
    (V₁ V₂ : Submodule ℂ (QuditSpace d n)) :
    measConj (measurementOp V₁) (measurementOp V₂) =
      conjMeasurementOp (projectorOfSubspace V₁) (projectorOfSubspace V₂) := by
  rw [measConj_def, conjMeasurementOp_def, measurementOp_def, measurementOp_def]
  set P₁ := projectorOfSubspace V₁
  set P₂ := projectorOfSubspace V₂
  refine quditClm_ext fun ψ ↦ ?_
  simp only [sub_apply, smul_apply, add_apply, one_apply_eq_self, mul_apply_eq_comp,
    map_add, map_sub, map_smul]
  module

/-- Symmetry of subspace symmetric difference: $A \triangle B = B \triangle A$. -/
lemma symmDiffSubspace_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : Submodule ℂ H) :
    symmDiffSubspace A B = symmDiffSubspace B A := by
  rw [symmDiffSubspace_def, symmDiffSubspace_def, sup_comm, inf_comm A Bᗮ, inf_comm Aᗮ B]

/-- For orthogonal subspaces $A \perp B$, $A \triangle B = A \oplus B$. -/
lemma symmDiffSubspace_eq_sup_of_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A B : Submodule ℂ H} (h : A ⟂ B) :
    symmDiffSubspace A B = A ⊔ B := by
  have hAB : A ≤ Bᗮ := Submodule.isOrtho_iff_le.mp h
  have hBA : B ≤ Aᗮ := Submodule.isOrtho_iff_le.mp h.symm
  rw [symmDiffSubspace_def, inf_eq_left.mpr hAB, inf_eq_right.mpr hBA]

/-- Projector formula for subspace symmetric difference $A \triangle B$ (`deco5Eng.tex`
Eqs. (4)–(5)): when $P_A$ and $P_B$ commute,
$P_{A \triangle B} = P_A (I - P_B) + P_B (I - P_A)$. -/
theorem projectorOfSubspace_symmDiffSubspace {d n : ℕ} [NeZero d]
    {A B : Submodule ℂ (QuditSpace d n)}
    (hcomm : Commute (projectorOfSubspace A) (projectorOfSubspace B)) :
    projectorOfSubspace (symmDiffSubspace A B) =
      projectorOfSubspace A * (1 - projectorOfSubspace B) +
        projectorOfSubspace B * (1 - projectorOfSubspace A) := by
  have horth_piece : (A ⊓ Bᗮ) ⟂ (Aᗮ ⊓ B) := fun x hx y hy ↦
    Submodule.inner_left_of_mem_orthogonal hx.1 hy.1
  have hcomm_left : Commute A.starProjection Bᗮ.starProjection := by
    change A.starProjection * Bᗮ.starProjection = Bᗮ.starProjection * A.starProjection
    rw [B.starProjection_orthogonal']
    have hcomm' : A.starProjection * B.starProjection = B.starProjection * A.starProjection :=
      hcomm.eq
    calc
      A.starProjection * (1 - B.starProjection)
        = A.starProjection - A.starProjection * B.starProjection := mul_one_sub _ _
      _ = A.starProjection - B.starProjection * A.starProjection := by rw [hcomm']
      _ = (1 - B.starProjection) * A.starProjection := (one_sub_mul _ _).symm
  have hcomm_right : Commute Aᗮ.starProjection B.starProjection := by
    change Aᗮ.starProjection * B.starProjection = B.starProjection * Aᗮ.starProjection
    rw [A.starProjection_orthogonal']
    have hcomm' : A.starProjection * B.starProjection = B.starProjection * A.starProjection :=
      hcomm.eq
    calc
      (1 - A.starProjection) * B.starProjection
        = B.starProjection - A.starProjection * B.starProjection := one_sub_mul _ _
      _ = B.starProjection - B.starProjection * A.starProjection := by rw [hcomm']
      _ = B.starProjection * (1 - A.starProjection) := (mul_one_sub _ _).symm
  rw [symmDiffSubspace_def, projectorOfSubspace_def, starProjection_sup_of_isOrtho horth_piece,
    starProjection_inf_of_commute hcomm_left, starProjection_inf_of_commute hcomm_right,
    A.starProjection_orthogonal', B.starProjection_orthogonal']
  simp only [projectorOfSubspace_def]
  set P₁ := A.starProjection
  set P₂ := B.starProjection
  have hcomm_apply : ∀ ψ : QuditSpace d n, P₂ (P₁ ψ) = P₁ (P₂ ψ) :=
    fun ψ ↦ DFunLike.congr_fun hcomm.symm.eq ψ
  refine quditClm_ext fun ψ ↦ ?_
  simp only [add_apply, sub_apply, one_apply_eq_self, mul_apply_eq_comp, map_sub, hcomm_apply]

/-- Measurement operator identity for subspace symmetric difference (`deco5Eng.tex` Eq. (6)):
when $P_A$ and $P_B$ commute, $M_{A \triangle B} = -M_A M_B = M_A \boxplus M_B$. -/
theorem measurementOp_symmDiffSubspace_eq {d n : ℕ} [NeZero d]
    {A B : Submodule ℂ (QuditSpace d n)}
    (hcomm : Commute (projectorOfSubspace A) (projectorOfSubspace B)) :
    measurementOp (symmDiffSubspace A B) =
      symmDiffMeasurementOp (measurementOp A) (measurementOp B) := by
  rw [measurementOp_def, projectorOfSubspace_symmDiffSubspace hcomm, symmDiffMeasurementOp_def,
    measurementOp_def, measurementOp_def]
  set P₁ := projectorOfSubspace A
  set P₂ := projectorOfSubspace B
  have h21 : ∀ ψ : QuditSpace d n, P₂ (P₁ ψ) = P₁ (P₂ ψ) :=
    fun ψ ↦ DFunLike.congr_fun hcomm.symm.eq ψ
  refine quditClm_ext fun ψ ↦ ?_
  simp only [sub_apply, smul_apply, add_apply, one_apply_eq_self, neg_apply, mul_apply_eq_comp,
    map_sub, map_smul, h21]
  module

/-- Associativity of subspace symmetric difference (`deco5Eng.tex` line 176):
$(A \triangle B) \triangle C = A \triangle (B \triangle C)$ whenever $P_A, P_B, P_C$ pairwise
commute. -/
theorem symmDiffSubspace_assoc {d n : ℕ} [NeZero d]
    {A B C : Submodule ℂ (QuditSpace d n)}
    (hAB : Commute (projectorOfSubspace A) (projectorOfSubspace B))
    (hBC : Commute (projectorOfSubspace B) (projectorOfSubspace C))
    (hAC : Commute (projectorOfSubspace A) (projectorOfSubspace C)) :
    symmDiffSubspace (symmDiffSubspace A B) C = symmDiffSubspace A (symmDiffSubspace B C) := by
  have hAB_C : Commute (projectorOfSubspace (symmDiffSubspace A B)) (projectorOfSubspace C) := by
    rw [projectorOfSubspace_symmDiffSubspace hAB]
    exact (hAC.mul_left (Commute.one_left _ |>.sub_left hBC)).add_left
      (hBC.mul_left (Commute.one_left _ |>.sub_left hAC))
  have hA_BC : Commute (projectorOfSubspace A) (projectorOfSubspace (symmDiffSubspace B C)) := by
    rw [projectorOfSubspace_symmDiffSubspace hBC]
    exact (hAB.mul_right (Commute.one_right _ |>.sub_right hAC)).add_right
      (hAC.mul_right (Commute.one_right _ |>.sub_right hAB))
  refine measurementOp_injective ?_
  rw [measurementOp_symmDiffSubspace_eq hAB_C, measurementOp_symmDiffSubspace_eq hAB,
    measurementOp_symmDiffSubspace_eq hA_BC, measurementOp_symmDiffSubspace_eq hBC,
    symmDiffMeasurementOp_def, symmDiffMeasurementOp_def, symmDiffMeasurementOp_def,
    symmDiffMeasurementOp_def]
  simp only [neg_mul, mul_neg, neg_neg, mul_assoc]

end RankOneAndMeasurementAlgebra

section IteratedUnionFormulas

private lemma fin_iInf_succ {α : Type*} [CompleteLattice α] {n : ℕ} (f : Fin (n + 1) → α) :
    (⨅ i : Fin (n + 1), f i) = f 0 ⊓ ⨅ i : Fin n, f i.succ :=
  le_antisymm (le_inf (iInf_le f 0) (le_iInf fun i ↦ iInf_le f i.succ))
    (le_iInf (Fin.cases inf_le_left fun i ↦ inf_le_of_right_le (iInf_le _ i)))

private lemma fin_iSup_succ {α : Type*} [CompleteLattice α] {n : ℕ} (f : Fin (n + 1) → α) :
    (⨆ i : Fin (n + 1), f i) = f 0 ⊔ ⨆ i : Fin n, f i.succ := by
  refine le_antisymm ?_ (sup_le (le_iSup f 0) (iSup_le fun i ↦ le_iSup f i.succ))
  refine iSup_le (Fin.cases le_sup_left fun i ↦ ?_)
  exact le_sup_of_le_right (le_iSup (fun j : Fin n ↦ f j.succ) i)

private lemma projectorOfSubspace_top_eq_one (d n : ℕ) [NeZero d] :
    projectorOfSubspace (⊤ : Submodule ℂ (QuditSpace d n)) = 1 :=
  quditClm_ext fun ψ ↦ by
    rw [projectorOfSubspace_def]
    exact Submodule.starProjection_eq_self_iff.mpr trivial

private lemma commute_projectorOfSubspace_iInf {d n : ℕ} [NeZero d]
    (P : QuditSpace d n →L[ℂ] QuditSpace d n) :
    ∀ {m : ℕ} (F : Fin m → Submodule ℂ (QuditSpace d n)),
      (∀ i : Fin m, Commute P (projectorOfSubspace (F i))) →
      (∀ i j : Fin m, Commute (projectorOfSubspace (F i)) (projectorOfSubspace (F j))) →
      Commute P (projectorOfSubspace (⨅ i : Fin m, F i))
  | 0, F, _, _ => by
    have htop : (⨅ i : Fin 0, F i) = ⊤ := iInf_of_empty F
    rw [htop, projectorOfSubspace_top_eq_one]
    exact Commute.one_right P
  | m + 1, F, hPF, hFF => by
    have hcomm0Tail : Commute (projectorOfSubspace (F 0))
        (projectorOfSubspace (⨅ i : Fin m, F i.succ)) :=
      commute_projectorOfSubspace_iInf (projectorOfSubspace (F 0)) (fun i ↦ F i.succ)
        (fun i ↦ hFF 0 i.succ) (fun i j ↦ hFF i.succ j.succ)
    have hcommPTail : Commute P (projectorOfSubspace (⨅ i : Fin m, F i.succ)) :=
      commute_projectorOfSubspace_iInf P (fun i ↦ F i.succ)
        (fun i ↦ hPF i.succ) (fun i j ↦ hFF i.succ j.succ)
    rw [fin_iInf_succ F, (measurementOp_inf_of_commute hcomm0Tail).1]
    exact (hPF 0).mul_right hcommPTail

/-- Iterated conjunction $\bigwedge_{i=0}^{k-1} M_i$ of binary measurement operators
(`deco5Eng.tex` Eq. (8)). -/
noncomputable def iterConjMeas {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ∀ {k : ℕ}, (Fin k → H →L[ℂ] H) → (H →L[ℂ] H)
  | 0, _ => 1
  | _ + 1, M => measConj (M 0) (iterConjMeas (fun i ↦ M i.succ))

/-- Iterated subspace symmetric difference $\bigtriangleup_{t=0}^{m-1} V_t$ (`deco5Eng.tex`
Eq. (7)). -/
noncomputable def iterSymmDiffSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    ∀ {m : ℕ}, (Fin m → Submodule ℂ H) → Submodule ℂ H
  | 0, _ => ⊥
  | _ + 1, V => symmDiffSubspace (V 0) (iterSymmDiffSubspace (fun t ↦ V t.succ))

/-- Iterated symmetric difference $\boxplus_{t=0}^{m-1} M_t$ of binary measurement operators
(`deco5Eng.tex` Eq. (8)). -/
noncomputable def iterSymmDiffMeas {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    ∀ {m : ℕ}, (Fin m → H →L[ℂ] H) → (H →L[ℂ] H)
  | 0, _ => -1
  | _ + 1, M => symmDiffMeasurementOp (M 0) (iterSymmDiffMeas (fun t ↦ M t.succ))

/-- Iterated conjunction of commuting subspace measurement operators equals the measurement
operator of their intersection (`deco5Eng.tex` line 195 & Eq. (8)). -/
lemma iterConjMeas_measurementOp {d n : ℕ} [NeZero d] :
    ∀ {k : ℕ} (S : Fin k → Submodule ℂ (QuditSpace d n)),
      (∀ i j : Fin k, Commute (projectorOfSubspace (S i)) (projectorOfSubspace (S j))) →
      iterConjMeas (fun i : Fin k ↦ measurementOp (S i)) = measurementOp (⨅ i : Fin k, S i)
  | 0, S, _ => by
    have htop : (⨅ i : Fin 0, S i) = ⊤ := iInf_of_empty S
    rw [iterConjMeas, htop, measurementOp_def, projectorOfSubspace_top_eq_one]
    refine quditClm_ext fun ψ ↦ ?_
    simp only [sub_apply, smul_apply, one_apply_eq_self]
    module
  | k + 1, S, hcomm => by
    have ih := iterConjMeas_measurementOp (fun i : Fin k ↦ S i.succ)
      (fun i j ↦ hcomm i.succ j.succ)
    rw [iterConjMeas, ih, measConj_measurementOp_eq]
    have hcommInf : Commute (projectorOfSubspace (S 0))
        (projectorOfSubspace (⨅ i : Fin k, S i.succ)) :=
      commute_projectorOfSubspace_iInf (projectorOfSubspace (S 0)) (fun i ↦ S i.succ)
        (fun i ↦ hcomm 0 i.succ) (fun i j ↦ hcomm i.succ j.succ)
    rw [← (measurementOp_inf_of_commute hcommInf).2, ← fin_iInf_succ S]

/-- For pairwise orthogonal subspaces $\{Q_t\}_{t \in \mathrm{Fin}\,m}$, their direct sum equals
their iterated symmetric difference (`deco5Eng.tex` Eq. (7)):
$\bigoplus_{t=0}^{m-1} Q_t = \bigtriangleup_{t=0}^{m-1} Q_t$. -/
theorem iSup_eq_iterSymmDiffSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    ∀ {m : ℕ} (Q : Fin m → Submodule ℂ H),
      Pairwise (fun t₁ t₂ ↦ Q t₁ ⟂ Q t₂) →
      (⨆ t : Fin m, Q t) = iterSymmDiffSubspace Q
  | 0, Q, _ => by
    rw [iterSymmDiffSubspace, iSup_of_empty Q]
  | m + 1, Q, horth => by
    have ih := iSup_eq_iterSymmDiffSubspace (fun t : Fin m ↦ Q t.succ)
      (fun t₁ t₂ h ↦ horth (Fin.succ_inj.ne.mpr h))
    have horth0 : Q 0 ⟂ ⨆ t : Fin m, Q t.succ :=
      Submodule.isOrtho_iSup_right.mpr fun t ↦ horth (Fin.succ_ne_zero t).symm
    rw [fin_iSup_succ Q, ← symmDiffSubspace_eq_sup_of_orthogonal horth0, ih, iterSymmDiffSubspace]

/-- For pairwise orthogonal subspaces $\{Q_t\}_{t \in \mathrm{Fin}\,m}$, the binary measurement
operator of $\bigoplus_{t=0}^{m-1} Q_t$ equals $\boxplus_{t=0}^{m-1} M_{Q_t}$ (`deco5Eng.tex`
Eq. (8)). -/
theorem measurementOp_iSup_eq_iterSymmDiffMeas {d n : ℕ} [NeZero d] :
    ∀ {m : ℕ} (Q : Fin m → Submodule ℂ (QuditSpace d n)),
      Pairwise (fun t₁ t₂ ↦ Q t₁ ⟂ Q t₂) →
      measurementOp (⨆ t : Fin m, Q t) = iterSymmDiffMeas (fun t : Fin m ↦ measurementOp (Q t))
  | 0, Q, _ => by
    have hbot : (⨆ t : Fin 0, Q t) = ⊥ := iSup_of_empty Q
    rw [iterSymmDiffMeas, hbot, measurementOp_def, projectorOfSubspace_def,
      Submodule.starProjection_bot, smul_zero, zero_sub]
  | m + 1, Q, horth => by
    have ih := measurementOp_iSup_eq_iterSymmDiffMeas (fun t : Fin m ↦ Q t.succ)
      (fun t₁ t₂ h ↦ horth (Fin.succ_inj.ne.mpr h))
    have horth0 : Q 0 ⟂ ⨆ t : Fin m, Q t.succ :=
      Submodule.isOrtho_iSup_right.mpr fun t ↦ horth (Fin.succ_ne_zero t).symm
    rw [fin_iSup_succ Q, measurementOp_sup_of_orthogonal horth0, ih, iterSymmDiffMeas]

/-- For a unitary linear equivalence $T : \mathcal{H}_{d,n} \simeq_{\mathbb{C}} \mathcal{H}_{d,n}$,
the conjugated stabilizer measurement $M_{it} = T_t M_{S_i} T_t^\dagger$ equals the measurement
operator of the shifted stabilizer space $T_t(S_i)$ (`deco5Eng.tex` line 195). -/
lemma conj_measurementOp_eq_measurementOp_map {d n : ℕ} [NeZero d]
    (T : QuditSpace d n ≃ₗᵢ[ℂ] QuditSpace d n)
    (V : Submodule ℂ (QuditSpace d n)) :
    T.toContinuousLinearMap * measurementOp V * T.symm.toContinuousLinearMap =
      measurementOp (V.map T.toLinearMap) := by
  have hproj : ∀ ψ : QuditSpace d n,
      T (projectorOfSubspace V (T.symm ψ)) = projectorOfSubspace (V.map T.toLinearMap) ψ := by
    intro ψ
    rw [projectorOfSubspace_def, projectorOfSubspace_def]
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.mem_map_of_mem (V.starProjection_apply_mem (T.symm ψ))) ?_).symm
    intro w hw
    rcases Submodule.mem_map.mp hw with ⟨x, hxV, rfl⟩
    have hsub : ψ - T (V.starProjection (T.symm ψ)) =
        T (T.symm ψ - V.starProjection (T.symm ψ)) := by
      simp
    have hinner : ⟪ψ - T (V.starProjection (T.symm ψ)), T x⟫_ℂ = 0 := by
      rw [hsub, T.inner_map_map]
      exact V.starProjection_inner_eq_zero (T.symm ψ) x hxV
    exact hinner
  rw [measurementOp_def, measurementOp_def]
  refine quditClm_ext fun ψ ↦ ?_
  have h1 : (T.toContinuousLinearMap *
      ((2 : ℂ) • projectorOfSubspace V - 1) * T.symm.toContinuousLinearMap) ψ =
      (2 : ℂ) • T (projectorOfSubspace V (T.symm ψ)) - T (T.symm ψ) := by
    simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul]
    rfl
  rw [h1, hproj ψ, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- **Union/USt Subspace Symmetric-Difference Identity (`deco5Eng.tex` Eq. (7))**:
if $Q_0 = \bigcap_{i=0}^{k-1} S_i$ is stabilized by commuting subspaces $S_i$ and
$Q_t = T_t(Q_0) = \bigcap_{i=0}^{k-1} T_t(S_i)$ are pairwise orthogonal for unitary coset
operators $T_t$, then
$\mathcal{Q} = \bigoplus_{t=0}^{m-1} \bigcap_{i=0}^{k-1} T_t(S_i) =
\bigtriangleup_{t=0}^{m-1} \bigcap_{i=0}^{k-1} T_t(S_i)$. -/
theorem ustUnionCode_eq_iterSymmDiffSubspace {d n m k : ℕ} [NeZero d]
    (T : Fin m → QuditSpace d n ≃ₗᵢ[ℂ] QuditSpace d n)
    (S : Fin k → Submodule ℂ (QuditSpace d n))
    (horth : Pairwise fun t₁ t₂ : Fin m ↦
      (⨅ i : Fin k, (S i).map (T t₁).toLinearMap) ⟂
        (⨅ i : Fin k, (S i).map (T t₂).toLinearMap)) :
    (⨆ t : Fin m, ⨅ i : Fin k, (S i).map (T t).toLinearMap) =
      iterSymmDiffSubspace (fun t : Fin m ↦ ⨅ i : Fin k, (S i).map (T t).toLinearMap) :=
  iSup_eq_iterSymmDiffSubspace _ horth

/-- **Union/USt Measurement Operator Formula (`deco5Eng.tex` Eq. (8))**:
under the same hypotheses with $M_{it} = T_t M_{S_i} T_t^\dagger$,
$M_{\mathcal{Q}} = \boxplus_{t=0}^{m-1} \bigwedge_{i=0}^{k-1} M_{it}$. -/
theorem measurementOp_ustUnionCode_eq_iterSymmDiff {d n m k : ℕ} [NeZero d]
    (T : Fin m → QuditSpace d n ≃ₗᵢ[ℂ] QuditSpace d n)
    (S : Fin k → Submodule ℂ (QuditSpace d n))
    (hcomm : ∀ t : Fin m, ∀ i j : Fin k,
      Commute (projectorOfSubspace ((S i).map (T t).toLinearMap))
        (projectorOfSubspace ((S j).map (T t).toLinearMap)))
    (horth : Pairwise fun t₁ t₂ : Fin m ↦
      (⨅ i : Fin k, (S i).map (T t₁).toLinearMap) ⟂
        (⨅ i : Fin k, (S i).map (T t₂).toLinearMap)) :
    measurementOp (⨆ t : Fin m, ⨅ i : Fin k, (S i).map (T t).toLinearMap) =
      iterSymmDiffMeas (fun t : Fin m ↦ iterConjMeas fun i : Fin k ↦
        (T t).toContinuousLinearMap * measurementOp (S i) * (T t).symm.toContinuousLinearMap) := by
  rw [measurementOp_iSup_eq_iterSymmDiffMeas _ horth]
  congr 1
  ext t : 1
  have hM : (fun i : Fin k ↦
      (T t).toContinuousLinearMap * measurementOp (S i) * (T t).symm.toContinuousLinearMap) =
      fun i : Fin k ↦ measurementOp ((S i).map (T t).toLinearMap) :=
    funext fun i ↦ conj_measurementOp_eq_measurementOp_map (T t) (S i)
  rw [hM, iterConjMeas_measurementOp _ (hcomm t)]

/-- Projector formula for general non-additive and USt union codes (`deco5Eng.tex` Eq. (9)):
$P_{\mathcal{Q}} = \sum_{t \in \iota} \sum_{i \in \kappa} |T_t w_i\rangle\langle T_t w_i|$
for any unitary coset representatives $\{T_t\}_{t \in \iota}$ with pairwise orthogonal images
$T_t Q_0 \perp T_{t'} Q_0$ and any orthonormal basis $\{|w_i\rangle\}_{i \in \kappa}$ of $Q_0$. -/
theorem projectorOfSubspace_ustUnionCode {d n : ℕ} {ι κ : Type*} [NeZero d]
    [Fintype ι] [Fintype κ]
    (T : ι → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hT : ∀ t : ι, T t ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (Q₀ : Submodule ℂ (QuditSpace d n))
    (horth : Pairwise fun t₁ t₂ ↦ Q₀.map (T t₁) ⟂ Q₀.map (T t₂))
    {w : κ → QuditSpace d n} (hw : Orthonormal ℂ w)
    (hspan : Q₀ = Submodule.span ℂ (Set.range w)) :
    projectorOfSubspace (ustUnionCode T Q₀ horth).subspace =
      ∑ t : ι, ∑ i : κ, ketBra (T t (w i)) (T t (w i)) := by
  have hwQ : ∀ i : κ, w i ∈ Q₀ := fun i ↦ by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hbasis : Orthonormal ℂ (fun p : ι × κ ↦ T p.1 (w p.2)) :=
    orthonormal_ust_basis T hT Q₀ horth hw hwQ
  have htotal : (ustUnionCode T Q₀ horth).subspace =
      Submodule.span ℂ (Set.range fun p : ι × κ ↦ T p.1 (w p.2)) :=
    subspace_ustUnionCode_eq_span T Q₀ horth hspan
  rw [projectorOfSubspace_eq_sum_ketBra (ustUnionCode T Q₀ horth).subspace hbasis htotal,
    ← Fintype.sum_prod_type']

private lemma adjoint_pow_mul_pow_eq_one {d n : ℕ} [NeZero d]
    {g : QuditSpace d n →ₗ[ℂ] QuditSpace d n}
    (hunit : g ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n)) :
    ∀ r : ℕ, LinearMap.adjoint g ^ r * g ^ r = 1
  | 0 => by simp
  | r + 1 => by
    have hadj1 : LinearMap.adjoint g * g = 1 := (Unitary.mem_iff.mp hunit).1
    calc
      LinearMap.adjoint g ^ (r + 1) * g ^ (r + 1)
        = LinearMap.adjoint g ^ r * (LinearMap.adjoint g * g) * g ^ r := by
            rw [pow_succ (LinearMap.adjoint g) r, pow_succ' g r]
            simp only [mul_assoc]
      _ = LinearMap.adjoint g ^ r * g ^ r := by rw [hadj1, mul_one]
      _ = 1 := adjoint_pow_mul_pow_eq_one hunit r

private lemma orderOf_pos_of_isPauliOp {d n : ℕ} [NeZero d]
    {g : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (hg : IsPauliOp g) :
    0 < orderOf g := by
  let f : ℕ → pauliGroupFinset d n := fun r ↦
    ⟨g ^ r, (mem_pauliGroupFinset_iff _).mpr (hg.pow r)⟩
  have hnot : ¬ Function.Injective f := not_injective_infinite_finite f
  rw [Function.not_injective_iff] at hnot
  rcases hnot with ⟨a, b, hab, hne⟩
  have heq : g ^ a = g ^ b := congr_arg Subtype.val hab
  have hcancel : ∀ {x y : ℕ}, x < y → g ^ x = g ^ y → g ^ (y - x) = 1 := by
    intro x y hxy hpow
    have hsum : x + (y - x) = y := Nat.add_sub_of_le hxy.le
    calc
      g ^ (y - x)
        = (LinearMap.adjoint g ^ x * g ^ x) * g ^ (y - x) := by
            rw [adjoint_pow_mul_pow_eq_one hg.mem_unitary x, one_mul]
      _ = LinearMap.adjoint g ^ x * g ^ (x + (y - x)) := by
            rw [mul_assoc, ← pow_add]
      _ = LinearMap.adjoint g ^ x * g ^ x := by rw [hsum, ← hpow]
      _ = 1 := adjoint_pow_mul_pow_eq_one hg.mem_unitary x
  rw [orderOf_pos_iff, isOfFinOrder_iff_pow_eq_one]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨b - a, Nat.sub_pos_of_lt hlt, hcancel hlt heq⟩
  · exact ⟨a - b, Nat.sub_pos_of_lt hgt, hcancel hgt heq.symm⟩

private lemma projectorOfSubspace_stabilizedSubspace_singleton {d n : ℕ} [NeZero d]
    {g : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (hg : IsPauliOp g) (ψ : QuditSpace d n) :
    projectorOfSubspace (stabilizedSubspace d n {g}) ψ =
      (orderOf g : ℂ)⁻¹ • ∑ r ∈ Finset.range (orderOf g), (g ^ r) ψ := by
  have ho_pos : 0 < orderOf g := orderOf_pos_of_isPauliOp hg
  have ho_ne : (orderOf g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ho_pos.ne'
  have hadj1 : LinearMap.adjoint g * g = 1 := (Unitary.mem_iff.mp hg.mem_unitary).1
  have hmem :
      ((orderOf g : ℂ)⁻¹ • ∑ r ∈ Finset.range (orderOf g), (g ^ r) ψ) ∈
        stabilizedSubspace d n {g} := by
    rw [mem_stabilizedSubspace_iff]
    intro g' hg'
    rw [Set.mem_singleton_iff] at hg'
    subst g'
    rw [map_smul, map_sum]
    congr 1
    have hstep : ∀ r ∈ Finset.range (orderOf g), g ((g ^ r) ψ) = (g ^ (r + 1)) ψ := by
      intro r _
      rw [pow_succ']
      rfl
    rw [Finset.sum_congr rfl hstep]
    have h1 : (∑ r ∈ Finset.range (orderOf g), (g ^ r) ψ) + ψ =
        ∑ r ∈ Finset.range (orderOf g + 1), (g ^ r) ψ := by
      have h := (Finset.sum_range_succ (fun r ↦ (g ^ r) ψ) (orderOf g)).symm
      rw [pow_orderOf_eq_one] at h
      exact h
    have h2 : (∑ r ∈ Finset.range (orderOf g), (g ^ (r + 1)) ψ) + ψ =
        ∑ r ∈ Finset.range (orderOf g + 1), (g ^ r) ψ := by
      have h := (Finset.sum_range_succ' (fun r ↦ (g ^ r) ψ) (orderOf g)).symm
      rw [pow_zero] at h
      exact h
    exact add_right_cancel (h2.trans h1.symm)
  have horth : ∀ w ∈ stabilizedSubspace d n {g},
      ⟪ψ - ((orderOf g : ℂ)⁻¹ • ∑ r ∈ Finset.range (orderOf g), (g ^ r) ψ), w⟫_ℂ = 0 := by
    intro w hw
    have hgw : g w = w := (mem_stabilizedSubspace_iff d n {g} w).mp hw g (Set.mem_singleton g)
    have hadj_w : LinearMap.adjoint g w = w := by
      calc
        LinearMap.adjoint g w = LinearMap.adjoint g (g w) := by rw [hgw]
        _ = (LinearMap.adjoint g * g) w := rfl
        _ = w := by
              rw [hadj1]
              rfl
    have hadj_pow_w : ∀ r : ℕ, LinearMap.adjoint (g ^ r) w = w := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hmul : LinearMap.adjoint (g ^ (r + 1)) =
            LinearMap.adjoint g * LinearMap.adjoint (g ^ r) := by
          change star (g ^ r * g) = star g * star (g ^ r)
          exact star_mul _ _
        rw [hmul, mul_apply_eq_comp, ih, hadj_w]
    have hinner_r : ∀ r ∈ Finset.range (orderOf g), ⟪(g ^ r) ψ, w⟫_ℂ = ⟪ψ, w⟫_ℂ := by
      intro r _
      rw [← LinearMap.adjoint_inner_right (g ^ r) ψ w, hadj_pow_w r]
    rw [inner_sub_left, inner_smul_left, sum_inner, Finset.sum_congr rfl hinner_r,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hstar_inv : starRingEnd ℂ ((orderOf g : ℂ)⁻¹) = (orderOf g : ℂ)⁻¹ := by
      rw [map_inv₀, map_natCast]
    rw [hstar_inv, ← mul_assoc, inv_mul_cancel₀ ho_ne, one_mul, sub_self]
  rw [projectorOfSubspace_def]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth

/-- Orthogonal projectors onto `+1`-eigenspaces of commuting Pauli operators commute
(`deco5Eng.tex` Section IV, lines 195–202). -/
lemma commute_projectorOfSubspace_stabilizedSubspace_singleton {d n : ℕ} [NeZero d]
    {g₁ g₂ : QuditSpace d n →ₗ[ℂ] QuditSpace d n}
    (hg₁ : IsPauliOp g₁) (hg₂ : IsPauliOp g₂) (hcomm : g₁ * g₂ = g₂ * g₁) :
    Commute (projectorOfSubspace (stabilizedSubspace d n {g₁}))
      (projectorOfSubspace (stabilizedSubspace d n {g₂})) := by
  change projectorOfSubspace (stabilizedSubspace d n {g₁}) *
      projectorOfSubspace (stabilizedSubspace d n {g₂}) =
    projectorOfSubspace (stabilizedSubspace d n {g₂}) *
      projectorOfSubspace (stabilizedSubspace d n {g₁})
  refine quditClm_ext fun ψ ↦ ?_
  simp only [mul_apply_eq_comp,
    projectorOfSubspace_stabilizedSubspace_singleton hg₁,
    projectorOfSubspace_stabilizedSubspace_singleton hg₂,
    map_smul, map_sum, smul_smul, Finset.smul_sum]
  rw [mul_comm (orderOf g₁ : ℂ)⁻¹ (orderOf g₂ : ℂ)⁻¹, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  congr 1
  have hc : Commute g₁ g₂ := hcomm
  have hpow : g₁ ^ r₂ * g₂ ^ r₁ = g₂ ^ r₁ * g₁ ^ r₂ :=
    (hc.pow_left r₂ |>.pow_right r₁).eq
  exact congr_arg (fun T : QuditSpace d n →ₗ[ℂ] QuditSpace d n ↦ T ψ) hpow

/-- Linear isometry equivalence induced by the $l$-th unitary CWS word operator $w_l$. -/
noncomputable def CWSCode.wordOpLinearIsometryEquiv {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (l : Fin K) :
    QuditSpace d n ≃ₗᵢ[ℂ] QuditSpace d n where
  toLinearEquiv :=
    { Q.wordOp l with
      invFun := LinearMap.adjoint (Q.wordOp l)
      left_inv := fun ψ ↦ by
        change (LinearMap.adjoint (Q.wordOp l) * Q.wordOp l) ψ = ψ
        rw [Q.adjoint_mul_wordOp l]
        rfl
      right_inv := fun ψ ↦ by
        change (Q.wordOp l * LinearMap.adjoint (Q.wordOp l)) ψ = ψ
        rw [Q.wordOp_mul_adjoint l]
        rfl }
  norm_map' := norm_map_of_mem_unitary (Q.wordOp_mem_unitary l)

/-- Mapping a singleton `+1`-eigenspace $P(\{g\})$ by a unitary operator $T$ yields
$P(\{T g T^\dagger\})$ (`deco5Eng.tex` line 195). -/
lemma map_stabilizedSubspace_singleton_unitary {d n : ℕ} [NeZero d]
    {T : QuditSpace d n →ₗ[ℂ] QuditSpace d n}
    (hT : T ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (g : QuditSpace d n →ₗ[ℂ] QuditSpace d n) :
    (stabilizedSubspace d n {g}).map T =
      stabilizedSubspace d n {T * g * LinearMap.adjoint T} := by
  have hadj1 : LinearMap.adjoint T * T = 1 := (Unitary.mem_iff.mp hT).1
  have hadj2 : T * LinearMap.adjoint T = 1 := (Unitary.mem_iff.mp hT).2
  refine le_antisymm ?_ ?_
  · rintro y hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    rw [mem_stabilizedSubspace_iff]
    intro g' hg'
    rw [Set.mem_singleton_iff] at hg'
    subst g'
    have hgx : g x = x := (mem_stabilizedSubspace_iff d n {g} x).mp hx g (Set.mem_singleton g)
    calc
      (T * g * LinearMap.adjoint T) (T x)
        = T (g ((LinearMap.adjoint T * T) x)) := rfl
      _ = T (g x) := by
            rw [hadj1]
            rfl
      _ = T x := by rw [hgx]
  · intro y hy
    have hy' : (T * g * LinearMap.adjoint T) y = y :=
      (mem_stabilizedSubspace_iff d n _ y).mp hy _ (Set.mem_singleton _)
    refine Submodule.mem_map.mpr ⟨LinearMap.adjoint T y, ?_, ?_⟩
    · rw [mem_stabilizedSubspace_iff]
      intro g' hg'
      rw [Set.mem_singleton_iff] at hg'
      subst g'
      calc
        g (LinearMap.adjoint T y)
          = (LinearMap.adjoint T * T) (g (LinearMap.adjoint T y)) := by
              rw [hadj1]
              rfl
        _ = LinearMap.adjoint T ((T * g * LinearMap.adjoint T) y) := rfl
        _ = LinearMap.adjoint T y := by rw [hy']
    · calc
        T (LinearMap.adjoint T y) = (T * LinearMap.adjoint T) y := rfl
        _ = y := by
            rw [hadj2]
            rfl

end IteratedUnionFormulas

end Papers.arxiv_1204_2218

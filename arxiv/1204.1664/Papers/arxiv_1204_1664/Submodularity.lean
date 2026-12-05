module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Huszár, David Duvenaud,
   "Optimally-Weighted Herding is Bayesian Quadrature", arXiv:1204.1664v3,
   https://arxiv.org/abs/1204.1664. Original paper copyright (c) 2012-2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_1204_1664.BayesianQuadrature
public import TauCeti.Order.Lattice.Submodular

/-!
# Submodularity and Sequential Bayesian Quadrature

Formalization of Section 5 of Huszár and Duvenaud (UAI 2012; `arXiv:1204.1664v3`, 2016),
*Optimally-Weighted Herding is Bayesian Quadrature*.

## Main declarations

* `IsDiminishingReturnsSubmodular`, `isDiminishingReturnsSubmodular_iff_isSubmodular_and_monotone`,
  `IsApproxSubmodular`: diminishing-returns submodularity (Eq. 34), equivalence with
  `TauCeti.IsSubmodular s ∧ Monotone s`, and $\epsilon$-approximate submodularity (Eq. 35).
* `featureSpan`, `bqSetErrorSq`, `bqSetError`, `bqVarianceReduction`, `bqErrorReduction`:
  feature subspaces, squared/unsquared BQ set errors, and error reduction functions.
* `herdingSetMean`, `herdingSetErrorSq`, `herdingSetError`, `herdingSetErrorReductionSq`,
  `herdingSetErrorReduction`: set-indexed kernel herding empirical mean and MMD error reductions.
* `bqVarianceReduction_insert_sub`, `isApproxSubmodular_bqVarianceReduction_norm_sq`,
  `bqVarianceReduction_insert_sub_le_norm_proj_sub`,
  `bqVarianceReduction_single_atom_coherence_bound`,
  `isDiminishingReturnsSubmodular_bqVarianceReduction_of_pairwise_inner_eq_zero`: rank-one
  update and universal, two-subspace, single-atom ($|B| \le 1$, $k = 1$), and orthogonal bounds.
* `offDiagIncoherency`, `diagInclusiveIncoherency`: Eq. 36 incoherency definitions.
* `greedy_approx_submodular_geom_bound`, `greedy_approx_submodular_bound`: Eq. 37 greedy bounds.
* `featureSpan_featureVec_image_eq_sampleSubspace`,
  `bqSetErrorSq_featureVec_meanElement_eq_bqVarianceSq`,
  `bqVarianceReduction_featureVec_meanElement_eq`,
  `herdingSetErrorSq_featureVec_meanElement_eq`: RKHS bridges.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_1204_1664

/-! ### Diminishing-returns submodularity and approximate submodularity -/

/-- Diminishing-returns submodularity: $s(B \cup \{x\}) - s(B) \le s(A \cup \{x\}) - s(A)$ for
all $A \subseteq B$ and $x \in X$. -/
def IsDiminishingReturnsSubmodular {X : Type*} [DecidableEq X] (s : Finset X → ℝ) : Prop :=
  ∀ ⦃A B : Finset X⦄, A ⊆ B → ∀ x : X, s (insert x B) - s B ≤ s (insert x A) - s A

/-- Unfolding characterization of `IsDiminishingReturnsSubmodular`. -/
theorem isDiminishingReturnsSubmodular_def {X : Type*} [DecidableEq X] (s : Finset X → ℝ) :
    IsDiminishingReturnsSubmodular s ↔
      ∀ ⦃A B : Finset X⦄, A ⊆ B → ∀ x : X, s (insert x B) - s B ≤ s (insert x A) - s A := by rfl

/-- Diminishing-returns submodularity implies nondecreasing single-element insertions. -/
theorem IsDiminishingReturnsSubmodular.le_insert {X : Type*} [DecidableEq X]
    {s : Finset X → ℝ} (hs : IsDiminishingReturnsSubmodular s) (A : Finset X) (x : X) :
    s A ≤ s (insert x A) := by
  have h := hs (Finset.subset_insert x A) x; rw [Finset.insert_idem, sub_self] at h; linarith

/-- Diminishing-returns submodularity implies set monotonicity. -/
theorem IsDiminishingReturnsSubmodular.mono_set {X : Type*} [DecidableEq X]
    {s : Finset X → ℝ} (hs : IsDiminishingReturnsSubmodular s) : Monotone s := by
  intro A B hAB
  have h_union : ∀ C : Finset X, s A ≤ s (C ∪ A) := fun C ↦ by
    induction C using Finset.induction_on with
    | empty => simp
    | @insert x C _ ih => rw [Finset.insert_union]; exact ih.trans (hs.le_insert (C ∪ A) x)
  simpa [Finset.union_eq_left.mpr hAB] using h_union B

/-- Equivalence between diminishing-returns submodularity and `TauCeti.IsSubmodular s ∧
Monotone s`. -/
theorem isDiminishingReturnsSubmodular_iff_isSubmodular_and_monotone
    {X : Type*} [DecidableEq X] (s : Finset X → ℝ) :
    IsDiminishingReturnsSubmodular s ↔ TauCeti.IsSubmodular s ∧ Monotone s := by
  constructor
  · intro hs; refine ⟨(TauCeti.isSubmodular_def s).mpr fun A B ↦ ?_, hs.mono_set⟩
    have h_step : ∀ C : Finset X, s (C ∪ B) - s B ≤ s (C ∪ (A ∩ B)) - s (A ∩ B) := fun C ↦ by
      induction C using Finset.induction_on with
      | empty => simp
      | @insert x C _ ih =>
        have hsub : C ∪ (A ∩ B) ⊆ C ∪ B :=
          Finset.union_subset_union Finset.Subset.rfl Finset.inter_subset_right
        have hx := hs hsub x; simp only [Finset.insert_union] at hx ⊢; linarith
    have hC := h_step (A \ B)
    rw [Finset.sdiff_union_self_eq_union, Finset.sdiff_union_inter A B] at hC
    change s (A ⊔ B) - s B ≤ s A - s (A ⊓ B) at hC; linarith
  · rintro ⟨hsub, hmono⟩ A B hAB x
    by_cases hxB : x ∈ B
    · rw [Finset.insert_eq_of_mem hxB, sub_self]; linarith [hmono (Finset.subset_insert x A)]
    · have h_sup : insert x A ⊔ B = insert x B := by
        rw [Finset.insert_union, Finset.union_eq_right.mpr hAB]
      have h_inf : insert x A ⊓ B = A := by
        rw [Finset.insert_inter_of_notMem hxB, Finset.inter_eq_left.mpr hAB]
      have h := hsub.apply (insert x A) B; rw [h_sup, h_inf] at h; linarith

/-- $\epsilon$-approximate submodularity:
$s(B \cup \{x\}) - s(B) - \epsilon \le s(A \cup \{x\}) - s(A)$ for $A \subseteq B$, $x \in X$. -/
def IsApproxSubmodular {X : Type*} [DecidableEq X] (ε : ℝ) (s : Finset X → ℝ) : Prop :=
  ∀ ⦃A B : Finset X⦄, A ⊆ B → ∀ x : X, s (insert x B) - s B - ε ≤ s (insert x A) - s A

/-- Unfolding characterization of `IsApproxSubmodular`. -/
theorem isApproxSubmodular_def {X : Type*} [DecidableEq X] (ε : ℝ) (s : Finset X → ℝ) :
    IsApproxSubmodular ε s ↔
      ∀ ⦃A B : Finset X⦄, A ⊆ B → ∀ x : X, s (insert x B) - s B - ε ≤ s (insert x A) - s A := by rfl

/-- Approximate submodularity at $\epsilon = 0$ coincides with `IsDiminishingReturnsSubmodular`. -/
@[simp] theorem isApproxSubmodular_zero_iff {X : Type*} [DecidableEq X] (s : Finset X → ℝ) :
    IsApproxSubmodular 0 s ↔ IsDiminishingReturnsSubmodular s := by
  simp [IsApproxSubmodular, IsDiminishingReturnsSubmodular]

/-- Approximate submodularity is monotone in $\epsilon$. -/
theorem IsApproxSubmodular.of_le {X : Type*} [DecidableEq X] {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    {s : Finset X → ℝ} (hs : IsApproxSubmodular ε₁ s) : IsApproxSubmodular ε₂ s :=
  fun _ _ hAB x ↦ by linarith [hs hAB x]

/-- Any diminishing-returns submodular function is $\epsilon$-approximately submodular for
$\epsilon \ge 0$. -/
theorem IsDiminishingReturnsSubmodular.isApproxSubmodular {X : Type*} [DecidableEq X]
    {ε : ℝ} (hε : 0 ≤ ε) {s : Finset X → ℝ} (hs : IsDiminishingReturnsSubmodular s) :
    IsApproxSubmodular ε s := ((isApproxSubmodular_zero_iff s).mpr hs).of_le hε

/-! ### Feature subspaces, BQ set errors, and kernel herding set errors -/

section FeatureProjection

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Finite-dimensional subspace of $H$ spanned by $\{\phi(x) : x \in A\}$. -/
def featureSpan (φ : X → H) (A : Finset X) : Submodule ℝ H := Submodule.span ℝ (φ '' (A : Set X))

/-- Unfolding characterization of `featureSpan`. -/
theorem featureSpan_def (φ : X → H) (A : Finset X) :
    featureSpan φ A = Submodule.span ℝ (φ '' (A : Set X)) := by rfl

/-- The feature span of `∅` is `⊥`. -/
@[simp] theorem featureSpan_empty (φ : X → H) : featureSpan φ (∅ : Finset X) = ⊥ := by
  simp [featureSpan]

/-- Monotonicity of `featureSpan` under subset inclusion. -/
theorem featureSpan_mono (φ : X → H) {A B : Finset X} (hAB : A ⊆ B) :
    featureSpan φ A ≤ featureSpan φ B :=
      Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hAB))

/-- Membership $\phi(x) \in \mathrm{featureSpan}\,\phi\,A$ for $x \in A$. -/
theorem mem_featureSpan_of_mem (φ : X → H) {A : Finset X} {x : X} (hx : x ∈ A) :
    φ x ∈ featureSpan φ A := Submodule.subset_span ⟨x, Finset.mem_coe.mpr hx, rfl⟩

/-- Finite-dimensionality of `featureSpan φ A` for a finite set `A : Finset X`. -/
instance instFiniteDimensionalFeatureSpan (φ : X → H) (A : Finset X) :
    FiniteDimensional ℝ (featureSpan φ A) :=
  FiniteDimensional.span_of_finite ℝ (A.finite_toSet.image φ)

/-- Completeness of the finite-dimensional subspace `featureSpan φ A`. -/
instance instCompleteSpaceFeatureSpan (φ : X → H) (A : Finset X) :
    CompleteSpace (featureSpan φ A) := FiniteDimensional.completeSpace ℝ (featureSpan φ A)

/-- Topological closedness of the finite-dimensional subspace `featureSpan φ A`. -/
instance instIsClosedFeatureSpan (φ : X → H) (A : Finset X) :
    IsClosed (featureSpan φ A : Set H) := Submodule.isClosed_of_finiteDimensional (featureSpan φ A)

/-- Orthogonal projection existence on `featureSpan φ A`. -/
instance instHasOrthogonalProjectionFeatureSpan (φ : X → H) (A : Finset X) :
    (featureSpan φ A).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (featureSpan φ A)

/-- Bayesian quadrature squared set error $\epsilon^2_{\mathrm{BQ}}(A) = \|\mu - P_A \mu\|^2$. -/
noncomputable def bqSetErrorSq (φ : X → H) (μ : H) (A : Finset X) : ℝ :=
  ‖μ - (featureSpan φ A).starProjection μ‖ ^ 2

/-- Unfolding characterization of `bqSetErrorSq`. -/
theorem bqSetErrorSq_def (φ : X → H) (μ : H) (A : Finset X) :
    bqSetErrorSq φ μ A = ‖μ - (featureSpan φ A).starProjection μ‖ ^ 2 := by rfl

/-- At `∅`, `bqSetErrorSq` equals $\|\mu\|^2$. -/
@[simp] theorem bqSetErrorSq_empty (φ : X → H) (μ : H) : bqSetErrorSq φ μ ∅ = ‖μ‖ ^ 2 := by
  simp [bqSetErrorSq]

/-- Nonnegativity of `bqSetErrorSq`. -/
theorem bqSetErrorSq_nonneg (φ : X → H) (μ : H) (A : Finset X) : 0 ≤ bqSetErrorSq φ μ A :=
    sq_nonneg _

/-- Pythagorean identity $\epsilon^2_{\mathrm{BQ}}(A) = \|\mu\|^2 - \|P_A \mu\|^2$. -/
theorem bqSetErrorSq_eq_sub_norm_starProjection_sq (φ : X → H) (μ : H) (A : Finset X) :
    bqSetErrorSq φ μ A = ‖μ‖ ^ 2 - ‖(featureSpan φ A).starProjection μ‖ ^ 2 := by
  have h := (featureSpan φ A).norm_sq_eq_add_norm_sq_starProjection μ
  rw [(featureSpan φ A).starProjection_orthogonal_val] at h; rw [bqSetErrorSq]; linarith

/-- Upper bound `bqSetErrorSq φ μ A ≤ ‖μ‖ ^ 2`. -/
theorem bqSetErrorSq_le_norm_sq (φ : X → H) (μ : H) (A : Finset X) :
    bqSetErrorSq φ μ A ≤ ‖μ‖ ^ 2 := by
  rw [bqSetErrorSq_eq_sub_norm_starProjection_sq]
  linarith [sq_nonneg ‖(featureSpan φ A).starProjection μ‖]

/-- Tower property $P_A(P_B \mu) = P_A \mu$ for $A \subseteq B$. -/
theorem featureSpan_starProjection_of_subset (φ : X → H) (μ : H) {A B : Finset X} (hAB : A ⊆ B) :
    (featureSpan φ A).starProjection ((featureSpan φ B).starProjection μ) =
      (featureSpan φ A).starProjection μ :=
  congr($((featureSpan φ A).starProjection_comp_starProjection_of_le (featureSpan_mono φ hAB)) μ)

/-- Monotonicity of $\|P_A \mu\|$ in $A$. -/
theorem norm_featureSpan_starProjection_mono (φ : X → H) (μ : H) {A B : Finset X} (hAB : A ⊆ B) :
    ‖(featureSpan φ A).starProjection μ‖ ≤ ‖(featureSpan φ B).starProjection μ‖ := by
  rw [← featureSpan_starProjection_of_subset φ μ hAB]
  exact (featureSpan φ A).norm_starProjection_apply_le _

/-- Antitonicity of `bqSetErrorSq` with respect to subset inclusion. -/
theorem bqSetErrorSq_anti (φ : X → H) (μ : H) : Antitone (bqSetErrorSq φ μ) := fun A B hAB ↦ by
  rw [bqSetErrorSq_eq_sub_norm_starProjection_sq, bqSetErrorSq_eq_sub_norm_starProjection_sq]
  linarith [(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (norm_featureSpan_starProjection_mono φ μ hAB)]

/-- Any linear combination $\sum_{x \in A} w(x) \phi(x)$ lies in `featureSpan φ A`. -/
theorem sum_smul_mem_featureSpan (φ : X → H) (A : Finset X) (w : X → ℝ) :
    (∑ x ∈ A, w x • φ x) ∈ featureSpan φ A :=
  Submodule.sum_mem _ fun _ hx ↦ Submodule.smul_mem _ _ (mem_featureSpan_of_mem φ hx)

/-- Every element of `featureSpan φ A` is a finite linear combination $\sum_{x \in A} w(x) \phi(x)$.
-/
theorem exists_sum_smul_eq_of_mem_featureSpan (φ : X → H) (A : Finset X) {v : H}
    (hv : v ∈ featureSpan φ A) : ∃ w : X → ℝ, v = ∑ x ∈ A, w x • φ x := by
  classical
  rcases (Finsupp.mem_span_image_iff_linearCombination ℝ).mp hv with ⟨c, hc, rfl⟩
  refine ⟨c, ?_⟩; rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_subset (fun x hx ↦ Finset.mem_coe.mp (hc hx)) fun x _ hx ↦ by
    simp [Finsupp.notMem_support_iff.mp hx]

/-- Optimality lower bound `bqSetErrorSq φ μ A ≤ ‖μ - ∑ x ∈ A, w x • φ x‖ ^ 2`. -/
theorem bqSetErrorSq_le_norm_sub_sum (φ : X → H) (μ : H) (A : Finset X) (w : X → ℝ) :
    bqSetErrorSq φ μ A ≤ ‖μ - ∑ x ∈ A, w x • φ x‖ ^ 2 := by
  let S := featureSpan φ A; let v := ∑ x ∈ A, w x • φ x
  have horth : ⟪μ - S.starProjection μ, S.starProjection μ - v⟫_ℝ = 0 :=
    S.starProjection_inner_eq_zero μ _
      (S.sub_mem (S.starProjection_apply_mem μ) (sum_smul_mem_featureSpan φ A w))
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (μ - S.starProjection μ) (S.starProjection μ - v) horth
  rw [sub_add_sub_cancel] at hpyth; rw [bqSetErrorSq]
  nlinarith [hpyth, sq_nonneg ‖S.starProjection μ - v‖]

/-- Attainment of `bqSetErrorSq φ μ A` by some weight function $w : X \to \mathbb{R}$. -/
theorem exists_sum_smul_bqSetErrorSq_eq (φ : X → H) (μ : H) (A : Finset X) :
    ∃ w : X → ℝ, bqSetErrorSq φ μ A = ‖μ - ∑ x ∈ A, w x • φ x‖ ^ 2 := by
  obtain ⟨w, hw⟩ := exists_sum_smul_eq_of_mem_featureSpan φ A
    ((featureSpan φ A).starProjection_apply_mem μ)
  exact ⟨w, by rw [bqSetErrorSq, hw]⟩

/-- Variational characterization $\epsilon^2_{\mathrm{BQ}}(A) =
\inf_w \|\mu - \sum_{x \in A} w(x) \phi(x)\|^2$. -/
theorem bqSetErrorSq_eq_iInf_norm_sub_sum_sq (φ : X → H) (μ : H) (A : Finset X) :
    bqSetErrorSq φ μ A = ⨅ w : X → ℝ, ‖μ - ∑ x ∈ A, w x • φ x‖ ^ 2 := by
  refine le_antisymm (le_ciInf (bqSetErrorSq_le_norm_sub_sum φ μ A)) ?_
  obtain ⟨w₀, hw₀⟩ := exists_sum_smul_bqSetErrorSq_eq φ μ A
  rw [hw₀]; exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ sq_nonneg _⟩ w₀

/-- Unsquared Bayesian quadrature set error
$\epsilon_{\mathrm{BQ}}(A) = \sqrt{\epsilon^2_{\mathrm{BQ}}(A)}$. -/
noncomputable def bqSetError (φ : X → H) (μ : H) (A : Finset X) : ℝ :=
  Real.sqrt (bqSetErrorSq φ μ A)

/-- Unfolding characterization of `bqSetError`. -/
theorem bqSetError_def (φ : X → H) (μ : H) (A : Finset X) :
    bqSetError φ μ A = Real.sqrt (bqSetErrorSq φ μ A) := by rfl

/-- Norm identity `bqSetError φ μ A = ‖μ - (featureSpan φ A).starProjection μ‖`. -/
theorem bqSetError_eq_norm (φ : X → H) (μ : H) (A : Finset X) :
    bqSetError φ μ A = ‖μ - (featureSpan φ A).starProjection μ‖ := by
  rw [bqSetError_def, bqSetErrorSq_def, Real.sqrt_sq (norm_nonneg _)]

/-- At `∅`, `bqSetError` equals $\|\mu\|$. -/
@[simp] theorem bqSetError_empty (φ : X → H) (μ : H) : bqSetError φ μ ∅ = ‖μ‖ := by
  simp [bqSetError_eq_norm]

/-- Nonnegativity of `bqSetError`. -/
theorem bqSetError_nonneg (φ : X → H) (μ : H) (A : Finset X) : 0 ≤ bqSetError φ μ A :=
  Real.sqrt_nonneg _

/-- Squaring `bqSetError` yields `bqSetErrorSq`. -/
theorem bqSetError_sq (φ : X → H) (μ : H) (A : Finset X) :
    bqSetError φ μ A ^ 2 = bqSetErrorSq φ μ A := Real.sq_sqrt (bqSetErrorSq_nonneg φ μ A)

/-- Antitonicity of `bqSetError` with respect to subset inclusion. -/
theorem bqSetError_antitone (φ : X → H) (μ : H) : Antitone (bqSetError φ μ) :=
  fun _ _ hAB ↦ Real.sqrt_le_sqrt (bqSetErrorSq_anti φ μ hAB)

/-- Unsquared Bayesian quadrature error reduction
$\epsilon_{\mathrm{BQ}}(\emptyset) - \epsilon_{\mathrm{BQ}}(A)$. -/
noncomputable def bqErrorReduction (φ : X → H) (μ : H) (A : Finset X) : ℝ :=
  bqSetError φ μ ∅ - bqSetError φ μ A

/-- Unfolding characterization of `bqErrorReduction`. -/
theorem bqErrorReduction_def (φ : X → H) (μ : H) (A : Finset X) :
    bqErrorReduction φ μ A = bqSetError φ μ ∅ - bqSetError φ μ A := by rfl

/-- At `∅`, `bqErrorReduction` vanishes. -/
@[simp] theorem bqErrorReduction_empty (φ : X → H) (μ : H) : bqErrorReduction φ μ ∅ = 0 := by
  simp [bqErrorReduction_def]

/-- Nonnegativity of `bqErrorReduction`. -/
theorem bqErrorReduction_nonneg (φ : X → H) (μ : H) (A : Finset X) :
    0 ≤ bqErrorReduction φ μ A := sub_nonneg.mpr (bqSetError_antitone φ μ (Finset.empty_subset A))

/-- Monotonicity of `bqErrorReduction` with respect to subset inclusion. -/
theorem bqErrorReduction_mono (φ : X → H) (μ : H) : Monotone (bqErrorReduction φ μ) :=
  fun _ _ hAB ↦ sub_le_sub_left (bqSetError_antitone φ μ hAB) _

/-- Bayesian quadrature variance reduction
$s(A) = \epsilon^2_{\mathrm{BQ}}(\emptyset) - \epsilon^2_{\mathrm{BQ}}(A)$. -/
noncomputable def bqVarianceReduction (φ : X → H) (μ : H) (A : Finset X) : ℝ :=
  bqSetErrorSq φ μ ∅ - bqSetErrorSq φ μ A

/-- Unfolding characterization of `bqVarianceReduction`. -/
theorem bqVarianceReduction_def (φ : X → H) (μ : H) (A : Finset X) :
    bqVarianceReduction φ μ A = bqSetErrorSq φ μ ∅ - bqSetErrorSq φ μ A := by rfl

/-- Projection norm identity `bqVarianceReduction φ μ A = ‖(featureSpan φ A).starProjection μ‖ ^ 2`.
-/
theorem bqVarianceReduction_eq_norm_starProjection_sq (φ : X → H) (μ : H) (A : Finset X) :
    bqVarianceReduction φ μ A = ‖(featureSpan φ A).starProjection μ‖ ^ 2 := by
  rw [bqVarianceReduction, bqSetErrorSq_empty, bqSetErrorSq_eq_sub_norm_starProjection_sq]; ring

/-- At `∅`, `bqVarianceReduction` vanishes. -/
@[simp] theorem bqVarianceReduction_empty (φ : X → H) (μ : H) : bqVarianceReduction φ μ ∅ = 0 := by
  simp [bqVarianceReduction]

/-- Nonnegativity of `bqVarianceReduction`. -/
theorem bqVarianceReduction_nonneg (φ : X → H) (μ : H) (A : Finset X) :
    0 ≤ bqVarianceReduction φ μ A := by
  rw [bqVarianceReduction_eq_norm_starProjection_sq]; exact sq_nonneg _

/-- Upper bound `bqVarianceReduction φ μ A ≤ ‖μ‖ ^ 2`. -/
theorem bqVarianceReduction_le_norm_sq (φ : X → H) (μ : H) (A : Finset X) :
    bqVarianceReduction φ μ A ≤ ‖μ‖ ^ 2 := by
  rw [bqVarianceReduction, bqSetErrorSq_empty]; linarith [bqSetErrorSq_nonneg φ μ A]

/-- Monotonicity of `bqVarianceReduction` with respect to subset inclusion. -/
theorem bqVarianceReduction_mono (φ : X → H) (μ : H) : Monotone (bqVarianceReduction φ μ) :=
  fun _ _ hAB ↦ by rw [bqVarianceReduction,
    bqVarianceReduction]; linarith [bqSetErrorSq_anti φ μ hAB]

/-- Minimizing the squared BQ set error over candidate next points is equivalent to maximizing
the BQ variance reduction. -/
theorem isMinOn_bqSetErrorSq_iff_isMaxOn_bqVarianceReduction [DecidableEq X]
    (φ : X → H) (μ : H) (A : Finset X) (s : Set X) (xNew : X) :
    IsMinOn (fun z : X ↦ bqSetErrorSq φ μ (insert z A)) s xNew ↔
      IsMaxOn (fun z : X ↦ bqVarianceReduction φ μ (insert z A)) s xNew := by
  simp only [isMinOn_iff, isMaxOn_iff, bqVarianceReduction_def, sub_le_sub_iff_left]

/-- Minimizing the unsquared BQ set error over candidate next points is equivalent to maximizing
the BQ variance reduction. -/
theorem isMinOn_bqSetError_iff_isMaxOn_bqVarianceReduction [DecidableEq X]
    (φ : X → H) (μ : H) (A : Finset X) (s : Set X) (xNew : X) :
    IsMinOn (fun z : X ↦ bqSetError φ μ (insert z A)) s xNew ↔
      IsMaxOn (fun z : X ↦ bqVarianceReduction φ μ (insert z A)) s xNew := by
  rw [← isMinOn_bqSetErrorSq_iff_isMaxOn_bqVarianceReduction]
  simp only [isMinOn_iff, bqSetError_def]
  exact forall₂_congr fun z _ ↦ Real.sqrt_le_sqrt_iff (bqSetErrorSq_nonneg φ μ _)

/-- Orthogonal rank-one update for projection onto `featureSpan φ (insert x A)`. -/
theorem featureSpan_insert_starProjection [DecidableEq X] (φ : X → H) (μ : H) (A : Finset X)
    (x : X) :
    (featureSpan φ (insert x A)).starProjection μ =
      (featureSpan φ A).starProjection μ +
        (ℝ ∙ (φ x - (featureSpan φ A).starProjection (φ x))).starProjection μ := by
  let K := featureSpan φ A; let K' := featureSpan φ (insert x A)
  let v := φ x - K.starProjection (φ x); let p := K.starProjection μ + (ℝ ∙ v).starProjection μ
  have hKK' : K ≤ K' := featureSpan_mono φ (Finset.subset_insert x A)
  have hv_orth : v ∈ Kᗮ := K.sub_starProjection_mem_orthogonal (φ x)
  have hpv_orth : (ℝ ∙ v).starProjection μ ∈ Kᗮ :=
    ((Submodule.span_singleton_le_iff_mem v Kᗮ).mpr hv_orth) ((ℝ ∙ v).starProjection_apply_mem μ)
  have hv_mem : v ∈ K' := K'.sub_mem (mem_featureSpan_of_mem φ (Finset.mem_insert_self x A))
    (hKK' (K.starProjection_apply_mem (φ x)))
  have hp_mem : p ∈ K' := K'.add_mem (hKK' (K.starProjection_apply_mem μ))
    (((Submodule.span_singleton_le_iff_mem v K').mpr hv_mem) ((ℝ ∙ v).starProjection_apply_mem μ))
  have h_inner_K : ∀ u ∈ K, ⟪μ - p, u⟫_ℝ = 0 := fun u hu ↦ by
    rw [show μ - p = (μ - K.starProjection μ) - (ℝ ∙ v).starProjection μ from
      sub_add_eq_sub_sub _ _ _, inner_sub_left, K.starProjection_inner_eq_zero μ u hu,
      inner_eq_zero_symm.mp ((K.mem_orthogonal _).mp hpv_orth u hu), sub_zero]
  have h_inner_v : ⟪μ - p, v⟫_ℝ = 0 := by
    rw [show μ - p = (μ - (ℝ ∙ v).starProjection μ) - K.starProjection μ by dsimp [p]; abel,
      inner_sub_left,
        (ℝ ∙ v).starProjection_inner_eq_zero μ v (Submodule.mem_span_singleton_self v),
      (K.mem_orthogonal _).mp hv_orth _ (K.starProjection_apply_mem μ), sub_zero]
  have h_inner_φx : ⟪μ - p, φ x⟫_ℝ = 0 := by
    rw [show φ x = K.starProjection (φ x) + v from (add_sub_cancel _ _).symm, inner_add_right,
      h_inner_K _ (K.starProjection_apply_mem (φ x)), h_inner_v, add_zero]
  refine K'.eq_starProjection_of_mem_of_inner_eq_zero hp_mem fun w hw ↦ ?_
  induction hw using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨z, hz, rfl⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hzA
    · exact h_inner_φx
    · exact h_inner_K (φ z) (mem_featureSpan_of_mem φ hzA)
  | zero => simp
  | add y₁ y₂ _ _ ih₁ ih₂ => rw [inner_add_right, ih₁, ih₂, add_zero]
  | smul c y _ ih => rw [inner_smul_right, ih, mul_zero]

private theorem norm_starProjection_singleton (v μ : H) :
    ‖(ℝ ∙ v).starProjection μ‖ = |⟪μ, v⟫_ℝ| / ‖v‖ := by
  rw [Submodule.starProjection_singleton ℝ μ, RCLike.ofReal_real_eq_id, id_eq, norm_smul,
    Real.norm_eq_abs, abs_div, abs_sq, real_inner_comm v μ]
  by_cases hv : v = 0
  · simp [hv]
  · have h_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv; field_simp [h_ne]

private theorem norm_starProjection_singleton_sq (v μ : H) :
    ‖(ℝ ∙ v).starProjection μ‖ ^ 2 = ⟪μ, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 := by
  rw [norm_starProjection_singleton, div_pow, sq_abs]

/-- Exact one-step marginal gain formula for `bqVarianceReduction`. -/
theorem bqVarianceReduction_insert_sub [DecidableEq X] (φ : X → H) (μ : H) (A : Finset X)
    (x : X) :
    bqVarianceReduction φ μ (insert x A) - bqVarianceReduction φ μ A =
      ⟪μ, φ x - (featureSpan φ A).starProjection (φ x)⟫_ℝ ^ 2 /
        ‖φ x - (featureSpan φ A).starProjection (φ x)‖ ^ 2 := by
  let K := featureSpan φ A; let v := φ x - K.starProjection (φ x)
  rw [bqVarianceReduction_eq_norm_starProjection_sq, bqVarianceReduction_eq_norm_starProjection_sq,
    featureSpan_insert_starProjection]
  have hpv_orth : (ℝ ∙ v).starProjection μ ∈ Kᗮ :=
    ((Submodule.span_singleton_le_iff_mem v Kᗮ).mpr (K.sub_starProjection_mem_orthogonal (φ x)))
      ((ℝ ∙ v).starProjection_apply_mem μ)
  have h_inner_zero : ⟪K.starProjection μ, (ℝ ∙ v).starProjection μ⟫_ℝ = 0 :=
    (K.mem_orthogonal _).mp hpv_orth _ (K.starProjection_apply_mem μ)
  have h_pyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (K.starProjection μ) ((ℝ ∙ v).starProjection μ) h_inner_zero
  nlinarith [h_pyth, norm_starProjection_singleton_sq v μ]

/-- Bessel's inequality for any pair of orthogonal vectors $u, v \in H$. -/
theorem add_sq_inner_div_norm_sq_le_of_inner_eq_zero {u v : H} (huv : ⟪u, v⟫_ℝ = 0) (μ : H) :
    ⟪μ, u⟫_ℝ ^ 2 / ‖u‖ ^ 2 + ⟪μ, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 ≤ ‖μ‖ ^ 2 := by
  let pu := (ℝ ∙ u).starProjection μ; let pv := (ℝ ∙ v).starProjection μ
  rw [← norm_starProjection_singleton_sq u μ, ← norm_starProjection_singleton_sq v μ]
  have hpu_orth : pu ∈ (ℝ ∙ v)ᗮ := ((Submodule.span_singleton_le_iff_mem u (ℝ ∙ v)ᗮ).mpr
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr huv))
      ((ℝ ∙ u).starProjection_apply_mem μ)
  have hpupv : ⟪pu, pv⟫_ℝ = 0 := inner_eq_zero_symm.mp
    (((ℝ ∙ v).mem_orthogonal pu).mp hpu_orth pv ((ℝ ∙ v).starProjection_apply_mem μ))
  have h_res : ⟪pu + pv, μ - (pu + pv)⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_add_right, show μ - (pu + pv) = (μ - pu) - pv by abel,
      inner_sub_left,
        (ℝ ∙ u).starProjection_inner_eq_zero μ pu ((ℝ ∙ u).starProjection_apply_mem μ),
      inner_eq_zero_symm.mp hpupv, sub_zero, show (μ - pu) - pv = (μ - pv) - pu by abel,
      inner_sub_left,
        (ℝ ∙ v).starProjection_inner_eq_zero μ pv ((ℝ ∙ v).starProjection_apply_mem μ),
      hpupv, sub_zero, add_zero]
  have h_pyth1 :=
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (pu + pv) (μ - (pu + pv)) h_res
  rw [add_sub_cancel] at h_pyth1
  have h_pyth2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero pu pv hpupv
  nlinarith [h_pyth1, h_pyth2, sq_nonneg ‖μ - (pu + pv)‖]

private theorem sq_sub_rot_sq_le {c s α β : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 ≤ s) :
    α ^ 2 - (c * α + s * β) ^ 2 ≤ s * (α ^ 2 + β ^ 2) := by
  have h_id : (s * α ^ 2 - 2 * c * α * β - s * β ^ 2) ^ 2 +
      (c * α ^ 2 + 2 * s * α * β - c * β ^ 2) ^ 2 = (c ^ 2 + s ^ 2) * (α ^ 2 + β ^ 2) ^ 2 := by ring
  rw [hcs, one_mul] at h_id
  have h_sq : (s * α ^ 2 - 2 * c * α * β - s * β ^ 2) ^ 2 ≤ (α ^ 2 + β ^ 2) ^ 2 := by
    linarith [sq_nonneg (c * α ^ 2 + 2 * s * α * β - c * β ^ 2)]
  have h_le := (abs_le_of_sq_le_sq' h_sq (by positivity)).2
  have h_eq : α ^ 2 - (c * α + s * β) ^ 2 =
      (1 - c ^ 2 - s ^ 2) * α ^ 2 + s * (s * α ^ 2 - 2 * c * α * β - s * β ^ 2) := by ring
  rw [h_eq, show 1 - c ^ 2 - s ^ 2 = 0 by linarith, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left h_le hs

/-- Universal $\|\mu\|^2$-approximate submodularity of `bqVarianceReduction`. -/
theorem isApproxSubmodular_bqVarianceReduction_norm_sq [DecidableEq X] (φ : X → H) (μ : H) :
    IsApproxSubmodular (‖μ‖ ^ 2) (bqVarianceReduction φ μ) := fun A B _ x ↦ by
  linarith [bqVarianceReduction_le_norm_sq φ μ (insert x B), bqVarianceReduction_nonneg φ μ B,
    bqVarianceReduction_mono φ μ (Finset.subset_insert x A)]

/-- General two-subspace increment bound for `bqVarianceReduction`. -/
theorem bqVarianceReduction_insert_sub_le_norm_proj_sub [DecidableEq X] (φ : X → H) (μ : H)
    {A B : Finset X} (hAB : A ⊆ B) (x : X) :
    (bqVarianceReduction φ μ (insert x B) - bqVarianceReduction φ μ B) -
        (bqVarianceReduction φ μ (insert x A) - bqVarianceReduction φ μ A) ≤
      (‖(featureSpan φ B).starProjection (φ x) - (featureSpan φ A).starProjection (φ x)‖ /
        ‖φ x - (featureSpan φ A).starProjection (φ x)‖) * ‖μ‖ ^ 2 := by
  let KA := featureSpan φ A; let KB := featureSpan φ B
  let rB := φ x - KB.starProjection (φ x); let d :=
    KB.starProjection (φ x) - KA.starProjection (φ x)
  let rA := φ x - KA.starProjection (φ x)
  rw [bqVarianceReduction_insert_sub φ μ B x, bqVarianceReduction_insert_sub φ μ A x]
  change ⟪μ, rB⟫_ℝ ^ 2 / ‖rB‖ ^ 2 - ⟪μ, rA⟫_ℝ ^ 2 / ‖rA‖ ^ 2 ≤ (‖d‖ / ‖rA‖) * ‖μ‖ ^ 2
  have h_add : rB + d = rA := sub_add_sub_cancel (φ x) (KB.starProjection (φ x)) _
  have hd_mem : d ∈ KB := KB.sub_mem (KB.starProjection_apply_mem (φ x))
    (featureSpan_mono φ hAB (KA.starProjection_apply_mem (φ x)))
  have hrB_orth : ⟪rB, d⟫_ℝ = 0 := KB.starProjection_inner_eq_zero (φ x) d hd_mem
  have h_pyth_rA : ‖rA‖ ^ 2 = ‖rB‖ ^ 2 + ‖d‖ ^ 2 := by
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero rB d hrB_orth
    rw [h_add] at hp; nlinarith [hp]
  by_cases hrB_zero : rB = 0
  · rw [show ⟪μ, rB⟫_ℝ ^ 2 / ‖rB‖ ^ 2 = 0 by simp [hrB_zero], zero_sub]
    have h2 : 0 ≤ ⟪μ, rA⟫_ℝ ^ 2 / ‖rA‖ ^ 2 := by positivity
    have h3 : 0 ≤ (‖d‖ / ‖rA‖) * ‖μ‖ ^ 2 := by positivity
    linarith
  · by_cases hd_zero : d = 0
    · have hrA_eq : rA = rB := by rw [← h_add, hd_zero, add_zero]
      simp [hd_zero, hrA_eq]
    · have hrB_pos : 0 < ‖rB‖ := norm_pos_iff.mpr hrB_zero
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_zero
      have hrA_sq_pos : 0 < ‖rA‖ ^ 2 := by nlinarith [h_pyth_rA]
      have hrA_ne : ‖rA‖ ≠ 0 := fun h ↦ by simp [h] at hrA_sq_pos
      let c := ‖rB‖ / ‖rA‖; let s := ‖d‖ / ‖rA‖
      let α := ⟪μ, rB⟫_ℝ / ‖rB‖; let β := ⟪μ, d⟫_ℝ / ‖d‖
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        dsimp [c, s]; rw [div_pow, div_pow, ← add_div, ← h_pyth_rA, div_self (ne_of_gt hrA_sq_pos)]
      have hs_nonneg : 0 ≤ s := div_nonneg (norm_nonneg d) (norm_nonneg rA)
      have h_rot := sq_sub_rot_sq_le (α := α) (β := β) hcs hs_nonneg
      have h_lhs : α ^ 2 - (c * α + s * β) ^ 2 =
          ⟪μ, rB⟫_ℝ ^ 2 / ‖rB‖ ^ 2 - ⟪μ, rA⟫_ℝ ^ 2 / ‖rA‖ ^ 2 := by
        have h_comb : c * α + s * β = ⟪μ, rA⟫_ℝ / ‖rA‖ := by
          dsimp [c, s, α, β]; rw [← h_add, inner_add_right]
          field_simp [ne_of_gt hrB_pos, ne_of_gt hd_pos, hrA_ne]
        rw [h_comb]; dsimp [α]; rw [div_pow, div_pow]
      have h_bessel : α ^ 2 + β ^ 2 ≤ ‖μ‖ ^ 2 := by
        dsimp [α, β]; rw [div_pow, div_pow]
        exact add_sq_inner_div_norm_sq_le_of_inner_eq_zero hrB_orth μ
      rw [← h_lhs]; exact h_rot.trans (mul_le_mul_of_nonneg_left h_bessel hs_nonneg)

/-- Single-atom ($|B| \le 1$, i.e. $k = 1$) coherence bound for `bqVarianceReduction`. -/
theorem bqVarianceReduction_single_atom_coherence_bound [DecidableEq X] (φ : X → H) (μ : H)
    {A B : Finset X} (hAB : A ⊆ B) (hB : B.card ≤ 1) (x : X) {r : ℝ} (hr : 0 ≤ r)
    (h_coh : ∀ b ∈ B, b ≠ x → |⟪φ b, φ x⟫_ℝ| ≤ r * ‖φ b‖ * ‖φ x‖) :
    (bqVarianceReduction φ μ (insert x B) - bqVarianceReduction φ μ B) -
        (bqVarianceReduction φ μ (insert x A) - bqVarianceReduction φ μ A) ≤ r * ‖μ‖ ^ 2 := by
  by_cases h_eq : A = B
  · subst h_eq; rw [sub_self]; positivity
  · have hA_lt : A.card < B.card := Finset.card_lt_card (lt_of_le_of_ne hAB h_eq)
    have hA_zero : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hA_zero; obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (by omega : B.card = 1)
    by_cases hbx : b = x
    · subst hbx; rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self b), sub_self, zero_sub]
      have h_gain := bqVarianceReduction_mono φ μ (Finset.empty_subset (insert b ∅))
      have h_nonneg : 0 ≤ r * ‖μ‖ ^ 2 := by positivity
      linarith
    · have h_two := bqVarianceReduction_insert_sub_le_norm_proj_sub φ μ (Finset.empty_subset {b}) x
      simp only [featureSpan_empty, Submodule.starProjection_bot, zero_apply, sub_zero] at h_two
      have h_span_b : featureSpan φ {b} = ℝ ∙ (φ b) := by simp [featureSpan]
      have h_proj_eq : (featureSpan φ {b}).starProjection (φ x) =
          (ℝ ∙ (φ b)).starProjection (φ x) :=
        (featureSpan φ {b}).eq_starProjection_of_mem_orthogonal
          (by rw [h_span_b]; exact (ℝ ∙ (φ b)).starProjection_apply_mem (φ x))
          (by rw [h_span_b]; exact (ℝ ∙ (φ b)).sub_starProjection_mem_orthogonal (φ x))
      rw [h_proj_eq, norm_starProjection_singleton, real_inner_comm (φ b) (φ x), div_div] at h_two
      have h_ratio_le : |⟪φ b, φ x⟫_ℝ| / (‖φ b‖ * ‖φ x‖) ≤ r := by
        by_cases h_denom : ‖φ b‖ * ‖φ x‖ = 0
        · rw [h_denom, div_zero]; exact hr
        · have h_pos : 0 < ‖φ b‖ * ‖φ x‖ :=
            lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm h_denom)
          rw [div_le_iff₀ h_pos, ← mul_assoc]; exact h_coh b (Finset.mem_singleton_self b) hbx
      exact h_two.trans (mul_le_mul_of_nonneg_right h_ratio_le (sq_nonneg ‖μ‖))

/-- Exact diminishing-returns submodularity of `bqVarianceReduction` for pairwise orthogonal
feature vectors. -/
theorem isDiminishingReturnsSubmodular_bqVarianceReduction_of_pairwise_inner_eq_zero
    [DecidableEq X] (φ : X → H) (μ : H) (h_orth : ∀ x y : X, x ≠ y → ⟪φ x, φ y⟫_ℝ = 0) :
    IsDiminishingReturnsSubmodular (bqVarianceReduction φ μ) := by
  intro A B hAB x
  by_cases hxB : x ∈ B
  · rw [Finset.insert_eq_of_mem hxB, sub_self]
    linarith [bqVarianceReduction_mono φ μ (Finset.subset_insert x A)]
  · have h_proj_zero : ∀ C : Finset X, x ∉ C → (featureSpan φ C).starProjection (φ x) = 0 := by
      intro C hxC; rw [Submodule.starProjection_apply_eq_zero_iff]; intro w hw
      induction hw using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨z, hz, rfl⟩; exact h_orth z x (fun h ↦ hxC (h ▸ Finset.mem_coe.mp hz))
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
      | smul c y _ ih => rw [real_inner_smul_left, ih, mul_zero]
    have h_two := bqVarianceReduction_insert_sub_le_norm_proj_sub φ μ hAB x
    rw [h_proj_zero B hxB, h_proj_zero A (fun h ↦ hxB (hAB h)), sub_self, norm_zero, zero_div,
      zero_mul] at h_two
    linarith

/-- Set-indexed kernel herding empirical mean $|A|^{-1} \sum_{x \in A} \phi(x)$. -/
noncomputable def herdingSetMean (φ : X → H) (A : Finset X) : H :=
  ((A.card : ℝ)⁻¹) • ∑ x ∈ A, φ x

/-- Unfolding characterization of `herdingSetMean`. -/
theorem herdingSetMean_def (φ : X → H) (A : Finset X) :
    herdingSetMean φ A = ((A.card : ℝ)⁻¹) • ∑ x ∈ A, φ x := by rfl

/-- At `∅`, `herdingSetMean` vanishes. -/
@[simp] theorem herdingSetMean_empty (φ : X → H) : herdingSetMean φ (∅ : Finset X) = 0 := by
  simp [herdingSetMean_def]

/-- `herdingSetMean φ A` belongs to `featureSpan φ A`. -/
theorem herdingSetMean_mem_featureSpan (φ : X → H) (A : Finset X) :
    herdingSetMean φ A ∈ featureSpan φ A :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ hx ↦ mem_featureSpan_of_mem φ hx)

/-- Squared kernel herding set error $\|\mu - |A|^{-1} \sum_{x \in A} \phi(x)\|^2$. -/
noncomputable def herdingSetErrorSq (φ : X → H) (μ : H) (A : Finset X) : ℝ :=
  ‖μ - herdingSetMean φ A‖ ^ 2

/-- Unfolding characterization of `herdingSetErrorSq`. -/
theorem herdingSetErrorSq_def (φ : X → H) (μ : H) (A : Finset X) :
    herdingSetErrorSq φ μ A = ‖μ - herdingSetMean φ A‖ ^ 2 := by rfl

/-- At `∅`, `herdingSetErrorSq` equals $\|\mu\|^2$. -/
@[simp] theorem herdingSetErrorSq_empty (φ : X → H) (μ : H) : herdingSetErrorSq φ μ ∅ = ‖μ‖ ^ 2 :=
  by simp [herdingSetErrorSq_def]

/-- Nonnegativity of `herdingSetErrorSq`. -/
theorem herdingSetErrorSq_nonneg (φ : X → H) (μ : H) (A : Finset X) :
    0 ≤ herdingSetErrorSq φ μ A := sq_nonneg _

/-- Dominance `bqSetErrorSq φ μ A ≤ herdingSetErrorSq φ μ A`. -/
theorem bqSetErrorSq_le_herdingSetErrorSq (φ : X → H) (μ : H) (A : Finset X) :
    bqSetErrorSq φ μ A ≤ herdingSetErrorSq φ μ A := by
  rw [herdingSetErrorSq_def, herdingSetMean_def, Finset.smul_sum]
  exact bqSetErrorSq_le_norm_sub_sum φ μ A _

/-- Unsquared kernel herding set error $\|\mu - |A|^{-1} \sum_{x \in A} \phi(x)\|$. -/
noncomputable def herdingSetError (φ : X → H) (μ : H) (A : Finset X) : ℝ :=
  ‖μ - herdingSetMean φ A‖

/-- Unfolding characterization of `herdingSetError`. -/
theorem herdingSetError_def (φ : X → H) (μ : H) (A : Finset X) :
    herdingSetError φ μ A = ‖μ - herdingSetMean φ A‖ := by rfl

/-- At `∅`, `herdingSetError` equals $\|\mu\|$. -/
@[simp] theorem herdingSetError_empty (φ : X → H) (μ : H) : herdingSetError φ μ ∅ = ‖μ‖ := by
  simp [herdingSetError_def]

/-- Nonnegativity of `herdingSetError`. -/
theorem herdingSetError_nonneg (φ : X → H) (μ : H) (A : Finset X) :
    0 ≤ herdingSetError φ μ A := norm_nonneg _

/-- Squaring `herdingSetError` recovers `herdingSetErrorSq`. -/
theorem herdingSetError_sq (φ : X → H) (μ : H) (A : Finset X) :
    herdingSetError φ μ A ^ 2 = herdingSetErrorSq φ μ A := by rfl

/-- Squared kernel herding error reduction
$\epsilon^2_{\mathrm{herding}}(\emptyset) - \epsilon^2_{\mathrm{herding}}(A)$. -/
noncomputable def herdingSetErrorReductionSq (φ : X → H) (μ : H) (A : Finset X) : ℝ :=
  herdingSetErrorSq φ μ ∅ - herdingSetErrorSq φ μ A

/-- Unfolding characterization of `herdingSetErrorReductionSq`. -/
theorem herdingSetErrorReductionSq_def (φ : X → H) (μ : H) (A : Finset X) :
    herdingSetErrorReductionSq φ μ A = herdingSetErrorSq φ μ ∅ - herdingSetErrorSq φ μ A := by rfl

/-- At `∅`, `herdingSetErrorReductionSq` vanishes. -/
@[simp] theorem herdingSetErrorReductionSq_empty (φ : X → H) (μ : H) :
    herdingSetErrorReductionSq φ μ ∅ = 0 := by simp [herdingSetErrorReductionSq_def]

/-- Unsquared kernel herding error reduction
$\epsilon_{\mathrm{herding}}(\emptyset) - \epsilon_{\mathrm{herding}}(A)$. -/
noncomputable def herdingSetErrorReduction (φ : X → H) (μ : H) (A : Finset X) : ℝ :=
  herdingSetError φ μ ∅ - herdingSetError φ μ A

/-- Unfolding characterization of `herdingSetErrorReduction`. -/
theorem herdingSetErrorReduction_def (φ : X → H) (μ : H) (A : Finset X) :
    herdingSetErrorReduction φ μ A = herdingSetError φ μ ∅ - herdingSetError φ μ A := by rfl

/-- At `∅`, `herdingSetErrorReduction` vanishes. -/
@[simp] theorem herdingSetErrorReduction_empty (φ : X → H) (μ : H) :
    herdingSetErrorReduction φ μ ∅ = 0 := by simp [herdingSetErrorReduction_def]

end FeatureProjection

/-! ### Incoherency definitions: off-diagonal mutual coherence vs. diagonal-inclusive maximum -/

/-- Standard off-diagonal mutual coherence of $k$ over $P \subseteq X$. -/
noncomputable def offDiagIncoherency {X : Type*} (k : X → X → ℝ) (P : Finset X) : ℝ :=
  sSup ((fun p : X × X ↦ |k p.1 p.2| / Real.sqrt (k p.1 p.1 * k p.2 p.2)) ''
    {p : X × X | p.1 ∈ P ∧ p.2 ∈ P ∧ p.1 ≠ p.2} ∪ {0})

/-- Unfolding characterization of `offDiagIncoherency`. -/
theorem offDiagIncoherency_def {X : Type*} (k : X → X → ℝ) (P : Finset X) :
    offDiagIncoherency k P =
      sSup ((fun p : X × X ↦ |k p.1 p.2| / Real.sqrt (k p.1 p.1 * k p.2 p.2)) ''
        {p : X × X | p.1 ∈ P ∧ p.2 ∈ P ∧ p.1 ≠ p.2} ∪ {0}) := by rfl

/-- Literal diagonal-inclusive incoherency expression from Equation (36). -/
noncomputable def diagInclusiveIncoherency {X : Type*} (k : X → X → ℝ) (P : Finset X) : ℝ :=
  sSup ((fun p : X × X ↦ k p.1 p.2 / Real.sqrt (k p.1 p.1 * k p.2 p.2)) ''
    {p : X × X | p.1 ∈ P ∧ p.2 ∈ P} ∪ {0})

/-- Unfolding characterization of `diagInclusiveIncoherency`. -/
theorem diagInclusiveIncoherency_def {X : Type*} (k : X → X → ℝ) (P : Finset X) :
    diagInclusiveIncoherency k P =
      sSup ((fun p : X × X ↦ k p.1 p.2 / Real.sqrt (k p.1 p.1 * k p.2 p.2)) ''
        {p : X × X | p.1 ∈ P ∧ p.2 ∈ P} ∪ {0}) := by rfl

private theorem finite_offDiag_set {X : Type*} (k : X → X → ℝ) (P : Finset X) :
    ((fun p : X × X ↦ |k p.1 p.2| / Real.sqrt (k p.1 p.1 * k p.2 p.2)) ''
      {p : X × X | p.1 ∈ P ∧ p.2 ∈ P ∧ p.1 ≠ p.2} ∪ {0}).Finite :=
  ((P ×ˢ P).finite_toSet.subset fun _ hp ↦ by
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]; exact ⟨hp.1, hp.2.1⟩).image _
    |>.union (Set.finite_singleton 0)

private theorem finite_diagInclusive_set {X : Type*} (k : X → X → ℝ) (P : Finset X) :
    ((fun p : X × X ↦ k p.1 p.2 / Real.sqrt (k p.1 p.1 * k p.2 p.2)) ''
      {p : X × X | p.1 ∈ P ∧ p.2 ∈ P} ∪ {0}).Finite :=
  ((P ×ˢ P).finite_toSet.subset fun _ hp ↦ by
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]; exact ⟨hp.1, hp.2⟩).image _
    |>.union (Set.finite_singleton 0)

/-- Nonnegativity of `offDiagIncoherency`. -/
theorem offDiagIncoherency_nonneg {X : Type*} (k : X → X → ℝ) (P : Finset X) :
    0 ≤ offDiagIncoherency k P :=
  le_csSup (finite_offDiag_set k P).bddAbove (Set.mem_union_right _ (Set.mem_singleton 0))

/-- Upper bound for distinct pairs $x, y \in P$ by `offDiagIncoherency k P`. -/
theorem le_offDiagIncoherency_of_mem {X : Type*} (k : X → X → ℝ)
    {P : Finset X} {x y : X} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    |k x y| / Real.sqrt (k x x * k y y) ≤ offDiagIncoherency k P :=
  le_csSup (finite_offDiag_set k P).bddAbove (Set.mem_union_left _ ⟨(x, y), ⟨hx, hy, hxy⟩, rfl⟩)

/-- Characterization `offDiagIncoherency k P ≤ r` for $r \ge 0$. -/
theorem offDiagIncoherency_le_iff {X : Type*} (k : X → X → ℝ) (P : Finset X) {r : ℝ} (hr : 0 ≤ r) :
    offDiagIncoherency k P ≤ r ↔
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → |k x y| / Real.sqrt (k x x * k y y) ≤ r := by
  refine ⟨fun h x hx y hy hxy ↦ (le_offDiagIncoherency_of_mem k hx hy hxy).trans h, fun h ↦ ?_⟩
  refine csSup_le ⟨0, Set.mem_union_right _ (Set.mem_singleton 0)⟩ ?_
  rintro v (⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩ | hv)
  · exact h x hx y hy hxy
  · rw [Set.mem_singleton_iff.mp hv]; exact hr

/-- Under Cauchy–Schwarz, `diagInclusiveIncoherency k P = 1` whenever some $x \in P$ has
$k(x, x) > 0$. -/
theorem diagInclusiveIncoherency_eq_one_of_cauchy_schwarz {X : Type*} (k : X → X → ℝ)
    (P : Finset X) (h_pos : ∃ x ∈ P, 0 < k x x)
    (h_cs : ∀ x ∈ P, ∀ y ∈ P, k x y ≤ Real.sqrt (k x x * k y y)) :
    diagInclusiveIncoherency k P = 1 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, Set.mem_union_right _ (Set.mem_singleton 0)⟩ ?_
    rintro v (⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ | hv)
    · dsimp only
      by_cases h_denom : Real.sqrt (k x x * k y y) = 0
      · rw [h_denom, div_zero]; exact zero_le_one
      · exact (div_le_one (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h_denom))).mpr
          (h_cs x hx y hy)
    · rw [Set.mem_singleton_iff.mp hv]; exact zero_le_one
  · rcases h_pos with ⟨x₀, hx₀, hkx₀⟩
    have h_diag : k x₀ x₀ / Real.sqrt (k x₀ x₀ * k x₀ x₀) = 1 := by
      rw [Real.sqrt_mul_self (le_of_lt hkx₀), div_self (ne_of_gt hkx₀)]
    rw [← h_diag]
    exact le_csSup (finite_diagInclusive_set k P).bddAbove
      (Set.mem_union_left _ ⟨(x₀, x₀), ⟨hx₀, hx₀⟩, rfl⟩)

/-- For any feature map $\phi : X \to H$ with a nonzero vector in $P$,
`diagInclusiveIncoherency (fun x y ↦ ⟪φ x, φ y⟫_ℝ) P = 1`. -/
theorem diagInclusiveIncoherency_inner_eq_one {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : X → H) (P : Finset X) (h_pos : ∃ x ∈ P, φ x ≠ 0) :
    diagInclusiveIncoherency (fun x y ↦ ⟪φ x, φ y⟫_ℝ) P = 1 := by
  refine diagInclusiveIncoherency_eq_one_of_cauchy_schwarz _ P ?_ ?_
  · rcases h_pos with ⟨x₀, hx₀, hne⟩
    exact ⟨x₀, hx₀, by
      rw [real_inner_self_eq_norm_mul_norm]
      exact mul_pos (norm_pos_iff.mpr hne) (norm_pos_iff.mpr hne)⟩
  · intro x _ y _
    rw [real_inner_self_eq_norm_mul_norm, real_inner_self_eq_norm_mul_norm,
      show (‖φ x‖ * ‖φ x‖) * (‖φ y‖ * ‖φ y‖) = (‖φ x‖ * ‖φ y‖) * (‖φ x‖ * ‖φ y‖) by ring,
      Real.sqrt_mul_self (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact real_inner_le_norm (φ x) (φ y)

/-! ### Greedy optimization guarantee for approximately submodular set functions -/

section GreedyApproxSubmodular

variable {X : Type*} [DecidableEq X]

/-- Cardinality-indexed one-step greedy progress bound for an $\epsilon$-approximately submodular
monotone set function $s$. -/
theorem greedy_sub_le_card_mul_step {s : Finset X → ℝ} {ε : ℝ}
    (hs_mono : Monotone s) (hs_approx : IsApproxSubmodular ε s)
    (A : ℕ → Finset X) (A_opt : Finset X) (i : ℕ)
    (h_greedy : ∀ x ∈ A_opt, s (insert x (A i)) - s (A i) ≤ s (A (i + 1)) - s (A i)) :
    s A_opt - s (A i) ≤ (A_opt.card : ℝ) * (s (A (i + 1)) - s (A i) + ε) := by
  have h_sub : ∀ C : Finset X, C ⊆ A_opt →
      s (C ∪ A i) - s (A i) ≤ (C.card : ℝ) * (s (A (i + 1)) - s (A i) + ε) := by
    intro C; induction C using Finset.induction_on with
    | empty => intro _; simp
    | @insert x C hxC ih =>
      intro hC_sub
      have h_ih := ih ((Finset.subset_insert x C).trans hC_sub)
      have h_app := hs_approx (Finset.subset_union_right : A i ⊆ C ∪ A i) x
      have h_gr := h_greedy x (hC_sub (Finset.mem_insert_self x C))
      rw [Finset.insert_union, Finset.card_insert_of_notMem hxC, Nat.cast_add, Nat.cast_one]
      linarith
  linarith [hs_mono (Finset.subset_union_left : A_opt ⊆ A_opt ∪ A i), h_sub A_opt Finset.Subset.rfl]

/-- One-step greedy residual recurrence for an $\epsilon$-approximately submodular monotone set
function. -/
theorem greedy_step_sub_le {s : Finset X → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hs_mono : Monotone s) (hs_approx : IsApproxSubmodular ε s)
    (A : ℕ → Finset X) (A_opt : Finset X) {n : ℕ} (hn : 0 < n) (h_card : A_opt.card ≤ n)
    (i : ℕ) (h_mono_step : s (A i) ≤ s (A (i + 1)))
    (h_greedy : ∀ x ∈ A_opt, s (insert x (A i)) - s (A i) ≤ s (A (i + 1)) - s (A i)) :
    s A_opt - s (A (i + 1)) ≤ (1 - 1 / (n : ℝ)) * (s A_opt - s (A i)) + ε := by
  have h_n_step : s A_opt - s (A i) ≤ (n : ℝ) * (s (A (i + 1)) - s (A i) + ε) :=
    (greedy_sub_le_card_mul_step hs_mono hs_approx A A_opt i h_greedy).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h_card) (by linarith))
  have h_div : (s A_opt - s (A i)) / (n : ℝ) ≤ s (A (i + 1)) - s (A i) + ε := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]; linarith
  have h_alg : (1 - 1 / (n : ℝ)) * (s A_opt - s (A i)) =
      (s A_opt - s (A i)) - (s A_opt - s (A i)) / (n : ℝ) := by ring
  linarith

/-- Finite-$n$ geometric greedy maximization bound for an $\epsilon$-approximately submodular
monotone set function $s$ with $s(\emptyset) = 0$. -/
theorem greedy_approx_submodular_geom_bound {s : Finset X → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hs_zero : s ∅ = 0) (hs_mono : Monotone s) (hs_approx : IsApproxSubmodular ε s)
    (A : ℕ → Finset X) (hA0 : A 0 = ∅) (A_opt : Finset X) {n : ℕ} (hn : 0 < n)
    (h_card : A_opt.card ≤ n)
    (h_greedy : ∀ i < n, ∀ x ∈ A_opt, s (insert x (A i)) - s (A i) ≤ s (A (i + 1)) - s (A i)) :
    (1 - (1 - 1 / (n : ℝ)) ^ n) * s A_opt - (n : ℝ) * ε ≤ s (A n) := by
  by_cases h_emp : A_opt = ∅
  · subst h_emp; rw [hs_zero, mul_zero, zero_sub]
    have h_An : 0 ≤ s (A n) := by rw [← hs_zero]; exact hs_mono (Finset.empty_subset (A n))
    have h_nε : 0 ≤ (n : ℝ) * ε := by positivity
    linarith
  · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr h_emp
    let r : ℝ := 1 - 1 / (n : ℝ)
    have hr_nonneg : 0 ≤ r := by
      have h_div : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hn) (by positivity)
      dsimp [r]; linarith
    have hr_le_one : r ≤ 1 := by
      have h_div : 0 ≤ 1 / (n : ℝ) := by positivity
      dsimp [r]; linarith
    have h_ind : ∀ k ≤ n, s A_opt - s (A k) ≤ r ^ k * (s A_opt - s (A 0)) + (k : ℝ) * ε := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk; have hk_lt : k < n := Nat.lt_of_succ_le hk; have h_ih := ih (Nat.le_of_lt hk_lt)
        have h_mono_step : s (A k) ≤ s (A (k + 1)) := by
          linarith [hs_mono (Finset.subset_insert x₀ (A k)), h_greedy k hk_lt x₀ hx₀]
        have h_step := greedy_step_sub_le hε hs_mono hs_approx A A_opt hn h_card k h_mono_step
          (h_greedy k hk_lt)
        change s A_opt - s (A (k + 1)) ≤ r * (s A_opt - s (A k)) + ε at h_step
        have h_mul := mul_le_mul_of_nonneg_left h_ih hr_nonneg
        have h_kε : r * ((k : ℝ) * ε) ≤ 1 * ((k : ℝ) * ε) :=
          mul_le_mul_of_nonneg_right hr_le_one (by positivity)
        rw [Nat.cast_add, Nat.cast_one, pow_succ']; linarith
    have h_n := h_ind n le_rfl; rw [hA0, hs_zero, sub_zero] at h_n; linarith

private theorem one_sub_inv_pow_le_exp_neg_one {n : ℕ} (hn : 0 < n) :
    (1 - 1 / (n : ℝ)) ^ n ≤ (Real.exp 1)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h_nonneg : 0 ≤ 1 - 1 / (n : ℝ) := by
    have h_div : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hn) (by positivity)
    linarith
  have h_exp : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by
    linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]
  have h_pow := pow_le_pow_left₀ h_nonneg h_exp n
  rwa [← Real.exp_nat_mul, mul_neg, mul_one_div_cancel (ne_of_gt hn_pos), Real.exp_neg] at h_pow

/-- Exponential $(1 - 1/e)$ greedy optimization bound for an $\epsilon$-approximately submodular
monotone set function $s$ with $s(\emptyset) = 0$ (Equation 37). -/
theorem greedy_approx_submodular_bound {s : Finset X → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hs_zero : s ∅ = 0) (hs_mono : Monotone s) (hs_approx : IsApproxSubmodular ε s)
    (A : ℕ → Finset X) (hA0 : A 0 = ∅) (A_opt : Finset X) {n : ℕ}
    (h_card : A_opt.card ≤ n)
    (h_greedy : ∀ i < n, ∀ x ∈ A_opt, s (insert x (A i)) - s (A i) ≤ s (A (i + 1)) - s (A i)) :
    (1 - (Real.exp 1)⁻¹) * s A_opt - (n : ℝ) * ε ≤ s (A n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h_emp : A_opt = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp h_card)
    rw [h_emp, hs_zero, mul_zero, Nat.cast_zero, zero_mul, sub_zero, hA0, hs_zero]
  · have h_geom := greedy_approx_submodular_geom_bound hε hs_zero hs_mono hs_approx A hA0
      A_opt hn h_card h_greedy
    have h_opt_nonneg : 0 ≤ s A_opt := by rw [← hs_zero]; exact hs_mono (Finset.empty_subset A_opt)
    have h_coeff : 1 - (Real.exp 1)⁻¹ ≤ 1 - (1 - 1 / (n : ℝ)) ^ n := by
      linarith [one_sub_inv_pow_le_exp_neg_one hn]
    linarith [mul_le_mul_of_nonneg_right h_coeff h_opt_nonneg]

end GreedyApproxSubmodular

/-! ### Bridges to RKHS sample subspaces, BQ posterior variance, and herding error -/

section RKHSBridge

section Indexed

variable {X H ι : Type*} [DecidableEq X] [Fintype ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- For an indexed sample tuple `x : ι → X`, `featureSpan (featureVec H)
(Finset.image x Finset.univ) = RKHS.sampleSubspace H x`. -/
theorem featureSpan_featureVec_image_eq_sampleSubspace (x : ι → X) :
    featureSpan (featureVec H) (Finset.image x Finset.univ) = RKHS.sampleSubspace H x := by
  rw [featureSpan_def, RKHS.sampleSubspace_def]; congr 1; ext v; simp [featureVec_def]

variable [DecidableEq ι] [MeasurableSpace X]

/-- Bridge identifying `bqSetErrorSq` on `Finset.image x Finset.univ` with `bqVarianceSq H p x`.
-/
theorem bqSetErrorSq_featureVec_meanElement_eq_bqVarianceSq
    {p : MeasureTheory.Measure X} (hp : MeasureTheory.Integrable (featureVec H) p)
    {x : ι → X} (hK : IsUnit (kernelGramMatrix H x)) :
    bqSetErrorSq (featureVec H) (meanElement H p) (Finset.image x Finset.univ) =
      bqVarianceSq H p x := by
  rw [bqSetErrorSq_def, bqVarianceSq_eq_norm_meanElement_sub_sampleProj_sq H hK hp,
    RKHS.sampleProj_def]
  simp only [featureSpan_featureVec_image_eq_sampleSubspace]

/-- Bridge identifying `bqSetError` on `Finset.image x Finset.univ` with `bqVariance H p x`. -/
theorem bqSetError_featureVec_meanElement_eq_bqVariance
    {p : MeasureTheory.Measure X} (hp : MeasureTheory.Integrable (featureVec H) p)
    {x : ι → X} (hK : IsUnit (kernelGramMatrix H x)) :
    bqSetError (featureVec H) (meanElement H p) (Finset.image x Finset.univ) =
      bqVariance H p x := by
  rw [bqSetError_def, bqSetErrorSq_featureVec_meanElement_eq_bqVarianceSq hp hK, bqVariance_def]

/-- Bridge identifying `bqVarianceReduction` on `Finset.image x Finset.univ` with
`z^T K⁻¹ z`. -/
theorem bqVarianceReduction_featureVec_meanElement_eq
    {p : MeasureTheory.Measure X} (hp : MeasureTheory.Integrable (featureVec H) p)
    {x : ι → X} (hK : IsUnit (kernelGramMatrix H x)) :
    bqVarianceReduction (featureVec H) (meanElement H p) (Finset.image x Finset.univ) =
      dotProduct (kernelExpectationVec H p x)
        ((kernelGramMatrix H x)⁻¹.mulVec (kernelExpectationVec H p x)) := by
  rw [bqVarianceReduction_def, bqSetErrorSq_empty,
    bqSetErrorSq_featureVec_meanElement_eq_bqVarianceSq hp hK, bqVarianceSq_def,
    ← real_inner_self_eq_norm_sq, inner_meanElement_meanElement H hp hp]
  ring

/-- Bridge identifying `bqSetError` after inserting `z` into the image of `x : Fin N → X`
with `bqVariance H p (Fin.snoc x z)`. -/
theorem bqSetError_featureVec_meanElement_snoc_eq_bqVariance {N : ℕ}
    {p : MeasureTheory.Measure X} (hp : MeasureTheory.Integrable (featureVec H) p)
    {x : Fin N → X} {z : X} (hK : IsUnit (kernelGramMatrix H (Fin.snoc x z))) :
    bqSetError (featureVec H) (meanElement H p) (insert z (Finset.image x Finset.univ)) =
      bqVariance H p (Fin.snoc x z) := by
  have himg : Finset.image (Fin.snoc x z) Finset.univ = insert z (Finset.image x Finset.univ) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      exact Fin.lastCases (Or.inl (by simp)) (fun j ↦ Or.inr ⟨j, by simp⟩) i
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨Fin.last N, by simp⟩
      · exact ⟨j.castSucc, by simp⟩
  rw [← himg]
  exact bqSetError_featureVec_meanElement_eq_bqVariance hp hK

/-- Minimizing the indexed RKHS BQ error `bqVariance H p (Fin.snoc x z)` over candidate next
points `z ∈ s` is equivalent to maximizing `bqVarianceReduction`. -/
theorem isMinOn_bqVariance_snoc_iff_isMaxOn_bqVarianceReduction {N : ℕ}
    {p : MeasureTheory.Measure X} (hp : MeasureTheory.Integrable (featureVec H) p)
    {x : Fin N → X} {s : Set X} {xNew : X}
    (hK : ∀ z ∈ insert xNew s, IsUnit (kernelGramMatrix H (Fin.snoc x z))) :
    IsMinOn (fun z : X ↦ bqVariance H p (Fin.snoc x z)) s xNew ↔
      IsMaxOn (fun z : X ↦ bqVarianceReduction (featureVec H) (meanElement H p)
        (insert z (Finset.image x Finset.univ))) s xNew := by
  rw [← isMinOn_bqSetError_iff_isMaxOn_bqVarianceReduction]
  simp only [isMinOn_iff]
  refine forall₂_congr fun z hz ↦ ?_
  rw [bqSetError_featureVec_meanElement_snoc_eq_bqVariance hp (hK xNew (Set.mem_insert xNew s)),
    bqSetError_featureVec_meanElement_snoc_eq_bqVariance hp
      (hK z (Set.mem_insert_of_mem xNew hz))]

end Indexed

section HerdingIndexed

variable {X H : Type*} [DecidableEq X]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- For an injective tuple `x : Fin N → X`, `herdingSetMean (featureVec H)
(Finset.image x Finset.univ) = herdingMeanElement H x`. -/
theorem herdingSetMean_featureVec_image_eq {N : ℕ} (x : Fin N → X) (hx : Function.Injective x) :
    herdingSetMean (featureVec H) (Finset.image x Finset.univ) = herdingMeanElement H x := by
  rw [herdingSetMean_def, Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin,
    Finset.sum_image (fun i _ j _ h ↦ hx h), Finset.smul_sum, herdingMeanElement_def,
    weightedMeanElement_def]

variable [MeasurableSpace X]

/-- Bridge identifying `herdingSetErrorSq` on an injective tuple image with `herdingErrorSq`. -/
theorem herdingSetErrorSq_featureVec_meanElement_eq {N : ℕ} (p : MeasureTheory.Measure X)
    {x : Fin N → X} (hx : Function.Injective x) :
    herdingSetErrorSq (featureVec H) (meanElement H p) (Finset.image x Finset.univ) =
      herdingErrorSq H p x := by
  rw [herdingSetErrorSq_def, herdingSetMean_featureVec_image_eq x hx, herdingErrorSq_def H p x]

/-- Bridge identifying `herdingSetError` on an injective tuple image with `herdingError`. -/
theorem herdingSetError_featureVec_meanElement_eq {N : ℕ} (p : MeasureTheory.Measure X)
    {x : Fin N → X} (hx : Function.Injective x) :
    herdingSetError (featureVec H) (meanElement H p) (Finset.image x Finset.univ) =
      herdingError H p x := by
  rw [herdingSetError_def, herdingSetMean_featureVec_image_eq x hx, herdingError_def H p x]

end HerdingIndexed

end RKHSBridge

end Papers.arxiv_1204_1664

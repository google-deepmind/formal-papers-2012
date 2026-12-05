module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Shiri, "Galerkin method for linear
   Integral-Algebraic Equations of index 1", arXiv:1212.3802 (v1),
   https://arxiv.org/abs/1212.3802. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic
public import TauCeti.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence

/-!
# Hilbert-Space Galerkin Projections and Atkinson Perturbation Theory

This module develops, under standard Lean axioms, the functional-analytic framework for
orthonormal Hilbert-space Galerkin projection methods and second-kind operator perturbation
bounds used in B. Shiri, *Galerkin method for linear Integral-Algebraic Equations of index 1*,
`arXiv:1212.3802v1`.

Given a real Hilbert space $X$ equipped with a countable orthonormal Hilbert basis
$\{\phi_i\}_{i \in \mathbb{N}}$, we construct the $n$-dimensional Galerkin trial subspaces
$X_n = \mathrm{span}\{\phi_0, \dots, \phi_{n-1}\}$, the associated orthogonal projections
$P_n : X \to X$ defined by $P_n x = \sum_{i < n} \langle x, \phi_i \rangle \phi_i$, their
best-approximation characterization in `Metric.infDist`, strong convergence $P_n x \to x$,
and the equivalence between projected operator equations $P_n \mathcal{K} x_n = P_n f$ and
finite-dimensional Galerkin linear systems.

We then formalize the three functional-analytic results cited from Atkinson and Han in Section 3:
norm-closedness of compact operators, operator-norm convergence $\|K - P_n K\| \to 0$ for
strongly convergent bounded projections on a Banach space, and Atkinson's perturbation and
two-sided Galerkin error theorem for $(\mu I - K) u = F$. Finally, we establish quasi-optimality
for coupled $2 \times 2$ block lower-triangular second-kind systems on the product Hilbert space
`WithLp 2 (H × H)`, covering direct componentwise projection of differentiated index-$1$
equations prior to algebraic substitution.

## Main declarations

* `Papers.arxiv_1212_3802.galerkinSubspace`: the $n$-dimensional subspace spanned by the first
  $n$ vectors of a `HilbertBasis ℕ ℝ X`, with `finrank_galerkinSubspace` and
  `mem_galerkinSubspace_iff`.
* `Papers.arxiv_1212_3802.galerkinProj`: the orthogonal projection onto `galerkinSubspace b n`,
  with `galerkinProj_apply`, `galerkinProj_succ_eq_finiteProjection`,
  `norm_sub_galerkinProj_le`, `norm_sub_galerkinProj_eq_infDist`, `tendsto_galerkinProj`, and
  `tendsto_norm_galerkinProj_sub`.
* `Papers.arxiv_1212_3802.IsOperatorSolution`, `Papers.arxiv_1212_3802.IsGalerkinSolution`,
  `Papers.arxiv_1212_3802.isGalerkinSolution_sum_iff`: abstract operator equation, projected
  Galerkin equation, and basis-coordinate moment characterization.
* `Papers.arxiv_1212_3802.isCompactOperator_of_tendsto_opNorm`,
  `Papers.arxiv_1212_3802.isCompactOperator_of_tendsto_norm_sub`: operator-norm limits of
  compact operators into a Banach space are compact.
* `Papers.arxiv_1212_3802.tendsto_opNorm_sub_comp_of_isCompactOperator`,
  `Papers.arxiv_1212_3802.tendsto_opNorm_sub_comp_of_tendsto_pointwise`,
  `Papers.arxiv_1212_3802.tendsto_opNorm_sub_galerkinProj_comp_of_isCompactOperator`:
  uniform operator-norm convergence $\|K - P_n K\| \to 0$ for compact $K$.
* `Papers.arxiv_1212_3802.isUnit_smul_id_sub_of_bijective`,
  `Papers.arxiv_1212_3802.exists_isUnit_and_uniform_bound_smul_id_sub_comp`,
  `Papers.arxiv_1212_3802.existsUnique_projected_solution`,
  `Papers.arxiv_1212_3802.atkinson_galerkin_error_estimate`,
  `Papers.arxiv_1212_3802.exists_quasiOptimality_bounds_of_atkinson`,
  `Papers.arxiv_1212_3802.tendsto_projected_solution_of_atkinson`: invertibility, uniform
  resolvent bounds, unique projected solvability, exact error representation, and two-sided
  quasi-optimal Galerkin error bounds.
* `Papers.arxiv_1212_3802.prodProj`, `Papers.arxiv_1212_3802.lowerTriCLM`,
  `Papers.arxiv_1212_3802.blockLowerTriangular_galerkin_quasiOptimality`,
  `Papers.arxiv_1212_3802.tendsto_blockLowerTriangular_galerkin`: componentwise product
  projections, block lower-triangular operators $(x, y) \mapsto (x, M x + y)$, and two-sided
  quasi-optimality on `WithLp 2 (H × H)`.

## Source correspondence

* Section 2, equations `\label{e1}` and `\label{e2}` (`galer.tex`, lines 93–106):
  `galerkinSubspace`, `galerkinProj`, `tendsto_norm_galerkinProj_sub`, `IsOperatorSolution`,
  `IsGalerkinSolution`, `isGalerkinSolution_sum_iff`.
* Section 3, Lemma 3.1, `\label{s21}` (`galer.tex`, lines 202–206):
  `isCompactOperator_of_tendsto_opNorm`, `isCompactOperator_of_tendsto_norm_sub`.
* Section 3, Lemma 3.2, `\label{s22}` (`galer.tex`, lines 207–212):
  `tendsto_opNorm_sub_comp_of_isCompactOperator`,
  `tendsto_opNorm_sub_comp_of_tendsto_pointwise`,
  `tendsto_opNorm_sub_galerkinProj_comp_of_isCompactOperator`.
* Section 3, Theorem 3.3, `\label{s23}` (`galer.tex`, lines 213–227):
  `isUnit_smul_id_sub_of_bijective`, `exists_isUnit_and_uniform_bound_smul_id_sub_comp`,
  `existsUnique_projected_solution`, `atkinson_galerkin_error_estimate`,
  `exists_quasiOptimality_bounds_of_atkinson`, `tendsto_projected_solution_of_atkinson`.
* Section 3, coupled indirect Galerkin projection on $V = (L^2[0, T])^2$ (`galer.tex`,
  lines 148–199 and 240–319): `prodProj`, `lowerTriCLM`,
  `blockLowerTriangular_galerkin_quasiOptimality`, `tendsto_blockLowerTriangular_galerkin`.

## Formalization Notes

* In Theorem 3.3 (`\label{s23}`, `galer.tex`, lines 218–221), the prose writes "the operator
  $(\lambda - K)^{-1}$ exists" where the Perturbation Theorem produces $(\lambda - P_n K)^{-1}$
  for $n \ge N$, and writes $\sup_{n \ge N} \|(\lambda - P_n K)^{-1}\| \le \infty$ for uniform
  boundedness $\sup_{n \ge N} \|(\lambda - P_n K)^{-1}\| < \infty$. Both $(\lambda - K)^{-1}$
  and the uniform finite bound $\exists M \ge 0, \forall n \ge N, \|(\lambda - P_n K)^{-1}\| \le M$
  are established in `atkinson_galerkin_error_estimate`.
-/

public section

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_1212_3802

/-! ### Section 1: Hilbert-Basis Galerkin Subspaces and Orthogonal Projections -/

section GalerkinProjection

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The $n$-dimensional Galerkin trial subspace spanned by the first $n$ vectors of a countable
real Hilbert basis. -/
noncomputable def galerkinSubspace (b : HilbertBasis ℕ ℝ X) (n : ℕ) : Submodule ℝ X :=
  Submodule.span ℝ (Set.range fun i : Fin n ↦ b i)

/-- Explicit span formula for `galerkinSubspace`. -/
theorem galerkinSubspace_def (b : HilbertBasis ℕ ℝ X) (n : ℕ) :
    galerkinSubspace b n = Submodule.span ℝ (Set.range fun i : Fin n ↦ b i) := by
  rfl

/-- The zeroth Galerkin subspace is trivial. -/
@[simp]
theorem galerkinSubspace_zero (b : HilbertBasis ℕ ℝ X) : galerkinSubspace b 0 = ⊥ := by
  simp [galerkinSubspace]

/-- The Galerkin subspaces form an increasing sequence of submodules. -/
theorem galerkinSubspace_mono (b : HilbertBasis ℕ ℝ X) : Monotone (galerkinSubspace b) := by
  intro m n hmn
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i.1, lt_of_lt_of_le i.2 hmn⟩, rfl⟩

/-- Every Galerkin trial subspace is finite-dimensional. -/
instance instFiniteDimensionalGalerkinSubspace (b : HilbertBasis ℕ ℝ X) (n : ℕ) :
    FiniteDimensional ℝ (galerkinSubspace b n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Every Galerkin trial subspace is complete and therefore admits an orthogonal projection. -/
instance instHasOrthogonalProjectionGalerkinSubspace (b : HilbertBasis ℕ ℝ X) (n : ℕ) :
    (galerkinSubspace b n).HasOrthogonalProjection :=
  inferInstance

/-- Basis vectors of index strictly below `n` belong to `galerkinSubspace b n`. -/
theorem basis_mem_galerkinSubspace (b : HilbertBasis ℕ ℝ X) {n i : ℕ} (hi : i < n) :
    b i ∈ galerkinSubspace b n :=
  Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- Indexed basis vectors `b i` for `i : Fin n` belong to `galerkinSubspace b n`. -/
@[simp]
theorem basis_fin_mem_galerkinSubspace (b : HilbertBasis ℕ ℝ X) (n : ℕ) (i : Fin n) :
    b i ∈ galerkinSubspace b n :=
  basis_mem_galerkinSubspace b i.2

/-- A vector lies in `galerkinSubspace b n` if and only if it is a linear combination of the
first `n` basis vectors. -/
theorem mem_galerkinSubspace_iff (b : HilbertBasis ℕ ℝ X) (n : ℕ) (x : X) :
    x ∈ galerkinSubspace b n ↔ ∃ c : Fin n → ℝ, ∑ i : Fin n, c i • b i = x :=
  Submodule.mem_span_range_iff_exists_fun ℝ

/-- Any finite linear combination of the first `n` basis vectors lies in `galerkinSubspace b n`. -/
theorem sum_smul_mem_galerkinSubspace (b : HilbertBasis ℕ ℝ X) (n : ℕ) (c : Fin n → ℝ) :
    (∑ i : Fin n, c i • b i) ∈ galerkinSubspace b n :=
  (mem_galerkinSubspace_iff b n _).mpr ⟨c, rfl⟩

private lemma orthonormal_basis_fin (b : HilbertBasis ℕ ℝ X) (n : ℕ) :
    Orthonormal ℝ (fun i : Fin n ↦ b i) :=
  b.orthonormal.comp Fin.val Fin.val_injective

/-- Coefficients of expansions in the first `n` orthonormal basis vectors are unique. -/
theorem sum_smul_basis_eq_iff (b : HilbertBasis ℕ ℝ X) (n : ℕ) (c₁ c₂ : Fin n → ℝ) :
    ∑ i : Fin n, c₁ i • b i = ∑ i : Fin n, c₂ i • b i ↔ c₁ = c₂ := by
  constructor
  · intro h
    ext j
    have hj := congrArg (fun v ↦ ⟪b j, v⟫_ℝ) h
    simpa [inner_sum, inner_smul_right, orthonormal_iff_ite.mp (orthonormal_basis_fin b n)]
      using hj
  · rintro rfl
    rfl

/-- The Galerkin subspace generated by the first `n` Hilbert basis vectors has dimension `n`. -/
@[simp]
theorem finrank_galerkinSubspace (b : HilbertBasis ℕ ℝ X) (n : ℕ) :
    Module.finrank ℝ (galerkinSubspace b n) = n := by
  rw [galerkinSubspace, finrank_span_eq_card (orthonormal_basis_fin b n).linearIndependent,
    Fintype.card_fin]

/-- The orthogonal Galerkin projection onto the span of the first `n` Hilbert basis vectors,
given by $P_n x = \sum_{i < n} \langle x, \phi_i \rangle \phi_i$. -/
noncomputable def galerkinProj (b : HilbertBasis ℕ ℝ X) (n : ℕ) : X →L[ℝ] X :=
  ∑ i : Fin n, (innerSL ℝ (b i)).smulRight (b i)

/-- Operator-sum definition of `galerkinProj`. -/
theorem galerkinProj_def (b : HilbertBasis ℕ ℝ X) (n : ℕ) :
    galerkinProj b n = ∑ i : Fin n, (innerSL ℝ (b i)).smulRight (b i) := by
  rfl

/-- Explicit partial Fourier expansion of `galerkinProj b n x`. -/
theorem galerkinProj_apply (b : HilbertBasis ℕ ℝ X) (n : ℕ) (x : X) :
    galerkinProj b n x = ∑ i : Fin n, ⟪x, b i⟫_ℝ • b i := by
  simp only [galerkinProj, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]

/-- Symmetric form of the partial Fourier expansion of `galerkinProj b n x`. -/
theorem galerkinProj_apply' (b : HilbertBasis ℕ ℝ X) (n : ℕ) (x : X) :
    galerkinProj b n x = ∑ i : Fin n, ⟪b i, x⟫_ℝ • b i := by
  simp [galerkinProj]

/-- `galerkinProj b n` coincides with the orthogonal projection `Submodule.starProjection` onto
`galerkinSubspace b n`. -/
theorem galerkinProj_eq_starProjection (b : HilbertBasis ℕ ℝ X) (n : ℕ) :
    galerkinProj b n = (galerkinSubspace b n).starProjection := by
  ext x
  rw [galerkinProj_apply',
    ← (orthonormal_basis_fin b n).starProjection_apply_eq_sum (U := galerkinSubspace b n) rfl]

/-- At level `0`, the Galerkin projection is the zero operator. -/
@[simp]
theorem galerkinProj_zero (b : HilbertBasis ℕ ℝ X) : galerkinProj b 0 = 0 := by
  simp [galerkinProj]

/-- On a complete space, `galerkinProj b (n + 1)` agrees with `HilbertBasis.finiteProjection`. -/
theorem galerkinProj_succ_eq_finiteProjection [CompleteSpace X] (b : HilbertBasis ℕ ℝ X) (n : ℕ) :
    galerkinProj b (n + 1) = b.finiteProjection n := by
  ext x
  rw [galerkinProj_apply', b.finiteProjection_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.repr_apply_apply]

/-- Every projected vector lies in `galerkinSubspace b n`. -/
@[simp]
theorem galerkinProj_apply_mem (b : HilbertBasis ℕ ℝ X) (n : ℕ) (x : X) :
    galerkinProj b n x ∈ galerkinSubspace b n := by
  rw [galerkinProj_eq_starProjection]
  exact Submodule.starProjection_apply_mem _ x

/-- `galerkinProj b n` is idempotent under composition of continuous linear maps. -/
@[simp]
theorem galerkinProj_comp_self (b : HilbertBasis ℕ ℝ X) (n : ℕ) :
    galerkinProj b n ∘L galerkinProj b n = galerkinProj b n := by
  rw [galerkinProj_eq_starProjection]
  exact (galerkinSubspace b n).isIdempotentElem_starProjection

/-- Applying `galerkinProj b n` twice is the same as applying it once. -/
@[simp]
theorem galerkinProj_idem (b : HilbertBasis ℕ ℝ X) (n : ℕ) (x : X) :
    galerkinProj b n (galerkinProj b n x) = galerkinProj b n x :=
  DFunLike.congr_fun (galerkinProj_comp_self b n) x

/-- The range of `galerkinProj b n` is `galerkinSubspace b n`. -/
@[simp]
theorem range_galerkinProj (b : HilbertBasis ℕ ℝ X) (n : ℕ) :
    LinearMap.range (galerkinProj b n : X →ₗ[ℝ] X) = galerkinSubspace b n := by
  rw [galerkinProj_eq_starProjection]
  exact Submodule.range_starProjection (galerkinSubspace b n)

/-- `galerkinProj b n` fixes a vector if and only if the vector lies in `galerkinSubspace b n`. -/
theorem galerkinProj_eq_self_iff (b : HilbertBasis ℕ ℝ X) (n : ℕ) (x : X) :
    galerkinProj b n x = x ↔ x ∈ galerkinSubspace b n := by
  rw [galerkinProj_eq_starProjection]
  exact Submodule.starProjection_eq_self_iff

/-- Action of `galerkinProj b n` on any basis element `b i`. -/
@[simp]
theorem galerkinProj_basis (b : HilbertBasis ℕ ℝ X) (n i : ℕ) :
    galerkinProj b n (b i) = if i < n then b i else 0 := by
  rw [galerkinProj_apply', Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ⟪b j, b i⟫_ℝ • b j)]
  simp [orthonormal_iff_ite.mp b.orthonormal, ite_smul, Finset.mem_range]

/-- `galerkinProj b n` fixes basis vectors of index `< n`. -/
theorem galerkinProj_basis_lt (b : HilbertBasis ℕ ℝ X) {n i : ℕ} (hi : i < n) :
    galerkinProj b n (b i) = b i := by
  simp [hi]

/-- `galerkinProj b n` annihilates basis vectors of index `≥ n`. -/
theorem galerkinProj_basis_ge (b : HilbertBasis ℕ ℝ X) {n i : ℕ} (hi : n ≤ i) :
    galerkinProj b n (b i) = 0 := by
  simp [Nat.not_lt.mpr hi]

/-- Inner product with `galerkinProj b n x` on the left expands over the first `n` modes. -/
theorem inner_galerkinProj_left (b : HilbertBasis ℕ ℝ X) (n : ℕ) (x y : X) :
    ⟪galerkinProj b n x, y⟫_ℝ = ∑ i : Fin n, ⟪x, b i⟫_ℝ * ⟪y, b i⟫_ℝ := by
  rw [galerkinProj_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, real_inner_comm (b i) y]

/-- Inner product with `galerkinProj b n y` on the right expands over the first `n` modes. -/
theorem inner_galerkinProj_right (b : HilbertBasis ℕ ℝ X) (n : ℕ) (x y : X) :
    ⟪x, galerkinProj b n y⟫_ℝ = ∑ i : Fin n, ⟪x, b i⟫_ℝ * ⟪y, b i⟫_ℝ := by
  rw [galerkinProj_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, mul_comm]

/-- `galerkinProj b n` is symmetric with respect to the real inner product. -/
theorem inner_galerkinProj_symm (b : HilbertBasis ℕ ℝ X) (n : ℕ) (x y : X) :
    ⟪galerkinProj b n x, y⟫_ℝ = ⟪x, galerkinProj b n y⟫_ℝ := by
  rw [inner_galerkinProj_left, inner_galerkinProj_right]

/-- Projecting does not change inner products against the first `n` basis vectors. -/
@[simp]
theorem inner_galerkinProj_basis (b : HilbertBasis ℕ ℝ X) (n : ℕ) (i : Fin n) (x : X) :
    ⟪galerkinProj b n x, b i⟫_ℝ = ⟪x, b i⟫_ℝ := by
  rw [inner_galerkinProj_symm, galerkinProj_basis_lt b i.2]

/-- Projecting on the right does not change inner products against the first `n` basis vectors. -/
@[simp]
theorem inner_basis_galerkinProj (b : HilbertBasis ℕ ℝ X) (n : ℕ) (i : Fin n) (x : X) :
    ⟪b i, galerkinProj b n x⟫_ℝ = ⟪b i, x⟫_ℝ := by
  rw [← inner_galerkinProj_symm, galerkinProj_basis_lt b i.2]

/-- Two vectors have the same Galerkin projection at level `n` if and only if they have the same
inner products against the first `n` basis vectors. -/
theorem galerkinProj_eq_iff (b : HilbertBasis ℕ ℝ X) (n : ℕ) (u v : X) :
    galerkinProj b n u = galerkinProj b n v ↔ ∀ j : Fin n, ⟪u, b j⟫_ℝ = ⟪v, b j⟫_ℝ := by
  constructor
  · intro h j
    simpa only [inner_galerkinProj_basis] using congrArg (fun w ↦ ⟪w, b j⟫_ℝ) h
  · intro h
    simp only [galerkinProj_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [h j]

/-- Every orthogonal Galerkin projection has operator norm at most `1`. -/
theorem norm_galerkinProj_le (b : HilbertBasis ℕ ℝ X) (n : ℕ) :
    ‖galerkinProj b n‖ ≤ 1 := by
  rw [galerkinProj_eq_starProjection]
  exact (galerkinSubspace b n).starProjection_norm_le

/-- `galerkinProj b n` is contractive on every vector. -/
theorem norm_galerkinProj_apply_le (b : HilbertBasis ℕ ℝ X) (n : ℕ) (x : X) :
    ‖galerkinProj b n x‖ ≤ ‖x‖ := by
  rw [galerkinProj_eq_starProjection]
  exact (galerkinSubspace b n).norm_starProjection_apply_le x

/-- Every finite-rank Galerkin projection is a compact operator. -/
theorem isCompactOperator_galerkinProj (b : HilbertBasis ℕ ℝ X) (n : ℕ) :
    IsCompactOperator (galerkinProj b n) := by
  have hfact : galerkinProj b n =
      (galerkinSubspace b n).subtypeL ∘L (galerkinSubspace b n).orthogonalProjectionOnto := by
    rw [galerkinProj_eq_starProjection, Submodule.starProjection]
  rw [hfact]
  exact isCompactOperator_of_locallyCompactSpace_dom
    (galerkinSubspace b n).orthogonalProjectionOnto |>.clm_comp (galerkinSubspace b n).subtypeL

/-- The Galerkin projection error equals the metric distance from `x` to `galerkinSubspace b n`. -/
theorem norm_sub_galerkinProj_eq_infDist (b : HilbertBasis ℕ ℝ X) (n : ℕ) (x : X) :
    ‖x - galerkinProj b n x‖ = Metric.infDist x (galerkinSubspace b n : Set X) := by
  rw [galerkinProj_eq_starProjection, ← dist_eq_norm]
  exact (galerkinSubspace b n).dist_starProjection_eq_infDist x

/-- Orthogonal Galerkin projection minimizes the approximation error over `galerkinSubspace b n`. -/
theorem norm_sub_galerkinProj_le (b : HilbertBasis ℕ ℝ X) (n : ℕ) (x : X) :
    ∀ v ∈ galerkinSubspace b n, ‖x - galerkinProj b n x‖ ≤ ‖x - v‖ := by
  intro v hv
  rw [norm_sub_galerkinProj_eq_infDist, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hv

/-- The Galerkin projections converge strongly to the identity as $n \to \infty$. -/
theorem tendsto_galerkinProj (b : HilbertBasis ℕ ℝ X) (x : X) :
    Tendsto (fun n ↦ galerkinProj b n x) atTop (𝓝 x) := by
  convert (b.hasSum_repr x).tendsto_sum_nat using 1
  ext n
  rw [galerkinProj_apply', Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ⟪b i, x⟫_ℝ • b i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.repr_apply_apply]

/-- Pointwise projection error $\|P_n x - x\|$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_norm_galerkinProj_sub (b : HilbertBasis ℕ ℝ X) (x : X) :
    Tendsto (fun n ↦ ‖galerkinProj b n x - x‖) atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_galerkinProj b x)

/-- Pointwise best-approximation error $\|x - P_n x\|$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_norm_sub_galerkinProj (b : HilbertBasis ℕ ℝ X) (x : X) :
    Tendsto (fun n ↦ ‖x - galerkinProj b n x‖) atTop (𝓝 0) := by
  simpa only [norm_sub_rev] using tendsto_norm_galerkinProj_sub b x

/-- Abstract operator equation $\mathcal{K} x = f$. -/
def IsOperatorSolution {Y : Type*} (K : Y → Y) (f x : Y) : Prop :=
  K x = f

/-- Definitional unfolding of `IsOperatorSolution`. -/
theorem isOperatorSolution_def {Y : Type*} (K : Y → Y) (f x : Y) :
    IsOperatorSolution K f x = (K x = f) := by
  rfl

/-- Characterization of `IsOperatorSolution`. -/
@[simp, grind =]
theorem isOperatorSolution_iff {Y : Type*} (K : Y → Y) (f x : Y) :
    IsOperatorSolution K f x ↔ K x = f :=
  Iff.rfl

/-- Abstract $n$-dimensional Galerkin equation: $x_n \in X_n$ and $P_n(\mathcal{K} x_n) = P_n f$. -/
def IsGalerkinSolution (b : HilbertBasis ℕ ℝ X) (n : ℕ) (K : X → X) (f x_n : X) : Prop :=
  x_n ∈ galerkinSubspace b n ∧ galerkinProj b n (K x_n) = galerkinProj b n f

/-- Definitional unfolding of `IsGalerkinSolution`. -/
theorem isGalerkinSolution_def (b : HilbertBasis ℕ ℝ X) (n : ℕ) (K : X → X) (f x_n : X) :
    IsGalerkinSolution b n K f x_n =
      (x_n ∈ galerkinSubspace b n ∧ galerkinProj b n (K x_n) = galerkinProj b n f) := by
  rfl

/-- Characterization of `IsGalerkinSolution`. -/
@[simp, grind =]
theorem isGalerkinSolution_iff (b : HilbertBasis ℕ ℝ X) (n : ℕ) (K : X → X) (f x_n : X) :
    IsGalerkinSolution b n K f x_n ↔
      x_n ∈ galerkinSubspace b n ∧ galerkinProj b n (K x_n) = galerkinProj b n f :=
  Iff.rfl

/-- Equivalence between the projected Galerkin equation for an expansion
$\sum_{i < n} c_i \phi_i$ and the $n \times n$ system of inner-product moment equations. -/
theorem isGalerkinSolution_sum_iff (b : HilbertBasis ℕ ℝ X) (n : ℕ) (K : X → X) (f : X)
    (c : Fin n → ℝ) :
    IsGalerkinSolution b n K f (∑ i : Fin n, c i • b i) ↔
      ∀ j : Fin n, ⟪K (∑ i : Fin n, c i • b i), b j⟫_ℝ = ⟪f, b j⟫_ℝ := by
  rw [isGalerkinSolution_iff, and_iff_right (sum_smul_mem_galerkinSubspace b n c),
    galerkinProj_eq_iff]

end GalerkinProjection

/-! ### Section 2: Compact Operator Closure and Strong-to-Norm Projection Convergence -/

section CompactAndProjectionLimits

/-- A sequence of continuous linear maps into a normed space whose values converge at every vector
is uniformly bounded in operator norm when the domain is a Banach space. -/
private lemma exists_opNorm_bound_of_tendsto_pointwise
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T : ℕ → V →L[ℝ] W} {g : V → W}
    (hlim : ∀ u : V, Tendsto (fun n ↦ T n u) atTop (𝓝 (g u))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C := by
  have hpt : ∀ u : V, ∃ C_u : ℝ, ∀ n : ℕ, ‖T n u‖ ≤ C_u := fun u ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim u).norm 1 zero_lt_one
    refine ⟨‖g u‖ + 1 + ∑ k ∈ Finset.range N, ‖T k u‖, fun n ↦ ?_⟩
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, ‖T k u‖ :=
      Finset.sum_nonneg fun k _ ↦ norm_nonneg _
    rcases le_or_gt N n with hn | hn
    · have hdist : dist ‖T n u‖ ‖g u‖ < 1 := hN n hn
      rw [Real.dist_eq] at hdist
      linarith [abs_sub_le_iff.mp hdist.le]
    · have hle : ‖T n u‖ ≤ ∑ k ∈ Finset.range N, ‖T k u‖ :=
        Finset.single_le_sum (fun k _ ↦ norm_nonneg (T k u)) (Finset.mem_range.mpr hn)
      linarith [norm_nonneg (g u)]
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  exact ⟨max C 0, le_max_right _ _, fun n ↦ (hC n).trans (le_max_left _ _)⟩

/-- If a sequence of compact bounded linear operators from a normed space `V` to a complete normed
space `W` converges in operator norm to `K`, then `K` is compact. -/
theorem isCompactOperator_of_tendsto_opNorm
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (K : V →L[ℝ] W) (K_seq : ℕ → V →L[ℝ] W)
    (hK_seq : ∀ n, IsCompactOperator (K_seq n))
    (htend : Tendsto K_seq atTop (𝓝 K)) :
    IsCompactOperator K :=
  isCompactOperator_of_tendsto htend (Eventually.of_forall hK_seq)

/-- Operator-norm formulation of compact-operator closure: if `∀ n, IsCompactOperator (K_seq n)`
and `‖K_seq n - K‖ → 0`, then `IsCompactOperator K`. -/
theorem isCompactOperator_of_tendsto_norm_sub
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (K : V →L[ℝ] W) (K_seq : ℕ → V →L[ℝ] W)
    (hK_seq : ∀ n, IsCompactOperator (K_seq n))
    (htend : Tendsto (fun n ↦ ‖K_seq n - K‖) atTop (𝓝 0)) :
    IsCompactOperator K :=
  isCompactOperator_of_tendsto_opNorm K K_seq hK_seq
    (tendsto_iff_norm_sub_tendsto_zero.mpr htend)

/-- Strong convergence $T_n u \to u$ on a Banach space implies operator-norm convergence
$\|K - T_n K\| \to 0$ for every compact operator $K : V \to V$, without requiring idempotence. -/
theorem tendsto_opNorm_sub_comp_of_tendsto_pointwise
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (P : ℕ → V →L[ℝ] V) (hP : ∀ u : V, Tendsto (fun n ↦ P n u) atTop (𝓝 u))
    (K : V →L[ℝ] V) (hK : IsCompactOperator K) :
    Tendsto (fun n ↦ ‖K - P n ∘L K‖) atTop (𝓝 0) := by
  let R : ℕ → V →L[ℝ] V := fun n ↦ ContinuousLinearMap.id ℝ V - P n
  have hR_lim : ∀ u : V, Tendsto (fun n ↦ R n u) atTop (𝓝 (0 : V)) := fun u ↦ by
    simpa [R] using (tendsto_const_nhds (x := u)).sub (hP u)
  obtain ⟨C, -, hR_bdd⟩ := exists_opNorm_bound_of_tendsto_pointwise hR_lim
  have hcomp : Tendsto (fun n ↦ R n ∘L K) atTop (𝓝 0) :=
    ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator hR_bdd hR_lim K hK
  have heq : (fun n ↦ R n ∘L K) = fun n ↦ K - P n ∘L K := by
    ext n x
    simp [R]
  rw [heq] at hcomp
  exact tendsto_zero_iff_norm_tendsto_zero.mp hcomp

/-- For a family of bounded projections $P_n$ on a Banach space $V$ converging strongly to the
identity and a compact operator $K : V \to V$, the truncation error $\|K - P_n K\|$ converges to
$0$ as $n \to \infty$. -/
theorem tendsto_opNorm_sub_comp_of_isCompactOperator
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (P : ℕ → V →L[ℝ] V) (hP_idem : ∀ n, P n ∘L P n = P n)
    (hP_lim : ∀ u : V, Tendsto (fun n ↦ P n u) atTop (𝓝 u))
    (K : V →L[ℝ] V) (hK : IsCompactOperator K) :
    Tendsto (fun n ↦ ‖K - P n ∘L K‖) atTop (𝓝 0) := by
  -- The complementary projections `I - P n` fix the projection residuals `K - P n ∘L K`.
  have hres : ∀ n,
      (ContinuousLinearMap.id ℝ V - P n) ∘L (K - P n ∘L K) = K - P n ∘L K := fun n ↦ by
    have hidem := congrArg (· ∘L K) (hP_idem n)
    ext x
    have hx := DFunLike.congr_fun hidem x
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_sub] at hx ⊢
    rw [hx, sub_self, sub_zero]
  obtain ⟨C, _, hC⟩ := exists_opNorm_bound_of_tendsto_pointwise
    (T := fun n ↦ ContinuousLinearMap.id ℝ V - P n) (g := fun _ ↦ 0) fun u ↦ by
      simpa using (tendsto_const_nhds (x := u)).sub (hP_lim u)
  have hbase := tendsto_opNorm_sub_comp_of_tendsto_pointwise P hP_lim K hK
  have hsq : Tendsto
      (fun n ↦ ‖(ContinuousLinearMap.id ℝ V - P n) ∘L (K - P n ∘L K)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hbase.const_mul C)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  exact hsq.congr fun n ↦ congrArg Norm.norm (hres n)

/-- Specialization of projection-compact norm convergence to the Hilbert-basis Galerkin
projections `galerkinProj b n` on a real Hilbert space. -/
theorem tendsto_opNorm_sub_galerkinProj_comp_of_isCompactOperator
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (b : HilbertBasis ℕ ℝ X) (K : X →L[ℝ] X) (hK : IsCompactOperator K) :
    Tendsto (fun n ↦ ‖K - galerkinProj b n ∘L K‖) atTop (𝓝 0) :=
  tendsto_opNorm_sub_comp_of_isCompactOperator (galerkinProj b) (galerkinProj_comp_self b)
    (tendsto_galerkinProj b) K hK

end CompactAndProjectionLimits

/-! ### Section 3: Atkinson Perturbation Theory and Galerkin Error Estimates -/

section AtkinsonPerturbation

/-- Quantitative Neumann-series perturbation lemma on a Banach space: if `A` is invertible and
`‖A - A_seq n‖ → 0`, then `A_seq n` is eventually invertible with uniformly bounded inverse. -/
private lemma exists_isUnit_and_uniform_bound_of_tendsto_norm_sub
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {A : V →L[ℝ] V} (hA : IsUnit A) {A_seq : ℕ → V →L[ℝ] V}
    (htend : Tendsto (fun n ↦ ‖A - A_seq n‖) atTop (𝓝 0)) :
    ∃ N : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ n ≥ N, IsUnit (A_seq n) ∧ ‖Ring.inverse (A_seq n)‖ ≤ M := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨0, 0, le_rfl, fun n _ ↦ ⟨?_, ?_⟩⟩
    · rw [Subsingleton.elim (A_seq n) 1]
      exact isUnit_one
    · rw [Subsingleton.elim (Ring.inverse (A_seq n)) 0, norm_zero]
  · obtain ⟨u, rfl⟩ := hA
    have hu_pos : 0 < ‖(↑u⁻¹ : V →L[ℝ] V)‖ := Units.norm_pos u⁻¹
    have hr_pos : 0 < (2 * ‖(↑u⁻¹ : V →L[ℝ] V)‖)⁻¹ := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (2 * ‖(↑u⁻¹ : V →L[ℝ] V)‖)⁻¹ hr_pos
    refine ⟨N, 2 * ‖(↑u⁻¹ : V →L[ℝ] V)‖, by positivity, fun n hn ↦ ?_⟩
    have hdist : ‖(u : V →L[ℝ] V) - A_seq n‖ < (2 * ‖(↑u⁻¹ : V →L[ℝ] V)‖)⁻¹ := by
      simpa only [Real.dist_eq, sub_zero, abs_norm] using hN n hn
    have hnear : ‖A_seq n - (u : V →L[ℝ] V)‖ < ‖(↑u⁻¹ : V →L[ℝ] V)‖⁻¹ := by
      rw [norm_sub_rev]
      refine hdist.trans ?_
      exact inv_strictAnti₀ hu_pos (by linarith)
    refine ⟨(u.ofNearby (A_seq n) hnear).isUnit, ?_⟩
    refine ContinuousLinearMap.norm_ringInverse_le_of_forall_norm_le (by positivity) fun x ↦ ?_
    have hx_id : x = (↑u⁻¹ : V →L[ℝ] V) ((u : V →L[ℝ] V) x) :=
      (DFunLike.congr_fun u.inv_mul x).symm
    have hsplit : (u : V →L[ℝ] V) x = A_seq n x + ((u : V →L[ℝ] V) - A_seq n) x := by
      simp
    have htri : ‖x‖ ≤ ‖(↑u⁻¹ : V →L[ℝ] V)‖ * ‖A_seq n x‖ +
        ‖(↑u⁻¹ : V →L[ℝ] V)‖ * (‖(u : V →L[ℝ] V) - A_seq n‖ * ‖x‖) := by
      calc
        ‖x‖ = ‖(↑u⁻¹ : V →L[ℝ] V) (A_seq n x + ((u : V →L[ℝ] V) - A_seq n) x)‖ := by
          rw [← hsplit, ← hx_id]
        _ ≤ ‖(↑u⁻¹ : V →L[ℝ] V)‖ * ‖A_seq n x + ((u : V →L[ℝ] V) - A_seq n) x‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖(↑u⁻¹ : V →L[ℝ] V)‖ * (‖A_seq n x‖ + ‖((u : V →L[ℝ] V) - A_seq n) x‖) := by
          gcongr
          exact norm_add_le _ _
        _ ≤ ‖(↑u⁻¹ : V →L[ℝ] V)‖ *
            (‖A_seq n x‖ + ‖(u : V →L[ℝ] V) - A_seq n‖ * ‖x‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖(↑u⁻¹ : V →L[ℝ] V)‖ * ‖A_seq n x‖ +
            ‖(↑u⁻¹ : V →L[ℝ] V)‖ * (‖(u : V →L[ℝ] V) - A_seq n‖ * ‖x‖) := by ring
    have hhalf : ‖(↑u⁻¹ : V →L[ℝ] V)‖ * ‖(u : V →L[ℝ] V) - A_seq n‖ ≤ 1 / 2 := by
      calc
        ‖(↑u⁻¹ : V →L[ℝ] V)‖ * ‖(u : V →L[ℝ] V) - A_seq n‖ ≤
            ‖(↑u⁻¹ : V →L[ℝ] V)‖ * (2 * ‖(↑u⁻¹ : V →L[ℝ] V)‖)⁻¹ :=
          mul_le_mul_of_nonneg_left hdist.le hu_pos.le
        _ = 1 / 2 := by field_simp [hu_pos.ne']
    have hprod : ‖(↑u⁻¹ : V →L[ℝ] V)‖ * (‖(u : V →L[ℝ] V) - A_seq n‖ * ‖x‖) ≤
        (1 / 2) * ‖x‖ := by
      calc
        ‖(↑u⁻¹ : V →L[ℝ] V)‖ * (‖(u : V →L[ℝ] V) - A_seq n‖ * ‖x‖) =
            (‖(↑u⁻¹ : V →L[ℝ] V)‖ * ‖(u : V →L[ℝ] V) - A_seq n‖) * ‖x‖ := by ring
        _ ≤ (1 / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hhalf (norm_nonneg x)
    linarith

/-- By Banach's open mapping theorem, if $\mu I - K$ is bijective on a Banach space $V$, then
$\mu I - K$ is a unit in `V →L[ℝ] V`. -/
theorem isUnit_smul_id_sub_of_bijective
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (K : V →L[ℝ] V) (μ : ℝ)
    (hbij : Function.Bijective (μ • ContinuousLinearMap.id ℝ V - K)) :
    IsUnit (μ • ContinuousLinearMap.id ℝ V - K) :=
  ContinuousLinearMap.isUnit_iff_bijective.mpr hbij

/-- If $\mu I - K$ is bijective on a Banach space $V$ and $\|K - P_n K\| \to 0$, then for all
sufficiently large $n$, $\mu I - P_n K$ is invertible in `V →L[ℝ] V` with uniformly bounded
inverse norm. -/
theorem exists_isUnit_and_uniform_bound_smul_id_sub_comp
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (K : V →L[ℝ] V) (μ : ℝ)
    (hbij : Function.Bijective (μ • ContinuousLinearMap.id ℝ V - K))
    (P : ℕ → V →L[ℝ] V)
    (hPK : Tendsto (fun n ↦ ‖K - P n ∘L K‖) atTop (𝓝 0)) :
    ∃ N : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ n ≥ N,
      IsUnit (μ • ContinuousLinearMap.id ℝ V - P n ∘L K) ∧
        ‖Ring.inverse (μ • ContinuousLinearMap.id ℝ V - P n ∘L K)‖ ≤ M := by
  have hA := isUnit_smul_id_sub_of_bijective K μ hbij
  have hdiff : (fun n ↦ ‖(μ • ContinuousLinearMap.id ℝ V - K) -
      (μ • ContinuousLinearMap.id ℝ V - P n ∘L K)‖) = fun n ↦ ‖K - P n ∘L K‖ := by
    ext n
    have hsub : (μ • ContinuousLinearMap.id ℝ V - K) -
        (μ • ContinuousLinearMap.id ℝ V - P n ∘L K) = -(K - P n ∘L K) := by abel
    rw [hsub, norm_neg]
  exact exists_isUnit_and_uniform_bound_of_tendsto_norm_sub hA (hdiff ▸ hPK)

private lemma proj_apply_eq_self_of_mem_range
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : V →L[ℝ] V} (hQ : Q ∘L Q = Q) {v : V} (hv : v ∈ LinearMap.range (Q : V →ₗ[ℝ] V)) :
    Q v = v := by
  obtain ⟨w, rfl⟩ := hv
  exact DFunLike.congr_fun hQ w

/-- When $\mu I - P_n K$ is invertible and $P_n$ is idempotent, the projected equation
$u_n \in \mathrm{range}(P_n)$ with $P_n((\mu I - K) u_n) = P_n F$ has a unique solution, namely
$u_n = (\mu I - P_n K)^{-1}(P_n F)$. -/
theorem existsUnique_projected_solution
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : V →L[ℝ] V) (μ : ℝ) (P : ℕ → V →L[ℝ] V) (n : ℕ)
    (hUnit : IsUnit (μ • ContinuousLinearMap.id ℝ V - P n ∘L K))
    (hPn : P n ∘L P n = P n) (F : V) :
    ∃! u_n : V, u_n ∈ LinearMap.range (P n : V →ₗ[ℝ] V) ∧
      P n ((μ • ContinuousLinearMap.id ℝ V - K) u_n) = P n F := by
  let Ln : V →L[ℝ] V := μ • ContinuousLinearMap.id ℝ V - P n ∘L K
  have hproj_eq : ∀ v ∈ LinearMap.range (P n : V →ₗ[ℝ] V),
      P n ((μ • ContinuousLinearMap.id ℝ V - K) v) = Ln v := fun v hv ↦ by
    simp [Ln, map_sub, map_smul, proj_apply_eq_self_of_mem_range hPn hv]
  let cand : V := Ring.inverse Ln (P n F)
  have hLn_cand : Ln cand = P n F := ContinuousLinearMap.apply_ringInverse_apply hUnit (P n F)
  have hcand_mem : cand ∈ LinearMap.range (P n : V →ₗ[ℝ] V) := by
    rcases eq_or_ne μ 0 with rfl | hμ
    · have hsurj := ContinuousLinearMap.apply_ringInverse_apply hUnit cand
      refine ⟨-K (Ring.inverse Ln cand), ?_⟩
      simpa [Ln, map_neg] using hsurj
    · refine ⟨μ⁻¹ • (F + K cand), ?_⟩
      have hμ_eq : μ • cand = P n (F + K cand) := by
        have hsub : μ • cand - P n (K cand) = P n F := hLn_cand
        rw [map_add, ← hsub, sub_add_cancel]
      change P n (μ⁻¹ • (F + K cand)) = cand
      rw [map_smul, ← hμ_eq, inv_smul_smul₀ hμ]
  refine ⟨cand, ⟨hcand_mem, (hproj_eq cand hcand_mem).trans hLn_cand⟩, ?_⟩
  rintro v ⟨hv_mem, hv_eq⟩
  have hLv : Ln v = P n F := (hproj_eq v hv_mem).symm.trans hv_eq
  calc
    v = Ring.inverse Ln (Ln v) := (ContinuousLinearMap.ringInverse_apply_apply hUnit v).symm
    _ = cand := by rw [hLv]

/-- Atkinson's perturbation and Galerkin error theorem: if $\mu I - K$ is bijective on a Banach
space $V$, $P_n$ is a sequence of bounded projections, and $\|K - P_n K\| \to 0$, then
$\mu I - K$ is invertible and there exist $N \in \mathbb{N}$ and $M \ge 0$ such that for all
$n \ge N$, $\mu I - P_n K$ is invertible with $\|(\mu I - P_n K)^{-1}\| \le M$, and any exact
solution $(\mu I - K) u = F$ and projected solution $u_n \in \mathrm{range}(P_n)$ of
$P_n(\mu I - K) u_n = P_n F$ satisfy
$u - u_n = \mu (\mu I - P_n K)^{-1}(u - P_n u)$ together with the two-sided error bounds. -/
theorem atkinson_galerkin_error_estimate
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (K : V →L[ℝ] V) (μ : ℝ)
    (hbij : Function.Bijective (μ • ContinuousLinearMap.id ℝ V - K))
    (P : ℕ → V →L[ℝ] V) (hP_idem : ∀ n, P n ∘L P n = P n)
    (hPK : Tendsto (fun n ↦ ‖K - P n ∘L K‖) atTop (𝓝 0)) :
    IsUnit (μ • ContinuousLinearMap.id ℝ V - K) ∧
      ∃ N : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ n ≥ N,
        IsUnit (μ • ContinuousLinearMap.id ℝ V - P n ∘L K) ∧
        ‖Ring.inverse (μ • ContinuousLinearMap.id ℝ V - P n ∘L K)‖ ≤ M ∧
        ∀ F u u_n : V,
          (μ • ContinuousLinearMap.id ℝ V - K) u = F →
          u_n ∈ LinearMap.range (P n : V →ₗ[ℝ] V) →
          P n ((μ • ContinuousLinearMap.id ℝ V - K) u_n) = P n F →
          u - u_n =
            μ • Ring.inverse (μ • ContinuousLinearMap.id ℝ V - P n ∘L K) (u - P n u) ∧
          ((|μ| / ‖μ • ContinuousLinearMap.id ℝ V - P n ∘L K‖) * ‖u - P n u‖ ≤ ‖u - u_n‖ ∧
            ‖u - u_n‖ ≤
              |μ| * ‖Ring.inverse (μ • ContinuousLinearMap.id ℝ V - P n ∘L K)‖ *
                ‖u - P n u‖) := by
  refine ⟨isUnit_smul_id_sub_of_bijective K μ hbij, ?_⟩
  obtain ⟨N, M, hM0, hNM⟩ := exists_isUnit_and_uniform_bound_smul_id_sub_comp K μ hbij P hPK
  refine ⟨N, M, hM0, fun n hn ↦ ?_⟩
  obtain ⟨hUnit_n, hBound_n⟩ := hNM n hn
  refine ⟨hUnit_n, hBound_n, fun F u u_n hu hu_n_mem hu_n_eq ↦ ?_⟩
  let Ln : V →L[ℝ] V := μ • ContinuousLinearMap.id ℝ V - P n ∘L K
  -- Algebraic identity `Ln (u - u_n) = μ • (u - P n u)`
  have hLn_diff : Ln (u - u_n) = μ • (u - P n u) := by
    have hP_un : P n u_n = u_n := proj_apply_eq_self_of_mem_range (hP_idem n) hu_n_mem
    have hLn_un : Ln u_n = P n F := by
      simpa [Ln, map_sub, map_smul, hP_un] using hu_n_eq
    have hPF : P n F = μ • P n u - P n (K u) := by
      simpa [map_sub, map_smul] using (congrArg (P n) hu).symm
    rw [map_sub, hLn_un, hPF]
    simp only [Ln, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, smul_sub]
    abel
  have herr : u - u_n = μ • Ring.inverse Ln (u - P n u) := by
    calc
      u - u_n = Ring.inverse Ln (Ln (u - u_n)) :=
        (ContinuousLinearMap.ringInverse_apply_apply hUnit_n (u - u_n)).symm
      _ = Ring.inverse Ln (μ • (u - P n u)) := by rw [hLn_diff]
      _ = μ • Ring.inverse Ln (u - P n u) := map_smul _ _ _
  refine ⟨herr, ?_, ?_⟩
  · rcases eq_or_lt_of_le (norm_nonneg Ln) with h0 | hpos
    · rw [← h0, div_zero, zero_mul]
      exact norm_nonneg _
    · rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      calc
        |μ| * ‖u - P n u‖ = ‖μ • (u - P n u)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖Ln (u - u_n)‖ := by rw [← hLn_diff]
        _ ≤ ‖Ln‖ * ‖u - u_n‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖u - u_n‖ * ‖Ln‖ := mul_comm _ _
  · calc
      ‖u - u_n‖ = ‖μ • Ring.inverse Ln (u - P n u)‖ := by rw [herr]
      _ = |μ| * ‖Ring.inverse Ln (u - P n u)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |μ| * (‖Ring.inverse Ln‖ * ‖u - P n u‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg μ)
      _ = |μ| * ‖Ring.inverse Ln‖ * ‖u - P n u‖ := by ring

/-- Uniform quasi-optimality consequence of Atkinson's Galerkin theorem when $\mu \ne 0$, $K$ is
compact, and $P_n u \to u$ strongly: there exist $N \in \mathbb{N}$ and constants
$0 < c_1 \le c_2$ independent of $n$ and $F$ such that both the exact and projected equations are
uniquely solvable for $n \ge N$ and $c_1 \|u - P_n u\| \le \|u - u_n\| \le c_2 \|u - P_n u\|$. -/
theorem exists_quasiOptimality_bounds_of_atkinson
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (K : V →L[ℝ] V) (μ : ℝ) (hμ : μ ≠ 0)
    (hbij : Function.Bijective (μ • ContinuousLinearMap.id ℝ V - K))
    (P : ℕ → V →L[ℝ] V) (hP_idem : ∀ n, P n ∘L P n = P n)
    (hP_lim : ∀ u : V, Tendsto (fun n ↦ P n u) atTop (𝓝 u))
    (hK : IsCompactOperator K) :
    ∃ N : ℕ, ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ n ≥ N, ∀ F : V,
      (∃! u : V, (μ • ContinuousLinearMap.id ℝ V - K) u = F) ∧
      (∃! u_n : V, u_n ∈ LinearMap.range (P n : V →ₗ[ℝ] V) ∧
        P n ((μ • ContinuousLinearMap.id ℝ V - K) u_n) = P n F) ∧
      ∀ u u_n : V,
        (μ • ContinuousLinearMap.id ℝ V - K) u = F →
        u_n ∈ LinearMap.range (P n : V →ₗ[ℝ] V) →
        P n ((μ • ContinuousLinearMap.id ℝ V - K) u_n) = P n F →
        c₁ * ‖u - P n u‖ ≤ ‖u - u_n‖ ∧ ‖u - u_n‖ ≤ c₂ * ‖u - P n u‖ := by
  have hPK := tendsto_opNorm_sub_comp_of_isCompactOperator P hP_idem hP_lim K hK
  obtain ⟨-, N₁, M, _, hAtk⟩ := atkinson_galerkin_error_estimate K μ hbij P hP_idem hPK
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hPK 1 zero_lt_one
  let L : V →L[ℝ] V := μ • ContinuousLinearMap.id ℝ V - K
  have hL_pos : 0 < ‖L‖ + 1 := by positivity
  let c₁ : ℝ := |μ| / (‖L‖ + 1)
  have hc₁_pos : 0 < c₁ := div_pos (abs_pos.mpr hμ) hL_pos
  let c₂ : ℝ := max c₁ (|μ| * M)
  refine ⟨max N₁ N₂, c₁, c₂, hc₁_pos, le_max_left _ _, fun n hn F ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  obtain ⟨hUnit_n, hInv_n, hEst_n⟩ := hAtk n hn₁
  refine ⟨hbij.existsUnique F,
    existsUnique_projected_solution K μ P n hUnit_n (hP_idem n) F,
    fun u u_n hu hu_n_mem hu_n_eq ↦ ?_⟩
  obtain ⟨herr, -, hupper_raw⟩ := hEst_n F u u_n hu hu_n_mem hu_n_eq
  let Ln : V →L[ℝ] V := μ • ContinuousLinearMap.id ℝ V - P n ∘L K
  have hLn_le : ‖Ln‖ ≤ ‖L‖ + 1 := by
    have hdiff : Ln = L + (K - P n ∘L K) := by
      simp only [Ln, L]
      abel
    have hdist : ‖K - P n ∘L K‖ < 1 := by
      simpa only [Real.dist_eq, sub_zero, abs_norm] using hN₂ n hn₂
    calc
      ‖Ln‖ = ‖L + (K - P n ∘L K)‖ := by rw [hdiff]
      _ ≤ ‖L‖ + ‖K - P n ∘L K‖ := norm_add_le _ _
      _ ≤ ‖L‖ + 1 := by linarith
  have hLn_apply : Ln (u - u_n) = μ • (u - P n u) := by
    calc
      Ln (u - u_n) = Ln (μ • Ring.inverse Ln (u - P n u)) := by rw [herr]
      _ = μ • Ln (Ring.inverse Ln (u - P n u)) := map_smul _ _ _
      _ = μ • (u - P n u) := by
        rw [ContinuousLinearMap.apply_ringInverse_apply hUnit_n]
  refine ⟨?_, ?_⟩
  · rw [show c₁ * ‖u - P n u‖ = (|μ| * ‖u - P n u‖) / (‖L‖ + 1) by
      simp [c₁, div_mul_eq_mul_div], div_le_iff₀ hL_pos]
    calc
      |μ| * ‖u - P n u‖ = ‖μ • (u - P n u)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖Ln (u - u_n)‖ := by rw [← hLn_apply]
      _ ≤ ‖Ln‖ * ‖u - u_n‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖L‖ + 1) * ‖u - u_n‖ := mul_le_mul_of_nonneg_right hLn_le (norm_nonneg _)
      _ = ‖u - u_n‖ * (‖L‖ + 1) := mul_comm _ _
  · calc
      ‖u - u_n‖ ≤ |μ| * ‖Ring.inverse Ln‖ * ‖u - P n u‖ := hupper_raw
      _ ≤ (|μ| * M) * ‖u - P n u‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hInv_n (abs_nonneg μ)) (norm_nonneg _)
      _ ≤ c₂ * ‖u - P n u‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Norm convergence $u_n \to u$ of any sequence of projected Galerkin solutions under the
hypotheses of `exists_quasiOptimality_bounds_of_atkinson`. -/
theorem tendsto_projected_solution_of_atkinson
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (K : V →L[ℝ] V) (μ : ℝ) (hμ : μ ≠ 0)
    (hbij : Function.Bijective (μ • ContinuousLinearMap.id ℝ V - K))
    (P : ℕ → V →L[ℝ] V) (hP_idem : ∀ n, P n ∘L P n = P n)
    (hP_lim : ∀ u : V, Tendsto (fun n ↦ P n u) atTop (𝓝 u))
    (hK : IsCompactOperator K)
    {F u : V} (hu : (μ • ContinuousLinearMap.id ℝ V - K) u = F)
    {u_seq : ℕ → V}
    (hu_seq : ∀ᶠ n in atTop, u_seq n ∈ LinearMap.range (P n : V →ₗ[ℝ] V) ∧
      P n ((μ • ContinuousLinearMap.id ℝ V - K) (u_seq n)) = P n F) :
    Tendsto u_seq atTop (𝓝 u) ∧ Tendsto (fun n ↦ ‖u - u_seq n‖) atTop (𝓝 0) := by
  obtain ⟨N, c₁, c₂, _, _, hQ⟩ :=
    exists_quasiOptimality_bounds_of_atkinson K μ hμ hbij P hP_idem hP_lim hK
  have hnorm : Tendsto (fun n ↦ ‖u - u_seq n‖) atTop (𝓝 0) := by
    have hproj_zero : Tendsto (fun n ↦ c₂ * ‖u - P n u‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ ‖u - P n u‖) atTop (𝓝 0) := by
        simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp (hP_lim u)
      simpa only [mul_zero] using h0.const_mul c₂
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hproj_zero
    filter_upwards [eventually_ge_atTop N, hu_seq] with n hn ⟨hmem, heq⟩
    exact ((hQ n hn F).2.2 u (u_seq n) hu hmem heq).2
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_, hnorm⟩
  simpa only [norm_sub_rev] using hnorm

end AtkinsonPerturbation

/-! ### Section 4: Coupled Block Lower-Triangular Projection Quasi-Optimality -/

section BlockLowerTriangular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Componentwise operator family on the Hilbert $L^2$ product `WithLp 2 (H × H)`, sending
$(x, y)$ to $(Q_n x, Q_n y)$. -/
noncomputable def prodProj (Q : ℕ → H →L[ℝ] H) (n : ℕ) :
    WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap ∘L
    ((Q n ∘L WithLp.fstL 2 ℝ H H).prod (Q n ∘L WithLp.sndL 2 ℝ H H))

/-- Definitional formula for `prodProj`. -/
theorem prodProj_def (Q : ℕ → H →L[ℝ] H) (n : ℕ) :
    prodProj Q n =
      (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap ∘L
        ((Q n ∘L WithLp.fstL 2 ℝ H H).prod (Q n ∘L WithLp.sndL 2 ℝ H H)) := by
  rfl

/-- Pointwise evaluation of `prodProj` on `WithLp 2 (H × H)`. -/
theorem prodProj_apply (Q : ℕ → H →L[ℝ] H) (n : ℕ) (u : WithLp 2 (H × H)) :
    prodProj Q n u = WithLp.toLp 2 (Q n u.fst, Q n u.snd) := by
  rfl

/-- First coordinate of `prodProj Q n u`. -/
@[simp]
theorem prodProj_fst (Q : ℕ → H →L[ℝ] H) (n : ℕ) (u : WithLp 2 (H × H)) :
    (prodProj Q n u).fst = Q n u.fst := by
  rfl

/-- Second coordinate of `prodProj Q n u`. -/
@[simp]
theorem prodProj_snd (Q : ℕ → H →L[ℝ] H) (n : ℕ) (u : WithLp 2 (H × H)) :
    (prodProj Q n u).snd = Q n u.snd := by
  rfl

/-- Componentwise idempotence passes to `prodProj`. -/
theorem prodProj_comp_self {Q : ℕ → H →L[ℝ] H} (hQ : ∀ n, Q n ∘L Q n = Q n) (n : ℕ) :
    prodProj Q n ∘L prodProj Q n = prodProj Q n := by
  ext u
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · exact DFunLike.congr_fun (hQ n) u.fst
  · exact DFunLike.congr_fun (hQ n) u.snd

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private lemma withLp_ext {u v : WithLp 2 (H × H)} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) :
    u = v :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- `prodProj Q n` is bounded in operator norm by `‖Q n‖`. -/
theorem norm_prodProj_le (Q : ℕ → H →L[ℝ] H) (n : ℕ) :
    ‖prodProj Q n‖ ≤ ‖Q n‖ := by
  have hsq : ∀ u : WithLp 2 (H × H), ‖prodProj Q n u‖ ^ 2 ≤ ‖Q n‖ ^ 2 * ‖u‖ ^ 2 := fun u ↦ by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, mul_add]
    simp only [prodProj_fst, prodProj_snd]
    refine add_le_add ?_ ?_
    · exact (mul_pow ‖Q n‖ ‖u.fst‖ 2) ▸
        pow_le_pow_left₀ (norm_nonneg _) ((Q n).le_opNorm u.fst) 2
    · exact (mul_pow ‖Q n‖ ‖u.snd‖ 2) ▸
        pow_le_pow_left₀ (norm_nonneg _) ((Q n).le_opNorm u.snd) 2
  calc
    ‖prodProj Q n‖ ≤ Real.sqrt (‖Q n‖ ^ 2) :=
      ContinuousLinearMap.opNorm_le_sqrt_of_forall_sq_norm_le _ (sq_nonneg _) hsq
    _ = ‖Q n‖ := Real.sqrt_sq (norm_nonneg _)

/-- Strong convergence on `H` passes to strong convergence of `prodProj Q n` on
`WithLp 2 (H × H)`. -/
theorem tendsto_prodProj {Q : ℕ → H →L[ℝ] H}
    (hQ_lim : ∀ x : H, Tendsto (fun n ↦ Q n x) atTop (𝓝 x))
    (u : WithLp 2 (H × H)) :
    Tendsto (fun n ↦ prodProj Q n u) atTop (𝓝 u) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  have hpair : Tendsto (fun n ↦ (Q n u.fst, Q n u.snd)) atTop (𝓝 (u.fst, u.snd)) :=
    (hQ_lim u.fst).prodMk_nhds (hQ_lim u.snd)
  exact (e.symm.continuous.tendsto (u.fst, u.snd)).comp hpair

/-- A pair lies in `LinearMap.range (prodProj Q n)` iff both coordinates lie in
`LinearMap.range (Q n)`. -/
theorem mem_range_prodProj_iff (Q : ℕ → H →L[ℝ] H) (n : ℕ) (u : WithLp 2 (H × H)) :
    u ∈ LinearMap.range (prodProj Q n : WithLp 2 (H × H) →ₗ[ℝ] WithLp 2 (H × H)) ↔
      u.fst ∈ LinearMap.range (Q n : H →ₗ[ℝ] H) ∧
        u.snd ∈ LinearMap.range (Q n : H →ₗ[ℝ] H) := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨w.fst, rfl⟩, ⟨w.snd, rfl⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨WithLp.toLp 2 (x, y), withLp_ext hx hy⟩

/-- Unipotent block lower-triangular continuous linear operator on `WithLp 2 (H × H)`, sending
$(x, y)$ to $(x, M x + y)$. -/
noncomputable def lowerTriCLM (M : H →L[ℝ] H) :
    WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap ∘L
    ((WithLp.fstL 2 ℝ H H).prod (M ∘L WithLp.fstL 2 ℝ H H + WithLp.sndL 2 ℝ H H))

/-- Definitional formula for `lowerTriCLM`. -/
theorem lowerTriCLM_def (M : H →L[ℝ] H) :
    lowerTriCLM M =
      (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap ∘L
        ((WithLp.fstL 2 ℝ H H).prod (M ∘L WithLp.fstL 2 ℝ H H + WithLp.sndL 2 ℝ H H)) := by
  rfl

/-- Pointwise evaluation of `lowerTriCLM M` on `WithLp 2 (H × H)`. -/
theorem lowerTriCLM_apply (M : H →L[ℝ] H) (u : WithLp 2 (H × H)) :
    lowerTriCLM M u = WithLp.toLp 2 (u.fst, M u.fst + u.snd) := by
  rfl

/-- First coordinate of `lowerTriCLM M u`. -/
@[simp]
theorem lowerTriCLM_fst (M : H →L[ℝ] H) (u : WithLp 2 (H × H)) :
    (lowerTriCLM M u).fst = u.fst := by
  rfl

/-- Second coordinate of `lowerTriCLM M u`. -/
@[simp]
theorem lowerTriCLM_snd (M : H →L[ℝ] H) (u : WithLp 2 (H × H)) :
    (lowerTriCLM M u).snd = M u.fst + u.snd := by
  rfl

/-- At `M = 0`, `lowerTriCLM 0` is the identity operator on `WithLp 2 (H × H)`. -/
@[simp]
theorem lowerTriCLM_zero :
    lowerTriCLM (0 : H →L[ℝ] H) = ContinuousLinearMap.id ℝ (WithLp 2 (H × H)) := by
  ext u
  exact withLp_ext rfl (by simp)

/-- Composition of unipotent block lower-triangular operators adds the off-diagonal blocks. -/
theorem lowerTriCLM_comp (M₁ M₂ : H →L[ℝ] H) :
    lowerTriCLM M₁ ∘L lowerTriCLM M₂ = lowerTriCLM (M₁ + M₂) := by
  ext u
  exact withLp_ext rfl (by simp [add_assoc])

/-- Every unipotent block lower-triangular operator `lowerTriCLM M` is a unit in the algebra of
bounded operators on `WithLp 2 (H × H)`, with explicit inverse `lowerTriCLM (-M)`. -/
theorem isUnit_lowerTriCLM (M : H →L[ℝ] H) : IsUnit (lowerTriCLM M) := by
  refine ⟨⟨lowerTriCLM M, lowerTriCLM (-M), ?_, ?_⟩, rfl⟩
  · change lowerTriCLM M ∘L lowerTriCLM (-M) = ContinuousLinearMap.id ℝ _
    rw [lowerTriCLM_comp, add_neg_cancel, lowerTriCLM_zero]
  · change lowerTriCLM (-M) ∘L lowerTriCLM M = ContinuousLinearMap.id ℝ _
    rw [lowerTriCLM_comp, neg_add_cancel, lowerTriCLM_zero]

/-- The ring inverse of `lowerTriCLM M` is `lowerTriCLM (-M)`, sending $(x, y)$ to
$(x, y - M x)$. -/
@[simp]
theorem ringInverse_lowerTriCLM (M : H →L[ℝ] H) :
    Ring.inverse (lowerTriCLM M) = lowerTriCLM (-M) := by
  let u : (WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H))ˣ :=
    { val := lowerTriCLM M
      inv := lowerTriCLM (-M)
      val_inv := by
        change lowerTriCLM M ∘L lowerTriCLM (-M) = ContinuousLinearMap.id ℝ _
        rw [lowerTriCLM_comp, add_neg_cancel, lowerTriCLM_zero]
      inv_val := by
        change lowerTriCLM (-M) ∘L lowerTriCLM M = ContinuousLinearMap.id ℝ _
        rw [lowerTriCLM_comp, neg_add_cancel, lowerTriCLM_zero] }
  exact Ring.inverse_unit u

/-- Operator-norm Lipschitz bound for `lowerTriCLM`:
`‖lowerTriCLM M₁ - lowerTriCLM M₂‖ ≤ ‖M₁ - M₂‖`. -/
theorem norm_lowerTriCLM_sub_le (M₁ M₂ : H →L[ℝ] H) :
    ‖lowerTriCLM M₁ - lowerTriCLM M₂‖ ≤ ‖M₁ - M₂‖ := by
  have hsq : ∀ u : WithLp 2 (H × H),
      ‖(lowerTriCLM M₁ - lowerTriCLM M₂) u‖ ^ 2 ≤ ‖M₁ - M₂‖ ^ 2 * ‖u‖ ^ 2 := fun u ↦ by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    have hfst : ((lowerTriCLM M₁ - lowerTriCLM M₂) u).fst = 0 := by simp
    have hsnd : ((lowerTriCLM M₁ - lowerTriCLM M₂) u).snd = (M₁ - M₂) u.fst := by
      simp [sub_eq_add_neg, add_assoc]
    simp only [hfst, hsnd, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add]
    calc
      ‖(M₁ - M₂) u.fst‖ ^ 2 ≤ (‖M₁ - M₂‖ * ‖u.fst‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((M₁ - M₂).le_opNorm u.fst) 2
      _ = ‖M₁ - M₂‖ ^ 2 * ‖u.fst‖ ^ 2 := mul_pow _ _ 2
      _ ≤ ‖M₁ - M₂‖ ^ 2 * (‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  calc
    ‖lowerTriCLM M₁ - lowerTriCLM M₂‖ ≤ Real.sqrt (‖M₁ - M₂‖ ^ 2) :=
      ContinuousLinearMap.opNorm_le_sqrt_of_forall_sq_norm_le _ (sq_nonneg _) hsq
    _ = ‖M₁ - M₂‖ := Real.sqrt_sq (norm_nonneg _)

/-- Operator-norm bound `‖lowerTriCLM M‖ ≤ 1 + ‖M‖`. -/
theorem norm_lowerTriCLM_le (M : H →L[ℝ] H) :
    ‖lowerTriCLM M‖ ≤ 1 + ‖M‖ := by
  calc
    ‖lowerTriCLM M‖ = ‖lowerTriCLM 0 + (lowerTriCLM M - lowerTriCLM 0)‖ := by abel_nf
    _ ≤ ‖lowerTriCLM (0 : H →L[ℝ] H)‖ + ‖lowerTriCLM M - lowerTriCLM 0‖ := norm_add_le _ _
    _ ≤ 1 + ‖M - 0‖ := by
      gcongr
      · rw [lowerTriCLM_zero]
        exact ContinuousLinearMap.norm_id_le
      · exact norm_lowerTriCLM_sub_le M 0
    _ = 1 + ‖M‖ := by simp

/-- Coupled block lower-triangular Galerkin quasi-optimality on $V = H \oplus_2 H$: if $Q_n$ is a
sequence of bounded projections on a real Hilbert space $H$ converging strongly to the identity,
$M : H \to H$ is bounded, $W : V \to V$ is compact, and $\mathrm{lowerTriCLM}(M) - W$ is
bijective, then for all sufficiently large $n$, both the exact equation
$(\mathrm{lowerTriCLM}(M) - W) u = F$ and the componentwise projected Galerkin equation
$u_n \in \mathrm{range}(\mathrm{prodProj}(Q, n))$,
$\mathrm{prodProj}(Q, n)((\mathrm{lowerTriCLM}(M) - W) u_n) = \mathrm{prodProj}(Q, n) F$ admit
unique solutions satisfying uniform two-sided quasi-optimality bounds
$c_1 \|u - \mathrm{prodProj}(Q, n) u\| \le \|u - u_n\| \le c_2 \|u - \mathrm{prodProj}(Q, n) u\|$
with $0 < c_1 \le c_2$. -/
theorem blockLowerTriangular_galerkin_quasiOptimality [CompleteSpace H]
    (Q : ℕ → H →L[ℝ] H) (hQ_idem : ∀ n, Q n ∘L Q n = Q n)
    (hQ_lim : ∀ x : H, Tendsto (fun n ↦ Q n x) atTop (𝓝 x))
    (M : H →L[ℝ] H) (W : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H))
    (hW : IsCompactOperator W)
    (hbij : Function.Bijective (lowerTriCLM M - W)) :
    ∃ N : ℕ, ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ n ≥ N, ∀ F : WithLp 2 (H × H),
      (∃! u : WithLp 2 (H × H), (lowerTriCLM M - W) u = F) ∧
      (∃! u_n : WithLp 2 (H × H),
        u_n ∈ LinearMap.range (prodProj Q n : WithLp 2 (H × H) →ₗ[ℝ] WithLp 2 (H × H)) ∧
        prodProj Q n ((lowerTriCLM M - W) u_n) = prodProj Q n F) ∧
      ∀ u u_n : WithLp 2 (H × H),
        (lowerTriCLM M - W) u = F →
        u_n ∈ LinearMap.range (prodProj Q n : WithLp 2 (H × H) →ₗ[ℝ] WithLp 2 (H × H)) →
        prodProj Q n ((lowerTriCLM M - W) u_n) = prodProj Q n F →
        c₁ * ‖u - prodProj Q n u‖ ≤ ‖u - u_n‖ ∧
          ‖u - u_n‖ ≤ c₂ * ‖u - prodProj Q n u‖ := by
  obtain ⟨C_Q, _, hCQ⟩ := exists_opNorm_bound_of_tendsto_pointwise hQ_lim
  let A_hat : ℕ → WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) := fun n ↦ lowerTriCLM (Q n ∘L M)
  let A_hat_inv : ℕ → WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
    fun n ↦ lowerTriCLM (-(Q n ∘L M))
  let S : ℕ → WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) := fun n ↦ A_hat_inv n ∘L prodProj Q n
  -- Pointwise convergence `S n v → lowerTriCLM (-M) v` on `WithLp 2 (H × H)`.
  have hS_lim : ∀ v : WithLp 2 (H × H),
      Tendsto (fun n ↦ S n v) atTop (𝓝 (lowerTriCLM (-M) v)) := fun v ↦ by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ H H
    have hMQ : Tendsto (fun n ↦ Q n (M (Q n v.fst))) atTop (𝓝 (M v.fst)) :=
      ContinuousLinearMap.tendsto_apply_of_eventually_norm_le
        (Eventually.of_forall hCQ) (hQ_lim (M v.fst))
        ((M.continuous.tendsto v.fst).comp (hQ_lim v.fst))
    have hsnd : Tendsto (fun n ↦ -(Q n (M (Q n v.fst))) + Q n v.snd) atTop
        (𝓝 (-(M v.fst) + v.snd)) :=
      hMQ.neg.add (hQ_lim v.snd)
    have hpair : Tendsto (fun n ↦ (Q n v.fst, -(Q n (M (Q n v.fst))) + Q n v.snd)) atTop
        (𝓝 (v.fst, -(M v.fst) + v.snd)) :=
      (hQ_lim v.fst).prodMk_nhds hsnd
    exact (e.symm.continuous.tendsto (v.fst, -(M v.fst) + v.snd)).comp hpair
  -- Compactness of `W` upgrades strong convergence of `lowerTriCLM (-M) - S n` to norm convergence.
  let D : ℕ → WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) := fun n ↦ lowerTriCLM (-M) - S n
  have hD_lim : ∀ v : WithLp 2 (H × H),
      Tendsto (fun n ↦ D n v) atTop (𝓝 (0 : WithLp 2 (H × H))) := fun v ↦ by
    simpa [D] using (tendsto_const_nhds (x := lowerTriCLM (-M) v)).sub (hS_lim v)
  obtain ⟨C_D, -, hCD⟩ := exists_opNorm_bound_of_tendsto_pointwise hD_lim
  have hDW : Tendsto (fun n ↦ D n ∘L W) atTop (𝓝 0) :=
    ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator hCD hD_lim W hW
  -- Preconditioned second-kind operators `B = id - A⁻¹ W` and `B_n = id - A_hat_inv n ∘L P_n ∘L W`.
  let B : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
    ContinuousLinearMap.id ℝ (WithLp 2 (H × H)) - lowerTriCLM (-M) ∘L W
  let B_seq : ℕ → WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
    fun n ↦ ContinuousLinearMap.id ℝ (WithLp 2 (H × H)) - S n ∘L W
  have hB_unit : IsUnit B := by
    have hfact : B = lowerTriCLM (-M) * (lowerTriCLM M - W) := by
      rw [mul_sub, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, lowerTriCLM_comp,
        neg_add_cancel, lowerTriCLM_zero]
    rw [hfact]
    exact (isUnit_lowerTriCLM (-M)).mul (ContinuousLinearMap.isUnit_iff_bijective.mpr hbij)
  have hBB_seq : Tendsto (fun n ↦ ‖B - B_seq n‖) atTop (𝓝 0) := by
    have heq : ∀ n, ‖B - B_seq n‖ = ‖D n ∘L W‖ := fun n ↦ by
      have hsub : B - B_seq n = -(D n ∘L W) := by
        ext v
        simp [B, B_seq, D]
      rw [hsub, norm_neg]
    simpa only [heq] using tendsto_zero_iff_norm_tendsto_zero.mp hDW
  obtain ⟨N, M_B, hMB_nonneg, hNB⟩ :=
    exists_isUnit_and_uniform_bound_of_tendsto_norm_sub hB_unit hBB_seq
  -- Uniform bounds on `Ln = A_hat n - prodProj Q n ∘L W = A_hat n * B_seq n` and `Ln⁻¹`.
  let C_A : ℝ := 1 + C_Q * ‖M‖
  let C_upper : ℝ := C_A + C_Q * ‖W‖
  have hCupper_pos : 0 < C_upper := by
    have : 0 ≤ C_Q := (norm_nonneg (Q 0)).trans (hCQ 0)
    positivity
  let c₁ : ℝ := 1 / C_upper
  have hc₁_pos : 0 < c₁ := div_pos zero_lt_one hCupper_pos
  let c₂ : ℝ := max c₁ (M_B * C_A)
  refine ⟨N, c₁, c₂, hc₁_pos, le_max_left _ _, fun n hn F ↦ ?_⟩
  obtain ⟨hBn_unit, hBn_bound⟩ := hNB n hn
  let Pn : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) := prodProj Q n
  let Ln : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) := A_hat n - Pn ∘L W
  have hAn_cancel :
      A_hat n ∘L A_hat_inv n = ContinuousLinearMap.id ℝ (WithLp 2 (H × H)) := by
    change lowerTriCLM (Q n ∘L M) ∘L lowerTriCLM (-(Q n ∘L M)) =
      ContinuousLinearMap.id ℝ (WithLp 2 (H × H))
    rw [lowerTriCLM_comp, add_neg_cancel, lowerTriCLM_zero]
  have hLn_fact : Ln = A_hat n * B_seq n := by
    dsimp only [Ln, B_seq, S]
    rw [mul_sub, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc, hAn_cancel, ContinuousLinearMap.id_comp]
  have hLn_unit : IsUnit Ln := by
    rw [hLn_fact]
    exact (isUnit_lowerTriCLM (Q n ∘L M)).mul hBn_unit
  have hAn_inv_le : ‖A_hat_inv n‖ ≤ C_A := by
    calc
      ‖A_hat_inv n‖ ≤ 1 + ‖-(Q n ∘L M)‖ := norm_lowerTriCLM_le _
      _ = 1 + ‖Q n ∘L M‖ := by rw [norm_neg]
      _ ≤ 1 + ‖Q n‖ * ‖M‖ := by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 + C_Q * ‖M‖ := by gcongr; exact hCQ n
  have hLn_norm_le : ‖Ln‖ ≤ C_upper := by
    have hAn_le : ‖A_hat n‖ ≤ C_A := by
      calc
        ‖A_hat n‖ ≤ 1 + ‖Q n ∘L M‖ := norm_lowerTriCLM_le _
        _ ≤ 1 + ‖Q n‖ * ‖M‖ := by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 + C_Q * ‖M‖ := by gcongr; exact hCQ n
    have hPW_le : ‖Pn ∘L W‖ ≤ C_Q * ‖W‖ := by
      calc
        ‖Pn ∘L W‖ ≤ ‖Pn‖ * ‖W‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖Q n‖ * ‖W‖ := by gcongr; exact norm_prodProj_le Q n
        _ ≤ C_Q * ‖W‖ := by gcongr; exact hCQ n
    calc
      ‖Ln‖ ≤ ‖A_hat n‖ + ‖Pn ∘L W‖ := norm_sub_le _ _
      _ ≤ C_A + C_Q * ‖W‖ := add_le_add hAn_le hPW_le
  have hLn_inv_eq : Ring.inverse Ln = Ring.inverse (B_seq n) ∘L A_hat_inv n := by
    have hcancel : Ln ∘L (Ring.inverse (B_seq n) ∘L A_hat_inv n) =
        ContinuousLinearMap.id ℝ (WithLp 2 (H × H)) := by
      ext v
      have hA_cancel : A_hat n (B_seq n (Ring.inverse (B_seq n) (A_hat_inv n v))) = v := by
        rw [ContinuousLinearMap.apply_ringInverse_apply hBn_unit]
        exact DFunLike.congr_fun hAn_cancel v
      simpa [hLn_fact, ContinuousLinearMap.mul_def] using hA_cancel
    ext v
    calc
      Ring.inverse Ln v =
          Ring.inverse Ln ((Ln ∘L (Ring.inverse (B_seq n) ∘L A_hat_inv n)) v) := by
        rw [hcancel, ContinuousLinearMap.id_apply]
      _ = (Ring.inverse (B_seq n) ∘L A_hat_inv n) v :=
        ContinuousLinearMap.ringInverse_apply_apply hLn_unit _
  have hLn_inv_le : ‖Ring.inverse Ln‖ ≤ M_B * C_A := by
    rw [hLn_inv_eq]
    calc
      ‖Ring.inverse (B_seq n) ∘L A_hat_inv n‖ ≤
          ‖Ring.inverse (B_seq n)‖ * ‖A_hat_inv n‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M_B * C_A := mul_le_mul hBn_bound hAn_inv_le (norm_nonneg _) hMB_nonneg
  -- On `range Pn`, `Pn ∘ (lowerTriCLM M - W)` agrees identically with `Ln`.
  have hPn_idem : Pn ∘L Pn = Pn := prodProj_comp_self hQ_idem n
  have hproj_on_range :
      ∀ v ∈ LinearMap.range (Pn : WithLp 2 (H × H) →ₗ[ℝ] WithLp 2 (H × H)),
        Pn ((lowerTriCLM M - W) v) = Ln v :=
    fun v hv ↦ by
      have hPv : Pn v = v := proj_apply_eq_self_of_mem_range hPn_idem hv
      have hfst : Q n v.fst = v.fst := congrArg WithLp.fst hPv
      have hsnd : Q n v.snd = v.snd := congrArg WithLp.snd hPv
      refine withLp_ext ?_ ?_
      · simp [Ln, A_hat, Pn, hfst]
      · simp [Ln, A_hat, Pn, map_sub, map_add, hsnd]
  -- Existence and uniqueness of `u` and `u_n`, plus the error formula `Ln (u - u_n) = u - Pn u`.
  refine ⟨hbij.existsUnique F, ?_, fun u u_n hu hu_n_mem hu_n_eq ↦ ?_⟩
  · let cand : WithLp 2 (H × H) := Ring.inverse Ln (Pn F)
    have hLn_cand : Ln cand = Pn F := ContinuousLinearMap.apply_ringInverse_apply hLn_unit (Pn F)
    have hcand_mem :
        cand ∈ LinearMap.range (Pn : WithLp 2 (H × H) →ₗ[ℝ] WithLp 2 (H × H)) := by
      rw [mem_range_prodProj_iff]
      have hfst_eq : cand.fst - Q n (W cand).fst = Q n F.fst :=
        congrArg WithLp.fst hLn_cand
      have hsnd_eq : Q n (M cand.fst) + cand.snd - Q n (W cand).snd = Q n F.snd :=
        congrArg WithLp.snd hLn_cand
      refine ⟨⟨F.fst + (W cand).fst, ?_⟩, ⟨F.snd + (W cand).snd - M cand.fst, ?_⟩⟩
      · change Q n (F.fst + (W cand).fst) = cand.fst
        rw [map_add, ← hfst_eq, sub_add_cancel]
      · change Q n (F.snd + (W cand).snd - M cand.fst) = cand.snd
        rw [map_sub, map_add, ← hsnd_eq]
        abel
    refine ⟨cand, ⟨hcand_mem, (hproj_on_range cand hcand_mem).trans hLn_cand⟩, ?_⟩
    rintro v ⟨hv_mem, hv_eq⟩
    have hLv : Ln v = Pn F := (hproj_on_range v hv_mem).symm.trans hv_eq
    calc
      v = Ring.inverse Ln (Ln v) := (ContinuousLinearMap.ringInverse_apply_apply hLn_unit v).symm
      _ = cand := by rw [hLv]
  · have hLn_un : Ln u_n = Pn F := (hproj_on_range u_n hu_n_mem).symm.trans hu_n_eq
    have hLn_u : Ln u = (u - Pn u) + Pn F := by
      have hu_fst : u.fst - (W u).fst = F.fst := congrArg WithLp.fst hu
      have hu_snd : M u.fst + u.snd - (W u).snd = F.snd := congrArg WithLp.snd hu
      refine withLp_ext ?_ ?_
      · have h1 := congrArg (Q n) hu_fst
        rw [map_sub] at h1
        simp only [Ln, A_hat, Pn, sub_apply, ContinuousLinearMap.comp_apply, WithLp.sub_fst,
          WithLp.add_fst, lowerTriCLM_fst, prodProj_fst, ← h1]
        abel
      · have h2 := congrArg (Q n) hu_snd
        rw [map_sub, map_add] at h2
        simp only [Ln, A_hat, Pn, sub_apply, ContinuousLinearMap.comp_apply, WithLp.sub_snd,
          WithLp.add_snd, lowerTriCLM_snd, prodProj_snd, ← h2]
        abel
    have hLn_err : Ln (u - u_n) = u - Pn u := by
      rw [map_sub, hLn_u, hLn_un, add_sub_cancel_right]
    have herr : u - u_n = Ring.inverse Ln (u - Pn u) := by
      calc
        u - u_n = Ring.inverse Ln (Ln (u - u_n)) :=
          (ContinuousLinearMap.ringInverse_apply_apply hLn_unit (u - u_n)).symm
        _ = Ring.inverse Ln (u - Pn u) := by rw [hLn_err]
    refine ⟨?_, ?_⟩
    · rw [show c₁ * ‖u - Pn u‖ = ‖u - Pn u‖ / C_upper by simp [c₁, div_eq_inv_mul],
        div_le_iff₀ hCupper_pos]
      calc
        ‖u - Pn u‖ = ‖Ln (u - u_n)‖ := by rw [← hLn_err]
        _ ≤ ‖Ln‖ * ‖u - u_n‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C_upper * ‖u - u_n‖ := mul_le_mul_of_nonneg_right hLn_norm_le (norm_nonneg _)
        _ = ‖u - u_n‖ * C_upper := mul_comm _ _
    · calc
        ‖u - u_n‖ = ‖Ring.inverse Ln (u - Pn u)‖ := by rw [herr]
        _ ≤ ‖Ring.inverse Ln‖ * ‖u - Pn u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M_B * C_A) * ‖u - Pn u‖ :=
          mul_le_mul_of_nonneg_right hLn_inv_le (norm_nonneg _)
        _ ≤ c₂ * ‖u - Pn u‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Norm convergence $u_n \to u$ of coupled block lower-triangular Galerkin approximations on
`WithLp 2 (H × H)`. -/
theorem tendsto_blockLowerTriangular_galerkin [CompleteSpace H]
    (Q : ℕ → H →L[ℝ] H) (hQ_idem : ∀ n, Q n ∘L Q n = Q n)
    (hQ_lim : ∀ x : H, Tendsto (fun n ↦ Q n x) atTop (𝓝 x))
    (M : H →L[ℝ] H) (W : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H))
    (hW : IsCompactOperator W)
    (hbij : Function.Bijective (lowerTriCLM M - W))
    {F u : WithLp 2 (H × H)} (hu : (lowerTriCLM M - W) u = F)
    {u_seq : ℕ → WithLp 2 (H × H)}
    (hu_seq : ∀ᶠ n in atTop,
      u_seq n ∈ LinearMap.range (prodProj Q n : WithLp 2 (H × H) →ₗ[ℝ] WithLp 2 (H × H)) ∧
      prodProj Q n ((lowerTriCLM M - W) (u_seq n)) = prodProj Q n F) :
    Tendsto u_seq atTop (𝓝 u) ∧ Tendsto (fun n ↦ ‖u - u_seq n‖) atTop (𝓝 0) := by
  obtain ⟨N, c₁, c₂, _, _, hQuasi⟩ :=
    blockLowerTriangular_galerkin_quasiOptimality Q hQ_idem hQ_lim M W hW hbij
  have hnorm : Tendsto (fun n ↦ ‖u - u_seq n‖) atTop (𝓝 0) := by
    have hproj_zero : Tendsto (fun n ↦ c₂ * ‖u - prodProj Q n u‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ ‖u - prodProj Q n u‖) atTop (𝓝 0) := by
        simpa only [norm_sub_rev] using
          tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_prodProj hQ_lim u)
      simpa only [mul_zero] using h0.const_mul c₂
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hproj_zero
    filter_upwards [eventually_ge_atTop N, hu_seq] with n hn ⟨hmem, heq⟩
    exact ((hQuasi n hn F).2.2 u (u_seq n) hu hmem heq).2
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_, hnorm⟩
  simpa only [norm_sub_rev] using hnorm

end BlockLowerTriangular

end Papers.arxiv_1212_3802

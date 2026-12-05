module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorin Popescu, "Upper bounds of depth of
   monomial ideals", arXiv:1206.3977, https://arxiv.org/abs/1206.3977v1. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.RingTheory.StanleyDepth.SquarefreePoset

import PaperLib.RingTheory.KoszulComplex.Depth

/-!
# Divisibility Poset, Stanley Depth Bounds, and Degree-Slice Sharpness

Formalization of the squarefree monomial divisibility poset $P_{I \setminus J}$, divisibility
interval partitions, poset Stanley depth $\mathrm{sdepth}_S(I / J)$, its equivalence with the
multigraded module-theoretic `MvPolynomial.stanleyDepth`, the degree-slice vanishing upper
bounds on Stanley depth and graded depth (under Stanley's conjecture), and the `Fin 6` sharpness
example when the initial degree count $\rho_d(I)$ vanishes, for Dorin Popescu, *Upper bounds of
depth of monomial ideals*, `arXiv:1206.3977v1` (`https://arxiv.org/abs/1206.3977v1`).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_1206_3977`.

- **Divisibility poset and Herzog–Vladoiu–Zheng identification**:
  - `squarefreeMonomial_injective`, `squarefreeMonomial_inj`, `squarefreeMonomial_dvd_iff`,
    `totalDegree_squarefreeMonomial`: injectivity, divisibility-to-inclusion equivalence, and
    total degree of squarefree monomials.
  - `squarefreeMonomialPoset`, `IsDivisibilityIntervalPartition`,
    `divisibilityPartitionDepth`, `posetStanleyDepth`: polynomial divisibility poset
    $P_{I \setminus J}$, disjoint interval partitions, partition depth, and poset Stanley depth.
  - `isDivisibilityIntervalPartition_squarefreeMonomial_iff`,
    `posetStanleyDepth_eq_sSup_intervalPartition`, `posetStanleyDepth_eq_stanleyDepth`: bijection
    with interval partitions on `squarefreeDiffSet` and agreement with
    `stanleyDepth (idealFactorMultigradedPiece K I J)`.
- **Repaired Stanley-depth and conditional graded-depth upper bounds**:
  - `stanleyDepth_idealFactor_le_add_one_of_exists_pos`,
    `posetStanleyDepth_le_add_one_of_exists_pos`,
    `mvPolyGradedDepth_idealFactor_le_add_one_of_exists_pos`: upper bound `≤ d + 1` whenever
    $\rho_{d+2}(I \setminus J) = 0$ and $\rho_k(I \setminus J) > 0$ for some $k \le d + 1$.
  - `stanleyDepth_idealFactor_le_add_one_of_eq_zero`,
    `posetStanleyDepth_le_add_one_of_eq_zero`,
    `mvPolyGradedDepth_idealFactor_le_add_one_of_satisfiesStanleyConjecture`: specialization when
    $J$ is generated in degrees $\ge d + 1$ and $\rho_d(I) > 0$.
- **Sharpness when $\rho_d(I) = 0$ (`Fin 6` over `ℚ`, $d = 1$)**:
  - `remarkCounterexampleI`, `remarkCounterexampleJ`, `remarkCounterexampleLinearEquiv`,
    `remarkCounterexampleLinearEquiv_mk`: ideals $I = (x_0 x_1 x_2 x_3, x_4 x_5)$ and
    $J = (x_4 x_5)$ in $\mathbb{Q}[x_0, \dots, x_5]$ with $S$-linear isomorphism
    $S / J \simeq_S I / (I \cap J)$.
  - `mvPolyGradedDepth_remarkCounterexample`, `add_two_le_mvPolyGradedDepth_remarkCounterexample`,
    `stanleyDepth_remarkCounterexample`, `posetStanleyDepth_remarkCounterexample`,
    `satisfiesStanleyConjecture_remarkCounterexample`, `remark_unrepaired_sdepth_counterexample`:
    full evaluation showing all standing assumptions hold with $\rho_3(I \setminus J) = 0$ and
    Stanley's conjecture satisfied, while
    $\mathrm{sdepth}_S(I / J) = \mathrm{depth}_S(I / J) = 5 > 2 = d + 1$ because $\rho_1(I) = 0$.

## Source correspondence

- `main.tex` (`arXiv:1206.3977v1`), `\label{r}` (lines 287–293) and
  standing setup / `\label{c}` context (lines 220, 283–285), in
  `namespace Papers.arxiv_1206_3977`:
  `squarefreeMonomialPoset`, `IsDivisibilityIntervalPartition`, `divisibilityPartitionDepth`,
  `posetStanleyDepth`, `posetStanleyDepth_eq_stanleyDepth`,
  `stanleyDepth_idealFactor_le_add_one_of_eq_zero`,
  `mvPolyGradedDepth_idealFactor_le_add_one_of_satisfiesStanleyConjecture`,
  `remark_unrepaired_sdepth_counterexample`.

## Formalization Notes

In `arXiv:1206.3977v1`, the discussion in `\label{r}` (lines 289–291) states under the standing
assumptions ($J \subsetneq I$ squarefree monomial ideals with $I$ generated in degrees $\ge d$ and
$J$ generated in degrees $\ge d + 1$) that $\rho_{d+2}(I \setminus J) = 0$ implies
$\mathrm{sdepth}_S(I / J) \le d + 1$ (and hence $\mathrm{depth}_S(I / J) \le d + 1$ if Stanley's
conjecture holds). Because generation in degrees $\ge d$ permits $\rho_d(I) = 0$ when all minimal
generators of $I$ have degree strictly greater than $d$, this inequality requires the nonvanishing
condition $\rho_d(I) > 0$ (or more generally $\exists k \le d + 1, \rho_k(I \setminus J) > 0$);
`Papers.arxiv_1206_3977.remark_unrepaired_sdepth_counterexample` exhibits a
standing-assumption-compliant pair on `Fin 6` at $d = 1$ with $\rho_3(I \setminus J) = 0$ and
$\mathrm{sdepth}_S(I / J) = \mathrm{depth}_S(I / J) = 5$.
-/

public section

namespace Papers.arxiv_1206_3977

universe u

open CategoryTheory MvPolynomial
open scoped Pointwise

/-! ### 1. Squarefree Monomial Divisibility Poset and Poset Stanley Depth -/

section SquarefreeMonomialLemmas

variable {K : Type*} [CommSemiring K] [Nontrivial K] {σ : Type*}

/-- Over a nontrivial commutative semiring, `squarefreeMonomial K` is injective on `Finset σ`. -/
theorem squarefreeMonomial_injective :
    Function.Injective (squarefreeMonomial K : Finset σ → MvPolynomial σ K) := by
  intro A B hAB
  have hsupp := congrArg MvPolynomial.support hAB
  rw [support_squarefreeMonomial, support_squarefreeMonomial, Finset.singleton_inj] at hsupp
  have hsupp' := congrArg Finsupp.support hsupp
  rwa [support_finset_sum_single_one, support_finset_sum_single_one] at hsupp'

/-- Over a nontrivial commutative semiring, equality of squarefree monomials reduces to equality
of their variable subsets. -/
theorem squarefreeMonomial_inj {A B : Finset σ} :
    squarefreeMonomial K A = squarefreeMonomial K B ↔ A = B :=
  squarefreeMonomial_injective.eq_iff

/-- Over a nontrivial commutative semiring, polynomial divisibility between squarefree monomials
is equivalent to inclusion of their variable subsets. -/
theorem squarefreeMonomial_dvd_iff {A B : Finset σ} :
    squarefreeMonomial K A ∣ squarefreeMonomial K B ↔ A ⊆ B := by
  refine ⟨fun hdvd ↦ ?_, squarefreeMonomial_dvd_of_subset K⟩
  have hmem : squarefreeMonomial K B ∈
      Ideal.span ((fun m : σ →₀ ℕ ↦ monomial m (1 : K)) ''
        {A.sum fun i ↦ Finsupp.single i 1}) := by
    rw [Set.image_singleton, ← squarefreeMonomial_eq_monomial, Ideal.mem_span_singleton]
    exact hdvd
  rw [mem_ideal_span_monomial_image] at hmem
  have hB : (B.sum fun i ↦ Finsupp.single i (1 : ℕ)) ∈ (squarefreeMonomial K B).support := by
    rw [support_squarefreeMonomial]
    exact Finset.mem_singleton_self _
  obtain ⟨_, rfl, hle⟩ := hmem _ hB
  rw [finset_sum_single_one_le_iff, support_finset_sum_single_one, Finset.coe_subset] at hle
  exact hle

/-- Over a nontrivial commutative semiring, the total degree of `squarefreeMonomial K A` equals
`A.card`. -/
theorem totalDegree_squarefreeMonomial (A : Finset σ) :
    (squarefreeMonomial K A).totalDegree = A.card := by
  rw [squarefreeMonomial_eq_monomial, totalDegree_monomial _ one_ne_zero]
  change (A.sum fun i ↦ Finsupp.single i (1 : ℕ)).degree = A.card
  rw [map_sum Finsupp.degree, Finset.sum_congr rfl fun i _ ↦ Finsupp.degree_single i 1,
    Finset.card_eq_sum_ones]

end SquarefreeMonomialLemmas

section DivisibilityPosetDefs

/-- The polynomial divisibility poset carrier $P_{I \setminus J}$ consisting of all squarefree
monomials in `MvPolynomial (Fin n) K` that belong to `I` and do not belong to `J`. -/
def squarefreeMonomialPoset (K : Type u) [CommSemiring K] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) K)) : Set (MvPolynomial (Fin n) K) :=
  {w | (∃ A : Finset (Fin n), w = squarefreeMonomial K A) ∧ w ∈ I ∧ w ∉ J}

/-- Definitional unfolding of `squarefreeMonomialPoset`. -/
lemma squarefreeMonomialPoset_def (K : Type u) [CommSemiring K] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) K)) :
    squarefreeMonomialPoset K I J =
      {w | (∃ A : Finset (Fin n), w = squarefreeMonomial K A) ∧ w ∈ I ∧ w ∉ J} := (rfl)

@[simp, grind =]
theorem mem_squarefreeMonomialPoset_iff {K : Type u} [CommSemiring K] {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)} {w : MvPolynomial (Fin n) K} :
    w ∈ squarefreeMonomialPoset K I J ↔
      (∃ A : Finset (Fin n), w = squarefreeMonomial K A) ∧ w ∈ I ∧ w ∉ J := Iff.rfl

/-- Membership of `squarefreeMonomial K A` in `squarefreeMonomialPoset K I J` reduces to
`A ∈ squarefreeDiffSet K I J`. -/
@[grind =]
theorem squarefreeMonomial_mem_squarefreeMonomialPoset_iff {K : Type u} [CommSemiring K] {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)} {A : Finset (Fin n)} :
    squarefreeMonomial K A ∈ squarefreeMonomialPoset K I J ↔ A ∈ squarefreeDiffSet K I J := by
  rw [mem_squarefreeMonomialPoset_iff, mem_squarefreeDiffSet_iff, and_iff_right ⟨A, rfl⟩]

/-- Predicate that `(u, v)` is a finite partition of `squarefreeMonomialPoset K I J` into pairwise
disjoint divisibility intervals $[u_i, v_i] = \{w \in P_{I \setminus J} \mid u_i \mid w \wedge
w \mid v_i\}$ with endpoints $u_i, v_i \in P_{I \setminus J}$ satisfying $u_i \mid v_i$. -/
def IsDivisibilityIntervalPartition {K : Type u} [CommSemiring K] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) K)) {r : ℕ}
    (u v : Fin r → MvPolynomial (Fin n) K) : Prop :=
  (∀ i, u i ∈ squarefreeMonomialPoset K I J ∧
      v i ∈ squarefreeMonomialPoset K I J ∧ u i ∣ v i) ∧
    (∀ w ∈ squarefreeMonomialPoset K I J, ∃! i, u i ∣ w ∧ w ∣ v i)

/-- Definitional unfolding of `IsDivisibilityIntervalPartition`. -/
lemma isDivisibilityIntervalPartition_def {K : Type u} [CommSemiring K] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) K)) {r : ℕ}
    (u v : Fin r → MvPolynomial (Fin n) K) :
    IsDivisibilityIntervalPartition I J u v =
      ((∀ i, u i ∈ squarefreeMonomialPoset K I J ∧
          v i ∈ squarefreeMonomialPoset K I J ∧ u i ∣ v i) ∧
        (∀ w ∈ squarefreeMonomialPoset K I J, ∃! i, u i ∣ w ∧ w ∣ v i)) := (rfl)

@[simp, grind =]
theorem isDivisibilityIntervalPartition_iff {K : Type u} [CommSemiring K] {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)} {r : ℕ}
    {u v : Fin r → MvPolynomial (Fin n) K} :
    IsDivisibilityIntervalPartition I J u v ↔
      (∀ i, u i ∈ squarefreeMonomialPoset K I J ∧
          v i ∈ squarefreeMonomialPoset K I J ∧ u i ∣ v i) ∧
        (∀ w ∈ squarefreeMonomialPoset K I J, ∃! i, u i ∣ w ∧ w ∣ v i) := Iff.rfl

/-- Order-convexity of divisibility intervals in `squarefreeMonomialPoset K I J`: any squarefree
monomial `w` satisfying `u i ∣ w` and `w ∣ v i` automatically belongs to
`squarefreeMonomialPoset K I J`. -/
theorem IsDivisibilityIntervalPartition.mem_poset_of_dvd {K : Type u} [CommSemiring K] {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)} {r : ℕ}
    {u v : Fin r → MvPolynomial (Fin n) K}
    (hP : IsDivisibilityIntervalPartition I J u v) (i : Fin r) {w : MvPolynomial (Fin n) K}
    (hw : ∃ A : Finset (Fin n), w = squarefreeMonomial K A)
    (huw : u i ∣ w) (hwv : w ∣ v i) :
    w ∈ squarefreeMonomialPoset K I J := by
  obtain ⟨hu, hv, _⟩ := hP.1 i
  obtain ⟨q₁, rfl⟩ := huw
  refine ⟨hw, I.mul_mem_right q₁ hu.2.1, fun hwJ ↦ hv.2.2 ?_⟩
  obtain ⟨q₂, hq₂⟩ := hwv
  exact hq₂ ▸ J.mul_mem_right q₂ hwJ

/-- Depth $\mathrm{sdepth}(\mathcal{P}) = \min_{i < r} \deg(v_i) \in \mathbb{N}^\infty$ of
a divisibility interval partition with upper endpoints `v` (`⊤` when `r = 0`). -/
noncomputable def divisibilityPartitionDepth {K : Type u} [CommSemiring K] {n r : ℕ}
    (v : Fin r → MvPolynomial (Fin n) K) : ℕ∞ :=
  ⨅ i : Fin r, ((v i).totalDegree : ℕ∞)

/-- Definitional unfolding of `divisibilityPartitionDepth`. -/
lemma divisibilityPartitionDepth_def {K : Type u} [CommSemiring K] {n r : ℕ}
    (v : Fin r → MvPolynomial (Fin n) K) :
    divisibilityPartitionDepth v = ⨅ i : Fin r, ((v i).totalDegree : ℕ∞) := (rfl)

@[simp, grind =]
theorem divisibilityPartitionDepth_zero {K : Type u} [CommSemiring K] {n : ℕ}
    (v : Fin 0 → MvPolynomial (Fin n) K) :
    divisibilityPartitionDepth v = ⊤ := by
  simp [divisibilityPartitionDepth_def]

@[simp, grind =]
theorem divisibilityPartitionDepth_singleton {K : Type u} [CommSemiring K] {n : ℕ}
    (v : Fin 1 → MvPolynomial (Fin n) K) :
    divisibilityPartitionDepth v = ((v 0).totalDegree : ℕ∞) := by
  rw [divisibilityPartitionDepth_def, ciInf_unique]
  rfl

/-- Lower-bound characterization of `divisibilityPartitionDepth v` across all intervals. -/
theorem le_divisibilityPartitionDepth_iff {K : Type u} [CommSemiring K] {n r : ℕ}
    {v : Fin r → MvPolynomial (Fin n) K} {d : ℕ∞} :
    d ≤ divisibilityPartitionDepth v ↔ ∀ i : Fin r, d ≤ ((v i).totalDegree : ℕ∞) :=
  le_iInf_iff

/-- Poset Stanley depth $\mathrm{sdepth}_S(I / J)$ equals
$\sup_{\mathcal{P}} \mathrm{sdepth}(\mathcal{P}) \in \mathbb{N}^\infty$, defined as the supremum
of `divisibilityPartitionDepth v` over all finite divisibility interval partitions of
`squarefreeMonomialPoset K I J`. -/
noncomputable def posetStanleyDepth (K : Type u) [CommSemiring K] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) K)) : ℕ∞ :=
  sSup {d : ℕ∞ | ∃ (r : ℕ) (u v : Fin r → MvPolynomial (Fin n) K),
    IsDivisibilityIntervalPartition I J u v ∧ d = divisibilityPartitionDepth v}

/-- Definitional unfolding of `posetStanleyDepth`. -/
lemma posetStanleyDepth_def (K : Type u) [CommSemiring K] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) K)) :
    posetStanleyDepth K I J =
      sSup {d : ℕ∞ | ∃ (r : ℕ) (u v : Fin r → MvPolynomial (Fin n) K),
        IsDivisibilityIntervalPartition I J u v ∧ d = divisibilityPartitionDepth v} := (rfl)

/-- Every divisibility interval partition bounds `posetStanleyDepth K I J` from below. -/
theorem IsDivisibilityIntervalPartition.le_posetStanleyDepth {K : Type u} [CommSemiring K] {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)} {r : ℕ}
    {u v : Fin r → MvPolynomial (Fin n) K}
    (hP : IsDivisibilityIntervalPartition I J u v) :
    divisibilityPartitionDepth v ≤ posetStanleyDepth K I J :=
  le_sSup ⟨r, u, v, hP, rfl⟩

end DivisibilityPosetDefs

section DivisibilityPosetEquivalence

/-- Over a nontrivial commutative semiring, `(fun i ↦ squarefreeMonomial K (U i),
fun i ↦ squarefreeMonomial K (V i))` is a divisibility interval partition of
`squarefreeMonomialPoset K I J` if and only if `(U, V)` is an interval partition of
`squarefreeDiffSet K I J`. -/
theorem isDivisibilityIntervalPartition_squarefreeMonomial_iff
    {K : Type u} [CommSemiring K] [Nontrivial K] {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)} {r : ℕ}
    {U V : Fin r → Finset (Fin n)} :
    IsDivisibilityIntervalPartition I J
        (fun i ↦ squarefreeMonomial K (U i)) (fun i ↦ squarefreeMonomial K (V i)) ↔
      IsIntervalPartition (squarefreeDiffSet K I J) U V := by
  rw [isDivisibilityIntervalPartition_iff, isIntervalPartition_iff]
  refine ⟨fun ⟨hend, hcov⟩ ↦ ⟨fun i ↦ ⟨squarefreeMonomial_dvd_iff.mp (hend i).2.2,
      fun W hUW hWV ↦ ?_⟩, fun W hW ↦ ?_⟩,
    fun ⟨hpair, hcov⟩ ↦ ⟨fun i ↦ ?_, fun w hw ↦ ?_⟩⟩
  · have hmem : squarefreeMonomial K W ∈ squarefreeMonomialPoset K I J :=
      IsDivisibilityIntervalPartition.mem_poset_of_dvd ⟨hend, hcov⟩ i ⟨W, rfl⟩
        (squarefreeMonomial_dvd_iff.mpr hUW) (squarefreeMonomial_dvd_iff.mpr hWV)
    exact squarefreeMonomial_mem_squarefreeMonomialPoset_iff.mp hmem
  · have hw : squarefreeMonomial K W ∈ squarefreeMonomialPoset K I J :=
      squarefreeMonomial_mem_squarefreeMonomialPoset_iff.mpr hW
    obtain ⟨i, ⟨huw, hwv⟩, huniq⟩ := hcov _ hw
    exact ⟨i, ⟨squarefreeMonomial_dvd_iff.mp huw, squarefreeMonomial_dvd_iff.mp hwv⟩,
      fun j ⟨hUj, hVj⟩ ↦ huniq j
        ⟨squarefreeMonomial_dvd_iff.mpr hUj, squarefreeMonomial_dvd_iff.mpr hVj⟩⟩
  · obtain ⟨hsub, hconv⟩ := hpair i
    exact ⟨squarefreeMonomial_mem_squarefreeMonomialPoset_iff.mpr
        (hconv (U i) Finset.Subset.rfl hsub),
      squarefreeMonomial_mem_squarefreeMonomialPoset_iff.mpr
        (hconv (V i) hsub Finset.Subset.rfl),
      squarefreeMonomial_dvd_iff.mpr hsub⟩
  · obtain ⟨⟨W, rfl⟩, hwI, hwJ⟩ := mem_squarefreeMonomialPoset_iff.mp hw
    obtain ⟨i, ⟨hUW, hWV⟩, huniq⟩ := hcov W (mem_squarefreeDiffSet_iff.mpr ⟨hwI, hwJ⟩)
    exact ⟨i, ⟨squarefreeMonomial_dvd_iff.mpr hUW, squarefreeMonomial_dvd_iff.mpr hWV⟩,
      fun j ⟨huj, hvj⟩ ↦ huniq j
        ⟨squarefreeMonomial_dvd_iff.mp huj, squarefreeMonomial_dvd_iff.mp hvj⟩⟩

@[simp]
theorem divisibilityPartitionDepth_squarefreeMonomial
    {K : Type u} [CommSemiring K] [Nontrivial K] {n r : ℕ}
    (V : Fin r → Finset (Fin n)) :
    divisibilityPartitionDepth (fun i ↦ squarefreeMonomial K (V i)) = decompStanleyDepth V := by
  simp [divisibilityPartitionDepth_def, decompStanleyDepth_def, totalDegree_squarefreeMonomial]

/-- Over a nontrivial commutative semiring, `posetStanleyDepth K I J` coincides with the supremum
of `decompStanleyDepth V` over all interval partitions `(U, V)` of
`squarefreeDiffSet K I J`. -/
theorem posetStanleyDepth_eq_sSup_intervalPartition
    {K : Type u} [CommSemiring K] [Nontrivial K] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) K)) :
    posetStanleyDepth K I J =
      sSup {d : ℕ∞ | ∃ (r : ℕ) (U V : Fin r → Finset (Fin n)),
        IsIntervalPartition (squarefreeDiffSet K I J) U V ∧
        d = decompStanleyDepth V} := by
  rw [posetStanleyDepth_def]
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨r, u, v, hD, rfl⟩
    let U : Fin r → Finset (Fin n) := fun i ↦ (hD.1 i).1.1.choose
    let V : Fin r → Finset (Fin n) := fun i ↦ (hD.1 i).2.1.1.choose
    have hu : u = fun i ↦ squarefreeMonomial K (U i) :=
      funext fun i ↦ (hD.1 i).1.1.choose_spec
    have hv : v = fun i ↦ squarefreeMonomial K (V i) :=
      funext fun i ↦ (hD.1 i).2.1.1.choose_spec
    rw [hu, hv, isDivisibilityIntervalPartition_squarefreeMonomial_iff] at hD
    rw [hv, divisibilityPartitionDepth_squarefreeMonomial]
    exact le_sSup ⟨r, U, V, hD, rfl⟩
  · rintro _ ⟨r, U, V, hB, rfl⟩
    rw [← divisibilityPartitionDepth_squarefreeMonomial (K := K) V]
    exact le_sSup ⟨r, fun i ↦ squarefreeMonomial K (U i), fun i ↦ squarefreeMonomial K (V i),
      isDivisibilityIntervalPartition_squarefreeMonomial_iff.mpr hB, rfl⟩

/-- **Herzog–Vladoiu–Zheng equivalence for `posetStanleyDepth`**: over a field `K`, for squarefree
monomial ideals `I` and `J` of `MvPolynomial (Fin n) K`, the divisibility-poset Stanley depth
`posetStanleyDepth K I J` equals the multigraded module-theoretic Stanley depth
`stanleyDepth (idealFactorMultigradedPiece K I J)`. -/
theorem posetStanleyDepth_eq_stanleyDepth {K : Type u} [Field K] {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) :
    posetStanleyDepth K I J = stanleyDepth (idealFactorMultigradedPiece K I J) := by
  rw [posetStanleyDepth_eq_sSup_intervalPartition,
    stanleyDepth_idealFactor_eq_sSup_intervalPartition hI hJ]

end DivisibilityPosetEquivalence

/-! ### 2. Repaired Stanley-Depth and Conditional Graded-Depth Bounds -/

section RepairedBounds

variable {K : Type u} [Field K] {n d : ℕ} {I J : Ideal (MvPolynomial (Fin n) K)}

/-- If `I` and `J` are squarefree monomial ideals of `MvPolynomial (Fin n) K` over a field `K`
such that `squarefreeDiffCount K I J k > 0` for some `k ≤ d + 1` and
`squarefreeDiffCount K I J (d + 2) = 0`, then
`stanleyDepth (idealFactorMultigradedPiece K I J) ≤ d + 1`. -/
theorem stanleyDepth_idealFactor_le_add_one_of_exists_pos
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hex : ∃ k ≤ d + 1, 0 < squarefreeDiffCount K I J k)
    (hzero : squarefreeDiffCount K I J (d + 2) = 0) :
    stanleyDepth (idealFactorMultigradedPiece K I J) ≤ (d + 1 : ℕ∞) := by
  obtain ⟨k, hkd, hkpos⟩ := hex
  simpa only [Nat.cast_add, Nat.cast_one] using
    stanleyDepth_idealFactor_le_of_count_eq_zero hI hJ hkd hkpos hzero

/-- Poset Stanley depth version of `stanleyDepth_idealFactor_le_add_one_of_exists_pos`: if
`squarefreeDiffCount K I J k > 0` for some `k ≤ d + 1` and
`squarefreeDiffCount K I J (d + 2) = 0`, then `posetStanleyDepth K I J ≤ d + 1`. -/
theorem posetStanleyDepth_le_add_one_of_exists_pos
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hex : ∃ k ≤ d + 1, 0 < squarefreeDiffCount K I J k)
    (hzero : squarefreeDiffCount K I J (d + 2) = 0) :
    posetStanleyDepth K I J ≤ (d + 1 : ℕ∞) := by
  rw [posetStanleyDepth_eq_stanleyDepth hI hJ]
  exact stanleyDepth_idealFactor_le_add_one_of_exists_pos hI hJ hex hzero

/-- Conditional graded-depth bound when `squarefreeDiffCount K I J k > 0` for some `k ≤ d + 1`,
`squarefreeDiffCount K I J (d + 2) = 0`, and Stanley's conjecture holds for `I / (I ∩ J)`. -/
theorem mvPolyGradedDepth_idealFactor_le_add_one_of_exists_pos
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hex : ∃ k ≤ d + 1, 0 < squarefreeDiffCount K I J k)
    (hzero : squarefreeDiffCount K I J (d + 2) = 0)
    (hStanley : SatisfiesStanleyConjecture (idealFactorMultigradedPiece K I J)) :
    mvPolyGradedDepth K (Fin n) (idealFactor I J) ≤ (d + 1 : ℕ∞) :=
  (satisfiesStanleyConjecture_iff.mp hStanley).trans
    (stanleyDepth_idealFactor_le_add_one_of_exists_pos hI hJ hex hzero)

/-- Repaired Stanley-depth upper bound: for squarefree monomial ideals `I, J` with `J` generated
in degrees `≥ d + 1`, `0 < squarefreeIdealCount K I d`, and
`squarefreeDiffCount K I J (d + 2) = 0`, one has
`stanleyDepth (idealFactorMultigradedPiece K I J) ≤ d + 1`. -/
theorem stanleyDepth_idealFactor_le_add_one_of_eq_zero
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hJ_deg : IsGeneratedInDegreeGe J (d + 1))
    (hρd : 0 < squarefreeIdealCount K I d)
    (hzero : squarefreeDiffCount K I J (d + 2) = 0) :
    stanleyDepth (idealFactorMultigradedPiece K I J) ≤ (d + 1 : ℕ∞) := by
  refine stanleyDepth_idealFactor_le_add_one_of_exists_pos hI hJ ⟨d, Nat.le_succ d, ?_⟩ hzero
  rwa [squarefreeDiffCount_eq_squarefreeIdealCount hJ hJ_deg]

/-- Poset Stanley depth version of `stanleyDepth_idealFactor_le_add_one_of_eq_zero`. -/
theorem posetStanleyDepth_le_add_one_of_eq_zero
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hJ_deg : IsGeneratedInDegreeGe J (d + 1))
    (hρd : 0 < squarefreeIdealCount K I d)
    (hzero : squarefreeDiffCount K I J (d + 2) = 0) :
    posetStanleyDepth K I J ≤ (d + 1 : ℕ∞) := by
  rw [posetStanleyDepth_eq_stanleyDepth hI hJ]
  exact stanleyDepth_idealFactor_le_add_one_of_eq_zero hI hJ hJ_deg hρd hzero

/-- Repaired conditional graded-depth upper bound: for squarefree monomial ideals `I, J` with `J`
generated in degrees `≥ d + 1`, `0 < squarefreeIdealCount K I d`, and
`squarefreeDiffCount K I J (d + 2) = 0`, if Stanley's conjecture holds for `I / (I ∩ J)`, then
`mvPolyGradedDepth K (Fin n) (idealFactor I J) ≤ d + 1`. -/
theorem mvPolyGradedDepth_idealFactor_le_add_one_of_satisfiesStanleyConjecture
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hJ_deg : IsGeneratedInDegreeGe J (d + 1))
    (hρd : 0 < squarefreeIdealCount K I d)
    (hzero : squarefreeDiffCount K I J (d + 2) = 0)
    (hStanley : SatisfiesStanleyConjecture (idealFactorMultigradedPiece K I J)) :
    mvPolyGradedDepth K (Fin n) (idealFactor I J) ≤ (d + 1 : ℕ∞) :=
  (satisfiesStanleyConjecture_iff.mp hStanley).trans
    (stanleyDepth_idealFactor_le_add_one_of_eq_zero hI hJ hJ_deg hρd hzero)

end RepairedBounds

/-! ### 3. Standing-Assumption-Compliant Counterexample When $\rho_d(I) = 0$ -/

section Counterexample

/-- The squarefree monomial ideal $I = (x_0 x_1 x_2 x_3, x_4 x_5)$ in
$\mathbb{Q}[x_0, \dots, x_5]$. -/
noncomputable def remarkCounterexampleI : Ideal (MvPolynomial (Fin 6) ℚ) :=
  Ideal.span {squarefreeMonomial ℚ {0, 1, 2, 3}, squarefreeMonomial ℚ {4, 5}}

/-- Definitional unfolding of `remarkCounterexampleI`. -/
lemma remarkCounterexampleI_def :
    remarkCounterexampleI =
      Ideal.span {squarefreeMonomial ℚ {0, 1, 2, 3}, squarefreeMonomial ℚ {4, 5}} := (rfl)

/-- The squarefree monomial ideal $J = (x_4 x_5)$ in $\mathbb{Q}[x_0, \dots, x_5]$. -/
noncomputable def remarkCounterexampleJ : Ideal (MvPolynomial (Fin 6) ℚ) :=
  Ideal.span {squarefreeMonomial ℚ {4, 5}}

/-- Definitional unfolding of `remarkCounterexampleJ`. -/
lemma remarkCounterexampleJ_def :
    remarkCounterexampleJ = Ideal.span {squarefreeMonomial ℚ {4, 5}} := (rfl)

private lemma remarkCounterexampleI_eq_span_image :
    remarkCounterexampleI =
      Ideal.span (squarefreeMonomial ℚ '' ({{0, 1, 2, 3}, {4, 5}} : Set (Finset (Fin 6)))) := by
  rw [remarkCounterexampleI_def, Set.image_pair]

private lemma remarkCounterexampleJ_eq_span_image :
    remarkCounterexampleJ =
      Ideal.span (squarefreeMonomial ℚ '' ({{4, 5}} : Set (Finset (Fin 6)))) := by
  rw [remarkCounterexampleJ_def, Set.image_singleton]

/-- `remarkCounterexampleI` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_remarkCounterexampleI :
    IsSquarefreeMonomialIdeal remarkCounterexampleI :=
  remarkCounterexampleI_eq_span_image ▸ isSquarefreeMonomialIdeal_span_image _

/-- `remarkCounterexampleJ` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_remarkCounterexampleJ :
    IsSquarefreeMonomialIdeal remarkCounterexampleJ :=
  remarkCounterexampleJ_eq_span_image ▸ isSquarefreeMonomialIdeal_span_image _

private lemma mem_remarkCounterexampleJ_iff {p : MvPolynomial (Fin 6) ℚ} :
    p ∈ remarkCounterexampleJ ↔
      ∀ α ∈ p.support, ({4, 5} : Finset (Fin 6)) ⊆ α.support := by
  have himg : ({squarefreeMonomial ℚ {4, 5}} : Set (MvPolynomial (Fin 6) ℚ)) =
      (fun m : Fin 6 →₀ ℕ ↦ monomial m (1 : ℚ)) ''
        {({4, 5} : Finset (Fin 6)).sum fun i ↦ Finsupp.single i 1} := by
    rw [Set.image_singleton, ← squarefreeMonomial_eq_monomial]
  rw [remarkCounterexampleJ_def, himg, mem_ideal_span_monomial_image]
  refine forall₂_congr fun α _ ↦ ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, finset_sum_single_one_le_iff,
    Finset.coe_subset]

private lemma squarefreeMonomial_mem_remarkCounterexampleJ_iff {A : Finset (Fin 6)} :
    squarefreeMonomial ℚ A ∈ remarkCounterexampleJ ↔ ({4, 5} : Finset (Fin 6)) ⊆ A := by
  rw [mem_remarkCounterexampleJ_iff, support_squarefreeMonomial]
  simp only [Finset.mem_singleton, forall_eq, support_finset_sum_single_one]

private lemma squarefreeMonomial_mem_remarkCounterexampleI_iff {A : Finset (Fin 6)} :
    squarefreeMonomial ℚ A ∈ remarkCounterexampleI ↔
      ({0, 1, 2, 3} : Finset (Fin 6)) ⊆ A ∨ ({4, 5} : Finset (Fin 6)) ⊆ A := by
  have himg : ({squarefreeMonomial ℚ {0, 1, 2, 3}, squarefreeMonomial ℚ {4, 5}} :
      Set (MvPolynomial (Fin 6) ℚ)) =
      (fun m : Fin 6 →₀ ℕ ↦ monomial m (1 : ℚ)) ''
        {({0, 1, 2, 3} : Finset (Fin 6)).sum fun i ↦ Finsupp.single i 1,
          ({4, 5} : Finset (Fin 6)).sum fun i ↦ Finsupp.single i 1} := by
    rw [Set.image_pair, ← squarefreeMonomial_eq_monomial, ← squarefreeMonomial_eq_monomial]
  rw [remarkCounterexampleI_def, himg, mem_ideal_span_monomial_image, support_squarefreeMonomial]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left, finset_sum_single_one_le_iff, support_finset_sum_single_one,
    Finset.coe_subset]

/-- `remarkCounterexampleJ` is strictly contained in `remarkCounterexampleI`. -/
theorem remarkCounterexampleJ_lt_remarkCounterexampleI :
    remarkCounterexampleJ < remarkCounterexampleI := by
  refine lt_of_le_of_ne (Ideal.span_mono (by simp)) fun heq ↦ ?_
  have hmem : squarefreeMonomial ℚ {0, 1, 2, 3} ∈ remarkCounterexampleJ := by
    rw [heq, remarkCounterexampleI_def]
    exact Ideal.subset_span (Or.inl rfl)
  rw [squarefreeMonomial_mem_remarkCounterexampleJ_iff] at hmem
  revert hmem; decide

/-- `remarkCounterexampleJ` is nonzero (`≠ ⊥`). -/
theorem remarkCounterexampleJ_ne_bot : remarkCounterexampleJ ≠ ⊥ := by
  intro hbot
  have hmem : squarefreeMonomial ℚ {4, 5} ∈ (⊥ : Ideal (MvPolynomial (Fin 6) ℚ)) :=
    hbot ▸ Ideal.subset_span (Set.mem_singleton _)
  exact squarefreeMonomial_notMem_bot {4, 5} hmem

/-- `remarkCounterexampleI` is a proper ideal (`≠ ⊤`). -/
theorem remarkCounterexampleI_ne_top : remarkCounterexampleI ≠ ⊤ := by
  intro htop
  have hmem : squarefreeMonomial ℚ ∅ ∈ remarkCounterexampleI := htop ▸ Submodule.mem_top
  rw [squarefreeMonomial_mem_remarkCounterexampleI_iff] at hmem
  revert hmem; decide

private lemma isGeneratedInDegreeGe_two_remarkCounterexampleI :
    IsGeneratedInDegreeGe remarkCounterexampleI 2 :=
  (isSquarefreeMonomialIdeal_and_isGeneratedInDegreeGe_iff_exists_span.mpr
    ⟨{{0, 1, 2, 3}, {4, 5}}, by rintro A (rfl | rfl) <;> decide,
      remarkCounterexampleI_eq_span_image⟩).2

/-- `remarkCounterexampleI` is generated in degrees `≥ 1` (`d = 1`). -/
theorem isGeneratedInDegreeGe_remarkCounterexampleI :
    IsGeneratedInDegreeGe remarkCounterexampleI 1 :=
  isGeneratedInDegreeGe_two_remarkCounterexampleI.mono (by decide : 1 ≤ 2)

/-- `remarkCounterexampleJ` is generated in degrees `≥ 2` (`d + 1 = 2`). -/
theorem isGeneratedInDegreeGe_remarkCounterexampleJ :
    IsGeneratedInDegreeGe remarkCounterexampleJ 2 :=
  (isSquarefreeMonomialIdeal_and_isGeneratedInDegreeGe_iff_exists_span.mpr
    ⟨{{4, 5}}, by rintro A rfl; decide, remarkCounterexampleJ_eq_span_image⟩).2

/-- Exact evaluation of the squarefree difference poset
`squarefreeDiffSet ℚ remarkCounterexampleI remarkCounterexampleJ`. -/
theorem squarefreeDiffSet_remarkCounterexample :
    squarefreeDiffSet ℚ remarkCounterexampleI remarkCounterexampleJ =
      {{0, 1, 2, 3}, {0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}} := by
  ext A
  rw [mem_squarefreeDiffSet_iff, squarefreeMonomial_mem_remarkCounterexampleI_iff,
    squarefreeMonomial_mem_remarkCounterexampleJ_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert A; decide

private lemma squarefreeDiffCount_remarkCounterexample_eq_zero_of_ne {t : ℕ}
    (ht4 : t ≠ 4) (ht5 : t ≠ 5) :
    squarefreeDiffCount ℚ remarkCounterexampleI remarkCounterexampleJ t = 0 := by
  rw [squarefreeDiffCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro A hA
  obtain ⟨hcard, hAI, hAJ⟩ := mem_squarefreeDiffDegFinset_iff.mp hA
  have hmem : A ∈ squarefreeDiffSet ℚ remarkCounterexampleI remarkCounterexampleJ :=
    mem_squarefreeDiffSet_iff.mpr ⟨hAI, hAJ⟩
  rw [squarefreeDiffSet_remarkCounterexample] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact ht4 (hcard.symm.trans (by decide))
  · exact ht5 (hcard.symm.trans (by decide))
  · exact ht5 (hcard.symm.trans (by decide))

/-- At `d = 1`, the degree-`3` slice count $\rho_{d+2}(I \setminus J)$ vanishes. -/
theorem squarefreeDiffCount_remarkCounterexample_three :
    squarefreeDiffCount ℚ remarkCounterexampleI remarkCounterexampleJ 3 = 0 :=
  squarefreeDiffCount_remarkCounterexample_eq_zero_of_ne (by decide) (by decide)

/-- At `d = 1`, the degree-`2` slice count $\rho_{d+1}(I \setminus J)$ vanishes. -/
theorem squarefreeDiffCount_remarkCounterexample_two :
    squarefreeDiffCount ℚ remarkCounterexampleI remarkCounterexampleJ 2 = 0 :=
  squarefreeDiffCount_remarkCounterexample_eq_zero_of_ne (by decide) (by decide)

/-- At `d = 1`, `remarkCounterexampleI` has no degree-`1` squarefree monomials
($\rho_1(I) = 0$). -/
theorem squarefreeIdealCount_remarkCounterexampleI_one :
    squarefreeIdealCount ℚ remarkCounterexampleI 1 = 0 := by
  rw [squarefreeIdealCount_def]
  exact squarefreeDiffCount_eq_zero_of_lt isSquarefreeMonomialIdeal_remarkCounterexampleI
    isGeneratedInDegreeGe_two_remarkCounterexampleI (by decide : 1 < 2)

private lemma mul_gen0123_mem_remarkCounterexampleJ_iff (p : MvPolynomial (Fin 6) ℚ) :
    p * squarefreeMonomial ℚ {0, 1, 2, 3} ∈ remarkCounterexampleJ ↔
      p ∈ remarkCounterexampleJ := by
  refine ⟨fun hmul ↦ mem_remarkCounterexampleJ_iff.mpr fun β hβ ↦ ?_,
    fun hp ↦ remarkCounterexampleJ.mul_mem_right _ hp⟩
  let α₀ : Fin 6 →₀ ℕ := ({0, 1, 2, 3} : Finset (Fin 6)).sum fun i ↦ Finsupp.single i 1
  have hmul' : monomial α₀ (1 : ℚ) * p ∈ remarkCounterexampleJ := by
    rw [mul_comm, squarefreeMonomial_eq_monomial] at hmul
    exact hmul
  have hsupp : α₀ + β ∈ (monomial α₀ (1 : ℚ) * p).support := by
    rw [mem_support_iff, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp hβ
  have h45 := mem_remarkCounterexampleJ_iff.mp hmul' (α₀ + β) hsupp
  have hα₀4 : α₀ 4 = 0 := by
    rw [← Finsupp.notMem_support_iff, support_finset_sum_single_one]
    decide
  have hα₀5 : α₀ 5 = 0 := by
    rw [← Finsupp.notMem_support_iff, support_finset_sum_single_one]
    decide
  intro i hi
  have hi_add := h45 hi
  rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hi_add
  rw [Finsupp.mem_support_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> omega

/-- For every polynomial `p`, `p * x₀ x₁ x₂ x₃` belongs to `remarkCounterexampleI`. -/
theorem mul_gen_mem_remarkCounterexampleI (p : MvPolynomial (Fin 6) ℚ) :
    p * squarefreeMonomial ℚ {0, 1, 2, 3} ∈ remarkCounterexampleI :=
  remarkCounterexampleI.mul_mem_left p <| by
    rw [remarkCounterexampleI_def]
    exact Ideal.subset_span (Or.inl rfl)

/-- Canonical $S$-linear equivalence
$(S \mathbin{\unicode{x29F8}} J) \simeq_S I / (I \cap J)$ induced by multiplication by
$x_0 x_1 x_2 x_3$ for $I = (x_0 x_1 x_2 x_3, x_4 x_5)$ and $J = (x_4 x_5)$. -/
noncomputable def remarkCounterexampleLinearEquiv :
    (MvPolynomial (Fin 6) ℚ ⧸ remarkCounterexampleJ) ≃ₗ[MvPolynomial (Fin 6) ℚ]
      idealFactor remarkCounterexampleI remarkCounterexampleJ := by
  let S := MvPolynomial (Fin 6) ℚ
  let f₀ : S := squarefreeMonomial ℚ {0, 1, 2, 3}
  let ISub : Submodule S S := remarkCounterexampleI
  let JSub : Submodule S S := remarkCounterexampleJ
  let JCom : Submodule S ↥ISub := Submodule.comap ISub.subtype JSub
  let mulMap : S →ₗ[S] ↥ISub :=
    { toFun := fun p ↦ ⟨p * f₀, mul_gen_mem_remarkCounterexampleI p⟩
      map_add' := fun p q ↦ Subtype.ext (add_mul p q f₀)
      map_smul' := fun c p ↦ Subtype.ext (mul_assoc c p f₀) }
  let ψ : S →ₗ[S] idealFactor remarkCounterexampleI remarkCounterexampleJ :=
    JCom.mkQ.comp mulMap
  have hker : LinearMap.ker ψ = JSub := by
    ext p
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact mul_gen0123_mem_remarkCounterexampleJ_iff p
  have hsurj : Function.Surjective ψ := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      have hxI : x.1 ∈ Ideal.span ({f₀} : Set S) ⊔ JSub := by
        have hspan :
            remarkCounterexampleI = Ideal.span ({f₀} : Set S) ⊔ remarkCounterexampleJ := by
          rw [remarkCounterexampleI_def, remarkCounterexampleJ_def, ← Ideal.span_union,
            Set.singleton_union]
        exact hspan ▸ x.2
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hxI
      obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton.mp hy
      refine ⟨p, ?_⟩
      change Submodule.Quotient.mk ⟨p * f₀, _⟩ = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq, Submodule.mem_comap]
      change p * f₀ - x.1 ∈ JSub
      have hsub : p * f₀ - x.1 = -z := by
        rw [← hyz, mul_comm f₀ p]
        abel
      rw [hsub]
      exact JSub.neg_mem hz
  exact (Submodule.quotEquivOfEq JSub (LinearMap.ker ψ) hker.symm).trans
    (ψ.quotKerEquivOfSurjective hsurj)

/-- Evaluation of `remarkCounterexampleLinearEquiv` on a quotient class
`Ideal.Quotient.mk _ p`. -/
@[simp]
theorem remarkCounterexampleLinearEquiv_mk (p : MvPolynomial (Fin 6) ℚ) :
    remarkCounterexampleLinearEquiv (Ideal.Quotient.mk remarkCounterexampleJ p) =
      Submodule.Quotient.mk ⟨p * squarefreeMonomial ℚ {0, 1, 2, 3},
        mul_gen_mem_remarkCounterexampleI p⟩ := (rfl)

/-- Graded depth evaluation:
`mvPolyGradedDepth ℚ (Fin 6) (idealFactor remarkCounterexampleI remarkCounterexampleJ) = 5`. -/
theorem mvPolyGradedDepth_remarkCounterexample :
    mvPolyGradedDepth ℚ (Fin 6)
        (idealFactor remarkCounterexampleI remarkCounterexampleJ) = 5 := by
  let S := MvPolynomial (Fin 6) ℚ
  let 𝔪 := coordVarIdeal ℚ (Set.univ : Set (Fin 6))
  let g₀ : S := squarefreeMonomial ℚ {4, 5}
  rw [← mvPolyGradedDepth_congr remarkCounterexampleLinearEquiv]
  have hg₀_mem : g₀ ∈ 𝔪 := by
    rw [mem_coordVarIdeal_univ_iff_coeff_zero, ← notMem_support_iff, support_squarefreeMonomial,
      Finset.mem_singleton]
    intro h0
    have hsupp := congrArg Finsupp.support h0
    rw [Finsupp.support_zero, support_finset_sum_single_one] at hsupp
    revert hsupp; decide
  have hg₀_reg : IsSMulRegular S g₀ := fun p₁ p₂ h ↦ by
    dsimp only at h
    rw [smul_eq_mul, smul_eq_mul] at h
    exact mul_left_cancel₀ (squarefreeMonomial_ne_zero {4, 5}) h
  have hsmul_eq : g₀ • (⊤ : Submodule S S) = (remarkCounterexampleJ : Submodule S S) := by
    ext x
    rw [Submodule.mem_smul_pointwise_iff_exists, remarkCounterexampleJ_def]
    change (∃ y : S, y ∈ (⊤ : Submodule S S) ∧ g₀ * y = x) ↔ x ∈ Ideal.span {g₀}
    rw [Ideal.mem_span_singleton]
    exact ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, Submodule.mem_top, hy.symm⟩⟩
  let eQuot : QuotSMulTop g₀ S ≃ₗ[S] (S ⧸ remarkCounterexampleJ) :=
    Submodule.quotEquivOfEq _ _ hsmul_eq
  have hsucc : mvPolyGradedDepth ℚ (Fin 6) (S ⧸ remarkCounterexampleJ) + 1 =
      mvPolyGradedDepth ℚ (Fin 6) S := by
    rw [mvPolyGradedDepth_def, mvPolyGradedDepth_def, ← 𝔪.depth_eq_of_linearEquiv eQuot]
    exact 𝔪.depth_quotSMulTop_succ_eq_depth (ModuleCat.of S S) hg₀_mem hg₀_reg
  rw [mvPolyGradedDepth_self ℚ 6] at hsucc
  cases hd : mvPolyGradedDepth ℚ (Fin 6) (S ⧸ remarkCounterexampleJ) with
  | top =>
    rw [hd] at hsucc
    simp at hsucc
  | coe k =>
    rw [hd] at hsucc
    norm_cast at hsucc
    exact congrArg Nat.cast (by omega : k = 5)

/-- At `d = 1`, `remarkCounterexampleI / remarkCounterexampleJ` satisfies the lower-bound
hypothesis `d + 2 ≤ mvPolyGradedDepth` (`3 ≤ 5`). -/
theorem add_two_le_mvPolyGradedDepth_remarkCounterexample :
    (1 + 2 : ℕ∞) ≤
      mvPolyGradedDepth ℚ (Fin 6) (idealFactor remarkCounterexampleI remarkCounterexampleJ) := by
  rw [mvPolyGradedDepth_remarkCounterexample]
  decide

private lemma isIntervalPartition_remarkCounterexample :
    IsIntervalPartition
      (squarefreeDiffSet ℚ remarkCounterexampleI remarkCounterexampleJ)
      ![{0, 1, 2, 3}, {0, 1, 2, 3, 5}] ![{0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}] := by
  rw [squarefreeDiffSet_remarkCounterexample, isIntervalPartition_iff]
  refine ⟨fun i ↦ by
      fin_cases i <;> exact ⟨by decide, fun W hUW hWV ↦ by revert W hUW hWV; decide⟩,
    fun W hW ↦ ?_⟩
  rcases hW with rfl | rfl | rfl
  · refine ⟨0, by decide, fun j hj ↦ ?_⟩
    fin_cases j
    · rfl
    · exfalso; revert hj; decide
  · refine ⟨0, by decide, fun j hj ↦ ?_⟩
    fin_cases j
    · rfl
    · exfalso; revert hj; decide
  · refine ⟨1, by decide, fun j hj ↦ ?_⟩
    fin_cases j
    · exfalso; revert hj; decide
    · rfl

/-- Stanley depth evaluation:
`stanleyDepth (idealFactorMultigradedPiece ℚ remarkCounterexampleI remarkCounterexampleJ) = 5`. -/
theorem stanleyDepth_remarkCounterexample :
    stanleyDepth (idealFactorMultigradedPiece ℚ remarkCounterexampleI remarkCounterexampleJ) =
      5 := by
  refine le_antisymm ?_ ?_
  · refine stanleyDepth_idealFactor_le_of_count_eq_zero
      isSquarefreeMonomialIdeal_remarkCounterexampleI
      isSquarefreeMonomialIdeal_remarkCounterexampleJ (by decide : 4 ≤ 5) ?_ ?_
    · rw [squarefreeDiffCount_def, Finset.card_pos]
      refine ⟨{0, 1, 2, 3}, mem_squarefreeDiffDegFinset_iff.mpr ⟨by decide, ?_⟩⟩
      rw [← mem_squarefreeDiffSet_iff, squarefreeDiffSet_remarkCounterexample]
      exact Or.inl rfl
    · exact squarefreeDiffCount_remarkCounterexample_eq_zero_of_ne (by decide) (by decide)
  · refine (le_decompStanleyDepth_iff.mpr fun i ↦ ?_).trans
      (isIntervalPartition_remarkCounterexample.le_stanleyDepth_idealFactor
        isSquarefreeMonomialIdeal_remarkCounterexampleI
        isSquarefreeMonomialIdeal_remarkCounterexampleJ)
    fin_cases i <;> decide

/-- Poset Stanley depth evaluation:
`posetStanleyDepth ℚ remarkCounterexampleI remarkCounterexampleJ = 5`. -/
theorem posetStanleyDepth_remarkCounterexample :
    posetStanleyDepth ℚ remarkCounterexampleI remarkCounterexampleJ = 5 := by
  rw [posetStanleyDepth_eq_stanleyDepth isSquarefreeMonomialIdeal_remarkCounterexampleI
    isSquarefreeMonomialIdeal_remarkCounterexampleJ, stanleyDepth_remarkCounterexample]

/-- Stanley's conjecture holds for `remarkCounterexampleI / remarkCounterexampleJ` (both graded
depth and Stanley depth equal `5`). -/
theorem satisfiesStanleyConjecture_remarkCounterexample :
    SatisfiesStanleyConjecture
      (idealFactorMultigradedPiece ℚ remarkCounterexampleI remarkCounterexampleJ) := by
  rw [satisfiesStanleyConjecture_iff, mvPolyGradedDepth_remarkCounterexample,
    stanleyDepth_remarkCounterexample]

/-- At `d = 1`, `stanleyDepth` of `remarkCounterexampleI / remarkCounterexampleJ` exceeds `d + 1`.
-/
theorem not_stanleyDepth_remarkCounterexample_le_add_one :
    ¬ stanleyDepth (idealFactorMultigradedPiece ℚ remarkCounterexampleI remarkCounterexampleJ) ≤
        (1 + 1 : ℕ∞) := by
  rw [stanleyDepth_remarkCounterexample]
  decide

/-- At `d = 1`, `posetStanleyDepth` of `remarkCounterexampleI / remarkCounterexampleJ` exceeds
`d + 1`. -/
theorem not_posetStanleyDepth_remarkCounterexample_le_add_one :
    ¬ posetStanleyDepth ℚ remarkCounterexampleI remarkCounterexampleJ ≤ (1 + 1 : ℕ∞) := by
  rw [posetStanleyDepth_remarkCounterexample]
  decide

/-- At `d = 1`, `mvPolyGradedDepth` of `remarkCounterexampleI / remarkCounterexampleJ` exceeds
`d + 1`. -/
theorem not_mvPolyGradedDepth_remarkCounterexample_le_add_one :
    ¬ mvPolyGradedDepth ℚ (Fin 6) (idealFactor remarkCounterexampleI remarkCounterexampleJ) ≤
        (1 + 1 : ℕ∞) := by
  rw [mvPolyGradedDepth_remarkCounterexample]
  decide

/-- Positive and negative `Fin 6` witnesses for `IsDivisibilityIntervalPartition` on the
non-degenerate divisibility poset `squarefreeMonomialPoset ℚ remarkCounterexampleI
remarkCounterexampleJ`. -/
theorem exists_isDivisibilityIntervalPartition_and_not :
    Nontrivial (idealFactor remarkCounterexampleI remarkCounterexampleJ) ∧
      (∃ u v : Fin 2 → MvPolynomial (Fin 6) ℚ,
        IsDivisibilityIntervalPartition remarkCounterexampleI remarkCounterexampleJ u v) ∧
      (∃ u v : Fin 2 → MvPolynomial (Fin 6) ℚ,
        ¬ IsDivisibilityIntervalPartition remarkCounterexampleI remarkCounterexampleJ u v) := by
  refine ⟨nontrivial_idealFactor_of_not_le (not_le_of_gt
      remarkCounterexampleJ_lt_remarkCounterexampleI),
    ⟨fun i ↦ squarefreeMonomial ℚ (![{0, 1, 2, 3}, {0, 1, 2, 3, 5}] i),
      fun i ↦ squarefreeMonomial ℚ (![{0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}] i),
      isDivisibilityIntervalPartition_squarefreeMonomial_iff.mpr
        isIntervalPartition_remarkCounterexample⟩,
    ⟨fun i ↦ squarefreeMonomial ℚ (![{0, 1, 2, 3}, {0, 1, 2, 3, 5}] i),
      fun i ↦ squarefreeMonomial ℚ (![Finset.univ, {0, 1, 2, 3, 5}] i), fun hD ↦ ?_⟩⟩
  rw [isDivisibilityIntervalPartition_squarefreeMonomial_iff] at hD
  have htop := hD.right_mem 0
  rw [squarefreeDiffSet_remarkCounterexample] at htop
  rcases htop with h | h | h <;> revert h <;> decide

/-- Bundled sharpness witness on `MvPolynomial (Fin 6) ℚ` at `d = 1`: `remarkCounterexampleI` and
`remarkCounterexampleJ` are nonzero proper squarefree monomial ideals with
`remarkCounterexampleJ < remarkCounterexampleI`, generated in degrees `≥ 1` and `≥ 2`
respectively, satisfying
`squarefreeDiffCount ℚ remarkCounterexampleI remarkCounterexampleJ 3 = 0`,
`squarefreeIdealCount ℚ remarkCounterexampleI 1 = 0`, graded depth `5 ≥ 1 + 2`, Stanley depth `5`,
and `SatisfiesStanleyConjecture`, while refuting both `stanleyDepth ≤ 1 + 1` and
`mvPolyGradedDepth ≤ 1 + 1`. -/
theorem remark_unrepaired_sdepth_counterexample :
    IsSquarefreeMonomialIdeal remarkCounterexampleI ∧
      IsSquarefreeMonomialIdeal remarkCounterexampleJ ∧
      remarkCounterexampleJ < remarkCounterexampleI ∧
      remarkCounterexampleJ ≠ ⊥ ∧
      remarkCounterexampleI ≠ ⊤ ∧
      IsGeneratedInDegreeGe remarkCounterexampleI 1 ∧
      IsGeneratedInDegreeGe remarkCounterexampleJ 2 ∧
      squarefreeDiffCount ℚ remarkCounterexampleI remarkCounterexampleJ 3 = 0 ∧
      squarefreeIdealCount ℚ remarkCounterexampleI 1 = 0 ∧
      mvPolyGradedDepth ℚ (Fin 6) (idealFactor remarkCounterexampleI remarkCounterexampleJ) = 5 ∧
      stanleyDepth (idealFactorMultigradedPiece ℚ remarkCounterexampleI remarkCounterexampleJ) =
        5 ∧
      posetStanleyDepth ℚ remarkCounterexampleI remarkCounterexampleJ = 5 ∧
      SatisfiesStanleyConjecture
        (idealFactorMultigradedPiece ℚ remarkCounterexampleI remarkCounterexampleJ) ∧
      ¬ stanleyDepth (idealFactorMultigradedPiece ℚ remarkCounterexampleI remarkCounterexampleJ) ≤
          (1 + 1 : ℕ∞) ∧
      ¬ mvPolyGradedDepth ℚ (Fin 6) (idealFactor remarkCounterexampleI remarkCounterexampleJ) ≤
          (1 + 1 : ℕ∞) :=
  ⟨isSquarefreeMonomialIdeal_remarkCounterexampleI,
    isSquarefreeMonomialIdeal_remarkCounterexampleJ,
    remarkCounterexampleJ_lt_remarkCounterexampleI,
    remarkCounterexampleJ_ne_bot,
    remarkCounterexampleI_ne_top,
    isGeneratedInDegreeGe_remarkCounterexampleI,
    isGeneratedInDegreeGe_remarkCounterexampleJ,
    squarefreeDiffCount_remarkCounterexample_three,
    squarefreeIdealCount_remarkCounterexampleI_one,
    mvPolyGradedDepth_remarkCounterexample,
    stanleyDepth_remarkCounterexample,
    posetStanleyDepth_remarkCounterexample,
    satisfiesStanleyConjecture_remarkCounterexample,
    not_stanleyDepth_remarkCounterexample_le_add_one,
    not_mvPolyGradedDepth_remarkCounterexample_le_add_one⟩

end Counterexample

end Papers.arxiv_1206_3977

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
import Papers.arxiv_1206_3977.DepthBounds
import TauCeti.RingTheory.Depth.Basic

/-!
# Tightness Example for Degree-Slice Depth Upper Bounds

Formalization of the four-variable squarefree monomial ideals $I = (x_0, x_2)$, $J = (x_0 x_3)$,
and $J' = J + (x_1 x_2 x_3)$ in $K[x_0, x_1, x_2, x_3]$ over an arbitrary field $K$, together with
their degree-slice sets, degree-slice counts, and graded depth evaluations demonstrating tightness
of the alternating degree-slice depth bound, for Dorin Popescu, *Upper bounds of depth of monomial
ideals*, `arXiv:1206.3977v1` (`https://arxiv.org/abs/1206.3977v1`).

## Main declarations

- **Tightness example ideals (`Fin 4`)**:
  - `Papers.arxiv_1206_3977.tightnessExampleI`,
    `Papers.arxiv_1206_3977.tightnessExampleI_def`: $I = (x_0, x_2)$ over a commutative
    semiring $K$.
  - `Papers.arxiv_1206_3977.tightnessExampleJ`,
    `Papers.arxiv_1206_3977.tightnessExampleJ_def`: $J = (x_0 x_3)$ over a commutative
    semiring $K$.
  - `Papers.arxiv_1206_3977.tightnessExampleJ'`,
    `Papers.arxiv_1206_3977.tightnessExampleJ'_def`: $J' = J + (x_1 x_2 x_3)$ over a commutative
    semiring $K$.
- **Standing-assumption properties**:
  - `Papers.arxiv_1206_3977.isSquarefreeMonomialIdeal_tightnessExampleI`,
    `Papers.arxiv_1206_3977.isSquarefreeMonomialIdeal_tightnessExampleJ`,
    `Papers.arxiv_1206_3977.isSquarefreeMonomialIdeal_tightnessExampleJ'`: squarefree monomial
    ideal witnesses.
  - `Papers.arxiv_1206_3977.tightnessExampleJ_lt_tightnessExampleJ'`,
    `Papers.arxiv_1206_3977.tightnessExampleJ'_lt_tightnessExampleI`,
    `Papers.arxiv_1206_3977.tightnessExampleJ_lt_tightnessExampleI`: strict ideal inclusions
    $J \subsetneq J' \subsetneq I$.
  - `Papers.arxiv_1206_3977.isGeneratedInDegreeGe_tightnessExampleI`,
    `Papers.arxiv_1206_3977.isGeneratedInDegreeGe_tightnessExampleJ`,
    `Papers.arxiv_1206_3977.isGeneratedInDegreeGe_tightnessExampleJ'`: degree lower bounds
    ($d = 1$ for $I$, $d + 1 = 2$ for $J$ and $J'$).
- **Degree-slice sets and counts**:
  Explicit degree-$2$ and degree-$3$ squarefree monomial slices of $I \setminus J$ and
  $I \setminus J'$:
  `Papers.arxiv_1206_3977.squarefreeDiffDegFinset_tightnessExampleIJ_two`,
  `Papers.arxiv_1206_3977.squarefreeDiffDegFinset_tightnessExampleIJ_three`,
  `Papers.arxiv_1206_3977.squarefreeDiffDegFinset_tightnessExampleIJ'_two`,
  `Papers.arxiv_1206_3977.squarefreeDiffDegFinset_tightnessExampleIJ'_three`.
  Exact evaluations $\rho_1(I) = 2$,
  $\rho_2(I \setminus J) = 4 = \rho_1(I) + \rho_3(I \setminus J)$, and
  $\rho_1(I) + \rho_3(I \setminus J') = 3 < 4 = \rho_2(I \setminus J')$:
  `Papers.arxiv_1206_3977.squarefreeIdealCount_tightnessExampleI_one`,
  `Papers.arxiv_1206_3977.squarefreeDiffCount_tightnessExampleIJ_one`,
  `Papers.arxiv_1206_3977.squarefreeDiffCount_tightnessExampleIJ_two`,
  `Papers.arxiv_1206_3977.squarefreeDiffCount_tightnessExampleIJ_three`,
  `Papers.arxiv_1206_3977.squarefreeDiffCount_tightnessExampleIJ_two_eq_add`,
  `Papers.arxiv_1206_3977.squarefreeDiffCount_tightnessExampleIJ'_one`,
  `Papers.arxiv_1206_3977.squarefreeDiffCount_tightnessExampleIJ'_two`,
  `Papers.arxiv_1206_3977.squarefreeDiffCount_tightnessExampleIJ'_three`,
  `Papers.arxiv_1206_3977.squarefreeIdealCount_add_lt_squarefreeDiffCount_tightnessExampleIJ'`.
- **Graded depth evaluations**:
  - `Papers.arxiv_1206_3977.mvPolyGradedDepth_tightnessExampleIJ`:
    $\mathrm{depth}_S(I / J) = 3$.
  - `Papers.arxiv_1206_3977.two_le_mvPolyGradedDepth_tightnessExampleIJ'`:
    $2 \le \mathrm{depth}_S(I / J')$.
  - `Papers.arxiv_1206_3977.mvPolyGradedDepth_tightnessExampleIJ'`:
    $\mathrm{depth}_S(I / J') = 2$.

## Source correspondence

- `main.tex` (`arXiv:1206.3977v1`), tightness example on lines
  278–281:
  `Papers.arxiv_1206_3977.tightnessExampleI`, `Papers.arxiv_1206_3977.tightnessExampleJ`,
  `Papers.arxiv_1206_3977.tightnessExampleJ'`,
  `Papers.arxiv_1206_3977.isSquarefreeMonomialIdeal_tightnessExampleI`,
  `Papers.arxiv_1206_3977.isSquarefreeMonomialIdeal_tightnessExampleJ`,
  `Papers.arxiv_1206_3977.isSquarefreeMonomialIdeal_tightnessExampleJ'`,
  `Papers.arxiv_1206_3977.tightnessExampleJ_lt_tightnessExampleJ'`,
  `Papers.arxiv_1206_3977.tightnessExampleJ'_lt_tightnessExampleI`,
  `Papers.arxiv_1206_3977.tightnessExampleJ_lt_tightnessExampleI`,
  `Papers.arxiv_1206_3977.isGeneratedInDegreeGe_tightnessExampleI`,
  `Papers.arxiv_1206_3977.isGeneratedInDegreeGe_tightnessExampleJ`,
  `Papers.arxiv_1206_3977.isGeneratedInDegreeGe_tightnessExampleJ'`,
  `Papers.arxiv_1206_3977.squarefreeDiffDegFinset_tightnessExampleIJ_two`,
  `Papers.arxiv_1206_3977.squarefreeDiffDegFinset_tightnessExampleIJ_three`,
  `Papers.arxiv_1206_3977.squarefreeDiffDegFinset_tightnessExampleIJ'_two`,
  `Papers.arxiv_1206_3977.squarefreeDiffDegFinset_tightnessExampleIJ'_three`,
  `Papers.arxiv_1206_3977.squarefreeIdealCount_tightnessExampleI_one`,
  `Papers.arxiv_1206_3977.squarefreeDiffCount_tightnessExampleIJ_one`,
  `Papers.arxiv_1206_3977.squarefreeDiffCount_tightnessExampleIJ_two`,
  `Papers.arxiv_1206_3977.squarefreeDiffCount_tightnessExampleIJ_three`,
  `Papers.arxiv_1206_3977.squarefreeDiffCount_tightnessExampleIJ_two_eq_add`,
  `Papers.arxiv_1206_3977.squarefreeDiffCount_tightnessExampleIJ'_one`,
  `Papers.arxiv_1206_3977.squarefreeDiffCount_tightnessExampleIJ'_two`,
  `Papers.arxiv_1206_3977.squarefreeDiffCount_tightnessExampleIJ'_three`,
  `Papers.arxiv_1206_3977.squarefreeIdealCount_add_lt_squarefreeDiffCount_tightnessExampleIJ'`,
  `Papers.arxiv_1206_3977.mvPolyGradedDepth_tightnessExampleIJ`,
  `Papers.arxiv_1206_3977.two_le_mvPolyGradedDepth_tightnessExampleIJ'`,
  `Papers.arxiv_1206_3977.mvPolyGradedDepth_tightnessExampleIJ'`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1206_3977

universe u

open CategoryTheory MvPolynomial
open scoped Pointwise

/-! ### 1. Definitions and Standing-Assumption Properties -/

section DefinitionsAndStandingAssumptions

/-- The squarefree monomial ideal $I = (x_0, x_2)$ in `MvPolynomial (Fin 4) K`. -/
noncomputable def tightnessExampleI (K : Type u) [CommSemiring K] :
    Ideal (MvPolynomial (Fin 4) K) :=
  Ideal.span {squarefreeMonomial K {0}, squarefreeMonomial K {2}}

/-- Definitional unfolding of `Papers.arxiv_1206_3977.tightnessExampleI`. -/
lemma tightnessExampleI_def (K : Type u) [CommSemiring K] :
    tightnessExampleI K =
      Ideal.span {squarefreeMonomial K {0}, squarefreeMonomial K {2}} := (rfl)

/-- The squarefree monomial ideal $J = (x_0 x_3)$ in `MvPolynomial (Fin 4) K`. -/
noncomputable def tightnessExampleJ (K : Type u) [CommSemiring K] :
    Ideal (MvPolynomial (Fin 4) K) :=
  Ideal.span {squarefreeMonomial K {0, 3}}

/-- Definitional unfolding of `Papers.arxiv_1206_3977.tightnessExampleJ`. -/
lemma tightnessExampleJ_def (K : Type u) [CommSemiring K] :
    tightnessExampleJ K = Ideal.span {squarefreeMonomial K {0, 3}} := (rfl)

/-- The squarefree monomial ideal $J' = J + (x_1 x_2 x_3)$ in `MvPolynomial (Fin 4) K`. -/
noncomputable def tightnessExampleJ' (K : Type u) [CommSemiring K] :
    Ideal (MvPolynomial (Fin 4) K) :=
  tightnessExampleJ K ⊔ Ideal.span {squarefreeMonomial K {1, 2, 3}}

/-- Definitional unfolding of `Papers.arxiv_1206_3977.tightnessExampleJ'`. -/
lemma tightnessExampleJ'_def (K : Type u) [CommSemiring K] :
    tightnessExampleJ' K =
      tightnessExampleJ K ⊔ Ideal.span {squarefreeMonomial K {1, 2, 3}} := (rfl)

private lemma tightnessExampleI_eq_span_image (K : Type u) [CommSemiring K] :
    tightnessExampleI K =
      Ideal.span (squarefreeMonomial K '' ({{0}, {2}} : Set (Finset (Fin 4)))) := by
  rw [tightnessExampleI_def, Set.image_pair]

private lemma tightnessExampleJ_eq_span_image (K : Type u) [CommSemiring K] :
    tightnessExampleJ K =
      Ideal.span (squarefreeMonomial K '' ({{0, 3}} : Set (Finset (Fin 4)))) := by
  rw [tightnessExampleJ_def, Set.image_singleton]

private lemma tightnessExampleJ'_eq_span_image (K : Type u) [CommSemiring K] :
    tightnessExampleJ' K =
      Ideal.span (squarefreeMonomial K '' ({{0, 3}, {1, 2, 3}} : Set (Finset (Fin 4)))) := by
  rw [tightnessExampleJ'_def, tightnessExampleJ_def, ← Ideal.span_union, Set.singleton_union,
    Set.image_pair]

/-- Over any commutative semiring `K`, `tightnessExampleI K` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_tightnessExampleI (K : Type u) [CommSemiring K] :
    IsSquarefreeMonomialIdeal (tightnessExampleI K) :=
  tightnessExampleI_eq_span_image K ▸ isSquarefreeMonomialIdeal_span_image _

/-- Over any commutative semiring `K`, `tightnessExampleJ K` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_tightnessExampleJ (K : Type u) [CommSemiring K] :
    IsSquarefreeMonomialIdeal (tightnessExampleJ K) :=
  tightnessExampleJ_eq_span_image K ▸ isSquarefreeMonomialIdeal_span_image _

/-- Over any commutative semiring `K`, `tightnessExampleJ' K` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_tightnessExampleJ' (K : Type u) [CommSemiring K] :
    IsSquarefreeMonomialIdeal (tightnessExampleJ' K) :=
  tightnessExampleJ'_eq_span_image K ▸ isSquarefreeMonomialIdeal_span_image _

private lemma mem_span_squarefreeMonomial_singleton_iff {K : Type u} [CommSemiring K]
    {B : Finset (Fin 4)} {p : MvPolynomial (Fin 4) K} :
    p ∈ Ideal.span ({squarefreeMonomial K B} : Set (MvPolynomial (Fin 4) K)) ↔
      ∀ α ∈ p.support, B ⊆ α.support := by
  have himg : ({squarefreeMonomial K B} : Set (MvPolynomial (Fin 4) K)) =
      (fun m : Fin 4 →₀ ℕ ↦ monomial m (1 : K)) '' {B.sum fun i ↦ Finsupp.single i 1} := by
    rw [Set.image_singleton, ← squarefreeMonomial_eq_monomial]
  rw [himg, mem_ideal_span_monomial_image]
  refine forall₂_congr fun α _ ↦ ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, finset_sum_single_one_le_iff,
    Finset.coe_subset]

private lemma mem_span_squarefreeMonomial_pair_iff {K : Type u} [CommSemiring K]
    {B₁ B₂ : Finset (Fin 4)} {p : MvPolynomial (Fin 4) K} :
    p ∈ Ideal.span ({squarefreeMonomial K B₁, squarefreeMonomial K B₂} :
        Set (MvPolynomial (Fin 4) K)) ↔
      ∀ α ∈ p.support, B₁ ⊆ α.support ∨ B₂ ⊆ α.support := by
  have himg : ({squarefreeMonomial K B₁, squarefreeMonomial K B₂} :
      Set (MvPolynomial (Fin 4) K)) =
      (fun m : Fin 4 →₀ ℕ ↦ monomial m (1 : K)) ''
        {B₁.sum fun i ↦ Finsupp.single i 1, B₂.sum fun i ↦ Finsupp.single i 1} := by
    rw [Set.image_pair, ← squarefreeMonomial_eq_monomial, ← squarefreeMonomial_eq_monomial]
  rw [himg, mem_ideal_span_monomial_image]
  refine forall₂_congr fun α _ ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    finset_sum_single_one_le_iff, Finset.coe_subset]

private lemma squarefreeMonomial_mem_tightnessExampleI_iff {K : Type u} [CommSemiring K]
    [Nontrivial K] {A : Finset (Fin 4)} :
    squarefreeMonomial K A ∈ tightnessExampleI K ↔
      ({0} : Finset (Fin 4)) ⊆ A ∨ ({2} : Finset (Fin 4)) ⊆ A := by
  rw [tightnessExampleI_def, mem_span_squarefreeMonomial_pair_iff, support_squarefreeMonomial]
  simp only [Finset.mem_singleton, forall_eq, support_finset_sum_single_one]

private lemma squarefreeMonomial_mem_tightnessExampleJ_iff {K : Type u} [CommSemiring K]
    [Nontrivial K] {A : Finset (Fin 4)} :
    squarefreeMonomial K A ∈ tightnessExampleJ K ↔ ({0, 3} : Finset (Fin 4)) ⊆ A := by
  rw [tightnessExampleJ_def, mem_span_squarefreeMonomial_singleton_iff,
    support_squarefreeMonomial]
  simp only [Finset.mem_singleton, forall_eq, support_finset_sum_single_one]

private lemma squarefreeMonomial_mem_tightnessExampleJ'_iff {K : Type u} [CommSemiring K]
    [Nontrivial K] {A : Finset (Fin 4)} :
    squarefreeMonomial K A ∈ tightnessExampleJ' K ↔
      ({0, 3} : Finset (Fin 4)) ⊆ A ∨ ({1, 2, 3} : Finset (Fin 4)) ⊆ A := by
  have heq : tightnessExampleJ' K =
      Ideal.span {squarefreeMonomial K {0, 3}, squarefreeMonomial K {1, 2, 3}} := by
    rw [tightnessExampleJ'_def, tightnessExampleJ_def, ← Ideal.span_union, Set.singleton_union]
  rw [heq, mem_span_squarefreeMonomial_pair_iff, support_squarefreeMonomial]
  simp only [Finset.mem_singleton, forall_eq, support_finset_sum_single_one]

/-- Over a field `K`, `tightnessExampleJ K` is strictly contained in `tightnessExampleJ' K`. -/
theorem tightnessExampleJ_lt_tightnessExampleJ' (K : Type u) [Field K] :
    tightnessExampleJ K < tightnessExampleJ' K := by
  refine lt_of_le_of_ne (by rw [tightnessExampleJ'_def]; exact le_sup_left) fun heq ↦ ?_
  have hmem : squarefreeMonomial K {1, 2, 3} ∈ tightnessExampleJ K := by
    rw [heq, tightnessExampleJ'_def]
    exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
  rw [squarefreeMonomial_mem_tightnessExampleJ_iff] at hmem
  revert hmem; decide

/-- Over a field `K`, `tightnessExampleJ' K` is strictly contained in `tightnessExampleI K`. -/
theorem tightnessExampleJ'_lt_tightnessExampleI (K : Type u) [Field K] :
    tightnessExampleJ' K < tightnessExampleI K := by
  have hle : tightnessExampleJ' K ≤ tightnessExampleI K := by
    rw [tightnessExampleJ'_eq_span_image, Ideal.span_le]
    rintro _ ⟨A, rfl | rfl, rfl⟩
    · obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset K
        (by decide : ({0} : Finset (Fin 4)) ⊆ {0, 3})
      rw [hq, tightnessExampleI_def]
      exact Ideal.mul_mem_right q _ (Ideal.subset_span (Or.inl rfl))
    · obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset K
        (by decide : ({2} : Finset (Fin 4)) ⊆ {1, 2, 3})
      rw [hq, tightnessExampleI_def]
      exact Ideal.mul_mem_right q _ (Ideal.subset_span (Or.inr rfl))
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmem : squarefreeMonomial K {0} ∈ tightnessExampleJ' K := by
    rw [heq, tightnessExampleI_def]
    exact Ideal.subset_span (Or.inl rfl)
  rw [squarefreeMonomial_mem_tightnessExampleJ'_iff] at hmem
  revert hmem; decide

/-- Over a field `K`, `tightnessExampleJ K` is strictly contained in `tightnessExampleI K`. -/
theorem tightnessExampleJ_lt_tightnessExampleI (K : Type u) [Field K] :
    tightnessExampleJ K < tightnessExampleI K :=
  (tightnessExampleJ_lt_tightnessExampleJ' K).trans (tightnessExampleJ'_lt_tightnessExampleI K)

/-- Over a field `K`, `tightnessExampleI K` is generated in degrees `≥ 1`. -/
theorem isGeneratedInDegreeGe_tightnessExampleI (K : Type u) [Field K] :
    IsGeneratedInDegreeGe (tightnessExampleI K) 1 :=
  (isSquarefreeMonomialIdeal_and_isGeneratedInDegreeGe_iff_exists_span.mpr
    ⟨{{0}, {2}}, by rintro A (rfl | rfl) <;> decide, tightnessExampleI_eq_span_image K⟩).2

/-- Over a field `K`, `tightnessExampleJ K` is generated in degrees `≥ 2`. -/
theorem isGeneratedInDegreeGe_tightnessExampleJ (K : Type u) [Field K] :
    IsGeneratedInDegreeGe (tightnessExampleJ K) 2 :=
  (isSquarefreeMonomialIdeal_and_isGeneratedInDegreeGe_iff_exists_span.mpr
    ⟨{{0, 3}}, by rintro A rfl; decide, tightnessExampleJ_eq_span_image K⟩).2

/-- Over a field `K`, `tightnessExampleJ' K` is generated in degrees `≥ 2`. -/
theorem isGeneratedInDegreeGe_tightnessExampleJ' (K : Type u) [Field K] :
    IsGeneratedInDegreeGe (tightnessExampleJ' K) 2 :=
  (isSquarefreeMonomialIdeal_and_isGeneratedInDegreeGe_iff_exists_span.mpr
    ⟨{{0, 3}, {1, 2, 3}}, by rintro A (rfl | rfl) <;> decide,
      tightnessExampleJ'_eq_span_image K⟩).2

end DefinitionsAndStandingAssumptions

/-! ### 2. Degree-Slice Sets and Counts -/

section DegreeSliceCounts

/-- Over a field `K`, the degree-`2` squarefree monomials in `tightnessExampleI K \
tightnessExampleJ K` correspond to `{{0, 1}, {0, 2}, {1, 2}, {2, 3}}`. -/
theorem squarefreeDiffDegFinset_tightnessExampleIJ_two (K : Type u) [Field K] :
    squarefreeDiffDegFinset K (tightnessExampleI K) (tightnessExampleJ K) 2 =
      {{0, 1}, {0, 2}, {1, 2}, {2, 3}} := by
  ext A
  rw [mem_squarefreeDiffDegFinset_iff, squarefreeMonomial_mem_tightnessExampleI_iff,
    squarefreeMonomial_mem_tightnessExampleJ_iff]
  revert A; decide

/-- Over a field `K`, the degree-`3` squarefree monomials in `tightnessExampleI K \
tightnessExampleJ K` correspond to `{{0, 1, 2}, {1, 2, 3}}`. -/
theorem squarefreeDiffDegFinset_tightnessExampleIJ_three (K : Type u) [Field K] :
    squarefreeDiffDegFinset K (tightnessExampleI K) (tightnessExampleJ K) 3 =
      {{0, 1, 2}, {1, 2, 3}} := by
  ext A
  rw [mem_squarefreeDiffDegFinset_iff, squarefreeMonomial_mem_tightnessExampleI_iff,
    squarefreeMonomial_mem_tightnessExampleJ_iff]
  revert A; decide

/-- Over a field `K`, the degree-`2` squarefree monomials in `tightnessExampleI K \
tightnessExampleJ' K` correspond to `{{0, 1}, {0, 2}, {1, 2}, {2, 3}}`. -/
theorem squarefreeDiffDegFinset_tightnessExampleIJ'_two (K : Type u) [Field K] :
    squarefreeDiffDegFinset K (tightnessExampleI K) (tightnessExampleJ' K) 2 =
      {{0, 1}, {0, 2}, {1, 2}, {2, 3}} := by
  ext A
  rw [mem_squarefreeDiffDegFinset_iff, squarefreeMonomial_mem_tightnessExampleI_iff,
    squarefreeMonomial_mem_tightnessExampleJ'_iff]
  revert A; decide

/-- Over a field `K`, the degree-`3` squarefree monomials in `tightnessExampleI K \
tightnessExampleJ' K` correspond to `{{0, 1, 2}}`. -/
theorem squarefreeDiffDegFinset_tightnessExampleIJ'_three (K : Type u) [Field K] :
    squarefreeDiffDegFinset K (tightnessExampleI K) (tightnessExampleJ' K) 3 = {{0, 1, 2}} := by
  ext A
  rw [mem_squarefreeDiffDegFinset_iff, squarefreeMonomial_mem_tightnessExampleI_iff,
    squarefreeMonomial_mem_tightnessExampleJ'_iff]
  revert A; decide

private lemma squarefreeDiffDegFinset_tightnessExampleI_bot_one (K : Type u) [Field K] :
    squarefreeDiffDegFinset K (tightnessExampleI K) ⊥ 1 = {{0}, {2}} := by
  ext A
  rw [mem_squarefreeDiffDegFinset_iff, squarefreeMonomial_mem_tightnessExampleI_iff,
    and_iff_left (squarefreeMonomial_notMem_bot A)]
  revert A; decide

/-- Over a field `K`, `tightnessExampleI K` contains exactly `2` squarefree monomials of degree
`1` ($\rho_1(I) = 2$). -/
theorem squarefreeIdealCount_tightnessExampleI_one (K : Type u) [Field K] :
    squarefreeIdealCount K (tightnessExampleI K) 1 = 2 := by
  rw [squarefreeIdealCount_def, squarefreeDiffCount_def,
    squarefreeDiffDegFinset_tightnessExampleI_bot_one]
  decide

/-- Over a field `K`, `squarefreeDiffCount K (tightnessExampleI K) (tightnessExampleJ K) 1 = 2`.
-/
theorem squarefreeDiffCount_tightnessExampleIJ_one (K : Type u) [Field K] :
    squarefreeDiffCount K (tightnessExampleI K) (tightnessExampleJ K) 1 = 2 := by
  rw [squarefreeDiffCount_eq_squarefreeIdealCount
      (isSquarefreeMonomialIdeal_tightnessExampleJ K)
      (isGeneratedInDegreeGe_tightnessExampleJ K),
    squarefreeIdealCount_tightnessExampleI_one]

/-- Over a field `K`, `squarefreeDiffCount K (tightnessExampleI K) (tightnessExampleJ K) 2 = 4`.
-/
theorem squarefreeDiffCount_tightnessExampleIJ_two (K : Type u) [Field K] :
    squarefreeDiffCount K (tightnessExampleI K) (tightnessExampleJ K) 2 = 4 := by
  rw [squarefreeDiffCount_def, squarefreeDiffDegFinset_tightnessExampleIJ_two]
  decide

/-- Over a field `K`, `squarefreeDiffCount K (tightnessExampleI K) (tightnessExampleJ K) 3 = 2`.
-/
theorem squarefreeDiffCount_tightnessExampleIJ_three (K : Type u) [Field K] :
    squarefreeDiffCount K (tightnessExampleI K) (tightnessExampleJ K) 3 = 2 := by
  rw [squarefreeDiffCount_def, squarefreeDiffDegFinset_tightnessExampleIJ_three]
  decide

/-- Over a field `K`, the equality $\rho_2(I \setminus J) = \rho_1(I) + \rho_3(I \setminus J)$
holds for `tightnessExampleI K` and `tightnessExampleJ K`. -/
theorem squarefreeDiffCount_tightnessExampleIJ_two_eq_add (K : Type u) [Field K] :
    squarefreeDiffCount K (tightnessExampleI K) (tightnessExampleJ K) 2 =
      squarefreeIdealCount K (tightnessExampleI K) 1 +
        squarefreeDiffCount K (tightnessExampleI K) (tightnessExampleJ K) 3 := by
  rw [squarefreeDiffCount_tightnessExampleIJ_two, squarefreeIdealCount_tightnessExampleI_one,
    squarefreeDiffCount_tightnessExampleIJ_three]

/-- Over a field `K`, `squarefreeDiffCount K (tightnessExampleI K) (tightnessExampleJ' K) 1 = 2`.
-/
theorem squarefreeDiffCount_tightnessExampleIJ'_one (K : Type u) [Field K] :
    squarefreeDiffCount K (tightnessExampleI K) (tightnessExampleJ' K) 1 = 2 := by
  rw [squarefreeDiffCount_eq_squarefreeIdealCount
      (isSquarefreeMonomialIdeal_tightnessExampleJ' K)
      (isGeneratedInDegreeGe_tightnessExampleJ' K),
    squarefreeIdealCount_tightnessExampleI_one]

/-- Over a field `K`, `squarefreeDiffCount K (tightnessExampleI K) (tightnessExampleJ' K) 2 = 4`.
-/
theorem squarefreeDiffCount_tightnessExampleIJ'_two (K : Type u) [Field K] :
    squarefreeDiffCount K (tightnessExampleI K) (tightnessExampleJ' K) 2 = 4 := by
  rw [squarefreeDiffCount_def, squarefreeDiffDegFinset_tightnessExampleIJ'_two]
  decide

/-- Over a field `K`, `squarefreeDiffCount K (tightnessExampleI K) (tightnessExampleJ' K) 3 = 1`.
-/
theorem squarefreeDiffCount_tightnessExampleIJ'_three (K : Type u) [Field K] :
    squarefreeDiffCount K (tightnessExampleI K) (tightnessExampleJ' K) 3 = 1 := by
  rw [squarefreeDiffCount_def, squarefreeDiffDegFinset_tightnessExampleIJ'_three]
  decide

/-- Over a field `K`, the strict inequality
$\rho_1(I) + \rho_3(I \setminus J') < \rho_2(I \setminus J')$ holds for `tightnessExampleI K` and
`tightnessExampleJ' K`. -/
theorem squarefreeIdealCount_add_lt_squarefreeDiffCount_tightnessExampleIJ'
    (K : Type u) [Field K] :
    squarefreeIdealCount K (tightnessExampleI K) 1 +
        squarefreeDiffCount K (tightnessExampleI K) (tightnessExampleJ' K) 3 <
      squarefreeDiffCount K (tightnessExampleI K) (tightnessExampleJ' K) 2 := by
  rw [squarefreeIdealCount_tightnessExampleI_one, squarefreeDiffCount_tightnessExampleIJ'_three,
    squarefreeDiffCount_tightnessExampleIJ'_two]
  decide

end DegreeSliceCounts

/-! ### 3. Graded Depth Evaluations -/

section GradedDepthEvaluations

private lemma squarefreeMonomial_mem_coordVarIdeal_univ {K : Type u} [CommRing K]
    {A : Finset (Fin 4)} (hA : A.Nonempty) :
    squarefreeMonomial K A ∈ coordVarIdeal K (Set.univ : Set (Fin 4)) := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact Subsingleton.elim (squarefreeMonomial K A) 0 ▸ Submodule.zero_mem _
  · rw [mem_coordVarIdeal_univ_iff_coeff_zero, ← notMem_support_iff, support_squarefreeMonomial,
      Finset.mem_singleton]
    intro h0
    have hsupp := congrArg Finsupp.support h0
    rw [Finsupp.support_zero, support_finset_sum_single_one] at hsupp
    exact hA.ne_empty hsupp.symm

private lemma mvPolyGradedDepth_quotient_span_singleton {K : Type u} [Field K]
    {A : Finset (Fin 4)} (hA : A.Nonempty) :
    mvPolyGradedDepth K (Fin 4)
        (MvPolynomial (Fin 4) K ⧸
          Ideal.span ({squarefreeMonomial K A} : Set (MvPolynomial (Fin 4) K))) = 3 := by
  let S := MvPolynomial (Fin 4) K
  let 𝔪 := coordVarIdeal K (Set.univ : Set (Fin 4))
  let g₀ : S := squarefreeMonomial K A
  have hg₀_mem : g₀ ∈ 𝔪 := squarefreeMonomial_mem_coordVarIdeal_univ hA
  have hg₀_reg : IsSMulRegular S g₀ := fun p₁ p₂ h ↦ by
    dsimp only at h
    rw [smul_eq_mul, smul_eq_mul] at h
    exact mul_left_cancel₀ (squarefreeMonomial_ne_zero A) h
  have hsmul_eq : g₀ • (⊤ : Submodule S S) =
      (Ideal.span ({g₀} : Set S) : Submodule S S) := by
    ext x
    rw [Submodule.mem_smul_pointwise_iff_exists]
    change (∃ y : S, y ∈ (⊤ : Submodule S S) ∧ g₀ * y = x) ↔ x ∈ Ideal.span {g₀}
    rw [Ideal.mem_span_singleton]
    exact ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, Submodule.mem_top, hy.symm⟩⟩
  let eQuot : QuotSMulTop g₀ S ≃ₗ[S] (S ⧸ Ideal.span ({g₀} : Set S)) :=
    Submodule.quotEquivOfEq _ _ hsmul_eq
  have hsucc : mvPolyGradedDepth K (Fin 4) (S ⧸ Ideal.span ({g₀} : Set S)) + 1 =
      mvPolyGradedDepth K (Fin 4) S := by
    rw [mvPolyGradedDepth_def, mvPolyGradedDepth_def, ← 𝔪.depth_eq_of_linearEquiv eQuot]
    exact 𝔪.depth_quotSMulTop_succ_eq_depth (ModuleCat.of S S) hg₀_mem hg₀_reg
  rw [mvPolyGradedDepth_self K 4] at hsucc
  cases hd : mvPolyGradedDepth K (Fin 4) (S ⧸ Ideal.span ({g₀} : Set S)) with
  | top =>
    rw [hd] at hsucc
    simp at hsucc
  | coe k =>
    rw [hd] at hsucc
    norm_cast at hsucc
    exact congrArg Nat.cast (by omega : k = 3)

private lemma mul_squarefreeMonomial_two_mem_span_zero_iff {K : Type u} [Field K]
    (p : MvPolynomial (Fin 4) K) :
    p * squarefreeMonomial K {2} ∈
        Ideal.span ({squarefreeMonomial K {0}} : Set (MvPolynomial (Fin 4) K)) ↔
      p ∈ Ideal.span ({squarefreeMonomial K {0}} : Set (MvPolynomial (Fin 4) K)) := by
  refine ⟨fun hmul ↦ mem_span_squarefreeMonomial_singleton_iff.mpr fun β hβ ↦ ?_,
    fun hp ↦ Ideal.mul_mem_right _ _ hp⟩
  let α₀ : Fin 4 →₀ ℕ := ({2} : Finset (Fin 4)).sum fun i ↦ Finsupp.single i 1
  have hmul' : monomial α₀ (1 : K) * p ∈
      Ideal.span ({squarefreeMonomial K {0}} : Set (MvPolynomial (Fin 4) K)) := by
    rwa [mul_comm, ← squarefreeMonomial_eq_monomial]
  have hsupp : α₀ + β ∈ (monomial α₀ (1 : K) * p).support := by
    rw [mem_support_iff, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp hβ
  have h0 := mem_span_squarefreeMonomial_singleton_iff.mp hmul' (α₀ + β) hsupp
  have hα₀0 : α₀ 0 = 0 := by
    rw [← Finsupp.notMem_support_iff, support_finset_sum_single_one]
    decide
  intro i hi
  rw [Finset.mem_singleton] at hi
  subst hi
  have hi_add := h0 (Finset.mem_singleton_self 0)
  rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hi_add
  rw [Finsupp.mem_support_iff]
  omega

private lemma mvPolyGradedDepth_quotient_tightnessExampleI (K : Type u) [Field K] :
    mvPolyGradedDepth K (Fin 4) (MvPolynomial (Fin 4) K ⧸ tightnessExampleI K) = 2 := by
  let S := MvPolynomial (Fin 4) K
  let 𝔪 := coordVarIdeal K (Set.univ : Set (Fin 4))
  let I₀ : Ideal S := Ideal.span ({squarefreeMonomial K {0}} : Set S)
  let Q₀ := S ⧸ I₀
  let g₂ : S := squarefreeMonomial K {2}
  have hg₂_mem : g₂ ∈ 𝔪 :=
    squarefreeMonomial_mem_coordVarIdeal_univ (Finset.singleton_nonempty 2)
  have hg₂_reg : IsSMulRegular Q₀ g₂ := by
    intro q₁ q₂ h
    induction q₁ using Submodule.Quotient.induction_on with
    | H p₁ =>
      induction q₂ using Submodule.Quotient.induction_on with
      | H p₂ =>
        dsimp only at h
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
          smul_eq_mul, smul_eq_mul, ← mul_sub, mul_comm] at h
        have hsub : p₁ - p₂ ∈ I₀ := (mul_squarefreeMonomial_two_mem_span_zero_iff (p₁ - p₂)).mp h
        exact (Submodule.Quotient.eq I₀).mpr hsub
  let π : Q₀ →ₗ[S] S ⧸ tightnessExampleI K :=
    Submodule.factor (Ideal.span_mono (by simp) : I₀ ≤ tightnessExampleI K)
  have hπ_surj : Function.Surjective π := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H p => exact ⟨Submodule.Quotient.mk p, rfl⟩
  have hπ_ker : LinearMap.ker π = g₂ • (⊤ : Submodule S Q₀) := by
    ext q
    induction q using Submodule.Quotient.induction_on with
    | H p =>
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (p := tightnessExampleI K) p = 0 ↔
        Submodule.Quotient.mk p ∈ g₂ • (⊤ : Submodule S Q₀)
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨fun hpI ↦ ?_, ?_⟩
      · have hsup : tightnessExampleI K = I₀ ⊔ Ideal.span ({g₂} : Set S) := by
          rw [tightnessExampleI_def, ← Ideal.span_union, Set.singleton_union]
        obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hsup ▸ hpI)
        obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
        refine ⟨Submodule.Quotient.mk w, Submodule.mem_top, ?_⟩
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, smul_eq_mul]
        have hdiff : g₂ * w - p = -y := by
          rw [← hyz]
          abel
        rw [hdiff]
        exact I₀.neg_mem hy
      · rintro ⟨q', _, hq'⟩
        induction q' using Submodule.Quotient.induction_on with
        | H w =>
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, smul_eq_mul] at hq'
          have hw_mem : g₂ * w ∈ tightnessExampleI K := by
            rw [tightnessExampleI_def]
            exact Ideal.mul_mem_right w _ (Ideal.subset_span (Or.inr rfl))
          have hdiff_mem : g₂ * w - p ∈ tightnessExampleI K :=
            Ideal.span_mono (by simp) hq'
          have hp_eq : p = g₂ * w - (g₂ * w - p) := by abel
          rw [hp_eq]
          exact (tightnessExampleI K).sub_mem hw_mem hdiff_mem
  let eQuot : QuotSMulTop g₂ Q₀ ≃ₗ[S] (S ⧸ tightnessExampleI K) :=
    (Submodule.quotEquivOfEq _ _ hπ_ker.symm).trans (π.quotKerEquivOfSurjective hπ_surj)
  have hsucc : mvPolyGradedDepth K (Fin 4) (S ⧸ tightnessExampleI K) + 1 =
      mvPolyGradedDepth K (Fin 4) Q₀ := by
    rw [mvPolyGradedDepth_def, mvPolyGradedDepth_def, ← 𝔪.depth_eq_of_linearEquiv eQuot]
    exact 𝔪.depth_quotSMulTop_succ_eq_depth (ModuleCat.of S Q₀) hg₂_mem hg₂_reg
  rw [mvPolyGradedDepth_quotient_span_singleton (Finset.singleton_nonempty 0)] at hsucc
  cases hd : mvPolyGradedDepth K (Fin 4) (S ⧸ tightnessExampleI K) with
  | top =>
    rw [hd] at hsucc
    simp at hsucc
  | coe k =>
    rw [hd] at hsucc
    norm_cast at hsucc
    exact congrArg Nat.cast (by omega : k = 2)

/-- Over any field `K`, the graded depth of `idealFactor (tightnessExampleI K)
(tightnessExampleJ K)` over `MvPolynomial (Fin 4) K` equals `3`. -/
theorem mvPolyGradedDepth_tightnessExampleIJ (K : Type u) [Field K] :
    mvPolyGradedDepth K (Fin 4)
        (idealFactor (tightnessExampleI K) (tightnessExampleJ K)) = 3 := by
  let S := MvPolynomial (Fin 4) K
  let 𝔪 := coordVarIdeal K (Set.univ : Set (Fin 4))
  let ISub : Submodule S S := tightnessExampleI K
  let JSub : Submodule S S := tightnessExampleJ K
  let JCom : Submodule S ↥ISub := Submodule.comap ISub.subtype JSub
  have hJI : tightnessExampleJ K ≤ tightnessExampleI K :=
    (tightnessExampleJ_lt_tightnessExampleI K).le
  let ιMap : idealFactor (tightnessExampleI K) (tightnessExampleJ K) →ₗ[S] (S ⧸ JSub) :=
    JCom.liftQ (JSub.mkQ.comp ISub.subtype) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_comap.mp hx
  let πMap : (S ⧸ JSub) →ₗ[S] (S ⧸ ISub) := Submodule.factor hJI
  have hι_inj : Function.Injective ιMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [LinearMap.mem_ker] at hq
      change Submodule.Quotient.mk (p := JSub) x.1 = 0 at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_comap.mpr hq
  have hπ_surj : Function.Surjective πMap := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H p => exact ⟨Submodule.Quotient.mk p, rfl⟩
  have hexact : Function.Exact ιMap πMap := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H p =>
      change Submodule.Quotient.mk (p := ISub) p = 0 ↔
        ∃ z : idealFactor (tightnessExampleI K) (tightnessExampleJ K),
          ιMap z = Submodule.Quotient.mk p
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨fun hpI ↦ ⟨Submodule.Quotient.mk ⟨p, hpI⟩, rfl⟩, ?_⟩
      rintro ⟨z, hz⟩
      induction z using Submodule.Quotient.induction_on with
      | H x =>
        change Submodule.Quotient.mk (p := JSub) x.1 = Submodule.Quotient.mk p at hz
        rw [Submodule.Quotient.eq] at hz
        have hp_eq : p = x.1 - (x.1 - p) := by abel
        rw [hp_eq]
        exact ISub.sub_mem x.2 (hJI hz)
  have hdJ : mvPolyGradedDepth K (Fin 4) (S ⧸ JSub) = 3 := by
    change mvPolyGradedDepth K (Fin 4) (S ⧸ tightnessExampleJ K) = 3
    rw [tightnessExampleJ_def]
    exact mvPolyGradedDepth_quotient_span_singleton ⟨0, by decide⟩
  have hdI : mvPolyGradedDepth K (Fin 4) (S ⧸ ISub) = 2 :=
    mvPolyGradedDepth_quotient_tightnessExampleI K
  have hlt : 𝔪.depth (ModuleCat.of S (S ⧸ ISub)) < 𝔪.depth (ModuleCat.of S (S ⧸ JSub)) := by
    rw [← mvPolyGradedDepth_def, ← mvPolyGradedDepth_def, hdI, hdJ]
    decide
  have hsharp := 𝔪.depth_fst_eq_succ_of_lt_of_exact ιMap πMap hexact hι_inj hπ_surj hlt
  rw [mvPolyGradedDepth_def, hsharp, ← mvPolyGradedDepth_def, hdI]
  rfl

private lemma mul_gen123_mem_tightnessExampleJ_iff {K : Type u} [Field K]
    (p : MvPolynomial (Fin 4) K) :
    p * squarefreeMonomial K {1, 2, 3} ∈ tightnessExampleJ K ↔
      p ∈ Ideal.span ({squarefreeMonomial K {0}} : Set (MvPolynomial (Fin 4) K)) := by
  rw [tightnessExampleJ_def]
  refine ⟨fun hmul ↦ mem_span_squarefreeMonomial_singleton_iff.mpr fun β hβ ↦ ?_, fun hp ↦ ?_⟩
  · let α₀ : Fin 4 →₀ ℕ := ({1, 2, 3} : Finset (Fin 4)).sum fun i ↦ Finsupp.single i 1
    have hmul' : monomial α₀ (1 : K) * p ∈
        Ideal.span ({squarefreeMonomial K {0, 3}} : Set (MvPolynomial (Fin 4) K)) := by
      rwa [mul_comm, ← squarefreeMonomial_eq_monomial]
    have hsupp : α₀ + β ∈ (monomial α₀ (1 : K) * p).support := by
      rw [mem_support_iff, coeff_monomial_mul, one_mul]
      exact mem_support_iff.mp hβ
    have h03 := mem_span_squarefreeMonomial_singleton_iff.mp hmul' (α₀ + β) hsupp
    have hα₀0 : α₀ 0 = 0 := by
      rw [← Finsupp.notMem_support_iff, support_finset_sum_single_one]
      decide
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    have hi_add := h03 (by decide : (0 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)))
    rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hi_add
    rw [Finsupp.mem_support_iff]
    omega
  · obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    obtain ⟨r, hr⟩ := squarefreeMonomial_dvd_of_subset K
      (by decide : ({0, 3} : Finset (Fin 4)) ⊆ {0, 1, 2, 3})
    have hmul_sq : squarefreeMonomial K ({0} : Finset (Fin 4)) *
        squarefreeMonomial K ({1, 2, 3} : Finset (Fin 4)) =
        squarefreeMonomial K ({0, 1, 2, 3} : Finset (Fin 4)) := by
      rw [squarefreeMonomial_eq_monomial, squarefreeMonomial_eq_monomial,
        squarefreeMonomial_eq_monomial, monomial_mul_monomial, one_mul, Finset.sum_singleton,
        Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)))]
    rw [Ideal.mem_span_singleton]
    refine ⟨q * r, ?_⟩
    calc squarefreeMonomial K ({0} : Finset (Fin 4)) * q *
          squarefreeMonomial K ({1, 2, 3} : Finset (Fin 4))
        = q * (squarefreeMonomial K ({0} : Finset (Fin 4)) *
            squarefreeMonomial K ({1, 2, 3} : Finset (Fin 4))) := by ring
      _ = q * (squarefreeMonomial K ({0, 3} : Finset (Fin 4)) * r) := by rw [hmul_sq, hr]
      _ = squarefreeMonomial K ({0, 3} : Finset (Fin 4)) * (q * r) := by ring

private noncomputable def tightnessExampleJ'JLinearEquiv (K : Type u) [Field K] :
    (MvPolynomial (Fin 4) K ⧸
      Ideal.span ({squarefreeMonomial K {0}} : Set (MvPolynomial (Fin 4) K))) ≃ₗ[
        MvPolynomial (Fin 4) K]
      idealFactor (tightnessExampleJ' K) (tightnessExampleJ K) := by
  let S := MvPolynomial (Fin 4) K
  let f₀ : S := squarefreeMonomial K {1, 2, 3}
  let I₀ : Ideal S := Ideal.span ({squarefreeMonomial K {0}} : Set S)
  let J'Sub : Submodule S S := tightnessExampleJ' K
  let JSub : Submodule S S := tightnessExampleJ K
  let JCom : Submodule S ↥J'Sub := Submodule.comap J'Sub.subtype JSub
  have hmul_mem : ∀ p : S, p * f₀ ∈ tightnessExampleJ' K := fun p ↦ by
    rw [tightnessExampleJ'_def]
    exact Ideal.mem_sup_right
      ((Ideal.span {f₀}).mul_mem_left p (Ideal.mem_span_singleton_self f₀))
  let mulMap : S →ₗ[S] ↥J'Sub :=
    { toFun := fun p ↦ ⟨p * f₀, hmul_mem p⟩
      map_add' := fun p q ↦ Subtype.ext (add_mul p q f₀)
      map_smul' := fun c p ↦ Subtype.ext (mul_assoc c p f₀) }
  let ψ : S →ₗ[S] idealFactor (tightnessExampleJ' K) (tightnessExampleJ K) :=
    JCom.mkQ.comp mulMap
  have hker : LinearMap.ker ψ = (I₀ : Submodule S S) := by
    ext p
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact mul_gen123_mem_tightnessExampleJ_iff p
  have hsurj : Function.Surjective ψ := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      have hxJ' : x.1 ∈ JSub ⊔ Ideal.span ({f₀} : Set S) := x.2
      obtain ⟨z, hz, y, hy, hzy⟩ := Submodule.mem_sup.mp hxJ'
      obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton.mp hy
      refine ⟨p, ?_⟩
      change Submodule.Quotient.mk ⟨p * f₀, _⟩ = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq, Submodule.mem_comap]
      change p * f₀ - x.1 ∈ JSub
      have hsub : p * f₀ - x.1 = -z := by
        rw [← hzy, mul_comm f₀ p]
        abel
      rw [hsub]
      exact JSub.neg_mem hz
  exact (Submodule.quotEquivOfEq (I₀ : Submodule S S) (LinearMap.ker ψ) hker.symm).trans
    (ψ.quotKerEquivOfSurjective hsurj)

/-- Over any field `K`, the graded depth of `idealFactor (tightnessExampleI K)
(tightnessExampleJ' K)` over `MvPolynomial (Fin 4) K` is at least `2`. -/
theorem two_le_mvPolyGradedDepth_tightnessExampleIJ' (K : Type u) [Field K] :
    (2 : ℕ∞) ≤ mvPolyGradedDepth K (Fin 4)
      (idealFactor (tightnessExampleI K) (tightnessExampleJ' K)) := by
  let S := MvPolynomial (Fin 4) K
  let 𝔪 := coordVarIdeal K (Set.univ : Set (Fin 4))
  let ISub : Submodule S S := tightnessExampleI K
  let J'Sub : Submodule S S := tightnessExampleJ' K
  let JSub : Submodule S S := tightnessExampleJ K
  let JComJ' : Submodule S ↥J'Sub := Submodule.comap J'Sub.subtype JSub
  let JComI : Submodule S ↥ISub := Submodule.comap ISub.subtype JSub
  let J'ComI : Submodule S ↥ISub := Submodule.comap ISub.subtype J'Sub
  have hJJ' : tightnessExampleJ K ≤ tightnessExampleJ' K :=
    (tightnessExampleJ_lt_tightnessExampleJ' K).le
  have hJ'I : tightnessExampleJ' K ≤ tightnessExampleI K :=
    (tightnessExampleJ'_lt_tightnessExampleI K).le
  let incJ'I : ↥J'Sub →ₗ[S] ↥ISub := Submodule.inclusion hJ'I
  let firstMap : idealFactor (tightnessExampleJ' K) (tightnessExampleJ K) →ₗ[S]
      idealFactor (tightnessExampleI K) (tightnessExampleJ K) :=
    JComJ'.liftQ (JComI.mkQ.comp incJ'I) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      exact Submodule.mem_comap.mp hx
  let secondMap : idealFactor (tightnessExampleI K) (tightnessExampleJ K) →ₗ[S]
      idealFactor (tightnessExampleI K) (tightnessExampleJ' K) :=
    Submodule.factor (Submodule.comap_mono hJJ')
  have hfirst_inj : Function.Injective firstMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [LinearMap.mem_ker] at hq
      change Submodule.Quotient.mk (p := JComI) ⟨x.1, hJ'I x.2⟩ = 0 at hq
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      exact hq
  have hsecond_surj : Function.Surjective secondMap := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H x => exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hexact : Function.Exact firstMap secondMap := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      change Submodule.Quotient.mk (p := J'ComI) x = 0 ↔
        ∃ z : idealFactor (tightnessExampleJ' K) (tightnessExampleJ K),
          firstMap z = Submodule.Quotient.mk x
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      refine ⟨fun hxJ' ↦ ⟨Submodule.Quotient.mk ⟨x.1, hxJ'⟩, rfl⟩, ?_⟩
      rintro ⟨z, hz⟩
      induction z using Submodule.Quotient.induction_on with
      | H y =>
        change Submodule.Quotient.mk (p := JComI) ⟨y.1, hJ'I y.2⟩ =
          Submodule.Quotient.mk x at hz
        rw [Submodule.Quotient.eq, Submodule.mem_comap] at hz
        change y.1 - x.1 ∈ JSub at hz
        change x.1 ∈ J'Sub
        have hx_eq : x.1 = y.1 - (y.1 - x.1) := by abel
        rw [hx_eq]
        exact J'Sub.sub_mem y.2 (hJJ' hz)
  have hdJ'J : mvPolyGradedDepth K (Fin 4)
      (idealFactor (tightnessExampleJ' K) (tightnessExampleJ K)) = 3 := by
    rw [← mvPolyGradedDepth_congr (tightnessExampleJ'JLinearEquiv K)]
    exact mvPolyGradedDepth_quotient_span_singleton (Finset.singleton_nonempty 0)
  have hdIJ : mvPolyGradedDepth K (Fin 4)
      (idealFactor (tightnessExampleI K) (tightnessExampleJ K)) = 3 :=
    mvPolyGradedDepth_tightnessExampleIJ K
  have hbound := Ideal.depth_min_snd_fst_sub_one_le_trd_of_exact 𝔪
    firstMap secondMap hexact hfirst_inj hsecond_surj
  rw [← mvPolyGradedDepth_def, ← mvPolyGradedDepth_def, ← mvPolyGradedDepth_def,
    hdIJ, hdJ'J] at hbound
  exact (by decide : (2 : ℕ∞) ≤ (3 : ℕ∞) ⊓ ((3 : ℕ∞) - 1)).trans hbound

/-- Over any field `K`, the graded depth of `idealFactor (tightnessExampleI K)
(tightnessExampleJ' K)` over `MvPolynomial (Fin 4) K` equals `2`. -/
theorem mvPolyGradedDepth_tightnessExampleIJ' (K : Type u) [Field K] :
    mvPolyGradedDepth K (Fin 4)
        (idealFactor (tightnessExampleI K) (tightnessExampleJ' K)) = 2 := by
  have hlt :
      (squarefreeDiffCount K (tightnessExampleI K) (tightnessExampleJ' K) (2 + 1) : ℤ) <
        alternatingRhoSum K (tightnessExampleI K) (tightnessExampleJ' K) 1 2 := by
    rw [alternatingRhoSum_succ K _ _ (by decide : 1 < 2), (by decide : (2 - 1 : ℕ) = 1),
      alternatingRhoSum_self, squarefreeDiffCount_tightnessExampleIJ'_three,
      squarefreeDiffCount_tightnessExampleIJ'_two, squarefreeDiffCount_tightnessExampleIJ'_one]
    decide
  exact depth_eq_of_lt_alternatingRhoSum (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
    (by decide : 2 ≤ 4) (isSquarefreeMonomialIdeal_tightnessExampleI K)
    (isSquarefreeMonomialIdeal_tightnessExampleJ' K) (tightnessExampleJ'_lt_tightnessExampleI K)
    (isGeneratedInDegreeGe_tightnessExampleI K) (two_le_mvPolyGradedDepth_tightnessExampleIJ' K)
    hlt

end GradedDepthEvaluations

end Papers.arxiv_1206_3977

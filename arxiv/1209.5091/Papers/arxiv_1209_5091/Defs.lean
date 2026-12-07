module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Steenbergen, Caroline Klivans, Sayan
   Mukherjee, "A Cheeger-Type Inequality on Simplicial Complexes", arXiv:1209.5091,
   https://arxiv.org/abs/1209.5091. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge
public import PaperLib.AlgebraicTopology.SimplicialComplex.Orientability
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball

/-!
# Simplicial and Orientation Foundations for Boundary Cheeger Inequalities

Foundational simplicial and orientation definitions and structural equivalences for
`arXiv:1209.5091` (*A Cheeger-type inequality on simplicial complexes* by John Steenbergen,
Caroline Klivans, and Sayan Mukherjee), built on `AbstractSimplicialComplex`,
`PreAbstractSimplicialComplex`, `TauCeti.OrderedSimplicialChain`, and `PaperLib` simplicial Hodge
and pseudomanifold theory.

## Main declarations

- **Simplicial $m$-complexes, balls, constructibility, non-branching, and cell adjacency**
  (`Papers.arxiv_1209_5091`):
  `IsSimplicialMPrecomplex`, `IsConstructiblePre`, `IsSimplicialMComplex`, `IsSimplicialBall`,
  `standardSimplex`, `IsConstructible`, `IsNonBranching`, `IsBoundaryFace`, `LowerAdjacent`,
  `UpperAdjacent`, `cofaceCount`.
- **Similar and dissimilar cell orientations and orientable $m$-complexes**
  (`Papers.arxiv_1209_5091`):
  `IsOrientationAssignment`, `DissimilarlyOriented`, `SimilarlyOriented`,
  `similarlyOriented_iff_not_dissimilarlyOriented`,
  `encard_incident_le_two_of_pairwise_similarlyOriented`, `CanSimilarlyOrient`,
  `IsOrientableMComplex`, `isOrientableMComplex_iff_isOrientablePseudomanifold`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  - Section 2.1 (lines 151–161): simplicial $m$-complexes, simplicial $m$-balls, the standard
    $m$-simplex $\Sigma^m$, constructible and non-branching complexes, boundary faces, lower and
    upper cell adjacency, and coface degrees $d_s$.
  - Section 2.6 (Main Results, lines 310–332): similar and dissimilar orientations of
    lower-adjacent $k$-simplices, codimension-one degree bound $\le 2$ from pairwise similar
    orientation, orientable $m$-complexes, and equivalence with `IsOrientablePseudomanifold` on
    finite weak $m$-pseudomanifolds.

## Formalization Notes

None.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex

/-! ### 1. Precomplex $m$-complexes and constructibility -/

section Precomplex

variable {ι : Type u}

/-- A simplicial precomplex $P$ is a simplicial $m$-precomplex if $P$ has finitely many faces,
contains at least one $m$-simplex ($\lvert\sigma\rvert = m + 1$), and has no face of cardinality
greater than $m + 1$. -/
@[expose] def IsSimplicialMPrecomplex (P : PreAbstractSimplicialComplex ι) (m : ℕ) : Prop :=
  P.faces.Finite ∧ (∃ σ ∈ P, σ.card = m + 1) ∧ ∀ τ ∈ P, τ.card ≤ m + 1

/-- Definitional characterization of `IsSimplicialMPrecomplex`. -/
theorem isSimplicialMPrecomplex_def (P : PreAbstractSimplicialComplex ι) (m : ℕ) :
    IsSimplicialMPrecomplex P m ↔
      P.faces.Finite ∧ (∃ σ ∈ P, σ.card = m + 1) ∧ ∀ τ ∈ P, τ.card ≤ m + 1 :=
  Iff.rfl

@[simp, grind =]
theorem isSimplicialMPrecomplex_iff {P : PreAbstractSimplicialComplex ι} {m : ℕ} :
    IsSimplicialMPrecomplex P m ↔
      P.faces.Finite ∧ (∃ σ ∈ P, σ.card = m + 1) ∧ ∀ τ ∈ P, τ.card ≤ m + 1 :=
  Iff.rfl

/-- Inductive constructibility predicate on simplicial precomplexes: a precomplex is constructible
of dimension $m$ if it is either a single $m$-simplex $\Delta(s)$ with $\lvert s \rvert = m + 1$,
or (for $m \ge 1$) a union $X_1 \sqcup X_2$ of two constructible $m$-precomplexes whose intersection
$X_1 \sqcap X_2$ is constructible of dimension $m - 1$. -/
inductive IsConstructiblePre {ι : Type u} : PreAbstractSimplicialComplex ι → ℕ → Prop
  /-- Every single $m$-simplex $\Delta(s)$ with $\lvert s \rvert = m + 1$ is constructible of
  dimension $m$. -/
  | simplex {m : ℕ} {s : Finset ι} (hs : s.card = m + 1) :
      IsConstructiblePre (PreAbstractSimplicialComplex.simplex s) m
  /-- For $1 \le m$, the union $X_1 \sqcup X_2$ of two constructible $m$-precomplexes meeting in a
  constructible $(m - 1)$-precomplex $X_1 \sqcap X_2$ is constructible of dimension $m$. -/
  | union {m : ℕ} (hm : 1 ≤ m) {X₁ X₂ : PreAbstractSimplicialComplex ι}
      (h₁ : IsConstructiblePre X₁ m) (h₂ : IsConstructiblePre X₂ m)
      (h₁₂ : IsConstructiblePre (X₁ ⊓ X₂) (m - 1)) :
      IsConstructiblePre (X₁ ⊔ X₂) m

/-- Every constructible $m$-precomplex is a finite simplicial $m$-precomplex. -/
theorem IsConstructiblePre.isSimplicialMPrecomplex {P : PreAbstractSimplicialComplex ι} {m : ℕ}
    (h : IsConstructiblePre P m) : IsSimplicialMPrecomplex P m := by
  induction h with
  | simplex hs =>
    refine ⟨PreAbstractSimplicialComplex.finite_faces_simplex _,
      ⟨_, PreAbstractSimplicialComplex.self_mem_simplex.mpr (Finset.card_pos.mp (by omega)), hs⟩,
      fun τ hτ ↦ (Finset.card_le_card (PreAbstractSimplicialComplex.mem_simplex.mp hτ).2).trans
        hs.le⟩
  | union _ _ _ _ ih₁ ih₂ _ =>
    obtain ⟨hfin₁, ⟨σ, hσ, hcard⟩, hle₁⟩ := ih₁
    obtain ⟨hfin₂, -, hle₂⟩ := ih₂
    refine ⟨hfin₁.union hfin₂, ⟨σ, Or.inl hσ, hcard⟩, fun τ hτ ↦ ?_⟩
    rcases hτ with hτ₁ | hτ₂
    · exact hle₁ τ hτ₁
    · exact hle₂ τ hτ₂

/-- Every constructible $m$-precomplex is pure of dimension $m$. -/
theorem IsConstructiblePre.isPure {P : PreAbstractSimplicialComplex ι} {m : ℕ}
    (h : IsConstructiblePre P m) : P.IsPure m := by
  induction h with
  | simplex hs => exact PreAbstractSimplicialComplex.isPure_simplex hs
  | union _ _ _ _ ih₁ ih₂ _ =>
    refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
    rcases hσ with hσ₁ | hσ₂
    · obtain ⟨τ, hτ, hστ, hcard⟩ := ih₁.exists_coface hσ₁
      exact ⟨τ, Or.inl hτ, hστ, hcard⟩
    · obtain ⟨τ, hτ, hστ, hcard⟩ := ih₂.exists_coface hσ₂
      exact ⟨τ, Or.inr hτ, hστ, hcard⟩

end Precomplex

/-! ### 2. Simplicial $m$-complexes, balls, constructibility, non-branching, and cell adjacency -/

section SimplicialComplexStructure

variable {ι : Type u}

/-- An abstract simplicial complex $K$ is a simplicial $m$-complex if $K$ has finitely many faces,
at least one $m$-cell, and no $(m + 1)$-cells. -/
@[expose] def IsSimplicialMComplex (K : AbstractSimplicialComplex ι) (m : ℕ) : Prop :=
  K.faces.Finite ∧ Nonempty (K.RealizationCell m) ∧ IsEmpty (K.RealizationCell (m + 1))

/-- Definitional characterization of `IsSimplicialMComplex`. -/
theorem isSimplicialMComplex_def (K : AbstractSimplicialComplex ι) (m : ℕ) :
    IsSimplicialMComplex K m ↔
      K.faces.Finite ∧ Nonempty (K.RealizationCell m) ∧ IsEmpty (K.RealizationCell (m + 1)) :=
  Iff.rfl

@[simp, grind =]
theorem isSimplicialMComplex_iff {K : AbstractSimplicialComplex ι} {m : ℕ} :
    IsSimplicialMComplex K m ↔
      K.faces.Finite ∧ Nonempty (K.RealizationCell m) ∧ IsEmpty (K.RealizationCell (m + 1)) :=
  Iff.rfl

/-- An abstract simplicial complex $K$ is a simplicial $m$-complex if and only if its underlying
precomplex is a simplicial $m$-precomplex. -/
theorem isSimplicialMComplex_iff_precomplex {K : AbstractSimplicialComplex ι} {m : ℕ} :
    IsSimplicialMComplex K m ↔ IsSimplicialMPrecomplex K.toPreAbstractSimplicialComplex m := by
  rw [isSimplicialMComplex_iff, isSimplicialMPrecomplex_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨⟨c⟩, hemp⟩ ↦ ⟨⟨c.1.1, c.1.2, c.2⟩, fun τ hτ ↦ ?_⟩,
    fun ⟨⟨σ, hσ, hcard⟩, hle⟩ ↦ ⟨⟨⟨⟨σ, hσ⟩, hcard⟩⟩, ⟨fun c ↦ ?_⟩⟩⟩
  · by_contra hgt
    obtain ⟨η, hητ, hηcard⟩ := Finset.exists_subset_card_eq (by omega : m + 2 ≤ τ.card)
    have hηK : η ∈ K := (K.isRelLowerSet_faces hτ).2 hητ (Finset.card_pos.mp (by omega))
    exact hemp.false ⟨⟨η, hηK⟩, hηcard⟩
  · have h := hle c.1.1 c.1.2
    have hc := c.2
    omega

/-- Every simplicial $m$-complex has finitely many bundled faces. -/
theorem IsSimplicialMComplex.finite_face {K : AbstractSimplicialComplex ι} {m : ℕ}
    (h : IsSimplicialMComplex K m) : Finite (TauCeti.SetLike.Face K) := by
  have _ : Finite K.faces := h.1.to_subtype
  exact Finite.of_injective (fun σ : TauCeti.SetLike.Face K ↦ (⟨σ.1, σ.2⟩ : K.faces))
    fun _ _ heq ↦ Subtype.ext (congrArg Subtype.val heq)

/-- Every simplicial $m$-complex has a finite ambient vertex type, since every singleton $\{v\}$ is
a face of $K$. -/
theorem IsSimplicialMComplex.finite_vertices {K : AbstractSimplicialComplex ι} {m : ℕ}
    (h : IsSimplicialMComplex K m) : Finite ι := by
  have _ : Finite K.faces := h.1.to_subtype
  exact Finite.of_injective (fun v : ι ↦ (⟨{v}, K.singleton_mem v⟩ : K.faces))
    fun _ _ heq ↦ Finset.singleton_injective (congrArg Subtype.val heq)

/-- A simplicial $m$-complex has no $j$-cells in any dimension $j > m$. -/
theorem IsSimplicialMComplex.isEmpty_realizationCell_of_gt {K : AbstractSimplicialComplex ι}
    {m j : ℕ} (h : IsSimplicialMComplex K m) (hj : m < j) : IsEmpty (K.RealizationCell j) :=
  ⟨fun c ↦ by
    have hle := (isSimplicialMComplex_iff_precomplex.mp h).2.2 c.1.1 c.1.2
    have hc := c.2
    omega⟩

/-- A simplicial $m$-ball is a simplicial $m$-complex whose geometric realization is homeomorphic to
the closed unit Euclidean $m$-ball $B^m \subseteq \mathbb{R}^m$. -/
@[expose] def IsSimplicialBall (K : AbstractSimplicialComplex ι) (m : ℕ) : Prop :=
  IsSimplicialMComplex K m ∧
    Nonempty (K.Realization ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)

/-- Definitional characterization of `IsSimplicialBall`. -/
theorem isSimplicialBall_def (K : AbstractSimplicialComplex ι) (m : ℕ) :
    IsSimplicialBall K m ↔
      IsSimplicialMComplex K m ∧
        Nonempty (K.Realization ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
  Iff.rfl

@[simp, grind =]
theorem isSimplicialBall_iff {K : AbstractSimplicialComplex ι} {m : ℕ} :
    IsSimplicialBall K m ↔
      IsSimplicialMComplex K m ∧
        Nonempty (K.Realization ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
  Iff.rfl

/-- The standard $m$-simplex $\Sigma^m$ on `Fin (m + 1)`, consisting of all nonempty subsets of
`Fin (m + 1)`. -/
@[expose] def standardSimplex (m : ℕ) : AbstractSimplicialComplex (Fin (m + 1)) := ⊤

/-- Definitional equation for `standardSimplex`. -/
theorem standardSimplex_def (m : ℕ) : standardSimplex m = ⊤ := rfl

@[simp, grind =]
theorem mem_standardSimplex_iff {m : ℕ} {σ : Finset (Fin (m + 1))} :
    σ ∈ standardSimplex m ↔ σ.Nonempty :=
  TauCeti.AbstractSimplicialComplex.mem_top_iff

@[simp, grind =]
theorem toPreAbstractSimplicialComplex_standardSimplex (m : ℕ) :
    (standardSimplex m).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin (m + 1))) := by
  rw [standardSimplex_def, AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.simplex_univ]

/-- The standard $m$-simplex $\Sigma^m$ is a simplicial $m$-complex. -/
theorem isSimplicialMComplex_standardSimplex (m : ℕ) :
    IsSimplicialMComplex (standardSimplex m) m := by
  refine ⟨Set.toFinite _,
    ⟨⟨⟨Finset.univ, mem_standardSimplex_iff.mpr Finset.univ_nonempty⟩, Finset.card_fin (m + 1)⟩⟩,
    ⟨fun c ↦ ?_⟩⟩
  have hle := Finset.card_le_univ c.1.1
  have hc := c.2
  rw [Fintype.card_fin] at hle
  omega

/-- The standard $m$-simplex $\Sigma^m$ is a simplicial $m$-ball. -/
theorem isSimplicialBall_standardSimplex (m : ℕ) : IsSimplicialBall (standardSimplex m) m :=
  ⟨isSimplicialMComplex_standardSimplex m,
    ⟨AbstractSimplicialComplex.realizationTopHomeomorphClosedBall m⟩⟩

/-- An abstract simplicial complex $K$ is constructible of dimension $m$ when its underlying
precomplex satisfies `IsConstructiblePre`. -/
@[expose] def IsConstructible (K : AbstractSimplicialComplex ι) (m : ℕ) : Prop :=
  IsConstructiblePre K.toPreAbstractSimplicialComplex m

/-- Definitional characterization of `IsConstructible`. -/
theorem isConstructible_def (K : AbstractSimplicialComplex ι) (m : ℕ) :
    IsConstructible K m ↔ IsConstructiblePre K.toPreAbstractSimplicialComplex m :=
  Iff.rfl

@[simp, grind =]
theorem isConstructible_iff {K : AbstractSimplicialComplex ι} {m : ℕ} :
    IsConstructible K m ↔ IsConstructiblePre K.toPreAbstractSimplicialComplex m :=
  Iff.rfl

/-- Every constructible abstract simplicial $m$-complex is a simplicial $m$-complex. -/
theorem IsConstructible.isSimplicialMComplex {K : AbstractSimplicialComplex ι} {m : ℕ}
    (h : IsConstructible K m) : IsSimplicialMComplex K m :=
  isSimplicialMComplex_iff_precomplex.mpr h.isSimplicialMPrecomplex

/-- Every constructible abstract simplicial $m$-complex has pure underlying precomplex of dimension
$m$. -/
theorem IsConstructible.isPure {K : AbstractSimplicialComplex ι} {m : ℕ}
    (h : IsConstructible K m) : K.toPreAbstractSimplicialComplex.IsPure m :=
  IsConstructiblePre.isPure h

/-- The standard $m$-simplex $\Sigma^m$ is constructible of dimension $m$. -/
theorem isConstructible_standardSimplex (m : ℕ) : IsConstructible (standardSimplex m) m := by
  rw [isConstructible_iff, toPreAbstractSimplicialComplex_standardSimplex]
  exact .simplex (Finset.card_fin (m + 1))

/-- An abstract simplicial complex $K$ is non-branching in dimension $m$ if every $(m - 1)$-simplex
($m$-ridge) of $K$ belongs to at most two $m$-simplices of $K$. -/
@[expose] def IsNonBranching (K : AbstractSimplicialComplex ι) (m : ℕ) : Prop :=
  ∀ ⦃s : Finset ι⦄, K.toPreAbstractSimplicialComplex.IsRidge m s →
    (K.toPreAbstractSimplicialComplex.incidentFacets m s).encard ≤ 2

/-- Definitional characterization of `IsNonBranching`. -/
theorem isNonBranching_def (K : AbstractSimplicialComplex ι) (m : ℕ) :
    IsNonBranching K m ↔
      ∀ ⦃s : Finset ι⦄, K.toPreAbstractSimplicialComplex.IsRidge m s →
        (K.toPreAbstractSimplicialComplex.incidentFacets m s).encard ≤ 2 :=
  Iff.rfl

@[simp, grind =]
theorem isNonBranching_iff {K : AbstractSimplicialComplex ι} {m : ℕ} :
    IsNonBranching K m ↔
      ∀ ⦃s : Finset ι⦄, K.toPreAbstractSimplicialComplex.IsRidge m s →
        (K.toPreAbstractSimplicialComplex.incidentFacets m s).encard ≤ 2 :=
  Iff.rfl

/-- Every weak $m$-pseudomanifold is non-branching in dimension $m$. -/
theorem isNonBranching_of_isWeakPseudomanifold {K : AbstractSimplicialComplex ι} {m : ℕ}
    (h : K.IsWeakPseudomanifold m) : IsNonBranching K m :=
  (PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mp (K.isWeakPseudomanifold_iff.mp h)).2

/-- The standard $m$-simplex $\Sigma^m$ is non-branching in dimension $m$. -/
theorem isNonBranching_standardSimplex (m : ℕ) : IsNonBranching (standardSimplex m) m := by
  apply isNonBranching_of_isWeakPseudomanifold
  rw [AbstractSimplicialComplex.isWeakPseudomanifold_iff,
    toPreAbstractSimplicialComplex_standardSimplex]
  exact (PreAbstractSimplicialComplex.isPseudomanifold_simplex
    (Finset.card_fin (m + 1))).isWeakPseudomanifold

/-- A finite vertex set $s$ is a boundary face of $K$ in dimension $m$ if it is a boundary $m$-ridge
of $K$, i.e., an $(m - 1)$-simplex contained in a unique $m$-simplex of $K$. -/
@[expose] def IsBoundaryFace (K : AbstractSimplicialComplex ι) (m : ℕ) (s : Finset ι) : Prop :=
  K.IsBoundaryRidge m s

/-- Definitional characterization of `IsBoundaryFace`. -/
theorem isBoundaryFace_def (K : AbstractSimplicialComplex ι) (m : ℕ) (s : Finset ι) :
    IsBoundaryFace K m s ↔ K.IsBoundaryRidge m s :=
  Iff.rfl

@[simp, grind =]
theorem isBoundaryFace_iff {K : AbstractSimplicialComplex ι} {m : ℕ} {s : Finset ι} :
    IsBoundaryFace K m s ↔ K.IsBoundaryRidge m s :=
  Iff.rfl

/-- Two $k$-cells $\sigma, \tau$ of $K$ are lower adjacent if $\sigma \neq \tau$ and they share a
common $(k - 1)$-face $\rho \in K$ ($\lvert\rho\rvert = k$). -/
@[expose]
def LowerAdjacent (K : AbstractSimplicialComplex ι) {k : ℕ} (σ τ : K.RealizationCell k) : Prop :=
  σ ≠ τ ∧ ∃ ρ : Finset ι, ρ ∈ K ∧ ρ.card = k ∧ ρ ⊆ σ.1.1 ∧ ρ ⊆ τ.1.1

/-- Definitional characterization of `LowerAdjacent`. -/
theorem lowerAdjacent_def (K : AbstractSimplicialComplex ι) {k : ℕ} (σ τ : K.RealizationCell k) :
    LowerAdjacent K σ τ ↔
      σ ≠ τ ∧ ∃ ρ : Finset ι, ρ ∈ K ∧ ρ.card = k ∧ ρ ⊆ σ.1.1 ∧ ρ ⊆ τ.1.1 :=
  Iff.rfl

@[simp, grind =]
theorem lowerAdjacent_iff {K : AbstractSimplicialComplex ι} {k : ℕ} {σ τ : K.RealizationCell k} :
    LowerAdjacent K σ τ ↔
      σ ≠ τ ∧ ∃ ρ : Finset ι, ρ ∈ K ∧ ρ.card = k ∧ ρ ⊆ σ.1.1 ∧ ρ ⊆ τ.1.1 :=
  Iff.rfl

/-- Lower adjacency of $k$-cells is symmetric. -/
theorem LowerAdjacent.symm {K : AbstractSimplicialComplex ι} {k : ℕ} {σ τ : K.RealizationCell k}
    (h : LowerAdjacent K σ τ) : LowerAdjacent K τ σ := by
  obtain ⟨hne, ρ, hρK, hρc, hσ, hτ⟩ := h
  exact ⟨hne.symm, ρ, hρK, hρc, hτ, hσ⟩

/-- Lower adjacency in dimension $k$ forces $1 \le k$, since faces of $K$ are nonempty. -/
theorem LowerAdjacent.one_le {K : AbstractSimplicialComplex ι} {k : ℕ} {σ τ : K.RealizationCell k}
    (h : LowerAdjacent K σ τ) : 1 ≤ k := by
  obtain ⟨-, ρ, hρK, hρc, -, -⟩ := h
  have hpos := Finset.card_pos.mpr (K.isRelLowerSet_faces hρK).1
  omega

/-- Uniqueness of the shared $(k - 1)$-face of two lower-adjacent $k$-cells: any finite set $\rho$
of cardinality $k$ contained in both $\sigma$ and $\tau$ equals $\sigma \cap \tau$. -/
theorem LowerAdjacent.eq_inter [DecidableEq ι] {K : AbstractSimplicialComplex ι} {k : ℕ}
    {σ τ : K.RealizationCell k} (h : LowerAdjacent K σ τ) {ρ : Finset ι}
    (hcard : ρ.card = k) (hσ : ρ ⊆ σ.1.1) (hτ : ρ ⊆ τ.1.1) :
    ρ = σ.1.1 ∩ τ.1.1 := by
  have hsub : ρ ⊆ σ.1.1 ∩ τ.1.1 := Finset.subset_inter hσ hτ
  have hlt : (σ.1.1 ∩ τ.1.1).card < k + 1 := by
    refine lt_of_le_of_ne ((Finset.card_le_card Finset.inter_subset_left).trans_eq σ.2) fun heq ↦ ?_
    have h1 : σ.1.1 ∩ τ.1.1 = σ.1.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [σ.2, heq])
    have h2 : σ.1.1 ∩ τ.1.1 = τ.1.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [τ.2, heq])
    exact h.1 (RealizationCell.ext (h1.symm.trans h2))
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- Two $k$-cells $\sigma, \tau$ of $K$ are upper adjacent if $\sigma \neq \tau$ and both are
contained in a common $(k + 1)$-cell $\eta$ of $K$. -/
@[expose]
def UpperAdjacent (K : AbstractSimplicialComplex ι) {k : ℕ} (σ τ : K.RealizationCell k) : Prop :=
  σ ≠ τ ∧ ∃ η : K.RealizationCell (k + 1), σ.1.1 ⊆ η.1.1 ∧ τ.1.1 ⊆ η.1.1

/-- Definitional characterization of `UpperAdjacent`. -/
theorem upperAdjacent_def (K : AbstractSimplicialComplex ι) {k : ℕ} (σ τ : K.RealizationCell k) :
    UpperAdjacent K σ τ ↔
      σ ≠ τ ∧ ∃ η : K.RealizationCell (k + 1), σ.1.1 ⊆ η.1.1 ∧ τ.1.1 ⊆ η.1.1 :=
  Iff.rfl

@[simp, grind =]
theorem upperAdjacent_iff {K : AbstractSimplicialComplex ι} {k : ℕ} {σ τ : K.RealizationCell k} :
    UpperAdjacent K σ τ ↔
      σ ≠ τ ∧ ∃ η : K.RealizationCell (k + 1), σ.1.1 ⊆ η.1.1 ∧ τ.1.1 ⊆ η.1.1 :=
  Iff.rfl

/-- Upper adjacency of $k$-cells is symmetric. -/
theorem UpperAdjacent.symm {K : AbstractSimplicialComplex ι} {k : ℕ} {σ τ : K.RealizationCell k}
    (h : UpperAdjacent K σ τ) : UpperAdjacent K τ σ := by
  obtain ⟨hne, η, hσ, hτ⟩ := h
  exact ⟨hne.symm, η, hτ, hσ⟩

/-- Number $d_s$ of $(k + 1)$-cofaces of a $k$-cell $s$ in $K$ (taking value $0$ if infinitely
many). -/
@[expose] def cofaceCount (K : AbstractSimplicialComplex ι) {k : ℕ} (s : K.RealizationCell k) : ℕ :=
  {τ : K.RealizationCell (k + 1) | s.1.1 ⊆ τ.1.1}.ncard

/-- Definitional equation for `cofaceCount`. -/
theorem cofaceCount_def (K : AbstractSimplicialComplex ι) {k : ℕ} (s : K.RealizationCell k) :
    cofaceCount K s = {τ : K.RealizationCell (k + 1) | s.1.1 ⊆ τ.1.1}.ncard :=
  rfl

/-- `cofaceCount K s` coincides with `K.upDegree k s`. -/
theorem cofaceCount_eq_upDegree (K : AbstractSimplicialComplex ι) {k : ℕ}
    (s : K.RealizationCell k) :
    cofaceCount K s = K.upDegree k s := by
  rw [cofaceCount_def, K.upDegree_def]

/-- For $1 \le m$ and any $(m - 1)$-cell $s$ of $K$, `cofaceCount K s` equals the `Set.ncard` of
the incident $m$-facet set `K.toPreAbstractSimplicialComplex.incidentFacets m s.1.1`. -/
theorem cofaceCount_eq_ncard_incidentFacets (K : AbstractSimplicialComplex ι) {m : ℕ} (hm : 1 ≤ m)
    (s : K.RealizationCell (m - 1)) :
    cofaceCount K s = (K.toPreAbstractSimplicialComplex.incidentFacets m s.1.1).ncard := by
  rw [cofaceCount_def]
  have hinj : Function.Injective (fun τ : K.RealizationCell (m - 1 + 1) ↦ τ.1.1) :=
    fun _ _ h ↦ RealizationCell.ext h
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext σ
  simp only [Set.mem_image, Set.mem_ofPred_eq,
    PreAbstractSimplicialComplex.mem_incidentFacets_iff, mem_toPreAbstractSimplicialComplex]
  refine ⟨fun ⟨τ, hsub, hval⟩ ↦ hval ▸ ⟨τ.1.2, hsub, by have := τ.2; omega⟩,
    fun ⟨hσK, hsub, hcard⟩ ↦ ⟨⟨⟨σ, hσK⟩, by dsimp; omega⟩, hsub, rfl⟩⟩

end SimplicialComplexStructure

/-! ### 3. Similar/dissimilar cell orientations and orientable $m$-complexes -/

section Orientations

variable {ι : Type u}

/-- An integer-valued function $\varepsilon$ on $k$-cells is an orientation assignment on a subset
$S \subseteq \mathcal{C}_k(K)$ if $\varepsilon(\sigma) \in \{1, -1\}$ for every $\sigma \in S$. -/
@[expose] def IsOrientationAssignment {K : AbstractSimplicialComplex ι} {k : ℕ}
    (S : Set (K.RealizationCell k)) (ε : K.RealizationCell k → ℤ) : Prop :=
  ∀ σ ∈ S, ε σ = 1 ∨ ε σ = -1

/-- Definitional characterization of `IsOrientationAssignment`. -/
theorem isOrientationAssignment_def {K : AbstractSimplicialComplex ι} {k : ℕ}
    (S : Set (K.RealizationCell k)) (ε : K.RealizationCell k → ℤ) :
    IsOrientationAssignment S ε ↔ ∀ σ ∈ S, ε σ = 1 ∨ ε σ = -1 :=
  Iff.rfl

@[simp, grind =]
theorem isOrientationAssignment_iff {K : AbstractSimplicialComplex ι} {k : ℕ}
    {S : Set (K.RealizationCell k)} {ε : K.RealizationCell k → ℤ} :
    IsOrientationAssignment S ε ↔ ∀ σ ∈ S, ε σ = 1 ∨ ε σ = -1 :=
  Iff.rfl

variable [LinearOrder ι]

/-- Two lower-adjacent $k$-cells $\sigma, \tau$ signed by $s_1, s_2 \in \mathbb{Z}$ are
dissimilarly oriented if they induce equal boundary coefficients on every shared $(k - 1)$-cell
$\rho \subseteq \sigma \cap \tau$. -/
@[expose] def DissimilarlyOriented (K : AbstractSimplicialComplex ι) {k : ℕ}
    (σ : K.RealizationCell k) (s₁ : ℤ) (τ : K.RealizationCell k) (s₂ : ℤ) : Prop :=
  LowerAdjacent K σ τ ∧
    ∀ ρ : K.RealizationCell (k - 1), ρ.1.1 ⊆ σ.1.1 → ρ.1.1 ⊆ τ.1.1 →
      s₁ * K.outBoundary ℤ k (Finsupp.single σ 1) ρ =
        s₂ * K.outBoundary ℤ k (Finsupp.single τ 1) ρ

/-- Definitional characterization of `DissimilarlyOriented`. -/
theorem dissimilarlyOriented_def (K : AbstractSimplicialComplex ι) {k : ℕ}
    (σ : K.RealizationCell k) (s₁ : ℤ) (τ : K.RealizationCell k) (s₂ : ℤ) :
    DissimilarlyOriented K σ s₁ τ s₂ ↔
      LowerAdjacent K σ τ ∧
        ∀ ρ : K.RealizationCell (k - 1), ρ.1.1 ⊆ σ.1.1 → ρ.1.1 ⊆ τ.1.1 →
          s₁ * K.outBoundary ℤ k (Finsupp.single σ 1) ρ =
            s₂ * K.outBoundary ℤ k (Finsupp.single τ 1) ρ :=
  Iff.rfl

@[simp, grind =]
theorem dissimilarlyOriented_iff {K : AbstractSimplicialComplex ι} {k : ℕ}
    {σ : K.RealizationCell k} {s₁ : ℤ} {τ : K.RealizationCell k} {s₂ : ℤ} :
    DissimilarlyOriented K σ s₁ τ s₂ ↔
      LowerAdjacent K σ τ ∧
        ∀ ρ : K.RealizationCell (k - 1), ρ.1.1 ⊆ σ.1.1 → ρ.1.1 ⊆ τ.1.1 →
          s₁ * K.outBoundary ℤ k (Finsupp.single σ 1) ρ =
            s₂ * K.outBoundary ℤ k (Finsupp.single τ 1) ρ :=
  Iff.rfl

/-- Symmetry of `DissimilarlyOriented`. -/
theorem DissimilarlyOriented.symm {K : AbstractSimplicialComplex ι} {k : ℕ}
    {σ : K.RealizationCell k} {s₁ : ℤ} {τ : K.RealizationCell k} {s₂ : ℤ}
    (h : DissimilarlyOriented K σ s₁ τ s₂) : DissimilarlyOriented K τ s₂ σ s₁ :=
  ⟨h.1.symm, fun ρ hτ hσ ↦ (h.2 ρ hσ hτ).symm⟩

/-- Two lower-adjacent $k$-cells $\sigma, \tau$ signed by $s_1, s_2 \in \mathbb{Z}$ are similarly
oriented if they induce opposite boundary coefficients on every shared $(k - 1)$-cell
$\rho \subseteq \sigma \cap \tau$. -/
@[expose] def SimilarlyOriented (K : AbstractSimplicialComplex ι) {k : ℕ}
    (σ : K.RealizationCell k) (s₁ : ℤ) (τ : K.RealizationCell k) (s₂ : ℤ) : Prop :=
  LowerAdjacent K σ τ ∧
    ∀ ρ : K.RealizationCell (k - 1), ρ.1.1 ⊆ σ.1.1 → ρ.1.1 ⊆ τ.1.1 →
      s₁ * K.outBoundary ℤ k (Finsupp.single σ 1) ρ =
        -(s₂ * K.outBoundary ℤ k (Finsupp.single τ 1) ρ)

/-- Definitional characterization of `SimilarlyOriented`. -/
theorem similarlyOriented_def (K : AbstractSimplicialComplex ι) {k : ℕ}
    (σ : K.RealizationCell k) (s₁ : ℤ) (τ : K.RealizationCell k) (s₂ : ℤ) :
    SimilarlyOriented K σ s₁ τ s₂ ↔
      LowerAdjacent K σ τ ∧
        ∀ ρ : K.RealizationCell (k - 1), ρ.1.1 ⊆ σ.1.1 → ρ.1.1 ⊆ τ.1.1 →
          s₁ * K.outBoundary ℤ k (Finsupp.single σ 1) ρ =
            -(s₂ * K.outBoundary ℤ k (Finsupp.single τ 1) ρ) :=
  Iff.rfl

@[simp, grind =]
theorem similarlyOriented_iff {K : AbstractSimplicialComplex ι} {k : ℕ}
    {σ : K.RealizationCell k} {s₁ : ℤ} {τ : K.RealizationCell k} {s₂ : ℤ} :
    SimilarlyOriented K σ s₁ τ s₂ ↔
      LowerAdjacent K σ τ ∧
        ∀ ρ : K.RealizationCell (k - 1), ρ.1.1 ⊆ σ.1.1 → ρ.1.1 ⊆ τ.1.1 →
          s₁ * K.outBoundary ℤ k (Finsupp.single σ 1) ρ =
            -(s₂ * K.outBoundary ℤ k (Finsupp.single τ 1) ρ) :=
  Iff.rfl

/-- Symmetry of `SimilarlyOriented`. -/
theorem SimilarlyOriented.symm {K : AbstractSimplicialComplex ι} {k : ℕ}
    {σ : K.RealizationCell k} {s₁ : ℤ} {τ : K.RealizationCell k} {s₂ : ℤ}
    (h : SimilarlyOriented K σ s₁ τ s₂) : SimilarlyOriented K τ s₂ σ s₁ :=
  ⟨h.1.symm, fun ρ hτ hσ ↦ neg_eq_iff_eq_neg.mp (h.2 ρ hσ hτ).symm⟩

private theorem signed_outBoundary_single_eq_or {K : AbstractSimplicialComplex ι} {k : ℕ}
    (hk : 1 ≤ k) {σ : K.RealizationCell k} {s : ℤ} (hs : s = 1 ∨ s = -1)
    {ρ : K.RealizationCell (k - 1)} (hρσ : ρ.1.1 ⊆ σ.1.1) :
    s * K.outBoundary ℤ k (Finsupp.single σ 1) ρ = 1 ∨
      s * K.outBoundary ℤ k (Finsupp.single σ 1) ρ = -1 := by
  cases k with
  | zero => omega
  | succ n =>
    rw [K.outBoundary_succ, TauCeti.OrderedSimplicialChain.boundary_single_one]
    obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset ρ).mpr hρσ
    rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
    rcases hs with rfl | rfl <;> rcases neg_one_pow_eq_or ℤ (j : ℕ) with h | h <;> simp [h]

/-- Two lower-adjacent $k$-cells signed by $s_1, s_2 \in \{1, -1\}$ are similarly oriented if and
only if they are not dissimilarly oriented. -/
theorem similarlyOriented_iff_not_dissimilarlyOriented {K : AbstractSimplicialComplex ι} {k : ℕ}
    {σ : K.RealizationCell k} {s₁ : ℤ} {τ : K.RealizationCell k} {s₂ : ℤ}
    (hadj : LowerAdjacent K σ τ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    SimilarlyOriented K σ s₁ τ s₂ ↔ ¬ DissimilarlyOriented K σ s₁ τ s₂ := by
  have hk : 1 ≤ k := hadj.one_le
  obtain ⟨_, r, hrK, hrcard, hrσ, hrτ⟩ := lowerAdjacent_iff.mp hadj
  let ρ₀ : K.RealizationCell (k - 1) := ⟨⟨r, hrK⟩, by dsimp; omega⟩
  have huniq : ∀ ρ : K.RealizationCell (k - 1), ρ.1.1 ⊆ σ.1.1 → ρ.1.1 ⊆ τ.1.1 → ρ = ρ₀ :=
    fun ρ hσ hτ ↦ RealizationCell.ext
      ((hadj.eq_inter (by have := ρ.2; omega) hσ hτ).trans
        (hadj.eq_inter hrcard hrσ hrτ).symm)
  have ha := signed_outBoundary_single_eq_or hk hs₁ (ρ := ρ₀) hrσ
  have hb := signed_outBoundary_single_eq_or hk hs₂ (ρ := ρ₀) hrτ
  rw [similarlyOriented_iff, dissimilarlyOriented_iff]
  constructor
  · rintro ⟨_, hsim⟩ ⟨_, hdiss⟩
    have h1 := hsim ρ₀ hrσ hrτ
    have h2 := hdiss ρ₀ hrσ hrτ
    rcases hb with hb1 | hbm1 <;> omega
  · intro hnot
    refine ⟨hadj, fun ρ hσ hτ ↦ ?_⟩
    rw [huniq ρ hσ hτ]
    have hne : s₁ * K.outBoundary ℤ k (Finsupp.single σ 1) ρ₀ ≠
        s₂ * K.outBoundary ℤ k (Finsupp.single τ 1) ρ₀ := fun heq ↦
      hnot ⟨hadj, fun ρ' hσ' hτ' ↦ huniq ρ' hσ' hτ' ▸ heq⟩
    rcases ha with ha1 | ham1 <;> rcases hb with hb1 | hbm1 <;> omega

/-- Pigeonhole codimension-one degree bound: if $S \subseteq \mathcal{C}_k(K)$ carries a $\pm 1$
orientation assignment $\varepsilon$ under which every lower-adjacent pair in $S$ is similarly
oriented, then for $1 \le k$ every $(k - 1)$-cell $\rho$ of $K$ is contained in at most two cells
of $S$. -/
theorem encard_incident_le_two_of_pairwise_similarlyOriented {K : AbstractSimplicialComplex ι}
    {k : ℕ} {S : Set (K.RealizationCell k)} {ε : K.RealizationCell k → ℤ}
    (hε : IsOrientationAssignment S ε)
    (hsim : ∀ σ ∈ S, ∀ τ ∈ S, LowerAdjacent K σ τ → SimilarlyOriented K σ (ε σ) τ (ε τ))
    (hk : 1 ≤ k) (ρ : K.RealizationCell (k - 1)) :
    {σ ∈ S | ρ.1.1 ⊆ σ.1.1}.encard ≤ 2 := by
  let T : Set (K.RealizationCell k) := {σ ∈ S | ρ.1.1 ⊆ σ.1.1}
  let f : K.RealizationCell k → ℤ := fun σ ↦ ε σ * K.outBoundary ℤ k (Finsupp.single σ 1) ρ
  have hmaps : f '' T ⊆ ({1, -1} : Set ℤ) := by
    rintro _ ⟨σ, ⟨hσS, hρσ⟩, rfl⟩
    exact signed_outBoundary_single_eq_or hk (hε σ hσS) hρσ
  have hinj : Set.InjOn f T := by
    rintro σ ⟨hσS, hρσ⟩ τ ⟨hτS, hρτ⟩ hfeq
    by_contra hne
    have hadj : LowerAdjacent K σ τ := ⟨hne, ρ.1.1, ρ.1.2, by have := ρ.2; omega, hρσ, hρτ⟩
    have hopp : f σ = -f τ := (hsim σ hσS τ hτS hadj).2 ρ hρσ hρτ
    rcases signed_outBoundary_single_eq_or hk (hε τ hτS) hρτ with h1 | hm1
    · change f τ = 1 at h1; omega
    · change f τ = -1 at hm1; omega
  calc
    T.encard = (f '' T).encard := hinj.encard_image.symm
    _ ≤ ({1, -1} : Set ℤ).encard := Set.encard_mono hmaps
    _ = 2 := Set.encard_pair (by decide)

/-- A subset $S \subseteq \mathcal{C}_k(K)$ can be similarly oriented if it admits an orientation
assignment $\varepsilon : \mathcal{C}_k(K) \to \{\pm 1\}$ under which all lower-adjacent pairs in
$S$ are similarly oriented. -/
@[expose] def CanSimilarlyOrient (K : AbstractSimplicialComplex ι) {k : ℕ}
    (S : Set (K.RealizationCell k)) : Prop :=
  ∃ ε : K.RealizationCell k → ℤ,
    IsOrientationAssignment S ε ∧
      ∀ σ ∈ S, ∀ τ ∈ S, LowerAdjacent K σ τ → SimilarlyOriented K σ (ε σ) τ (ε τ)

/-- Definitional characterization of `CanSimilarlyOrient`. -/
theorem canSimilarlyOrient_def (K : AbstractSimplicialComplex ι) {k : ℕ}
    (S : Set (K.RealizationCell k)) :
    CanSimilarlyOrient K S ↔
      ∃ ε : K.RealizationCell k → ℤ,
        IsOrientationAssignment S ε ∧
          ∀ σ ∈ S, ∀ τ ∈ S, LowerAdjacent K σ τ → SimilarlyOriented K σ (ε σ) τ (ε τ) :=
  Iff.rfl

@[simp, grind =]
theorem canSimilarlyOrient_iff {K : AbstractSimplicialComplex ι} {k : ℕ}
    {S : Set (K.RealizationCell k)} :
    CanSimilarlyOrient K S ↔
      ∃ ε : K.RealizationCell k → ℤ,
        IsOrientationAssignment S ε ∧
          ∀ σ ∈ S, ∀ τ ∈ S, LowerAdjacent K σ τ → SimilarlyOriented K σ (ε σ) τ (ε τ) :=
  Iff.rfl

/-- Monotonicity of `CanSimilarlyOrient` under subset inclusion. -/
theorem CanSimilarlyOrient.mono {K : AbstractSimplicialComplex ι} {k : ℕ}
    {S T : Set (K.RealizationCell k)} (hST : S ⊆ T) (hT : CanSimilarlyOrient K T) :
    CanSimilarlyOrient K S := by
  obtain ⟨ε, hε, hsim⟩ := hT
  exact ⟨ε, fun σ hσ ↦ hε σ (hST hσ), fun σ hσ τ hτ hadj ↦ hsim σ (hST hσ) τ (hST hτ) hadj⟩

/-- An abstract simplicial complex $K$ is orientable in dimension $m$ if the set of all its
$m$-cells can be similarly oriented. -/
@[expose] def IsOrientableMComplex (K : AbstractSimplicialComplex ι) (m : ℕ) : Prop :=
  CanSimilarlyOrient K (Set.univ : Set (K.RealizationCell m))

/-- Definitional characterization of `IsOrientableMComplex`. -/
theorem isOrientableMComplex_def (K : AbstractSimplicialComplex ι) (m : ℕ) :
    IsOrientableMComplex K m ↔ CanSimilarlyOrient K (Set.univ : Set (K.RealizationCell m)) :=
  Iff.rfl

@[simp, grind =]
theorem isOrientableMComplex_iff {K : AbstractSimplicialComplex ι} {m : ℕ} :
    IsOrientableMComplex K m ↔ CanSimilarlyOrient K (Set.univ : Set (K.RealizationCell m)) :=
  Iff.rfl

/-- Every subset of $m$-cells of an orientable $m$-complex can be similarly oriented. -/
theorem IsOrientableMComplex.canSimilarlyOrient {K : AbstractSimplicialComplex ι} {m : ℕ}
    (h : IsOrientableMComplex K m) (S : Set (K.RealizationCell m)) :
    CanSimilarlyOrient K S :=
  h.mono (Set.subset_univ S)

private theorem outBoundary_apply_pair_of_only {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) [Finite (K.RealizationCell m)]
    (c : TauCeti.OrderedSimplicialChain K ℤ m) (ρ : K.RealizationCell (m - 1))
    {σ₁ σ₂ : K.RealizationCell m} (hne : σ₁ ≠ σ₂)
    (honly : ∀ η : K.RealizationCell m, ρ.1.1 ⊆ η.1.1 → η = σ₁ ∨ η = σ₂) :
    K.outBoundary ℤ m c ρ =
      c σ₁ * K.outBoundary ℤ m (Finsupp.single σ₁ 1) ρ +
        c σ₂ * K.outBoundary ℤ m (Finsupp.single σ₂ 1) ρ := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell m)
  have hc_sum : (∑ η : K.RealizationCell m, c η • Finsupp.single η (1 : ℤ)) = c := by
    ext η; simp
  have hzero : ∀ η ∈ (Finset.univ : Finset (K.RealizationCell m)), η ≠ σ₁ ∧ η ≠ σ₂ →
      K.outBoundary ℤ m (c η • Finsupp.single η (1 : ℤ)) ρ = 0 := by
    intro η _ hnot
    have hnsub : ¬ ρ.1.1 ⊆ η.1.1 := fun hsub ↦ (honly η hsub).elim hnot.1 hnot.2
    cases m with
    | zero => omega
    | succ n =>
      rw [map_zsmul, K.outBoundary_succ, TauCeti.OrderedSimplicialChain.boundary_single_one,
        Finsupp.smul_apply,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℤ η ρ hnsub,
        smul_zero]
  have hmap := congrArg (fun x ↦ K.outBoundary ℤ m x ρ) hc_sum.symm
  rw [map_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_add σ₁ σ₂ hne hzero
      (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)] at hmap
  simpa only [map_zsmul, Finsupp.smul_apply, zsmul_eq_mul, Int.cast_id] using hmap

/-- On any weak $m$-pseudomanifold ($1 \le m$) with finitely many faces, `IsOrientableMComplex K m`
is equivalent to `K.IsOrientablePseudomanifold m`. -/
theorem isOrientableMComplex_iff_isOrientablePseudomanifold {K : AbstractSimplicialComplex ι}
    {m : ℕ} (hm : 1 ≤ m) (hK : K.IsWeakPseudomanifold m) (hfin : K.faces.Finite) :
    IsOrientableMComplex K m ↔ K.IsOrientablePseudomanifold m := by
  classical
  have _ : Finite K.faces := hfin.to_subtype
  have _ : Finite (TauCeti.SetLike.Face K) :=
    Finite.of_injective (fun σ : TauCeti.SetLike.Face K ↦ (⟨σ.1, σ.2⟩ : K.faces))
      fun _ _ heq ↦ Subtype.ext (congrArg Subtype.val heq)
  let _ := Fintype.ofFinite (K.RealizationCell m)
  rw [isOrientableMComplex_iff, canSimilarlyOrient_iff, K.isOrientablePseudomanifold_iff]
  refine ⟨fun ⟨ε, hε, hsim⟩ ↦ ⟨hK, hfin, Finsupp.equivFunOnFinite.symm ε, ?_⟩,
    fun ⟨_, _, c, hc⟩ ↦ ?_⟩
  · rw [K.isFundamentalChain_iff]
    refine ⟨fun σ ↦ by simpa using hε σ (Set.mem_univ σ), fun ρ hρ ↦ ?_⟩
    obtain ⟨_, s₁, s₂, hsne, hinc⟩ :=
      PreAbstractSimplicialComplex.isInteriorRidge_iff_exists_pair.mp
        (K.isInteriorRidge_iff.mp hρ)
    have hs₁ : s₁ ∈ K.toPreAbstractSimplicialComplex.incidentFacets m ρ.1.1 :=
      hinc ▸ Set.mem_insert s₁ {s₂}
    have hs₂ : s₂ ∈ K.toPreAbstractSimplicialComplex.incidentFacets m ρ.1.1 :=
      hinc ▸ Set.mem_insert_of_mem s₁ (Set.mem_singleton s₂)
    obtain ⟨hs₁K, hρs₁, hs₁c⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hs₁
    obtain ⟨hs₂K, hρs₂, hs₂c⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hs₂
    let σ₁ : K.RealizationCell m := ⟨⟨s₁, hs₁K⟩, hs₁c⟩
    let σ₂ : K.RealizationCell m := ⟨⟨s₂, hs₂K⟩, hs₂c⟩
    have hσne : σ₁ ≠ σ₂ := fun h ↦ hsne (congrArg (fun x ↦ x.1.1) h)
    have honly : ∀ η : K.RealizationCell m, ρ.1.1 ⊆ η.1.1 → η = σ₁ ∨ η = σ₂ := fun η hsub ↦ by
      have hmem : η.1.1 ∈ K.toPreAbstractSimplicialComplex.incidentFacets m ρ.1.1 :=
        PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨η.1.2, hsub, η.2⟩
      rw [hinc, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      exact hmem.imp (fun h ↦ RealizationCell.ext h) (fun h ↦ RealizationCell.ext h)
    have hadj : LowerAdjacent K σ₁ σ₂ := ⟨hσne, ρ.1.1, ρ.1.2, by have := ρ.2; omega, hρs₁, hρs₂⟩
    have hopp := (hsim σ₁ (Set.mem_univ _) σ₂ (Set.mem_univ _) hadj).2 ρ hρs₁ hρs₂
    have hε₁ : (Finsupp.equivFunOnFinite.symm ε) σ₁ = ε σ₁ := rfl
    have hε₂ : (Finsupp.equivFunOnFinite.symm ε) σ₂ = ε σ₂ := rfl
    rw [outBoundary_apply_pair_of_only hm _ ρ hσne honly, hε₁, hε₂, hopp, neg_add_cancel]
  · obtain ⟨hcoeff, hint⟩ := K.isFundamentalChain_iff.mp hc
    refine ⟨fun σ ↦ c σ, fun σ _ ↦ hcoeff σ, fun σ _ τ _ hadj ↦ ⟨hadj, fun ρ hρσ hρτ ↦ ?_⟩⟩
    have hridge : K.toPreAbstractSimplicialComplex.IsRidge m ρ.1.1 :=
      PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨ρ.1.2, by have := ρ.2; omega⟩
    have hpair_sub : ({σ.1.1, τ.1.1} : Set (Finset ι)) ⊆
        K.toPreAbstractSimplicialComplex.incidentFacets m ρ.1.1 := by
      rintro s (rfl | rfl)
      · exact PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨σ.1.2, hρσ, σ.2⟩
      · exact PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨τ.1.2, hρτ, τ.2⟩
    have hsne : σ.1.1 ≠ τ.1.1 := fun h ↦ hadj.1 (RealizationCell.ext h)
    have hencard_le : (K.toPreAbstractSimplicialComplex.incidentFacets m ρ.1.1).encard ≤ 2 :=
      (isNonBranching_of_isWeakPseudomanifold hK) hridge
    have hencard_ge : 2 ≤ (K.toPreAbstractSimplicialComplex.incidentFacets m ρ.1.1).encard :=
      Set.encard_pair hsne ▸ Set.encard_mono hpair_sub
    have hencard_eq : (K.toPreAbstractSimplicialComplex.incidentFacets m ρ.1.1).encard = 2 :=
      le_antisymm hencard_le hencard_ge
    have hρint : K.IsInteriorRidge m ρ.1.1 :=
      K.isInteriorRidge_iff.mpr
        (PreAbstractSimplicialComplex.isInteriorRidge_iff.mpr ⟨hridge, hencard_eq⟩)
    have hinc_eq : ({σ.1.1, τ.1.1} : Set (Finset ι)) =
        K.toPreAbstractSimplicialComplex.incidentFacets m ρ.1.1 :=
      Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _) hpair_sub
        (by rw [hencard_eq, Set.encard_pair hsne])
    have honly : ∀ η : K.RealizationCell m, ρ.1.1 ⊆ η.1.1 → η = σ ∨ η = τ := fun η hsub ↦ by
      have hmem : η.1.1 ∈ K.toPreAbstractSimplicialComplex.incidentFacets m ρ.1.1 :=
        PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨η.1.2, hsub, η.2⟩
      rw [← hinc_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      exact hmem.imp (fun h ↦ RealizationCell.ext h) (fun h ↦ RealizationCell.ext h)
    have hsum := outBoundary_apply_pair_of_only hm c ρ hadj.1 honly
    rw [hint ρ hρint] at hsum
    exact eq_neg_of_add_eq_zero_left hsum.symm

end Orientations

end Papers.arxiv_1209_5091
